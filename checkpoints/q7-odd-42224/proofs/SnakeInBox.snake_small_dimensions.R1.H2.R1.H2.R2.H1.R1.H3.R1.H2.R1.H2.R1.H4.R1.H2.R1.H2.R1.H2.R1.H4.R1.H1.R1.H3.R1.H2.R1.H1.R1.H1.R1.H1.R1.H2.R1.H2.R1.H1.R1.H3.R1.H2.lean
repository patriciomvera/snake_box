import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2292802 : Store4 := (node (node (node (node (node (lf 2113602) (lf 132506252353681) (lf 3195229) (lf 2113602)) (node (lf 12819095707) (lf 123709890978005) (lf 13423149128) (lf 12819095707)) (node (lf 97318524526761) (lf 7584194667) (lf 16107044943) (lf 97318524526761)) (node (lf 680003) (lf 16980345020) (lf 680003) (lf 680003))) (node (node (lf 385055) (lf 14765695172) (lf 10470088732) (lf 385055)) (node (lf 88521223381137) (lf 9298167940976811278492) (lf 15033794656) (lf 88521223381137)) (node (lf 106115288604825) (lf 62129856929895) (lf 126458870415456) (lf 106115288604825)) (node (lf 1035945575865442438) (lf 3195139) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 18522734620) (lf 123709622493385) (lf 12483493946) (lf 18522734620)) (node (lf 1044936280432255112) (lf 53332690051105) (lf 139650460008506) (lf 1044936280432255112)) (node (lf 103916399599773) (lf 62129789829168) (lf 103916399599773) (lf 103916399599773)) (node (lf 5436448837) (lf 3211543) (lf 5436448837) (lf 5436448837))) (node (node (lf 119857371906203) (lf 68725987057755) (lf 105563585773596) (lf 119857371906203)) (node (lf 1062952877965025420) (lf 884804) (lf 15033172035) (lf 1062952877965025420)) (node (lf 1144019321196232862) (lf 8389615675) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909391) (lf 3244337) (lf 909391) (lf 909391)))) (node (node (node (lf 1630343) (lf 5839167571) (lf 3318163) (lf 1630343)) (node (lf 53328528793629) (lf 121510733455517) (lf 15033761888) (lf 53328528793629)) (node (lf 132503030849705) (lf 7584194637) (lf 17046683727) (lf 132503030849705)) (node (lf 5704884293) (lf 2089087) (lf 5704884293) (lf 5704884293))) (node (node (lf 1433759) (lf 51682885648454) (lf 1105987) (lf 1433759)) (node (lf 123708011454621) (lf 69825498701911) (lf 17047060606) (lf 123708011454621)) (node (lf 8187764778) (lf 69826438291503) (lf 131956831289446) (lf 8187764778)) (node (lf 43985364615176) (lf 3285391) (lf 43985364615176) (lf 43985364615176))) (node (node (lf 101165808427144) (lf 1008925627771322520) (lf 1245263) (lf 101165808427144)) (node (lf 102816082665643) (lf 53332488618016) (lf 13893107776) (lf 102816082665643)) (node (lf 139101174472877) (lf 132507192107185) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315628109) (lf 3326235) (lf 7315628109) (lf 7315628109))) (node (node (lf 6241394717) (lf 53332555767885) (lf 13892812828) (lf 6241394717)) (node (lf 385067) (lf 130857454854342) (lf 17046683715) (lf 385067)) (node (lf 4362469408) (lf 8255266875) (lf 4362469408) (lf 4362469408)) (node (lf 1958095) (lf 3227973) (lf 1958095) (lf 1958095)))) (node (node (node (lf 110512261177481) (lf 1744981) (lf 3285391) (lf 110512261177481)) (node (lf 53330676293661) (lf 123709890928797) (lf 17047027838) (lf 53330676293661)) (node (lf 132503030833321) (lf 132507057873069) (lf 126458065109076) (lf 132503030833321)) (node (lf 14228750533) (lf 8523726942) (lf 14228750533) (lf 14228750533))) (node (node (lf 5435957257) (lf 14497276102) (lf 14362402902) (lf 5435957257)) (node (lf 123708011454609) (lf 105784551419033653416149022) (lf 12482895930) (lf 123708011454609)) (node (lf 105015911211163) (lf 140203907735787) (lf 139654083887216) (lf 105015911211163)) (node (lf 8560262138234951729288) (lf 3178761) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 972878685320454280) (lf 6241869851) (lf 15033630816) (lf 972878685320454280)) (node (lf 130304812884139) (lf 1013431976714764448) (lf 126456722931776) (lf 130304812884139)) (node (lf 106115691405471) (lf 1085498367919390896) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906480325) (lf 3211559) (lf 15906480325) (lf 15906480325))) (node (node (lf 990895282853224588) (lf 53332555702301) (lf 126454307012636) (lf 990895282853224588)) (node (lf 12819226795) (lf 1925227) (lf 14227767375) (lf 12819226795)) (node (lf 7121298999747529801888) (lf 68727732019293) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53331750395921) (lf 3195211) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 112711552966797) (lf 120960776315076) (lf 3187075) (lf 112711552966797)) (node (lf 106113677910173) (lf 139103053717709) (lf 13423181896) (lf 106113677910173)) (node (lf 106114751733905) (lf 132507057627309) (lf 123159664394326) (lf 106114751733905)) (node (lf 12027736546106405347394) (lf 17114579134) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 11879456905) (lf 119311441764553) (lf 17046757502) (lf 11879456905)) (node (lf 101166882300040) (lf 140202833862815) (lf 123157785346106) (lf 101166882300040)) (node (lf 103366643761306) (lf 1974385) (lf 103366643761306) (lf 103366643761306)) (node (lf 1794255) (lf 3293455) (lf 1794255) (lf 1794255))) (node (node (lf 1270064574955225115) (lf 14967087323) (lf 17046896766) (lf 1270064574955225115)) (node (lf 1062952877965025450) (lf 1925351) (lf 13422362691) (lf 1062952877965025450)) (node (lf 140200551866543) (lf 999506) (lf 140200551866543) (lf 140200551866543)) (node (lf 1695823) (lf 3244331) (lf 1695823) (lf 1695823))) (node (node (lf 253979) (lf 68725718491165) (lf 1409192) (lf 253979)) (node (lf 62126769446959) (lf 16040960235) (lf 15033172047) (lf 62126769446959)) (node (lf 869299194036617376) (lf 68727664902236) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132506252353741) (lf 3342667) (lf 132506252353741) (lf 132506252353741))))) (node (node (node (node (lf 1335431) (lf 8265082710607389065360) (lf 3277149) (lf 1335431)) (node (lf 14966841503) (lf 139103322218715) (lf 1376335) (lf 14966841503)) (node (lf 106114751783085) (lf 68727060930667) (lf 16107823216) (lf 106114751783085)) (node (lf 1613893) (lf 139104060407996) (lf 1613893) (lf 1613893))) (node (node (lf 1216014783430770704) (lf 1761367) (lf 1376391) (lf 1216014783430770704)) (node (lf 106113677893785) (lf 1826911) (lf 15436447846) (lf 106113677893785)) (node (lf 12416516248) (lf 69826572574827) (lf 131956428636256) (lf 12416516248)) (node (lf 43985364631620) (lf 3227907) (lf 43985364631620) (lf 43985364631620))) (node (node (lf 712735) (lf 123709622493337) (lf 12886147136) (lf 712735)) (node (lf 1044936280432255112) (lf 53332622934096) (lf 12885450816) (lf 1044936280432255112)) (node (lf 139100906021037) (lf 62129789599792) (lf 139100906021037) (lf 139100906021037)) (node (lf 7315529805) (lf 3277079) (lf 7315529805) (lf 7315529805))) (node (node (lf 1286173) (lf 53332555816989) (lf 10469531676) (lf 1286173)) (node (lf 3288719403) (lf 1892455) (lf 15435874371) (lf 3288719403)) (node (lf 1581121) (lf 8523833451) (lf 1581121) (lf 1581121)) (node (lf 1712335) (lf 3326257) (lf 1712335) (lf 1712335)))) (node (node (node (lf 1122313) (lf 6107603027) (lf 3342687) (lf 1122313)) (node (lf 53330676293663) (lf 139103053766813) (lf 15436415078) (lf 53330676293663)) (node (lf 132504104607919) (lf 68727060930637) (lf 17047347326) (lf 132504104607919)) (node (lf 11953868503918762827842) (lf 69827176546398) (lf 11953868503918762827842) (lf 11953868503918762827842))) (node (node (lf 927837191354318982) (lf 122060287959238) (lf 13422878792) (lf 927837191354318982)) (node (lf 106113677861009) (lf 53332690001951) (lf 105565599039546) (lf 106113677861009)) (node (lf 8187764762) (lf 110620845065368920025317422) (lf 138553901154406) (lf 8187764762)) (node (lf 114912455598217) (lf 3293443) (lf 114912455598217) (lf 114912455598217))) (node (node (lf 118757994471560) (lf 1794139) (lf 1695896) (lf 118757994471560)) (node (lf 102815948431523) (lf 123710025212113) (lf 116561118134336) (lf 102815948431523)) (node (lf 139101174472861) (lf 132507057856721) (lf 139101174472861) (lf 139101174472861)) (node (lf 14027432133) (lf 3178785) (lf 14027432133) (lf 14027432133))) (node (node (lf 121506840682637) (lf 68725987057749) (lf 116558702215196) (lf 121506840682637)) (node (lf 7449468971) (lf 132506789404841) (lf 13893173320) (lf 7449468971)) (node (lf 4362469408) (lf 8255135803) (lf 4362469408) (lf 4362469408)) (node (lf 1712209) (lf 3211591) (lf 1712209) (lf 1712209)))) (node (node (node (lf 110512261243017) (lf 6241820755) (lf 3309935) (lf 110512261243017)) (node (lf 53330676293649) (lf 139103322218701) (lf 12483657786) (lf 53330676293649)) (node (lf 106114751766673) (lf 139104127639725) (lf 131955623329876) (lf 106114751766673)) (node (lf 1630279) (lf 140203773386943) (lf 1630279) (lf 1630279))) (node (node (lf 3288604689) (lf 122060287959238) (lf 15033491552) (lf 3288604689)) (node (lf 843823) (lf 105785658223678075989245982) (lf 13893058618) (lf 843823)) (node (lf 855787295844155546) (lf 140203907735783) (lf 139654889193596) (lf 855787295844155546)) (node (lf 8560262142083443769480) (lf 3162383) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 972878685320454280) (lf 6376087635) (lf 15436284006) (lf 972878685320454280)) (node (lf 130303739125901) (lf 1013431976714698912) (lf 131954281152576) (lf 130303739125901)) (node (lf 140200686117051) (lf 1085498367650955440) (lf 140200686117051) (lf 140200686117051)) (node (lf 13758931085) (lf 3309863) (lf 13758931085) (lf 13758931085))) (node (node (lf 2214846491) (lf 68725987057693) (lf 131951865233436) (lf 2214846491)) (node (lf 16040583343) (lf 7449976939) (lf 14228774996) (lf 16040583343)) (node (lf 869299194305118384) (lf 68727664902236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 62128917192777) (lf 3244363) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 112160656195725) (lf 120960776315076) (lf 3219847) (lf 112160656195725)) (node (lf 106113677910169) (lf 121510330736797) (lf 1695916) (lf 106113677910169)) (node (lf 132504104607913) (lf 139104127393965) (lf 126458199326806) (lf 132504104607913)) (node (lf 12027736550504854511682) (lf 140203706269886) (lf 12027736550504854511682) (lf 12027736550504854511682))) (node (node (lf 14027202705) (lf 119311441764505) (lf 10470227996) (lf 14027202705)) (node (lf 127555698294953) (lf 140202699612375) (lf 126456320278586) (lf 127555698294953)) (node (lf 106115557187757) (lf 62129856946257) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925339) (lf 3326223) (lf 1925339) (lf 1925339))) (node (node (lf 102815008792731) (lf 122060556427418) (lf 11275567132) (lf 102815008792731)) (node (lf 1062946280693907596) (lf 1892515) (lf 1695811) (lf 1062946280693907596)) (node (lf 140200551866527) (lf 8523849851) (lf 140200551866527) (lf 140200551866527)) (node (lf 663631) (lf 3309867) (lf 663631) (lf 663631))) (node (node (lf 778271) (lf 105180088500219139439820828) (lf 12483625018) (lf 778271)) (node (lf 62126769446929) (lf 1941739) (lf 15034081376) (lf 62126769446929)) (node (lf 869298094524989600) (lf 8389492828) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 132505178579089) (lf 3195219) (lf 132505178579089) (lf 132505178579089))))) (node (node (node (node (lf 1327238) (lf 8855378520966094717072) (lf 3211615) (lf 1327238)) (node (lf 1318945) (lf 123709890977949) (lf 1695912) (lf 1318945)) (node (lf 132503030849709) (lf 8389501035) (lf 16912449615) (lf 132503030849709)) (node (lf 5167980613) (lf 139104060407996) (lf 5167980613) (lf 5167980613))) (node (node (lf 1302673) (lf 6376054867) (lf 1409159) (lf 1302673)) (node (lf 123705863938201) (lf 53332690034775) (lf 16107536496) (lf 123705863938201)) (node (lf 1531963) (lf 69826572574823) (lf 138553498501216) (lf 1531963)) (node (lf 40136872591368) (lf 3252619) (lf 40136872591368) (lf 40136872591368))) (node (node (lf 18656968734) (lf 119311307448473) (lf 1245251) (lf 18656968734)) (node (lf 1400875) (lf 53332622934048) (lf 109964048269376) (lf 1400875)) (node (lf 139100906021021) (lf 62129655382064) (lf 139100906021021) (lf 139100906021021)) (node (lf 6241755205) (lf 3195163) (lf 6241755205) (lf 6241755205))) (node (node (lf 2214830107) (lf 68725718605909) (lf 109961632350236) (lf 2214830107)) (node (lf 401455) (lf 7449927751) (lf 16107044931) (lf 401455)) (node (lf 532528) (lf 8523833435) (lf 532528) (lf 532528)) (node (lf 1695943) (lf 3350935) (lf 1695943) (lf 1695943)))) (node (node (node (lf 17716871177) (lf 6107619411) (lf 3211631) (lf 17716871177)) (node (lf 35736342732817) (lf 123709890928845) (lf 16107503728) (lf 35736342732817)) (node (lf 106114751766697) (lf 8389501005) (lf 117661971955796) (lf 106114751766697)) (node (lf 117111747322053) (lf 8523825262) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 2214731785) (lf 122060287959238) (lf 1105999) (lf 2214731785)) (node (lf 123705863905425) (lf 69825498701855) (lf 12482797626) (lf 123705863905425)) (node (lf 67074169061402) (lf 110621361578709332567638062) (lf 139653412798566) (lf 67074169061402)) (node (lf 7969930299079227113608) (lf 3326211) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 118759605141657) (lf 6376104027) (lf 14228324436) (lf 118759605141657)) (node (lf 129205167038635) (lf 123710025113761) (lf 117660629778496) (lf 129205167038635)) (node (lf 139100905906333) (lf 1085498367919587536) (lf 139100905906333) (lf 139100905906333)) (node (lf 14832771277) (lf 3211553) (lf 14832771277) (lf 14832771277))) (node (node (lf 990895282853224602) (lf 53332555767837) (lf 117658213859356) (lf 990895282853224602)) (node (lf 909359) (lf 128108608430249) (lf 126457259802696) (lf 909359)) (node (lf 106115691421881) (lf 114248139091603012690067514) (lf 106115691421881) (lf 106115691421881)) (node (lf 53331750395977) (lf 3227975) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 95118293082253) (lf 5704933445) (lf 3342703) (lf 95118293082253)) (node (lf 10625612834976808796176) (lf 123709890863261) (lf 12886310976) (lf 10625612834976808796176)) (node (lf 132504104607917) (lf 139104396091597) (lf 138552693194836) (lf 132504104607917)) (node (lf 56630687899719) (lf 17114710238) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 5436088337) (lf 14899929286) (lf 15436144742) (lf 5436088337)) (node (lf 19730841646) (lf 140202833862875) (lf 116560715481146) (lf 19730841646)) (node (lf 104466222637226) (lf 140203907735727) (lf 104466222637226) (lf 104466222637226)) (node (lf 8560262142083443753096) (lf 3211535) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 1269787) (lf 8255168603) (lf 16107372656) (lf 1269787)) (node (lf 130304812884109) (lf 1013431976446263456) (lf 138551351017536) (lf 130304812884109)) (node (lf 140200686117039) (lf 1085497268139327664) (lf 140200686117039) (lf 140200686117039)) (node (lf 15906611405) (lf 3326247) (lf 15906611405) (lf 15906611405))) (node (node (lf 270367) (lf 68725718556749) (lf 138548935098396) (lf 270367)) (node (lf 1071961176731410602) (lf 7315742763) (lf 14362001487) (lf 1071961176731410602)) (node (lf 869299194305118368) (lf 8389607532) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 53331750363153) (lf 3260747) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 253969) (lf 14765719765) (lf 3309947) (lf 253969)) (node (lf 123705863954585) (lf 139103053717661) (lf 14228488276) (lf 123705863954585)) (node (lf 132503030800529) (lf 1135039063399416012) (lf 131955757547606) (lf 132503030800529)) (node (lf 127008023060679) (lf 140203706269886) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 7674638256168252833928) (lf 123709622509721) (lf 1376408) (lf 7674638256168252833928)) (node (lf 127555161366664) (lf 9371950412022486253726) (lf 131953878499386) (lf 127555161366664)) (node (lf 106115557187741) (lf 62129856946225) (lf 106115557187741) (lf 106115557187741)) (node (lf 128657491869900) (lf 3178773) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 120409073885339) (lf 1810525) (lf 11544002588) (lf 120409073885339)) (node (lf 8707709976289488486540) (lf 1925283) (lf 14227767363) (lf 8707709976289488486540)) (node (lf 864796144299262110) (lf 8389615723) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 647239) (lf 3326251) (lf 647239) (lf 647239))) (node (node (lf 12819112095) (lf 105181121531399715726917660) (lf 12886278208) (lf 12819112095)) (node (lf 1369129474381430800) (lf 15906726059) (lf 15435874383) (lf 1369129474381430800)) (node (lf 565315) (lf 16980476124) (lf 565315) (lf 565315)) (node (lf 132506252353737) (lf 3227987) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 1122439) (lf 8855446076609906966672) (lf 3244383) (lf 1122439)) (node (lf 35736342749213) (lf 139103053766869) (lf 14228455508) (lf 35736342749213)) (node (lf 106114751783081) (lf 8389533805) (lf 16913129596) (lf 106114751783081)) (node (lf 5704851525) (lf 139104060407996) (lf 5704851525) (lf 5704851525))) (node (node (lf 1433745) (lf 6376054855) (lf 12886007872) (lf 1433745)) (node (lf 106113677893777) (lf 69825498701915) (lf 16912842876) (lf 106113677893777)) (node (lf 3959767066) (lf 69826572574767) (lf 139653010145376) (lf 3959767066)) (node (lf 43985364631560) (lf 3260675) (lf 43985364631560) (lf 43985364631560))) (node (node (lf 119307817394313) (lf 123709622395033) (lf 13423018056) (lf 119307817394313)) (node (lf 163834346455083) (lf 53332622835744) (lf 12885549120) (lf 163834346455083)) (node (lf 106115557073053) (lf 132507192107241) (lf 106115557073053) (lf 106115557073053)) (node (lf 7315497029) (lf 3244315) (lf 7315497029) (lf 7315497029))) (node (node (lf 51129505521691) (lf 68725718605853) (lf 10469629980) (lf 51129505521691)) (node (lf 7449485359) (lf 7382818886) (lf 16912449603) (lf 7449485359)) (node (lf 532512) (lf 8523833403) (lf 532512) (lf 532512)) (node (lf 1827023) (lf 3178821) (lf 1827023) (lf 1827023)))) (node (node (node (lf 92919001391241) (lf 12470404365078758056002) (lf 3244399) (lf 92919001391241)) (node (lf 53328528777233) (lf 139103322218709) (lf 16912810108) (lf 53328528777233)) (node (lf 97318390276241) (lf 139104396091627) (lf 123159530176596) (lf 97318390276241)) (node (lf 13691846853) (lf 8523825246) (lf 13691846853) (lf 13691846853))) (node (node (lf 3288473609) (lf 14899937495) (lf 14228185172) (lf 3288473609)) (node (lf 123708011454617) (lf 69825364418591) (lf 109963645616186) (lf 123708011454617)) (node (lf 67074169061402) (lf 110621361574202983892762670) (lf 138554572243056) (lf 67074169061402)) (node (lf 8560226109437932765320) (lf 3350935) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 118759605084296) (lf 6241869907) (lf 14362542166) (lf 118759605084296)) (node (lf 97318390292621) (lf 1013431976714764496) (lf 123158187999296) (lf 97318390292621)) (node (lf 106115691405487) (lf 1085498367919587504) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738501) (lf 3326241) (lf 14832738501) (lf 14832738501))) (node (node (lf 8117414157133615939724) (lf 68725987057741) (lf 123155772080156) (lf 8117414157133615939724)) (node (lf 12819243183) (lf 132506789159081) (lf 138551887888456) (lf 12819243183)) (node (lf 106115557171361) (lf 2072701) (lf 106115557171361) (lf 106115557171361)) (node (lf 62128917192781) (lf 3342663) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 112711552868493) (lf 50583239802948) (lf 3252619) (lf 112711552868493)) (node (lf 10625756950164884652048) (lf 139103322218653) (lf 1409091) (lf 10625756950164884652048)) (node (lf 132503030833297) (lf 139104396091565) (lf 139652204838996) (lf 132503030833297)) (node (lf 12027664488512367419458) (lf 17114710206) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 5436219409) (lf 123709622509781) (lf 16912539772) (lf 5436219409)) (node (lf 128105521160329) (lf 140202833862871) (lf 117660227125306) (lf 128105521160329)) (node (lf 104466222637210) (lf 8855513644349823500462) (lf 104466222637210) (lf 104466222637210)) (node (lf 12175328519692063703106) (lf 3244303) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 50031738724379) (lf 6376087579) (lf 16912679036) (lf 50031738724379)) (node (lf 846773498580123788) (lf 1013430876934635680) (lf 139650862661696) (lf 846773498580123788)) (node (lf 140200686117023) (lf 1007699) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832738445) (lf 3195179) (lf 14832738445) (lf 14832738445))) (node (node (lf 6375612447) (lf 68725718556701) (lf 139648446742556) (lf 6375612447)) (node (lf 1450033) (lf 7449960491) (lf 14362992726) (lf 1450033)) (node (lf 869299194305052832) (lf 8389607516) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 62128917192721) (lf 3293515) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 385041) (lf 14497259716) (lf 1245319) (lf 385041)) (node (lf 123708011454623) (lf 139103053652125) (lf 14362706006) (lf 123708011454623)) (node (lf 132504104607889) (lf 1957999) (lf 138552827412566) (lf 132504104607889)) (node (lf 1035941177416278150) (lf 3162371) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 696349) (lf 119311441666201) (lf 1409176) (lf 696349)) (node (lf 127555698237576) (lf 1843297) (lf 138550948364346) (lf 127555698237576)) (node (lf 139101174472891) (lf 62129789829200) (lf 139101174472891) (lf 139101174472891)) (node (lf 1679437) (lf 3227925) (lf 1679437) (lf 1679437))) (node (node (lf 102265185861787) (lf 53332555817045) (lf 102265050841116) (lf 102265185861787)) (node (lf 1062952877763674252) (lf 892997) (lf 14362001475) (lf 1062952877763674252)) (node (lf 1144019871287591070) (lf 8389615707) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778319) (lf 3178801) (lf 778319) (lf 778319))) (node (node (lf 14966595743) (lf 105181121517887267174711324) (lf 1376323) (lf 14966595743)) (node (lf 1369155862660497424) (lf 1941613) (lf 15436734566) (lf 1369155862660497424)) (node (lf 581699) (lf 16980476092) (lf 581699) (lf 581699)) (node (lf 132505178546321) (lf 3342675) (lf 132505178546321) (lf 132505178546321))))))
set_option maxRecDepth 524288 in
private def p2292802 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd6410a82e0881b0c241db42b1881a0ac22fbc507037917d627981bc8be70c5c18d8503037917c604782c88bdf07bc13482c28747095c1d145ed86ce01ec1c745eb83020d622f4c367055b0ab41c745e786ce0c9c1c645e5890a06f22f1c30907e5175619183010681170e26481bc8b8305341c245b786ce15ca2c9c3670b01162e12f826907f11606192838c8aef0cdc1dc81988ae305241c344378936162c25244338a560b6c1fe44318046104c159442f88a60b6c1fd442b83de153a1edc2f700020f6c06343c180b20f04022442186ce0d6220ec4e109f2151a20dc0f90606153a20cc35b0b66059c0b2837700ee093410380330776102a099c10d024205c2081c13b0206044c0994417860e1232099c14f026600aa208c37b06ea099c13c835d07e510261d2830d07e51006065855087ff10cc00243fd886e00121fdc41f00090fde217800487e310c400243ed884200121f2c42300090f8e215800487bb10b400241a183ca06820cfc1e5033d066e0ee819a833307740cc419783ba065a0cdc17f033506660bf8198832f05fc0cb43d587ca0f8a1e7c3e507a90f261f283ce878f0f941e441b7881206da011c409004500062048000865f1044197420f882e083a1dfc417077d0ee620b83ec874f106c1d343b7883615da050c41b01410ece20d8400874310641d0436d883a0db2107c3fd041d0eae1ff820e874f0fec10741b787ee06da011c3b900450e861d98022866f0edc011400187560002197c3a700010cb62e085c282b307840ac432b8626164a107c181041d0af60f0832c8567078419542b183c20cba109c1df0565081e0ef82b0831705f40c5420583c60812101c1e3040505860f1820680f307a419b406f83ce0af202ac05500de00fc069845e80df01bc036c06d0b7501be02a806f007e175423b405580aa112c03c40a18742000203cc05500de172c03c80d3088101e603c81470426053a02ac5cb00aa078c0f382d3026213ea02ac06f028e01540bb406d86b6033a02ac06f028e172c02a80a102c211ea02ac36100da015409542df830e068a0b0c1470ba104c613582de8143053c00a813080f3058403c80a0842700540384151856a0e62037c06f007e1182037c06f088501e60a0807881430504038406f80de0282082c117020a00aa050c0a10956034e2ac8361019f084c1ac40a1884e05042b8407981a604d2037c15100c6130c2e5806f09561564132807880df03bc21384c9028201bc050802a80df050403e808100de033c09c407986c204ac03c83a380b200041d183c682b306dc19583f108361032098c14100de04c406b415185be131c26185cb04d6099413a815102b212aa0a8c36102520dd407482f5018e06dc0a883dc82b305042c084cf084e13242f182a3010616cc26b81590b6e00aa2f1c14105a20b4c12380a100da01c402e8131003203640de83110409178600980528bbf0d842c745dd86b60de20e6c1cd03aa0d422edc1530269152e0db8151079d0f2e1e58022812b008c04a83cb876610641e541618282152c06c4025804e00940b045d983ce078c16a4233833a08ca2ebc31906a1175609d815302ed174e198831106a11746090817a8b9f082410b45cd860e0dea2e5c25d05bf0dec16f85be8b9307a40f282e88b8f10d400245c5830e16fa2e1c35306aa075417c81bc827b054c09e813702ee016c08541b3823206ca2e0c1e903c60d4a2dfc37706ae085a2dec1f3068916ee1ad83768b730a8c11745b7802a00142dac0cb01ad0a9610682a5045116ce1ad838e814300540508070873f10641cf800087d3105c1f445b181ca0d02060c013018116be08681728b5b075c00d45ab86c216a6139837687f30fe40db45a785f20d4a2d2c2390439168e143825a8b4307cc164459f830e0b822cec1f3035104ce02d81328b37044c081802a87bf03f41ef8022876b0ed40114599832a0b9a2cbc09102d10fce1f981b68b2b0bbc1aa43f588060ea60db83a907e9164e0a180cd01bd164614382208b1f0c1c1ba43bd800201041cf841907790d36198830f0699163615a839482130424015411f85b60012085c11f021600aa2c5c3150379162619282a90721161e1ad83748b0b0bcc17041a5834a00c40d1458386ce04a22c0c0a3014a133a2bfc0cb026915f6192833e8af70bfc1c24579833a08d22bbc3f1036d15d602d8138875f032c09c4151875e0fe20a7c14f02a115ce154838e8ae3152c09a456f820200aa2b6c29d028a0e022b5c159026915a614b83808acf0a742b2c14b0701158e0ba856182aa055c015455f853a087216ec2dd03790f1618b83c48abb05241c04387862e0e1a2adc333072d15661b0837682a3054401541b3820e00aa0d8c1b30362072c0c84557862e0dfa1e2c14906fd0f061e0841b0789155612e821c87af0f5c086811109a50f5e24a811b09490f4606383d108360f5a2a9c121021a02e22a8c4270009073e0e7818e8a9f008c0db83b508360fc22a6c29d0701152e06580048777008c1d783ba8a9302440b345478002008c1d0841b07690e9600083a3874a0e8a2a2c287053206f20aec025004e05722a1c001036e0e8c20b83f28a830a3c1be453f86c20dd21d6c001075e0eb229ec0330a77008c07f83df876610641ef4539866a0e5a29bc187042d14d60f782710591098e13182a50589) (ReplayFast.packedGroup 6 0xd8c2c541df83c2077c1c845558aaa135232cc4e70caf0d6c2f54061826a018409c41f185520e3c1ab836306ca010c1148391058e03b4172815983f60acc0ac841503e20eea2dcc5b90b65194e1ad863d8b7618f41c742df8456064c16f45ef87220e3c19385ef034d0e1e0a6838680c30204030422d832608b22b7c3670add1536143854c8907122423e84830a92116a241c48908fa11fc24180ef017e11ea077c0ef08f118de16286370585192601a83ca806f00cc01b41c184460f1c260857303ba06641b1836503820fac13483b688630e3c1c8836303c210c227ac4c105ca0e4225bc4f509be02fc25b44eb850e13aa323c0df0b8d017602e83f68c870a742e04037806e0b1a31fc5ff09a902fe1b380bf02cd18f616081668c6f00d404a461f853e191a30ec46d007e143230ac1670122181c235460d811e190a2bbc0df07fd1306154861c887307742bb40058872130400284a8878f05fc31e84de83830aa42b9863d0b9e0b0c1b18365033207041e346078bfe11d205fc0bf02c917f60a6837e8bef129c0a384748be301741f845d9810a16822e4c0ab013600aa2dbc2eb0c6d166e0a1837e89ef116c27b84788b13158c250456989e60e022a5c54b012d158e18981bc817f022c05f42f385e6181a2b0c05d07f5153614c81bc85bb09742d0428984220b74144418d831a06f2283c2870c8d140e0a5856889ff112c25544fb8a1e0a5c23544f785160c4c2f2444b8896125226dc18309b513ce14581bc89d70a642e144db84ba086a1f2c14d0a9903be1f280df81be03ba0d9c0df0365132606f860c80bb037c02e409981be0262084c0df021112ce06f859a837b037c0de449b81be158209ec0df0279041606f81048217037c085448581be158a0a7c0df029d00ae06f802a800b037c077800488d3128c16c864c8897037c0778550861703e40b242898a2a11d414d82890bed0b7614e8287053218ba0f3c143070903de0ca864881bf03dc06f84c902ca03e407d830a83cb024c30f41d986ce04aa06fc1d901bd078e0fb85f083b307640f284f683b3076422585030a0e079c0f182dd08d2126c12184f283b303dc2818507090a136c27d85b70ae60aa42c484b306c60d941c884ff027e0c9c02181fb058609742e482ed09d615ec0ec842b05c113ce01f84f28aeb043402a41cf8026073a285c1950451140e2fe850b06b6163c07b430b89b607640b380750a8d08d60c482e083d30c2c13c837a837308941ac40f7846a06e428181e303d20d4407b8164846b06e428181e303d21324242811b06a107960f281e70469126e05785d88373140c24d81b90be618fc17f837506b6037a0afc38902bd0b76054829705a5040e2cf849881bf07a40f383950a1501760a0805d01960b7406f860d020515be2dc838e81bf032c16e814101bd040e2478575020503be0a080ef0afd040e00185b5021e15ba077c2dd0282032c06b80ef0006032c07b81030cad03be16e8141000616d408780ef0c2a194a32bc16508f919561ad85728ca7032c0a0813885bb017416e4615810200aa306c31b0c190b7600c82dc875f18541bf405d828201741d744138046104a328c25d06ed193e186826f06f50f2e1e580968c7f0c6418885f6883703ec20d442b82fa18fa0fdc1db085505ae0be816a830306040fd460388ce180a21bc4370be70c4c2f9464d893606f20d0c4b30379002600481a0833f00240cf464b86260dfa324c1f30345014600780508c8f142c0de45af829216ba322c18f044107d60fa80930591190e0fa82c68c8315142a7463f830a150a31ec2a90ae60d5c11441cf839e087a194c329071906460e881908a73055429c42ad855a0ed205fc0930252038c2a34039817600e405f463b807e11322d4c35b0b5118be23481bc833b0bb40ce82e88bfb07a40f383948a8b0d742fe44b185fe0b821f3c627043101a603484ab07ce12fc01f8493096a05242a243e787ce12e413984ad096218fc1bd43e7895a12c431d84bf073b0e94208830d060a0fcc133c2670c5d05ae1cf83e703150236199839c80d312b425880690142059c043808d01ca0ed2034c63d097e12b425883a502d61044034863f860a18bc204463d8b2e12e431dc441007e12d4121828f043902660538099005500c6187837e805f00bc01883448c73028c2e8402d806200b4163463782220d3a2aac55506ed18d60c18633860e0b82318c26106f518be1af83768c5b0c2c1bd454f86ee0dd40e4826107e50c0e181862c883703e420d854f0c5b0d741ba457d83e615f2315c3250b3118a618385868c4f060c170462583e60b1a311c31b0709188619282e68c3f03ec0b541a786c6069a30ec2090451186e07c81688bc70c042f141a786ca153a005c00b034d1866143821c87170d941c5442b83ee10aa30bc287070118560ea83808c2709741c04611814e183e08c817a80f303cc03c460d862606f22a2c37f07020c4c25985448c170a3c1c041cf839e08722ebc08b02cd042608e8108878f0ee41f942f5831e08620fdc20d0a85045e08b81fb0bad0166094812b05ea01641e383f88c1301d403d82c480e701cc0b3424f849e0d62039c0730255181e07381588c0b0cc41ca460388c6153a300c11500a917fe13585ba8bfb0c141ba43f58416085a13dc3f504f517ee0c0817d042d17e619082e6842b)) (q (ReplayFast.packedGroup 6 0x246048859703ca189407c82ab0a8d098e03b8529080a14ac27e84e3043618640c1840b09a2024413183a50bc60b82205c4a30292025a202c0770a520c1c181c27306f50ac631883030b0e0dec13783b70561030e009812101850fd60bd81750226053a03bc077091503ee09083c880ef0fd429580fb09a2046c19c845300ee0fee0a484a280ef048421a83c902e605ec25d80ab093614b41b3807687f3052c31c43f588a60fd423880fb09a2046c31c814709450fd607d84d1023610d42298121094616ac25d813b07910fc611d821c87cf082429b43e386ce0e3a1e7c0790379094626880fb89fa138c045407389a203ec07c84fd09c6175c2a3406789fa138c02cc361025601cc0b3837506ee09440338058879b191c25d43cb86c215642a283750392093c13d43c982f605cc055814e878702ac0bd4023841a0604215802287770da42c183db07190ece00183fa874f07a41d342c1858212521d5c36707190b0618982c086e7112c230433d86ba0c141b9415183ce0bfc1f3414586b616cc1c681650b0e0cf40a240798b1a01e40a843a784ce05940b3808708350da609480eb07190cae11480430871038e1b0812900e60594071853a864f189c110408d811a067a15ec1e108260af217bc1430b360e0414385f2807300e422480ba85e7189c2c842ad8be610dc18784a484fb07fc2ca41af85f606f2008c011035d09961b48358844f0dac1ac42078386150a0efc275031216fa0edc2750c59070e1af832a80eb01d40cec4dd09e2017203ac03f033a0afc0ef8074838309941fa419d8712058c0e041698a9a0e020a2c5870b76072412682f28207081c1d3840480eb05940b3803301ca01d2077c3170839025e264838480b3072402c40778b060e3407682f7016a0acc1e7841480470c341704021895a0d9c2f5401f855a0afc01f802303be01dc00f802101f2179c30d8327012e12b41c68341079a17542064077855a0afc01f81df02ca059c07d807580ea0f2a011c077055a0afc0ef814501f603e4077810301be008c03d804307220fc418f8325067a0b842e38187033a0f8a081c16900f6010c1c8849f063e0c9419e84a3033a040a0b4c1df0045051619c8227055a0afc01f807703be0dbc0b48075028a007c1938097071a0d041a183cd07920d8c1b281c307660fe413e85fa828b0ce415682bf007e089c0a282970af6076a03bc2ad007e0afc03b80fb01f2116c233802300f6010c1c8846d063e0c9419e847105c206740c3846480ef0ab419c8227007e10642318467057e05a403a85d508660afc03b847103b60bfc1e1402380460eec1e9840b075602d2219c01f064e025c1c68341079a10361b2840c83b701d40ed834487870e14149828305b218ba1d5c3250786160203bc1df064a16041a1834107560e441b18365038600d403b854a883305140a1845c87fb059c0b2803307f905660f0815883b7076c32442af83aa13da134c14304d1074e0e9818e845b003c05c4227855e14bc22b82ad08660c9431083910546089c28f823d04590f0e1c8862106ca089c10342af878614041ad838d055a0afc157816501ce1062157c35b0b660e340b28167055e039c29e4449820200aa1e1c35b071a0f0c1ba42e985d211ea218c3170b3508b61168620883b0a5c2e043fd80ee0f2a1e1c33d02c90ed60be82e080bb059c03a805c875705fc173432f8412142a195c26506ed0ab60b1838904220ab20ebc1d701c10ba6077845a85830c6c2e142ad808a110c0e0c045089a070402284510bfe115a136c3e90315070602281c108a109a618980cd01b1070602281c10882111422480be8383011412980450382011421f42538c7610ea0e0c36f0ac1024e1b282a7071d011602284d70a4e1424274808b8bae01760b281670066022a022c05d008a024c29281c1099d08961ad8359044a16ca0e0c1c106b616cc2dc81b90a3107c60b28167061600cc043854681270114267805d0382024c2af805c812711bc0b2816701ca021c04941c184761464021816502ce0394049c0330839017602284cf0a1e13e40b2816701ca00cc03a803f07950116022805d0126070426a835b0aa9070626a835b047615cc266409380ba024c26682a9090615cc1c88357063e08a40c982e509a20ba417684c500ba024c26684c3098e011410882a90722010c07683bd014218341da409380ba011411d855f0422120c10e82870532170c11184c3092a024c255836706b20e3c12983ad0755024e1898143019a0cac06c810f00350176022805d0a92084432c83bc80bb0174022855f03be175c2a4816702ca118c049808b81ca151a02ec045042208ec1e385490779011602e84cb008a194c28a405d808a18fc0e0861500ba17fc04541c18bfe129a045c4e70a0a02fc25f405d81be17fc1fe4045808a132c27884dd06de02fc25a854908d6017424e40458116130c2638045055200fc260857300860e44172836301da18dc2c583cf0169011626184c70089022e0f881c104be09a413681670116024c160838f03be0e441b3836301da069c30181450959070615681c102fa173a0f8c36f065e0f1c0e084b7093e17c430e41c183be0aa40f881c1008613041c88093032a03b42f78430865f088c30982ad83be17ec02241c1855213d40e04045875a0cbc05083c3008a008400e8609055a) (q (ReplayFast.packedGroup 6 0x8a407682e502b20b0c00e83a10656069c1d881c5001a06a200ec2a90ae60d9411183c707220d8c02180ed06ae08a4172815905860b1c32a801d005a023c0d481c50752100c0c3827e806b00d4161401d803a0aa411183c70ae60e4401b835706ca0d8c114815903320b0c1f583b9076e103c0e483450565106e0578178806f0aa401b441983ba087219dc183030e145c0ee8241043506260c48408865f053c0bb410f821e0dfa196c1fd014a091c15b42bd8516187a08fc37506ba0d7c170837b023e07141fa816a84cf0c341828267081109b613384e90a8a0f3c13641a383fa0cb203dc195030e0cbc173859f034a068c03d80ed0b0a0cec15e41b585de07f40da41c783860ddc2df837b06ba071c2044415833e0df2199c2930665104e18a824306f90fa602b840880fb01f41f44105820a0d4204fc09f016200aa208c2010089103618c83110be90fa6078802a85db0654005c00b01710b8e17782e2831704ec17681730162053a094c18b07d20f7202ec12900b909b6094826c83d304a40f443a782520e9a158c129056101660948058804704a401142078252081a205c1290bc5038e09480e2881304a42a141f1825207c21fec12907f91016094854687ff04a429d41a78252069a04ac129012902fe09480be87bf04a41ef43f7825219021fac12908550fce094858a87db04a42a741818252060213dc12904f506de09481b6875304a41d443b782520eda1d0c12907410f7609483f2866f04a419b43cf825210220fcc1f9056d0f2e057804c87930a040de43bb83f20a3415c439d852218121b4c24305ad0b8e0fe835485af0a0c0de42d5833e0e020f4c30703d1000e0b1800285a70d9c1b442d182c60b8a167c12107750afe0cf84fa84930afc12442a1857e0a82101c2bf0405058615f8160808b0b5402242cd85a60112165c2d100890ae61678044856f0b5c02240ad815a0112058c0b10089027604e8044813f027c0224285850a0112141c28300890a061408044815f02bc0224237846e011211ec23d0089091e12380448403080402242b5859a01120fec1fd00890a5e1658044852b0ae40224293856a0112148c2b7008907e60fc8044851b0a34022428f852a0112121c293008909061488044814b029402241e1852e01120eec2430089067e1478044815302a4022413d8482011204cc13d0a72026207dc13f023603ea094c129033e0f72094c1dd03c20b9a087c3af07020c4c28340df8276037a080c10f020200aa062c129018a03d2136c545073a0ef41bd8275040d011602283c909f213841ce826d08dd0f2602284b909f213841e4806301a60f2a060c2ef01810f2625c804508de099c1b0837706ea072427c84e10a8a0fcc27083a484db15dc250408d811a08aa0f4c2e106f607a4208827704d90eee0558050876702ac131409b8136042a199c0850729011625083330a4a01141d9854d0aba133a1d9c2ab099d011624483330a4a0ecc2508317022201140f382690a990116088831702c601141be854d0532174c198834f05de080c0ae8396808b058c022845087670ccc29283b30942148c321846f09c213e40f843b389420bfc18d82f30b110cce2878525007e11bc19985fd09410cce287803f08de12842928313029a0c6c2b442eb827e03ea0b4c149055605a206fc2ed05d6026c16c40618196037c030400380061802048c00301210bb600183f481f7000c07d42eb80060f22171c0030ae900e6001803880cf000c03342db800617220d9c0030365026600180988213000c08442d9800612ca02ac00300a9098e001849a827b000c09e410580060412085c003021507fe0018484829f000c0a7402b800600aa08fc27706f5004617781ff0021019e08f806684a316dc03342338466019a0e8c57900cd06ee2ad8066833f0b6c033411985d6019a045c2ed00cd0216199806680f30b64033400985c60022039c2e3033d01260e881d50431001e0bb8175021a048a001c00300e60fdc0248427000e00fc1f64049885210b402e400780f202a40038049083d01ce03c80070006107c121804b010a02bc039407980f2000c1ff80030aa210a4216808a80f310941d98423000e154a024c0490242108a039c1670aa1019e03384d100e6148403c8453015e122c077c121009901e622980730a42090c288806709a201e4295803f0a0611c2048c121027e0f240ba8119029d01e622980730a42090c288803f08e2128c32380d30975019e03c852b0122019c25d40918946191c23880790a5613f4271839c80f301cc29080910946050c07780750a5a0ebc2ab80790ac6166a077c0910946050c039860b0a41024604884ba80f306ec03c4091812214b40398521094603bc128831306360f3a128c0730a42128c2a08511007e107423840ef80e6148425180ef062e11c42a0826281230d9c27183ba80e7122c22984050a5601cc288803f08e20944251810d07f101de1b383ba80e710142958091053a11c420584d100ee14a40398596881710142958091050e0a640de82ab0945101603b852901220fee12e85cc879b06ec03042ab8292192a048c2ab00ee14a404884710946163c1b083cc85570aac295426b84d61732155c09108e2159412840918122098e01f85108123114c1f8851b04c6091427684e309fa01dc294809109a2101429583fb0701) (ReplayFast.packedGroup 6 0x336066802281ab035401140d181a2008a065c0cb004505360a68022821b043401140db81b6008a06ec0dd0045006600c8022802f005c01142178636008a06cc0d9004503860708022841b0c4401142058632008a088c1110045051e0a380228283050401141f7879e047a0b8c45502e2134c09081f701bf037c01141f7842e12f40fb8473041a081422a84bd042e0874298801d0a3a08ec2b7421d83f611540a48106842f07ec102845502420aca106c5ab0a5d081628981f7007e11ca0fbc1f708a907ee0b884d283ef05c4269802307ae051c31c41e985a2008a064c0c9004500de01b82ea81af035c01141d184160d941ac41c5860e1514319858f03d20dec0e2835f040e09ea0dfc5cb08c20cb42624099864a18840598099032e0fbc1dc83d508160cfc1a081f701f9014e011816900460d9c03c838900a611141e284550b020f8c2f385e9071a024c151832303f60744226844704920b7a05fc0bf088503e60f285d702ca03e419b407980f205240df838080f301e40dfc1e1033e094a03cc07906fa021e189802280f3110c03c8455088a0da41c08023029a07c421d407980f211640438443037e07fe2b88022837f0da403c8459010e110c0a2c2ab004501e603c814506d20d3414b8604828b0df419c814480f301e41be8315061e0d1c0de8293072901e60cf844d06d20e7422781bf088e0e2403d8078837f0da418781bf03fa0d341b4837c837f0bbc21e4145839e1152071c16702ca00cc0714117882606f2067c117004502fe22280cf017e1102067c0cf08ae021c03a856d0a9210ea067c35b0c7a021e067845706b611140a2808707fa0e3a0a2c35b06520512043c445019e115c1ad83a7028a05940b38329010e00cc1ff40bf83b202fa067c42f00ea08440ff84550b2611040118143037e04f4067862b088d07fe03a81ed882a073e18b80228393008c21884408287050c01141bf833e08a431182ff062606f417081830431049e222819881d303a4093419583fa0652089c113007a05bc07041a78242106a0cac1a70089045608a8022827704ec011414b8b36008a083c12102960b6c0aa810702e5007e00f85df08e9007e00f81498292008a0a5c17502f6055c0d9401f803e11dc21d8121004604342d783b302f5007e0a5801f08da0e2419c812507c6164c151843b024202bc11e82cb02ea01141218025046608120a5c01f06ce164c1f185e90bce0eac1538323078204bc1e880b481cf08341ac82550a15033e2268237089d024604882c881330a9c1c54091849a0b1a046c25f042d00be11b856e801b00bc006405388b200742274037806e0242011c023093a0b4c23c8053004612741728495092e00fc22e843f00ee028c048849280a712a402984a708f2008c24e82e5092a00fc22e843f0296028c09081fe80a7008c067404f86720f5c177834e80470b9424a8023087e091402740238932023402984a90392129c0118099094a1944172849506c20ac40dd40998392129c1fd808d0931008e0e484a700460fec0e484a7004618cc0c1822080471264011808d81ce10fa011c0530952129424c81c9094e023414682810c9a0bc41ce8331093e0e5415180230a15023612e82e5092a014c25484a50932072425384970ab20ddc249835d06be02640a9843f081206540df849f054208ec15d808c8393126402984a905ca12542b3845d087e072412e8287033e0a6432682f1057e01cc0e78195093e08ec118419585ca125424b819508f20a941eb8121081207b417641cf85ca07cc2d082c3011e02241518395063e0d0c05983de80a70c0c25382e5092a014c0e7819f003a127c11c843f009f11e40908013009d073e0298303094e169424f801d0439014e18184a70932072423c8303094e0b9424a849704ba067c00e849f00ee124c21f823b039e03ec09084a50bb2014a185c08f01120f7a181c497049f0d6c2c38305061a16ec1d2824f07b90b9624b805c819f033c24e42d3819e129a158c153092507fe30881fe838f0d840d440e7838e12940e484a701ce077431a821a81cf0fc424f81c7094a072425382d3060e07cc19f84970b7a039c15842d3832a18cc2fc81830436077415283f483930df417f8326838f071c19c837d05fe07220e3c211092e129c20c81a90a8a0d7c1de83cf0605033e24b80cf04ea071a067c497074a0b3c0678497038d0b3e1ae835f07b90b160fe8247008908760cf813d04390afe14c828708d108661438218856707741e542a9813e05e2115c237045509fe18283ce84cf080401e40bf86ce02fc1c782d307f907660b3806503b108a60cf838483930bcc15641a986ea0c141d283ec834f02b404e802a8333099c08f417189ca01720acc0e507fd054609e81fd056d007e00f843a812b091c2f0401f88c6007422d801f08ea025402e8460812b0484057809508ba0b44086813b08d605c40ee82cf029d0256231807708bd007e22d801d003e11cc04a80af0242046c0bd814908b9025600e8461012a117c1698158812b01d417b845c803f116c00e801f08d60afc0ee809508ba0544230845f061605661fe83e2812b02bc165809105460f8c22f401f88b60074104801f08c202bc048842108bd00d601a8095058900de08382da806b00d4162402d80260914029401d8552088c1e385730722010c1ab836506c6)))) (q (q (ReplayFast.packedGroup 6 0x116052815b048e011420b8258808b07f402282b7051606741478195037a082c082425988fe034e1bd80d306e9056e23f8481030e077c0e0859f060a0f7423f83a48193033c0de405b8192016c01540f381e6056c01541b5832a0ae2031c1070026065403181b481d303a40d9409182360464048424b82ea08860ab822082c708140ee816283cb0a540bb828b044102760cf81dd05aa10540a18087042e06f40ce825b00bf0b2c04e805e83b306740de410b82160f0a037c06f056d0756166819506a1069e0bb82b506a1006614d801900e104be075812e812302141a9820101210596058860e80b7056c02d413786fe0e041d780870451016e0a0805b026d05660ac816481d30a2c14a40dd80360372048c1550375023e12082948113082c149406580ca13540f280b30bae0752032c4ef08ae069c25f84e701220224047806501d21012048c1f309ce024429a83a50812102c15041d589ce10120e9c45702961354273812100ee037c25f414b829606be273805c82c706bc151414b80ea052c0e98162812f07740cf809683a707640344097803e186404b414b828603e40a58617050d06be0e9807081df00c40ca827d09de097407781dd047a14541f3851e81df02bc077406f832a01141a8825900de04720d1c03108ad06560d7818d05fe09742ee8195031a0a0403a8259006213540d180af0589068e0c682ff04ba177414082ff00620aca0cac18d05fe097401885dd08ad06360ea8269031a068c12c8195050200c422685cb08ad068e0ea8349068e068c0c641d5854e06ba0c6c20d03aa0ac4155827b09b200c417f82b303aa0be40de824b031a0a1213dc03105fe0aac15982ff04ba0ed42588187030a09ec125837906ba1022159c4ef0b3e1452115c24104550016120800485630a9c0de426384c606f2155c2fb03aa0f22153c259000905560ab8155005506be0ea81ae854b0484051817a825f0d9c09783a3071d063e269803109a905460fc8151031d0a8e102821a85430c8419f404980920bd214fc01f070107de14f81ed0b8506362a281f6829b0c7c0024109841a041203fc31f0b320212031c1fd02a20bbc15c807f033a04242d3818c8037018c00d405f80c6017a00fc14d003d07860f0801e851f0a3c00f4285850a007a00ac015003d01ae035801e814f029c00f40a38146007a14ec29d003d006600c801e85370a6c00f429f853e007a02dc05b003d01be1c4806e800b0e54002429587320012149c39700090a461cd800485170a54002415b82b600120abc157000905560aa800485070aec002415382a60012134c3350009082e1988004810b0214002411d87260012008c11d002104a60be8128832b091c0ca408d8416023211cc1490bed03ae07583da833b0a4c00241638472007a098c44500b903e614c8268806703e419c8131006503e6098816303f6139c1d280f88067139c1d283e1006503260648004826304c40ce41418282007a064c0c90ad5094e1ad835884830a44002407180e2007a0f6c28b003d05a61408168827f032404f8006822f04fc197403180620a0c0ff81ed048100c60188117061e1054120c275048207841294031822e05240184289815e174213ec11b05c509d60ce84ca84db0a042f241bb83760012131c3330009090e1c0828305820dfa052c0a5003d08a6279801e804b05240a2802505ae0e020e2c4ff003d051e14e84eb04520f32087c10d029205ea02cc147003d001622c8491021e14cc00284e900b203941368633003e0cec0e24059821e14cc0028059014a09b400f4059821e14cc002824303ba145c01f801f00b2135c090811b028e05ea121c10f0a6603bc02c84d6821f13a402e810f0a2e090c26b410f800a043c26b820f82920b52087c4e900b900160028533021e083c00f410f821e00fc28b4243821a0fe4120c03f003d043e0028533021e135c11c8549003d043e00285330292043a002c4e904da007c0e3800480b309b402c801e841f05341c0837f010e0af2102c241003d02a6054801e80b313a402c8004804b090c134401f88b600942398205003e117c21d81a78242037a076c0ed0b610096102802508c6069c1278476834f069c231820f02cf0e940b3420f840a0096012846b08ea083c14481fe841f051410241a7840a0094235845b034e0554131809f087601460ee812100a1069e102845b0236069c21d4025804a0816230846300b9041e08882e281a709d401bc3a5059d009622d802508ea07a421d803708be04ec01280af05b6032430385db08ed00de01280d308e90096012803708b5009610284730876116c08d8121039e07fc0a48233020e05ec012807d0b5a0372102c45b003e116c22f8037806e10ea0c5c10d0315064610281bc82cf0fdc32782ce81ff083c1ee401184fa064400840e582e21232019c16502ce039401980fe850f021c0de4169851a06f2011c1690045044e089802283af075c0114105820a008a13dc40d004509a631180228317062c011410f821e008a12fc4310045018603080228203040401140038006008a128c2510045001e0038022812f025c011425585ee008a01cc0390045094e1c3802283cf079c011424d84d2008a11cc3e5004508de2bf8022846716bc01142298802008a099c1330045088616c802280ab0154011421d8b6a008a00ac0150045) (ReplayFast.packedGroup 6 0x19407281210012043405c800f02aa05e416d804704d203d406883510406072c0e6821a808b004c05c40238046001a01ec03b007a00ec31d803b000e017c090810f046602ac0aa403b800e00ec22b8043891e010602c810d054900ee003803580b205141d78229070100a60ab81ba802305cc0bd80a702a900260048173013605d2004c15702160552003c007000a1524014801f026d001e0028007005200240b881cf07ae004401f827504aa0df414c84eb0416013c1a8820302ba0a4a004c0350052001c0028443008601040338275098602cc00484ab074a0f8402282e1007605ac0f78271068a078c07e403b81ce166419083f48013088c004833909860dbc092814301f2012c2628245002600ec17f814703cd00ee1708183035a08640b0803b049a170a025c0e701ee16640c28321036e06041b6835880030e9400083d3008a03b405a404586020c242058181044d01062218043005200d413a84c3099a08ec03380b3008a12ac1f8821f074a13ac0c183d905e20b84063830908160fa40204045806a09d40148143047615440308283045d010e014803504ea007c14e838505fe0bcc1604035806a0012019c3a5006500d601f8067098600341b984ab075a00d4104826506b20fcc1b581890b9d00d61d683ef074a101c059819705ce17e407583f30c1200d4109825700830dac09640338812102c11a400d830e02342ce83a5073e102c1d8800c805300a40d78029000e0014020803302e20444022804b00a21524222804280a305c4022811100ba136400982ef0179012e108837b06ea09bc130835d02520b82021c2ff038e010c2204045809601441b885eb008901460fa80508087050402180e080a3175c0ac404b876a0172020c005060e09ac2e6863306ea09bc139817d059e0efc020404586e206a2014c0290009010e00a805a805313542618166804b085c0434017803e0dfc15783808023007c1bf838103da0ab2003c47d08fe0172002c007004a0012003c029002e00140218007002100a60028043000e005c014815500f2014401ec03f0a2900a60aa823902c9005e0028043000e048422b4011821a05e40578456800f01140218005011205c408d8007055205e4014826905220ad408d8351052206740384007808602240b88045000a046c003809f02de09a40254007800a046c031807b00d20d84047800502360484003829100fe0b8c0fe818d0599001e002811b0242001c0318069002209a406240118516001404880090242046c0158201002e00f403f813d002101fe227807f088d00f6082835301aa02dc01e40178402067408d82b7032a07ec1aa80b70226005c0de4089808a010c0028089015a01ee0c5812100f502260748062808b0274022800502aa02c402181570366032410081d5059a082c0b48088819302740028153008602b40b8409d808a00140aa80b10086055c0d98059002a027410082cd032a038204ec0050086055c0aa804500b202c40d98171060e02740f5814d067d027600a82cd051e038406b82fd063901460588050808b01140028155008604740ce815702a602b404e8170811302c404440ad8bbe01a204ec201019102260f4808589ba0662022c00502aa010c022805902c90116002804302da048408e81550162054c22083610b1e01140b8407b827604fc09a407182120642031c0a900b205da021c043091d012e14881a7033a0832022c11502ee055c02281548087010c0028063087a047c05781dd01ca0454025806f00e20a44165820b04d901c6037819d01121792037c28d03f1012e057815700960552031c04300bf00fc243404b840202b4120806e808b0804067810903b20752021c0050086016405484870b96079402c80a902aa00540384043800a02a402c80430246001c110817a8087081400280a903ba058c15182b70356012a002c05f000a010c123809d0261010e021844500ba017a021c043035e017a021c05f000a0774022807b010a05c40318043048208ac12c83bb00e6098a031c1dd00c5010e0698043033205fc0be84d9034a0562069c4df0331021631984db0b9901ee0a8800580be09d4002803f00ba007c0f0857b07690016069804500be06bc03d823d048209d407981710222041c0568005010a09dc2e280e3095d02b60568410820f07f40da82e2810b05c412c823d0482029404282cb000a0a1414780e3034103ce01b827481a709d403c844503be1514103407b84ea06bc01b807a80b7050402d40858222029400a800f04cd01ee0b885450386034c17f830d020e0214079807b09b21022079c4df0811034e1da80d2806f0c1c1da858f03b600da002c241000a03cc14a405f837e13540e28247082a09e4160819d0b46110c0cf81dd00bd071613a81bf0383135401f8242837f130c0cc81be823f0c1c08f41bf8886054413a803f037d02160428250837f071413a844309a6130c0df8187038209fc2cf41c5860e14fc0e2404588fa11fc022827d091e00c40f880e484fb011413dc47f0331021e04385e484f3050c16a425b84f20c341bd425984160012064c10901910836106819083f7082c145829702110116022843c80f301e422b4045808a07ea123c01f05a9090e00f824283f7123c0adc1e1053d0116022827502a30774151818302a218cc0fd415183ba0a8c10280a502a1)) (q (ReplayFast.packedGroup 5 0x3400440118002004400f801308fe008422280a30029004e00081d1074a00cc2058363042900460078457001e0004108807500861352007c06d0001000e0008003001e004428a84dd049d0046009815a80070004008800f00ea000c23e8013002e0f5c02a80a5017d005e01b80118002003c03a81c10007005c00980a90022000c07240118022005e009801b002e123a00dc001002602a403c8121021e074a009c03f001e004c04285148027004c007803f090e04340a482890c750056090810d026608b40a74013801e00fc13a400f8002003c0098015004611f200ac013001e000400a8629091d00560a4819f0c2e00941c14013801e000400a80130c520004014814b09aa067c2a88097003612ac2c98066803700040f38143019608dc10b8139010204040af821d004e006a00ac00f00260054008800103ba052c26a819f0092079c255800106ce00bc1f181b90999005600780110029008e314814a8027004c03c40158002083c0e94013801e00463148000801f0044007847f00250046008800f002a008c000822509be0172011c00103ba16e200ac015001e130c0094011802200560078023002900a609080af0129008e09080df00020104034835b0422096c2c38253060a06041ac85ed02560e3c02b8102802b003c2228013849e0002007c0e5006200040a5818f091e04540d181dd015e0484077804100de0b2c0bc82b70106080401580f1003602ec1a580da80170394000800f0a2a09d424380670016004c0398249046200742864013839e000403a804f04be0c7c1d584b4801704540908149039e002a007c00f091e00fc00b400f800201d41eb80e5001e00fc2cf82ff0026008c02c80e1002a000422b81ff00d6014c08b8440804700fc0208013800200fc26a84c3003e0e0c06c81f7019a01dc255400f801e0044000845700a60722008c0bf0001003e0338001003a01d4007801106ce00fc1d585eb0bd204ba008c12107ae030427780fb095d003e000807509aa131426681cf00260bbc11f804f063e0b9c0c981b0801707fc0eb80410466043c055807d01b9001e0908006801302640334007814600b2002c1d3091d000600080090016049c0008005000e037c2d58068801700040048007024e048413d4009800e00240028001001611140b3400b800a000400381210016105c29f82e8801711fc0518059022a05dc0a981c708f5002602c80090022043421e40098022028c1254001800e00f4011803b000a123c22b8121021a139c06f84bf0012003c27780a107d600a4297800103e6066c0054029824204640148038801f022c0614009891e115c090810d008a) (q (ReplayFast.packedGroup 3 0x196431080fb09c9000e000814b000e16a40014005800a000c0008007003a019c004806904be039419280b3013207cc2be834305fe0c2c16e81e6801301dc00040058006000400385a90009001e00380010012130c32b814a801300241de40078012001c26e817d0002002c14e82e105fe079c010400b800e139c000835b0bd6001e01a8001000e093c22b40078016000400180a3003a001c247851f024208ec026400780020d6c051805900320d6403b800d0c8a001c174400d8006000400e800904ba177419e830d012603fa005c009089a002402084868013000c108800f001600fc0008003042201d400884c3003a) (ReplayFast.packedGroup 0 0x60014261817f0002111423f80670042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292802 : (runProg 5 (evenMask 217) (s2292802,get4 s2292802 0) p2292802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h12 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h113 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u19 := (R (R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u11 := (R (R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59) u155 155)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u9 := (R u11 (R u10 (R u1 Z389 1) 10) 11)
  have u74 := (R u10 Z440 10)
  have u75 := (R u11 Z493 11)
  have u17 := (R u19 (R u18 (R u1 Z814 1) 18) 19)
  have u82 := (R u18 Z864 18)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u83 := (R u19 Z917 19)
  have good : Claims4 f s2292802 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17),Z2057,Z3743,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u71 Z745 71),Z2356,(R Z3987 u20 20),(R u71 Z745 71)⟩,⟨Z1209,(R u50 Z2754 50),Z4124,Z1209⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3898,(R u7 Z314 7)⟩,⟨Z795,Z2379,(R Z4010 u22 22),Z795⟩,⟨Z1437,Z2807,Z4148,Z1437⟩,⟨(R Z1817 u97 97),Z3319,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨(R (R u10 (R (R Z462 u2 2) u9 9) 10) u12 12),Z2260,(R Z3944 u12 12),(R (R u10 (R (R Z462 u2 2) u9 9) 10) u12 12)⟩,⟨(R Z1021 u83 83),Z2439,Z4064,(R Z1021 u83 83)⟩,⟨Z1534,(R (R (R Z2881 u52 52) u64 64) u184 184),Z1534,Z1534⟩,⟨(R u37 Z1906 37),Z3424,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z2332,Z3965,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1128 u82 82),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4089,(R Z1128 u82 82)⟩,⟨(R Z1605 u91 91),(R u57 Z3112 57),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3547,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2067 57),Z3756,(R u71 (R u65 Z127 65) 71)⟩,⟨Z762,Z2362,(R Z3992 u20 20),Z762⟩,⟨Z1215,(R u50 Z2765 50),Z4130,Z1215⟩,⟨(R u50 Z1729 50),Z3211,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3913,(R u71 Z330 71)⟩,⟨Z800,Z2388,(R Z4016 u22 22),Z800⟩,⟨(R (R (R (R Z1469 u25 25) u30 30) u31 31) u157 157),Z2824,Z4158,(R (R (R (R Z1469 u25 25) u30 30) u31 31) u157 157)⟩,⟨(R (R (R Z1844 u44 44) u52 52) u164 164),Z3324,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z1844 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R (R Z593 u74 74) u75 75),(R Z2275 u124 124),(R Z3949 u12 12),(R (R Z593 u74 74) u75 75)⟩,⟨Z1051,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4069,Z1051⟩,⟨Z1541,Z2889,Z1541,Z1541⟩,⟨(R u37 Z1913 37),Z3449,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R u10 Z665 10),Z2340,Z3970,(R u10 Z665 10)⟩,⟨(R u19 (R u7 Z1141 7) 19),(R (R Z2645 u83 83) u123 123),Z4101,(R u19 (R u7 Z1141 7) 19)⟩,⟨(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u57 Z3123 57),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3635,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨Z186,Z2117,Z3823,Z186⟩,⟨Z774,Z2368,(R Z3998 u20 20),Z774⟩,⟨Z1221,Z2783,Z4135,Z1221⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z2220 u75 75) u105 105) u123 123),Z3924,(R u7 Z341 7)⟩,⟨Z804,Z2404,Z4054,Z804⟩,⟨Z1487,Z2834,Z4164,Z1487⟩,⟨Z1868,Z3351,Z1868,Z1868⟩⟩,⟨⟨(R Z597 u75 75),(R u37 Z2285 37),(R Z3953 u12 12),(R Z597 u75 75)⟩,⟨Z1111,(R Z2484 u128 128),Z4074,Z1111⟩,⟨Z1582,(R Z2909 u128 128),Z1582,Z1582⟩,⟨(R u101 Z1937 101),Z3500,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z704 u74 74),Z2344,Z3975,(R Z704 u74 74)⟩,⟨(R u71 Z1169 71),Z2700,Z4114,(R u71 Z1169 71)⟩,⟨Z1653,Z3166,Z1653,Z1653⟩,⟨Z2026,Z3663,Z2026,Z2026⟩⟩⟩,⟨⟨⟨Z293,(R (R Z2164 u105 105) u122 122),Z3866,Z293⟩,⟨Z787,Z2372,(R Z4005 u22 22),Z787⟩,⟨Z1225,Z2795,Z4140,Z1225⟩,⟨(R Z1788 u3 3),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u71 Z366 71),Z2251,Z3938,(R u71 Z366 71)⟩,⟨(R (R Z1017 u82 82) u83 83),Z2418,Z4058,(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R Z1498 u89 89) u125 125),Z2859,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u101 Z1895 101),Z3388,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R Z621 u5 5) u9 9),(R u101 Z2304 101),(R Z3959 u12 12),(R (R Z621 u5 5) u9 9)⟩,⟨(R Z1124 u82 82),(R u121 (R u113 Z2525 113) 121),Z4079,(R Z1124 u82 82)⟩,⟨Z1594,(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u185 185),Z1594,Z1594⟩,⟨Z1958,Z3521,Z1958,Z1958⟩⟩,⟨⟨(R u11 (R u7 Z716 7) 11),Z2349,(R (R Z3980 u20 20) u22 22),(R u11 (R u7 Z716 7) 11)⟩,⟨Z1191,(R u101 Z2729 101),Z4118,Z1191⟩,⟨(R Z1657 u128 128),(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2051,Z3670,Z2051,Z2051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2059,Z3746,(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z2358,(R Z3988 u20 20),(R u71 Z751 71)⟩,⟨Z1210,Z2755,Z4125,Z1210⟩,⟨Z1712,(R (R Z3208 u125 125) u128 128),Z1712,Z1712⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2170,(R Z3900 u20 20),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z796,Z2382,(R Z4012 u22 22),Z796⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z2808,Z4149,(R (R (R Z1444 u90 90) u91 91) u124 124)⟩,⟨(R (R (R Z1839 u44 44) u52 52) u164 164),Z3321,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z1839 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u27 (R u11 Z512 11) 27),Z2262,(R Z3945 u12 12),(R u27 (R u11 Z512 11) 27)⟩,⟨(R Z1022 u82 82),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4065,(R Z1022 u82 82)⟩,⟨Z1535,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1535,Z1535⟩,⟨(R u37 Z1908 37),Z3427,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨Z652,Z2333,Z3966,Z652⟩,⟨(R u7 Z1132 7),Z2594,Z4093,(R u7 Z1132 7)⟩,⟨Z1606,(R u57 Z3116 57),Z1606,Z1606⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3551,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨Z141,(R u57 Z2070 57),Z3757,Z141⟩,⟨Z768,Z2365,(R Z3994 u20 20),Z768⟩,⟨Z1217,Z2767,Z4131,Z1217⟩,⟨(R Z1734 u2 2),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1734 u2 2),(R Z1734 u2 2)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2217 u105 105) u123 123),Z3916,(R u71 (R Z333 u69 69) 71)⟩,⟨Z801,Z2389,Z4050,Z801⟩,⟨(R (R (R (R Z1470 u25 25) u30 30) u31 31) u157 157),Z2829,Z4160,(R (R (R (R Z1470 u25 25) u30 30) u31 31) u157 157)⟩,⟨Z1857,Z3325,Z1857,Z1857⟩⟩,⟨⟨(R (R Z594 u74 74) u75 75),Z2276,(R Z3950 u12 12),(R (R Z594 u74 74) u75 75)⟩,⟨Z1054,Z2463,Z4070,Z1054⟩,⟨Z1542,Z2897,Z1542,Z1542⟩,⟨(R u101 Z1932 101),Z3469,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z693,Z2341,Z3971,Z693⟩,⟨(R u7 Z1145 7),Z2680,Z4104,(R u7 Z1145 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z3124 57),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2011,Z3644,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z187,(R u10 Z2124 10),Z3824,Z187⟩,⟨Z778,Z2369,(R Z4001 u22 22),Z778⟩,⟨Z1222,Z2788,Z4136,Z1222⟩,⟨Z1765,Z3257,Z1765,Z1765⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2221 u75 75) u123 123),Z3926,(R u7 Z342 7)⟩,⟨(R u27 (R u19 Z935 19) 27),Z2408,Z4055,(R u27 (R u19 Z935 19) 27)⟩,⟨(R Z1494 u89 89),Z2837,Z4167,(R Z1494 u89 89)⟩,⟨Z1869,Z3382,Z1869,Z1869⟩⟩,⟨⟨(R Z598 u74 74),(R u37 Z2287 37),(R Z3955 u12 12),(R Z598 u74 74)⟩,⟨Z1112,(R Z2485 u128 128),Z4075,Z1112⟩,⟨Z1583,(R Z2910 u128 128),Z1583,Z1583⟩,⟨(R u101 Z1938 101),Z3505,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u7 Z707 7),Z2345,Z3976,(R u7 Z707 7)⟩,⟨(R u71 Z1175 71),(R u37 Z2703 37),Z4115,(R u71 Z1175 71)⟩,⟨(R Z1654 u128 128),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2028,Z3665,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z2165 u74 74) u105 105),Z3868,(R (R Z295 u66 66) u69 69)⟩,⟨Z790,Z2373,(R Z4007 u22 22),Z790⟩,⟨Z1226,Z2799,Z4142,Z1226⟩,⟨(R Z1791 u3 3),(R (R Z3262 u123 123) u128 128),(R Z1791 u3 3),(R Z1791 u3 3)⟩⟩,⟨⟨(R u71 Z370 71),Z2253,(R Z3939 u12 12),(R u71 Z370 71)⟩,⟨(R (R Z1018 u82 82) u83 83),Z2420,Z4060,(R (R Z1018 u82 82) u83 83)⟩,⟨Z1528,Z2862,Z1528,Z1528⟩,⟨(R u101 Z1901 101),Z3390,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨Z628,(R (R Z2325 u105 105) u125 125),(R Z3960 u20 20),Z628⟩,⟨(R Z1125 u82 82),(R u121 (R u113 Z2529 113) 121),Z4082,(R Z1125 u82 82)⟩,⟨Z1595,(R u57 Z3106 57),Z1595,Z1595⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3524,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u11 (R u7 Z723 7) 11),Z2351,(R Z3983 u20 20),(R u11 (R u7 Z723 7) 11)⟩,⟨Z1202,(R u113 (R u101 Z2732 101) 113),Z4119,Z1202⟩,⟨(R Z1658 u128 128),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2053,Z3699,Z2053,Z2053⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z2060,Z3752,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z758,Z2359,(R Z3989 u20 20),Z758⟩,⟨Z1212,(R u50 Z2758 50),Z4128,Z1212⟩,⟨(R u50 Z1724 50),(R (R Z3209 u122 122) u125 125),(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨(R u71 Z320 71),(R u11 Z2183 11),(R Z3902 u22 22),(R u71 Z320 71)⟩,⟨Z797,Z2383,(R Z4013 u22 22),Z797⟩,⟨Z1447,Z2811,Z4151,Z1447⟩,⟨(R (R (R Z1842 u44 44) u52 52) u164 164),Z3322,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z1842 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R (R u11 (R (R Z515 u3 3) u9 9) 11) u12 12),Z2264,(R Z3946 u12 12),(R (R u11 (R (R Z515 u3 3) u9 9) 11) u12 12)⟩,⟨Z1023,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4067,Z1023⟩,⟨Z1536,(R (R (R Z2885 u52 52) u64 64) u184 184),Z1536,Z1536⟩,⟨(R u37 Z1910 37),Z3443,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u10 Z653 10),Z2335,Z3968,(R u10 Z653 10)⟩,⟨(R u19 (R u7 Z1135 7) 19),(R u19 Z2613 19),Z4095,(R u19 (R u7 Z1135 7) 19)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z3117 57),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3613,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20),(R u57 Z2076 57),Z3820,(R (R (R (R Z162 u2 2) u3 3) u12 12) u20 20)⟩,⟨Z772,Z2366,(R Z3995 u20 20),Z772⟩,⟨Z1219,(R u50 Z2770 50),Z4132,Z1219⟩,⟨Z1749,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191),Z1749,Z1749⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2218 u75 75) u105 105),Z3919,(R u7 Z339 7)⟩,⟨Z802,Z2392,Z4051,Z802⟩,⟨(R (R (R Z1472 u25 25) u30 30) u157 157),Z2830,Z4161,(R (R (R Z1472 u25 25) u30 30) u157 157)⟩,⟨Z1866,Z3327,Z1866,Z1866⟩⟩,⟨⟨(R (R Z595 u74 74) u75 75),(R u37 Z2278 37),(R Z3951 u12 12),(R (R Z595 u74 74) u75 75)⟩,⟨Z1058,Z2470,Z4071,Z1058⟩,⟨Z1546,(R Z2906 u128 128),Z1546,Z1546⟩,⟨(R u101 Z1933 101),Z3470,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R Z701 u74 74),Z2342,Z3972,(R Z701 u74 74)⟩,⟨(R u19 (R u7 Z1148 7) 19),Z2683,Z4109,(R u19 (R u7 Z1148 7) 19)⟩,⟨Z1633,Z3129,Z1633,Z1633⟩,⟨Z2022,Z3645,Z2022,Z2022⟩⟩⟩,⟨⟨⟨Z287,(R u10 Z2126 10),Z3825,Z287⟩,⟨(R Z779 u12 12),Z2370,(R Z4002 u22 22),(R Z779 u12 12)⟩,⟨Z1223,Z2793,Z4138,Z1223⟩,⟨Z1773,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1773,Z1773⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z2222 u75 75) u105 105) u123 123),Z3930,(R u7 Z343 7)⟩,⟨(R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20),Z2411,Z4056,(R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2841,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z1870,Z3384,Z1870,Z1870⟩⟩,⟨⟨Z599,(R u37 Z2290 37),(R Z3956 u12 12),Z599⟩,⟨Z1122,(R Z2486 u128 128),Z4077,Z1122⟩,⟨Z1588,(R Z2911 u128 128),Z1588,Z1588⟩,⟨(R u101 Z1939 101),Z3506,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u11 (R u7 Z710 7) 11),Z2346,Z3978,(R u11 (R u7 Z710 7) 11)⟩,⟨(R Z1177 u83 83),(R u37 Z2710 37),Z4116,(R Z1177 u83 83)⟩,⟨(R Z1655 u128 128),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2029,Z3666,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3871,(R u7 Z304 7)⟩,⟨Z791,Z2374,(R Z4008 u22 22),Z791⟩,⟨Z1227,(R Z2800 u114 114),Z4143,Z1227⟩,⟨Z1799,(R (R Z3263 u123 123) u125 125),Z1799,Z1799⟩⟩,⟨⟨Z386,Z2256,(R (R Z3940 u12 12) u20 20),Z386⟩,⟨(R (R Z1019 u82 82) u83 83),Z2434,Z4061,(R (R Z1019 u82 82) u83 83)⟩,⟨Z1529,Z2863,Z1529,Z1529⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3412,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z635,Z2329,(R Z3961 u22 22),Z635⟩,⟨Z1126,(R u121 (R u113 Z2532 113) 121),Z4085,Z1126⟩,⟨(R Z1600 u91 91),(R u57 Z3110 57),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3525,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u71 Z739 71),Z2353,(R Z3984 u20 20),(R u71 Z739 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R u101 Z2736 101),Z4122,(R (R Z1203 u20 20) u22 22)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2054,Z3701,Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2061,Z3753,(R u71 (R u65 Z115 65) 71)⟩,⟨Z761,Z2361,(R Z3990 u20 20),Z761⟩,⟨Z1213,(R u50 Z2764 50),Z4129,Z1213⟩,⟨(R u50 Z1726 50),(R (R Z3210 u122 122) u128 128),(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩,⟨⟨(R u71 Z321 71),(R u11 Z2188 11),Z3910,(R u71 Z321 71)⟩,⟨Z798,Z2385,(R Z4015 u22 22),Z798⟩,⟨(R (R (R (R Z1468 u25 25) u30 30) u31 31) u157 157),Z2815,Z4152,(R (R (R (R Z1468 u25 25) u30 30) u31 31) u157 157)⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z3323,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩,⟨⟨Z590,Z2267,(R Z3948 u12 12),Z590⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4068,(R (R (R Z1046 u5 5) u17 17) u22 22)⟩,⟨Z1540,Z2886,Z1540,Z1540⟩,⟨(R u37 Z1911 37),Z3445,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z656,Z2339,Z3969,Z656⟩,⟨(R u7 Z1139 7),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4099,(R u7 Z1139 7)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z3118 57),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3632,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨Z184,(R Z2086 u9 9),Z3821,Z184⟩,⟨Z773,Z2367,(R Z3997 u20 20),Z773⟩,⟨Z1220,Z2781,Z4133,Z1220⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2219 u75 75) u105 105) u123 123),Z3922,(R u7 Z340 7)⟩,⟨Z803,Z2401,Z4053,Z803⟩,⟨(R (R (R Z1473 u25 25) u31 31) u157 157),Z2832,Z4163,(R (R (R Z1473 u25 25) u31 31) u157 157)⟩,⟨Z1867,Z3328,Z1867,Z1867⟩⟩,⟨⟨(R (R Z596 u74 74) u75 75),(R u37 Z2281 37),(R Z3952 u12 12),(R (R Z596 u74 74) u75 75)⟩,⟨Z1105,(R Z2482 u128 128),Z4072,Z1105⟩,⟨Z1581,(R Z2907 u128 128),Z1581,Z1581⟩,⟨(R u101 Z1936 101),Z3475,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z702,Z2343,Z3973,Z702⟩,⟨(R u71 Z1163 71),Z2692,Z4112,(R u71 Z1163 71)⟩,⟨Z1644,Z3158,Z1644,Z1644⟩,⟨Z2025,Z3651,Z2025,Z2025⟩⟩⟩,⟨⟨⟨Z289,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3854,Z289⟩,⟨(R Z780 u12 12),Z2371,(R Z4003 u22 22),(R Z780 u12 12)⟩,⟨Z1224,Z2794,Z4139,Z1224⟩,⟨(R Z1787 u3 3),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩⟩,⟨⟨(R u7 Z344 7),Z2250,Z3936,(R u7 Z344 7)⟩,⟨Z1016,Z2414,Z4057,Z1016⟩,⟨(R (R Z1496 u89 89) u125 125),Z2855,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3385,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z609,(R u37 Z2291 37),(R Z3958 u12 12),Z609⟩,⟨(R Z1123 u82 82),(R Z2487 u128 128),Z4078,(R Z1123 u82 82)⟩,⟨Z1589,(R u57 Z2924 57),Z1589,Z1589⟩,⟨(R u101 Z1940 101),Z3519,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R u7 Z714 7),Z2348,Z3979,(R u7 Z714 7)⟩,⟨Z1182,(R u37 Z2716 37),Z4117,Z1182⟩,⟨(R Z1656 u128 128),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2031,Z3668,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R (R Z2167 u74 74) u105 105) u122 122),(R Z3896 u12 12),(R u7 Z305 7)⟩,⟨Z794,Z2375,(R Z4009 u22 22),Z794⟩,⟨Z1228,Z2806,Z4145,Z1228⟩,⟨(R Z1814 u97 97),Z3317,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u26 (R u10 Z459 10) 26),Z2258,(R (R Z3941 u12 12) u22 22),(R u26 (R u10 Z459 10) 26)⟩,⟨(R (R Z1020 u82 82) u83 83),Z2435,Z4063,(R (R Z1020 u82 82) u83 83)⟩,⟨Z1530,(R (R (R Z2880 u52 52) u64 64) u184 184),Z1530,Z1530⟩,⟨Z1905,Z3415,Z1905,Z1905⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z2330,Z3964,(R (R Z646 u69 69) u73 73)⟩,⟨(R Z1127 u82 82),(R u50 (R u18 Z2560 18) 50),Z4087,(R Z1127 u82 82)⟩,⟨(R Z1604 u91 91),(R u57 Z3111 57),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3545,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u71 Z740 71),Z2354,(R Z3985 u20 20),(R u71 Z740 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z2753,Z4123,(R (R Z1205 u20 20) u22 22)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2056,Z3706,Z2056,Z2056⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292802 ok2292802)
