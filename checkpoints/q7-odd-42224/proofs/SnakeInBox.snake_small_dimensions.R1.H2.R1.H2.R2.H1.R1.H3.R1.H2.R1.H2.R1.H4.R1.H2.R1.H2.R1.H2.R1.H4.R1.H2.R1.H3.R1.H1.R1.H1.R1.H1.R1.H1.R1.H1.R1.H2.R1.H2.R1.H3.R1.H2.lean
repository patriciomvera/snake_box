import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2450453 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13087752250) (lf 155653) (lf 155653)) (lf 270240719472721932) (lf 6174711876) (lf 8389615723)) (node (node (lf 1187975) (lf 125358553464916) (lf 1187975) (lf 1187975)) (lf 34638710399027) (lf 12839492372788973043788) (lf 3244303)) (node (lf 17593863946248) (lf 811075) (lf 15772442787) (lf 3342687)) (node (lf 2617548835) (lf 1794255) (lf 7315693645) (lf 11275567144))) (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 8191327264458147414166) (lf 68726792364093)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (lf 1423172670715281452) (lf 8265136760400524181660) (lf 3326241)) (node (lf 981886983818403986) (lf 117111747322053) (lf 129757943210180) (lf 11543085063)) (node (lf 10773348923200854310916) (lf 14027432133) (lf 139104127393965) (lf 16912711804))) (node (node (node (lf 22541129293829) (lf 15033172035) (lf 22541129293829) (lf 22541129293829)) (lf 3691405347) (lf 119311307448473) (lf 8188182622)) (node (lf 10403111059) (lf 34638576148527) (lf 1008928926708908190) (lf 3178813)) (node (lf 6375596055) (lf 127008023060679) (lf 9076870067985174806694) (lf 14227767303)) (node (lf 6715398561535624495238) (lf 1827023) (lf 7382859856) (lf 138549740404776))) (node (node (node (lf 7379454317793297612932) (lf 138551887888456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1581239) (lf 14967070931) (lf 3219847)) (node (lf 30238650343447) (lf 35738356260897) (lf 9445746397716005126304) (lf 3260747)) (node (lf 53330676293657) (lf 119310502109321) (lf 4501501009324950700074) (lf 94568200896536)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 1859795) (lf 102266795671606)))) (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (lf 486421748125040652) (lf 990910679573217476) (lf 1007707)) (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 4501275802401721630746) (lf 139103053766869) (lf 3211543)) (node (lf 2147688456) (lf 1859779) (lf 55531981545509) (lf 3178861)) (node (lf 11476983971) (lf 1925339) (lf 7315497005) (lf 12886179904))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 12819226795) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 11879456905) (lf 1423205656064114732) (lf 53332690034719) (lf 3309861)) (node (lf 14832345243) (lf 117111478853765) (lf 56631493189671) (lf 12482723847)) (node (lf 30239724216359) (lf 15906480325) (lf 1957999) (lf 105564391079976))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 1499191) (lf 9150593986187708924056) (lf 67077592039486)) (node (lf 1286297) (lf 4228341791) (lf 53332690051105) (lf 3309885)) (node (lf 14966595743) (lf 1646665) (lf 136904835915977) (lf 15033171975)) (node (lf 22542605918217) (lf 5436448841) (lf 1007715) (lf 11543273516))) (node (node (node (lf 86321394720901) (lf 15033172047) (lf 86321394720901) (lf 86321394720901)) (lf 12953510057) (lf 16846119067) (lf 3285391)) (node (lf 47832446984211) (lf 4362567712) (lf 6913040483) (lf 3211601)) (node (lf 10625756967207516225552) (lf 8560262138234951729288) (lf 15906726059) (lf 10201096216)) (node (lf 129204361732267) (lf 6107586579) (lf 16712130743) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 96768634470540) (lf 51682885648454) (lf 16980599019)) (node (node (lf 1695919) (lf 138552827412566) (lf 1695919) (lf 1695919)) (lf 104466155389082) (lf 123709890928797) (lf 3195163)) (node (lf 50031738707987) (lf 42336097181701) (lf 55531914428452) (lf 3187075)) (node (lf 24741763391523) (lf 6241787981) (lf 68726792233005) (lf 1278031))) (node (node (node (lf 188423) (lf 13423370312) (lf 188423) (lf 188423)) (lf 16040583343) (lf 123709622509769) (lf 1153060609606910172)) (node (lf 7674638256168252833928) (lf 35738356244527) (lf 6376087639) (lf 3309863)) (node (lf 990879889489084556) (lf 7822338331541218279556) (lf 56631426072614) (lf 1597447)) (node (lf 56628540203047) (lf 15906480269) (lf 909415) (lf 11274936360))) (node (node (node (lf 79790579942186610048679940) (lf 16912449603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 34088551858214) (lf 6241869851) (lf 141303956119745)) (node (lf 1286277) (lf 106115691405487) (lf 53332622934048) (lf 3195205)) (node (lf 14966579351) (lf 44535120437257) (lf 128108474212521) (lf 15435874311)) (node (lf 22542538801160) (lf 5436416017) (lf 811059) (lf 13892943916))) (node (node (node (lf 918820095555379332) (lf 15435874383) (lf 918820095555379332) (lf 918820095555379332)) (lf 2040001) (lf 68725987057755) (lf 3178761)) (node (lf 118207768879251) (lf 12953460897) (lf 6913024035) (lf 3178845)) (node (lf 106113677893777) (lf 876623) (lf 1941613) (lf 13892780056)) (node (lf 102816082649251) (lf 14698602707) (lf 2039929) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (lf 1433647) (lf 122610110881991) (lf 16846119099)) (node (node (lf 2214731789) (lf 138553498501216) (lf 2214731789) (lf 2214731789)) (lf 35738222026797) (lf 139103053717709) (lf 3178785)) (node (lf 102814874558611) (lf 46734412128261) (lf 1062977070778040516) (lf 1277959)) (node (lf 55528357437477) (lf 7315497029) (lf 139104127639725) (lf 15033663584))) (node (node (node (lf 1237127) (lf 14227767363) (lf 1237127) (lf 1237127)) (lf 97318390276241) (lf 119311441666201) (lf 140754468831452)) (node (lf 5570256915) (lf 35738356211743) (lf 105784551419033653416149022) (lf 3244331)) (node (lf 6375612447) (lf 56630687899719) (lf 9076870068535266394278) (lf 13422878792)) (node (lf 127004935774371) (lf 778319) (lf 7449960495) (lf 123156577386536))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 12819292327) (lf 14967087323) (lf 141303889002688)) (node (lf 1237015) (lf 864796144299327662) (lf 141302345490593) (lf 3342663)) (node (lf 53328528793625) (lf 43985364615176) (lf 7449976939) (lf 16912449543)) (node (lf 15637749927) (lf 123709085524113) (lf 2023651) (lf 125355869110316))) (node (node (node (lf 385041) (lf 16912449615) (lf 385041) (lf 385041)) (lf 12953395353) (lf 68725987057741) (lf 3195149)) (node (lf 7895918115861830975622) (lf 1597507) (lf 15772459235) (lf 3244383)) (node (lf 8265006124671624773784) (lf 1695949) (lf 68726792478821) (lf 125354526933016)) (node (lf 1053944578930204834) (lf 50583239802948) (lf 16712016089) (lf 136351656640566))))) (node (node (node (node (node (lf 286725) (lf 109963645616186) (lf 286725) (lf 286725)) (lf 486421748125089828) (lf 14832804051) (lf 8389615707)) (node (node (lf 1302673) (lf 126458065109076) (lf 1302673) (lf 1302673)) (lf 67624193466427) (lf 12839492374438441812044) (lf 3260687)) (node (lf 2147688470) (lf 1614019) (lf 8634112179769926238370) (lf 3195235)) (node (lf 2885984291) (lf 1925327) (lf 7315693613) (lf 11544002604))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 9076798002144061571222) (lf 68727664902236)) (node (node (lf 10805715085) (lf 138553901154406) (lf 10805715085) (lf 10805715085)) (lf 11658900736126696767532) (lf 1826911) (lf 3178789)) (node (lf 981886983952621714) (lf 125907840344261) (lf 1892455) (lf 11543830572)) (node (lf 1368103) (lf 14832771277) (lf 1135037413930598604) (lf 94569274638376))) (node (node (node (lf 22541666164741) (lf 15033983072) (lf 22541666164741) (lf 22541666164741)) (lf 3691405331) (lf 136904298930377) (lf 8188182590)) (node (lf 1253523) (lf 34638576148511) (lf 1004422578034032798) (lf 3195197)) (node (lf 6375858207) (lf 7896134315035445444742) (lf 136904835916005) (lf 14228185172)) (node (lf 8486285992611741450374) (lf 1958095) (lf 901228) (lf 100067101294636))) (node (node (node (lf 1155085) (lf 14227767375) (lf 1155085) (lf 1155085)) (lf 1499305) (lf 16846151899) (lf 3227907)) (node (lf 47830836387863) (lf 4362584124) (lf 9445746397715736690848) (lf 3293515)) (node (lf 53330676293649) (lf 128107668971721) (lf 16040960235) (lf 100065759117336)) (node (lf 10994736881380318601250) (lf 5704933395) (lf 137455464104146) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 97318390292621) (lf 1761367) (lf 1007675)) (node (node (lf 1433735) (lf 125358687682646) (lf 1433735) (lf 1433735)) (lf 4501284809600976371738) (lf 121510733455517) (lf 3227927)) (node (lf 1777817) (lf 1613893) (lf 59930162274341) (lf 3195245)) (node (lf 15235080355) (lf 1053962173398220994) (lf 68726792429645) (lf 1278019))) (node (node (node (lf 1613957) (lf 136352327729216) (lf 1613957) (lf 1613957)) (lf 16040452267) (lf 123709622509781) (lf 141304224768237)) (node (lf 14026940553) (lf 1423205656265465900) (lf 6510338135) (lf 3326245)) (node (lf 10805813389) (lf 125907571875973) (lf 61029808136231) (lf 12483354682)) (node (lf 56628003282983) (lf 13758931085) (lf 7449960551) (lf 11274838056))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 34638307680295) (lf 1794139) (lf 141304224751841)) (node (lf 14295474329) (lf 4228309039) (lf 53332689952801) (lf 3326269)) (node (lf 10671579287) (lf 44535120453701) (lf 128108608430249) (lf 15033491552)) (node (lf 22542538801160) (lf 6510223437) (lf 1007699) (lf 13087637548))) (node (node (node (lf 95118293082253) (lf 15034081376) (lf 95118293082253) (lf 95118293082253)) (lf 12282306713) (lf 9224371956933029675162) (lf 3293443)) (node (lf 47832447049751) (lf 12953575601) (lf 7181475939) (lf 3244369)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 16040943787) (lf 13087473688)) (node (lf 102815948431523) (lf 14430150867) (lf 16577781975) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 136351925076026) (lf 1335431) (lf 1335431)) (lf 129754184655018) (lf 51682885648406) (lf 16980599003)) (node (node (lf 927837191354318982) (lf 125359358771296) (lf 927837191354318982) (lf 927837191354318982)) (lf 137451705688234) (lf 139103322218701) (lf 3244315)) (node (lf 1270064574955216914) (lf 55531042054213) (lf 59380406452260) (lf 3219847)) (node (lf 55528088969251) (lf 7315529805) (lf 110016824868412175078228012) (lf 1695900))) (node (node (node (lf 319495) (lf 1695811) (lf 319495) (lf 319495)) (lf 97318524526761) (lf 136904298930391) (lf 140754468946156)) (node (lf 1812127763) (lf 35738356244511) (lf 52232909938719) (lf 3326247)) (node (lf 2214846491) (lf 8412634141899923931268) (lf 60480052314150) (lf 1105987)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 7449927727) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 16913031292) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 34088551858198) (lf 6376087635) (lf 141304157634784)) (node (lf 1745053) (lf 106115691405471) (lf 53332622835744) (lf 3227973)) (node (lf 8191210140627843104918) (lf 43985364631620) (lf 1117020816129196200) (lf 15436144742)) (node (lf 2751774728) (lf 6510223377) (lf 679987) (lf 116559775957036))) (node (node (node (lf 918828891648401540) (lf 15436734566) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384601) (lf 68725718605909) (lf 3227913)) (node (lf 118209782145171) (lf 17248559281) (lf 7181459491) (lf 3277149)) (node (lf 123705863938193) (lf 876611) (lf 7315742821) (lf 116558433779736)) (node (lf 129205167055019) (lf 14430134419) (lf 17249018103) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 109964048269376) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468971) (lf 122610110881943) (lf 2072701)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 68723839311931) (lf 121510330736797) (lf 3211553)) (node (lf 120409073885339) (lf 55531042021381) (lf 129757943210210) (lf 1278087)) (node (lf 55528088969221) (lf 7315628109) (lf 139104127590605) (lf 15302099044))) (node (node (node (lf 1368199) (lf 14228676692) (lf 1368199) (lf 1368199)) (lf 106114751766673) (lf 123709622493385) (lf 8255299679)) (node (lf 369322658980085779) (lf 4362592311) (lf 123710025195735) (lf 3260715)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 8781695141208057757862) (lf 1695751)) (node (lf 127005338427555) (lf 909391) (lf 7449927727) (lf 125355600674856))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 16577454263) (lf 14832853203) (lf 3162371)) (node (lf 17044108140563) (lf 864796144299327646) (lf 141302345441441) (lf 3162443)) (node (lf 53330676293663) (lf 128106595147973) (lf 7315742763) (lf 16912539772)) (node (lf 15637815465) (lf 941365585509941392) (lf 2023635) (lf 126455380754476))) (node (node (node (lf 385055) (lf 16913129596) (lf 385055) (lf 385055)) (lf 16711688361) (lf 68725718556749) (lf 3244301)) (node (lf 7896026202252887867526) (lf 565315) (lf 15369789603) (lf 3277151)) (node (lf 8265006124671624741008) (lf 1679555) (lf 59930565189677) (lf 126454038577176)) (node (lf 1053944579064422562) (lf 6174711890) (lf 1153058410315186392) (lf 138550679928886))))) (node (node (node (node (node (lf 286739) (lf 12482895930) (lf 286739) (lf 286739)) (lf 486413501586505740) (lf 14295916741) (lf 8389615675)) (node (node (lf 1433745) (lf 136353669906516) (lf 1433745) (lf 1433745)) (lf 4501284810151336230954) (lf 139103322218715) (lf 3293455)) (node (lf 1677901832) (lf 1630403) (lf 1876069) (lf 3228003)) (node (lf 6644080675) (lf 1794243) (lf 8389501005) (lf 12215091254))) (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 9076770979996205891734) (lf 68727664902204)) (node (node (lf 11879456909) (lf 138555109113976) (lf 11879456909) (lf 11879456909)) (lf 1423205656265465914) (lf 53332690034775) (lf 3195173)) (node (lf 10805813403) (lf 112713432342661) (lf 61029808365639) (lf 12214255623)) (node (lf 30239321546787) (lf 15906513101) (lf 1067481769849749676) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 15301640259) (lf 40133852209157) (lf 40133852209157)) (lf 3959840803) (lf 9150593986187843240088) (lf 8188051518)) (node (lf 1286291) (lf 4228341815) (lf 1843297) (lf 3244349)) (node (lf 3468267126628559306774) (lf 8486430125394151096454) (lf 128108608659657) (lf 14362001415)) (node (lf 8486322024707362447494) (lf 1712209) (lf 901200) (lf 102266124582956))) (node (node (node (lf 42334217674757) (lf 14228774996) (lf 42334217674757) (lf 42334217674757)) (lf 1499289) (lf 14967070875) (lf 3252619)) (node (lf 47832447000599) (lf 35738289143840) (lf 9445746396616225063072) (lf 3342667)) (node (lf 10625612834976808763408) (lf 8560262142083443769540) (lf 15906726115) (lf 102264782405656)) (node (lf 96218878664867) (lf 6107619411) (lf 16712130791) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 130303739125901) (lf 47834326425623) (lf 8255266875)) (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 105015911211163) (lf 139103053766813) (lf 3277079)) (node (lf 1269787) (lf 46734412161093) (lf 59380406698052) (lf 3285391)) (node (lf 15235113123) (lf 1679437) (lf 68726792429613) (lf 1597596))) (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (lf 12819226791) (lf 119311441764553) (lf 141304224768221)) (node (lf 11879587985) (lf 1564735) (lf 53332690001951) (lf 3211559)) (node (lf 14832378013) (lf 125908377247941) (lf 60480052543558) (lf 12885426183)) (node (lf 56628540153895) (lf 15906611405) (lf 909419) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 16643981379) (lf 40134926016521) (lf 40134926016521)) (lf 34638307680279) (lf 6376104027) (lf 141304224751809)) (node (lf 1253509) (lf 4228309023) (lf 53332555735073) (lf 3350935)) (node (lf 12819095707) (lf 40136939708425) (lf 136904835899593) (lf 15301640199)) (node (lf 2751774756) (lf 6510223433) (lf 1007667) (lf 109962706092076))) (node (node (node (lf 95118293049477) (lf 15301640271) (lf 95118293049477) (lf 95118293049477)) (lf 1581225) (lf 1810525) (lf 3326211)) (node (lf 84023517438318590189256710) (lf 12953575585) (lf 6778806307) (lf 3260753)) (node (lf 123705863954589) (lf 745549) (lf 15772442795) (lf 109961363914776)) (node (lf 129204227498147) (lf 14698586323) (lf 16577781943) (lf 13893025846)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 129753983303820) (lf 47834259308566) (lf 16980598971)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 137451705688218) (lf 123709890863261) (lf 3277083)) (node (lf 1270064576834289691) (lf 46734143692805) (lf 130307497681093) (lf 10200743943)) (node (lf 55528357404707) (lf 5436448781) (lf 139104127639781) (lf 14228357204))) (node (node (node (lf 581639) (lf 1597519) (lf 581639) (lf 581639)) (lf 106114751783085) (lf 123709622509721) (lf 140754468946140)) (node (lf 3422740499) (lf 4362592315) (lf 6376087583) (lf 3162411)) (node (lf 2214846487) (lf 8412670172895966150788) (lf 128108608413863) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 663631) (lf 909359) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 13893173320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 30239925518358) (lf 6376087579) (lf 141304157634752)) (node (lf 1745029) (lf 105015911309487) (lf 53332488618016) (lf 3211591)) (node (lf 1318945) (lf 40136872591368) (lf 1117020815994978472) (lf 16643981319)) (node (lf 2751758344) (lf 101553310987325458780586000) (lf 67076786634802) (lf 117659287601196))) (node (node (node (lf 139271) (lf 16643981391) (lf 139271) (lf 139271)) (lf 2039977) (lf 53332555767885) (lf 3326217)) (node (lf 118209782210711) (lf 17248559265) (lf 106993846205060452603936802) (lf 3162463)) (node (lf 123708011454621) (lf 876635) (lf 8389501035) (lf 117657945423896)) (node (lf 129205167022243) (lf 8043744303020015894674) (lf 17249018089) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 12885549120) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 122609976533143) (lf 68727732019293)) (node (node (lf 2214731785) (lf 136354743648356) (lf 2214731785) (lf 2214731785)) (lf 68723570860077) (lf 139103053717661) (lf 3277089)) (node (lf 120409073868947) (lf 97926090784102505085681668) (lf 127558718603460) (lf 11274616839)) (node (lf 55528357404677) (lf 7315496973) (lf 139104127590573) (lf 15436316774))) (node (node (node (lf 1630343) (lf 14362001475) (lf 1630343) (lf 1630343)) (lf 864788446912512144) (lf 136904298930389) (lf 8255299647)) (node (lf 1237139) (lf 4362592303) (lf 123710025195679) (lf 3309867)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 9076843046387410583718) (lf 1105999)) (node (lf 127005875298467) (lf 1712335) (lf 131407344681134) (lf 126455112319016))) (node (node (node (lf 110512261243017) (lf 125357748158536) (lf 110512261243017) (lf 110512261243017)) (lf 16577388711) (lf 16846135515) (lf 3187075)) (node (lf 30238247673875) (lf 864796144030826654) (lf 8302034753247350751392) (lf 3195211)) (node (lf 35736342700049) (lf 128107668906183) (lf 7449960547) (lf 10470227992)) (node (lf 1400875) (lf 1728595) (lf 2056419) (lf 136350985551916))) (node (node (node (lf 647215) (lf 117661971955796) (lf 647215) (lf 647215)) (lf 1116998272919339160) (lf 12839366271999406669900) (lf 3162383)) (node (lf 1253401) (lf 581699) (lf 15772475619) (lf 3293535)) (node (lf 8265006124671490523280) (lf 1794253) (lf 68726792478765) (lf 136349643374616)) (node (lf 1417261) (lf 5704925252) (lf 2056315) (lf 105565599039546))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 486421748125089804) (lf 14832804037) (lf 1007723)) (node (node (lf 1695889) (lf 138552693194836) (lf 1695889) (lf 1695889)) (lf 4501284810151336230938) (lf 123709890977949) (lf 3326223)) (node (lf 17593863946248) (lf 1728707) (lf 59930162520133) (lf 3309923)) (node (lf 2886000675) (lf 1925315) (lf 8389500973) (lf 12483526714))) (node (node (node (lf 1155205) (lf 125357211287616) (lf 1155205) (lf 1155205)) (lf 11745452199) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 14026940557) (lf 11658900736126696767532) (lf 6510338139) (lf 3227941)) (node (lf 10537361549) (lf 125908377215173) (lf 61029808365607) (lf 12214919222)) (node (lf 56627600613411) (lf 14832738501) (lf 1135037413930401964) (lf 102265856147496))) (node (node (node (lf 40134925950981) (lf 15302418532) (lf 40134925950981) (lf 40134925950981)) (lf 3959840787) (lf 9150562459341049888920) (lf 7382745150)) (node (lf 1745043) (lf 4228341807) (lf 53332690051153) (lf 3277117)) (node (lf 12819112095) (lf 8486466157489704943750) (lf 128108608659625) (lf 14362402902)) (node (lf 1384489) (lf 53331750395977) (lf 884816) (lf 105564659515436))) (node (node (node (lf 1207006482650996740) (lf 14362992726) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 2039991) (lf 14698569883) (lf 3260675)) (node (lf 30238650327059) (lf 4362584096) (lf 1859683) (lf 3178833)) (node (lf 10625756950164884619280) (lf 7969930299079227113608) (lf 16846266603) (lf 105563317338136)) (node (lf 102816082665643) (lf 5839151123) (lf 16712130775) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 130304007577741) (lf 52232641372183) (lf 8255135803)) (node (node (lf 1695903) (lf 136353804124246) (lf 1695903) (lf 1695903)) (lf 138001260044443) (lf 139103322218709) (lf 3326231)) (node (lf 32437673615379) (lf 55530505183301) (lf 59380406698020) (lf 3252619)) (node (lf 124256223805603) (lf 5436448837) (lf 59930162339885) (lf 13423050824))) (node (node (node (lf 73735) (lf 13422362691) (lf 73735) (lf 73735)) (lf 16040452263) (lf 136903762043093) (lf 141304224653533)) (node (lf 14027202705) (lf 35738356244535) (lf 6510338079) (lf 3227943)) (node (lf 14832345229) (lf 125908377182341) (lf 60480052543526) (lf 12886007872)) (node (lf 56628540137507) (lf 14832738445) (lf 7449960495) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 16644595832) (lf 40134926082057) (lf 40134926082057)) (lf 34638307581975) (lf 6241869907) (lf 141304224555201)) (node (lf 1745049) (lf 106115691405495) (lf 53332622934096) (lf 3178821)) (node (lf 14966579355) (lf 44535120453641) (lf 136904835899561) (lf 15301927012)) (node (lf 22542538801160) (lf 53331750363153) (lf 811091) (lf 11543371820))) (node (node (node (lf 112711552966797) (lf 15302516836) (lf 112711552966797) (lf 112711552966797)) (lf 1581209) (lf 53332555817045) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 17248559295) (lf 7181492323) (lf 3342673)) (node (lf 106113677893785) (lf 876621) (lf 9224444023324234498218) (lf 10201194520)) (node (lf 129205167038635) (lf 14295916691) (lf 16577650871) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 129754184654988) (lf 51682885550102) (lf 16846250171)) (node (node (lf 1140957193) (lf 136354475212896) (lf 1140957193) (lf 1140957193)) (lf 137451504222362) (lf 139103322218653) (lf 3326235)) (node (lf 102815008792731) (lf 55531042086981) (lf 130307766132933) (lf 10201653272)) (node (lf 24741763391493) (lf 6241755205) (lf 130307900350637) (lf 14362574934))) (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 136903762043081) (lf 139105000063196)) (node (lf 5570224147) (lf 35738356211759) (lf 6376054815) (lf 3195179)) (node (lf 4228128799) (lf 1630279) (lf 9076870068535266394310) (lf 13422362631)) (node (lf 96218610196643) (lf 647239) (lf 7449960551) (lf 117659019165736))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 34088551759894) (lf 4501428942933745877018) (lf 141304157438144)) (node (lf 954848893111255172) (lf 105015911309471) (lf 141302345490641) (lf 3227975)) (node (lf 35736342749209) (lf 43985364631560) (lf 1925227) (lf 16644104312)) (node (lf 11879653543) (lf 123709085556937) (lf 2056439) (lf 123156845821996))) (node (node (node (lf 253969) (lf 16644694136) (lf 253969) (lf 253969)) (lf 2039961) (lf 68725987057749) (lf 3178765)) (node (lf 6715326495144419672198) (lf 1153027620231053472) (lf 15504023779) (lf 3211615)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 7315742765) (lf 123155503644696)) (node (lf 1053937981860438178) (lf 1744981) (lf 17249018073) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 13893107776) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 9076798002144061571270) (lf 68727731888189)) (node (node (lf 5435957257) (lf 138553766936676) (lf 5435957257) (lf 5435957257)) (lf 68723839311917) (lf 139103053652125) (lf 3293473)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 129757741859012) (lf 11275395112)) (node (lf 10773096719422698307588) (lf 3984911095072614285324) (lf 130307497500845) (lf 16644276344))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 3959873587) (lf 136903762026697) (lf 7449862207)) (node (lf 1269907) (lf 4362592287) (lf 123710025162911) (lf 3326251)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 9076870068535266164902) (lf 1695879)) (node (lf 127005875364007) (lf 1695943) (lf 7449976913) (lf 136350717116456))) (node (node (node (lf 6198790635083801870468) (lf 136352864600136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1107989974220062870) (lf 14832853147) (lf 3195139)) (node (lf 47830433718291) (lf 1581121) (lf 9445746397716005191840) (lf 3244363)) (node (lf 53328528744465) (lf 128107668906181) (lf 7449960491) (lf 92369177608216)) (node (lf 10994520702001000833058) (lf 5839167571) (lf 2056403) (lf 138550008840236))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 12839492374438441861196) (lf 3211535)) (node (lf 18143619768329) (lf 680003) (lf 15504007331) (lf 3318163)) (node (lf 1335331) (lf 1925325) (lf 8389501029) (lf 138548666662936)) (node (lf 59927477723173) (lf 50583239802948) (lf 1024123) (lf 12482797626))))))
set_option maxRecDepth 524288 in
private def p2450453 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1425c46818e0612e21bbc6e306ed01fe342807e8cfb19f403f466b8d0201fa003c66b000d199e33380069387158c2de465d876a19724b1c03113851b6e1da86da92870f0c4a14055805e0152460c309118105f62f5817c92bb0c0c4ae4933886e258a02cc44100b113d611f8932836b00cc0da41b3806606ca25cc30109e90c7e17d831e87ab0ee425c431d85f60c72029c02f00a501460178050867f00d419f433d806a0cf219dc03506750cc61da83d481df00c407740ed806203b202fc303066100de01b805e87b70ef41ed40f9807203e207bc03901ed071601d81c4838700ec0e141c180760702260c3c109810fd618383f486670c0c19945bd878616f2281c3090a05130e1e084c2868f0c141a34343860a0d0a1a2c305068903ee01c80fa80c300dc030495b8252256a49ec3c11279238e01c88e294270f041de8a12944316c449b4a1f938a189a50ec5eb068214da50dc3df143303942094a178ab2190250ac68d0d071a0c03f4949800e252434448eb89720ddc47586f68cbf197c0034a1389ba21aa508c31306a9283e0f68212941b11dc3114903815a240a505c4fb031d28260898288940f07ac14946938c2e0a4a331c1ed031d0b6e08980070cc61a4a16cc2db011a0b624f1c80713c5281630b81ef0525280e2ff8622940312dc25888ec8d331a6403f49ff89ee17ac2a049fd80fe059434cc67d0e221a62213c1ad0b6214ca210c4210bb6109a352c6ad0e261a924fdc5eb0682109a341c70d0d0527e6207853093ef117422f829493eb2034255880a866b0c0c19a49f387be0fe24f8c45b08b2107a4f7c5a911bd27b60fa829693d70f7c20a49e9879a171a4f3c4f70a6d27962ff862693c71cac04949e181b2128c21149df83d608424eec1eb031d276e1f284a5082127662ff86448cb71c4432d80068da71c3c36949d78a8a14da4eac0dd020919ce387867293a713fc2f143af884a109c1f884c080e30ebc03846e58dca0dda4e8c1a304bd273e2b88636939b0f3c1ab49cb8bc215024e4c31307f9271e23b83fa938b172c1fd49c381c2037446248bb853622ea4e0c04f134126fe2008623061626f62b8851e937703644dcc4a3085126de0728252936b08ec11a80928cff19fc03f49b389d214b24d8c0bf024526be0a78122935b15242fd49ab80de08524d4c07f0dce1c4433e49a78212040c024866087470e941d18638934b17742fa851a93470eac28f49a1879a0d624cfc3cd09a9267623684008dbf1b7c1bb499b809e07524ccc46d0c71265e2648102932b0c4c289499382c2040a4b7c0c112dd2646288898f8b9e0ff24c6c3131201262e189840093130c2c20049878bae261622189838a9a17ea4c0c04f021125fe326863892fb151c28d497b8b36146a4bcc32d0a3d25de0cb81d492eb0a6417146e18de619a61bb86690dc125ce03782168cc308fc06e80e1000e197c330867f00fe06a4160825092e3177c190842d081125be0a5812292db013c08248c18bba13e4460863092d70cac28e49698b8a0d4c2d483370a81259e1e6835692cb13dc2f583410a8a14f24b1c5e50a9205f24b0c1ad04a1257e018803304a9257620283308db70f2c1e9837700ce1b6c388867692b702fc22f811e8cbb02840e681d5043a01fc33e865d0d321b9c0b3804f07a925662bf862492af033c3ae495589ee0c9c2a2851c92a712ec1f8841e92a3033c3ca494f85760b8a194c3ed0811016602c832906d1253632e86db06ed252e274850e92931c4c32f494787a6171a4a2c5ff0c49250e2b185bd046208ac149417d868224342f0853c82f305e4041817c92830274173493f8ab21574286493d829e1194260493b87be104a49cc355013e0d4a49bc4e90a5d24d62e6864492670b1412949219242024c08b82d7052924860f3892092630c9c28c43ff87c211cc1ff492f8b621702496c5dd0c6d24ae1a084289253125c3ae49278ee62496069875c924713ec28d46dd8dba0dda490c2d50525247e44c829f0fad24760f5829692370b7414a42d385a20b4a488c4ab0c89051e14a8297028e244248cc2330125245e3c080c90ebd082610082090ab6078a48ac3d709c9244e23b84d4922308a4049490f8b3a146a486c3410bd61092485c5ff0b1a1892484c5d70529241e193851c920b006c181830506d10b4e1698092920708940a3809292030f7c1fe48ff8d121a46389869091fb167431946b78e261ada41dc83b003523ee3a1886501252006400872b00351aee38686ba91f309bc13987a891ef09dc13987be91eb17942a185fa91e70b1432248f18b6623be2d588ed80fe0ddc33f88eb8e261b72474c49d0c69239e1f5842491cb18542f148e38296030407b48e18b62170a46fc4a30c8123760a6846a91b715c431948d9835a14ba46bc16105cd23561f5841e80ab01fc02a867d0e2219c2469c52f0ba20952343c6d90cdf01fc337868691a30c2c1fe48cf82c20b92466c0d30f1d232e0728104919313a4463c1990a1d2316003807f0cbe1c4c33f4665800e198e3328662918710a406c825291831214249838a917f001c1bb86630e1e1b7a45ec3df07f522ee30286248cdb001c337866c917305cc0b68092870f0e1c00d48b7835a22d629788b38ba20942458c0e5082922be0d885b30a5d22b620985d304a522ae193840891530a64453c2af05c5) (q (ReplayFast.packedGroup 6 0x1240af810880cb13d40708a570cde1b941e5847500ca0c641cf462b90561f74315879f0c6e184c30882f310ee25cc00c8a6693a7272c214462b8fba16842cc862b10ee08fc3cf8a67003226dc4b0888f114217ac1f889d294db0424081804912c5131e26385c692671c8c4998a6c94fb0f8c06e80ba94f72194521c9ad14852456007891494f301240ea4a3d87c60fea499c2c504e224cc4128a3d047e26dc411843309ca28dc1e285c694ef006400b800f0e611d2e31a86130c7216842cc881f135a00643a54a3d8c9a28f4499ca77047e26dc4b084f504a2208c41480d9034624cc4c0881a94ef08fc429881d0e5a05640af866f0db226dc4b084f504a2208c19f882901b203fc0d1893312ce206a537c043021129b613887668e471c8c12482df04f9299e06880c50f1929364038a4c8e471c8c533881494d3160c4ca4a67910e1dfc157823f12c2228c4db889110f221443ac84f504a203640d181a912662184173804f01c229b2509c30d06b11c8e3918a13100e1d945338a4d935a2932533c64b14cd284e509877114a617dc30582af047e258427a82510ef603640d185e50c961ddc32186450b52128c2558a690ee9294e4d68a52942729bc5094a7580920422539c0c50e3529c606c84f494df0abc3258a5f11ae08fc15782510352068c27a80e101b2257c4b089b7108221a444488951266216c173804f14db057452b8a2f062a0d52535c3cb11d929a621185e10bea14e252fc8d710fd291e25183370841284e31a86390bba177c2eb86110c26168452f89ad148e284a52fc2af07820ef427088d710d5291e157801700320c1411f84f5136e258412880d90e261c440d1843308521504260808d0b79284e1578a4711ae284a523c2af047e26dc5234a2d8abe001c35e81e0935b18d431c86110c26168400747238e46034451348a98bca26b2391ca2d0e460de4043808f070201cc09880c502451c8e39187650576297c32588a894bf18d431c86110c26292c1d283b102620314091814f09c222a646b880c8e470abc39189750ec11c8e454872294b705844c04915802e006438348a9855e08fc4db89750faa10cc52d472394be245439188a90e55297e3b088a90ec923fe059811311fe03b248ac9150c96297c533c80d14cb0584531c2bb05cd29862f0841e94bf0abc52d4a5d8ae2171a52dc97511ae1f5a48aca5b049218d431c85df0bae184430985fb0576245452f880314ba202c0728257035a204447a898d101d297652e8a6102a2031407b4915930615242d283a9074a24541d88131018a25bc091893d0846020c1a3803706cd298631c8423083e238c1a2813111ea0ec42d24a5f847e0aec4db84f501b229744ba87d494bb18e42128423068a23d42d283a50762139449e813094b7202445487d2945b09245164a598c6a18e430886130b4228fa52bc2c5047e13d452aca3b04a1294e31a86390c22184c2d08a518032005c38b4a4f86820d9a526c6350c72184430985a11497006400b88009493006400b870e948f18d431c85df0c22184c2d084f50032005c06c8713060a1092522c04f12cd290e31a86390c22184c2d087e780321f9a51dc1a91475290637d83d4946b09c43fe495d85822572516ca2d146928fe00c80170f1928f6326864b104928ee0d289629473160c4644a378ae218e251aca310f3d28ce18a8400946309c43c44a2f876e1a1c19f4a2d944e1e12515c78314530a643c34a278f0622a43c34a258a8613dc511c51d0a360ea402f49c38b06171a4aec23f10a706a4128484f908221a43a488c48dff0be437f88c4909707ac3498018908f186423548438842108c2f58344907f13e42f148198c32206414a483b822e0b5c1484831846a08ec418483789d6175241ac4ed0ba920c61698093022e0a4229dc53b0bb214fa40cc11d07091f9e00b871a8f9712ac4ec47ad83ce07ac38180928e97005c398465d826e1972330c0310cc1006e3a5801a8ed71d6c3e547178e2e1daa3c6c7570f591d0e393878c8e631cbc398471b8e8620ea389c7470e251c463a987108e1f1c6c387470d8e9e1c32385c71f0e151c1e39187068e0b1ce43824735805625721c5c73f07151bfe39e86fe8d9b00b43664305807a0c1217cc73305f108c611889c2868f0efc1a34343877e0d0a1a2c3bf06891c0e39f8702867f0edc19f433d876e0cf219dc3b706750cfe17e833e867b0bf419e433b85fa0cea1c5c7350715006600c838a801f003c1c54017802e0e2a00dc84300351f2e429801a8ed71dac00d47ad909e006a3c6c7e700351cc640c801a8e2720fc00d47119096006a387c78d00351c36423801a8e171eb400d47078f96006a382c83100351c0e41b801a8dff20d400d46cd8e62006a1c2c38500350c16182801a85f30be400d4307860e006a1bdc37b00350c0e181801a86130c2400d46cb8d9a1b2a35fc6cd0d7d1ace36686b28d571b3435546a18d9a1a8234bc6cd0d2d1a3e366868e8ceb1b3433a43778dfe0dda03fc6ff00fd001e37f80068d3f1bfc34f46fd8dfe1bf2333c70d0ccd1bb638686ec8d0b1c3c34246af8e1e1aba353c70f0d4d1a2e387868a8daf1c3c36b46818e261a0236ec7130db9197e389865e8deb1c4c38546d18e261b42361c7130d8519e638986788cfb1c4433e46b58e221ad2371c7110de912e638384b88d0b) (ReplayFast.packedGroup 6 0x2b8c26b82df056a19143218b1b162a2bca58fc3fb072e0ff258bcae307be24041fd839708ff19a4379847e961f2c5433e86830de21bec1ea83df12020fec1cb847e95e7182c58285f115f616b432c867f0d06131458b44d789ae1a060248109014204141cf807915c62c7455b85c703a617140ea85590b62060434085d3047e091c1fe81b5004a1bd632f86ac8d030604571860b0d022c0437a8af30cbe00940cb84010736164a580c6ad0dee2c9c0da468183020f8c06e83fd0baa06d428586810d592bb656a8ae3160a0fec2ea847509921b742ae864089af2b8c58e8ab70c162c1457d867f15da2cac0818981021200fc0218a5709ae0914123865e89af2c7c341868d0cfa1b3c33f8ae30be2098432c84d701de197c45e890116022c3a26bc81b01b22b8c00283e301be2c441fe85d510460c2c274843110520d041b384d708412cae58e860b160a2adc594cafb16152c9e30582c5136e1914589cb1507a92c065718af509da0f842ea4aed95f62b8c58e860b160a17c42628a1705121962571c2ff05f60ff250bc1090086260455b867d0d9e19fc3058b1314ae2bb445e8ae312010a2656a8ab7163a182c5828afb0cfe1a4433e86c1142e174c17f83e315fa044c1558287058a2adc58e860b160a2bec33e86c115aa19fc50b82ff15fa0aac2e9869107c6044c1448b1307be173c33586d70d061a34077896d020a0cec0218b01030e14c413087e90fea1fdc3f88a958bd6151454a4a1795aa2c141fd83fd08ea133426482fb0b8e285c36e4b2582ae0acc1724b2385620b8a590c59d0c6d2c1e56a8b03156e19fc3358b110cbe1b5c027896d079a0d641ab83e301be0c3419f8b070ba92c7e3f1864f0fe52c763058b0d159e040a58dc15d05cd2c660ab814102052c5e36e86fb07aa22f41cb8900962b0f8422683fa96272b5457a445787c211bc2538456929325240774b0988aa2c22567c60b02822b3a588c67d0cfe1b3c32f83e307f60ff4587c397063d2c3609b81390c892c2e34c8168961302cc16d4b0789de1b72582c3bb07721902581c2ff06021752580cad50cfe197c1f183fb08ea132436e85ad0c812bb6081810915aa0e7c021867f0d061b4457a868d15da03ba57fc60b095e2b3a57eca870aee162436e4a878b8e170c1e58a8695f7182c1638af98b6a190a57acaf50ba609141238af787fa0c6c32f4af595e62bbe56b8aef13212bce0c9819b0cbe0f8c2ea850907f92bc656b851315df0c5c36e4aed87c60fec1fe8ae388ea0c7a496c92d0a3d019603287a70f6a1f043df826715da1e94571875f15de18e431a86110c2625bc2d087a305322b82577c1610f721e0431c86350c22184c4b783a30762139427081310866053c261496f8f6625ba576c2710f512b8e3af864d0c961ea43dc816115c20a642f985f70bea1e8c4d28ae30f752b9e308863695c71d7c3c08ae309ea1edc06c8ae70f5e0f3418983fd07ba292c2124aeb8b5214e2573cae707ba243457449a58b3a269431b4ae795ce2ba655187bc95cf0d04468836906ca02ac068803695cb03443854ae381ca264a570c2af05c92b7e2c086de95bb0ad4322496f801e006400b870a80cb01944b788a515b7099c3fd4a9b8d5e06d24b7c065153625ba56cc5b10c812b5e2b984eb0a1d2b561f0846f07f52b4e2e284cb0c8d2b462d685730b852b3e164864492df1fe44b7826110552b1e19185450a3125be3fc8813158e25bc3cf40a5837e06f40fd8213042a029411e4acd821a128c2354ac98a1e073427381a30a7125be409896f0bda2b224b7c81312de2b22565c08d010608f2564caa3114125be43b8ac90c22184c51b806f0262299c062896f024606f40a6825e959321dc31b85990b4228dc53384ff037a063c2f1820d08ce04c2563cac10fb92b1630885950c6d2b0e533879e95830ad44ba47e7801e1f9a55fc639157b15c44704abb8346036412f4a77903e29da55cc54110e529260078a48956f00c4017810481eb03d42124ab58b5214da559c2bd057e19aa557c94d0dcd2aa6027878e95372a6c0328aa904ce2aba558c96f02612abe13887e295532a941338aa8955b182c15a8910955705843cc4aa98c7218d43088613056a2a9c2d089750f852a9e3f68019001e005c3a14a9b80ca2a6c552c2670fc12a6e32680651536099c3f140f581ea130420f4aa3856a2a7254dca8d04ce2a6a550c60b12212a7e27b85430a352a7630587229537192c3f98161056a0b9a54cc9110fe12a5e29b853d045f08bc2de4a95868213dc4b28537045e16f42b1851a9527160c4f44a9188de11d43724a8f856a0b8a546c2670ec52a2e1e284e095130f3c1e38874950f16b436e4a4b866e0d4a391c5b10c850196391806514962292542c66b15071b5c19e4a81835a13a42984a4b84e220b2032c72300ca28d44094933801e292a211c5490a7101963918933058a108c0324a7f8c2618d2032c8850efa019444b860b10ee18d431c86110c2628dc1d284e1147f128c3224a37801e28fa032ca59146e019252cc8770fba26b452c462b80fe1a0c35e869503c2044c1454423910a1df4415864f112e182c11f862b00ca15c42c18637113a177c2eb89b712c213d41288645111e228406c81a309462594224842290eb129c25788ec80cb08fc305885310ea1d5442686450c86129c2d68065073f))) (q (q (ReplayFast.packedGroup 6 0x28ec12942898efe221c305828905922b3c57f8b0d0c8a226408384a3096e013c26f889108622182340c6a303410a2643c875915f61a0434186fb0cfe182c4168b2b15f621e4340882d10a20a2450b4af582ba19aa55dcabb020d0a060468281110d13ce27d8308873b13ec28f42b1873a019a140c77f102a295443c88510eb22d5c3058afb056a0a045b642838086066c0ea428196ae295459a816109ae2ce456a82e702120ac4140866f0cfe0a0c02185d50dca2bd42798b0696e703443b54b718b5228744484b6f83aa06040e94b6d961e191259cc16116712dae0da81d28cc308fc3358661035209525b4c5af0b852aee55d81d296cf080c103819700cd2afe032808d0efe221c55f882d102a21e43ac85f1163a194c3058afb0d021314341867f0df62cae59582c504c21fea5b2c2c304a52d8e0da81cc96bb13143294ac981b6040a55fc065011a17c4529c2df0ca9290e2c085730a161b944d4c66d125b0f8c1fe40a58b86171c10f801793520cc2007c87b0032003c00b876a811b019405288090ee602343b9892d1042182c31c857110c621943a086351486184430987d30fce0e341d1859b11020664529887f09c2128c57d81d51336144c322804300920c741648ac8925b21945218ac10fa502e630987e6811b202405c86370c22184c3f38809011a1f4c56088210c9e21fc5298881125a0c2c19189c110ad023631b86110c261f9c2ee8809011a2084327887f14a6220428f83ab05e6085a529cabf10c620e40ea80430092294a55fc39f157d023616f87950fce21940378131018a0344091871b011a020c11e8b508173218c41c87410ae202e44408ac50b3a166c3e987e708962b04410864f10fe2bec57ecaff150d02e62b888630e8202e43e98ac1033220845ae85130c9e21fc57f85c713362cb41e583d3063a2b26369866a817315c443188390e8207f42d0859915f602e4410864f10fe2bfc3f3844b150d2afe43188390336294e52b89f584c21fba3f3c8650fcd02e657d860b0be20b7c15a8aa30cb20b9c58d86450b8e2b4426281570cfa1b9c05c899b0a260e3c19840b98d061bec33f86b70cd61abc36b860b0336064c52b8665036a078412381d30516013c07f811101720cf420a83d4814b02944fa87650c721dc431a8a530ec22b043b38a51071a166c3bc819915a22afa528c6130c221dc40078a50957f1dc45298b5d0c6a184431c85710c161dbc38a87690b4a171c0ea8b530746027c32284a310ea13843bb49f5814a2bf440386350bba175c3088613126618e452683a30ae2166c3e2880f03322afc2e1899b039a143c40885a91006068c2e78ac90a820cdc1a0835d101613944fa841096c318443098a7696bb182c163864316b3087c0e64afd8c162c1458e8ab715f61a0433787010cfe2bf459582b50c7215c45ac4b2b95c62c143228643162a0f542d683df16552d6655b866f0dde171c50a83311616260257ecafb156e2c743058b050d0219fc5718ad5142e2bf40b082890e971d2c3e344d782c20ba2052c06509ae02925aac2cd059619fa052c765014a1ff4327880d16aa2b541cf88050ffe1ca45ae85ad0b6a2d6425781590c8a134c5798981020604242e485cb0b7e1b9436f80db00860ff433686d3063e2d7e0c9850e96bb190c2e185fd139d2d6640287ff0e52201c54385710c6e17f430886130c86191449985ad071a21d25aac7fd0c9e203456a839f16b21ff45aa82cb04c21f825aac7fd0c9e203440287ff0e52201c543867f0ae22bf431b87c50c22184c3c38b5516b70314068880096b30564558c13f020502963b28b5705be20143ff87290be2196426280a505ce055c55885710c6e17f432286430b6a2c3a558c5c70b8628542d685b50cfe2c3c36e86090c8902965ab82df100a1ca415682bb057a0afc3f08b59100e15c431b86130c2224cc1c685fd0bae1ca4402867f0ffe1e1c58786410b6216b440886dd07c20ff418580a50f8a160c496880e814b02940378ab104bd2d6615e85c70b8628542d8893896af012458bc15d021124e615f82bb156619bc35786ef0662013c4cd81d3030206d226bc06509ae2c5c49c4a518ee218443098a5092731d9c327877715aa1d9c327877715fe2bec305876f0e2a1da43ae8b530c8a190c54e8aa10b5a2a1c5a585710c6e184c308877b0c9e1ddc3b8876f0e2a1da427f8019071a1b7c43a86d7067e2d543b085830ef224b4563830b12721db25aac2f316a12a1e2e38a8707a619fa5a9c2c504c21d8a5a8c97300312c5e15a82df0c161dbc38a87690be219642628aa30c862bec2d682b50c160b9c5868645162a2c5c5878b4f07aa25041f186f903aa074c34586af030206d407684f4969f2c541fd847f963e11fa010c1cd0042074a5a6c17f1697031406887169693197c332867f168f16bc36f4b03960608fc3f24b4588de13425a1c031005e041a26bc4d700c92d061da83bb0b892956159815705cd28561c8838f08010ac655b810302120b9c02182b1142a295259fc9cf0b8d2cf618383090bc52cee372894d0cda1b3c1228835063d2ce615882e6966f0ed41dc84d294ab174c1ef83e301de0abc52a4b35879611d42e38b3387321002598c04f079a074c10f85c4965f273c2e14b2d808600940ea4185830a0732595cb1f0db92bce1e58475099d135e3058ab7163a) (ReplayFast.packedGroup 6 0xc6c0cd8990969b06d40e74b1d8ede1da43028ba3021e189431385870aea11cc3ae86e50d7e09843b18b4b15f62d4c11f8b0182fe0784142410f8eba043c2b886210afe1de45bc86ab89f62d2a087c6ab0eba0a745a6810e859308fc5d6410f8ede1da43028ba30c4611cc37286bf15f6078435986dd0e2a043c33682c90ede1c542e3867f013e0f442e1802103aa1db42d881a3033600943bd8779120225943ba42c995f60b245678645153a13d409e81b50516174c1fe802500460742087c6051746188c239800115f6253436786e50d7e1b74002824707c607841fe85d5021e171c33f809f07a20754284831e821f091c164810f05151aae30285ad16a6190a163cafb0dca1aac36e8b1d16020b1a5d8c6050c4611cc23b8ba3058e2e2c5c14baf858a190a5d6c2c505152e6627d8b7a967703140688b7b09f61cc2163c6dd0dee1b943508b1d167205a4163898102060424322804307aa0f7c48080df16752e3e3a4884111d9294e0ae82e881b7019452980db104218145cc888104c21fbc11f8b8f0ae213d416280e50c862a74128887d0b52220c0d189ff09ee2dd419b89678a3e215c18583e9809e0d52088c741035a06a44418a2f16ea259c42b40bb847e010c07f866107d2044405d4b9f847e2e7c4768bab8352074a5c7c82104c21fbc11f886310721d043028bab0d1e0b1412881a5171d1a3e3028623047e11e42388b9f0d1e04225d5c2c5175316b43214b998afe2e645af8b8e8dc31b8423e4b8f95f620844318741163a2e3c43188390e82042402189a713e92e662f8861b16b91a3e26685c681b7181430d8ba301b6256431286270b0e15d423985f10caa2ea45828ae3129a1b3c37286970d1e2e645d5800100862cb4010810507fa240409a85d301de044c127828697571aac5718ab7175619b25ccc26102fe2e645b74bab800a0f8c0d083fd13360c7a5d4cab71302040c0848b05174f010c57186e5129a1a3c367831f07fa24042e983e3173e03bc09f8ba582760a1a5cfc0490086285c16182c111d92e6602480431732295c3c24b998092010c06280d114ae1d0a5cac799018a034400d4b01809204245b781d503a602840d085c5165a16c41fe85d316012e260248104970718145c08ba317052e162bf85751661198611f8a17058619943304b31972a0e7c5c481591661036e3028ba301b614145c28b99173d2e8e23d8ba18b0a188a5cfcae30c0a2c1414e8b9f0aea188420083fb07c20f8c55b86e5129a1a843678ba1172f01245b78b93165a2e5a5d0c169172604d44b64b9f95c62adc3028623170211cc5c585af0b8e2ddc36e8b6f0dd22e7602783308b5f2e0455b85c316ee16bc2af8245173704dc099828a97331414302847702b2057c31185850aea2cc65ca8b91156e100456a8b30972b0ed41dc84ce966323b44a68b310d9e2e4a5c2c5050c0a2e142c285750c422e525cbc65b0d4606844cd4b9597220fec5c383e10d9e2c144a64b9185fe0bec1fc4b8995c62b545c44b858c0a188c23b847b17022e0a593c5c713360cc206dc60501b62e145c885850aea18845c6874d108a21b437286dd0d661bdc5ca8afb161a2c2c02480a103a607542e281810b6206d411f8b26972b2114436894d0d9e05640af8281166210045c9cb2d063d2e463a6886d0c0a188c23b8afb161a2e3e5858b8b8142171a5c2c6050afe188c23b847308f62e045c2495f92be1c925c2cb5f156e2b8c5bb40db81b62e142c285750c422e2c5c6c3e107f52e2e422886d171325343678b87930204242008043063d2e1606d886d0c0a188c23b847b17072bec5a1898102122c7402480170b8d036e302857f0c4611dc239847b01b62e061da83bb0b81036e5af8b4315c6036a5afc4ed16bd2dfe2f88b7d8c3619525bbc5c70b8602842d78135026625b4082833100862dda5bdc5710c422de64c4851e96ef1bac332824707c602ea2d7c16916161a6c2d786dc81b726040818109008601242e385c306621bac37486e70cca1b7406d85af0cf9294e2f8861b14a52dd627b85450a35295614d860514aa0ba40ae8b230c4a189c2c2857508e62db65a08b39956e2b8c47647cf8f9e1c843e488ec966b234428f428190da21143a688ec80cb019404682810f4d2bf631a8639158a184c2cd896e95db0fc42f145ab8c2625ba140c2810f8216ac3d48afb0c161eac38e87b10c6a18e430886130ae225bc1d18aed0c8a128c27087b9094e2bf2576c2c5125709843d245ab8c7218d4308861312de0ad42d089750f450a063da875f0f8216ac3d4864f0f721ea43e082811256057c025810892570f3457f8afb0e3a24ac13087a5058a13d40728a9d01fe28bc1ab492b95f61c743d883cd0c161eac4cf84d308ea21d42d682610c860b143d2428195aa2bfc57d87ab0e3a1ec43d7828107a6057c2698103094612ac06c87b7150e17142b885b10c6e1ef42ef85d712550a063d78aff15f6182c38e87b10cfe0a0413087a5047e0b1427a80e515da2a7432280d90f6e0f743de84a3157f17ac495428195f619ac3578109020601541408003047e0b141288a9d036516ae3af82df0e3a1ec42f8860b15f60ad458e86590c8a131458d8b0e851316ac29642818cd60154345800100462404077408d957e023440a828105112cae583866512ef010c4bb4b07832206940e64a1784a2)) (q (ReplayFast.packedGroup 6 0x1b5419d4b1d844e2c72591c11905292c760c481f696030cec36b86de8d0f14bc29681ab0d0e0cea578c409135300ac199498f8b9a190a159c57b056525a61f283e7117d24e60fa818e89671b7c259866a9227038c06f88c491e30904121865e90db188c30086030dc920760d681d28ddb12ac32046cf8b1a231a35fc5e7086617ea355c3130d4714342e783f88d2f0a1c059855b850a0a1c2ad81130d2e1b9203ec79d01a201f2347c78501a21d0a330c0f307e6243230ec3d302be244a26fc5c70b860f4c1e588f088fb0b14550444f931e14321b7c23f058a2582163c4e106c6137a161c869171d04ce30280db88ee189a03ec79d018a1c4203ac0750eca019406d813300f906162c38944826720244a281330b960612099c809128a15d43ff862708f611cc40286690df611dc13087e10e522ef203ec06500fa172c03a88090266061630e83fa826701d4032876501b620243fe88050ffe1ca4087cb530b8501f603a880900ca1d9406d862708f611cc31287fd14a620143ff872900fa1f142be858d05d20b8c4bb894d0dca055c36788ed043a074c0e6804f03222e4c4d4407d80ea0194404876501b6189c3c3847b08e618943fe8a53100a1ffc39481fd0aea2534351895905d20b8c0ab88ed16b608740bf802100f9036e03a880901b601940878b1d0eca202409981850f890b0619b8356856713ac4634185900a1ffc3948ba30b0e188c2e385c308ee11cc1e2880d09c2128c2d689d90dba09843f08af116a904ce404876505be2e8c0fe88050ffe0a8436386c9026618842ba8b8d0cd104ce3768133174620143ff87290c4611cc1bb8b6915e21a0c1b883310b8d04ce5d18477170a2832087c07500ca20240878b1d00ea1d9440487fd0b8e0f142e188050e52036c0328ba30c4611dc40684e10946191415e85b116ae24e2087c57f16fe203a03ec1a1039901d6032807500fa1dcc087876f0ed2181431285850aea161c1308763047e2574313875d08e60ddc5a582c50d7a2c02087c10f0ee5044609a814109a101f63b9876705361814313847b08e601f431240bb856604cc172407d8ae21d743b3829b16461dbc38a87690c0a25642ba858705d20b8c3bc86e505661a5c35f866f0d56027459a8b6f03c2207203ac065058e21b4161858704c21fbc2bf88810b0a15d42b88839030a02ec03e8049020a04240e980dd01ca02840d181ad00ea21f44418b2d09ee2dd42f5896910ad01f61b982df10c620e43a08111161601f40d480208223218c41c81090086295a05dc3730ae2218c41c8741073e2e7c160839f06e608fc43188390e820dbc05d810503a60394088436f96de069407f825485831d04431837310720e7c5cf84a709a106162c2857510c620e43a0862106de0614024810503a61b84127844d13b106161b78373047e0b7c3028b9f089e11442ea8287030a0b04585436f86e611c41cf8b9e8587181413087ef06e608fc31182df10c620e43a0868f15e20b0c2e383910dc2113c2ea8b29030b0424081804301ba198451d818485872bc41ba836f16d211f416186f295e301245c5810885871a0c16180e114e7010c082468f84c21fbc43188390e822ed4347486d858e01942d78820906b03445394245848a20d22d7c29b151d0b1e03282c710da16ba03ac07516ed21b62c285870afe15d42b882df0c0a2adc5718b3b16620fec20085d307c20f8c185886d129a2d943678b9690db21b4578851e96cb100436e8377129a1a6c35e86cf170e05a403d837117360c7c00181e096772b8c2c285870afe15d416f86050c4211dc2398b0506ee19a459d86bd0d521a5403c807700922dbc0ea81e10342207459683fc96772b8c55b86dd16762d9434d83fd02d2174c09b813382660a1a5b2cae30dba1a6c55b8b3b16ca010c0b4813502092d965718ab70dba253459d869b0d9e05a41b8831e80fb08fc03e8b6496f313ac2864b658582285a1b9c23f01c22d921b8c96d026a2602161c37306e208fc16145af85be16bc5c08ab715c62ec25bbc04916de1a060ea861f8cb61a02161c2c3142d16be1b986050c4611ec239847705be2e0c5c585ae858f0194163861e967704240818981174d2bc61dd83b709ce13dc296887094ab1b7c276866494131c643c588ec903b174c1f18a08858f181452a857f104e0b1c3138b3b0f110b1e52a85870afe1cb440b881d0b0a15d4302847708e60b1a30fc0650c0a189414d862308f611cc23b87890e5a205c40e8b83018a0344398817f16ed036e06d87651012019430f8b78943f11dc4f2461f95e2187c50f85850aea20143ff872908ee187423982610dba1f8437b8bbd976e2be4024810501ca0f543228bbb849e074a57cc6dd16aa2be44764bb7961a2c9e070810295e3187c2bf880f16f6139c27b881104c216c429781ad0fc1187e4a28bb315e220143ff84770c3e11cc23d8bb70b8616b42d886df0dba1ba45dd8191164e2dba5ddc7ff0e521a1413087e116562ee61f182430ba92ede16f88050ffe0a843638669176b16b42e14af195e22ece4e2862295e30b7c40287ff08ee11cc23d8bb303322bc40ea86e9164f01245934bb385421b1c568866897330af41714b7f8f0e2e645ad4b7996fe01925a9ca530c4a18a417482e30c02180c23d8157044223b258ec5cb0c3e0fea06dc06501b61dcc58e8b7e9323) (ReplayFast.packedGroup 6 0x5842684bf788ee2fda61dc2bb056a1f8430a87fb0c2e186455385dd187630f462087f5064626f45014c4185760ad43f086170c322a9c30a87fb187630f40b0838d0e4a1f9415e8a030af2134426a8875187f027c0844c3d88da11dc4b887ee8d1b1a0c34680ee98770aec3f8469985761fd20b3c69902cd2f7e49a896093bb13fc4ee4aeb83462baa423c11b108d029601980a496972b8c5a54a0985fa282208ec011023924e62808938979f00ec01e853a97830efc1e1853a969f12ac5e04b1195c62c4257ccb0515f102965a080a4961f0ee458749ef8bd627ba26fcb4109bd2d2e1dc8b4e96930eec5a44b01805e2f7a544c3b9151129ae1dd8bce94030ed453544a587721292462c0331189244e018891289670ee425946ff87722802366c6cd0dfd21d61dc887494130ee4580496985fe25a23c8c791141102360e3808c81eb17bc07a4a7d848629f2507c597141d047630c811c88af182422b4ac789ee2b1a517c035145d20d60698834946f03245a549158fa22452499c807126521de43b8a3697db185c5f64347807a0d1a1a2c03d0689204e01f881285130f841f1866d051130e60c481c285131b64372833b05112f7e024804317bd30de0f78296986b16643194c03879a0d4a40cc14d12b51afe0d686be883b0e841ed441b8b3218e21b3c41d08360d9a08ec11d002a002c1c4881918060a5a580c4ab094e2c02619c5950c650d0e01e83429863127c31c4c2f8b622fd2616c4ff037214e2615c313089d30a61e7816309a9309e25589110b961042612c02b00bd308e2ff864098431e6c0688c0c983f03543874c1d81a21c0a60dc3f50bc5306606380d50e2d305e44080f981a61e6a060c0c101f127be1a08a1d13de107a2ddc2bd0b76190a60ac5ff0e45304e069870e982303443984c0f86162402606c70d018a1e6a605c615052930265a5875c92170a7c485433587520cd2603c8210c9a221a54ec2c51539301620480c70605300e11481f698031cc4062878897ff2d5433f8bfd895e19125fdc82117f3034c3c44bf78fde052e069878481f3052c07c435d8a720d742a04a498f2629225fac339095614b45f9c5c90c812fc615d864495e30fac215848f15e12fbe43b85950b3628da29fc5eb0a960d0429f40db88ee271c5d985cb16f6036a51fc3dd0b9628fc2354bed8c2a18640074beb845208b40c749a38762268a5f4ca3504a92f9e2e8850e97cb0f342674a5589d629524ccc57113312f8e357866a970b05c45c2480b92ca202a5c2c16b01252dde04f85c6956b027c04e84d2807f00fc5c2457d8c0215f43124a4d8afe2512462c1a9034a231251ac1c902091cae0a880f6807f00fc51a46bf81ca0ce420a85d304a900fe13387e105762ddc404803f066e1cac4018a4d04ce1f8435f88150bfe1c8c4088341101624b607289ea807f1afc40a85ff125a202c2f3872b100610dc01f8a3f083d00fe496880b0bc21afc40a85ff0bce00fc55a4be188ee13425efc8f10cfd24b613387e1149a039401f86bf102a17fc39188110bca095c0d1892c97bb174c20a4aa587d610bc2f38bc28e57099c3f082bb149a2a94404896d0d7e20542ff8349149a099c3f0872b01b2039440583eb085e28fc4214aa5949a013c01f8aa503a62f7440585e704ce1f8435f88150bfe293402781a3035a204432185a90a7e14e419b84f71422203a5eec2670fc21afc40a85ff149a013c1a4872b08160d0c0e981a3035a20442f2892d8a7e16a4321403f949a099c3f0803f10221524401804f125a074c1278104978f11cc4764bbb9776041a496ca4d007e20442a48803009e099c3f081d30352150c407828316de1ca43ff880516360b9c0ab87870cfe2f1c32f80d3125a202201fc2670fc206b4526803f10062f6e02781d2820301240804bd98e4617344b0403f8a9a203c27486bf102a15fc13387e1035a074c28685310b8e00fc1858337078a17e41b34bd782c623b2252c4ad094a23b25eac5c90c452f4e15e82bf11d92f462ba86010c492f3e2da85ad11d92f361ee83fa936716c44d94ab58e46190c55a88109537074c5b78a9a97970a7c1714bc98bda06f412f4bc78626034c4044bc3884a2f0c20f4bc58b6a2a1a5e1c151170f02f407b46bf8d7e09c43fe8277170d2f0617386471222056c0b185b50b5a18244768a8714d60e6c2674b87901a1d940b08b868cef165454f40678cfa19dc0334bbf879a134a5d3c607174d2ef61ef841095bf15cc56f4bb187d610225d3c60911d92e7e187835297371d940648786972f03642104b8f89fa178a5c1c6090c8129ae1e98a6a970303944db85d308252dfe1e685c496cb160c2e14a4d84ee1d92513ca4d0f8926362e586ec8d7f09c43258b7f0d7e2e0c40446bf944e110c401864b17021afc405898d16ca203a513cb810c9617ec3fe85e90fc2175c5bf8635100e124c24b8485126616645134b83887a123c5c14b81970217e45bf87fd0c96201c31a86130c2224cc1d284e502aa2e1e1738aa585762a925c2c2750f4d2e0e31a88070bbe184c3088409075224ca5bfc64b16fd2e0624b878696ff201c31986390c261844249893296ef034c3c34b65900e2d94309861116a624cc249863896cb18d4319848516a52d6e247864b0c692d4e40385950b3624ca59dc0d90946210a59ac5e7085e2352598c65f1653)))) (q (q (q (ReplayFast.packedGroup 6 0xc6443a4c7787020e0c1bc8a4911d231dc55c8807047e094254cc2bb05ce055412483bd07822a6426e810b038a0b7c640c1c704f92a661c0838306f22a6261ec7710192030c08f49e78b962b622fccb5f03690716138881f038a17e443d87d1134b0a7c0c245f984ce17e4325886b04e2207c3f688f714ca1dc20e2c2670bf2071443d82710be2024404787ed05ba279c43981ad06de16c44098615052a269449b886e934b256c4d249e78bf2071c2fa8c3c838b09c440f85f1038e024413387ed1902279c0e2894f0e7e0e04047808707060de414d8a491026031406887030f5a282a640c271103e186c04381c7012208f42f8873f0702023c1c1837910de168c2bf88bb10263204524483b818a29222fcc38107060de452482670bf221ac138881f0fda0aec46b883a8bf30efc1e0826704ee17e443385e70866323c20f45f984ee1dc413882670fda207c0e38c97088617e442a8c3d0d7e21ca64bc2bb077a0f044ef84e2992b06240e04c8f877e023c1e08c8e992705540324c9198d626dc43349e78a86279a647c42107e603da646c2bb119d317e1df83c10bbe175c2fe86151222201c4338c5f09e9322e1c083790192033c2504c89811e256c14a4c6582c23192530ca610a81321e06887ac990b058c3374c81842e084c03680c50f5931fe0d682569573175c2ee83bf0786068c0d68ab898f70efc1e185dd0bae150263cc04f10a931d641983b304aa095c16582cd18e72c040824c71881a14c2635c3bf07820f0c4b0825104a621cc0d180d9123131963b888f787020e0c1bc88f6866b0cd45244c5f81b210a2527c46d07020e0c1de83c106f22834527886a987b0efc04883c30bca14dc5e084ff03813076048808f0522098c16e49e7877e0f0c2f289e697ef0ab41714a99892e2922527ca4902ea13824e9c24301ba095248ec1310232307248cc5eb13a523de0648a4890db08fc62f483b81921dc21b5c49f091a006219ac64f02ea125c27042598c96125c31a40a98a922872042c00d123a07ac6388c7301a6096411284ff13ba31ec642883b0be202143d487bb0f6a1e941088215031e0cd41d281a311ee21743af80a90576095c12880e50ba61edc52789c90f5d021612c8225107631fc1d2800d123a07ac6388c7301a60cd44ee8c7b09fe31f4108818f10ba068c0548277010a20843b38bdb1036293c1b58823104a0f7c4e34085907609dc0f58c710422089427f89dd18f6096463f885d0152063c0d183a5001a247463980d3066a32144368763010a2f6c15687e9140e0dac5fb87f290db089463f82bb010920ee1128c8518f62774064827c844b07ac63880d318fa09641c68225107624644368c7b055a281c2ee85fd042a21740c78571012a068c48181d30c46170c01785b11052220c42482bf08e629aa481c8e10f7921b663881eb044a096463e861b01a631ec10a82670ae20eb41d2865510da240a4efc15505cd21b62ff872311060b9c506815510da2252481cc151051089600981eb18e231e412c801303d631c454c89df1206089448c8215022e320254cca9918fa07ac6388291022e24643d487a5057631d254cc1c7044b004c0f58c7104222b2c425818f0bba0894149484b8446071212cc1eb123a0064280818f109631c461e811704b231aa436c4e109462762431c19b0636319a042cc7b13ba13fc63881eb010a2176108818f044608f2042c00d123a07ac6388c7301a60cd463e80af190a31ec4ee808501060b74503884b0bfa0e341d28211012a13fc0bf80a9031e068c42e80c90ec609f44318bdb0fd1218e527836b1531217642e883910c6190c06482570b6a09f43b980e512c621f45278c6510ad2176459857f04ae217417d850c90bb00c432183bb0b6a2174535866f08e621b242ec13505cd02be6428c7b13ba13fc069800d123a07ac6388c730fea084410a818f066a068c111823d015202bc34c80c904fa095c3bc80e51116293c5ed885c86d7110c2a4836a990b07ac27f81bd031d320e30b85630bc615041a083f4884717942114c81875a04c2527c437149d2b4e56982e698ff07ac638821498fb31f448e81eb18e208542b88c6f18fe1f0448c89dd022e228c14882970b620ab42fe864298ff214443c87590b8e170c2da85b1114613fc0c781a3037a074c01087fb013e0aec128825705ce23c409a867e98fb31ec48e81eb18e220b4637821498f7004c0f58c7118f320c41084c71923a01bc638884a93bb06e44ee49198026277c11c891898ef18544744c75982a1ef2639cc69042925e62cf897898d3165c6344c7183d6004c48e806f00d600641698501187a185c0a6892117d60b72637c5a10b320062636c7b90f6e1f2c3e04c698b3e006254cca990fe508961128c6898d707ac0098beb042231a641882dc98cf15fc2894c658336318e02381d498c318cc1d68634939b01344e64c5f858a094262ec59d18b7184c31b491d8236186448e4c598aa2017a62bc5bf0b6a1354267815f10e9315630484a70c8216fc2674c538c2a2b1431b859b154d314617a8074989f11dc5d94c4d85a20a4236dc6db0409312e0958210989307d461e4c47818a1a3a622c11b0261310e32282210c8104060af81009883185c0f9c2d103e60a4a61ec617052d30ee30c811b05291a4e2b4869297ef0aec15a87e10c2a1fec5fb8c3b0956) (ReplayFast.packedGroup 6 0xe0c2d2808706f22fb4048808f07060b741498b1d038a238443941c5838a043a1dec10f072a0efc40383bd10ca11b440f82630fda22f4157823f10ce094c12880d903460f0c5518872877f021c1bc8bed021e0244047826312b6246a1dec08710f612743c943b38cda1b62043c087103e0e56136810e859f15fc50642b98aea2be2003c0070d52067a043c087051a1fb4167886f0afe20cc39d83b30c4a172430086030a1a0b8c3148397056e0ae44768b8b05d1021e167838306f2186c2d182df05360a7c40387d10f26043c39f808f010e031406887ad183a0c660938214859f0b3c4038319051a1fb2167c29b059d0c6616f810f0e7e023c043894f053e1f443c980c501a21eb43818c1d09f6049c0c781d70421043e08787b2859f0a3445387ec851b043c13187b2838b151c5e0410f877e1f4404883bd103e0a341ca810f06320e04047838306f2071414d8a4912660b3c16e8290838b0ef40e2881e877f0ef440f8319051a1fb4419873b0766161c14f8bcb0c52171c1748bd10c4a0adc15c83910142180c47643bd86f20e041c1886b0fa20c641de810f0bfe0a342c38a490b8616c44398623038e02441df80d3192a219463d8a4f11d70bbc14a486b877a0e541df873f010e023c3d6838107060de41e0c0d114910efe1de828d0fda043c1df83c105220a5c15685df0bae2ae412b826f01b21dc421480e510cd0ef614687ed100e08fc1378771058a3242146c8eb051a071616f83190bfe071430d88330e760ecc1de83c10caa18942c2857505c60ba45cc8627057e055423684e110d611c45eb428d810e071c04882df047a23dc1ca831907020e0c1bc829b053e292449987d101921dc4167828d042523de1ca810f06320e041c1837904c2207c48c829b053e292449988f70fa12466130881f021e0b8c1568295056a201a47bc2cf052d0e561c0838306f220ea087c38307020de452480c90702023c08789b085db231412a428f8b0e1892146c3190bae177430d83bf07060de42b885a30b8616c44398c7b152e068c2a28c7903a5043e3b88319051a043c2ee85fd051e0bb408c80d310ca03440938703031e068c0e9804f00920e542b88587042a1f421cac319174620cc1d98a03141a170c2e38473066216b455742ed86f20e041c18a48821f0e041c183791492043c149810d063220cc39f873b0766023c0438b2301a6219406887030f5a05fc3e885870b86171c5d9826108e61fb453e85ad12ee285445f410f85260e041c1837914922c8c40f81dd063220cc39d83b30702023c08f82cf0fa2161c14f857d040e171c314862509ae043c1ca86030dc10b3e39f808f010e321a146c1c70122021c156828d059e207c11e831907020e0c1bc8bcb0fa229240938210859f1dc416788e3059e0ab418c808f077a0f0417782ed11ee219c3e5886b12b6138247bc3190bfe190c2da872310e61fb4648883307660f0c0d1825701c20cd658081d28633071c1c0809107060de443d8319103e23dc3f6833510d62a84499861515322464137877119221734391891110e6219c5c388e3078632545e2c2ef05252e1e1378091011e0a5c64a8b87078524661c1838106f22a84499887b0c2a023c1568295187a02440e388f707060e041bc8aa1126621ec30a82ad0526325414a87ed01fa238c5e28be304aa246407285c90c7a219c29783c310e52f8e47b838307020de4550893310f61854156829501fa238c04881c7052632543f682cb059a0cd4435873b076606b4127887302020f0c33588670dae12ac20b896d0679246647b838307020de4550893310f61854156829501fa238c04881c7052632543f682cb059a0cd443588330e7631d40728867078621cc2d88ad90a5e129c2778a010b890f0e1df83c1078624625e2c8f70fda092c1268c7495330e0c1c08379154224cc43d8bc5055a2a625e2c87b066a0e0c1c08379154224cc30a863519161dc4319857111ee1fb443588330e760ecc64885cd126a190c25784a717892a8647b87ed066a21ac11f82c518d62a8443349d7835a288219ac319103e21ec1c08383077a0f041bc833491ef0c64475c261103d21562b88204863321ec1c0838306f20c643f68855055a0ad44998615052a0a4c6448a49024a185404883830c6e15c42e185b110e617b447581f7041a2472475c3bf078606340c4854090ab21ec18c8c5f098a20cc1d9838107060ef41e0837918ca185447b877105ce05540ab815d1492125c26e8c8f10ca275c433843110aa013c0e98b6f17c6190c2e185c50c8e181c304839311d52f8e39d83b317c5323e39d83b3087618dc42a8571009e170c0e98b6f17c716c42da8be30369275e20583c1077a071418c87ed10f6319447b82e702aa317c1bc83810706292424b84dd078618541df83f7088e323c43786370ae2170c2d888730bda13dc4eb4c8f90f6317c1bc83810706319447b877105ce292424b815d02ae18544e7899110f6317c26288330e760ecc2e18b5f0b6a244c587893a98ef11b445e4c6590f6317c1c0838306f20b9c0aa8a49092e0324069808c98bf317c1738c6510d5317e0e282df07020e0c1bc82ad0cb20ad44998a998c2a322431a4319838a0b7c43d8a990cb221ac15d88330e760ecc63b886505ce058c0ad8ad3169e317c2da85ad10ce18d433f8c6b08da174c49a88f107f2)) (q (ReplayFast.packedGroup 6 0x2a143ba43bb80021ddc38a87690cb213cc1dd846d08ea11bc31a85fd0a22331a279c2ad056a1d9430a8c0b0c6618d4630845f0d2623021ddc7150ed2144456a83fb0802172c1ef86430e46331c3ba85a90ef60c5c1cc830d0ef20eec3b684f70ebe152c50e43bb8776073456982e30b8e087c2d684f3140133662c28a6a99af168453b46ef8b3618da33ac6750ddd335624f848d14ed334e30a8634998f190c663864499a30f2c5a44ccf956a041a666c39b0ab20b0e23982c2863f2c4400280ef09562404087831e988b12346224ccb862e1002664c47507961352663c4af14d5331630a8cc102362302661c4f90a35330624f8cbf8b4218da65ec5b7036532ee2e586071695326e22686449783182425386448a430e5c64d44f38c12129c5e0864486571534290851b065613ca65cc04d1189229e27c88a6996f087c5d34cb58a8e1472617c7f70fe230bc3f449a993522ec2659c0c90f0532c614f8a1e992f032438749b1830206ca1ddc4af13610006139800087730eec1dc864697b30aec5ec4001800230e24fcc2bb13f2325a657c4ab17c92cee59d8644994b21b401f411f8526047c14b4bdf875216924f0cbdf13c231fa650cbcb15822052000c0cf000132162a184f70bca19dc54b4c79865614825f8c5b118f12e5e21185a90c8d2a865358ba70c85047e0a6811e800309dc0004a618b62191a49bc1ad0a66234c19b8b968a6306b449b4001800230f20adc98f04a1000608580fd195e0aec06487810e321e2c3ca80010f4217fc23b87cb13b2190c3cb85310946129c257879d14c23292000c0c90f2a1e0465780010f2e12ac5504001821632bc06487810f2a0aec07e840b0a621e740ad879b17e2128c2578a610f1e0c4c000886d190a1e1a5f8cbf10bfa172c1fd8c6588da293a0adc0c901fa32bc3c08795081614c43ce82bb152a1e3c0ad84af000221b43c3861518ca32843c1415b8f16056a0e0c1c10a712a8615d8ca31542191449a86470b96181c12883bb03520fec655ccab1521056e15d8ca30c8e0eec0ad451182c60b9a0adc2bb0c8a24d432385fd0b96181c3048251149e087c23684cf09a20fe41c7815b0dc9066e0cd8510985300840294001936a2e440004a61868227ec06c8a6080030ee40d481a5000226d626482e68003328c61480010cfe094c47885d3136929862f5825704a6068c2e689350c86128c2d48a60995f0994656c0c90f0932ae0ad82e68933122424c4ca98a8a329e27b890e990b18544ce8a4e82b7056c6424ca58f1e30a46444ca3806200cc12b4ca18f3a17ac15d897515261e1c3cd8615149e13dc47283f1094219646304c9f80520cca1d9c3b3067932262ff8ba314d5000661481110cfe19ac644868b000203b264ec31713e6326e1cd8512993302840b349f9835a2f7c63f88b313f1325e15d81ad12c22f7c63f82410486050407686890042197a648c59910760f043824c8f8b52068c29d4c8b91e20942288c31b0a2132265c88a3d0cbd321e3ec83130f9931f62ea863d0a5d14c615d853098f70aec15a87e08a6306b44b08c7f116614c4121893500620bf425780ed0d1200844784c798a5e172456c49e793ce104a63ac3c100bd31be0ee818e98d704fc2094c69956a074a632c65911f9317e0478794968b129c5a24bd789562f5a31dc5c90c7614ba61ec0c90f1130e60648798984f03243ca49518192254260ec0c90f412f5e50f847717ad2f8e1138c3897af27645e0c2e109a120f655a81d485ff0bf417f883d0956104255cc09d02cd070e55c81c2974b0ce43c74b8f806200d420b4b878c2a0a4c0fa8087149d2e1658f8ba696a316741ce4ab984be062414941c384be0a4c11381c2955f030c066873082670a6c0994a8589562ef21dbc3b715092a8617e8c2710791d16018803513d61d1254ccab305cd293e32c8634948f196431949b5862a0fe24d8c15b09a126b6064879e92b718543194697974a1a5a490c611171d2476015851c91830f0400c88c0923700ac28f432f865e147a48cc6390b42294247bc59f0b2e21da460c83b0e2d1c361e0883b00321c3245cc7d70b32219a455c0d9148d229e2ca851e90f713dc2f144998932219a048c3f7011e0242439c3f30bc521be215832d176121ae1e0883b00321c4a433c83b0782006400d432d865e0cb4432c38b107600641814833907600641e0871090630064382481f807200f4212480790fe125c3ca472b8c6a166424687e6877f1cac20f436b87d60efa043c08706d502160438084844b021c11240af810e02ba3f6c08718dd1f460438c688f67021c63e47ad810e2e123c9c08716a11dc604389ac8e7f021c4da473b810e20c200cc08700310ebe04383ae8e07021c4604147810e051a354c08712410b4e04382d28127021c049449d810e22e224dc02b081108ae11585bc8787118c2f143bf885a22aa1dec6110c2621da1cac3f1108d0e0e01489a300bd0e061c4848901210de630a8636851b2284447885f12ca22720e2c88b0b3a1f52087c4d10722134a048c8870f42126c245800e811f127424484991491021e1ca881f077a0a343f68087100e0abc11f82510346094c06c810f154621cc1e18867136e09cc3b84087851a021c43d83810122023c1bc8bed0c6e071416e8293052a281c10680bf023e049448e4055804601520e2c57106f2) (ReplayFast.packedGroup 6 0xafc15e891f0fae2794529857d08f60b0a18fc6d31725072e3038ba882670c7c46b82df00021a34099875d146e072c546876483970b7c00081cb02661dfc18f875d146e182c57f89750c8a190c3b089b502fe2b543b787690e2a144420083fb061600941f18b510cbe19943bc867f062e2d1a546c77f0c2a27b6527812913da021a346c68d063e235a346c2df000209d43af8133063e1d74346803f0efe0fdc51b82e712ea05543b0808d132704bc24680870fda07b410a42c185821db2346c2df0002099c3b182750ebe04cc3bf875d17b21dec0e583f7146e03443d9876103321de454f8595010e2e5a18fc13303960b7c00082b50d1a1d9463d872904c60c7c3d3468d85be072c099868d05760ab454681611686264c5728615169e098c3f58b36969f18540b08b4305be1ec459bcc65169d2b963fd82630f81264e0e58133055a0aec3468a8d02c22d0c18fc161166e058453782bf057a0aec15a898113260e7c559867f0da61a2c36182e9063e06641544a8d85be00043bf87630c2a0a4c6328a8c8d1b0aec15a803f04ea099c3fd87a50f0a0ab4605811b02522b9462981990d3100a6014805e826704cc0b082e70266287c14f82bb056a1a346718c3e99cb098c63d4ce390aa2f5e1318cb08d1b0afc15e82bb08ee17fc5eb839f132628f4582868c99631f0c5a2c785018a021434741338c360b7c0008b4502651a36018868c83970b7c1fb81ca981b1e6c3ec808518190be604282f8990b02146104a478956286a33bc677007d1aa652387dc8397000400f81cb190a0aec3548cb104c61fea354c2b50aee05845a186a9056a1f7c40a8cb78f4232ae0428b73818a2dca2bbc5770ec12d16658877e948f32ac3cf41338ec204cc2bbc7650cee1d720e5c001003e32dc52381cb0aee32c43e04577996205845a182bd057e214443c8b45150e33240ea8577009223b20e5c2b50396338642a87a6839705845a186a90395337e23b85ff0afe188a354c4770bfe058415e82bf141a2e445a286a909a9274612f85ed0bde2232354c5751401072e0b08b43057a0afc15a82bb10f21d6c3ef87a10ff6205417482ad05521b1c34180950092040435481cb01b2175c4e84a47856a291c3bf4cbb8dfa1d7265bc001003e321646b8c84995702145334c858efe04cc523ca1f0eba1d9414f86fd8ec219de0428a3683831bf4358401f948e007c1dd827503810eee15d82670fe5070600f8a47077600040e082670cee25d440646778f721fcc3cc82e702ba055c30d8bd9112a19dc5a5c5b50c8632ec32346778fe61ee43a4884110d219fc33b88930506025a33bc5e50c2a1fcc64284f7066e23943778677125a222233bc3f10cee219a377c49f0ddd07063dc82670fe62f6444a82e702aa05740ab82e30bca1e643eb8749108221a430d8b4b0c8616a42da86830d8e0aa413f8065091a127c43386110b3213f4319856f0bea07b40f481c0970f07340ea8a1703522c025a5c5cb163e3022523c01f07761d2442088690c36291c5c387f30576298e531815d02ae16e665586430c8a2c3c10f85b904a2174c5a54cab8b9a172c65d8251163e32dc3234a6394c61fca5c3c26319562b04156880d0f322e1c5ca4cab8e922104434861b0f720b9c0ae815719ba32ec655864299bb19144e2c5cb0c0e182423fc47f1389291e00f83bb0e92186c3eb8a470fe60aec66dcaa1101a182c1b9886d0c86191410f8cdb02ba2c3a66dc749021225045874a47803e1f5c550880d056a007c3eb8aa104c61ee43cc80010c360b9c0aa808d091a127c43386110b32291a655cb59161d2a863cc8189810a2e5200fc01f0776235c15682bb056a00fc30a8293181602fc55082670d1e0de431a8785031206342b889430236314c2f985f50fea14e44a587f6994b0ee450b80970b9a2ffa572c615181602fc13387c3140e1a3a550c12904ce1e1217cc78b018a034417c4a2784ea21563c087a3010a031457240ef87722a8204bc8f1142d007e65583bb02c22d0c0778a2708da0ad41568161003e0e7c084809710aa30fe6528c7a803f058459b846f08ea11b415e82bf056a0aec1568ab30da61a2c0848b39003e215463d8c3f194b098c3d34c3f8206042459b82b31302010c18f401f803e019a42ac615052618dc0ee8854944f0eec65581611686135461f8ca481df32ac15a80ef08da1964344c6350c2a289a077c3bb02c22d0c655861b02c2134425584d5147a0afc15a82bb194a027c08382e901de0aa43618688994b058426884ab166e28f415f82bb15661a2c6524cab91ae0eea652c0ef1325302630586070c120aa436586e4969f0afc15d816109a2135451e84ab07a62acc34580ef02050e56246839495a718b40464a8d87f60f741ef87750bde23940c68c08877700041dd82750ebe00043bb83bb151a2d3c3ae846d0e2a1da43b78a37194a1db4133876317b21dec2f284ff0a922b4c54b85370c22158c31b4ca5879a17142da85ad19552e5e5468ac509f6099c3b18bd90ef6179454f8c85144a166c1a08a5111821dd42f184ab172e119c0d18189052e3292546c2bb1519331e5ec877a969f0eec0008b4f04ea1d7a5a7c3bb00021ddc663877913161db4133876f0ed21c545a78775086e179c3b18bd90ef62b4c5e68bc2998f0004133876317b21dec2a184f713121472569c3370682))) (q (q (ReplayFast.packedGroup 6 0x161415e82bf08e6057414045ab8b5617ec3d987c08bf717ec381c57f11c117ee3dd874d108a27e43fa45ab8b5609943bf45ab8b6209943bc857f0b850b96172864302ae0574535418982ae062200fc275003d13ce17e8778807f253c3fb401f89e617ec00f800107ee192c2d5803f0e06110c4548ae88e07192c2d5803f0e062a3a2d5c61515fa18cc63084850b2a25ba279c5fb0002007c3258771007e13cc14c87810f46125c12c8b47083616aa279c001003e192c2fd8771007e13cc1fb82670f4a03f430d878115c2125c64947718c2a1a343b886330c6a318424280be8ee318544ad8b470b3218d4242896e8bf7000400f864b133a17ec4c289870a9a17642f4890f0ee2289412c8a2a8ee3192c31a863318c212142ca894f154d17ee00f80010c96267422188a90bf603f41fb87cf007e182c15a8a8f0532246424b82590c72184430987230fb62d1c3b887ed10761c423e7c64b0c2a1a3431a863318c2121405f859915e917ee00f80010c96267422188a90bf626142f48ada8bf7007c000899d1752192c47e89190886192c12c85d7019217ec2a482670f9d19d6029867506612ea632586150d1a18d43198c61090a02fc2cc8277118102fe2d28569052e02fc08f499d8002007c4ce83f716e72dcc381c64b0e06289401f8a2b0532125c12c8ac50c72184c5ccc59b12292dce3258a2511fb2a3c01f47038b3a2d1c47e87030a3e18443098c74944b18543468a24906320ec1e0883095eb20ec1e080d6933b000400f864b133a2dcc57a803f05321e3c3e6849704b22d1c3b886390836184c3f6883b0e092e1e3e687ed19212dce133894f0fd12bd6346878e933b13cc00f800115ea000400f864b133a253c5b9803f05321e6c3ec849704b22d1c20d86130e192dce346879a933b253c15d80fd0002007c325861b07ee267448c849716d7277c032491994562d1c5a78635123218ca5a7c6110c2629225a3c4930b4218e24cec3130c2a267431a4af58c96099c57a8b47007e0a643c287c3092e096420d86390c2616845534b478d1a1e1222fc2ad18f6185460582930c6a18cc630845f0ad22a9a57ac0fd0c96186c1fb8785092e334c032815505d124662cc891895b709dc3e74a258c6618d463085951233121452447cf998e1d8a279c01f04ee13ca346c49719a513ce000864b09e61a343b282e305321d743b0849712320962346c61504b21d7217cc79d0d1a1f6a112c15715e902be5b78b6a803f0be400f822500020fdc3e78adb113e03f417381550f4202bc65080650fbe121c24a800f0b2e2a7a057c7a1113e13dc2a187c10bca2a7c28e83a9005603145a38bed144a02bc2f18a950b4e0e241fa4adb803e1f3c173801f0f820be43e782670ff6055c0ae887910a22b6c01f828314ad2b6e43c885115b60a0c5c34adb8f42066456d4b4796e61e8256dccab0fbd2a362e88a168f9f0aec56d42f9803e1dfc60e801f803e0be414f8a8c85f3099c4a787a4803f17fc582801f044a2d3c171829f053600fc17c8b470a86179427b85050bfe190c2d485ad0b6a14dc173815702ba2e8c31184730f9e1e4405780c501a20c1217ccb510afe0be25a8c79b190a1f6217cc5ff0c8616b42da8b511746188c23982e702ae05743c882f9149e32225cbc2fb060214325a8c7c90e422e8c31184730dca0b9c0ab815d0cdd2d3e11282b5057600fc5a7829f04ce32c25a7c2bb149a099c3fa8945168f15c454f4677805e285400b401f803e09dc171829f05361d8433b875c966f32b43b14b2595a22f4a00fc2bb04ce007c3b14225844a1f044518bd915b5089611287bd0bfe099c575c7a515430aec3914a8d8536215401f4a63839a07540d580178092013c00b4a4f805e00cc0e9422584ce08943fb879d129e0a7c14d87db0d1a00fa4f6c68d0f3908965ec89a50f861e144f6829b044927b63c28a8f044b00fc1128c46901b1f0445187b397b21fea346c22500f914464d6877c85fb03243cd42c385fa0c04296413388e6189a00fc2bb1959000609982df00021ddc1618511003e1ee4420874910d2098c53187f28a230b0c5e58510858704cc00f82c30f711446099801f0f720b7c00087770e921f5c161851104c6336c3f945118266007c3dc82c30a22213c40642c38576098c3f9418982ba19fa00fc2c305be04cc00f8189179625d444c880d0f3218544f68b94845b04a4624418985be0004099801f112e0b0c0e383f70fae062444c879915422e544c982e702aa01d20c4c2df000204cc3bb82c30bfe1e643218189101a0a6c4f28b251732294c6668624803f04cc00f868d0332224c13387f30586071c3d9889917b222542f28a9f0a8613dc2ca859b10ce08b44ba803e946f21b45758642845b184c472894308ce14e46058297045a32523d9c2c317951a363d981330d1a22643eb82df07ee0b0c0008799172a264c4dac9df01191ece099868d0fae26d43d98b94936b04cc3cc468d82662e5409982c30f321f5c042884f007d007e09982df07ee007c44c868d007e0b0c427c29b05c51a3616f813305860fdc00f889917961446099879903121f5a161c51105be04cc15a880d05761fcc15f82bd00021ddc133868d0fae0b0c0cb81910c2a293c2368b57147a213a346c133056a15f6550880c8a2304cc16f83f7003e0ad440680010eee1e640c482c39132) (ReplayFast.packedGroup 6 0x74066889b1336066417c40cd803a2d0400084c50342186c2d88a4f058627143e740719022203c4058802803b00740f480c9019a1d94140876303421a9400e8001098a07a43af8715092e21b427a8afb1546068c567877b05ce01c42b886370bba175c09041e98eba09cc3c040cd83d2032406641e9803a1e0413980cc82431dbc38a89ad130a17142d485390a82152c16040cd83421d7400084970e2a29543528615098a0b9c31b85710b8616d4038c135135a171a00ec2810002131435281a107ee0b7c0e38a6305b229545ec87e114a6328c1dc82e305ce055409a89ad02ce26143b885c50b8e02545b781d30b5215c40d189290192328c16f878b0f3a1e0c3c38919047e182c27a864501b2128c06684930c5a121452484fd0ade07740f4828b047a1154059821705b6007403840cd8c6e030c06685dd0c261c3c0908013031e054c0f28092925324a403a4a638502000426286a50342007c16f8a5514a6328c1738135135a171c2b88615190218dc24b8493090a030c0668a49023e07d43874135826a2c342e682528ee326b44c287710b8d29561408b3694a716d40d4815a827b04f409d893504a528962a38ca68503099400086a503420fdc140875d092e281630d826316d50a060d086a504c60a02144c3df05110ed627e8a04802f0ed400b4a218b5a315a502c389190527162ff89c4802f00bc00b49f9838e3142429c2cb10a526b61da8c9886030c0452a487b8bda21ea03ac1c700e9267627b8cb4876f00d41db4979891a317248bc4fb12f11266247849887030fdc1c048fd8756327a113c22719290a0630a8001098a1d743af849705c60b9c3ae876f0ed21c5430d86370ae2170c2e385b10b6a32643bd8b0d027204d42f6828112761de43ba86ef158a13dc57688c08d4b0aec59b8263056a2e6c0d086a5000122d624b8493090a1e0c5028a488d4b0ab415f82650d490aa615f82bd05760ad455986830d5e1b1c15485f9947217e243ccb5f03322d8a352c615052a13143ae875f092e30ec31b85710d26171c66288c10ec20e342cd8779033207340ea8a69013e029223fc02f0066074c38e42e18b8617141c9833084d7191458c85aa834309ac170887910a21d640d0847f0d4a16e43fd47b391e2094a2dccb1b000213142dc8157164d1bf62d88723116a17342e581b104a603845c246a584c6068223fc1c705762b92170c70304d717fc13582e1160a27643218ba30b5a16d458d82e596322c5459c42e1834233940d089a505762f5a135c1a104e609ac170884f0ec90b863ae89a50df909ae0d082b50576269459b8b9b04d632ea0d3c5cb08fd068600084c5034e06843e082e505c22d2c352477183fe0752352c7c10eb2214443c82e105ce05740ab8001098a19565878cdc8b57190c32285b5161d0b8645188790eb2000426282ad05760af415f87fb0bda16ac1708abb009e2184310889f09ee151432a857116e91956027886110f21d642e385c3002e16a41c8838f143a27cc4484621857e0af415682e11576012433f86c315661abc15d82b5055217e60cc85830bf207322d5c2bb056a205415f82bd114621e43ac8001098a294c1748ab30d5e32dc3ef85ab113e13dc057804f0cee03fc43083b70b8a15144f58b708b57160c2bbcb5f0b8e06d433b81d285cb06843814281850216042c18c088503172446385c70a1a0e3c60441a18bfe15dc0d0871d0f5626945d188550f4e0ad414d8645162a0b920d0c5770bfe069c00f82df0caa00042628281160a068417386430c8a0b8c0aa84a311fa18845c88a4f02ba055c58a8c888343269428282bb057a0afc2d582e1168629bc3b881d303aa2dbc0d086a503691dc62ff8ba30092013c00b8a990b8e1714369862117262e441fc83e1191116ae15f82bd0bfe2e8c4f28bd114a611cc59c42818bfe007c16f8655160a16ac2ff8ba300020b9c321864502aa055c0ae85ad0b6a128c47e857f162a0a022d5c5ff1746269415a87b30ee115de48b85ff034e007c16f8655000216ac4d285770c8a0b8c17384a302aa23f414d898709ee2dea4c3c2f9102115de4d282b5057615dc2fdc5fb0f8526160178ab88fc3007c3be801f135916ae0d385ab053617fc5d189a5160a007c16f865500021f8432282e70946055447e857f0ee123f650185c708da2a2a3f0c7e10f672b443d947e18ef2099434c47b3857a0aec2bf8a03172e2d7c2e384730dca1acc0da81d3005e027c59245ab8bfe18942bf84f2834f000426281a70a0a16ac3d987c10eb2214443c85b10b8a170c1c987cf0b92181c304852f0dba25340d581890e120ba41738593057e07fc53147cf8b62170c2e283930e462b642dd82bf002e1f3c17081088f9f294c58747b38bfe1ecc39189a5056a33823d9c5b10bfe141400084c5149e26945828723057a0afc1618ba30b8a170c00b8a630aea2dbc3d982e10c4229bc51e861e8f67294c5e389e48b5716ac381cc1d0efd16ae2ff85ab15d62f644d287c3154617ee5a287e08b572694551857784ca15da0d3c5ab0bf6000426287c10eb2214443c889f0b6226445108ad10b8a170c0d581a707261c0c30486df0dba290c33281891592298a381c3930e462b6415f8a630a16290c1f0844d07f1162e23d858b0c4517ee4d285fb05361c0c3b8cb51101d17ee2ff8a4d0c4a0b8c4f282e90aea)) (q (ReplayFast.packedGroup 6 0x1afc44a45d98c320cb21e3c4ab0672276c2698bf5078e0f3c47745af87d6254c41f886e850309d4140447f81ca11fa140c2810b5e204a140c5ab01f2099c2ec829f02960a0417c8bd910a917e606987828bb31764140c43d0bca150c27b851d080a101c14085e28bb317fc2ec8aeb0f7917664d2803f17b20b8c3e182ad01aa031c3a18a07122e185c30c8aa68b5716ac409829b04ce007c4a787ee8b57099c2d545b9803e1ed22d5c01f0fde253c14f857785ae1f4a2adc0010f6914fe2ff8b04805f00d401783568553182c59d84f481f303e4154833381a61e8207cc33301f20aa223fcbdd136d0cce23f829b10260ccc14f8a26866711fc14d8813053e0aa402a8267066614fa2a9c49b18090cce1f5842f0bfe034c3c1857f0c4611b45d8849b018e23f4199870f075207ac10a453f8bfe14fc1ca836781a61e141b387988a7f0d0c14f843d072a052c466804f0d7e0be42f280d3057617fc2bf864303a616a40d185410c46178427f846d0936031c3874503818e307a24ec7b9191a1e9223fc2a904ce0fd64a7814a8773034c3ce43b581a61e621cac0d30f2d0d9e15d8910855309d41548054864b03940ab8c8f04ad0aa6154801f110e22043da81990afe1f4c18fc8bb05c3202416bc79505ab021441a42a9803e215c4cd87b48503177c30b861904d70cb4204425f808e32e20dfc7ed0c6d015602a80cf0fc2309c02a415d8736156a02ac7e1124d00760ca84ed0a1d000600e805519ca0002038c7ff0c162c0a02ac01d00e21e9c15a8000803b0154000c01d156e2b8c00e8b1b0772000426281a10c3627141354055837e068430a801d000201c415682bb057e0af4605829302ba098c39387eb0f0a1f94658849718762c8c08b81fd139e18dc62989430d261fd458e868f089e30ac02a817f03e20c6c3f480930a7e025448987f082bb185414987b10f021e9424b8c3b0bda18dc42a85710d2607f44b78b1d0dde097c3dd80d900ab040c082844f1856057402a41bf8342007400080710c360a041dc8b1b0552098c0df8ca305aa21242dc42d599460ee42d882c30df906fe30a87f70f0a16c40df42818c2a0aec15482630f0a125c1408636858315b40c68502855318543c084970c6e15c448142818ae2098c47087f683872af431b4157931e26da038c071003a071c07e82df003e09f2060c1e5031d01c600e81c70342186c07e83f70002131403880c105ce05540ab815d08fe070c03a84970f0e182c2d541c384920004262807105ce0ee40e3847f0386148c14085710bda068430a863708da125c249848514922f344904281803a055c2e385c30b6a089433b8a9a838700740e3847f07720b9c0ae8157000213140d0861b0386125c24984850f3a29242d887cf0aae170c2e286470c1218ec1c981ab0f21070e00e82e702aa068430d80fd07ee023400e81c708fe0ee4173815d02ae000426281a10c36185431b85710b8616c42da88490ca90306038801f0182000400e81a10c3603f41fb879f092e26d2079c9eb020e013c02483b68183070c00f87570002068400e83f70c2a030407982d705aa024c3cf8497093a18dc354857112860aa4160885f05b60a0444e42db83322652160c5ed0eae0f641a084310cc213744a98541076a178427f830910ee2434192805706cd0aa60de8a668183068430a81c30bda007c3ab8001003a03f41fb80c105ae0b54049879f092e127431b86a912860aa427b8bef11ca31142308a67014e13740de835d088d0aa60fe86150c6e15c42f683f7113a06644ca885f14ce031427f81bd076a23942d2837d07e9030600e801f0342070c07e80c08387007c45081c31546204a140cbef09760e520f4c02b114d070e0d08615003e22842d880010f3e06fe24b8b2e819b15c42e140718002131400e81a10c3603f41fb82ad057e0af415a80cd0a4617b40f48729100a070c0278049076e19f437382e10c7e2ef43c38497011a05540b9816d05d2278c15481bf00e107a606685ed0a460af415f82ad000200740e381a108fe2d040e1804f009207a414084f711ca0f7416d42818c2a13145a8879b03fa125c31b89cf0d2616942e3838d002d07a65a08ab30d5e068430a82bd057e0ab42628249003a17e445a89cf0aed070e1248abb015e1abc11240f38bda03f41fb80f309ee0b0447283f307e2035c5f7891a81e7185414985ed113a1e7c24b8c3b0c6e15c4349894310ee33043ee8b1d0332265442f83410a8213fc53340c18f3e302c0608bc914cd033615a80cd0e5207a440840cd855a00040e381a10c2a03342f781c3007203cc140847f03d21e7424b8c3b0dde2b14172c3c100322cf2140c1a10c2a071c15680cd0bde0a4c0ee82b5003a186c23f8b4103d2226c4c386210332160c10140cd838e0ab40d0861505262f8c605801d01fa030406682810a0a1d145a081e913a20f7c16dcb5707fa2c7c18f8ab283d300745a082bd057e000426281a10c3616c416181e88583185424b8c3b0dde2b1443b4281819a0ab40e381a10c2a0a4c5f1801d01fa302c06082bd057e0a0443889d111362b441ef8b57163e0b941db84108503068415e82bf0002131400e861b0b62293c1618b4103d3170c2e287cf07262d5c5d340cd855a071c0d0861505262f8c00e80fd1816030412f85d9003e0fdc1a48553019a048648e8a22819b) (ReplayFast.packedGroup 6 0x95c0d48c7288bb1e7405d87f704da1ef4137877b10e221243a880e101a617fc4418ba3059a2c344ec864304a62b2453784b50b5a117248dc0e102060f1c09c88ac893725dc24d49198c26184441949179066127c3ce490f8b9e0fea414c64f0c6a13843098611074620ca314c57f089d11460648074880b186c56940bb84c202ea05cc3ed080a02e205dc0bb105105762b88512817718a43ce40b38c0a0a6c157823f04a60a1c05d86250c4e02cc228815c8fd720a4314c00101a6220a310c7eb026116e630c8617106513362c38bd10c4a18a42e38603099a18821f7c3cf099d02e62f083ef0b720c1a003c4e91296143401280070171240e481882d01a6313c410490381a62084416857f104e031406d84fb182123f627b897c832306440cb88be91ef11944d740f187e603c421240ed84aa094409f80ec91eb21bc3e348ef839226c22d9c5b3035614ca466c04d03a50aa616282a8916b182c5d748ab835a0952437c59919ad106620c834290cb03941ef8415143609544db81ad0352050c5c483b685db08fc1b982ec907f2d8424f87888c0318f42ea4221835a31fc298825504422c022ecc6170bb115e630085790c45203636986ea901717ac1f585e2900b12ac20b4803924a00043b947ff847e094414281a318dd1fb616986928fd71eb40f38c4c8fc3166c46047cf987a1d9a3d8c1f505251dc631c86350c261fb20fcc5dd09f207e40fb8229052917a62f285e90bce20a43f1882301ca1afa3b7c37d07121692395c617023d0ece1ef83b309621b7c45f86d701d20cf420a43b387be24ec20880e907651ca6209841101d60eda37ec5b1035a1afc5f888ab0a651afe2d881ad11a51a9641387c703321ea2188c04506220d6234cc3c907a203ba347c23f055e26da33bc29f09ad19863ca8cc10e5618ca32cc5971985195e2bf88808c770eb42d3462187221b82307c1db124517ce14d87868b731f4428f44b38966286a003c243000d16ae1ee85e28ad30d344f5455388da2eca2a6ca830dbd14fe3e685a1170d127623a8cca89372a34463445f8326197a22ec241117d069e306860f034d10fe2628658886f0f4c26a419d833a143a1c5c2630f010b961c582e48317062c00a8c1a85cb20ec17244239312229a20dc19903990fd63d0849511310f1e09b8ab0877723dc3ee43ab81a222f4389436588f60d921cac18d0bc50d9e2b58b1c86cb164431441338c0604ca1a3c1e5189506de0db818e81eb185c07a43338c2e30da190c155130100a61d58028857b03243b9426b800203e20a5c01100121c5a07ccc270ee502e61288253036206bc4b14055803e14fa01bc92318f21e3200fc275003e034c02a8267006e2aac17382bb0f09007e133803700aa007c43f8a650fdd00de01b80b90886192c45480f90b72099c13540f98886123c5ad85df0c22184c01fc49b08120c844324037857a02e401b805501fa10dc13385ab154a0d041f585e701f200fc3c040f981a616aa01fc7850f3a0aec4f0403781720d9c01b8955007e00dc13383670666015405c85ff05360a7c409814b16a20e5415d857f01ca190c2d486230a922f3c21f846d0156108c0d182568157178427f8552807f099c1fa8366806f015407e80b904ce0d9c21f834701f200fc2a6832706d20d9405580d5006d03e640685ff05360a7c0a58aa1130d00fe40680f9182a00fa1b3c5ab06cd0d162d88b6484d7007c20d40f985761a6452687fa817303e405c862081f30f1c05cc275017103d62b482968173117c05c80f908ba01541dd80fd01a609ac07a881304ce2a941a2854309ee243c24e8a2b119d03d61f585e701ea239455284f7068909ae217864b091e09ac31a445d80aa03e405c8b730776007c52f441b91062f643f7425988ba18443f3849f0f2902e602a83bb017217cc0008a5e8173117c07c863b102610cc325826701720fac578848f08120ea431c40b9803e192c26287ef129e0a643ca88070fa6096420d8b470171195600088568c77192c346861516b618d46308633003e12143f385f58b3202fa135c5df0c22184c135456d8b2a1f9a22fc3bb01f2015422f85f30ad9117e2b680d308be192c48c82e28adb18ec2fa801f0ada21f231dc01f10ad17d6262845f0c3603f400f87b5100e26d222fc61508be2d6c2f9c2e701a62aaa2d7c4ab1701117e00f887d10ae117c2b6c87f02c212ac5df445f8c2a09643ca40f587d610bc2f3861511ca13dc1a280f5091e16ba1ddc05501f20ad4409827501fa0eec15d82ad04ce302c22f872711c6192c2fb893d003e210c1f587ee88bf0aec133845e87770d0c30a82bb055a099c22f82930c9617cc2fa8227077630bc29e853b0ada08aa310c001110903e607c853f800222141e3c0d30f3d0d9e00f888681f303e415ec01f05030ccc44340f984ea0a042d580f900aa03f416f8367057a204c13383c7154a19541a2449d856a25d43eb43c785360b7c24e86550c750af607e8267057a0fac2f38aa5068a150c27b85e30c2e1864196851c857b099c16f8655057a31b431085ff12220e5215ec53f05760afc15e87e90fca1c943f887f30fee05841e340f58bd20fac40f834511ce2cd407a80bd08b218645d8849b0bc613ec18146558cae23d21b3c28106ce16aa31dc29b056a233c310436784ce17fc1b3842f0729188642d88890fe6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c26983d305f2038416682528fb7004c0048011003616e438d85f1075e112407f844509a213541e98cc9094600043978733005a129c2578a6b06921d1c39e802d00721f6a3fbc0010e5e0d243a3873d005a00e42b8837908da134426a84af09460f4c2df87db84da0fec38f83dd0b9e2afc343806681ff004c1d78009002217c438780ff01a6112207fc01302961f6c07f86b701ba0024008801b02c21cbc0ac815f088a1d1c1d7803b0e661cf4216871b04da1c7c3fb875312ca1d3c4c888c503a51fde40e86b68fd7180c26f47db8d6e0ebc2f8825304aa1f6c2dc84488fb7004c00480110036052c0af8159055a058439784450e8e1adc1d7808b01120204216871b0fb61d6c3f589e31816043453e81050e7a1adc39987f7008623123fbc26d0e3d1fae27a86b68fb7057c39e815902c21cbc35b873308ee28f4136871f14e62312222c013075e002400885f10816304c222421d81ca26dc12a821d035a0eda3bdc15f199d0ee64a580250a190ebe1d780130ef600240088089007a00e41dc87470842128c3ed870f106a24f426083fb08b21fda3edc6b7049200f40098009007200444738bc3179a1c6a1dcc0130012004445e87bc875f004c3bd814b0012004400d83af0fb61d1a1d7c03d0072108425186b70116022404083af103e24f422e89e30fd60ee23fbc0890102022c35b845d13c6175c51f87eb855a24223edc6b700260024008879d0f7b20d438743af811200f401c85db075d1e7650d80e5132d1dee00980110012325a3a8c1410d6e00f401d87330e7a00b44ff8bcf0a8e15143a3871f0e7212c4074840f04be1a641ab4727982623ea388c73100260024008870f0026000441a46f18026002400880010e351ade39382610d6d1a36327868c8d6f022c0448081002600240088731000219e647d85b981a6004c00480110e1d0ee62f58a6100cd0a3e302828e866b02741ab42f995e6081e53585c281770b4c0498117181501f626682e880cf1e743f5807d05f20bbc137827111420cd444a80bb0fee09b43de83b91146019c2b8820706f227dc48b42078ef6122c43888490ea220441b9860b058a117432184a70ab216fc2dc84d508da0e6c4fc894d07ee1bc4240406781761fdc13687bd04de1dec19a8895091621c442487510cf2019c40883730c160b1422e8643094e16b42dc8a0109a9019e03387db07721adc3ce406781761fdc13687bd05f209bc3bd8335112a0ee4451848b05de0b7c43888490ea225dc2e383d30796295c6528811059a2d5430a829300ce1b0c0ee82a5040d19e617c83b9114609b43de807d05de11b433c85fd0b92182c31b88110f3a1adc61d87db1066231c2cd889a8cf311b405d87f704da1ef4137877b066a22541dc848b05be21c442487510cf21f6c13687bd04e2228417c826f07721e7435b80d313f11ade45182f905de18545038b2301a21c4233ccb0712ee171c2e183d3079616b452b8bff0cf21adc36181e3054a2d9a301c60308e2188a423c159164d16262c385c680fb155c137877b066a225405d87f704da1ef443888490ea20ee4451861100fa129c257848b1402162440885b909aa194e2368b3e8b7321b40d284f501ba0b14305823f02be295c4bb862a8b130cd444a807d095e155c42482f90772228c253875101761fdc13687bd04de1dec2458a010c220bbc43882930d2607bc31b87db08da2a1c2e285891441122e1658a5280fb0be41dc88a30c220bbc05d87f708ba01f4408445d8c1623ca1dcc2f904e20cd430d865280fb01f414942f98f3a0ee419a889508ba228c44185b9106617fc61d82ad13b21f2c251888d07e2211c24582f88b7323a41dc88830b7202ec3fb8335112a117445188490ea61d442ab81f30f5a0bdc15685ff05a602544ec8643094e12bc66c8af908f2280a474c3b9110616e41758c3b052620cc03ec1f500f9220e05d87f704de1dec19a889508ba228c13687bd10921d444088829905211e42c28a02851f0a7414743b9871a02ec3fb826f0ef60cd444a845d114609b43de88490ea217fc414881107720be617c8882905317fc1b982c513b2190c253849b873e29aa17cc335112a28342c382f8857317fc1e982b888bb09bc3bd8335112a02ec3fb826d0f7a21c4424875108ba18d43198c6108da15c43ce88e9091a220c4198a3d0b2a166444d87db0332231c20d8b5f0b92173c0d48a7915ee2ffa22ec335112a02ec3fb826d0f7a09bc3bd861512322044162845d18621e7222ec871109215c42cd85a111361f6c2e383d309350cd619a88a30c9e1e740ba868d092e20a431a863912320ec409880c511ed0cd63ce817501761fdc13687bd098a09bc3bd88711092117419a80d30bfe220c5d1891d14de24a416282cb130e161c58385c71776027c4b149298f3a02ec3fb826f0ef60cd4069888304da1ef4262817508ba17fc5d1891d14de29d443888490ea2025c529867e923b02ec3fb826f0ef6037413687bd05be21c43a880ff123a2eac585491d910609c4450826d0f7a09bc3bd887110921d440508b6f0b8e161c2ba87db13da01d42368401171a2cb445f469b923a0954494807902d20084478869a923b0874494433588ba02ec3fb826d0f7a1314137877b05be21c43a8891d066a095410e810312532e24585433590e2212412582cb06692476438884904a6) (ReplayFast.packedGroup 6 0xbb627d8308856300442f142098d9a1c4410581170c41080e162872281af0ed443f800104e2209200dc0d7104a006c02a40d7803609c444b401b8f321264412801b00a709843f9401b80a6226424f848d10ce155c39c87b9003630e43bb83b510fe11b424c8749108221a45838977147a199433d86b90d8a035c0cc84231125035e4bb8b07039a07540d4804914760bb415281e304120ac4101401b8f3203143eb8c3900a60ed444c874f0036264c06b474f81a21e62029c74f076a226424c88250e721ee40298893158a1d44433405391321ce43dc8499104a0ed443f80530e9e1d4c3a8c7510f311d4e44c886711722b9a3a8c6130c6a0bbc61d874680a706642c18513062e014a3a7c3b510fe1ce43dc8899071a1d3c2b8859b0b42224c3eb80538b8e06643a48841132a07340ea88c70a262d7c5bb85c9063602941988b0d0dd619cc3328ac900a51d3e39c87b9076a226424c882506f218e43a3c26f13f103c61a080f08e7f30e43bb473d856e0b9a39dc42d09ed1ce61368825093300041da887e807f126401f46f590da13d40d980dd0de91cce169829483ff07fc2e1472f87a228ba393c0e509e906de0f881b6817700540f58085023d002600480ba8173002405c46218012188238fc0090fd90aa600482a881570024055432b80120caa38bc0090f591c4e0048b3c8e23002439f430380120c0a184c00906110e1600483848de30024482438780120e1a183c009060d1b36004873a86f700241bd46b78012210a0a3c009028d0b4e00482d28127002404946a18022111428e469b83720222018c03112911926216841e8a47175c01d873104c21d0c136826f0e160c1438b4425821a0ab4605431187920c421dfc3bf08490c16004860b058a08fc1838309060a21b427a8961136e068c06c808b0e2610a42d484a30c910b0629182c080cf23f4033468d9016019a33cca3700cd02ae0558066864b0c9403345ed985a019a2f5c8a900cd179651280668b732674033454d9952019a2a5c92100cd152643d80668a8f148c42540a98152019a2a2c9fb00cd150e55f80668a832774033453d93de019a1aec35d00cd14ee50e80668a732a5c0334537958e019a29acb7500cd14a654f80668a4f2a5403344ff93fe019a27ec95500cd05f60be806689ef243403341bb8376019a264c53500cd06e60dc8066837b06f403343418682019a263c4ff00cd11162a18066875f17ac03343ab8bca019a163c54700cd0ae62a58066829717b403340ff8a92019a079c54500cd022e2a08066811314ec03340818a72019a01ec53d00cd00b629b8066802713f4033401189ee019a004c013002200240168710807700043de402d805a09c43ab403988e62e32016c0810116022433c83f70de21cbc004801100261c3c35b80ff01e609bc0a584c50116022404087330e7a271415c89e300761a34156875b13b22edc07f8747007a00e4251842108621ce4262873d0e66271435b8643005a2c4c37b86fb0e021a8416381690d06042410f804519150b1e37b80ff0e8e00f401c84a3084210c439c85a9162a1adc399873d005a01e40258105021202841ac830d062a0c4c36e88f10e9e16dc12887510ea50ae607f84c50e7a1ccc4e286b70e8e00f40168039047e0dcc27a886d08ba0b1445a8b1301ba128c58a821f0dee1bec21086910d0610c408987390516012c2af81090dba0284509403b81fe131439e8733138a002400880130e1e03cc3a3808b0112020401e803b0072278c346875b058e1084218873905720eac3a985eb085217842ef8541052615ac2de43ab962a1adc07f84c50e661cf401687230b622e8c0a182cb16261bdc37d86dd0d0615d41e885c0858f03fc262873d0e66271435b80f30e8e128c32085a905721ce4218826d0e3e0b1c37e8066858f00f401d8039121a17ac4e542b981fe131439e8733138a19042d480f30e8e00f401d85b10ea627fc3a7824b8afe30aa079c0130022002407980010e6103ce004801100261c3c35b80c902960394079826d12da1c7a079c0ff00120044009870f0d6e03240a580e518ee0ae43ad85ff1746286c25883df082a0eac079824a85731adc00980090022193c66982b884971adc072808b007a00ec399873d0bfe0ebc0ab824b0ea60cf429d86d50b7a155c36e40f38d6e286c22684a300120044009870f02ea1ce41ef80e5082a0b7c26287330e7a00b4163864f0eb611ec2ff84b7075e055c165824b0ea6152c38f869b01e5092e469824b0a5217521d7c7330e7a16b42d8854c8757004c00480110e1e102c1d542f98d8e0a8215cc4f5100103fe004801100261c3c06486b701fe090c12085d30b9a11143a3801302960ebc004801100360ae46218645059a09343bd86cd011602240408105008a008c39c83fd085a23ea15cc0890102022c009800900221c9c00980090022006c35b80ff0482174c0a580010e5e1adc399873d04da0fec38f84c914de122c53640ff80260024008801b0b721c6c07f82f90eb611dc5f084d508ee1adc399802d1406129c257839305710be6009800900221adc2dc85f1075e1124222874700760be4400886d0c1622d422e85a90946131c2f083dd0bb60d742ea852700cd131e01c8abf0b62019a17cc0130012004400d814b0d6e16e438d85f1075e112407f84450e6600b43fb87db08de)) (q (ReplayFast.packedGroup 6 0x159c2b181a30a8e2f6c1d5881b0152062a06fc3f70aa601d2060c0ad03b603140688731018202143fe80e310de0792060c1db018a034439880df11c2131a056c1db018a034439880c90182208c1f880fb025a049405684bb08d6177406f40ad824a04ac09683f104321dc4309846b029205ec21f80ad0bce0e541084219810a07943fe40fb8182076c06280d10e6202143fe80c907ee03ec0a981e5905a18145064153810a264c0a940fb8f5203140688731010a03242438153104612ec24383f107120df406280d10e6203ec2ee84fb098e0b0423585a30631054e30d806481f7208c06280d10e6212ec24383f106fa02143fe80c900ea05cc41581c104ce10cc09887e309ba01ac1b7865d07b503063d480c501a21cc404287fd01920fdc20583df018213ec4bc8463105a271c24380df02e607041ad813100d608340c780751056099c3f180fb05b2054c049836f037505ce3fe80751056099c1d5816d86de1f8a06fc12b02da05cc04981e510b903065a080c90ece0f7c3d480c501a21cc4042817f102e0fdc41380df018220ac48183fd090e0c6c03a815502da05cc08181090126012410c8912818303140688731010a1ff441380df07be102c1c4837d0f5203243b382670fc603ec11f80e50b4622ac11e83ab098e038c0e0813100d60b641ad8153012606ec060435b88c20f0a0e0c46708d2178a071c12b042e070410a40df8896076c3d480c501a21cc4042817f102e03243b3872d07ee186c4c9806502aa2d041ef88bd02060ff41cb80df01c60c6c57b88bf02122da4024867e83b7031406883f70ae20d6c41183df03b608f423188270afe316c41644638e6223441ce423d891a121c4e3882c83b715c406280d10e620fdc28381db105a15fc413839d08c608f411183a70031141e27d84c7058214044d5801886b715c406280d10e6203240ed882d0afe209c27d839d06b604bc1d3821704460064481848686b70e7427d835b047a0df41f8805f0bc60cac2f7827c847b13ec04284631596088c091823c86b70e74491835b06be118e507879286bf13ec0428acb0a0e088c11ec019134626ac0e081308447198c0f68223042a01ac11e435b8bae177c1be846300be0d6c1af841e8a0f11a409141db8f5203140688731010a03244c987710c6e1844309840516c21e4c4d581c1959602b432741378002032432580c501a21cc404287fd02fe1d9c1fb81c704ea183c2b881370816098c0ed87e3104e15fc41689930ee218dc2fe8afb058a0dcc43681c108b904de00088230c1e15c406480010ece192c06280d10e6202143fe881707ee098c3f181db104e2d0411f83df117a0ff428385d50f3a04da0edc1db12460e741be8c588c1f032400087670c9603140688731038e02143fe817f102e1944416860504c61f8c50680390cf1076e3e8860f1246076c507460f8fa2183c3c94679968208fc1628a0308f60dcc43689b7116a117410f8b130df21bdc3578cbd0db9194606480010ece192c06280d10e6209d40e380850ffa05fc4c9877104c61f8c11f83730c1622d422e82c510da087c4db81c18e4610fc0d981c11625193e0f280928c9700043e3417788ee161c5d9401b87b205dc00d4649858e0482271c3410c9110e62498638834f123c31a41378c0a069a09ac137026903c621c80f0807f10ec01f44c5891e201a224c4c5089105ee262817a894313142504179898a05e2260c4c50981006e271801a89bb137400d44e189c2006a272c4e5003505de0bb801a82db05b400d44bb8976006a243c48700351216242801a885710ac00d44db89b6006a21ac435003510c6218801a87b30f6400d44bf897e006a26cc4d9003512f625e801a892b125400d44938926006a1ebc3d700351246248801a82e705cc00d4497892e006a247c48f003515f6328801a886710cc00d443d887a006a0bac175003514de325801a8887193c00d443b8876006a1dac59b0a6d00fe2ef86110c2600fa1a3c3af068200f2178c04f06ad08e6221801a81af0b1433c4079878e2ff2029c2c50ffd006e1da80790afa1cfc00d887f01fa000441287390f7209843f9836f05e1006e39c87b900a6216c43f80fd0002209400d827f112615fc1388897140611b4190807480a703f443f8001104a006c39c87b910d221043a480d7112e0d1c449823900a50d1e43f87390f720d24000882504c21fcc1b7823f10ca149c44442f1802201e400d80d7112e21fc3cc860504fe1ce43dc8b9505e201d423689be85e30bc41a342398c0a09fc2bf886316be188c236807502aa269a119c2390466024a32ec3af06822f0a1a3c3470e2d07be0f785970429188659581d3009219aa16dc2db10c906161c7831d101a0cc204bc5c90a1d01e603c8b9480fb16a4045407980f2216c03e87390f7101f60bf879900361f5c61c87770b120f442c385c3009e074c10f899b032e21a442080d310fe000441282610fe6258c4b64079869206143dc8c390eee1e64420886900361f5c03e882501a621fc2c385c30b1225dc0bf874904c21fcc50a8039012e29b4081807900f603745a4409792ee028419886eb0dd22cac04b88f101ba2fa432e407d853e000403e4185830a006c30d891f04da20920c2c01b030a1f5a29ec1bd031d12662a8896a88470ae429e43658bfe08fc14e82c509ea251409983650d2d) (ReplayFast.packedGroup 6 0x18d4246879480e7220405187d302ba202403987ef04421ed41368821057609ac5e582e7110e058430a855284b30cb4209422181461f4c3a081dd8332160c0c2848b0b8e07544638513079a0f2c1e980230b920c74368839480e7098444080a30fa6160c3a088391042098c3da85c70b8609ac0c2890b11ae251c0b083cb0c7e0afc3ca820700e613420aec1dd045222040ae80a30fa606162c1819903aa144c2e38b7700460d440c241dd81461f4c560882082bb309c440877301461f4c05388210e8220e457f8afb03ba1fbc0ae82690d621ed41cf807e83bb2bec57f858308ba129c181415d8b061fbc13487b5119221e2053c29909ad028e0518571014e077444340a7814e09840ae882083ff0d0c016415d85ae057444281ff0f6a202414d86050c4e11b4174815508a21e520ffc263014f1fbc05382d7101207fc1b787b483ff1fbc11081fe814f0b5c40482c5014d08b600885350706147a053c2d71012028c11f85710f2a195c03380110a6a03243da851f10ae1dcc4ae830b136e0dcc027835907a2029a0aec5f102b9028e051816f910a057602a82711041028e16b88090146221c302816f02ba20820b7c16f045309b43da416f85ae202405188870c0a1e5413087ef0c4611b43a08839045205d40b788290ee508a6137807484430abc42740a38146077631982590c71028e0ee88870b42166405187e683ff09b441041dd863e20840ee8271110907de1a0855483bb0c7c41082d710121d0441c879504c21fbc0648773140611b413687b500ea20a40ba415d853618920a3c3af068227c2053c0110a6a28bc4b340a38c261982043c2ad119d01ce226860906da112c443846d0e822b044048073110209ac04381990de6120c41e864512ee266c11086d306f20c740ae40878e8222040cc86451886075415f816d009209aa039c61500e5018e08d8063187501ce56286ef0fcd018e03182d90fa60a7c44380730ace08b40984073855a277a031c2d90fa60a64404829f110e185403180a3028d018e16c87d30532202414f88870c2a0a5c03181f51069018e03182d90fa60a64404829f110e185414b822903ba17c415681f7163a021c006818d06f203242b883b104621dcc03987e70106029c2d1825b11ca0d6c1f888d7040a13740ff84470b620d722d1c2df05b9159e6228131093e1f9a16cc2d5055a202414d8887019220d44c98a0505be0b622a9c4c50c690b8617087d28a9f121424980e28a8f1194260452384fa1ea400fc5f1003d141e30a88ea89c70ebc1f584e289b70c74369812c83db07b42cc821289b30c2c2d583f8815702ac3464463853e118c17444cd845a1f9a25fc587140508b6116883488d716a40164469813a0b02233cb410c410d965a08364800f2d0400340b3968202ca231cb4109990ece5a083b288c32d0456f41919682064221ccb41117d097e5a0825e83132d040c4422596820892219cb41138910165a08ba686032d0418043db968227f20b3cb4102cd0a265a0828887872d0458043c196822a421cacb4117fd0dde5a088c486bf2d0434b432d968225a2190cb4112250c665a08686860b2d04521430396822a1a160cb41161508f65a08a1684472d04588422196822aca10ccb4116a908465a088ec841f2d04370420396822bba0f2cb4106ed076e5a0894c83172d04334417b96821b720bccb410dc905ce5a0866e82db2d043414153968219fa03fcb4100fd05265a0867c825f2d0451d412d96821b7a095cb410cd5048e5a08a5682172d0431540fb9682258a061c4430871030657183df163e1bfa00cc01900aa184c30885dd018209b44158a770a9e25ea060c0c30032030430986150bba03ec138826f17de0ef43df851f074e18e417a840481f7185400c881300aa184c308882b14ee1ea43f1859b06de14a2061c019017b015413082671055019657d8aff079a0d4c1ac804d145d006600c85dd0b36147c1d380c10c2a186c31c80bd04da09bc17a8064817b00642cd80c3017a18542fe80010f521ff4033826304061f8a061c0190b3602f4060861510121ed413680671546208205ec5dd0032166c28f83a706460c2c06080fb018a030c05e86150bbe18e43a3840502aa05e426c84db0d6e042c42b89810ee5042e0008901104503ee06080190b36177428f8323074e0c2c30a85df0c721d1c07d89010002206c3fe882302161d9c19084048217099408582a90fc503ee00c85dd0b36147c1d380c100560c0c30a86390e8e071c4d186131012208415a89750fa6085c1af87948033184c3088615107600641e085231265030630986110c2a175c2ee832d0182147c2cd8b53107600641e0896f007629dc0678c1904c20c143a140e394ee20ec00c83c1007503063088613065a177428f859b107600641e0803b04da1cc2056c4ab15b102a65a080e51236088408240858c96000409b80c501a21cc406483f703b603040a9882d189e0314068873101921d9c04287a903b603041fb8153105a02b406f882b04ce038c0b980a90a0e03ec0f68223042503ee04280190f2601bc07d40a98f52021409180a900320ec41d2813111ee13842fb84dc815302143fe837f03da14042b38563031e062c219821100d605b40dd80a901260f6c25f84dc8247083c07dcacb024604c2071c7a907ee04bc24a8a7703da140410a8211031e))) (q (q (ReplayFast.packedGroup 6 0x31c13e85410075041e126875d01ca1e2c3c481690f3609b43c0825f0f2a0a943c7804f020e04d40e4899a854b1e0435f84fc84bf1e24126875d01ca09b43c0878b143612dc12f81c9820a2fa41e181c90596095a12fc24d0eba286c25b878b04be0a941e181d4854b0b2c5ac815684bf09343ae899b10c905a60b48783049a1d74072878904b21e843c580030b1a280c10481990d9e0acc5f385210b9e104c25882db041d05a6126875d01ca13d412c87a10bfe000c0fe825f0c4a0a84364869f0f1203941368781020a040c48d804902d1097e07287890bfe1614136810506ba1e04024804f07ca12c424586bf0e510966126875d01ca13d43c380030c2a09643c484430c6a11b445e84c484b309343ae80e50e321e2c15d847f02ae095c456852b043e12dc2588b1b02a629ac1db83110f650936137878901fa033c135420586360eca100c26f0f1106060d284ed0c0209420b1c313132a26644f9409b81360cf437686d50c0e05ea04dc63d0401000e255809b1436043c5de80030e05026e087828112a2249c0728003100901064818788800712ac6118003049a102c17f85ff00820b2c16282bb02c60fbc04d847908e2060420682018baa08042ae833d032f1b5c0964181971e104c12a83e70a560cf436a86d90d8605ec359855f0ab218941508205030206cc0cb865e82c712ac12682cb059a0edc152852b04bd01065bf810f0be22d74001863d195e16b42558bbf171e102c17f810f00060b3416282bb00821ff440a826f08e211e43b2815f15f1010600182bb02c61e24020820984da1e020b1c4ab177e05545c7846d079a043c00182bb055a058c41682f704da09bc10487c10efe171c3ef804f16de03941cd897704b1058e23b80d300e5043e1e7816300060b2c16682c5057612ac2f8810f07de0f4c23685c70ae211a420b827906f21d9220bc00305760b1425582cd0596058c1e7810f07de11b41e985c70ae2105c1bc87a688d310fc31c409991f202621f7c3ef09a11146008851a882f102c17f83cf02c6186c00182cb059a0aec255810f08a20f4c12785c5099e171c49d84130ab20e6c1f2818b0de6105a087c4ab171e102c17f8469076e1ca44ed898d14d60f6c087446989562e3c23444178902133a1e7c4ab01ca105c00181630826172c37682cb059a2e3c3bd83b707ca102c17f8caf14d60e6c181424d8ba60934209425f84be0952152c4ab0b9e0804208425f98e231f2100c5c90a4a1bb20b1c0030956279c1278bf081f303e406789248293033c04cc76700a309b43af40038b5e12ac2058ca305fe22b44888647126a03ac07485cb0c12181c1288411043e14ac50084cf0132052403f8729080a19c4358839706b2097c02880030365026625589110c12328c20582ff0c8e181c45680eb126a094410f85cb082214ac50084cf09a603a43e5847d079e2ad40b1809906b20e5c0bc818b03b604b436585c70de61c242408313062a164c3328181030e0a94100409b8132026c26943ef8142133a1e7c0770956102c17f89110b961824303841114020cf426786d502f60e6c2e3404189561c643c583cf122222b432389350c12181c07580e904a2087c0d2825f1402133c1ac8397080a10e40128040879f1c643c584ab059a120c20985d30b960f9c1f282550dda069412f84a9079e0fbc1ac81d5072e00942d6843889531e2c12f8719079a2f94535839706b1120e15d82cb059a1c6425580e5049e1144234c3db177d11462558c68888f1e24228844686f7031c06a837a88a3033c3ae804b162d111e3c480010f290f0613f80748707040c234810486bb1c643c580e51236040c082809d058229ac165864286b717fc4ec864304a616b40a0818b14810c7e0c586fa85d323c43d9825101ba069432f42d9932207340c989d302b22b5418285c719a2170a0acc04903a504be4c8812f02b228d456b41598352069416c83770cda05641e084d1199212a421c42d987c62c7c56a884716d905be2a8890682bb07d439540a7891e18c2051c4af094e21d42c08302808301040ea407380e6028c443801918c20ba431940a381461f4c2c388e1014601cc053879502ba05bc44387d3092a121c266828f101105be039801102de215c16c86490f690b660518073014e057444387d30b0e0b642da835b063e20821adc587107209843f7826f160e171c3b983d112ee0d4602780fb02090b6605187d300e6029c0ae8887057b161c2e1416f814601cc053815d110e1f4c2c3816f0b52170a0b7c0a30fa601cc053879502ba221c2ff80f30b0e004441c853b10fa269431185c30b8e20842d683c507220984137817509c2083c3f7877309460f9450c415d8032154a053c79501461f4c0ae8887014e208414f84d70579029e03980a30fa6029c3da815d110e161c1378bb502dd057616c8073003231840ae42d980e60b64443832d803230ca16cc557014e1ed405187d300e605bc16c80a3134a1f4a18fc29f128905be2c380110e8220e43b98677104225dc30185c70b860f341e585a910ae05ec07986d50a760cf443e82610fde2c1c19688b0814f05bc03980a3014d0ba62ca815d82ba1f9a053c06700220b1c28e83a90fa609cc3b9826d104219dc05384d7110e20243ca80630ad90b66137882085af015441042bf88da01d2134c2d30525088600c863282bb) (ReplayFast.packedGroup 6 0x1f1c1368057086210b43e980df0692102c240800905561b1436b833b02a21f6415287c30f46109c29341518902037c00482ab0d8e1f2456a849d01ef2b440c540578962015c3c140698bba004c3198c610b49015e02b85f9019206a43b0405780ae0a943e187c90e4201a407b87a319661d842fc87d30dfa211c29387d905b2068c097817d01b2040207bc1510f8a06bc0a887c50c1601a415287c3075e035c27a85e101ed054603482db0be2015c5ae8615043e09e41a083af07e6047427b8151083d09e613c8341075e12043e382a5077e17841a3853b06ce2f1213cc48104f21f1a10fc2db0b6217c402b8b5d0c2a09fc034861b08160d2400484810f9207cc3ec821f0a5a0cec36a86c3054d087e2d885cf09ce170c2b8863708da1464498830b07f21f4a034c05708160d243e480690aa20ae43ec81f38b6226cc19d85c30dae15cc2c084611412182456c41af854a2a743e1406985b617c402b8b5d0c36102c1a4800909020a943e187a3035e01a422e84f5094603642a2406989021f1c3e282ef00d106be1b782a30d8a1b5c19d842680d30b6c2f8805716ba1854152834105260a540a78069021b15ac11540f781b213da034c3af083e17842ef808b044e0a4a02bc4810f8e110c2584009896217e43e982a50f861f243908259017e015c23a846f001201a44238206801317e412c80bf0fa6015c237847500120a943e187c90ae218dc1bc85fd0f8a08fc162835f09e901a60af8b770211015e00482e30bf21f4c15287c304b202fc10f84810f8e03f43e48721147a0a143e283790a0e15c408688e3029e115c02b815f086d015e16d82a50f86000c3ea87c90e4230ac24e840107f6211c3e6831b07ba173c53585430a5e06bc144400985c617e43e982a50f86096405f821f0f921c842368a3d050a1f143c1848d0c5a18bc236850505b60a943e184810f8e000c3ea80fd093e24540f980090106130402b80690a621452034c3af00262f34472405789021f1c0f9800901061c5c15285a90b620ebc00988e50ade21cc1ee81f501ee0fe43838c8705e6015c034853b0a8a0d8c0584285847e0b143058afb06e621b41438285116a117422a855f030e042e50084d502be042a171c5f904b21f6400c87830dde0b8c31b846d091a245427c801909021f1c16d80bf054a1f0c00187d50fa609b43d18311075e136445343118b62243c46c42e38bf2096405f82db054a1f0c24087c7043e000c3c187d900321f5431782e307e20c443e2811b0a0d0c4611f82c50c160a1c566845c843f17e412c8783035302fc3e983110fb2087c236848d093e245451e81a913161f320d4c2a50f8612043e383110fb2184431985650ac615c43e487210692120c210826d0f4626445af81010352197c10c448389021f1c18884d10fb1108615287c301ca1f5407087c90e420ebc1a0853b01160ae40d182d90f45087e18887d9017e0b6c15287c30c6a1a242ef85d70bfa0b1410f80030e461f343ea852908ba0d044dd40bf8fa608843ec84a90ae202fc61587cc817f12043e384a904421f6422182a50f861f4c1a485250906036407287d508620d0421084f70ede128c2ef863518c2125c22e80bf0f89120e24087c70886120c294c2a50f8613d434441a985d2094c12b86ad17ce06a447781048a4b12043e384d189a2145613687a2895312043e38443018618e431984850c222452110c4810f8e110c254822089a30a943e187c90e42264429884d101ca286c31f8c7e89af110c24786110c6913460d68a8113a60cec36a865f03260732266c3eb0cb90ca61d7832889631f7c06f825e89530b8c24283ce836322bc0d882b71165122661481d2890312043c14483892e1e0a240c0d305be192c3e9446b888618e20a7c14f0a8d087e3e98313054a1f0c3e4872106e611ac072845d10da087c45a446b854a13d43e1446982c2251c07d8102843f087c49f8a8906b20d4c025852b145d105e27d85e2882700442d3851e87cb15c428b851508d6170209bc1a70c72177c3088bdf0811037e06f826d01be04dc3c140df85b60a943e187a307ca1f243908bb308ee1e0c65987610c9600040ba80df04fe104c5e88b6905421b1c360841701c20f1c082825300860904121865a882f05b42e38b7701420422209c3e5176611ec01c87c903ca1b2413f800105422512206c4a309b90f9612c85750072105c3d182db054a1f0c2ff87c907ca062c37d817b0e4215fc2068c1515b20b2c1668219082618741ea441785b60a943e185ff0f920f940c586fb025a1b5c0bd87210afe122c3ec8413082e190c1f7839f0431105e3ea85b10b7e0cfc29382f10f99104e000800301ca246c1c1423d8482086411e440d8fb215c403343ef8c82190c16683d4854b098415243e588f62cca1e7c0190c690f0e00c82b086530fac216832887330e641c9835883ff10ec215855503fd0e6e22181a6869713a42d889b30a1a0d2c2e0435d88562ec20abc2b902ad05be27d816e86530d0427b815111a900b6008802d0a72158c294415182a21302188c0190c6618d424682e38b2a2e6216dc7dd04e20a96325825f8bf21f4a12cccb30ec107262448328837308e42f54169853a29320abc4c703720d1a083c2590f4209343ae80e509ea1e1c12485f1020e0b7c15d800108fe055c12b87950a560b8c14f878301aa)) (q (ReplayFast.packedGroup 6 0x35e29882fd0043035c01081ad01ca234a010c0d7035a274c16188d90a6613c401a8bdb00422cc206bc1ad01ae1dfc298877911b21724299810d021e1dcc0a7876d06721dd411080e6829f139c19389bd0b85043e0d684ef09e2173c0a7810f0ed9053e0d683fd069a074a087c5d104aa1c543b48349121e11cc23d817b0daa0cec07480210871043606b877f11b2173c49289c70ee5039e46f893681af16c40a487150ed202560d585c4811308143b1808901ae02542cd83a70a3e139c008826d021d025607380d7118204343b2860b040a1d8c162832d0c9a1df40a48723012a13e40a885e30a4e1cd4453410d81ae13e40a482050ec60cb4326877d02a223941ee83eb114e23443b9408981ce025431b80890ef216543f040e7840a1d8c04a814901ce18d4044864d0ef21df40a883f1021a1d94472826d0562139c087c75f0b622362086c149040a1d8c3be81510712182c162810d0e46004407983410a7104361f886370ae205243b683cd125e0ac2073c48d0eb9022610280950c6a193404440d78ef2081413880898efa02240b240958bae035a044c34901120814087408990061d9c0a482050ec602540a8875f075e0ae406b82370eca1d8c401876701ce0d041d782ad05a204342f080130b7a02240d1825704a203644dc8934821b0d041d7803d0a76068c2d4815a81cf0d041d782950526238c0a785430bc214ec2b58538812b071c401876702921c543b4876302a20ebc1a080d7046e1d941b18773012a0a5414988e3029e089c2a185e1021a022a04ac2ad05a6025424e8bc1091603bc257813d026a19143238935028a17242e586070302039c0cd8438821f05243b1810f0ed207ca0b2c1490eda0f340b285b10b8905960a487630eda17c41e6810f0a0a0b7c38a876900a2071c245855502ca12bc09a84d282cb0f340b281630ae6171a0b1c3cd02c607de1e681f682cb0db41ba821f02ca16a44e688cd066e068c0444237829208143b1810f0e2a1da430582c5046e09e43b6872308ba190c5e085ad00a22bfc57d83cd00ca0c3c43a81f78b8e07dc4e64279829208143b18151085a13341b78050846f08143b182c50c1605240a885f10e2a1da43b9872308ba2bec57f86431782128c2d68a01046e09e4538854284f31dcc3b684490626292c20f4237858a182c32185a90e4605442f083dd046e27243b642378c160ecc29d82b90ebd035e00c877901ae002410287630c2a1d9416281490e2a1da42c18afb15fe2f0418140d794a2168406b875f046e25cc3ae40d784f2035c3b64279829218543b282050ec609e430a8765040a17f42ee876307670b141b78341055321b4321807d834601f206bc2050ec6035c0a486150eca09e623e877481af0d2410287630c2a1d942ef82a9003229442d086150eca08142fe85dd0ec609e41b780d684f30d243bc81c70aaa25fc217846d13161dca102c80304c21d9a0b2c16d10ea1a740b28bbe82c728bc0b98b9f02f10526401876704c21d8c202880307a61de40b18773034e123c52886390b4200240c2814882c710141e9877902c61dd410283f50c6a334c31c85dd0bae1d942b8886d116a26544a581a30b521db41a0808a840b200c1fa840507a61de431a863914a2168413c809882c710141e9877907be058c48088bd0a1211b431a8cd30bfa1d9411f85d482c70f7c20283d30ef21c543b48ad7193a058c1d9863519a618e42fe87650ae209144a582050a250ece20283d30ef2058c64e8ad70e2a1da4236849313e6294418d88db0765101622183f88767252c28784ed07650fe6401876687a70f3c19683d287eb125c3ae43d3890a124c46043cb81e625aa1cccb21001107262478319197e15c42cc80e30a1a0c2c0e441d983d6281c505825b03b209f218cc48f0c6d06ae2d883cd07a60f2c10f831917e2191c32081ab0b92172c30384050a5a05ec1718b28863316c41e683d3079612ac257831909de21d450485b283ef0cfc51786d5009a0e640bd4111895e0b34088813d026a0512040c08b03ee02021f3c4af139a05ca1b3c48706210d8e21684cc86bf121424988768613131c1844335800221f218fc5f10bce015441143118622124c1fa4311801e125c52442e3895a31aa16dc0a10669026e25586ed043e191c2e685cb01361042153c3cd009e0d64285899a854b0f1c1c142a388e23154301428988f22e82142c039063e2c4a016c3ab088a00b213cc1990011067e0278a110e5e0d620c1c183033d097e2b8895a84b316c415e41a987d606a2110c77308561dd210fc4a71705087623783f8835f1e2c0698838835310ac154417d8032125c59040538c16014a0a8c0030ee9037e43e80030fdd02fe30a8019101d027630580d680af0f442e3400984be12c43c1800909021f1c221825907ee06a2004c0570f9a0b6c12c80fd0962186c00484810f8e0a943e185f105561b1436b85f9089202743ea83cd04da1e8c17886fd067d02a630b87b080af015c258409d854a1f0c04e82da80af12043e3826d00ad027600180be80af054402b87d506920a943e182db0f921c843d18cb30ec2027406f87d8813b0394054891b067a040c08286d5013a010c478821c82a3015c3ea82a50f861f240a887a304b2039448d8415020604142e983e7013a010c1bb825482a3120413687c681bf000c11040578902) (ReplayFast.packedGroup 6 0x15c43c4803b09f622ec3c386190302105c10b829704b62fac0a682dc8143012c3c480130f2a0d3c01f80a1065e033c01d851f0a3602e407b80fb95461e1a07bc5d903b2178a050c78900261e5427d803a809704bc3c28789014200fc00987950f16033c01d80f70eba05fc3c0816102de0424081878f008a012c0d880fa825f0e2c07bc0a100261e54067875d0f1200ec27d803f14b61e3c1938abd0a3d02863c480f701421e8207bc03f0026006426281c28167004c4ad830f19a5028e0b0873d08d101960a58064807f004c3ca8789007e00ea032c12f0f0900fe3c4803f00ca0286009878b08c5019600a8789007e2b043c380130f2a1e840328c5f07020572032c789007e2b043c3834f00ca0de4669843f0c2a1e5c26380130f2a0d3c3cf8943020e1e140a58263037a022c3c08343030a13f43cd4065898e004c3ca83af07d623943c38a29151d00fe3c4834f00261e543c5803f0f0209cc131875d0f0a04bc032878701660abc11f868f0f42094c3cb80d907d61cec01d854b012208ec21f81a880cb0adc01d403f8f120d3c0098795038e00fc06a80cf018e00ec13e8309030214f201fc7890f0e2a3c0fe87a100ca00fc3cd406580261e54008801905ae101c1cc403f8f0e1e2454781fd0f42004c3ca878b0e320ad4173815500ca00fc2e383c50142182c3228b0d0946132c03f815302ce1314358828305d21374057843b1551019657d8786807f15cc2c085710f120b9c3c38a8f03fa1e843c587190c16190c3228b0d0b7e00fc3c7844701461bfc0b38a2f05e100fe32284a300261e542718797122200fc18c4013802606843c480f70f0e01943d0834f0f3e17fc5d1878b04c21e14083823f058a0d6c2398211140503de100801303421e241a7879f0f420eb43c5871904fe03dc3cd826104da1e14137829b0f02041c3ae848b0f2e149c3c7804f1302275409a82c10142266c5b78359004a187a07bc5ff174615fc5268623054211cc07b86c68423004c3d0860517460eb43c587190ae215fc2ba879b0022098403385350a3e09bc3c287810f1e0c2c3ae837312ba013c1ff821107a20d6214dc0130f4211dc1d68a1f19be2ecc3cd801116f5080614d80130f420d3c3cf820100021e242c3878b0e3209b413087810f0a2c1c15e89770bfe280c083848b0b5a2e8c239843904860374152835a8537004c0bb87a084031d7400981a10401097e367858d17a9004e0098785000209843c4412f869e0ecc3cf40138806004c30a861b075a0fdc0978cd304be31841e9846d09421aac22d845913ee1e3c15688bd07f61e5c2e983af0682230a097c34f053610fc14d83fd08061e2c38c826f0eba211c16c839f025d101616f843e8537110c14d440387fa0d3c3cf80130c2a0eb43c587190f3600440838797075e149c3c788e5080600043c48443079a194c245800115aa04444cf83db03ee16b45bf43db945e29141ed44038c2a334c1968c6108b629221fec00104121e221fac2c700220ebc2dc80670616165429c83370682300c3c743b3820e0ebc3cb43118c1a20da009c0010f121e1c032844307ea09b43c0834f0f3e1e6c30580130bba175c5a780c3029e0664534878f04c21e1408383b30f2d004e032844307ea09b43c0834f0f3e1e6c305861b075a18d4319848506220714009819914d21e3c1308785020e1e5c1d783b287eb00641e7832d18c21214524406580ca0f9e130878480cb0d3c3cf860b075a1e2c38c82c5047e041c3cb83af0412214c128825308ba2b3c5e088b50396068c06c84a30b5201943cd81630f1e150c2f083b280cb1e5c1d6878b0e32149c27f878f066e0f9c032830d02f10f4e3d08cd30c6631842428311065a17d21d6c29b074f09b4130878100421e121b6c5b101290d3e2f8805514610d3666a87888677000444342d7821a147a00fc271003e17c402a803505ad0ce63f180010fdd007e138801f17f10cce1f68403037d00ee06a80c700750c3e0e28c5e85fb0004413429b80021e22149c6110525067e189819e83fb0a6c3c4411f8302047a0e4c3a9075a1022004c1c9001107660ec8008826f07f409b406983fa01a216ac1fd082505f60be800885a30b5400441ed83da00220f7c1ef001102ee05d8008846708cc00440b98172002215bc54100110a4e61a800884f31534004425583fa18ea0fcc1fd03f106fe0df800880bb0174004423b8ee2002211bc1fd0d4908d632c800884430ccc004421f8bca002210bca07001104760fe811c842b1c44004421394f60022035c06b0011083610680088417082c00441eb846a00220f3c1fd0b4d07162cc80088357165c004419b83fa1692036c06d001106060f5800882cb0854004406f80de00220adc59f0011053e2d08008827f084c004410f842e0022086c59d001103c611d800881cf0cfc16d4085863610e202ec5010cc501660f3800880830ebc078834100ba0ae40ab80590de100862d88020806b02143c440218042128c5f988d8804300840208035086a24da04fc8911116208c0e28019088618ca01ac0e7035a008407e88b70a66234c09f803511b21724411840f0c8100d601a82b70b8a074c04f834f091219cc0954041916e0aec02040d7974a1e5a020c0d700420104073882d0032033431b846d155e0e7418580cf08022082073c26f0041010630d826f0081)))) (q (q (q (ReplayFast.packedGroup 6 0x7c0aa80a306561c4c2cd8595082e0fc453b415590e604640aa8296812330f4048801f035a14dc12c882c835b007c0d482390f9e28e441385e9130506a613a87a904ce206c3e787e3035a2f6a0cec337068224b44114131859605ba003c131000d063624a800680d701ac003406d80da001a094c129000d0496092800682e305c4003406f80de001a0c4c49f000d046e08d8006824f049c0034117822e001a08cc119000d05f61ed82c082eb2b8c142416f956e0e0a0b5c43d03fd04de1e7813682cf0bec26d416187c208720aec5ff0c8505560c681f8827b0b3409e414d80220f2a09fc01f0d5101fe242807e812309d4048413b8016301a097c0010015047e00588208197086c516407f888629fa031c13b11fd005600f88848017002c09780548017221c03f88090196220416f80150f6a04fc0058ac506f2166c0718063000d032e00a87b504e6200c065811f10721d042c182e70b860d1413185b50fde062411286af029a00740d9414d84a222cc0ce88f080c701fc404806300a9032e00a80cb0f69047e03f82e081970aec13187ee801701cc2a784930c5e032c27c88a70a36002c62c401580fe202400a8881027e061408f413f80e601542f8840482730e3c1c98512802b221c02a807f101217c416f8073087e00540658379158a166c3f3800700c7018c5fb8c3a8197153c24284970e5607d40f4871a802b001c00a883480ff09ac02a8a8f0532001c16f827f0be201cc15a860b110e1d0406587b504c61fbc09c8881087e1c8c1b9868f10da2b7457d8b1b02e601fc38086b107aa06cc2298244827310fc0be40cb838e03f440482b50be20b7c0398007087e032c5b5412f8be20b7c5be8072823f0b44003404188820102069c2df000e0bf4069411388f61644311410d8b5a0af2069c0d311010426505878c820f15f40dc40fb82d6001a07bc89100061fea06bc487000d0356246800681a30d9c00340cf8bb6178430582a88197125c24880c9867620b2063c4bd11b90316275857b0a1d030e2ad87a88173195440d40b7866a208a05ac497000d02ce02a882a815b08fc1ea86f70d2205ec089855f175902163e080ad10aa1e9c00380850f76031406980d101661ed2042c0070c0a1c743d580d301a203143da870b08ee162c01c840102fe28f42bc80848167036c27d870a815b1f0400380d302ee1ed2053c2770121028e068800681430314003409184ce09c4291408f80061eda043c1bb007901e6065800680cb053c061404b8b0e27a2021c175000d00fe0698006802703240034009839e2ddc198400780261e541a7879f00121e6c003804b007e098413787810f0a1d744eb81070f2e01943d0804306c61e3c1e682a70b8d01960098795069e1e7c00382610f0a041c3cb83eb00121e6c01f878113ae0194137875d0f161c642bf8a0308da01741ae842b06162f0c32e833707d21e3a02ec48b0c06211c181404b80121e6c00980070e3200fc3c081dd07cd010e00380130f2a0e6c22184c5169e053c31c403f84da001a018c30b14960f92004c0130f2a00fc00487a10032023c31b859b14920fb42b885c30b6200c201fc0090f42004c3ca803f0f1e0c9c453403f80261e5400487a10032155c2ca8043000e00fc16f878b0e322b142368caf0b6a16c44cf8be50f2e04e425383f50f0207dc1ed404380261e540038b7f007f110c053400980120e9c0034009800e09b43c0800900261e5427e878f069e1e7c00380cf0eba013c03282df0e3209843c28107091604244b68797026a036421582c111ce0cdc16d403180ca0ac2004c0090f1e00c42b889e8806300243c780130f2a001c01880c701aa09bc387875d073a00ee027830b134100c61048006801300c40098795064e0e7400440318ae200c42368a028063004c3ca836b0f2e13f42ff80ac8013004c2818794800f012c3cd8007068a00fa003c0090f42012c3cd857f00261e543c4834f0f3e00243d0804b0f3600fc01d817f049a1d74274850d06160ee4003878b0e3217fc2dd862308da0e5c1ae8797020e1e14131878116ae0c844b68103063a1b4c11240098f1200fc00480fa800f0d3c3c480130f2a00fc00387a1019e00ec3ae8161021200c43c2827d108e010c047805d06f218dc3c385fd169e0abc2dd838d116a2f042db89410f210176018878500261e54067875d0f1200ec0bf804b0f3600fc274878b0ae20ee4051404383da075c02e403180261e5400387a10f1200ec018838b00860244308805d0a0209742f140438f12004c3ca80cf0eba296c3c780070f42010c30a8b4f0f0e25c4556879680871e240098795019e1d740b0803b000e1e8401f878b0e3206fc31b844b0ae20b9c1e384de8063177c199400780261e544ab878902c2004c3ca804b0f3600fc274878b0076040c084817f000e0924131878116ae010c2ff80790b760c8401880b5016e1752003c789010e17cc0098795007606040bf834f02c2042407e804b0f3600fc3c587190f0a09f40e380a10c32085c14b82ad029a250411980070ae204fa050c789010e17cc00987950076031c01f811f0bfa2a82043c04b0f3615fc3c480130f2a18942fe86050f0e033c01d8217010e1d72004c0b30c2a004c3ca834f00961e6c01f84e9087e00244d9842b0876035a025c04b014204343d080130f2a056c0d58a4907da) (ReplayFast.packedGroup 6 0x4043d7826f02fe041c06787b70e4e066a067c4430682033c0cdc7a7031f02d4669410184da016a055c47f066e0c9202dc1c700b6063a04bc2630f51016e0e38bfb00a6004c020817f038e1ea440d8583020e0ae40ce805b1046286c192863f0b85016e15c80530492160c2188157075e2f0c22783f3060e0c2c02d836880830104055826f04c2029c04b805314721fa439287e50fe204041b187ee814f293c05340ab8082025c0298a39038e20b440b872d1036208c080811f0652184c05540418082066c136892a833701040e3818f8f52098c3f14041805a000c12480530b06004c02087af0f561c743db875f03e6211c1a08947019e1e9c10887b515aa066c5358b6482d316d45b2404184da00b40018249038e014c40b881b0f52208c13983f903e601040ff811e8273014c2c18c2a818b014c0cc858303ba02944e181d50a2604e40624129857210c41a0815708460da41f9805b060d041e1a28052818b2ddc0118674812f014c51c81990b0612ac04b86410b6a2444062850e8203014c0cc858315aa066c0d88b5f0566144c0f285c313860c6c35e85b503c61b6a053c0530332029c0ee40c5928e173c20882e3076d02a662488190151029e0298583172e2b544a3819b012e2b5c1018af900f60e52016c055005609c401f802c80bb08644ec402d910a08dc029802d10be0664534402d80aa00ac02980c5005a09ec0538a39020d00b601f888500ba08dc1a4802d111e0154015826f0efa09843fc80e5109a014c51c85ff0b0604042d68ba30c4611cc0bd86d5067a27aa080cb6500a5022e236818d01ae04a462481c8805b0174029823714720d040298a39075e05a44098ac3098e00b4045818f127208aa062c225007e01742ff80530b062834442405d80aa00ac13880550056031402188a5088602d402e863519a60ef41eb83b1020108de02a8233844600aa117c53b01a608bc1a340c5807e015401582710189089602a82710055031602a802b114a221411180130efa031413081d0818b1d5442680c5148e223a062c05314720d0406788130466122c02981990b06231c5af8513018a172418d8317044908ce22b8425178108960298203043601dc1ca422384da029a110c371145d0876485805283530d04067c2c508ba13d406781a88437062c21c8695022b045453e419b88ea163c0cd421187d60ebc1a0842d065204741df408584da0212105cbe70a1e257c180420981aa1f9a100c26d0f81073e05081ce83ff206c0ce82b916ca16a434d80be82c30c4c1e6816106a60cfc36b84610b8d066e18b86a2829f053c0cd41fd8c6a18cc06a88f4820302d4080419f912210c42158861033e221a0e8c2710ff1071600f8510837b00d408f419b838a25ba053c0a70f7d05fe0a4877e82ef00d407f415582aa02fa015c02b105505b608b817681a715942b1853a80cb046c0de800705a60834148405d816a18e2029c16d00ba227c069882700a6110c03f829300ca1c320b6c05d113e034c4138053088605fc31a8cd30c7218440cd83a302d905fe02e889f00a602d2040c0b50c69014e069882700a609843fa405381021eec02e80d3108a1d34009803f0142028c6108779110205fc423839f03a2054c0e186c312ee30341558021101e0c2402941d18102122c3dd41c386a2088a092c9c1079a267c18684cf02be12940be408181a609b4413405d89e607f4069882704c21fd402e82ad04da1eec422874d0bfe211c0ae8bc10512126a02ec0d3104e09b43dd82610fea21143a6805d007e070c440405d81a6209c02e81ff04da1eec13087f5108a1d340408829101e045c10a812505ed02060e8889d00ba034c413826d0f7609843fa88450e9a17fc00188470042122c15182891116020440782c5073e03ba040c3af05220a541108059044e17742de808080bb034c413826d0f7609843fa88450e9a161c02e81fc83ff074430d8b5d03fb305c069882704da1eec13087f5108a1d340e1c5ff03fa03940e141fd8916040a0b7c2cd161a04f40a28257039612d40d28438820705bc5868102838717fc5d1848b01c200e40fc8159049e070c4ec41f98bfe05cc644870107dd07de0ac81a50d0107d62ff8ba30e4e0b141b9845d0387072c0ba40cb8196070a0f6c733022e024a0e8c0d304e2209a0b6c3b1028f010c080c0a109c223dc003406d82da040402480dd0cce06940c981d080d701ac03682d3042e1dac08c8732818f10ac0634041885a010426640ab885a02ac0a3832883d3101c61241d98002280c41641d78a3a0d8451141cf81460e1a0e4ca03001d071e000803f0015070e305828b1612191201ec181007a05520dfc24b104d06f603580068373205c39680a5833229e44c8858314d2106c4e1809716be04e419880a50dd62c34564866483632bfc2c18afb035b2b5418141a9894603642a14177800e082c1484155830202ec08d829681ff00fc08f40c787d607244d4402b80562fea048c0d7018e0b7201ec5dd031d00ae1338275003e00ac413823701221ea400f8583132a206c07f83ab02aa00f426380be807b00f4016c1a3083500ae3f180910f9e0fdc22284510d420ea4015805f033a00b20aac7cf003e160c4ca881b0fc602440ce40bf81463002048c26701221f3c0d4801f0fc6291c411831f04ea1ea40bb836f147220b43fe80bf104e)) (q (ReplayFast.packedGroup 6 0x8e1918008802f0b3400b81d3177600cc5c582c0803714140044015808e0d52004c01b01fe002400d81ae801309840128009007e00aa004c01b00a200fc3f7801b002a000c43e802300a6211c3a0836d09160024404845d058a06a425381cb02c6215a028c01b007e08a2012c261007e0092016c26d0f49009600a801b0fde021400d88870e820b7c0124009803600242bb402b8c36006c00488850276084c149802c804b014c00a85ff0afe2564245828916be180c4a3806915fe0b140774023803603e200fc68b0056199200dc3f7025e008c00d809704c2006e00f80150be2006c1fb812f00120094416843f0e9620fc0fe402580a2008c004802500e10146028826d003e014c00a80230f4a000c54e87b702c206a43d7405180460024012826d0f4d009613688548047007c00a85f100360fdc09780090046205c396882d087e0094043402384c2008c55b8ae300da0096029801500460db456a899115f62bfc0288049040600940c9830507c6091c4a38311093a2db2024c6ad02a60124057405180a6005457f8ad50046264443684f501ba0142036c0090bf600540298ad500462644423848b00da0b6434a811500a3069400a805306ee19942308946804b117c10140238046009413283f8804b0984011c3f7025e008c01287a904e60fe2012c02300260142011c3f7025e018c012802280c71f8c1378762804b005400f8afb0c16006c1fb812f0012000c11f886d116a117416284f5034a16b4253806305920a1c0f082ab0d6a1b02011c023003e17c41fb812f002a0024012843f010f1ff430a81fc804b008c00f8013004900ae0d2824101d9009600a80530ec6000c4eb8089075e1dd2011c01b0e05007e004801f07ee04bc01582610ff2009407e800907ee04bc015801b114a1d544268023027e204c043846d011a0bd452c4087802a182c1628bfd047e214c004886d09ea072c5e081a501ba042a012c0090389006e2ff8015059e014a00ac009003600fc00a80130012007c012407f82da0852012c01b004a1fe400d80bc804b006c004813f004900d621c821b027a29f2012c01b102600943be807f010e217c3938035111d021e125805280ff006c11b40258012006c01f812f004a00aa037c2ad05a627641ec840c806b0dbc0d44025803e2294221829306be296200dc013007e006c0048577004a00fc00d811f008600d4443807508da195c5014035823e010c05a8074804b00fc00d87b504da047a00dc035003617fc02980250b16010c01f812f0afe25645018b9716be11b4239806900260f02034c00905f2002402986bb031613ac2d6856116d2077a00dc01304c2006c428806900e1006e0bf804300fe01a43fd8759003501a6221818e803701bc0048053003630ac034406f80120094029848b004226440438069003700942458021007e04bc00d8098805f01bc01740998866040a00dc00900a6036407080e5033e224427b85df07e6028c00d40878ae61604189804f142227541ac83d116de088433284b280ff014c012817f132200fc004808d08da02d451e87590ff6205427a886d058a08fc1b988b5034a032a03cc60b10da328c37a818708ba01ac22a82c880b718640aa4025804a00d6004803f025e00d2012c261007e04bc02d85ff00a62564004857f140611cc23d802505422e5c13680990f4a01ae393837309ea117445a80dd015900960298b9700121b1436386a7031613ac56b8b790b5a1584012818280b7002410080b500b501a64308069088601fc2498293106101a6430807f0a7e11aa02dc07f08d609b40a740598e5a205c103401b8ed6060410b80bb04d20a5c17784650035015602a802a805f2fb4035402d83120822011c12f0465007604980590521002600483f7003a01a403c8926803b00241fb8053005e04ac00e825f0332148463382b30b062d7c5cb8a39014e2a4c151816702f6008c3568b4c8013014c0178199003a00b42c1805b002601a43b98995001101a60298583005e2e5c0cc8185014a0732004c01300a6160c016801d00b600bc095858904be06642908b5f172e28e43b9871508e6031410186ad0dd206d4004402f807e004c017801d005a014c2c1805b04da1ed43af80530b060074501871d08f611cc314831b025617fc4ac829d0f5600bc16f826102061e9407080dd04160654568821a80b717fc30d85f1008b2834020cb5d00e500be017803f003a047c09781be805f0104009803f005e00742ff8053023e04bc40d812b0c520c2c083826307f20ce408180d901ca208c21881290bc213da020c01d043a1ea2017c01d00a6160c2ff8a0d01fd00760298041003a06644cd805b152609bc0bf401d8082007409c8280803b016c0208349005a014c2f88583003a01fc22180cf00d209b42aa8c2b0f6a135c24781a712de18e409b85d7018e0dec0b58343010e16f200ec01300b6010401680530b060f340678b97128e04ac136801d12561d7c0178003108e28bc080804506ad00762c1801c825705a4029410182a604ac32f86af0366274a067c0530b060d2a02dc1c7008204e45fd404180a6160c020805b0332033c0bf8185039a2e5c052c0330149033e137805b0082071c02980cf02fe06e40c240cf838e010402d872d102e031413287e280b7016c06781011255033e06781010f81033e02d80410886) (ReplayFast.packedGroup 6 0x3e409180f310290056046802f00d204ec007810e80170044065804100a6303c04f4005803e000c01f800506721e943f28725007e1fbc2ff82df008609bc0318ba3001612fc2c4810d057a11cc2da81db03ca05ec37386b1009202bc03b8b9c801700fc3f787a5002232c403a846d1406025c4f240058006007c002801304f90016005801701960074002810d160e12fc239828f0bfe2e8c1378ae303ca01c45dc80290e2a1db400a819118c500a65838977156e00d2002c043007e0044009800500ea11b40c68a0303d2042a002c01305be09fc05180a115c600a438a80050ed900a6571803909162adc04c80e101ca01b40fc870502b2068c01e401d8bfe2e8c3d7801d0e3a1eac009875f00ca24040728569119500763d585ff002621543af87a7058a01ac57d83ff062a01e200bc00b002e161c0148a0308da16241e28043007e004401580530752079c00e801300e90076008802b008600fc38f869301ea007406240298f56005c01f85870086004401580530752079c1b28a030f4e11b438f869301ea03141ec801d80de0bac0938107027202c200bc043007e0044063802b00a615c41d4830b00260074501846d00ea005c02080c4803b17fc42a87ab12de1d7c3d3844b140611ec0354017803a2404435400b8bfe00fc41c800b0f6a309c3b9848b0052161c25f8589021a0e441078017193500a601f811f008e032c039803300a200a4179810e806700fc08f8c270086004408580330049011e01f848b184e1dcc0058839008e161c25f8589021a0e44107844d002e2762023c03f023e309c0218011005615c4019c047057e280a00fc01f007e09b4064401f800600fc1368339007e047c2ff80670022036c02983a90ae2007c00980c703420fe407181d9102e112c23d806b00b61ff200fc0db007e0044062803f023e019c2b880db128a0a7c13983f9017e00cc0ab8822802b00e421c40058bfe00141ef804b05421b1436386c3003e005403d86670baa03a404382530aea015c10c404b8bfe2e8c5e8813302f607940bc8015003e19b40388bb8803f09040d288cd0432094200ac315120100162ff804d05421b1436086d70dc60cfc00a801f000a2ee40438375009501362ff8ba3091618945e88133025a05ec0bc86d70dee0cfc1f780150b7e0d5c026821900ba05cc0a08253048605ba03dc2410486199a00ac315002901b60fa804f13aa01b415086c50d861b5c19f83e905e20c541e8823d0cc901b62ff8ba30c4a2f44099812d03161b5c37d833f07de16fc178406981e20b4c03f4047808e01b400e87e680cb161c02b8a0308e617fc08982df00ca01ec070810280cb29ac0fc82cb02b9012e2d683ee8067039450d80ab096e04c200ec0d70039000e01980030022012c42f83cd14ba006431b8025031207a2025c003016600cc3fc826f0efa032c020888f08fa16bc40982ad1816046c08c80a7006d00ee1d783f101fd00ce001803f110a00cc000882a8067000c13688a500061fe43df80330076012c42f403b8bfe000c01f8885019e15c45064033807e221400881c5148e223c020885f079a013c2ff8a0d02160c2c1ac403181960044015805306160ea40f3890101a62242001c03f00660ce401f80330076000c08f8019087e00043198635102e1cb43d4857102a211b4245844b02220c0a001c03f023e004406d806700a60ce4001800110460ebc0aa80311035011607e834c806709bc01d826d007e004401987a50fde1f943b18ad500ca1fc42558a8515e6053c02240658f4a00440a787e900830554067403384da0b7c00c8003006601040a6874505fe023c423848b15aa01944e7830280cb1d1423680d5031228f44358557024a280442c84d50252057c4bb837708cd010616f826d00660ebc0448847008215c40aa89e90f5e1cdc417848b0359010600880190c6e11b4200830b004900ce001803f10721d043b987b50916211c0208571006601a43f3844b0605010601f87b50e82006431b80cf08da215c020899e808b026c19e85ad032d01060af817c807700fc01d811f008206844164041807e019408f403b807600fc06f806501ed00ee01d80410ae205544f48860808300ec2b8803f0bfe011201dc041007609bc3bf403b8022033c0338861004a00ec3e040418082019600880ac808300fc020401d823601940b880fb05a600720aac011019608ba006c03f002200941c4837d0052017c0878165001a07ac0fd4153803218dc052803305c90546019806901c5023e04787a4801f011c036800e829f0f344e0830b14ba00920a6c1510ec500c61e680308277046c003401b803607da004c2ed001104e60eb8008826f1524004412b8036070a084c109001100c60188008813f006c04f412984f20022090c21f001104561dd8008821726f40044107829a0022080c2d5001103fe1e1800881fb0cb400440198032002207cc22d001103ce0f7800881df126400440ed876a002206ec4ff0011036e163800880cf019c004401180220022067c5350011032e0798008818f08d40044037806e0022062c121001102f600d828c8177268c00440ad81b60022053cbef001102965628008812f2dec004408780361a12038c01b097101b60d5800880d3165400440538a3a0022028c5170011011e0ad80088067166c004402b8a360022012c51f0011))) (q (q (ReplayFast.packedGroup 5 0x22f40ba40038026001c0014009800204fc1b78812800f001c000826104da1fec01087c0800f028405180090159000e01f80010006202413087ef06de0212001c773110e15dc4fa87411072211c2c387eb000300042f8805504e200060008003000e098c01f82610032052c0088013040a030c05c804f001a02d40a98637007603340e9834300f90036008814e800f032c0008003003204dc1ee803f04c2005408f40058032011431a40038026000401f812f04c2047c06483f90bfe098c061800301722e8c0bb84bf0b0e015c239837100b1000e13080168003000400180b30016004c000800f003a000405980030036001401f800f0022045407c8025021e03c420e8007031a07a2003c2f3028d001600087f9000a1efc3be800f0036217c00e804f0166000c021800d003e041406c80071196223a003c0010006035c05180a100220ebc25d83f1038210a400384c9041a042200fc03f0022031200ec8a5051e204a00dc0010ff2003c40982c5047e1df402089b7111d003e00080050f7e1df400d885f009e003c05980030022010c09f80a11586028c030801f003a008c43b85bd04aa0e9405d8007022e009a011c04f004624e200ec043009e00fc00880f9004a00741bf83a1031a001c08b85bd004f024c05882f309c21394261841901ba008e0d181d2803f07c40dd8108803b00fc0088c250049006e06580110036008c029401b8002229409f80b3001e161c00180430082041c43b8617188207b404183d90986006c07a869302320e1c04582ef09c1006e00080cb014200da007c0010166001430c838906fa00fc00088850006010c06b813f0236001c14b8027044e040402f830b0692240405e4005800209b4059400180060014005800f007e047c00c80010672205c39687a90916005c40d801b0ffa13d4567801d02a202d431b401d858a006422584850d322cfa00dc03f0016047c000801710361ea419c801b02a202d41bc401b891600fc08f80010e5a205c00c844b090a00ec1bc89cf104603342e380570b5a0f2453580c1059a04d4075813d0289005e01f811f0002032c0208823007e047c1ef801580222344029400f80060014005803f0672047c00080db002209cc0a4800f0ffa027439383af016d003e06d8121007e0044062801101de03b406d8019016a029431b80e3023a046c1c28295036e08c404885db0bd9002e221801901010016001803f003e0014064801302fe1fec3e0800b007e221c5838977091621443ac803110c2013c4ea866d0db226041b888cb01ce04aa005c043007e221c0bf82df10a21d640058861009e275400a846d01ae0344519800f0036) (ReplayFast.packedGroup 2 0x2540164007800216c400c8b2e800709c40098003000e2294008822304c200240e84007801e001c130800100421fea003c26100020964007803f0086000401085ff19621fbc5d1807508da280c2ba8006801f09b43e0800f00230964000400f84c209b442a802d0f4e003654e8000800f000456c87230286)) (q (ReplayFast.packedGroup 1 0x1421f80b5165d001e001803f025e06f2001c0030016098400080030b6209b4161800701aa06240048021001a25bc3d380a9039d002600085b10e4a) (ReplayFast.packedGroup 0 0x7038e000400180550be216c4008882d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450453 : (runProg 6 (evenMask 217) (s2450453,get4 s2450453 0) p2450453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450453 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1097 u24 24) u150 150),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z319 71),Z4134,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1448,(R Z2354 u14 14),Z3385⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u37 (R u1 Z1678 1) 37),(R u121 Z2532 121),Z3757⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R u56 Z2765 56),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1149 7),Z2218,Z3178⟩,⟨⟨(R u7 Z343 7),Z4159,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1521 u14 14) u26 26),Z2377,Z3475⟩,⟨(R Z650 u69 69),Z1749,(R (R Z2593 u82 82) u122 122),Z3901⟩,⟨(R Z889 u26 26),(R u101 Z1932 101),Z2799,(R Z3978 u14 14)⟩⟩,⟨⟨⟨Z153,Z4089,Z153,Z153⟩,(R u57 Z1250 57),Z2264,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1564,(R Z2432 u127 127),Z3598⟩,⟨(R u7 Z723 7),Z1799,Z2646,Z3921⟩,⟨Z964,(R u101 (R u71 Z1999 71) 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z3997⟩⟩,⟨⟨⟨Z191,Z4112,Z191,Z191⟩,(R u92 (R u90 Z1421 90) 92),(R u101 Z2313 101),Z3320⟩,⟨Z499,Z1609,Z2485,Z3666⟩,⟨Z777,Z1859,(R Z2722 u181 181),Z3941⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),(R u121 Z2942 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1102 u24 24) u150 150),(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1472 u157 157),Z2361,Z3424⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2551,Z3810⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u56 Z2769 56),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1169 71),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R (R Z1525 u14 14) u26 26),Z2386,Z3495⟩,⟨(R u74 Z685 74),Z1753,Z2610,Z3907⟩,⟨Z922,(R u101 Z1937 101),Z2806,Z3984⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z1341,Z2275,(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u90 (R u74 Z478 74) 90),(R u63 Z1569 63),Z2439,Z3603⟩,⟨(R u71 Z740 71),Z1818,Z2681,Z3925⟩,⟨Z973,(R u56 Z2023 56),(R u57 Z2923 57),Z4003⟩⟩,⟨⟨⟨Z284,Z4118,Z284,Z284⟩,(R u92 Z1425 92),(R u101 Z2322 101),Z3324⟩,⟨Z509,(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3690⟩,⟨(R Z782 u14 14),Z1868,(R u101 Z2736 101),Z3946⟩,⟨Z1053,(R u57 Z2083 57),(R u121 Z3029 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1123 u82 82) u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z332 71),Z4145,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1494 u89 89) u94 94),Z2368,Z3443⟩,⟨Z618,Z1725,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3866⟩,⟨Z865,(R u37 Z1907 37),Z2773,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2254,(R Z3205 u122 122)⟩,⟨Z386,Z1555,(R u63 Z2394 63),Z3505⟩,⟨(R Z702 u94 94),Z1760,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3912⟩,⟨Z935,(R u101 Z1941 101),(R u63 (R u56 Z2811 56) 63),Z3988⟩⟩,⟨⟨⟨Z162,Z4099,Z162,Z162⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2285 37),Z3309⟩,⟨(R u90 (R u74 Z483 74) 90),Z1581,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u71 Z749 71),Z1831,Z2689,Z3929⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u56 Z2030 56),(R u57 Z2927 57),Z4007⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 (R u90 Z1433 90) 92),Z2332,Z3351⟩,⟨Z523,(R u92 Z1649 92),(R u57 Z2503 57),Z3742⟩,⟨Z798,(R u37 Z1880 37),Z2753,Z3950⟩,⟨Z1060,(R u121 Z2102 121),Z3052,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1129,Z2201,(R u121 Z3150 121)⟩,⟨⟨(R u7 Z336 7),Z4151,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1502,Z2372,Z3469⟩,⟨Z631,Z1730,(R Z2588 u122 122),(R Z3897 u14 14)⟩,⟨Z877,(R u37 Z1911 37),Z2788,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4085,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1220,Z2258,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u1 Z405 1),Z1559,Z2404,Z3521⟩,⟨(R u7 Z714 7),Z1773,Z2642,Z3916⟩,⟨Z947,(R u37 (R u7 Z1973 7) 37),(R u63 Z2821 63),Z3992⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,(R u92 Z1372 92),(R u101 Z2304 101),(R (R Z3315 u120 120) u127 127)⟩,⟨Z493,(R Z1601 u127 127),Z2471,Z3651⟩,⟨Z765,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2703 37),Z3935⟩,⟨(R u92 Z1005 92),Z2055,(R u121 Z2936 121),Z4011⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4128,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 Z1437 92),Z2343,Z3373⟩,⟨Z541,Z1659,(R u121 Z2519 121),Z3753⟩,⟨Z807,(R u101 Z1889 101),Z2758,Z3954⟩,⟨(R Z1074 u69 69),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u92 Z3098 92),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4053,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1098 u24 24) u150 150),(R u74 Z2150 74),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z320 71),Z4135,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1451,(R Z2355 u14 14),Z3386⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2537,Z3767⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),(R u56 Z2766 56),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1161 71),Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z362 71),Z4160,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1522 u26 26),Z2382,Z3488⟩,⟨(R Z651 u69 69),Z1750,Z2594,Z3902⟩,⟨Z917,(R u101 Z1933 101),(R Z2800 u120 120),Z3980⟩⟩,⟨⟨⟨Z155,Z4090,Z155,Z155⟩,(R u57 Z1251 57),Z2266,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1565,(R Z2434 u127 127),Z3599⟩,⟨(R u7 Z725 7),Z1813,Z2675,Z3922⟩,⟨Z966,(R u101 (R u71 Z2000 71) 101),(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184),Z4000⟩⟩,⟨⟨⟨Z247,Z4114,Z247,Z247⟩,(R u92 (R u90 Z1422 90) 92),(R u101 Z2316 101),Z3321⟩,⟨Z500,(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2486,Z3668⟩,⟨Z778,Z1861,(R u101 Z2729 101),Z3943⟩,⟨(R Z1049 u5 5),(R u57 Z2074 57),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1105,Z2170,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u71 Z328 71),Z4141,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1473 u157 157),Z2362,Z3425⟩,⟨(R u92 (R u74 Z588 74) 92),Z1712,Z2560,Z3811⟩,⟨(R u65 Z853 65),(R u101 (R Z1904 u69 69) 101),Z2770,(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4076,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u71 Z1171 71),Z2250,Z3186⟩,⟨(R u71 Z367 71),(R (R Z1526 u14 14) u26 26),(R u63 Z2388 63),Z3496⟩,⟨(R u74 Z689 74),Z1754,Z2613,Z3908⟩,⟨Z924,(R u101 Z1938 101),(R u56 Z2807 56),Z3985⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z1352,Z2276,Z3302⟩,⟨(R u74 Z479 74),(R u63 Z1571 63),Z2444,Z3604⟩,⟨(R u71 Z742 71),Z1819,Z2683,Z3926⟩,⟨(R (R (R Z991 u24 24) u28 28) u148 148),(R u56 Z2025 56),(R u57 Z2924 57),Z4004⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,(R u92 Z1428 92),Z2325,Z3325⟩,⟨Z512,(R u92 Z1637 92),(R u57 Z2493 57),Z3691⟩,⟨Z787,Z1870,(R u101 Z2742 101),Z3947⟩,⟨Z1054,(R u121 Z2093 121),(R u121 Z3039 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4062,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1124 u82 82) u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4147,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1495 u89 89) u94 94),Z2369,Z3445⟩,⟨(R (R Z621 u5 5) u14 14),Z1726,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3868⟩,⟨Z868,(R u37 Z1908 37),Z2778,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4082,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1209,Z2255,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u1 Z398 1),Z1556,Z2395,Z3506⟩,⟨(R u7 Z707 7),Z1761,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3913⟩,⟨Z940,Z1958,(R u56 Z2813 56),Z3989⟩⟩,⟨⟨⟨Z163,Z4100,Z163,Z163⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R (R Z3311 u120 120) u127 127)⟩,⟨(R u90 (R u74 Z485 74) 90),Z1582,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩,⟨Z754,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2698 u120 120),Z3930⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),(R u56 Z2031 56),(R u57 Z2928 57),Z4008⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4123,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u90 Z1434 90) 92),Z2335,Z3353⟩,⟨Z535,(R u92 Z1650 92),(R u57 Z2506 57),Z3746⟩,⟨Z799,(R u37 Z1883 37),(R u56 Z2754 56),Z3951⟩,⟨Z1064,(R u121 Z2106 121),(R u92 Z3085 92),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4067,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1145 7),Z2203,Z3158⟩,⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1504,Z2373,Z3470⟩,⟨Z635,Z1732,(R (R Z2589 u82 82) u122 122),(R Z3898 u14 14)⟩,⟨Z880,(R u37 Z1913 37),Z2796,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4086,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1222,Z2260,(R u63 Z3225 63)⟩,⟨(R (R Z410 u10 10) u137 137),(R u63 Z1560 63),Z2409,Z3522⟩,⟨(R u7 Z716 7),Z1787,Z2643,Z3918⟩,⟨Z956,(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63),Z3993⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,(R u92 Z1374 92),(R u101 Z2307 101),Z3317⟩,⟨Z494,(R Z1602 u127 127),Z2480,Z3661⟩,⟨Z768,Z1847,(R u37 Z2710 37),Z3936⟩,⟨(R u92 Z1014 92),(R Z2060 u120 120),(R u121 Z2937 121),Z4012⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4129,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u92 Z1438 92),Z2346,Z3375⟩,⟨Z543,(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3754⟩,⟨Z809,(R u101 Z1890 101),Z2760,Z3955⟩,⟨(R Z1075 u69 69),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R Z3099 u122 122),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1099 u24 24) u150 150),(R u74 Z2152 74),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z321 71),Z4137,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1469 u157 157),Z2358,Z3388⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2541,Z3769⟩,⟨(R u1 Z821 1),(R u101 Z1898 101),(R u56 Z2767 56),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1163 71),Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z363 71),Z4165,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1523 u14 14) u26 26),Z2383,Z3489⟩,⟨(R u74 Z679 74),Z1751,Z2606,Z3905⟩,⟨Z919,(R u101 Z1934 101),(R Z2802 u120 120),Z3982⟩⟩,⟨⟨⟨Z156,Z4091,Z156,Z156⟩,(R u57 Z1253 57),Z2272,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u90 (R u74 Z472 74) 90),(R u63 Z1566 63),Z2435,Z3601⟩,⟨(R Z728 u143 143),Z1814,Z2676,Z3923⟩,⟨Z968,Z2011,(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184),Z4001⟩⟩,⟨⟨⟨Z266,Z4115,Z266,Z266⟩,(R u92 (R u90 Z1423 90) 92),(R u101 Z2317 101),Z3322⟩,⟨Z503,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487,Z3670⟩,⟨(R Z779 u14 14),Z1865,(R u101 Z2732 101),Z3944⟩,⟨Z1050,(R u57 Z2076 57),(R u121 Z3027 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1112,Z2185,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1487,Z2365,Z3427⟩,⟨Z599,Z1723,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u65 Z856 65),Z1905,Z2771,(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z88,Z4077,Z88,Z88⟩,(R u71 Z1172 71),Z2251,Z3187⟩,⟨(R u71 Z368 71),Z1553,Z2389,Z3500⟩,⟨(R u74 Z691 74),Z1755,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3909⟩,⟨Z926,(R u101 Z1939 101),(R u63 (R u56 Z2808 56) 63),Z3986⟩⟩,⟨⟨⟨Z160,Z4097,Z160,Z160⟩,Z1353,(R u37 Z2278 37),Z3303⟩,⟨(R u90 (R u74 Z480 74) 90),(R u63 Z1572 63),Z2450,Z3613⟩,⟨(R u71 Z745 71),Z1822,Z2687,Z3927⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R u56 Z2028 56),(R u57 Z2925 57),Z4005⟩⟩,⟨⟨⟨Z290,Z4120,Z290,Z290⟩,(R u92 (R u90 Z1431 90) 92),Z2329,Z3327⟩,⟨Z515,(R u92 Z1638 92),(R u57 Z2497 57),Z3692⟩,⟨Z788,(R u37 Z1875 37),(R u101 Z2745 101),Z3948⟩,⟨Z1056,(R u121 Z2096 121),(R u121 Z3040 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1127 u82 82) u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R (R Z1496 u89 89) u94 94),Z2370,Z3446⟩,⟨(R (R Z623 u5 5) u14 14),Z1727,Z2573,Z3895⟩,⟨Z871,(R u37 Z1909 37),Z2784,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1210,Z2256,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u1 Z401 1),(R u63 Z1557 63),(R u63 Z2398 63),Z3517⟩,⟨(R u7 Z710 7),Z1763,Z2630,Z3914⟩,⟨Z943,(R u37 (R u7 Z1962 7) 37),(R u63 (R u56 Z2815 56) 63),Z3990⟩⟩,⟨⟨⟨Z164,Z4104,Z164,Z164⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2291 37),(R (R Z3312 u120 120) u127 127)⟩,⟨(R u90 (R u74 Z486 74) 90),Z1590,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨Z758,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2699 u120 120),Z3933⟩,⟨(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),Z2033,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4009⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4126,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u92 (R u90 Z1435 90) 92),Z2340,Z3359⟩,⟨Z538,(R u92 Z1651 92),Z2511,Z3750⟩,⟨Z800,(R u37 Z1885 37),(R u56 Z2755 56),Z3952⟩,⟨Z1067,Z2112,(R u92 Z3096 92),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,(R u7 Z1146 7),Z2214,Z3166⟩,⟨⟨(R u7 Z339 7),Z4155,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1509,Z2374,Z3472⟩,⟨Z644,Z1734,(R (R Z2591 u82 82) u122 122),Z3899⟩,⟨Z883,(R u37 Z1915 37),Z2797,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4087,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1233 u120 120),Z2261,(R u63 Z3226 63)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u63 Z1562 63),Z2412,Z3524⟩,⟨(R u7 Z720 7),Z1788,Z2644,Z3919⟩,⟨Z958,(R u101 (R u71 Z1988 71) 101),(R (R Z2856 u120 120) u127 127),Z3994⟩⟩,⟨⟨⟨Z187,Z4108,Z187,Z187⟩,(R u92 Z1376 92),(R u101 Z2310 101),Z3318⟩,⟨Z496,(R Z1604 u127 127),Z2483,Z3663⟩,⟨Z775,Z1852,(R u37 Z2712 37),(R Z3939 u14 14)⟩,⟨Z1023,Z2064,(R u121 Z2939 121),Z4014⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4132,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 Z1445 92),(R Z2351 u14 14),Z3382⟩,⟨Z546,(R u37 (R u1 Z1672 1) 37),(R u121 Z2525 121),Z3755⟩,⟨Z810,(R u101 Z1891 101),Z2762,Z3957⟩,⟨Z1076,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3105,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1100 u24 24) u150 150),(R u74 Z2161 74),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z322 71),Z4138,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1470 u157 157),Z2359,Z3390⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2547,Z3773⟩,⟨(R u1 Z823 1),(R u101 Z1899 101),(R u56 Z2768 56),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4073,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u71 Z1167 71),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R Z1524 u14 14),(R u63 Z2385 63),Z3491⟩,⟨(R u74 Z683 74),Z1752,Z2607,Z3906⟩,⟨Z921,(R u101 Z1936 101),(R Z2803 u120 120),Z3983⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,(R u57 Z1254 57),Z2273,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u90 (R u74 Z476 74) 90),(R u63 Z1568 63),Z2437,Z3602⟩,⟨(R u71 Z739 71),Z1817,Z2677,Z3924⟩,⟨Z970,Z2022,(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184),Z4002⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4117,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u92 (R u90 Z1424 90) 92),(R u101 Z2320 101),Z3323⟩,⟨Z505,(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),Z2488,Z3689⟩,⟨(R Z780 u14 14),Z1866,(R u101 Z2734 101),Z3945⟩,⟨Z1051,(R u57 Z2080 57),(R u121 Z3028 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1118,Z2188,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z331 71),Z4144,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1493,Z2367,Z3430⟩,⟨Z611,Z1724,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨(R (R Z859 u82 82) u89 89),(R u37 Z1906 37),Z2772,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1174 71),Z2252,Z3198⟩,⟨(R u71 Z370 71),Z1554,(R u63 Z2392 63),Z3501⟩,⟨(R u74 Z696 74),Z1758,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3910⟩,⟨Z932,(R u101 Z1940 101),(R u56 Z2810 56),Z3987⟩⟩,⟨⟨⟨Z161,Z4098,Z161,Z161⟩,Z1358,(R u37 Z2281 37),Z3306⟩,⟨(R u90 (R u74 Z482 74) 90),Z1580,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u71 Z746 71),Z1825,Z2688,Z3928⟩,⟨(R (R (R Z993 u24 24) u52 52) u148 148),Z2029,(R u57 Z2926 57),Z4006⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R u92 (R u90 Z1432 90) 92),Z2330,Z3328⟩,⟨Z519,(R u92 Z1639 92),(R u57 Z2499 57),Z3696⟩,⟨Z796,(R u37 Z1876 37),Z2748,Z3949⟩,⟨Z1058,(R u121 Z2100 121),(R u121 Z3041 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1128 u82 82) u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z335 7),Z4150,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1498 u89 89) u94 94),Z2371,Z3449⟩,⟨Z628,Z1729,Z2579,Z3896⟩,⟨Z876,(R u37 Z1910 37),Z2786,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1219,Z2257,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u1 Z402 1),Z1558,(R u63 Z2401 63),Z3519⟩,⟨(R u7 Z713 7),Z1765,Z2641,Z3915⟩,⟨Z944,(R u37 (R u7 Z1971 7) 37),(R u63 Z2817 63),Z3991⟩⟩,⟨⟨⟨Z180,Z4105,Z180,Z180⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R (R Z3314 u120 120) u127 127)⟩,⟨(R u74 Z488 74),Z1591,Z2469,Z3645⟩,⟨Z764,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2700,Z3934⟩,⟨(R u92 Z1001 92),Z2048,(R u121 Z2935 121),Z4010⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4127,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u90 Z1436 90) 92),Z2341,Z3372⟩,⟨Z540,(R Z1656 u94 94),(R u121 Z2516 121),Z3752⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u56 Z2757 56),Z3953⟩,⟨(R Z1072 u69 69),Z2117,(R u92 Z3097 92),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4069,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),Z2217,Z3168⟩,⟨⟨(R u7 Z341 7),Z4156,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1515,Z2375,Z3473⟩,⟨(R Z647 u69 69),Z1735,(R (R Z2592 u82 82) u122 122),Z3900⟩,⟨(R Z885 u26 26),(R Z1931 u166 166),Z2798,(R Z3977 u14 14)⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u57 Z1248 57),Z2263,(R u63 Z3231 63)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u63 Z1563 63),Z2415,Z3525⟩,⟨(R u7 Z722 7),Z1791,Z2645,Z3920⟩,⟨Z961,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56),Z3996⟩⟩,⟨⟨⟨Z188,Z4111,Z188,Z188⟩,(R Z1393 u89 89),(R u101 Z2311 101),Z3319⟩,⟨Z497,Z1606,Z2484,Z3665⟩,⟨Z776,Z1858,(R u37 Z2716 37),Z3940⟩,⟨(R Z1044 u5 5),(R u57 Z2067 57),(R u121 Z2940 121),Z4015⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1447,(R Z2353 u14 14),Z3384⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),(R u121 Z2529 121),Z3756⟩,⟨Z811,(R u101 Z1892 101),(R u56 Z2764 56),Z3958⟩,⟨Z1094,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63),Z4051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450453 ok2450453)
