import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2113484 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (lf 1400875) (lf 132505178579089) (lf 68727060930605)) (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1466419) (lf 136903762043033) (lf 141303419347177)) (node (node (lf 1261025489527685140) (lf 125355869110316) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4362592303) (lf 69825498701855) (lf 141304224653533)) (node (node (lf 53330676293663) (lf 131956697071716) (lf 53330676293663) (lf 53330676293663)) (lf 99135754491495030974873608) (lf 61029942616103) (lf 3211535))) (node (node (node (lf 2483134469) (lf 3277139) (lf 2483134469) (lf 2483134469)) (lf 26941055131685) (lf 14698586323) (lf 139104396091565)) (node (node (lf 5436219409) (lf 3359103) (lf 5436219409) (lf 5436219409)) (lf 846776247694688404) (lf 14967087323) (lf 2023651)) (node (node (lf 120407194820755) (lf 2031796) (lf 120407194820755) (lf 120407194820755)) (lf 1441187619047604256) (lf 140202699579551) (lf 141304358887647)) (node (lf 2885984291) (lf 745551) (lf 9076870067985174806694) (lf 3277083))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 121510599237829) (lf 69826438324271)) (node (node (lf 10403111059) (lf 14362001415) (lf 10403111059) (lf 10403111059)) (lf 11585104751532957909034) (lf 68725987057741) (lf 141303956300009)) (node (node (lf 121506840682651) (lf 15033172035) (lf 121506840682651) (lf 121506840682651)) (lf 55530505183301) (lf 8302034753247350751392) (lf 141304358969569)) (node (lf 12148056227) (lf 7315497029) (lf 15638257865) (lf 3244331))) (node (node (node (lf 24740957888517) (lf 3506533) (lf 24740957888517) (lf 24740957888517)) (lf 16040452267) (lf 122610110881991) (lf 1974385)) (node (node (lf 6641530511650192507012) (lf 13892812828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916399599773) (lf 123709890928797) (lf 16980599019)) (node (node (lf 6375858207) (lf 2031695) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 8634112179769926238370) (lf 3326211)) (node (lf 6912598055) (lf 778319) (lf 16040960235) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1597573) (lf 1597573)) (lf 58826892337187) (lf 8855446076609906966728) (lf 68726792233005)) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 136904298930377) (lf 8892402629997261095088)) (node (node (lf 1269787) (lf 12886376512) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 69825364418591) (lf 1153060609606910172)) (node (node (lf 35736342700049) (lf 16644882534) (lf 35736342700049) (lf 35736342700049)) (lf 119310502125765) (lf 13208364209916567371814) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 59926672416781) (lf 8043744303020015894674) (lf 130307497500845)) (node (node (lf 10805715081) (lf 3473791) (lf 10805715081) (lf 10805715081)) (lf 170428463464486) (lf 14967070931) (lf 2056403)) (node (node (lf 981871590655615122) (lf 13893058618) (lf 981871590655615122) (lf 981871590655615122)) (lf 1441187619047604256) (lf 53332690051153) (lf 140204578693311)) (node (lf 6644129827) (lf 1794253) (lf 62129454243913) (lf 3440925))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 990910679573217476) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 105016045559963) (lf 68725718556701) (lf 17249018073)) (node (node (lf 121508719730837) (lf 2031683) (lf 121508719730837) (lf 121508719730837)) (lf 55531042021381) (lf 9445746396616225063072) (lf 141304224686305)) (node (lf 12148121765) (lf 14027432133) (lf 136904835899593) (lf 3391789))) (node (node (node (lf 9887797121271134789636) (lf 3457383) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1450033) (lf 8191327264458147414166) (lf 62129856913457)) (node (node (lf 1677910035) (lf 16644276252) (lf 1677910035) (lf 1677910035)) (lf 103915996946589) (lf 139103053717709) (lf 17114816731)) (node (node (lf 12819112095) (lf 16644735060) (lf 12819112095) (lf 12819112095)) (lf 98531217821735768159698950) (lf 13134568226422340206628) (lf 3449251)) (node (lf 1035923583015338118) (lf 1827023) (lf 16040943787) (lf 3506491)))) (node (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 1728595) (lf 132507057873069)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 12148170899) (lf 9150593986187843141784) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 1474639) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691405487) (lf 105785658223678075989245982) (lf 1153060608667254972)) (node (node (lf 123705863954589) (lf 16913465468) (lf 123705863954589) (lf 123705863954589)) (lf 8560262142083443769540) (lf 131407143526599) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (lf 11068532859376786292748) (lf 1531274456545771588) (lf 1957999)) (node (node (lf 14027202705) (lf 10470088732) (lf 14027202705) (lf 14027202705)) (lf 1581237) (lf 53332555817045) (lf 1728691)) (node (node (lf 51129237069845) (lf 138550948364346) (lf 51129237069845) (lf 51129237069845)) (lf 680003) (lf 12986944728738600452128) (lf 9445881521099733975230)) (node (lf 15235080355) (lf 1925339) (lf 136904835916005) (lf 3522851))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 46731190509573) (lf 12080840728) (lf 46731190509573) (lf 46731190509573)) (lf 9224227824150620029098) (lf 123709890978005) (lf 8389615723)) (node (node (lf 8117414157133615890572) (lf 16644636744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 125908377215173) (lf 6778806307) (lf 9482761497348356702400)) (node (lf 15369412773) (lf 14832738501) (lf 16712081641) (lf 3211569))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 9076798001593970114710) (lf 13577312605488510992464)) (node (node (lf 5838725143) (lf 102266124582956) (lf 5838725143) (lf 5838725143)) (lf 7084401006900703232156) (lf 8265136760400524181660) (lf 2072701)) (node (node (lf 14966579355) (lf 16644751446) (lf 14966579355) (lf 14966579355)) (lf 8486466157489704943750) (lf 130307497681093) (lf 3383707)) (node (lf 1908903) (lf 62127843418185) (lf 68727060930667) (lf 3408193)))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (lf 129205167022243) (lf 6107619411) (lf 139104396091621)) (node (node (lf 2214731785) (lf 3416479) (lf 2214731785) (lf 2214731785)) (lf 12148170901) (lf 6241869851) (lf 811059)) (node (node (lf 102814874558611) (lf 15033860192) (lf 102814874558611) (lf 102814874558611)) (lf 864796144299262110) (lf 140202833862871) (lf 1720444884831944766)) (node (lf 8265006124671624741008) (lf 8560262142083443753096) (lf 9076870068535266394278) (lf 3490073))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 1812127763) (lf 12483354682) (lf 1812127763) (lf 1812127763)) (lf 2039961) (lf 68725718605853) (lf 16712130775)) (node (node (lf 10478164982626875818004) (lf 16644571200) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1728707) (lf 141302345474265) (lf 141304359002361)) (node (lf 55528357404707) (lf 6241787981) (lf 132506789404873) (lf 3260711))) (node (node (node (lf 13490135177) (lf 3375461) (lf 13490135177) (lf 13490135177)) (lf 91277957943850287122169894) (lf 1540278906820018198) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 12080873500) (lf 99516339626117) (lf 99516339626117)) (lf 9224227823600260169882) (lf 121510733455517) (lf 8523833435)) (node (node (lf 4228112411) (lf 15034081376) (lf 4228112411) (lf 4228112411)) (lf 125908377182341) (lf 15369789603) (lf 3252619)) (node (lf 125906229436549) (lf 15906480269) (lf 7449976939) (lf 3408183))) (node (node (node (lf 385041) (lf 3375473) (lf 385041) (lf 385041)) (lf 16174686383) (lf 123709622509769) (lf 13577312604388730732592)) (node (node (lf 18143619768341) (lf 13892943916) (lf 18143619768341) (lf 18143619768341)) (lf 1564735) (lf 69825498701915) (lf 1711436586065690716)) (node (node (lf 8191210140627843104918) (lf 16644833376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 57729259986953) (lf 1044961022799544484) (lf 3178765)) (node (lf 1450121) (lf 53331750363153) (lf 68727060930661) (lf 3522881))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 25841543503907) (lf 132506252353737) (lf 62129722466349)) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 483379) (lf 123709622493385) (lf 141303419347121)) (node (node (lf 1261021641035644936) (lf 16644407340) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362592287) (lf 69825364451415) (lf 141304224653501)) (node (node (lf 35736342732825) (lf 16644866148) (lf 35736342732825) (lf 35736342732825)) (lf 12101532526851584983048) (lf 57731273252903) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (lf 59926672416811) (lf 14295916691) (lf 132507057627309)) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228276263) (lf 14832853203) (lf 2023635)) (node (node (lf 120409073901723) (lf 16912908412) (lf 120409073901723) (lf 120409073901723)) (lf 175926223028272) (lf 8265145767599913156766) (lf 141304358887615)) (node (lf 6644080675) (lf 876623) (lf 1908841) (lf 3326235))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 14362402902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11585104751532957909018) (lf 53332555702301) (lf 141303956299993)) (node (node (lf 121506572230805) (lf 15033983072) (lf 121506572230805) (lf 121506572230805)) (lf 55531042054213) (lf 9445746397716005191840) (lf 141304358904033)) (node (lf 15369281699) (lf 5167947789) (lf 136905372803301) (lf 3309867))) (node (node (node (lf 42334217805837) (lf 3539301) (lf 42334217805837) (lf 42334217805837)) (lf 12819226791) (lf 122609976631495) (lf 62129856946281)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100906021037) (lf 139103322218701) (lf 16980599003)) (node (node (lf 86441664369572614550798358) (lf 2031823) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 56630687899719) (lf 1876069) (lf 3350935)) (node (lf 10847144907794593103878) (lf 909391) (lf 15906726115) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 8265082710607389065360) (lf 110016382146554406048989228)) (node (node (lf 1695903) (lf 3539315) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 136903761928345) (lf 9445818464107209818288)) (node (node (lf 32437673631771) (lf 1474627) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 105784551419033653416149022) (lf 1153060609606910140)) (node (node (lf 53328528744465) (lf 16644964464) (lf 53328528744465) (lf 53328528744465)) (lf 119311039013063) (lf 13208337187768711561254) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (lf 11068262641749675245580) (lf 1744981) (lf 139104127393965)) (node (node (lf 14026940553) (lf 3506559) (lf 14026940553) (lf 14026940553)) (lf 170428463464470) (lf 14967070875) (lf 2056371)) (node (node (lf 981886983818403986) (lf 117660227125306) (lf 981886983818403986) (lf 981886983818403986)) (lf 175926222913568) (lf 1585320401457348688) (lf 140203773386943)) (node (lf 87650737709102135901454371) (lf 1925325) (lf 62129454227529) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3342687) (lf 13745036271621) (lf 13745036271621)) (lf 3288719403) (lf 990910679573217428) (lf 140203907735787)) (node (node (lf 15944596496389) (lf 2031623) (lf 15944596496389) (lf 15944596496389)) (lf 105015911211163) (lf 68725718491165) (lf 1153058410315186392)) (node (node (lf 8117414157133615939732) (lf 2031811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 97926681079912863791333380) (lf 1859683) (lf 141303956250849)) (node (lf 11611185285) (lf 14832771277) (lf 16712016101) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3506535) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 9076798002144061571222) (lf 62129856716849)) (node (node (lf 2080579607) (lf 138548935098396) (lf 2080579607) (lf 2080579607)) (lf 139100905971885) (lf 121510330736797) (lf 17114816699)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 127008023060679) (lf 13134550210374361710628) (lf 3514795)) (node (lf 1368229) (lf 1958095) (lf 9224444023324234498218) (lf 3522875)))) (node (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 5839167571) (lf 139104127639781)) (node (node (lf 1140957193) (lf 3219847) (lf 1140957193) (lf 1140957193)) (lf 12550824099) (lf 9150593986187708924056) (lf 1007699)) (node (node (lf 10404369013426501148690) (lf 1695924) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405471) (lf 123710025195735) (lf 2089087)) (node (node (lf 123705863938193) (lf 17047683198) (lf 123705863938193) (lf 123705863938193)) (lf 8560226109437932765320) (lf 127008828350631) (lf 3408153))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (lf 11068532857727317475340) (lf 1531274456545771540) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 11543085063) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482905) (lf 68725987057755) (lf 1126035161941164210)) (node (node (lf 51129237020685) (lf 116561118134336) (lf 51129237020685) (lf 51129237020685)) (lf 811075) (lf 1585320401457250336) (lf 9445881521099197104318)) (node (lf 15235113123) (lf 1053962173398220994) (lf 128108608659657) (lf 3309861))) (node (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (lf 3154468903) (lf 1761367) (lf 131407411994799)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (lf 9224227824150620029082) (lf 139103322218715) (lf 8389615707)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 117111478853765) (lf 7181459491) (lf 3187075)) (node (lf 15369281669) (lf 15906480325) (lf 16175145161) (lf 3244337))) (node (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446929) (lf 123709622509781) (lf 13577312605488510992432)) (node (node (lf 711652314142883974) (lf 11543273516) (lf 711652314142883974) (lf 711652314142883974)) (lf 9298023808194401697948) (lf 9298167940976811278492) (lf 1711436586065690716)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 130307497435301) (lf 3178761)) (node (lf 1450149) (lf 62128917192781) (lf 68726792478821) (lf 3440961)))) (node (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (lf 1053937981860438178) (lf 5839151123) (lf 132507057823949)) (node (node (lf 3288473609) (lf 3441021) (lf 3288473609) (lf 3288473609)) (lf 103915996995733) (lf 6376087579) (lf 679987)) (node (node (lf 120407060603027) (lf 15302295652) (lf 120407060603027) (lf 120407060603027)) (lf 1144019871287591070) (lf 140202833862815) (lf 1720444884026638398)) (node (lf 8265006124671490523280) (lf 647245) (lf 8781695141208057757862) (lf 3522841))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 119311307530437) (lf 62129856897071)) (node (node (lf 82814444134824463330082835) (lf 1597575) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136352328220824) (lf 53332555767885) (lf 17114783975)) (node (node (lf 10478164982626875817996) (lf 1597519) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1859779) (lf 141302345474257) (lf 141304359002353)) (node (lf 55528357404677) (lf 7315529805) (lf 16175145191) (lf 3309863))) (node (node (node (lf 1155085) (lf 3391845) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 1540282755446259734) (lf 9372026984762365821102)) (node (node (lf 117108525670533) (lf 10469531676) (lf 117108525670533) (lf 117108525670533)) (lf 103916399665325) (lf 139103053766813) (lf 8523833403)) (node (node (lf 6375596059) (lf 15301640271) (lf 6375596059) (lf 6375596059)) (lf 7822338331541218279556) (lf 15772475619) (lf 3260675)) (node (lf 1368103) (lf 8707854109071898083468) (lf 7315742763) (lf 3424567))) (node (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (lf 11879686289) (lf 136904298930391) (lf 132507192107241)) (node (node (lf 18143619768329) (lf 116559775957036) (lf 18143619768329) (lf 18143619768329)) (lf 4362592315) (lf 53332690034719) (lf 208915598770268)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 44535120437257) (lf 1062975421309026468) (lf 3195149)) (node (lf 1908913) (lf 62128917192721) (lf 62129722662989) (lf 3547567))))) (node (node (node (node (node (lf 1204357) (lf 3375433) (lf 1204357) (lf 1204357)) (lf 32438747504683) (lf 132505178546321) (lf 68726792429645)) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 417827) (lf 136904298930389) (lf 9445818464107210014928)) (node (node (lf 1261025489527685128) (lf 139649520484396) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8523358271) (lf 52232909938719) (lf 141304224522429)) (node (node (lf 53328528777241) (lf 139653278580836) (lf 53328528777241) (lf 53328528777241)) (lf 12101532530700077023240) (lf 61029808136231) (lf 3260687))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 14698602707) (lf 139104127590605)) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (lf 3422871575) (lf 16846135515) (lf 2023603)) (node (node (lf 120409073868947) (lf 17047126142) (lf 120409073868947) (lf 120409073868947)) (lf 175926223028256) (lf 9371954918371161129118) (lf 141304358756543)) (node (lf 2886000675) (lf 876635) (lf 62129454243941) (lf 3375389))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 119311307415701) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 15033171975) (lf 1220629) (lf 1220629)) (lf 11585104751532957843482) (lf 68725987057693) (lf 17249018103)) (node (node (lf 121506572230797) (lf 16107044931) (lf 121506572230797) (lf 121506572230797)) (lf 55530236715013) (lf 9445746397716005126304) (lf 141304224751857)) (node (lf 99517413499043) (lf 7315628109) (lf 132506789388489) (lf 3326251))) (node (node (node (lf 9887797112474236461060) (lf 3359079) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040452263) (lf 118211661586583) (lf 62129856946257)) (node (node (lf 7822230218758660702340) (lf 123155772080156) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 139100906021021) (lf 123709890863261) (lf 16980598971)) (node (node (lf 10805829787) (lf 17046683727) (lf 10805829787) (lf 10805829787)) (lf 98530627489893313900199942) (lf 57731139018789) (lf 3416479)) (node (lf 15503515811) (lf 1712335) (lf 15906726059) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3490121) (lf 1335431) (lf 1335431)) (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 132507057873125)) (node (node (lf 1695919) (lf 3252619) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 9150593986187843240088) (lf 9445818464106941382832)) (node (node (lf 32437539397651) (lf 1597620) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705583) (lf 105785658228184424664121374) (lf 1153060609606779068)) (node (node (lf 53330676293657) (lf 138554572243056) (lf 53330676293657) (lf 53330676293657)) (lf 128107668906183) (lf 13208364209366475784230) (lf 3490065))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (lf 11068532859376786292772) (lf 51132995624981) (lf 8855504637150434525356)) (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (lf 170427658059798) (lf 9224371956933029675162) (lf 1859795)) (node (node (lf 1286173) (lf 131953878499386) (lf 1286173) (lf 1286173)) (lf 565315) (lf 12986944728738600452128) (lf 9445881521099734106334)) (node (lf 11476967587) (lf 1794243) (lf 1621357445551800420) (lf 3490079))) (node (node (node (lf 40133852209157) (lf 3375457) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 972894631594852500) (lf 140203907735783)) (node (node (lf 46731190542357) (lf 2031751) (lf 46731190542357) (lf 46731190542357)) (lf 102816351084699) (lf 105180088500219139439820828) (lf 2056315)) (node (node (lf 8117414157133615939724) (lf 17046683715) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117111747322053) (lf 6913040483) (lf 9482770506746634698944)) (node (lf 15369347237) (lf 15906513101) (lf 15638241481) (lf 3457327))) (node (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 9076770979996205891734) (lf 62129722695729)) (node (node (lf 47830836387863) (lf 139648446742556) (lf 47830836387863) (lf 47830836387863)) (lf 139100905971869) (lf 139103053717661) (lf 16846250171)) (node (node (lf 10671579287) (lf 125358687682646) (lf 10671579287) (lf 10671579287)) (lf 7896134315035445444742) (lf 13134568224772871192612) (lf 3522821)) (node (lf 1450151) (lf 1712209) (lf 1941613) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3260747) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167038635) (lf 6107603027) (lf 130307900350637)) (node (node (lf 3288473613) (lf 3375485) (lf 3288473613) (lf 3288473613)) (lf 12550824083) (lf 1794139) (lf 1007667)) (node (node (lf 102815008792731) (lf 14228553812) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866543) (lf 140202833862875) (lf 1720444884832075870)) (node (node (lf 7084274890716363292816) (lf 139654889193596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560262138234951729288) (lf 131407143297191) (lf 3424537))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (lf 11068532859376786243596) (lf 1531270608053633044) (lf 69826572574827)) (node (node (lf 1204243) (lf 1474567) (lf 1204243) (lf 1204243)) (lf 2039989) (lf 53332555816989) (lf 17114800375)) (node (node (lf 10477894764999764770828) (lf 117660629778496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1614019) (lf 1585320401323032608) (lf 9445881518900173848766)) (node (lf 8338730055520019054755) (lf 1679437) (lf 15638257893) (lf 3211559))) (node (node (node (lf 13490004101) (lf 3514795) (lf 13490004101) (lf 13490004101)) (lf 7449468971) (lf 1540282755446358086) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 16644243480) (lf 117108525670547) (lf 117108525670547)) (lf 9224227824150619963546) (lf 123709890977949) (lf 8389615675)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 125908377247941) (lf 15504023779) (lf 3195139)) (node (lf 99517413499013) (lf 15906611405) (lf 16712016073) (lf 3309873))) (node (node (node (lf 918828891648401540) (lf 3309935) (lf 918828891648401540) (lf 918828891648401540)) (lf 11216124826914795126800) (lf 119311441764553) (lf 13577312605488510795824)) (node (node (lf 963857191877664902) (lf 109962706092076) (lf 963857191877664902) (lf 963857191877664902)) (lf 9298023808194401632412) (lf 1826911) (lf 208915598884972)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 40136939708425) (lf 1062977070778040516) (lf 3227913)) (node (lf 1351817) (lf 53331750395921) (lf 59930565189677) (lf 3473729)))) (node (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 132507057823917)) (node (node (lf 5435957257) (lf 3506557) (lf 5435957257) (lf 5435957257)) (lf 12148056213) (lf 6107586587) (lf 1666398938913718322)) (node (node (lf 120409073885339) (lf 15436513382) (lf 120409073885339) (lf 120409073885339)) (lf 1581121) (lf 140202699612375) (lf 14093884496544365527102)) (node (lf 1335331) (lf 745549) (lf 9076843046387410583718) (lf 3195163))) (node (node (node (lf 319495) (lf 3195229) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 121510330785989) (lf 69826572574767)) (node (node (lf 10134659219) (lf 1105999) (lf 10134659219) (lf 10134659219)) (lf 1531963) (lf 68725987057749) (lf 17114783959)) (node (node (lf 10478164982626875768844) (lf 14362001475) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1613893) (lf 141302345441441) (lf 141304359002337)) (node (lf 1315075282931302404) (lf 5436448781) (lf 136904835915977) (lf 3326247))) (node (node (node (lf 24740152582149) (lf 3424613) (lf 24740152582149) (lf 24740152582149)) (lf 16040468655) (lf 122610110882003) (lf 9372026984762097385646)) (node (node (lf 117110136348821) (lf 13087506460) (lf 117110136348821) (lf 117110136348821)) (lf 103916399665309) (lf 123709890928845) (lf 8255135803)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 8412634141899923931268) (lf 15504007331) (lf 3285391)) (node (lf 3154436131) (lf 663631) (lf 7449960491) (lf 3473719))) (node (node (node (lf 647199) (lf 3441009) (lf 647199) (lf 647199)) (lf 16174686381) (lf 123709622509721) (lf 141303419363565)) (node (node (lf 18143619751945) (lf 117659287601196) (lf 18143619751945) (lf 18143619751945)) (lf 35738356244511) (lf 69825498701911) (lf 141304224768237)) (node (node (lf 18144022470681) (lf 139653010145376) (lf 18144022470681) (lf 18144022470681)) (lf 57729796874249) (lf 1062977070777794724) (lf 3326221)) (node (lf 1908873) (lf 101553901283135817486237712) (lf 62129722662957) (lf 3227973))))) (node (node (node (node (node (lf 1335429) (lf 3408201) (lf 1335429) (lf 1335429)) (lf 32438613270563) (lf 132506252353681) (lf 68726792429613)) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (lf 417811) (lf 136903762026697) (lf 9445818464107210014896)) (node (node (lf 1261025489527668744) (lf 12483723322) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 69823350956079) (lf 69825364451359) (lf 139104127525053)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 12101532530700077006856) (lf 13208364209916567371846) (lf 3293455))) (node (node (node (lf 78582687194285503361908741) (lf 3424597) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941055082509) (lf 14430134419) (lf 139104127590573)) (node (node (lf 10805715085) (lf 3441023) (lf 10805715085) (lf 10805715085)) (lf 4228177943) (lf 14832853147) (lf 2056419)) (node (node (lf 837756402579759250) (lf 13087752250) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441187619047604256) (lf 1843297) (lf 140204578824383)) (node (lf 6644097059) (lf 12175328519692063703106) (lf 57731273498697) (lf 3391773))) (node (node (node (lf 1630343) (lf 3293535) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 121510330671253) (lf 110621361578709332567638062)) (node (node (lf 15944596496403) (lf 15033491552) (lf 15944596496403) (lf 15944596496403)) (lf 94905178124557991190806554) (lf 68725718556749) (lf 17249018089)) (node (node (lf 103914654638229) (lf 16107724912) (lf 103914654638229) (lf 103914654638229)) (lf 46734412128261) (lf 9445746397715736690848) (lf 141304224751841)) (node (lf 125906229436579) (lf 7315496973) (lf 16175145189) (lf 3375405))) (node (node (node (lf 9887797121270329483268) (lf 3424615) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 9076798002144061571270) (lf 62129856946225)) (node (node (lf 1237015) (lf 131951865233436) (lf 1237015) (lf 1237015)) (lf 139101174472885) (lf 139103322218653) (lf 17114816747)) (node (node (lf 10805829783) (lf 17047347326) (lf 10805829783) (lf 10805829783)) (lf 98531217785703672605851654) (lf 13134568226422340206660) (lf 3424517)) (node (lf 15503581351) (lf 1695943) (lf 16040943843) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (lf 10994736881380318601250) (lf 8855446076609906966672) (lf 139104396091627)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 9150562459341049888920) (lf 9445818463007429755056)) (node (node (lf 50031738724379) (lf 13423247432) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705567) (lf 105785658228184424395685918) (lf 1139548160517701820)) (node (node (lf 53330676293649) (lf 139654083887216) (lf 53330676293649) (lf 53330676293649)) (lf 119310502125705) (lf 128108608643271) (lf 3358995))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (lf 90673421184014633310388236) (lf 51132995510293) (lf 9298226494919463764140)) (node (node (lf 14027071633) (lf 10469212167) (lf 14027071633) (lf 14027071633)) (lf 170428463366166) (lf 1810525) (lf 1859763)) (node (node (lf 15944730714125) (lf 16644522042) (lf 15944730714125) (lf 15944730714125)) (lf 581699) (lf 1585320401457348640) (lf 9445881521099734106302)) (node (lf 15235063971) (lf 1925315) (lf 132506789404901) (lf 3522847))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 990909030104334484) (lf 140203907735727)) (node (node (lf 46730922074117) (lf 17046683655) (lf 46730922074117) (lf 46730922074117)) (lf 7010609527555859234970) (lf 105181121531399715726917660) (lf 8523849851)) (node (node (lf 8117414155484147122316) (lf 125357748158536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 125907840344261) (lf 7181475939) (lf 9482770504547611443392)) (node (lf 12148056197) (lf 14027432077) (lf 136905372803273) (lf 3178801))) (node (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605713) (lf 9076798002144061472918) (lf 62129454063665)) (node (node (lf 5838675991) (lf 12081004588) (lf 5838675991) (lf 5838675991)) (lf 139100905906333) (lf 139103053652125) (lf 16846119099)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 8486430125394151096454) (lf 13134568226422339960868) (lf 3547567)) (node (lf 1368201) (lf 53331750395977) (lf 62129722712165) (lf 3375425)))) (node (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (lf 102816082649251) (lf 5704933395) (lf 139104127639725)) (node (node (lf 5435957261) (lf 3391869) (lf 5435957261) (lf 5435957261)) (lf 837768498751226002) (lf 6376104027) (lf 811091)) (node (node (lf 120407194837147) (lf 14362771542) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866527) (lf 123710025195679) (lf 1720444884832075838)) (node (lf 8265006124671624773784) (lf 8560262142083443769480) (lf 9076870068535266394310) (lf 3473689))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915460059301) (lf 12544200348022960848916) (lf 62129856929839)) (node (node (lf 1812111379) (lf 1474695) (lf 1812111379) (lf 1812111379)) (lf 2040001) (lf 68725718605909) (lf 16712130791)) (node (node (lf 85837127537679366701088780) (lf 125357211287616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1630403) (lf 141302345490653) (lf 9408965512754617893054)) (node (lf 1351717) (lf 5436448837) (lf 136905372803303) (lf 3227943))) (node (node (node (lf 13490069641) (lf 3539297) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 1540282755446358038) (lf 140203773452463)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (lf 9224218816401005428890) (lf 139103053766869) (lf 8523833451)) (node (node (lf 2080595991) (lf 15033172047) (lf 2080595991) (lf 2080595991)) (lf 117111747289221) (lf 15772459235) (lf 3227907)) (node (lf 125906229502117) (lf 14832738445) (lf 1925227) (lf 3359031))) (node (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702701) (lf 136903762043093) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 11543371820) (lf 1253401) (lf 1253401)) (lf 9298023808193998979228) (lf 53332690034775) (lf 208915598884956)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 44535120453641) (lf 1062977070778040484) (lf 3326217)) (node (lf 1908901) (lf 62128917192777) (lf 68726792478765) (lf 3506497)))) (node (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14430150867) (lf 139104396091597)) (node (node (lf 3288604689) (lf 3539325) (lf 3288604689) (lf 3288604689)) (lf 103915996881045) (lf 104576584825608357357961242) (lf 2056439)) (node (node (lf 102815008776339) (lf 16107602032) (lf 102815008776339) (lf 102815008776339)) (lf 35738356162593) (lf 140202699612319) (lf 141304358985919)) (node (lf 2617548835) (lf 876621) (lf 9076870068535266164902) (lf 3244315))) (node (node (node (lf 581639) (lf 3277149) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 117112149942421) (lf 69826438324327)) (node (node (lf 10403094675) (lf 1695879) (lf 10403094675) (lf 10403094675)) (lf 11584834533905444192282) (lf 53332555767837) (lf 16577781975)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 46734412161093) (lf 9445746397716005191888) (lf 141304358969585)) (node (lf 11611185315) (lf 6241755205) (lf 16712016103) (lf 3195179))) (node (node (node (lf 24740957921293) (lf 3457381) (lf 24740957921293) (lf 24740957921293)) (lf 12819226795) (lf 119311441748167) (lf 9372022478413690945710)) (node (node (lf 117110136283269) (lf 10469629980) (lf 117110136283269) (lf 117110136283269)) (lf 139100906021045) (lf 139103322218709) (lf 17114833147)) (node (node (lf 6375596055) (lf 16107823216) (lf 6375596055) (lf 6375596055)) (lf 8412670172895966150788) (lf 15772442787) (lf 3293443)) (node (lf 6912532515) (lf 647239) (lf 7181459499) (lf 3506487))) (node (node (node (lf 647215) (lf 3457393) (lf 647215) (lf 647215)) (lf 16174686353) (lf 136903762043081) (lf 132507192107217)) (node (node (lf 10330320810210796666888) (lf 123156845821996) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823350956091) (lf 53332690001951) (lf 139105067049149)) (node (node (lf 35736342749209) (lf 126459138850916) (lf 35736342749209) (lf 35736342749209)) (lf 12101532530700077023300) (lf 1892455) (lf 3162383)) (node (lf 1044931881714614408) (lf 132506252353741) (lf 68727060930637) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p2113484 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12425a0c6d5098a1bda40cc819074d2cfe14682db05412cf608289cb06552cee2f6870e9673135c2564b378bd21a2259ac42701852cce35882a090bf104c1a1843510be159a598c4bd08652cbe17d828306422cb64e78b2496571a4c2194b2981d603a44e44b0186862c02593c4331056215444e86f6955b1be45568432964717442e58b23131d2c9607782aa964717e44c24b2186c6162a3ccca550f312c7e2fc86f48f2b223c3ca479b8b7e1b2a3b7c76f0f352c764c98b1b856a24923c0c78101012c660778a1e962f0d8c58ac54d0b0d1dc63b880ef135d2c4e2de86ca962301c412247d7830603343eb4aff8dbe2c1c57f4b0f840e26da586c1d705412c2e2d785769613283c29a4b07856a264a4bec74712f92c161fb85349027204c1d34b0383060c924f7c1f7054120964f78824960315342b34aff8dbe24922b7c3430b5615ba57ec18d02012bee077810095f30d0c5244af7897e0d0c21c4af5839a15da579c4890b921b2a578c10902f60532577c62b0e21205641f875d874e1d7440a4aed80e2091a575c8550f3126f63538557137a1c22574c1010642272e4e5879495cf0b8c10a824483371adc2de819a95cb09c43008ae295032a0437a4ae38daa0bec37a8ae193aa0c8a542c03b007a0ab24f9c69513e52a0e541870b07a22a1256fc18d14261bd256bc4d715ad20be451882e95bb0f542f283b295b702fc253812895b302b40474ad78842113a2d9c55506a216cc2bc4ad583a60d642bc4ad38a2614fa568c64b0c1e1a12567c6490ab6165a566c513084a119a565c30506452b26210844884f309e40474ac78aae15d2562c6a70e5d29be36f8a6e9587174c347480f869a11223a9c753101e0e9a560c63909fa1c6a55fc27307f619e255ec3710b820db255dc6cf0de9049e0b781269573178432d826704c20b42541c7110e1a183c30f8a8283370dac53586ad0b39065e0cb808303352ade04d8099065105c60b884ab0a492ad6209845695671b6c1604ab18d2a1c62557c64f04f21a32556c89b104f223c4134aab86160aaa554c41108d52a9e34a86f6954b0d442ba4aa3882a12dc21b4aa18c7219c254fc6a70e1d2a761b58470953715642bb4a9990220e9a54bc2db05a52a5618a8317011d2a4e39e8a918a321af43984a8f8d5211aa546c21305ad0c4e276841f08950c461888312951713f438c4a8982ca29e616982d702d229e2543c277011d29fe172870c946b173c36542b380960acc51a8a7e85670acc53f4a858dc22a0e37183b295031c64501889494ff012c51988d094fb1ad439c86ca94f7084c11f4a7984be023a53bc6270aed1e9e44c87a694eb17b43444a738aaa15e20cac6190aed05ae29f854902d60652538c3d307a21c22537c64d0e5d29b636f870894d70dac35f846c94d31b3c533c6070de9299626486d50ded298e34986f694c31adc35c837094bf1a842bb4a5d8d3e0b4a52dc3510af1296619a83370729295e11e823f07b201ca189c313011d217e42f88811051295642a889c94a7096c0b4808e8f571dbc3d54a5190f6216e44c885a949f080416b476590b61d9443d8678949b1d94427853494970e5c1ca83c906bd1da63b488509493104c21a4a478a32291635e846a8f3b224c3ce4a438fe21f2644c87c89483189c38547bf91261efa28bc517095928fe3568578947b0d3c2bd4a3b8d561c3a51cc2b511a128de2018396946b0ad446a4a3385720acc4904a3188061522493c42301852176447885c9173249c45c8014945f1da441384388b03160438b47b990e61ee24f9c9f3064528b635b85b10d9528ae501884c945305c409447d7855604043eb88a30f21289e31d8633144b02041d387811447224c4084a21876213ca50fc325139e0aaa50ec4e10895286e2e186ca9433121450a4a1789da1c3250ac4df0895284e4ea832a942314bc507c7f710a721544294a0d8a5e225c44c884e9417107c2364a09940621e24f9c717114327cc4504867911e219a3f0c76f0fc1281e2e58576940b12fc0c3852e9407228c4504a0190ce223c45349ff8dca1aca0b6c5550b6a1662060c16d018203ca4fec6390ce527ee45387db911e1f6a4fcc8a713ef223c41949f588421aca4f9c8a30fdd27c620f846693df22643c948838d3a1bdc44188a3112927b626486f693d7220c34e49e9810201443bf88910ee5279e06e82a08f13200c3b1c0810ec61e224f2c4c50a5d278e16086f504460c8a4f0c61d03ae15da4efc18d06491dae3b5882a93bb0ad448749db8ba21a3a4ebc18d13ad27664ea832493af0c9437b89d58fe2274e44c889693a3101c2a24865914621924e7c7ef139b228c3eb49cb911e1fca086c13d02720184086810b1393000c040875511261e023acc0030eaf1d643ab49c79102217a4e2c42508e1270e13481fe8ff31dbc3fc49c181ce0aaa4dfc899104926f626984e3076526ee0418085063126e606282a0936f000c1d38757111a204a4dac4df0e1126ce203827f0d191d8600187630ec126c605581fe935f1f5c15547cf810209d43bf88910f9d06460c98191011d26b615a891e93570d0c21843af875e00524d4c589134f1a6415449a581de11624d1c1e10c761622078c0f109fe0c0c4d0c4570d360aaa4cfc3f3098614d24cec4b509ee14ba4cdc35108912666497890313160bec4cbc2710645) (q (ReplayFast.packedGroup 6 0xfbc5d64baf8c721c5a1b3c76710020d9a5cbc6210e2129860048a6095cf258c5cb8ae68f8702043c287c30f42083408882c6975b13e42808a248177105c07480ba9757105c2194ba992261c44386860f0c3e1b8c5d3c0130022002441b492981b2034c41d48b9925222e25d2c5fd0add2e8e23f86ca97431a9c3964b9f8f1e1e5a45ccb9711712e761f98a249737000c3e1820c97332c9448b4b978e1a1c4437086e30c5600225a6c6b716252ce6356846696531f943f84ae78e1a1c4437086e30c56298245cc70d0e221b84371862b0026004445c48178026004440b4abd89ea1cc254cc18d165d2986009801110752976411884d087214d419e83ed073129663ef87cd08b11e261ef878906d129561388678929715e42bb83d306b5251e35b8745128716dc365493f8d7619442cb493b898a061c09c490d85c201ac11e48dd9282255c46289c89193101c3a18548918f09b42f88a249187101c3a1868e917f1d8c42548bb8842145445148b184262e0400948a38dde12b244cc6ef024a144c256489388d211ac35f836e9123155c359488f852a0a4c1d6488d87aa0f4c227488b8dde21cc169451780a602ca091c4210dde048c268851691131a9452e4887852a249a43fc4a70dde21fc442c29305ad2206358844e90ff1bbc1d68873052a0b5a2cdc59b0d42167a439c125075921a619a844e810f021c52c40159192005241ec8c7107920ee466883a906f22dc41b48219186208240bc8b1102d21563718ae690930f9c55e43b3917e0eca3f6c8bd0fd90cde0238336908f0f9c530437187ce0dc21b6c3e706d90dbe1f3836e86d30f7c1b4436787be0d9a1b2c3df06c90da6197836886cf0cbc1b34365865e0d921d9c8bb0765004e00983b2801300241d9401180220eca00ac947002920f64a180149077252c00a4837921a0052410c93f0029205e46e80148fdb24ec00a43ad875a005219bc33700290ce619c8014866b0cd400a433b867600523e2c7ed0f891ef63f687bc8f471fb43d1477d8fda1df23bbc7ed0eed0e9e42483a68103212404040039092000a406c849108d1d6e439875a8f6f22343db4801911a2002405c89315311d5644987548ff7224c41e477b91261dea3b6c8910ed906ae3fd81aa82c71fec0b140278ff6009a3e5c7fb0f951e2e447878a8ebf223c3af4809911e20223c3c8990f0d1f9644c87e4893f215424f478390aa1e0a3bfc8550efd1f3642a88368f632154406425991020962051c88101451ebe440887e8f5b2204434478f9102202a05dc8a301751a76444869c8f1b222c34e478b910e1a723c3c8850d39127e41d849e883b208420e43a7902e0e9a12cc7cd04b106ae3d881aa82c71ebc0b147838f5a058a05dc78f0175028e3c580a28eff1e3405140818f0e02023b6c77f01011d9e3c18080804f1db4013475f8ece009a001c75f00051d6e3ad80028e6b295439a4ab980762ca2408c3e310212a0e19a8a8295130fac55c4a5981162a22525ca59149527a601c89e8937b0cec4de46578d76195a573c4211671066e23f819a95a3185c5734ac58e762b4255ec33715792aae1418aaa83c700f40f1441d86621072323c3e30c8d0ff61ee83fc86970cb41a5464587c61912288c3e10a21142e1f0850a8a1b0f842864051807201421b4c03f06d10d9e01f836686cb00fc1b2450f87c2143a1f2c3e51589298619b8a6086b70cd41ad440d87ca1032205c3e50815103e1f2840e88130f9420440f3808603ca07ac04301e919661f5865883d301140f4452587d21492214c33908510d7619a835c8cb70fac32d465d87d619722b0c33b0ac1148e1f4852286e30cdc1b8436d866e0db232fc3eb0cbd0dbe19b836e95b709845a6414382862b6a0b8c3e902e1030602180c0972b14642a14b938d7e0dac2cb4b91882603bc22b47858f0a02025c7c6310e6d29ce2da8a72971b142c511c3a7144621023aac75500052e2e1a1838294a713d439b47eb8ff61faa3f1c8a30fc502b60568a52950f09ec5434b898d4e16625c3c519170b100c23c853e93d7228c4f54b8384260b425c0c6ed05a12dfe13d808e8eaf044400187570f3d20461d386451022224c4384b7d859608f25bdc5190e6d2de61e583d50d152dde0488a2496eb1bb42f085e50e5e1a941684b738a12140c5124b718686159a0b6c6bf02d926be30e81cd0af911be45189ae88d311a4351846e96df1afc1b5846e8f0b21cc3c24ac58796103a16ac64d158a2b72167c2d50d560b3a5afc1b703fd129625284a705a51cd639a8b5e86bf0cd41af4b6d8b722dae326868c96d3015c05946118c9618443454a8f8d7a146423c8a8f0e612d9e36786f696cb17b42be4b63839a29ca5b0c41308652d7e346868f07aa17841d94b5d8c621c5a39ac335066e0e420bcc0e702f11cce39a869f0e652d6e30685570aed29561f583e50d1920ae4158a550df52d6637b869308612d5e20984589303181c30089808caf079c32b859896ab17142ba4b5381ce11aa5a8c55515b92d3e07384f508d52d362f4821a9697074c2bb4b49837e084c11e4b47842606d25a2c1190295106620c84f708a91ff636787188eeb22343fe448b911a1dd202cc48b0baa01641cc4add8d7619342cb48338d76157435947698a5e1da44194a4d8d520ce4386870b09462b7244bca4d112d2d0e2278451083e) (ReplayFast.packedGroup 6 0x342e6658537089534260c68d07897a14ba650ca8b115a22ac3f087cd1941341634d845894571c64515852e9a07107c23b86b918ca282c665817508963406250852499ff1c5c4fd82ae99fb03bc1b18b5699f71d2c6234cf981ce224a67bc0dd143933d6452885b0acd33ce06480cf0ea933c625b8a2499cf0ba4599c0dd16662872504cbaf0c722822403c567100e0dfa20cc6d30832339c37b4cef8da61bda676c5ff0df533ae37b86f5078a12cc40949438d6e250a674c323065631ac180818f1449339e4e9883099cb13fc27b8a24946b121c51a4ce389c2150a66fc5f119bd338613688c7144a337e36886f499bb18f431a8a24941b283437b4cdb864a272c082421d839601bc123823d0bca08724f2c18513c9167e2df859e99b31fc466bc9d30df5219e433884e962b169431c8b14962f18e458b4c838b9e320a66acabb060a2762669c33d0acd1a0638686810e1d334663d845a999f1c3c3538576999b15642bc85770c4a0d6a665c46d08ce05d405e80f299932ebc3488586998f19ac5ce86d70e2d32563ef87db0f9a229c64a4cc5941e14ca661c37108fe0dba649cbbd192615d2660c76d0ef2019265fc3f70a6532f63f783289977213442b8a030ff21c6c3348328997309cc1954c69865231a433a4caf8dae32ba65bc41308a932d6183826d065132ce20f8448996318e45d7871b0dae2eb2657c6d9144932b6073846899571a5c2c34ca98ab61aca653c4d7089532962ea836e973b0fec5ce4ca381de3286592869b08ad327e0778305192d327634b856c8793170c2ba83c919371a3c342825d0cbd32662e78ba2992f277c3f7882f1406325622b86931515324e01a835a96271cb439784f505f214cc507832891e317f433948b98d6e121c589486b917223c2433c9bf08651c562c3886b10ce1f3445384550d261c52648c6e10e15323e333856897471ae45d14c8d882610cc22a89bf1061322e15a89069913060c2198c87904a0402642c457178a0402641c4890d9532063a38c4698ff1ad436f86b298fb06140804a838c321c2c54186a70ae931ee3e6886a98f31ce43974c7789be1d1c386479b8d6e1e6a63ac303139131ce2aa859c98e3039c27a889298df2bfc6074c6d8b8e0652635c30303020c92193c3270cf231a63d787f498cf27341544c658d7211dc4f8426584c609943974b8385262e0a631c29502320b4a61dcb2518762e4213cc27f04f131863a586cb0b6e173c1b74c5f809a272262ec2b51245316e35c847b0a32119c23486a9084e2a440b980f28ef713d40bd854280cf04e409e815900ce1dec3c04c5995d6214c0808b4f0a5d315e3d687dc98ab11242258c5380660d72628c4dd07fe1522627c6950e2d141622c845b08361d642824c4d843206d2282c8130a0a1d9a625c285050e1d52532c35114ca15e2624c51913e12996356844c8ed31da45c84a1394261bea38ac4fd0e2928be06684c9145e2992623c6b908f61b2a622c55913c1310e3a5840309121522620c2c3017230fe16082c30bb6044461ec7a3103130be20a84b7185e1bda5cac74108f62e5261dc7cd0fbd30e617480d3054130de148828f107505f6085817d0271289e33c867307f60fcc5134c35921e16f448e4c33818a10d2618c4bd13ad28be517889a985f226c4138430985b15544f0415582aa057c2974c2b851215443c3428b8516105c3c34c298a9e159a184c28301d60c22613c64b0dce1cb2612c0d301b21fb2611c8130aa21d62437c5191845182e0378150874f182c1d3886e979f190438b481583120caa266c8150999055e0ab82c2907b239406980d9107923de26385ff0de514ae1ee83e10a550cc6198832d086123ce5e78bed144922ce47b88b311e62892611c4790a85308621286b2983f013c0834a9d8d7e2a7260ec82f08b1306e14182aa983306243b34c178ab20cea60ac5dd04190c2618482aa982703244db4c1189ea1c62607c6190e11257e1ff8544802b1884315895f002600240088014981b247c30c891a98171b843718ba69813185c5d34c0788e211ac1b58492980b061c1924c03838a2bb40094c0197ce10cc41fc3bf107d2ffe258852e97fb00ec01c810497f70f741f18676876f0ee41db843897f30bac17688d697ef0ce419d86b297eb0f741f0853297e7095c33b4bf190160efe21983bf086920fe3ae883f099d2fbe5f3850a97db0cc4196843485fb05fc17e832497d7189c3874be982fe057c0804be7882a125c219430f8db6057c1874be58db61404187430d8db60c3431e8716953f2a7c2bd4be38c6216623dcc6db05f60a0c19287ef139a1f8c5018aab05522acc1618be10e321c5c07480eb04ae069424d811103c61ee43d04be185fe2eea5efc5330cd61c6a5eec5ef0a9e15a25aac415096210ca187c30f0e310d3e1a78b5497b7258c388870d0c1e187c3718a60941328243394bd98092041a5ebc6e10c261c3a5eac20104612f4e17f8b0297a30bb438648178012205a5e7c03b0072040a5e6c3610c62165a403c85b100d218e431856a979718943098ba697931b6c17f8a8a974f244c5d34bc7831a060c4724afd88262bf422b8bc5905e1e425e1ca510ce52f0606684bf08652efe36d8a8a977b15542d8857697771b6c5d74bb98b2e1674132865a976f1c544fc8454976b12c425d881897670fb42a24bb187f2))) (q (ReplayFast.packedGroup 6 0x2a36170800d000e2a34109823b002636c444249a5939a0aba2dec4890b7a0e620a6c3d50299196e20989a484bb097432d48b18aba06d211dc00d000e2a341708071047622c25a3c1e5168d0c46109800d000e2a34170831111620b3c0388db1822a2a1e0068a87169136be4c1898b0bf226425bfc6e5142d10fe2708540887b10fc21e8150921b07b40da4311801a08ec48680ad04b60c440b78b7e8623084c0068007151a0b840a6888509d6004a11dc213001a001c54682e1052601c4035801306222a542af88850dda05bc18d8d3b04ce08ec2f5490d842600340038a8d05c20a4c0df8b49121a01c4009855f110a34ec0b7808e9b5b18ac30b80129b57247c5d7891c9b530d4c06d844c9b4f1ce436f8da58e160f543864a3b94760a826d1c9030e8224126d0c8cf0e8223126cfc99312f21d0c4c54d9d8296053c05380749b370c2c1544a21875628826ccc2ef0c4e365e371870e951b0b8408e86ef111e2a326cac48713352eae0648baa978718e45e14d9389ce2bfc3864ceb8eb233aa6c8c68d079a1a1a6c7c36f08e12dae12f823c8b5f16bc5b54d8d823a05326c5c06f048d221637688849b13084411e4d878dde04741694b818bca2e026c2c60f0e152fb638b863517d9360e17c82fb0e6235fe3758d24968f0a4c2ae81bf168d35662e88d7e93e3107c4f88ccb02ea356400280f29b0302a40ff4d7f8d721b2a5f1c1db17c5359e2e886ca914704744514ce18d5a15d2663cb1b0d95324e57f84d70e1130061ee8cc697db2fb46004c89819a3222630c6b719250f2630d83c8870b013c1c24125908e318205dc0c90175002e0058124942b107c50a4c4d8abe3132022c045008e166a1f3c3e707d6166a5fdc27319c1289e5fd8a2698030f846004c9789fa325a6afc32d1abd2ec61f08bb099bb0f8c66e4b9d87ba2e72672c3e119c92dce1f08b7298070ba46014bad87c22eb2693c6ad1acd2bd62d78af4999b001c666421d800e0872458c29311612c5e2d28b168c47188c69342d58d760b52630c04718c130be3698c2e81770a1c05d41258dde0492580c5a71601348e35e8d22961715545854c838e96320a2cfc6b70b3d31361498c4c98730a4461c434f8c360d3a45dc4d111751e2601f87889133109c44c40878106021a324c5b90c91005630b8014927f156c49f4a6192c62982661c047198521260238848908f011c4234371808e0dc21b7c04706dd1e3659287e10f1932262648c88870b0fe40c58385173f2e7c0824d7d8d42172452d4d7b842a0b5a6bcc18d04e2284a6bbc6170e1531f60778c7c9aeb0fdc1bf4d738d26269266bc60119ad2c6e35a8b1a9ae31d8c425850c8e2b243c38a891692db253c38a896c9adf25a420f8970911715342d385688a4b0bbc30b8710895305dc2548524843713f461d4125824a0a5400780050762222c10d82d69adb16a41b18cab905e21946558458871b11c41c6846a9ad717342ba4ac786a217345634c738b6a31ca649c5550b2e2ee41d585e119250db6023836c9ad3036c41b4d678892112c01980bd06751c562d486390e2935960668af69ac715740f285989ac30fe40c785349643169c2a68b209abf0d041a289b68d3b11643e6869c9abb1b7c398872d04ce19641d583b10bc21c2438582ed09e10c9e0c683f7064d161e1b180ef19a2161a6adc4d50959225e2628187112d2d664df89d316b1221e08c88869aab2b541ac8d550aae13ac26c80089ab3113422583d106b9355e1fb8185830a131444b4c7b98f611626aacad501b61ab422746438c022aea183c3070c861c5a207c3cd081d0d7e1af83d30d1d219e0c384bf10cd354e2f68aba94a329442b4482b819a132441584329aa31b9414682df05a506560e881949a9f12bc3864937931a1ce44c7493587a60d7a499c93504e223f247dc93304e223ea480c93704e224026a6c8a513a61bca6a5c7630be6181440c4d498896112406b83348437097c10d4d478bca086a6a2c64f0e5d2ede2a685a50ad1219e433852e925f30fc55d42e785be0b9c49782ff127128562398a14952f14543748730805700ac1af48e1851a2a5a40bc8e1102d1c561b184fd0e2a1a4434b8bb69a87107c23984df18a935064b186130c4a298256cc16515b134fe4b1861f0c1e298269ec4110d2630442564d3b84be098c0da4c218dd21af4610447d876600440098339066e208428c86bd08e2119c23e80f29a6f004c69b4d39802200240704d37802200241d9829717ed28c62418a309a6b0ba44f34d338da217cc37a4d31886a1a5c2b34c23896a13e4297441d9026107436b89ea8a9f153c6114cef897233ba697c6950de934b628c86bd08cd34ae128824d0b1129be39d86bb14dd1f463aa87d0985b16bc6164d2989de187c38746498c92156c5c9448d86d61232693c27d15d92bd62aa861d15e92d462d78b509a4b322c4974d238a321d0c3964d218c9a1aec39681770e5d026604e80990a65045e08b84ac912f225c37d4d1f8fde277a68ec41f08ee112a68dc6d10bee1bd268cc18d06550dd61ba89e8994b11ec3a08c5b1a2e16fc6524d178d6a1d043654b31908a1442531c9d3137e12f45318b309a2b1dbc0824d138ffa344645089de918f09cc2ff88c69a1f0d8c22d4d0d81de0d8c68684590d361a5c1568c570b15343641c88350fc21eb415686990b15) (q (ReplayFast.packedGroup 6 0x11e42a348218012004400988209b5b0d641aa8d9d8766004400983349b3713a43128a6c9b170d54314857c86af13ac1ab4d818e1a369426b8a609ab319346914d558e7a1b7c28c841f08e6137c50a8a4512ce1c342a180bd028e038269dc73d0e86263269cc73b181d34de2108a60808f010c023846c99c3193c0474a1795fe285a4cac0c5020125f6670897d1329338639c874112f533161388d189973094c5124c9589be25620d7c4410afa15d40d786af0aae00441d9800917ed314e0c68cc5064927c620f89f108d9300e1a88ce11b292dfe2df8c46969f0bbc276870f12ce1124315835c929f1384072c41f129d0236072808c829b03940a64ad981ca36b2188c0e506212b060728ad89543039469c447d81ca11f254ac0e51a6d2a0e0728d5494f30394541427981ca09e2526c0e518050026072800880230394008401381ca004a056c0e50159292e0728a94937b03944de49fd81ca29e2047c0e5011d06460728190906709b419144518dd60a4c419435781b60d5c228498781ca1294008800907662fda4c2c605099925fe2128d4092eb0b945bf496d82022d3c65f4967889200cc225496389ae25762748a6092b311242258a7118a525562aa8bd71771253e23a899a926b1b843718a6091471094451493395ce138c2698a6112271b846bb49018b8633ea47dc74b1ab123e64b488e909da26421dcc52f077214ca47ac2ff0649234e4c485d1130d222627e8c94910b17ec5d6487d803e27a23d9c18f197106f600e89e88007000c3d981bc88ab0d8c22a4867833e0ab2423c0d900de053a3b2c2f917051c562578b3a8d8f1b9438746c5882613f443346c38b4627f2360c1d118d9197635081b48ca7072459f4481860a301222ec1d7167d10f659c85a0887705ec2a2440f839234d2204c1cb1b150fa60e5802d048d0f9e0ef875487b30a0c6cd43b190b62c021d4c26f144907f6405826b04de1e020a2c183165d050656589d5157503960728962815f1f943ec408d89de136c009408b809e0e1a02cc059056e021e15a890880b3317437282e5015e0f9c18e81410e26016435c8087011602344ae895912aa0c6c1828ac1170622b447c87f904e22b2a043c0590d461a84389831d0526051404381c303e234ec31286130636004c0bb84db1145051617286e505262224168811d0432004c3628da4810f053402c88470d721a8c3508713063a1b9417280af056a0a4c330800705f2021c387870d0bda1b0436181fd08920f4c3168219110a04540a241fd8cc207f449a8391149602ac20740878cc21c4c04382f9029a016435c86a1063a1b9417280af056a0a4c27784db0026086444285eb022a17b40a2c31b1a7606dc48d891d063a18e45db85a510b22174501887d0e3619cc138893309fa23fa02cc7130dca0b9415a82930cc2016438784ef122605142af82190bd6021c16841f18ab2194a02cc6e505ca02bc02c80e5856a244a057c74709ce1c32043c2670cb9016614986e505ca198418e80e5028a08641688885022a157c35983b1029a1c4c15a8007001e17b430980af085224d40f8831b010a103c48d845d0baa2e8c02c847f0e02021a0f8c713063a001c0f840af863a03940a2861304320b94442811505261b94168855f0d660ec40a68713000e13b450b80af03e301d4042831a815f107c1b8866103e2103c2048057015e1754243843d072907c620f8371063a001c1f4835d087a10ec2ea83970572015c0cc40e5829a1c4c17286e5056a0a4c1d48da509de1d1c38785ed0c4a0f641e983cd07d21acc0d881af03660b4416b811502e20394364844881cb0be418e80e506de1174480897f12ea253c0f885a9064e119c24088d281cb0034003800f0baa01640728151033202b46c0445d863a24742d2863908ba09c447d88f51602217443e88ff07ee2a8222ec5a50ce621ec42d89151602243a1f5c5ab07ee1d921f4c713063a0ad415c86c70d92021c20f8371072207f648e8715123107c64bf896d12e9021e1498007001e03942148151029e021c0cc8171018202a4234839906dd05160a682e50dca0ad41498007001e004c08e84db05ae36740d989f50289050662e82e50dca0ad41498661000e003c58d83e9029a07c40a089850ab2070c2e586b30aee1894309801313ea36cc0a2c2b901c9050637283e916360b94149800d001e1ce46d38b7f0e161c3427384db0026157c10c8b810bc222143598a950e5a05040a2842908ba1b2c2ea81fb03fa36d21f4cb1b07d60fa44b387390e5907c62b18b1b18ba0b9437282b50526198400789250e72369c5bf870b0e1a18b426d855f0bc21acc526872d085211740f886ca949b31742b1866116361b9414986b305ca0ad40078913124a1ce46d38b7f0e161c34526862d09b606d42f0842903ee1cb422e8cc69b6b1024059487f890a331a329c1c3140d0f9e330855d0d6e07942df83e70b320adc15a89230d6e1574149800d000e1b9417286b30ca61ce46d386510e1a293443f80128ca70b9437282930ca536ce1d4811d09463672329ca890ca536c6244847b06d92f0e1fb8670951b12f450946538aba0a4c354870f094613bc0098219110a17ac32982d1022a0c6a543c32313aa29a211dcbc3176d053654682e1001a084c11d8db1169202b40df8a87048a04540a64db185c2084c11d8db1059d) (ReplayFast.packedGroup 6 0x2edc48e8171122e13f42098457151614cc38d80ed0dae18f470f41719406273423f8171087a38321f5c5d51232247c0c6861300b223bc13883290fde20bc501871b0c72247435b8cb712a9022e48c8e53124229e468084b1097612bc48f818d1222242c45a83f7197e13d428084fd122e016448d85ab06860fac4778c0919161b6c5ee87ef0fe6280c404808b1c712f761948cb517be09cc51288a510b62f72604c6e50d8e228c2368c0880b3246427e891709ea04b448f818d00b23922309c1cd1c9901662e586b90de2016445186129a03247c6808d6590ae1fe44ef4d01831a2ffc0c0852f0a6a38f458284f509fa0fec487891708fe347c5e5c911121622d44e68a031c4e2dbc65782a903c22472309c6e517961c3c2778ba70aae184c41b82951b6529e63a28a791752246c46c80cd0d8a0c1448b8c99121e35944168c358ff234023bbc0230eed2f7e194827317bd2eee00f8776966f183c59b48a389b6228a59cc90f123e322c5e486db05fe2eec35c847f0e2e36ac38c8c350c620dac5c984f5167132de1b0836b196e245a5d4c745175235ea72cc2b51ca1395e06081669cab18640e885c7199d394e7288a39946628e2728ca3311a9393e2ea8ba2903f17fc66e4777887214d4083809d076e0dec1fe80510eee207a726c5cb0c4e333a725ce3900a21b5c3a9877294ff1b9453f4e398e2e38e438c43a99a360ea24ecc4c913b132c63f787f3139a1e54154810703b6294602481fe910b37d455843f38c7216945d78cb107e61b5c348871b110a29443384e498f72322a723c415082e0442722cda51c81390e30b8215047d363626d8d8c9c8312942784e3f8b5627a271ec4bb07e614d271dccdd195e3864136852918d12f7e65a8329195e14045ef4e398a02337271bc1e903fd11b6277862b0e1d08e608e846d029e01ac11c819902d20b3a712c6d7139a280c15487170c7e078a674c7d50e2d14ae0c0852b1c4907f663581fd19d138d61da83fc9c67181c66a4e319c061c5a664c63910ca280c6644e2f837e07940ff4dbb8aae36ea309c5570c262d2a653c421194d38b630b82e3042a2b4411f827b00e538ae1b185b5131106562dd81949c53156452d4c9d90ba209c64e843094ab16ac2fe83f714a906562aa819488d30dbc2344e258652389429a4e279406242c45a83050d2a2ac46fa84f516de24720c0c50103011f56194853504a21f52712c24d0fa937be0c78329014214d26c4ca0f1409340660288d8974b0f8c1f0871a96bf09a45af49c383b6270a236c2e51bdd0fae2fe827107d62e92232c2771b1110f650189cd01ce119421e41758d723474226835106de319423681751a010d5e14a86b2867331c438c431186220b8435886a90842108c19c82d106ae0854004412985a204a416b4e2387a618b2710c55d05270a4c4ff4e1f973a1914408887707ea1d8a70ec9cd14060aac63887fc830f061c26289d89c1b29ac1b58e0c9ba7374c3434e1b980a22845dd49ab882226aa657ccdd195e1c5a70cc71b0e321b6466e412982de04a270bc6db07b227ec38c4c0b8bf2246a5d4cc0b1751385648e8947123d384e17682ef11dd35ee3a28d290e1a1c2c26d860f174d32b614a81191af6004253cc74514f130061b08cac8fab02840408c010faa09d253dc1c514f5384627e8a0496a71a945a94e0f838e076441d4b6f940627345b74b5385021ac45a982aa96df0dac5b78e0d81ce10f2254c1d5054110f635f82af0556076c34a8ab10e2e13d4318843c82e32dbc53581710d6212a2705c09d0a6929e62e18a7893b327645b3403d807600f41574e099be62f5c35486e31b5a113a703c1690635302e2778c0a9bdf04746f74e05851a27fa701c6311bbf076c2cd4427884e377a700c06f186d0e561a885cd07292e06172870d0e162e046de4dff96960d6c2ba44058ba61012668c5570bd52c86590836319a137f617188ee880b10141cb4bc9920e2f2448b44a989520b4a6fdc3510b8a0e42554caa908652ffe27c8bfe9bf309ec0474df790f219ca434c33910d130462088693182211c26fac717060e18fc5d64dc98dca37226f9c70f0e1a18643a74df1807600fc22d4def89b6052a50bc2ef142d37b61718bea9bd714bc1dc84b1101532de27e8cb686cf0f7c1b34de9807600fc5ab88c098c31c3438786210e9d06060c0852e977f13f45df89f9156916c62d88c609bcf30144508bc89bcb1aa42128de39a7e1c3a620c1c1039e20ea0abc157188113ae26c84eb174d32a63708ca89b2f365c530431381ba0c4a6f0c0d701be2fda6efc1190185377603681509bb71ba428e87369bb31bac6314dd78e5a11842cb4dd58dd214743964dd38162102a6e8c9630e1d29de0e68a768c5318a430a8a609b9f0bec6924833860220ca6e6c5c3198d372e39f874112ed3726171870a88fb002423e4c798dbe31e24e4c2071391371e26e8a60959315ec314861514c213445644b8f971e19d26e2c63109ea1cca6e1c5bf0baa0dba5a7c41f169d370636f873d0e592e2632685bb171121262d088490b312e265c48d228b3b11e42e0836b167216726dfc61714c136f626d84ef14c136ee309857a9b73186c5304db78bda18042bb81cd120536d639d870c92bb1ba46d6857888cf119c665893f0a3a257422541678296053c0b380a7033136ce21386b28a8f)))) (q (q (ReplayFast.packedGroup 6 0x2fe416f8c8b05fe1b6c0c683250fde1fdc4e687e31406214c5f2871717fe0a0c55583d901d22acc1618257034a082c088879f0f421e8c3ac8785176a033c19f44a3811601d472982ed11d2128618283f3897e03341f7c18d180a0eee19f809d8fee214c0c6819501390ede15a808a80eb022c15a8074867f1fcc3fb879510a6382c083432d84e60fec5848328845f0cb400f8cdd067e0142101c6db145613e471e83311c71065628081811456213c09bc9bf1655027629a8bff0fde1fc43f98a03137e1e545fe8ba5020e10e459583b7065a027203ac30500e902e600c8cc0812f1c34372886a80eb01d447484bf1ca60334465894912c2063404b8c050fde1fc43f987f714061e9c4df879510a604f421c8b2b020e2ffc0c085350786017c04ec37b1c72255204bc07511d212fc72980cd12c2063404b898b013a22b445288ab0ff21dbc4df8853196a041c21c81811bde0286582887c813b025c4c5874f120601d447484bf1ca603344658949031a022c51980a10fe21fcc3fb89bf0f2a214c595810717fe060429a8e3d0e2e027466e40a195ce23a406688cb129225840c6832917a632d41398d250dca0a345208da5130613c436283f30942129425384a312e2262416b86bf04220c6c0b98c06812f01d447484bf1ca603340c68661012e22b445288ab0ede26fc4298107177610e204bc66100ea23a425f8e53019a232c4a48961031a02843f887f30fee26fc3ca88530872041c5ff81810a6a02741db809681431984481807511d212fc72980cd119625840c6808b06522f4c69286e518c2028442b884f0ede26fc0838ab7165628ac38b850104a21f3a050c8e917a6063419484bf019a232c4b08bff140a38440c085351bde13d44b880a1076a0fbc1de83b709e22544411882d094621943b787ab020204dc07380b902262a743cf87a1131220043c2830706ca094412686910b1902860c684bf0a6a37bc0c08bff17a634941468661119625244b089550faa14ac38b8695141e319c411409786f6255203ac08b1ca601d43a789611292232c4c58079120609c4096818d06521fbc3f887f30fee280c3e4879510a62ffc71e8097095e2f4453f87110d9a34942f683bb1c71025e0c687f710a638f45ff87f1137e1f243f78a0304e2060429a83fb195e38e436686930dae2eac3858433103217b4067877d0ec20194101822e80f32b9c4898dbc80eb394c688808b012e12bc0508075120639544c1894912c212c425d8e53031a232c330812d1466065438c8a8b0e2e13d4280897113be1fbc3f887f30fee1f8c3e4879510a616e403c826f07ea34941dd85d9102215341458283187d0eee11a822d00ba024c10582071826041a03ac6cd0db634a43878d251a7e0a34005811d1882354416b82a104be036418d8e07010601d46c64195895e39544c188cd031a0dcc1a18493032a1c6454584f512e2379444983bb0fe6277a1fac6e51146378a1ddc0e7095e1e5408080c51cad065672a89830d9a1a4434986db0e1e34942f68d3f051a15b4005886118821dac61982a08143072463086231269025e7298d111ca6022c0ca8d65174a0634465866114662ffc0c0852f0a6a13d427e83ed13be1fc43f987c9137e1e544a4895112e2174c52e8903012e0ed41fa83bd07760edc06280cf0192028469286db0e2e08d4119825113910286372828d1146109c1508a6103e62cdc06082d6812f25245d2818d1196255404e80a1012e041c08280c5019e032407384271a4a1b6c38b8235045617645874427851a109c4d54a5d839209f43108623047e2cdc6de8d969357310415041959ca635945d28e53031a232c096808b17fe060429785351ac20fbc4a489df0fde1fc43f987e3137e26ac69286db1bea26240ca898317560d0c2188c9d0d3630fa4d5c4fd12e2252427a86e5051a228c6948a61141e37d44c481950d7e32a44d58982941f1a4c2198431018a0d0c15081d1130520760628c37054116e64a889490cc2207427a84fd12e237942dc870f18c234fc48188a3095a349408486db058a1c5c1058255175916e627e897112921a9c36687171bea18c42dc8988903b2fd4299871907fa1b5c6f5881c92ab0ff440e881b10161db436b8bce8cdf155c6de45b98b722e4a045ce53123224840458305087b063421e88d90cde247c0768777941e0c92337c4bf019a063433083250fe21fcc3fb87a7137e1e54429813d0eee10e221ec18d025a0b947098c8b087a1ee448f443d99161b6c0c68911121622d43a283250fde1fdc4e687e31406214c141830915560f64074871717922ffc1618ab304ae3264088820b121e1e843d18bb51ac21e12045c3051232394c4908a79123e022c46c80ed186a215a076c4bf019a06345ff8a051c22060429a8e3d160a13d448b83fb121e11fc2ea8bcb0f222f6452e408b9232394c4908a79123e0634488890b116a340425784bb0962022c4268857109e280c3fc885b065232d41388273195e23bc71c85010c261a4465d871b191e246a045c9191ca6248453c8d01096212ec257891f031a244448588b50116243c1f5891b087a322c59c88ad0ff21f841948955122e13f45df853301da19bc5ee4955831a244448588b506122aac1ec8bdd01ce076c2d2819b123910f648c891f031a244448588b50dca1b1c2f689df0fde1fc44178a0310b6) (q (ReplayFast.packedGroup 6 0x39c608486b975e280458b481789c62bba2d8c5b1145920362698816812f23bc15e86e51b92025c6d286171019218e46c881189ce29fa406c4d3174d0f261d583c88fd306243e747d585062aac3c687db0a96229c5ae85968f8303bc18286cf150e29a4128826f112a1e663b389cd0f6e2c940eac2af050a078a04fc3050d9e33f441c883113ee1fe44e988a706460c9455d8b670ffa1c5c183809f0bb20752162c9fb155509563ac87570f820b1412a8c148ee720e44fb87e1114e38c415746c784ae2042250c183019a12844f6464182fe3062309c3230fde20bc4e680ef164a2d5c5e689f28bdf0b040d281e28b6336c42d84575829a05440a5806f023220da295c1190a56052a2b2c6cf11ee0c145658833064a1bdc66f827302fe33c2295c4d509ca140665686ed002112ee300814089431e64080449d8312013c59e44558306276221ec9d513d90fd600484e502a1009e03081bb009a009c43143f398c631021f7c5f906861bd444d882710ba34c21f5c1d1040508961a1854d0fca216c11282c087d334fc53083d789c61c221ddcbdb09c6134c5308d3f1921080e3a48202844b2c04112856a876329a4303889b10ba2c021d4c31b0bfa0ec443d431b84e223c2163c98906e6168c2d385a91306262c3a48619051226f45a5835b07560ffc64d42898e92171c30c89bd0ae907562638b72838b07540e2883a84731d2436686db1a4a0b7c5ed870b09a634fa117c5d3146d088e263880a8437104c22a42038c3226f463641bd896e1bda0d0c0bf05b1047e08f808e832b127420b8112830309ac1d441718d9e1f944e98ab304461bd208ec05912f20164088c2b5123103b60c4878081c7273450183d917c61c5a04ec7ef139a1f8c0ab8aaa8133177424d87c280eb071c54d405981c6248451980e311a20634488890b116a1f544918075036e0c1421e8a79123e02744ef82710fde1fcc3fa87f714061e543d7885317fe38f408884af01da0164083801d023a0fec02780990cea243c27e8639122e247459c87130dca05c208ece391c761b5c2808753197e1dcc02840ed8bda17f4387891b0d4e281a02cca3301c6234406780c9031a1f5403a8923060a10f453c891f013a277c3f787f710a604443fa87af04e203b446c8911121622d408e83fb0cea14cc31a8059176a246c0dc8760823b1c4c51980e311a2033c064818d0faa01d44918305087a29e448f809d13be1fbc3fb8853022212bc71e8bff140603b446c8911121622d471c8e3b0dae14045da8cbf0ec2243c0dc83eb1235044671e8bff065a0604297409d81c628cc3ea892311a201d4182843d14f2247c0c68911121622d44778111023a322c36d809d095e12c425d8613123606543f787f314061e5459c8c1f1c71065636d818d1222242c45a8329196a09cc71c88ad11521dbc3f087af020e00741848a2519ba27a471f85ef178502760c681950139047608880e311de01d451988d10faa248c182843d14f2247c07688d9031a244448588b50dca11b40d084af096212ec36386130bda185c48d8ba7023a277c3f787f10fe61fd450189bf0f2a1ebc69e8107086a00741a18565157e392a0d0c22f13bd044607188ef00ea28cc46887d512460c1421e8a79123e03b40c68911121622d406280c9019e06f464586db022212bc25884bb085a184c48d800318561fc442788a517bd04460c6832d02221fbc3f887f7140626fc429820282231b6c0c68a2b09f2140419680c9196a1e043ce8cf302220a240d082c70fd21f9442988a50a5506f6071831d00ea28cc46887d512460c1421e8a79123e03b446c86e508da06f425786c70c2e08e45d341bd8faa038c4918a3311a20c1421e8a79123e063419681bd0fde1fdc4298bff0a5e38f40c0c181160a13d427e890f122e11fc5e541bd93be2342076c18d1222242c45a80cd097e03b40ca884f026e0272071c7d5060a0ad472c8991037a01d40db80e3060a0ad472c82a1051a0a040c688cb129230dc69280170db60fbc40689df0fde1fdc4e687e310a60aac15482c317fe067c074875681c71f5418282b51cb22644071886b05da34941f788e881c7038c06280750faa0c1415a8e5913220634465894912c223a4494819d043625c44ef87ef0fe608bc5018795095e12c425d8101020e03a400e87550eb21ed440986d70e321c5c27a86350c82262c71283f505063492117c18d0775038e2508e5880e70fa4123823f01c60f5c0398211017e020c18d8d50837b0bb41f988e8813b0634196809d196a1db43b98a2b09f206f44268857109e280c3b789bf0e2e041c1178438837b0634196809d196a2c1471e8bdf115a1dbc0de810690d70b7c16e83f311d51f5643586cf14661f54468486b8d9e39643eac30518611e7e49488e88b73240c3cf88e880eb1c4c18e842b00ea16e415a87d484a309341288cfe90c31b3c346868f0c6217b46a68716843713f410d8b91107f27e4558480d861227ec5f247d5860a248c3678a33186223423d1c6cf0fde1fc450189d30e2e1bcc3188a748f3f0534494476b8ba61a122dcca3300ea0c142dc47118b8e260a362c7a70f2516e646a89910d9e30c2295c18119d10ede285880d0f7501d61db807512f1128e45f850a811720fc59540758116394c03a82df0946322c29583ef897e033417f83ee8a570bb445788db11be) (ReplayFast.packedGroup 6 0x17b408182a1036e07445db89828207180c15a811d0b6203bc18289890c7223ac3c887c111d2139c17686e50e1e17b443c88230a4e25844a48713085603142dc808b020609c45d78a09009219d429285a3058e0fb419e839312a123ae4e68a03189e2c923b9c0c501150026004801317ed180e33087728bdf1a54155456f85061b6c2f783d8868f0d1c21c45078dca04f409a84af02121c3c16b85ed17a90e7e1cf860300c6083c118449f974a141c0af82ab055e1a541428717175e18d42b743ab95a200b41d5432d882a127a0c7c5b511d5009e06580268173063c1964039807202e220ccba5195d08962d3822481171b3c0454027868a009a19fc4b3083108ee2d2823a8317062c19f49d98dca2e022bac6bf1bad14ae170857487570eac716430b8616385a05cc09301710eee170852a85df1d241dd407985de01e24e4c2ff1bcd167635f859c88db1af45c4440585de11b21b3c2e31c8500fe01f836680af015c202499785b629ea280c2e10a01255636f8db48b93172460148fb8b6a2d8a423c2e9108d11ee23d88fa9227136c6cc49018086349a47bc6bd1bb523ce35e8dd491e31ad463c41259b620492475c55514ed236e16f8dfc90c3144c2a04817895e2faa3eacc4b05551f060c180cd02011dce04c802b13210266015809913151d5e5f48be711e515960c48273065102662d8830508aa0f240158949119625843ab8d2505061ee40bf81890aca27343f1809907b2069455945658fde22542b2409985061b3c4e687e314062aac1618ab30ffa1c5c18680e901311d5e18283c90056240c49085b108aa190e0e485b9167d184e5d7854d19e910be2b380eb085e04022d8c02b1ca10f261388ae10c85022e36b86d90d26022a1adc4af17650ae6037883a840724844818d250b72117207ec4c70c0a1bca015c11d005603f415c8661056a0d6c1e48202897707cc34743c9923a385435b8db103d631ca1adca39023a00ac15c82b50e96240407e8923122e247436780ef0d6e28b41828db118e623540f588951aa62ef215cc0fd00560474389842b05720ad43a38817123a0dcc2d842b9823a00ac07e8a39056a248c48f891d0b96149c15c835b039a23bc13884ba86b7155448888b5060a2ef42bc85ed07a62aec0a08cd5112a09c4139826d02fe280c47787630ffa18544258ba7092a142a15cc02b01fa28e415a8923123a155435b891f0e260c142e5841301de184c13888ef039a2ef42f6861515762ee444a836118390a2631389bd14ed03f62bf802b0b96158c08e8713085603f4330874b12020dc415a82b9181a080c14489bd16960f241ad848903ea08ba15cc11d01fa1d2c01582b5060a15fc48083710b96248c15c890f0912100c1178c8303ea07e452f88610bda12bc66a817b18850ae608e802b01fa0ad449182b911a2240448b88b51216027a07ec02b0b96047407e874719021dcc51c82b5123e0c1407787c119160b161628be08a4b22944df8a4881fb15fc51c89ad056a0c1448588b51222248c3678dab115a22943fc89d30ac900ae1af811d01fa1d1c01588170faa0ae42e88c81056a234448588b5122e0c14077841310fa23644088c8b0db60a0c555852518761f642a885030a121f944df82c315f202dc067875690fb060c0668c8715f1205e3a382b5121e24742448b4c8fab047451c8747056a247c48e86b70b7e1b2c6408db1122e0c1407784130f82322c36d87d48f83204404b88d904e20ea60c180cd15d100ae08e80fd0e8e10ac2bf8a390752174464083710f820ad44878489080608bc64183910d3e29c401547c1823a0ea42e88c810e8e0ad448b80ef19fa20e441887e1137e2aac57c8c8b019a218a292c2830f190ea62a6811d0e8e1f0435c847b190217546e182b5159a247c4878639075223bc04b8c8b10fa23642738e130a4a205c5d347c1823a1dcc209854d0afe1d1c15a891f0c72169418287c10d2a1b6c5928c8b139a025c3f789968f830c1448f87471b561e3445482830f5e322c18d80979bfa025a3b9c2b5122d03f607e835f856a246a07ecc5d01fa0d7c08e82b5123a1adc1828911116a242c51c86cf0ba21d2c3308c471906245c487836d01de0d0c3b98b910a0614243e087e891ab273450182af0e2e076c318859e8fd30c1436782510fde1fc44e68a0313a62d6415787171a66131c3634251860a1b3c565832504a21fa2457c6070f8205fc66a435f81fa28e446a86b9056a174408e874b115e0d7a46ac8d501f90d7e45a890b0afe0474215891706e2027c4878403072208bc0fc805506bd22be45a890b023a122423d88ae91ab04743a582b5116a242c51c85d1188e320c457c917013e243a2a7c3430b5634c42b380c9019e153a07ec2b5123e0ad448d80fd124519a64e68cc918020aaa07ec0fd115d196e2b38c290aa2269c2b7c80b0f6a078a0eac63519ba202c07587b503aa0aaa237c343100e0dfc34c846f100903b60bf80ec80070d0c2b783870ace34c402685510192000a07ec3ef0bf21b3c08e8abb112a227c44d8a030ff2202418287170ffa0c8c192863d0cd219ac27a827302fe03f448e882f116a243c1b3848916de196c48b477190461a643b848af857223421f7c6390bf21b3c55d889514060c1438b40fd86860fbc07e8386875316a41d4487d85060bfc36d8b030fde273450189eb1556))) (q (ReplayFast.packedGroup 6 0x3bc13988d5123e225458f43e39ca60f8c280ce5309b30ad4267c9171232128e18280ef192d0f8e4ee848507de0f8c0bd8183056a247c46c874b0ba2138462886cb0d4631521f1c54d0b4e0f8c15a88b51216245c0778363060a33546868cdb064a18142f981df03c2013402787ef105e1412245c2dd1a4911ee23d891e88df344c6388cda84e71214139446388ee1ae44f843e387c60f842c3895288bf17e40a08cd504da190220cc02b07e30ad448a43e781de27344758e03055d0eee2688dc6876f1b946f643a9884234fa14ec4df05390c362f08bbc853b1d1c14e42c789be1d1c57986a31b290b1635486ed0dde0ace6d68448853b08ec34f8c0e84e71d2c4a1425d9cb2234212bc41f142a1ae46408dc3199508ee3a58a1a831f136428041038f4e04f2068c2831566081c10287ef0fe627342b787b50f761d5404080d100c206ec1a482b30ebd03ee14189cd0fc6280c1ec8ab30e2e095c2ee856f0c8a1ef443b40738776071200fc01f0056248200fc6030b6203dc3308713056a232c4a48961060a047401f801f0afe1afc03988e905da139c0818d250db603ec139826d04e2240c0c789330476260c2f686fd0c2e18ac53084950a26109425680c1153a11c44a883610b560d0c12e8717115a229445587e1137e216c3d8865b07e2000a12ec3430b561b6c14186350cd6201c237837f0aa203ac07488050fc61f0a07dc7130cc216c407b8603056a047401f801f00e623a40818d2509ce1afc182829d115a22ac3fc87e10f6226641948aab07b2063c07d80e703b6260c11d86170c56298428984250b3a11c44a883610b562e2a11dc1c905da1c3c51d823b0dc21b8c494825d14990a7638986610b6203dc30182b5023a00fc00f807311d20bb40818d250db6139c35f857f08a6149c18289611292232c18687170e3218c427a829d1206063c4998983047617b437e86170c56298424a8425095a030454e847112a20d842d58343058a1fbc3f887f3139a216c404865b07e20dfa162c565065205fc251423b83920bb43878a3b0dc21b8c494823b1ac50a76692830512c2232c330821f13321ee43f78641139a1f8c12fc7b70add040e47484e705da233414686e503821c3c10f8a890206064c4fe80c1027e109a081c4e705da040c620829d1689040e27382ed0dca1c3c12f828d0d7e0a84494855d03ca38142d08c4d08c6117c31683cd0a8101ce00f857f007e114c08e8527060a16c40398d2505061b6c58187ef139a1f8c501830905860c3438c810f076e15ba039c5b1030604b400f803f056a0474182860301ee1c4c215807306521fbc501825f0206260a12fc6bf0aaa16d40e88e0512fe15da039c2df063a09a41388903039224cc59f807303920d9c59f8b4705be1b9435f88cd0e1e18ac53088990a26109425683ad1c0a030401484710b26163c0ff41038c060b7c37285b1019a060c01f801f0d7e047418283a90652039c3f889bf02061c2c38784af0a6e14e455441038b62060c15a830506521fc442d83a901ce00fc00f86bf023a180c2f681031206185c3158a610a26109454e8e0512a2152c2d58b70820716c415a8183019a0c1419487f30f2a041c3f8885b137e1f243d383a901d6180c16f828d007e114c08e852712c22524465850700be018c0308e1917ce2fbc2a780519086122c028401f8c060ad400f88e9023a139c4c48527060a16c44b0894911961bc433081031a4a0a0c36d8be1115a22943fc87e1137e15944cc8aab06120f640e48c3903be078455c8781002e033c3fd883b04be260c2d2854d06921e1c3098439082a17ec267425f83920bb45eb86271226333c11dc1fb1499040e30182b5023a007c47484e705da262431c803f0a4e0c14389842b0dca1c3c2f681c104e2040c45688a90ff21ebc19486730cea05ec16385a507da25444c1847910c23502081c5ed051a23a4176863912c225245d7871b020613d44c188a31a81070632189028207169431c8673047621ec0db89bf0ee60a8200fc2b513120c142d8801f1a4a2f84045c8a11605007e15a803f08a6180c37282df003d01ce3808072803f16c40668183131218e408e830512c2252446586030e2610ac045827304da09c44818103115a2294454876f0fc226fc3d687c1020e03ac07487810ec6200c0e089e906ca007c58a8439102e260a0e0c9891292232c163804d07ce26a2081c639023a149c18285b1175e1c6c34a86d90fae03ac251408b8b6203340c18639023a149c18283a9065203ac3f787f1140626fc5d7871b0d261b5c36c8bef077e288a01fc2b5023a149c18285b112c2252446586030cc225c407781030afe0b1447484e7011634941418aab18761f643ee87df139a1f6c2818509137e216c3c787cd0fde229c5ab856513320c3410f818f083200fc4c185fb07e216ac001408b91d20bb437886610e260a34372870f0bda2a2404582a1039231040e0811918c60b5c12f8d46811723a44b880ef082625844a480c51252079429285c10b360d8422c883113ee26fc453808b17da1c62292c97112a20db42cd85a30b6a260c42f877115f10b162d880ef08260c140c180cd07521f04642827304da1e44284879882070ad42d8897101de26241b88103058a3492081c603056a04742d880ef060a262431c88eb0f221f0447484e705da216414686e50e1e) (q (ReplayFast.packedGroup 6 0x127c04f85d10d461b2a2a8c4df090a13363a384cd05062e62266c6db139a1f6c3f788a70e321dec47a449f890a1d1c372809f08221a8c36585bf121e247c48b80ef1236247424bc36318f62c5a1d3cbb11abe0dfa1c0c2830b560fdc36d8b030fde1fcc62989cd0fc6280c40484f907b22aac559871706fe03a40d286351abd0da619c87ee85671aa437086e305650a76242829c85270bac5cb40ff89ae2e9a071c9ff052a0cda040c41f008e1b942768b4f05ca0f8c38780811965027e3a38c9481030a4c2af8e2280d3038c49080e3060a264436780811ca6027c2668903013225a42298d6f07621fbc50187170ffa1fcc40487950fe2274c4e687f70ac625444b088cb12922aec5b385d9078a125c1d387531026202c31e849f175e199c40f86630cca1de440080ed1312013c3bf83690d7e03fc1c0802300d102664c88e5308aa026447485c7188a278417489290d5e2c32266c0e31242038c18289910102394c04f8453099a25a46b783b10fde280c3fe84f50fe2274c0e880f707922aec5b3898b0bda12bc2e38577161615f452f8b5b0d4e0dbc6d6850b88e2030425643b19ca6277c192897903060ec2266c99101322484245c5c71ca60c1422a88e90d9e30c44b088cb129207445ad84cd0a821fbc3f889cd1406274c3fe8abb1a3617b4304875d0aee01d442286af1252142c1508309091515063678c31064a0c8c0bf818904d61e143b188450282142c54044cd892a30bc530833d0c3615f21d8c8e908e633da04fc0e3060a394c4c8808112a225c41b680ef192e25e449081d1013e25a41d8890307ce1fbc192817b030623a4270846f81ba34d4174860b186d0f9e26e8e2b06ad0ec64b48e5312c2252418280ef192e24840e883c91316171c5ad83570fde22541928abb16ce346c0c185ed0c1213342be84951b5909b6146826c86af13741f383631311027e729899112920c1449081d11196026404f85c713120f9c58588951aa50c3606f80d7107509565d783070f9d03fe7298183083e0204071899112a223340c38abb16ce25e42f684af08e632cc283844b067a01d406285a301fe039c505889306c20dbc27a8381185a1c6c332898a83d71bec0a0c6090bee206207ec4b7082a2c9a040c0e3132225844a48e53130602044bc818d060a38cc0c389210382349404e84f91a2502060718983132223344b089491ca6149c0408d2505fe03f44b489210506050459289711ade11cc19c81ea82830bfc36787d9139a1f6c3f289d30fde229c1618d3315762d9c5e987fd0936261207ec0e313220bfc367895112c2232c4a48e53003e0d0c5178c2f04aa02740bf818901fa050456586050be61fbc5128a03060e03ea07ec01f05fe1b3c18680fb112a29a407e8d330f9e1d7412688450a160c2a04ec28305fe1b3c66a83250c0a027212ac343185e28bc00f82ff01de027c12a88af05fa1fa2186c01f0d9e15342d383b10f9e0c1c5008d2a84ab104c36787ef0fe21f8c50189bf13a630ac3fe8717149229a428480c9019e09520f5ccf70fde2f4c474408181c625444908e530a4e26444c1828d0102240c0e482db04e625a40f582a101be035c66a883b0bda265c13e8dae84e70c14729899108aa0702040c28d060a394c3678961119629a471983c9150e22540c1817f031209ac50188e901021e143fe871705ba21d44228273115e19141d2850a84e729a444d885d0c0e0ec44458969036e279a136c2dd13cd07ae481817b030623a42dc80731a69038e0718c5c8223172c35b855504e631cc5dc859703d60c32071c26d1ca6106407185cb01ee1c4c18e811108ee107c35c8d03008e1b2c15a836f0e9a2bd448c86cf122222d4485890f11de0c144ef846f0fde1fc40268e1d13a60a141438d1b19d5044608882b5058b1b3c48b830501de13f4650423b890a107c35c8c651a16311a071c419090a1b3c1368e530e26172c11d8d25060a0ad445b82c50d6e155413989ad01c61fbc5658bd3064a09a413888d902f623bc27081cd1b1623ec5de8615177236b41b684210a2614142a08e2f01561032162c4850d9e0dbc16289cd0fb61fbc4538bd3064a36ac3fe88d902f61d2c27a8ce2858b0a0c5558b2501ce245c35c8a0a84770ad448784850b960c1416286cf0476247435b855504e62b5448f85390fde280c38b86311ac620dc21183568a730c1429c423b890a0c1445b854f123e11ec11d89170d460d8c26e87ef112a0c940c188d90a0a354c0f844dd81de13722a7c3050d9e2ebc45687f90a732b2c1928271030623bc46c831185c20c42292c18315d113764e6882f0a490b1637686ef058a13745d343e387c6112a29bc33d19650d7e5fe8bc51be10ce650189cd0db60ce4555426d98ba09b41af446f831a11ba292cd0516490c460a688b7090a13842828423062220dc06d81cb00de14ac0a780ad16f9141e4b38d488a0b138450e83e38892259c06a833484db1b3c20c8e5301ee1c4c18e83e308ee107c35c8463008e0dbc2bf826d1b860ad4365890b12321d34182818d0cc2344c4ef8cd509ea13e43f786050be6224c4e68a0301ce1c5c36382ae84db03dc23184770d72107c0238125135a0ad42fc88b5121624444878abb028233542d58305112a226c1368e1d10ba03b434c8c4b068a159a1f1c4191ca60db41f184d90d9e0ad448b891d060a) (ReplayFast.packedGroup 6 0x246c36788b51222394c58f8895113e27343f187f907de0c1429c883308be097c692405980b2236417088ee80b30b7416d88d6807f020401f892080970bbc4c5403f807e02044a888cd119625240348e530e260c7402c8979031a02c4068841f060a012c4c180fb03a2025c69286db05062f4c3f787f7139a1f8c501833910a60f6416082c30e321c5c129810909ea17745d888550a6a35042578a3b088a2a7a04bc6e5051a37cc1508963088e36ea025c08101620344215805912f201a44a88961119625243788e530e260c740598d25023e240c0e4804b11d223e44f386ab18c1012e14186db060a06345e987ef0fe61fdc4e687e3140620244298aab07b20b0438c8717184603a40d282530bba025c6af8bb11736386c4cf85ab03aa012c1c3411f8166349436d808101a20c1401f841f00b225e44a889611196252472983b10fde1fcc3fa8a0310121ebc38c8a5509f2025a059c0d101620164034803f01021bc472980f70e260c74372811f025a02cc48181c918c22cfc1d58962823f10ac47488f901ba395c21340b3843e020405880d1051a01a437283051ca6254402c8979031a00fc46688cb129203dc18e812d180a065c3f987f50fee1e543d7885314aa262c0b684af09d2258c29785350bae13d41f68bb104920a7415081cf188207dc0f981f500ee2cdc059811f05ad0a7620f80c5088633e4080416d8fe61e543f78a03051a01a43728081016203441828e5312a201644bc818d12c225245ed870f0d0234fc341800b18820a8406280df020e0404658883b009201340278695050a07fc55c81e5060e262207dc42b0de223a447c829c8163020402c897900d200fc16f82e705da349447486db0162034420f8c050fde273450183d915561c6438b81db01ce13d4318816d13120dbc70d847113161a8436040d18102016408e89688163020403482ed11d20bac48182df1a4a0b9c729895100b225e40c68961119625244c18c050fde1fcc3fa87f710121ebc4298c2314aa025e36d8a030e2e1c644e680fb07b22aac2d383070b0a18fc0ef80e9074d0166034803f08a602044668e5301ee0164177898b003e25a46b784df08e6112404b8bd71b5a144c42a80c11125025e040803f08a601a402c82ef1316007c6b7896908e633dc47484df0892350c1e9870f0dca349417f8e531606025c3f74059810201a417688e905be3494173803f08a623347298b030fde01644b48d6f08e60ce202cc059010201a400f832880b3020403482ed11d20bac48182df1a4a0b9c01f8059083e11cc040806905da23a416f8d2505ce394c58187ef007e025e466833880b3394c58187f30f2a1fc44df87ef14061f8c04089830db625444b088cb129225a41a180cd0f8210d434d8417044a0c3c068403f810224840588d25012e1c4c040897100d21bc418e803f12f201644e4896911d223e4176829d81ba382201fc069012e020417882ef131600fc4b484df053a240c31381d717d628ec54f844505650a760408069012e0bc4177898b0162349417f836d12e225447298271053a0c8a194c3eb13150bc6729808100d20bb447481830162349417f82f08163025c0408e5312e21c4c03486f1063a1b94058897900b2063427e83291be612bc47c852f10ae1fe42404329810201a4185c2df124102c604080b112410bc604b836d12e22544192829d87ce1fba058c08100d21b9404b8e53051a0b7c177898b007e25a426f83b70e1e240c6a082710016383c13688e9030602c204bc081124202044b8809712f20a4e27e8c9f1ca5038e4448b25107e328a04bc06901022544729897112c2232c4a480971a4a0bfc36d80e309be0a743a482ef05260bb448188e903060a0c0778b2f164a09ac13787db0fbe1f9c5758ab3058604140808207021602dc62f429d80d2038c26f80971a4a0bfc04089711ca6262c14e8283164a27343f78b03133223a40e4893301ba2ccc4f3853d186e22040188150853b02044b880691ca60bac176890311d209c40a240e3812e349417f80690102260c4a88e5312e225a400f898b05de0bb447480cd15f220b43fc8b02812f01a4040898312a2394c4b886e5051a0b7c177898b007e25a426f870f060a03bc04b898901c6240c13880b102f6060c474825781ba09b40a581191881038e16f828d119a07245a386170c560a8453080df01ae0eb2058c08112e2394c077830512a20db41948ae90fde03144f78356812f21ac3498496810301a472980f70e260c1420c82b5012e1ae423b841f008e02ac681836f1b8602042aa8ad50162349448c836913bd02c671080e28103394c07b80690832025c05584770e26340c1b7894706c20ad435c841f008e0c140408d25083e246c48888b5121e247c48c85ab07ee0ce41c0880511b20dfc2768536810302045e3841f1c421b94487891f12320fdc20f8047064a314c3f787f709ea2734429889316a62c1435984af120102ae23b8256812f0ad47298097099d027e1b184dc812f027c2e582b508320c140348e53063a1d1c242829d09be0a2436582b30d4631dc4da8a19089218942b980971a4a0bc40a385430a9213d420680ab016207fc0ed830a812f12143a385cb0d961a8c50c80c5053a204448b891f012e236407782710a49027e15a8e53099e0ad420c830500d2394c04f85511a49027e24287470dca))))) (q (q (q (ReplayFast.packedGroup 6 0x7e0158969003e262c020811d011623a449082ed05dd022e0158e5301ee0c7415d8e53030600ac00f898b007e047420180410e920c1411c82ef05be0bac6928903050602c40458c3b12e203ec05583210fde280c38e86310ed503ee3a48d3f0e0e2b4a058c4790fae03bc4b8408b88061d240c184f5011614fc3f88707064202ae1348ac2811726fc3d38527019a25844a484f50a7e12bc27184d316c205f409c813d14c2043c03185d717190106015803f1ca62644020842b011625e40558351060a128c4ef89711ade1fc423a80e513a612bc05886fb0d4217b46b540ab8056260c490802b1322394c0458979031a0104215803f01560c14719818700d2240c4748d6f1b5230dc20740ab8056022c4bc8041007e394c23a84a312e1022e020802b007e120c045835101c62484055890303ae2b22055c02b124200fc020808b01a2262c4c8848304e22b2c3f887f513a61ebc05540d181c6120c20185c51bf62a94068860d0775038e24186ad0aae0eec4cd40d181ca266c1b884231c1e16ca055c6010df612bc4cd86ad0846383c2d98a5b0d86262204cc3510b9a07442bc8a650d421a9c2ac8de0811700ac490802b1322260c01f804109061b3c729808b12060c140e48ce711d2060c66a83250bda36bc3f784030ba609f45018b5d0d11022e0158991007e01042418e5314d2225450183051c660f243fe817b0306262c27a88e9080610fa020c02b124200ac4b48041060a022c04c890281170104015899112d20c1472984550d9e25844a4808b1a4a0a0c05587ef0fe227343f189d315560b0c5b38abb0932131c0ab40ab8056022c69282831ca60c1400f898b159605c43ec8b250915022e01583051ca61154474803f003e262c2e286cf12c2232c4a4828d05ba074415080c51252156403a808b0af217b424a833d0dea227c44d87f9104e29242a0408b8b8a15640e3834f16b62982020c02b12d204740158921005625a400f898b007e100c4c189911ca601042298479060a1154474808b120609cc0e482e91a4a188c05589890d7e0dac3248acd14c102ae141802b003e262c481827d007e174c72984550d9e25844a4854d01561fbc3f887a3139a1f8c4e9828b096e131c184892e81570a0c72986cf005625844658acb064a0bf40c482550f9e22b412587eb0581022e729801f0d9e00ac4b088cb129238cc5348a8704d605fc0c480ed112a227c44d876314061fe441388770e2e15041d284b7082a19142a68883050a312c6798349154501060158991003e25844658e5312e20c14077804104e634941418aab1876273428487ef04a1010672980ef060a00ac4b088cb14d222bc44a89cd11d613742c282ae805700fc72980f70e261754015847f056a106420f8ba3008202ac681836b011603940ba84e909ae13b43808ac71541022e01f802b1ca603dc20c8713008202ac681836b06c21ae408f82b50291010601f802b08fe106420f86b91ca6010407284af056a248c045891901630c1468989df09ea1fbc3f8846b139a274c073809d954e0aaa045c02b0d7200fc23f82b512461b3c1828419083e394c07b804106a21134665836b0baa33ec4a78dab01162362020c3051ca6010415a89231222242c48c891b030e063446c8e3311de394c0c6803f060a061c015841908fe1ae420f804713be344c3f884f913a602745b38d25095e0342020c03f0baa00ac20c82b51ca603dc11d891b06d6248c48e83ef08f500ae01f8419008200ac07d850080d303bc0714041808200fc20c82b51172394c38980b1123201a41a881110b66074c0e181f5066e16f4211853b1b2901a67298419056a02c4034891880830ad401f802b0832010407d84cf1ca501067298041056a2464058c2c51245010601f8419090e0dc42ea804106a20e541c880b106a2121c2ea86cb0a7607d451f8d948083106415a803f090e0dc42ea802b0e26075448f84030e96320c117805707221a8435286a3008201540f781f903ea0d34347868d0bc2197c3178261036a141452b41d5856a247415a891b056a0fbc49140e389fa038a0e7cd19148608b20b6c745193103ee24484df18ee1aa437086e312ce11241a68d9c81a305341f140818d5a1574283402b807e394c07b8713010203ec06885d5056a2e8c01587450e061c1448a85c91a060d841b581499232246c48e891f060a16946648d1e828f18e418d411f8e8a28d207dcc5d007e17540408e5301ee1c4c18e8419090e034420f8ba31a060ad43a6836b01f60d440728175029226bc17b40fb81020ad448c8e53031a246c488890b060a38cc689818709f2016404e8d2481a3394c04084d881671fbc3f889cd13a62a9c59240b183ea35f204bc40300ae05aa040c03f0912394c07b831d083202043a384df056a025c48f8403024a320c51880570d4605ac0a38a18812f106401f80810e8e22e415a891d058e246c26f84891ca603dc31c85a50156245c18284cd11d6349443c831b11b5020620c803f09120ad40348081123e100c0928dfa8103106415a806912461b3c45b803f1ca61c4c18e8661060a020448e8dab0a9e22b469282f30fc20a0c4a78b9881030d4424485b311f604440e981c305ee0cdc211850480d3248c01f84891ca601a448f84030b9e1d2c0928cfb072e245c0fc868f0d1a0c142f68631157623ac44a40699246) (q (ReplayFast.packedGroup 6 0x182434989b7019e017421b80250455003614682f904be0944168821f160e06ac10b800d05a61e54257823b0122023c08a816511ca238c5ca88e883570a3412f825105a22b6c12481ab03470fcc474401d837a093c137827104d2007c18182550472225444f889b105e1dbc413801d082603bc5b08459086204140678374803b094400e825f051a0be40d182d0847301a411c81d38c121bea0d1c201043e0be444f889b113a1dbc3e5882710a62ff41988d070a6a1d8c3c084f507da212c288839d16aa1b4c20a80cf19e63304625819d15b6074c44181a3046507ae17c810f003a030c3b1806903d5097e16e81d5856a23a20e9c5ed038e263c4c98b230d11071e39b86bd03a9007644e828d05f2094408781d301861d8c169884b0212143c0a48141003906ae58d8dcb0e5d069e0d382ac826b06ec2b6401d960e0a3417c825103a60b44061810f1136209c44f801d026a033c1a34135912a0a3417c825103a60b4c08480bb05a20804087876310da1e04061889b104e202444f87cb0ede087c09a8755033a2b6c12481b704660ef41e18431193a1a5c0d581df054e16b43c4810506fe27a200ec2010f961dbc00e80c5019e33040e34255860606f4127826f04e2007c25e84b7098e08e444a889f113620bc3b787cb04762e445fe8d70847712f4128828d05f2043c0e9823b05a6042405d42518dd62c1a11dc7630f02131c25b84bd051a0be40e980c305a220640a086d104760076100821f0202041c01c8233036e007455c819d15b62c1c124c2a1107a1e7c58d87410e5d08ee067842d19e604d42a9878a847307bc0c081f3856a232a0f7c2b51291075615a8970818725044a6893d018625120e9c2bd05ba00ac47688e7018623920e3c233038706dc15041bd85f204740de87f10386093c19541bd8992033400f89bf14c62d840de41c380ce04720dec4c90f4e274c09c89ed02121b34470890511fe23f46d18a9080cf13240668067036b0cac3f889bf13a62cac4f64067830e00ec26480cd036a227c44d876f0f56209c083813d0872026c00c83c300cd06d60c3803b099203344f686fb165620b43b787ab020e04f404d8019078e019a0c3c4a10d2632220beca63109e341a0bac93d02e31d0454841498da612dc196414781fa0efc5124135850a312c46e8949129a24f409a8944821f232c46788c51b42043c46041358e7e043a08ec2b5038104464e98069137e1bdc37d8b5906621b441e0875c821f1bac54840c38e862a42040c4c719d901a636981bc80c7242c512403f8e921b94385870d1b4a204401f404183920a8201fc60f101900ae49582dd11c5007e00f803f0056018c4c18041023a007c01f802b00c6260c1a8804101ca25c4149811112f1018e0158e53060a010400f808109be25e44908713063a0524274893512c6018c48186170e161d3c4ef87ef0fc6185c13e81c9047e0d9c1008d2505062aca031c01f007e00ac72983050082020426f897900d225c423a842b1ade13b45e386f111f212bc0a48c050fde1fc44e68a030f4e216c0ba898900c604f409d80c50212113419e83531242153461b82a1036e310406180e7021e15aa031c02b007e007c2158e53060a010426f897900d225c423a86f111f230143f789cd140605d44c489611196252402f806100c603ec34a888481f70aa415581e103be2ae2040c02b1242010400f8149005600fc7298305010225e4034897108ea32cc1a689350e1e17b4215833d062623a460287ef0fe22734501885b02ea26242a6856701f61b6c2c083d881f700ac01f801f0856394c182808112f201a44b88475063a1c4c020814901f6240c18988e9180a1fbc4e68a0302ea26242a687f110b61e9c4668d6f0a0e0674659834d126a1c3c386874f1a7e12542f6844b018a0cf40c68961119625242b685670376043c07480eb0ec21d6c3ac87a1022604e409a84c3044e206420e863f13e5043e15582af0d2a1602040c02b124201040a4801f007e00ac08782ef13161c3c24183051ca610ac46680811206185c3158a61084233dc28388e903060c943f789cd1406051c4b881750a2626245d785a50d2a19a20a3c9cd01de23ac55586391a4a2d1c4c440818082052400f803f00560bbc4c58483060a394c21588cd04e22b2c3f787f5139a280c3d78147131202040ba845301de23ac0b882af0c6223a40ed88490d4633da0bac9711ade38320a3c5a5028d05c67298183005609c456587f10f921fbc50189cd060a25844a480ef165e23ac59282af0c6a18f431c82851562078c28187b50f7e0e7c40541498056248401583051ca6007c2158041007e0b7c69286db050605244b184df0dfe1c1c4bc84a313be25c46b787ef08ea27343f18a0315562acc38b871901ce080431884f502e217aa0a4c02b00820b7c69282830db60c14729801f0856233401f814912f2128c4ef89711ade1fbc23a844b0a0e27343f18a03053e0a6c55583d915661c6407381db040213d40da81718d4211aa0a4c03f003e120c015804105be349414186db05da23a41828e53085623345e987ef139a1f8c5018aab07b22c94559871901ce076c4b88d6f040213d450a850716a611ac14f865c823f36ec4b1411d89ae258c6a08ac68223120c071899b084235046b540fb81f63182087c48309be03ee354880f1269022e37282df0e1d) (ReplayFast.packedGroup 6 0x245c4b7892b05be369438589550c1e0166269882080571b7c37589308003007c01580011249010e37386e9131625c4474804314c1015e4908a97116e05c4398872f028e245c27a864d0c9624741b88ba700b2236406684c9191a0d8c487848900ad01664908171122e22dc0a3842b025a13940c9805880c716dc56e40599886243c10d883110b601642f6861b1602246a02cc9210e821cbc45b8a970c962e9c46c84e501ee01b2015c2fb000200ac18183011242349437582f900b21b4c3688063123e1b4c3688911116a242c48c818d097a2e7429a8857109e1fe44e980810281018e00f8b1b0e7e1cc4397864f09ea22dc48888b5121624640c684bd1a121da4427891713a62d6429086fb011e0f045bb405980c600040158301003e248458d8d250dd60be44888919031a12f450686f709ea227c44e8d830e6e1fe44298d19198a14d4582826911de019c1f6890f11b201642ea814d18c620dc0378055039608f40ff82110d9207a42ca839682bb16342c4837906c9018e00f80010056248458d8d250dd60be4031891e80ff10040be40639242246439f818d097a2af4506402b800205d40158d250dd601fc36986d100020be4180830300c5050636986d10281018e4908911116a242c0b88741122e1cc407784f5156a052441c808117f61fe4405806280ff00ac692800105f20c04181807f0e82248203fc6eb15221cc427a814919be020403486f5122e2e4441c87f9122222d4485880b118e018e076832a80573494375801f00fe1a5436886d300c62c6c015818680c70004490402b8e86000417c872f152e192c031874305f21cc427a8a9100020c0418188b702ba00aa031c3b5174d00ae0158b9110721f84542891100c500ae4a9802a82fb09e44ed407f82fa01fc0c3c001123d05f600081758d6a248203fc2f91a4a1bac00080f7085605d44f686f70dea12bc2f688b700db1d0c397864b0e62146c54b814704f201b446185d114c101b63a187310a36051c13c806d11861744474406d87fe1d0c397864f0e62146c548814704f20644461806d119201fc2e8848e82eb0be43a18a910e6213d40a4415d8122051a0a4c895105e2e4448b40438e861464399815d0c9a010c0a44161904a2d820aec3ff09ca1ccc2a2864f032105660c884e513a1052628c869f0d522a3c6c741478e861cc4397851b19c105065128bfb102900060008dce80ff09e45b4407d84d22da203dc6d50416081c679814680030be400083e112c205044ab818d00f6237c066817c80f725840a08957003e2c6c4b286eb117a0e8c1d0839b00fe01f403d828d05ba318c168814911662e0c06c8bf6829306345fa884f13a612f44b0801f163622f41f0817d0df6031430382a112b606b40ec8bf68283007c58d89650dd60f841ef842b02e21d044a9814111be03342648c8c82831bac397828d05ba008445e828d05ba361c63182d305a2045413085e9011e06445c1806b184a0fd43f6410f895628a207cc28d05ba0b4c08a82d11b0e04b44bc88cd0356085c10c80130322023c2728ddc81b30364254406581b20764150402b927a2304512400d898e074a000c00d0306000408e40218dd6361c631872f05a210a456d81b30d650076118822d00420192000c2f9001a0c7c180800101de114c00f818304a206240bf828d04be07bc16982d10212080400e86090bee03e4034802a81f303bc2098453060206340c48895113e226c4e6882f0ede209c5c88de904761d5c07686d3096e033c6798c4b034e220a00ec1ef031205fc00e80691a361bec263802b83e6289200ec895113e273441787cb1bd208c4116864101da008400e8c4b10cd000600f818304a206340c4817f021e1904076810f0ec61e14422850f02821804146802b02ea0b4c16881090402056400080691a3602044054001850a00043008895113e226c4e687cb104e08c41168cc1033e131c1e182ad01f210e20a0c10f043e0a3412f825103de2c1c16982d103560424100819d02b2050403481491139056600e80691a36088c37d401d912a227c05d87cb0eb208c4010822c801b003400e803b81de061a00ec00d099203340de82bd02b2298c0be81870fe2058401d832b04de007411c4159801a132406681b5037a09bc00684c9057a0be400f810f003a08e40ae8186803b093c26480cd113e1eac09c813d02b208a43c0879d032a20aa006c1bd003a0cac3f787f1105e274c0348d1b038600343008a8d0dea1b340f5823b803e0c0c5c880ef0a1a2d5c420832f101507ae00f81ea82eb25244a08175129907ae19587f10f920be401587f30f2a0c0418181ea845725e44b886bd16f500ae15e82dd005623b4472817111d107ae14682d1040208c41168039036e26e408341c3898e182450940c39b3e00965488970801b06f400e832b0fe2274c68d80690fee214c4df87c90fde20bc14682f904be003401284bd151a298c19886f716b218243038141018a033c36688130efa0b443ba82010696358403281c3045500964e98069003e0c0c5c880ef0a1a2d5c4208845065e202c2638110801b007419587f113a601a43fb8853003e0c0c00684bd1a0e0444598400d86060c0400f825f037a007419587f113a6346c03489bf0f921fcc3f7821f051a0be4128810f160e030c16982d10212080405d81ab033a003450986f703d6))) (q (ReplayFast.packedGroup 6 0x10ac46688e914c2067c37a85ed034e262c6d78ae500ca00fc48141a782fa0ffc056868a833f139444f81570ff20f3c21d832482df01ec06cc00d00020a0c37386e90d561a9c36a842b11d2010c530866115ca139448180d900e2055c37a85ed1b5e00fe0eb803f15da07ec4a54157912a227c3f187f905862bc4192407b801a01ec01241439a46192c1338319032205bc0be8a61019310946ad407b857a0c744b886bd0a321cb4133831902a605bc0b988e9119a064435e85190e5a232c4a4896105061b5415e8001019206240ab8269028617b42f086f5112a226c3f1882705860b04100824b0f021e74723807b1206067c32c81c9043a30e461b883b03ca22c20cfc8cb12c219843e7415785061b541918ae30fde1fc44e687e313a60b0403486f70bb6131c5128157032b094c15741438d7a146439688e9119625244b086d50002034c37b8187095e262c4378d590c9605f41b789c514c1034e13488e9119625244b086d5112a226c3f1882705860b04100824b0f021e74723807b1206090c11f806f038a30dc0698b3481931b5400083250fde1fc43f987e313a61e5403486f50dee0f1461f815701920402006cd7f001a349200ec3d50a8900360068143132200744b089790223000400f8110803b23a429383150002007c46689611292232c6cf8a4b0322024403982710c020c8c3f787f1139a1f244e980690102337c37a88190d2a1df415582a9003a03ac65c41938e5a192c004817d89ca257a0a1c315062e26444668a4b12c2000400f814312f204460c684bd18620c9434a86d30fde1fc43fb89cd0222214c15588451a1203ac288414392e21af447488cd0a32064439686310286262c03982710c020c8c3f887f513a61ebc37d835b0ce901ce474828d120616e403982a0828706444e884d502b2192c23e400d91d20a34169811518c60b440068b8301b220ea006c001003e050c0068325064606340be4187810201a45fd417d920609c46cf400d8002007c3f787f10fee27343e489d310a626444b08949120600340348d1b10162064420877d02fa12f46848aa70a220554155417d919a08041158d9f04c209c4300808f012200720a1c001028606340be897083030034034818082fb2a444bc4143864a1fdc429899112e21af4548873112f213d468341419322298c4bc4001803e000449282b5028104e60c180cd02710506000801f1325008665f804f0041012e025897881371694513406d8cee14cc3188a5280b30fec55f87150a6900fe0eb8a3c804322fc28840138c3e13bc5364001802601b40008175004100e604d89e88043004c03680011242004c036800105f20bec4838021123203bc00f8aff0e721cc427a8afd019a23641728a7f09b60162010c0ef003e2bfc39e873109ea2e4441c876f0f82218a00acda50e161784530401185da2f4438585e11b790006000801f15fe0be407780110e721cf44bc82fb06020c0c692828d1aa20b7c1688109040200544748dd91b0e008410c879f13550086474818d12c236f4530808b076a10142f68903198a09c43f88b3d0f9200e41184015831a03343e086c500fd004600f8aff05f2004435286b505f6349416f82d11b4a1c3438584a50bca2982008c01f15fe0be4398872f056a0042004c3b30011004617c82fb1a4a0a346a889d90956354416f82d1021e36942f480108003007c57f82f9085603bc00086a50d6a262c17d873b1a4a0b7c4ec82ef1c8a2552000c2f908a6007c57f8001007e00545e38021131625dc49b88e70e62033427a8afc8043007c57f841305f21cec39884f5190a03340ea401595fe0be421582ed023a262c49b82fb17a21c2c69284db002a0a34010411d85da1cec4aa870b09b60ad469f403f85f2007c57f84130e7a1cc404684f5007e060c0668c84807f239c17d8d2505be00fa046c2ed1b2501b6000808d1245004e17d801280cf1cf46c9402b8ca22e4a004c0110011004e00980010056245c033890700da2482050c51d114501b617c800112462a4c48c86bd0e721cc427a851d00b20b9446d88d91b12331202cc7391b4e1c2c5ba8ba680273494146800100560be4009897305be0b444b8873911e2369c38685e9094a2082009c059051a000401582f90d7a050416f806d0e72004c0c689788027019c0a082f9000200ac35e828d05be01b439c805901ee0be46a880c1021225e44b083010606004c06684bf00fe1ea43d38795104e1fc4427810708721ecc050401392c20a3416f82d104023544474811d1b0e109c08a8cc504e203143cf81430fe21fcc10c801316761f243ca83b5046200e408341418002023615a899080b3000401582f9011a0a344b9873d05be3694385870d05a2179402c408d800200ac17c817115221cf44c8407f897e04e2036c2d10e621cbc6d2870d0a3a17a40be406785f20004033802b003e10ac036898d123e25bc49682df051a1af4168898b126e23c46d38d830e1a17a44c3851d011901b617c80010056050435e806d0e7e1cc4397851d0a42193c32582b50e7e248c45b8ba7011e187c03f417d8026261a0a0c02b12e6245c495873b05be0a344aa8da50e161294307882080db0be4000806700563494490800105f210ac146806d13221cec16f8bdb13b23902036c06d1321023604684f080db1cec16f8da480cf00ac69d8a9112e6) (q (ReplayFast.packedGroup 6 0xa0c5308b25092a03644b886bd084a12b4060838d153a262418482a90b4a270c51340598bda260c21588651316232c4a4896112f2000407b821f00b226242e0808d0c5a178c49f836109ba17845c98970811b0f341e98399091a0e4a02cc271031a38f400f8aff0b4a023402c831b175614bc31980a080ab012402a81f5103a041a046c4b10a9a16942178a2680570bb40c68e3d10ca27344a48961000212bc6de80b9175614bc2eb808d038234941418b2512e202ec4c4855b0b8200aa05dc0010a9a169407d89a3019e1d5a046c5d710ca2734465894912c2000404680a1131224fc1b0836b09ba25c2050c5fd0a9a16945db89a3037606e43ac89b709f61d9a046c5fd1292258400085a30b8207dc18d89890c762edc3ab81bb018a03ec14082a08007063400f8aff160a0fdc2d58a55095e2cec00140318002003400f8aff023a1ce44c5818d064a1fdc4298e3d0fea1ebc3f987950fde20bc4e688cb1292258446682ed03a200c44a885cd011a1c046a08627120609c406c80bb12e21af405040bb81de2cbc59281011a4a0a04062800b1355028624a87e301ee109405084ad1a4a0424060811b050602ec15f8471148a082c1038389136e15e400b8c1681b313d428e8ca312e10236387866f0aed00c60e8818d05da007c57f800108560c741b98b0507ee32fc25784f50e1e2fac2f6890304e20c9c33a85a30b5218c466689890f3e1aec2aa8a7305421cdc4a5865700620a340a8807982d20c62008c00d056a007c57f82ed0e1617b45e884db095e000408e89791292232c03c8011131635040c6890313060c9413887ef0fea1fdc4e6882f0f5e214c29784f50e5a1af435d8971131203c427b809a8087007c006873d011a0752006c00d0086248a038c743170d01163a184030a32151a021c00d1242010c039807b008901a639f89430b6e19342cd859908c22e82022c31d008a018e293800101ee22dc48888b51216243c48f8ca5122e03bc031817f064a336c3f787f1009a27344e98b2519be020403480d880c7007c031818900e21fbc3f8882f13a62e4466f808100d21d74422850c80e3000400f883306461d8c0c3884b02921434369807080c703bc000832519b61fbc3f887f5009e01344e684dd13a61ebc3ea82af06f20ddc0c38bf30f0101163a081250ba21934031804505aa167c4d986a703ce292c069cd210631010e021807300f712242ea8d168087010c039836f01ee1d0462d80fd0002244445a890b121e247448f891719fa0c94191883102fe274c0c34043808601ce48c805780e6034a021c0f70e7e0dbc62d8001003e149c39f8b1b11b222dc487891d122e33f4021883919161f842e886eb164a015c14083151496064403d872b136503f63f7882f121e247467e891681db013c02680fa81b30a1c14289b681a7000408883dd07c2314a064cb9f070501963bb8b0480871b54209845301de0a0c1558c3b0f1a1f643ef83e106661f944df87cd05820b0c6f48064807f09c430083230fde1fc44e689d3004b34bc592400d856a00344c88001003e25844a488cb11d20b741748d2512061b541418c31004a104c61d8b250fb21f944df82c10586082c103849b02b600fa012c0011a4a1b546188979003e2b946cf898b050623a4466831d12e21af428c802500861aa437486e70e4e2984272817d034e2e140c8861b12a2098c4c1846d13120dbc11284710fb22702021c519119a050a012c0010daa30c44bc801f1b3e010c012407b832613544e8400d801a2642032c49b02b6177c0d4803f8a1a21046798bf0801b0034209800112c22524465803f0daa0a0c592878d0fb227343f289d30fde0b0403486f7064a0c8c17e824b0bbe131c0c48a24807f01cc4bc88cb12922584000801f1a4a019401f8b911b3e1d0c03d80c90d2a2c943ec89cd13a61fbc192832302fe061a064c0710de901ee30082031b5d01c60398001113e01c43fc856480e700040c68c31064a1a54596403f851a23a4465894912c223340008065172213d401f831514960644039807b0d2a2c943ec89cd13a61fbc192832302fe060203dc09109ea149c465894912c201c437a86f70c0212bc4e8898a80e303bc000801f112a227c4e687f9164a0abc1928323050a05fc12680ed0ec633cc42580fd0a1900fe37582d305a2361c08a803e80cb232c4a48961000220e441887f913a60c94191817b02fe0604039403f919a1cc439986bb0bd20984530865902b2023a006c9910002003436a8c31007e007c4b08949119623a44b889791b3e0a0c28c874315ca240c032807b0fc60b0c1608109040201c438f8723019229842eb80d30fe2274c37a85ed19a236ba069c2011206232c4b08325064620cc13480ed0f7e07241068c39047a067415c4071801a0a0c00086d5007e25844a488cb003e30c46cf807b0fc60b0c08488e912f21d0c572890300ca25c428c86bd01b21cdc064807114c101ee00087ef112a0c8c17e818680e32b9448188e9119a1b542f085e90bce01c437a8daf03ae30e411f82450af601bc19a8c37121901c614186d50002225444f89cd0fc61fe4155830905860c8c2b280e70212034a032c6d509ca01c40ab86f50bda36bc0eb8aed162209a4100832316520b0201fc991001a000436a8c3112f2003403d86a70d561ba4373816f0e4e1ca400082830daa) (ReplayFast.packedGroup 6 0x2444487891d123212fc00a802b1236153457b85a7104620b441488650ff21dbc3d589c706421f04083813d160234ac075804f04521f3a015cc6f09e2186453883cb097615f200ac51d084a00ac2388bc101ce005201dc0231232015c491402380161d04001801900f6008c5bf836d122e007c58d800101de00ec3e08c730f22076c4d2402381ee002c00c807b008a008c3a0800306de316c48b8183000203f401d8321123e172c144827111dd00be00f8aff019a03bc3e0802f0f2602046454045803e008c57f800b0e822c6c001842b063a320c02280a1056a014430c85c3137a37fa028c917007703bc487887d123500be000828301de1f5a011c0190046248c005807b00c5008e07b800b00321d04001812518b6248c01d891680330ad4005401189920c9400881370fe1002e0058003019a060c000801f064a1fc43f987f70f4e26fc3ca88530032262c03c873d12f21f040838a05097e31f40c5807f02be04f4582843909361444011805080331cec3a18140802b20943e0400b800600540588979097e03340c18001003e02b4229800b131602e419287f10fe61fdc3d3879510a601fc09e87c1020e2c1429781550032126c02885108017000c00a80b1015a007c57f88cd025a10ac18e80bb0016193469088f309e209e45bc400b800600544bc84bf1292258406681830002262400583210fde1fc43f989cd0f4e26fc3ca813d020e006404980fb0d362f02005c003002a02c405686bd1312036461380ab14c2109400f8aff0e5a193c318873112f212fc4a48961119603340c18001063a09a40058d25063205cc238804308d60d841b7838b0d1e17b431086191206260c135826f0a9a00bc3ec87dd0f4e1eb408681df0b1900be14180cd055203ec0ef81bb0692043464e87a8801709a40018015016202b435e80d9184e02ac5308425003e2bfc396864f0e620c7409680bb119a03dc0cb8a4b062e033c31087070cfe19ec00580f308e211ac1b7838f00fa01dc003802f1c6d033e00180150162007c57f830b0e1502ae4c480d9063a000c09680150162007c57f80ad017625e425f894912c203340c180011b4a187c1e580ab06421fbc3f887f3139a1e9c3ca813d1242041c00c809305be033a055c6bd003e02c457f872d0c9e1cc418e80f708560c2c18c81730156124c23440d98006005427a8979097e060c508818300020c92067cd25050603ea05dc6bd0e1a29b469f88f3084a147432784ad0e620b240938121063102c64bc80cd000205043f88c04808711c41c6836e802b000c0218079002a02b600f8aff019a0004490897101de1f5c3e082830f263494040c9bf05be353c5b04015803e000c021807915fe2a4c35e85191b82099c18e80811a4a003418c84af09c6134c0a98a61002a194403c8989050625244b080cd0306000449082eb120609c419087ef0fe21fcc4e687a7137e1e54154813d0872041c0f08093004603b44f44081803e2bfc056830b002901e60c1800112c225244c884c9064a00443f787f10d2a1b4436986d5139a1e9c4e982ab0272020407580e9187a044a006c00d14d9011654985190d7a37041338c271ab202840588079063201140b9836f08e21ac421280088163028435e8519184e2a4c229831708fa02b62698425095a0b2438640a18c3e0f5a021c5270006000400f80f71316010c57f804b014224844b882df01de349414187d681431af428c8d59184e0fa42698071011b0dbc018406798ae1632021c9910006060c00080431a4a1b54008401d87fe19342dd8d910e661a14056801c8087000c021803b12e1010e37584c9131625244b088cd119603340c1800108a62a446918d59062e292c318898904f202440338c89086603ac411882d139a21943fc876f0f560c84083813d00861f3c00c81e101f6269c0ae8c4b0ffd010e26480cd0866208c4e68091129225840218aad0d2a018603080fa80cf146435e800108221a6c01587d706de039c0588a44808717b43038711118500ae00084110d3611c407387d6802310f4192400d8d7a2a4c28c800d02d237041338318801b1af4549851910de26ec6e085450cfe00aa001c00d0006004439c89208023000c0088919031a242c45a88d9003e003457f800112422c6c02183250fde1fd43fb89cd0f5e214c71e8067095e13bc26d80b9160a14bc5d3890f09ea175c727872d122e19440778ce5123a07841574067831a1c345368a7f1c2617b44838271165e245c727890f07ee19d43188b128087003400188d9123e004c0088919003e2bfc18e8b1b17520b94483804309b61c1c54a864b184e1cbc0bb89bb0632148c12d816d00b3102c34540438506007c58d891f031a2bfc00080f714da183c5d380430c9a19ec53e8cc30062015658c8916808723cc396891709ea30ea018c4250a3a142a008c003001a236440884e714da007c0338e1315fe004433082711242241c14188b70002007c18e80f71636329403d891718762cbc27a817b0e6215144dd802b879a1032008c4e714da22dc48f80130c1e2e9c28a801102ea3702008c64f0cfe06442a2400383aa00040218011001a1ce44bc818d064a1fdc42987f50f5e1fcc40487950fe2216c4df87ef105e273400f8aff023a262c465894905da03dc018898300062544015870f0bda015402c81c11206349420286170392)))) (q (q (ReplayFast.packedGroup 6 0x2c6c18e805d12320634049891701de2c9459787df04d209c4575891f020204142e88a350026183c0628049152a2b5c210835d008a00140038035052e07fc63f82650ac20c64537409388ee107c727895880bb1ce436f80f7090a01ec6aa879b12b2243c48b891d082203bc592836314b1015e36f87390e12158c39c8713181a172c1388a7d10fe11dc48c8a99122d014600083f10075011e2f68c6880770094481803b124100f636f8d38807700ec4bc818d000225a409686f111f21b7c5e880dd05da1cec387898b0bda331413887f10fea1f243d780571a4a373c59789711ade0c4c227847512a20c9c52a85a313062a0c6a08571186e308201dc001025a1bc447c86df0e7a2f44490402580ba0ad4477805100ba0ad4491818d01260c943f787f1139a274c03b803b007a246c48b8607004900f623b87131636107c02387f113a6346c3f789cd007a216c488890b12360364303891f0df61bd425784c10966000c3488cb307c62064074833d033a04d43b0403b831a0c943f889d30e262c6c01f8477083e00ec0238d250daa1bd437b85ed095e07c41f1403f813e245c01f891e813f063419287ef0e262c6c39f8a3506da2d4404dc917121e027c48e403b831a0c943f889d30fde27343898b1b01ee11dc20f8047014612bc55382ab01ce00ec522409385f6349403b80b1019e0c0c3898b1b01ee11dc20f804701b2028448f80ad13021fbc3fa8271095e12cc4e687af15be3474049869519960dac542891d1216026c48d40d98e262c6c39f8d6681630bec69285cb0162033e48b801b81de0bec69286eb05f21c4c58d801b0142247c05687ef0fe21fd43008271105e274c3d786f50d26115c27a8529171d006e07782fb1a4a1bac181830105f21c4c58d818d0e7e28d46c1872f09ea19341af801b1a362444485890f123a0d8c19f845b107220bc3fc884d077207f200dc18d112a227c44e882f0ff21dbc429845b1a3204040828bf50a6609bc00d837713d102c63898b1b01ee11dc20f8cc7008e1cfc05184af015b028448f8cd70fe1028e07280928143331448f405d80a2240c4c8805d1241024e35e841f08960f8c665845106dd01760008969031a149c07b80a11a4a0bec36a83250fe2274c02e8a671305017617d8283031a0c943f789cd164a25c435e86d50fc60b0c08482c1040a081c10580011ade1fc44e987f512d225244b088cb0126262c30082710df612bc26084b306120aac0728b9d1026289407489510eb2013c02e80a28127074406e88cd0b8e2d6c5418093186e1acc2ac833b1382249a050c0dd025a0c7437582dd051a09b462081d103460464493898305f2059c3038325095e3362028c051014202b469280b1019b0ad447740b198ba000415a8ae500c502b615a8923056a23bc15a86eb123205ec00080ad00ee13845ca8917007e018a056c7410e262c6c00082f9063e05c43978631122a121443f807b0f36245c48e80ef0b9617444c0891f121e16a46b68df6814325e44c889030142349414182fb0002014c15586d50fb227343f289d30fde278a050c00112f225a4270805102f60c7407b80a1057502ae2398c4881430b7412b40938d4e1aa43748577111a2982040c6d505060bec2d185bb0b8e26244c1854d0c0e0aac3ec89cd0fca216c3f782c10ad208841904055919a1cbc54b81470c9609fc6dc88c280a3014469280730102246403b8713163603dc3a0848500f621fc2e58dc313e20bec14180548103014469282b500e700044b4897905f60a0c27083250fde24844e680dd164a25c46b7847308950146028807300f30ad403b89190e262c6c07b874110fe121403d85bf0b96370c4f8807911dd01fe17c8d830e5e01f627a86310b0d01e6138832b0fe2274c3f7882f1246243c48e891b122e0d8c6b98b1e80ef000448a407380a201a615a80658002018e48a8919123e12142e88d1680a30004481899112d21bac02882710c020cac3f887c91242015e16e828d04da06dc620822d0232293a029c96901ce03bc4b88d6f08e6291a028c00112d22484389897909c2233437582dd01ba09b407c8c411496046401140458a3e045a017ca2503ba26da015c02f00561cba017c06f16d60872015c06f043a098411e4023829e029c0a54011839230dc14c806f002200dc0fc8247043a1c04044819902a100660a688b718c60b446c382d3106e084410a8ba7022a01bc047827b08120f341e98517027e004200ac4250a3a11aa008c053039600da000c0110002007c49240118002007c583400b811e292c6a240038fde1fc44e689d305561a5458f40018046000c06681830002002c00c8919064a1fcc3ca8c7d122d002e0088023003e002c58d80030306000400c807312462bfc39c8e4f002a246425f891f064a1fdc4298b05121d005639c85b7128601a432681ed11e615d46c886af0ab60022008c0230006014401580010006060c0668023002a0144008801f00162c6c215802f097e01140c1897318fa272c192402f803e25ac4bd897d005d014600c80150046002c00180cd0306000400889230e72393c48c890f097e060c0008065123d011639c8d5d007713d45088324802b005400c8023000600ae48c84bf019a246448b816118f9005600f800b0e7e326415a803b15fe17441b780230cc22c6c00180cd030604b4000842b116a) (q (ReplayFast.packedGroup 6 0x340a28970800f248436f800112d2262c39d805911d2006c2938961063a03dc01f82df009601546928971000e0dcc01c40599b0a360201cc0ef0306051417d828304d60aac3ef8aeb18fa0414065803909fe042c3c140078e761b7c00384e909ae258c69f8ac50c96374a003c7090752001a02ac1d1007a2d6c4b1404b8e76233436f86bd0176135c4b18d3f0c96309c343852104f100fe293873b11d2060c00089691292232c36f831d01ee168c2e385bb0ba6260c4c489510a9a00fc4b8849101de34341b181e1070a012c3518007095e135c4b18d3f0bae192c38582df1a4a051417d826909ba1a2c402884d07da14b41bf834119c9012e4b880ef06c60e1468681df03c2149c39d800112d225244b088cb0dbe01fc26e879118fa031406580c7194e1d6469f876714da054c4b18523184d00fe39d88cd0dbe1af405d84e909ae258c69f864b184e1c2c397852105be26ec13c8058803700044bc804b00a6006c1858d248037060c17d8283143d002e002800b003600fc0128c5d098a03343008d78807f00940c180788037002c62e800b019a002c034803f135a063415a807701b211dc48b80ef0036004c303891a807f26b4389873f056a373403b8477122e006c01f4027800a009615a88d88017001448188e9132200944c1802700162482013c607030625244b088cb000209c4572832b14261fc426284cb09721f244e989791a66014c40c80030f8a0c04181876300be08d411881b9041d002e4c880251306240c303800511d2262c00584c50df6227c44e87f910a6301417c82fb1a4a1bac01389890d76193439b84f513c9009e0028903132200944c1800b11d2181c26286fb113e1fe460282fb1a4a060c509826b04de232c4b08c6b0eda206c17c8767113a214c44d885d0f561dbc134898b1292000407b857f0a9a0154013806701de31f408280cb0071019e4a8828d0dd6262c4b489711ade1af423a86b300ce01c40e3846b0c9603042b081b305b101c627a87210a620fb41fe8689076a178c31740678d7a262c398872f09ea147432585311c6a2982013c54d0c0e131437d889b10ba227c3b78183142609ac13785a71116009c44b856703720dec55c810480ab252446585a30ba6159c2b48951068a06e41138759018e04f2005c98b11d200044b488cd0e260c7407b89791b3e002c02a89890c9a26cc00e805d06da100c2418aaf02d6023c1dd86e71a41017632686bb05aa2b742cd8a4b0d4e0994069401d8c9a1aec466851911e6309c00e8a6080ab23a400587131b3e25e44c5800112d20c7407b857f00aa2544201848300ae0dc404b822f09a207e439a40578d7a14640388c27077501562a6857f000225e4029860703060dcc2d3836f004e011402a82fb1afe00ea02ac5a71a1a076c1b184dd0f221fbc42c81050642222c0248b5e801700044bc80531316060c04085bb0ba634944c4895106de01142d18d0d03be07841b186eb0a9a009c01d828d000225e402987131b3e262c4b48607030625244b088cb09ba1e443d287ef10b2225408081050642222c2b380c5018e013c0db8227067a0a843aa88710f02054c02a84f502b604ec00584af0d46113a005c6eb0b462334005840700a20b2445d8c270e5a0eec530867b13a2029c1ed405586c6116c2c388390c8e058c36881310df10146397807d0e6101164b489711ade11cc696403b800225e402987131b3e060c4a4896111960be4180830301860d8c68682a303be00ec02781050f2220bc6558dc508b500ee3c28767108a1d64063841b0d3a3214369850c804b001418e80f7057600044b4890311d2060c4c8894912c22334465831d03a200942f686010bee18244c580450b8e2d6c58584c50afa01d42bb898906b236b441d86af092a02d406b881303fa0a843f787f10fe60bd44e689d30f2a21cc553892701ce040415680cb03be1d62012c903030600044b4894912c22334465802504e20cac3f889d30df613144bc805300260c0418182fb1a4a0a3401d895103060cac3f987950fe21f243f789cd167a040424e804d018e04cc3c08c4b0eaa219c11a403b89060262012c1d1030600044b489611316171c02284c50df6225444f889d0ff21dbc4298c05065631ac17c830105f609a469288970a5e13d402880250d7a1aec4b8898901de31f408280cb009207fc0ed803906fa3432012c28d16b600ec46680250e6e2b6c33e82d90afa0d644398dac80a30fb400089690b5e1a346c189890c621a8435e8a5b12e225440778363020a0df46554045800225a40e8898b0b8e2d6c01d871312f2367c01a403b8d4e257201ac00112d203444a881d10b8e2d6c1dd8053119a00ec4c480350d421a8c35e8a5f0af225c46d683630a2a12b408480451a4a0bec14186d5058602bc59240458a2a048c02289b314961cca022c2790c62193c33f808f0a8a02a40ff81db008a116434d869700ce0ab2022c839106a1f843d682ad0d32163201ac00112d2034401d898903a2171c5ad8055004a0be401a403b96a235641b6403592a2000402989690afe0dbc055897106c613743c887ef020a0c84024826903fe09940f44025851e01d42ac861b1a6e1aca009c3250fde1fc44e689d30bde1bd2003c49112b1001601d82b511de009401d873900a225d469286df0e720ad4276897500ae0a0c17d87090e26) (ReplayFast.packedGroup 6 0x36bc5714035800225a44c8898b01de233410f8035007626240238daf0092373c009404983921bac1468b3f168e3782023c1c9008616d42aa85970ca223ec56a8dad186e27d201dc0ef1292258446585a906c6343400381e103be1e443f78101020a0c9406580c7009e31d201ac8e9038201cc6924027863a03dc01382ba805715340284027800a09f4330800b12e203bc4c8800112d20c7407b81c9004e260c01a86a50d3e1aec69a898906e223a40c1802b12a200ec4bc803d1a4a0b6c59f80df01ae20ec4cb8b830bda0be4009403b84fa100c24180970c220eea015c1830a9a03bc4a489611196001410f83630b4e34340f081df008e0124181803b067e0e146a5802a8093060c07784dd0f221fbc08081050642031c02787d104e9011e1a2804d019100d64c88005004e260c0008969039209f4005897101de23340128183006a25e4262803d1a4a1bac16d828d167e03146f0810116921e4c02d8102806b0014000896904fa0094096831d01ee00d420184830c222db41dd8371012d00d6002800112d209f40128183039225c4466831d12a20db401a8047131219344d9805c808f03bc1b185a7000e34343c881db14a2041201ac005000225a413e80250306072433080ef1292232c10f85a30b76234c686836303c2077c00387910202041406280cb018e013c59f87591a4a1f4c13a8144804f00044b481c904fa18742e380270086297c01a81830049002e002831d01ee002c15d40438d4e1ba437386291b5a15ea005c6bd132200044b488cd01ee0724005898b008636bc0238183009225e4262803d0df6349444f86eb05b60a3459f87f91bc21d9460240498d7a000402985191b06004a023c21f03820094692826915c5010e000896903921af4466803f0306010c4bc804512a211d404c85cd0d5e296a022c4c5030600044b488cd1aae17b458288570ff23464602826905f63494375828d167e265c6f040438d7a114c000896900a6011428c8d8300860dbc2da85551b6e004a021c5cd01c6296a01fc1c912d223a40128d35186e07ec541400b839225a420f86bd119a09f40058979004a04b401e8d250dd60b6c1468b3f0d66037c06b8de1036206cc52b8b4716920b5c05280c1021e010c0ff403d85f62d044ea8c048057131444b86fb14260fe444a889f10ca1fe46958c6b0f9d009e13e81c9185a18742e3857d0d0e362c03a868f06a2193c0f489b1081500960e4821f11d207041748d350d5600ac61b401d8bf2355a005c45312d2011402b801d06dd001e077882f09ba116c27a8d82800b002c0038005004a00e415a802711de060c39c871316361b7c1388917007a121c01f8cc50fee243c42983f7160a32fc58984af09ea18c43848d83008d00f653e85d5007900fe2428918807b09c40c187390e262c6c36f8a7d0f36168c2e5890f123a246c2a6807f013632f201cc00107e1009e00080f7001a0fc2012c027000d003639c8e4f001900160058007000a009415a88ef056a00e403b8065123e1ce401f8a7d090e0db401e81830e262c6c36f891701de22d4488890b121e246c02587910f8e1fbc426885918fa041406280cb018e01240278055064209a41358059123a1934567859b0d0e3644346872d03b617b45d383ed09ea0abc24a8ad70a5a1f7c19e84c302621f343c1845b144a0de46144059818e032c077854d0b4e0d8c68681db03be07fc3b08759036e21dc3b384ff08b6161c41c864702c617d42ee812f046501564858911116a0be418083031b0629bc3c084f5123a1d540ef8b208097243c077836d139a20bc025809b055e19346ef404b85f2360c53784f51a1e247201fc5d1123d00f639c87131636172c53e891f1b361b7c3898619007a324c0d740398e7203dc7278077001b11dc53e85cb1b86118a003c00b000a240c4748007124200344bc8cc50fea1ebc3f987950fe21f243f7882f139a09c40c189610dbe00e44b880ef18fa2cbc0788b3d018a032c69282df051a0a840db81d1130617f452a81cf046a080402f82d113d20be40ca4039801a25e401c8cc50fea1ebc3f8885b000225a407b841f0d7a012c4c185fd14aa254423a8061131216942a68059007e0152030c4750d7a107c1b5846680ab33143f9879500a900fe0008969198a1fd43d78a5512a211d42fe841f0fe21e9c3f78865139a09c40c1894912c2232c07380eb141629ac1b089890b4a1534513858b157e12d401f404b800225a436f81d1009603941a8811e80971af40008969083e114c4bc8cc50fee214c3f987950fea060c4a4896111961c4c07b8951160a267c25784b5009603145a1835506b230dc35988910aaa0234530404b997e09c4083810117d2008402680e90a220c0442188410eb2202c0ee82090c6e096201cccc50fe61e541388183007225c463e8b2f018a349416f828d13dd00e62d18cc50fee214c3fa87af0fe61e543f8885b0fde27341388183000225a44a488cb083e1af401c89830bfa29544a885c108ea26242a6804b00aa01660628cd3089901560c181008097107c2d180e701d6010c51384f5096a14ba01fc2a7054a018409e40398d7a00044b4841f0b461b7c2e685b512a20dbc1fb8b05197e01b433c84af09ea0be42f684710116039c00dcc1b1a490036138800112d21b7c39e84df0e1a0c2c000896909be1cf436f831d1a4a))) (q (q (ReplayFast.packedGroup 6 0x161a00dc5d50b960072007c8b70dd60534170800f062e292c07a827b00d6006c11e81cb110e20da00dc2e1042a0b2c275802280130ad449180f7004e002200cc0030016001462e801900360be40018005043e1c4c00080f7056a0c5418b88b51222242c45b808f0122009c48b80ef00522464031874110fe0c442e588d91236060c009c5f9002500a6077818d15d204043c887930f2e273441784dd13a61ebc59289a101e20abc34a828509ee09343e78767118e1edc37981e30a52160c2c28670804f0ad445b831705f21c4c58d8477083e005c6528725123211ac07380f3017a347422684af07a2063c46c8c050fde1fc44e689d301390066001800b000a006400dcd250036008415a80259232245c17d8283031a2c62010c6d50e261d0443f84850f3617442ea85cb056a246c48f85f905f6026c44a86f480371c4c58d80f708ee005c06c874100360ad448c803d11b1006e20f84770036347425782b512320bec0c6832518b21fda00dc41f08ee1b5407b80dd01b6332c06a891f1232370c19b82fb031a06fc19287f10fe61fdc4e9879510a62c7c4b6891b1c52243a00cc0030016001410f86eb056a22d4488890b0012245c00788d90306005448c8c7d098a1e443c98795139a20bc3d389d30fe62144078813d0df63014195899d012a0c0446387ce802b1c4c58d874110fe121403d879b0b46172c487891d0056246a007c8b7029a0b84631801b001e0064434852b039601bc232814f059a2b0411e4009863a0ad423b80d9123e03dc45b8ca51232107c37587131636002468e844d07a2003c46c8a2109e6147447b84a718ca370c00a86af111e2b541a9801d9236007448740158d660b642c882110cb1003e45b814d05c2318c27583af042a072c03782cf047a119408a8df880130ad423b80d9123e03dc45b8ca51232107c37587131636332c6e1801b11b2065c00480e112ce00a40198a21001e0224041852107ca1cdc1cc8659121e23ec6058d56801f0384016841f12ce0094079808f002a09ec28b83cb09e50026375801b11b2107c23b87131636003c14a80bd017e0084359801505a608dc10a80091b16246c2b085f90b26066c6ab890e804b107c37582770422008407080f30396259c016801509e60f541204021852a068200dc14d05c2318c6b4401788ee393c3cd8cc706de172c2314011964a273c581400b8072000e490800b00061cec4c5873d12f200044b486df0de2001418e80f703920bac01a8011018a194c02086af05021a943588c370522005c00d8c050fde1fcc4e68809004a2c940108970804b349439e8979180a1fdc42987ef0fc6273418e80f7025a065c063818d0e76262c36f800112d225244b088cb095e135c4b187010256175c012820105820afc36e810b0552267c05c802e804b23342f5823f0e421c8c32a827b011e05e415540218dbe2fac387844b089e260c01f8475067a00c44a883610b5635d200dc96911d223e400d884702ca0664042827b04390046002800112d2000c36f81c9006a0bac005873d12f2063439d898b119a0c7407b83250fde1fc43f987f7139a1f8c3d387951012214c0128d2505062c944b88d6f0d7a004402186dd06120aa415580e7004200ec01f80410e1e30dc257813d00b6091c13d827703f2023c01b852108822d4a010c9710d7a25844658713002a009c23a8109020e254415f82530041010e36f82c3058204241008027007e1c3c12284af00b604f201fc62b1b7d00ee17580df01ae30dc41d86b315b2157c6e840278a3a2152008c6bd05d6072439d898b0e7a25e44b486df0de223a447c8313080a34d45f5870f08ea00444c1861712a20cf453085ab07ee0dfc1b08030804b0bac0e486df043e03dc329826d03820a3406f80d7075631f441d896312e22d1c10986bd05ae04a40608015006211d41b740039322002c0008969000a1c4c01280030d561b343758d2505f60c9449087f1039234d44e9804311d2260c58f803d1b3d0096000896902f6060c0c688e912f21384490801b839211ba001c00b000a0c7407b8025057626440008969063a072419287ef0fe21fcc4e687e30f4e274c3ca800312f21d4413e802700362bec4b8401b8d7a107c00d4027800225a44a488cb043e031459f8d250daa0a0c16182c1016e080401388e9098a032c37d82a90bb606941298b9a8037072400d8d250daa0a0c1608201004e23a4262813d0df6016c2f68240804f0ba469a8e010479006e0e488cd043e070401381091275000e0008969064a1fcc3ca87ef139a0724389852700a6367c00d8971164a000c14189831a4a265422e401b919a03dc35e841f0a3211cc23580c10036009e16d828d167e1acc16b81b31bc100960008969000a0c7407b82bb039200d2005c005001600044b486df004a0bac49040259aee3602005c005063a03dc0058027057626444c5897101de00044b4894912c2232c0e480250d4a1a7c69a88e9030600d419287f10fe6274c3ca87db164a004c14382850bfe17c467789b70196040201ac2f905f6349416d8b3f17060c32012c00112d226440e4898b12e203bc4668025030600d401d83250006260c00983510b9a2d9201dc2f905f6349437582db051a2cfc5c18de0806b000401281830392262c4b8899112a20db40228034804b25a44c8821f0382009401f8d2504d2) (ReplayFast.packedGroup 3 0x34743a084af056a248c48c82fb0daa275a000c019018a000c0058005000203dc37582b51246002448b80ef001e23640c180cb000e0be40098919098a006a009c7130a4e1d0443f80630b96004c48d4007922e000c00a8919098a001c00dc0b31809001e26289170306000c3898b1b000a0c0400d8487121e0db400e891f0e7e174439882d509ea24742978363000e213200dc3030602060c07789110006001406c891f0036007448780230bf2246c0e68a64804713140c286fb07f6227c4f48d14803b006c2628183121622d46ab8b050bda17fc2fc85f110ae246c3fc81cd0aee2ef419587b30a962474333866d19ca)) (q (ReplayFast.packedGroup 2 0x1615880048003007c0008b1c800b248415b8909003e24940008a388007021c49c4001800600040028039000e34943898739142e0ad446c80f7001a245c1418008800f1ce436f82e3056a37246d3870d0c2e03fa000c00b0006006406280011a4a001c15a892300420092004c2fb0021001e38980f7002e) (ReplayFast.packedGroup 0 0xa28cc001800104b9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2113484 : (runProg 6 (evenMask 217) (s2113484,get4 s2113484 0) p2113484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h30 h44 h58 h59 h60 h64 h84 h92 h122
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2113484 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1023,Z2053,Z2768⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3830,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1235,Z2259,Z2896⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4011,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u27 Z1558 27),Z2392,Z3198⟩,⟨⟨Z768,Z4154,Z768,Z768⟩,Z1841,Z2601,Z3384⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1077,(R u121 Z2096 121),Z2794⟩,⟨⟨(R u7 Z344 7),Z3880,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1339 u122 122),(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨⟨Z638,(R (R Z4031 u26 26) u60 60),Z638,Z638⟩,(R (R Z1627 u28 28) u30 30),Z2427,Z3245⟩,⟨(R u1 Z817 1),(R u37 Z1879 37),Z2646,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,Z2154,Z2821⟩,⟨⟨(R u65 Z424 65),Z3923,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1469 u30 30),Z2343,Z3083⟩,⟨⟨Z682,Z4089,Z682,Z682⟩,Z1724,Z2483,Z3296⟩,⟨(R u84 Z892 84),(R u37 Z1911 37),(R u84 Z2683 84),Z3521⟩⟩,⟨⟨⟨Z264,Z3782,Z264,Z264⟩,(R u71 Z1171 71),Z2201,Z2859⟩,⟨⟨Z487,Z3970,Z487,Z487⟩,Z1534,Z2368,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z725 7),(R Z4126 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1765,Z2537,Z3327⟩,⟨(R u27 Z935 27),(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1030,Z2058,Z2773⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),Z2266,Z2908⟩,⟨⟨Z599,(R Z4019 u26 26),Z599,Z599⟩,(R u27 Z1565 27),Z2401,(R Z3205 u122 122)⟩,⟨⟨Z775,(R Z4159 u60 60),Z775,Z775⟩,Z1846,(R Z2616 u59 59),Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1092,Z2112,Z2798⟩,⟨⟨(R u71 Z365 71),Z3884,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2313 101),(R u121 Z2940 121)⟩,⟨⟨(R Z647 u69 69),Z4055,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1631 u28 28) u64 64),Z2437,Z3253⟩,⟨(R u1 Z830 1),(R u101 Z1891 101),Z2653,Z3454⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z1129,(R Z2164 u122 122),Z2833⟩,⟨⟨Z444,Z3932,Z444,Z444⟩,Z1476,Z2348,(R u92 Z3097 92)⟩,⟨⟨Z697,(R Z4097 u60 60),Z697,Z697⟩,Z1732,Z2487,Z3304⟩,⟨(R u84 Z901 84),(R u101 Z1932 101),Z2687,Z3528⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3789,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1182,Z2218,Z2866⟩,⟨⟨(R u27 Z496 27),(R Z3977 u60 60),(R u27 Z496 27),(R u27 Z496 27)⟩,Z1543,Z2372,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z739 71),(R Z4137 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1791,(R Z2563 u58 58),Z3333⟩,⟨(R Z969 u91 91),(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,Z2064,Z2783⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,(R u121 Z1271 121),Z2274,(R u57 Z2923 57)⟩,⟨⟨(R Z621 u5 5),(R Z4023 u26 26),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1581,Z2408,(R Z3210 u122 122)⟩,⟨⟨Z788,(R Z4165 u60 60),Z788,Z788⟩,Z1865,Z2632,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1100 u30 30),(R (R Z2138 u44 44) u58 58),Z2806⟩,⟨⟨(R u71 Z370 71),Z3898,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u92 (R u84 Z1431 84) 92),Z2330,(R u121 Z2944 121)⟩,⟨⟨Z659,Z4063,Z659,Z659⟩,(R u37 (R u1 Z1677 1) 37),(R Z2459 u64 64),Z3260⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),Z2675,Z3486⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1139 7),(R Z2169 u122 122),Z2843⟩,⟨⟨Z458,(R Z3942 u26 26),Z458,Z458⟩,Z1495,Z2356,(R u57 Z3110 57)⟩,⟨⟨Z704,(R Z4111 u60 60),Z704,Z704⟩,Z1752,(R u57 Z2497 57),Z3316⟩,⟨(R u84 Z905 84),(R u101 Z1936 101),(R u84 Z2691 84),Z3546⟩⟩,⟨⟨⟨Z293,Z3820,Z293,Z293⟩,Z1197,Z2222,(R Z2880 u64 64)⟩,⟨⟨(R u27 Z512 27),Z4001,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1547,Z2377,Z3158⟩,⟨⟨(R u71 Z746 71),(R Z4144 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1817,Z2573,Z3341⟩,⟨(R u92 (R u84 Z1005 84) 92),Z2023,Z2755,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1067,(R u57 Z2076 57),Z2790⟩,⟨⟨(R u7 Z339 7),Z3875,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1317 92),(R u37 Z2285 37),(R u57 Z2927 57)⟩,⟨⟨Z631,(R Z4027 u26 26),Z631,Z631⟩,(R Z1600 u91 91),Z2414,(R (R Z3234 u59 59) u64 64)⟩,⟨Z809,Z1870,Z2642,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,(R (R Z2143 u44 44) u58 58),Z2811⟩,⟨⟨(R u1 Z398 1),Z3908,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u92 (R u84 Z1440 84) 92),Z2339,(R u121 Z3028 121)⟩,⟨⟨(R Z675 u30 30),(R Z4076 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u101 (R u65 Z1703 65) 101),Z2473,Z3291⟩,⟨Z871,(R u37 Z1907 37),Z2679,Z3503⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3775,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1151,(R (R Z2194 u44 44) u59 59),Z2855⟩,⟨⟨Z483,(R Z3962 u26 26),Z483,Z483⟩,Z1499,Z2362,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z719 7),Z4119,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1758,(R u121 Z2523 121),Z3322⟩,⟨Z910,(R u101 Z1941 101),(R u37 Z2703 37),Z3574⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3826,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1215 84),Z2254,(R Z2885 u64 64)⟩,⟨⟨Z547,Z4007,Z547,Z547⟩,Z1553,Z2385,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z754,(R Z4150 u60 60),Z754,Z754⟩,Z1828,(R Z2591 u122 122),Z3372⟩,⟨(R u92 (R u84 Z1013 84) 92),Z2029,Z2764,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1024,Z2054,Z2769⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2260,Z2900⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4014 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u27 Z1559 27),Z2394,Z3199⟩,⟨⟨Z770,(R Z4155 u60 60),Z770,Z770⟩,(R Z1842 u44 44),Z2604,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1080,(R u121 Z2100 121),Z2795⟩,⟨⟨Z360,Z3881,Z360,Z360⟩,(R u27 Z1352 27),(R u101 Z2307 101),(R u121 Z2937 121)⟩,⟨⟨Z641,(R Z4032 u26 26),Z641,Z641⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2430,Z3246⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),Z2647,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,Z2156,Z2824⟩,⟨⟨Z436,Z3924,Z436,Z436⟩,(R Z1470 u30 30),Z2344,Z3084⟩,⟨⟨Z685,Z4090,Z685,Z685⟩,Z1726,Z2484,Z3298⟩,⟨(R u84 Z894 84),(R u37 Z1912 37),Z2684,Z3524⟩⟩,⟨⟨⟨Z267,Z3783,Z267,Z267⟩,(R u71 Z1172 71),Z2207,Z2860⟩,⟨⟨Z488,Z3972,Z488,Z488⟩,Z1535,Z2369,(R u121 Z3137 121)⟩,⟨⟨Z728,(R Z4127 u60 60),Z728,Z728⟩,Z1773,Z2541,Z3328⟩,⟨(R Z940 u20 20),(R u37 (R u7 Z1974 7) 37),(R u101 Z2732 101),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z2059,Z2776⟩,⟨⟨(R u71 Z331 71),Z3841,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1254 57),Z2269,Z2909⟩,⟨⟨Z602,(R Z4020 u26 26),Z602,Z602⟩,(R u27 Z1566 27),Z2404,(R Z3206 u122 122)⟩,⟨⟨Z776,(R Z4162 u60 60),Z776,Z776⟩,Z1849,(R Z2618 u59 59),Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1097 u30 30),Z2117,Z2799⟩,⟨⟨(R u71 Z367 71),Z3885,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2317 101),(R u121 Z2941 121)⟩,⟨⟨(R Z650 u69 69),Z4057,(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2456 u44 44) u64 64),Z3257⟩,⟨Z833,(R u101 Z1892 101),Z2659,Z3458⟩⟩,⟨⟨⟨Z152,Z3757,Z152,Z152⟩,(R u7 Z1132 7),(R Z2166 u122 122),Z2834⟩,⟨⟨Z451,(R Z3933 u60 60),Z451,Z451⟩,Z1487,Z2349,(R Z3099 u122 122)⟩,⟨⟨Z701,(R Z4098 u60 60),Z701,Z701⟩,Z1735,Z2488,Z3307⟩,⟨(R u84 Z902 84),(R u101 Z1933 101),(R u84 Z2688 84),Z3534⟩⟩,⟨⟨⟨Z287,Z3791,Z287,Z287⟩,Z1184,Z2219,Z2869⟩,⟨⟨(R u27 Z499 27),Z3978,(R u27 Z499 27),(R u27 Z499 27)⟩,Z1544,Z2373,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z740 71),Z4140,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1799,(R Z2565 u58 58),Z3337⟩,⟨(R u92 (R u84 Z998 84) 92),(R u101 (R u71 Z2000 71) 101),Z2748,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,(R u57 Z2067 57),Z2784⟩,⟨⟨(R u7 Z335 7),Z3868,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1279 121),Z2275,(R u57 Z2924 57)⟩,⟨⟨(R Z625 u5 5),(R Z4024 u26 26),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1582,Z2409,Z3211⟩,⟨⟨Z799,(R Z4166 u60 60),Z799,Z799⟩,Z1867,Z2636,Z3433⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1101 u30 30),(R (R Z2140 u44 44) u58 58),Z2807⟩,⟨⟨Z386,Z3901,Z386,Z386⟩,(R u92 (R u84 Z1434 84) 92),Z2332,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z670,Z4070,Z670,Z670⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u64 64),Z3261⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),Z2676,Z3495⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3762,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1141 7),Z2170,Z2845⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,Z1496,Z2358,(R u57 Z3111 57)⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1753,(R u57 Z2506 57),Z3318⟩,⟨(R u84 Z906 84),(R u101 Z1937 101),(R u84 Z2692 84),Z3547⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1202,Z2250,(R Z2881 u64 64)⟩,⟨⟨(R Z540 u91 91),Z4003,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1549,Z2379,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4145,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1818,Z2586,Z3351⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2025,Z2758,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1072 u69 69),(R u57 Z2080 57),Z2791⟩,⟨⟨(R u7 Z340 7),Z3876,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1320,(R u37 Z2291 37),(R u57 Z2928 57)⟩,⟨⟨Z632,(R Z4028 u26 26),Z632,Z632⟩,(R Z1604 u91 91),Z2418,(R (R Z3236 u59 59) u64 64)⟩,⟨Z810,(R u37 Z1873 37),Z2643,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,Z2145,Z2813⟩,⟨⟨Z410,Z3914,Z410,Z410⟩,(R u92 (R Z1443 u91 91) 92),Z2340,(R u121 Z3036 121)⟩,⟨⟨(R Z676 u30 30),Z4083,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u101 (R u65 Z1704 65) 101),Z2475,Z3292⟩,⟨Z883,(R u37 Z1908 37),(R u84 Z2680 84),Z3505⟩⟩,⟨⟨⟨Z247,Z3776,Z247,Z247⟩,(R u71 Z1163 71),(R (R Z2195 u44 44) u59 59),Z2856⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,Z1531,Z2365,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z720 7),Z4120,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1760,(R u121 Z2525 121),Z3323⟩,⟨Z917,Z1957,(R u37 Z2710 37),Z3575⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3827,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1220 84),Z2255,Z2886⟩,⟨⟨Z551,Z4008,Z551,Z551⟩,(R u27 Z1554 27),Z2386,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1831,(R Z2592 u122 122),Z3373⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2031,Z2765,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,Z2056,Z2770⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2261,Z2906⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4016,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u27 Z1560 27),Z2395,Z3200⟩,⟨⟨Z771,Z4157,Z771,Z771⟩,(R Z1843 u44 44),Z2613,Z3386⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,(R u121 Z2102 121),Z2796⟩,⟨⟨(R u71 Z361 71),Z3882,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u27 Z1355 27),(R u101 Z2310 101),(R u121 Z2938 121)⟩,⟨⟨Z644,(R Z4033 u26 26),Z644,Z644⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2432,Z3247⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),Z2648,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,Z2158,Z2829⟩,⟨⟨Z440,Z3925,Z440,Z440⟩,(R Z1471 u30 30),Z2345,(R u92 Z3085 92)⟩,⟨⟨Z687,Z4095,Z687,Z687⟩,Z1728,Z2485,Z3301⟩,⟨Z895,(R u37 Z1913 37),Z2685,Z3525⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3784,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1174 71),Z2211,Z2862⟩,⟨⟨Z490,Z3973,Z490,Z490⟩,Z1536,Z2370,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z733 71),Z4130,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1787,Z2557,Z3331⟩,⟨(R u84 Z947 84),(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3658,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1046 u5 5),Z2060,Z2780⟩,⟨⟨(R u71 Z332 71),Z3854,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1268 121),Z2272,Z2910⟩,⟨⟨Z605,(R Z4021 u26 26),Z605,Z605⟩,Z1568,Z2406,(R Z3207 u122 122)⟩,⟨⟨Z777,Z4163,Z777,Z777⟩,Z1852,(R Z2620 u59 59),Z3397⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1098 u30 30),Z2124,Z2802⟩,⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2325,(R u121 Z2942 121)⟩,⟨⟨Z652,Z4061,Z652,Z652⟩,(R u37 (R u1 Z1666 1) 37),(R Z2457 u44 44),Z3258⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),(R (R Z2669 u20 20) u60 60),Z3465⟩⟩,⟨⟨⟨Z156,Z3758,Z156,Z156⟩,(R u7 Z1135 7),(R Z2167 u122 122),Z2837⟩,⟨⟨Z453,(R Z3934 u60 60),Z453,Z453⟩,Z1490,Z2351,Z3105⟩,⟨⟨Z702,Z4101,Z702,Z702⟩,Z1749,(R u57 Z2490 57),Z3314⟩,⟨(R u84 Z903 84),(R u101 Z1934 101),(R u84 Z2689 84),Z3540⟩⟩,⟨⟨⟨Z288,Z3800,Z288,Z288⟩,Z1191,Z2220,Z2872⟩,⟨⟨Z500,Z3979,Z500,Z500⟩,Z1545,Z2374,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z742 71),Z4141,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1813,(R Z2566 u58 58),Z3338⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2011,Z2753,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3666,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1058,(R u57 Z2070 57),Z2786⟩,⟨⟨(R u7 Z337 7),Z3873,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1280 121),Z2276,(R u57 Z2925 57)⟩,⟨⟨Z628,(R Z4025 u26 26),Z628,Z628⟩,Z1594,Z2411,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z805,Z4167,Z805,Z805⟩,Z1868,Z2639,Z3434⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u30 30),(R (R Z2141 u44 44) u58 58),Z2808⟩,⟨⟨Z387,(R Z3903 u26 26),Z387,Z387⟩,(R u92 (R u84 Z1435 84) 92),Z2333,(R u121 Z3026 121)⟩,⟨⟨(R Z673 u30 30),Z4071,(R Z673 u30 30),(R Z673 u30 30)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u64 64),Z3262⟩,⟨Z859,Z1905,(R u84 Z2677 84),Z3500⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3763,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1145 7),(R (R Z2191 u44 44) u59 59),Z2847⟩,⟨⟨Z473,(R Z3957 u60 60),Z473,Z473⟩,Z1497,Z2359,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1755,(R u121 Z2516 121),Z3319⟩,⟨Z907,(R u101 Z1939 101),(R u84 Z2693 84),Z3550⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3824,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1205 u20 20),Z2251,(R Z2883 u64 64)⟩,⟨⟨(R Z544 u91 91),Z4005,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1550,Z2382,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1822,(R Z2588 u122 122),Z3353⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2026,Z2760,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u69 69),Z2086,Z2792⟩,⟨⟨(R u7 Z341 7),Z3878,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1328 92),(R u37 Z2294 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z635,(R Z4029 u26 26),Z635,Z635⟩,Z1606,Z2420,(R Z3237 u59 59)⟩,⟨Z811,(R u37 Z1875 37),Z2644,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3743,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,Z2148,Z2815⟩,⟨⟨(R u65 Z415 65),Z3919,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1447,Z2341,(R u121 Z3037 121)⟩,⟨⟨(R Z678 u30 30),Z4087,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1712,Z2480,Z3293⟩,⟨(R (R Z885 u20 20) u26 26),(R u37 Z1909 37),Z2681,Z3506⟩⟩,⟨⟨⟨Z259,Z3778,Z259,Z259⟩,(R u71 Z1165 71),Z2197,Z2857⟩,⟨⟨Z485,Z3967,Z485,Z485⟩,Z1532,Z2366,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1761,(R u121 Z2529 121),Z3324⟩,⟨(R u27 Z928 27),(R u37 (R u7 Z1962 7) 37),(R u37 Z2716 37),Z3577⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3828,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1221 84),Z2256,Z2887⟩,⟨⟨Z557,Z4009,Z557,Z557⟩,Z1556,Z2388,Z3186⟩,⟨⟨Z759,Z4152,Z759,Z759⟩,Z1837,(R Z2593 u122 122),Z3380⟩,⟨(R u92 (R u84 Z1016 84) 92),Z2034,Z2766,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3653,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,Z2057,Z2771⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2263,Z2907⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4018 u26 26),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1562,Z2398,Z3204⟩,⟨⟨Z774,Z4158,Z774,Z774⟩,(R Z1844 u44 44),(R Z2615 u59 59),Z3388⟩⟩,⟨⟨⟨Z61,Z3710,Z61,Z61⟩,Z1088,(R u121 Z2106 121),Z2797⟩,⟨⟨(R u71 Z362 71),Z3883,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u27 Z1358 27),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨⟨(R Z646 u69 69),Z4052,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1630 u30 30) u64 64),Z2435,Z3252⟩,⟨(R u1 Z827 1),(R u37 (R Z1888 u5 5) 37),Z2650,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3755,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,Z2161,Z2830⟩,⟨⟨Z441,Z3926,Z441,Z441⟩,Z1473,Z2346,(R u92 Z3096 92)⟩,⟨⟨Z690,Z4096,Z690,Z690⟩,Z1730,Z2486,Z3302⟩,⟨Z899,(R u37 Z1915 37),(R u84 Z2686 84),Z3527⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3787,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1175 71),Z2217,Z2863⟩,⟨⟨Z493,Z3976,Z493,Z493⟩,Z1539,Z2371,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z736 71),Z4131,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1788,(R Z2562 u58 58),Z3332⟩,⟨(R u84 Z950 84),(R u101 (R u71 Z1997 71) 101),(R u101 Z2738 101),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1049 u5 5),Z2061,Z2781⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3861,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1270 121),Z2273,Z2911⟩,⟨⟨Z609,(R Z4022 u26 26),Z609,Z609⟩,Z1569,Z2407,(R Z3209 u122 122)⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,Z1853,Z2623,Z3401⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1099,Z2135,Z2804⟩,⟨⟨(R u71 Z369 71),Z3897,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2329,(R u121 Z2943 121)⟩,⟨⟨Z657,(R Z4062 u60 60),Z657,Z657⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u44 44) u64 64),Z3259⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),Z2674,Z3467⟩⟩,⟨⟨⟨Z159,Z3759,Z159,Z159⟩,(R u7 Z1137 7),(R Z2168 u122 122),Z2841⟩,⟨⟨Z455,Z3937,Z455,Z455⟩,Z1494,Z2353,(R u57 Z3106 57)⟩,⟨⟨Z703,Z4108,Z703,Z703⟩,Z1750,(R u57 Z2493 57),Z3315⟩,⟨(R u84 Z904 84),(R u101 Z1935 101),Z2690,Z3545⟩⟩,⟨⟨⟨Z290,Z3816,Z290,Z290⟩,Z1196,Z2221,Z2878⟩,⟨⟨(R u27 Z503 27),(R Z3999 u26 26),(R u27 Z503 27),(R u27 Z503 27)⟩,Z1546,Z2375,(R u121 Z3150 121)⟩,⟨⟨(R u71 Z745 71),Z4143,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1814,(R Z2567 u58 58),Z3339⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2022,Z2754,Z3614⟩⟩⟩,⟨⟨⟨⟨Z35,Z3668,Z35,Z35⟩,Z1060,(R u57 Z2074 57),Z2788⟩,⟨⟨(R u7 Z338 7),Z3874,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1282 u91 91),(R u37 Z2278 37),(R u57 Z2926 57)⟩,⟨⟨Z629,(R Z4026 u26 26),Z629,Z629⟩,Z1595,Z2412,(R (R Z3233 u59 59) u64 64)⟩,⟨Z807,Z1869,Z2641,Z3436⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,Z1107,(R Z2142 u58 58),Z2810⟩,⟨⟨(R u1 Z392 1),(R Z3904 u26 26),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u92 (R u84 Z1438 84) 92),Z2335,(R u121 Z3027 121)⟩,⟨⟨Z674,Z4073,Z674,Z674⟩,(R u101 (R u65 Z1698 65) 101),Z2464,Z3263⟩,⟨Z864,(R u37 Z1906 37),Z2678,Z3501⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3764,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1148 7),(R (R Z2193 u44 44) u59 59),Z2850⟩,⟨⟨Z476,Z3961,Z476,Z476⟩,Z1498,Z2361,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z716 7),Z4118,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1756,(R u121 Z2519 121),Z3321⟩,⟨Z908,(R u101 Z1940 101),Z2700,Z3572⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1209 84),Z2252,(R Z2884 u64 64)⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1552,Z2383,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1825,(R Z2589 u122 122),Z3359⟩,⟨(R u92 (R u84 Z1011 84) 92),Z2028,Z2762,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u121 Z2093 121),Z2793⟩,⟨⟨(R u7 Z342 7),Z3879,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1331,Z2299,(R u121 Z2935 121)⟩,⟨⟨Z637,(R Z4030 u26 26),Z637,Z637⟩,Z1614,Z2424,Z3241⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),Z2645,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3746,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,Z2152,Z2817⟩,⟨⟨(R u65 Z418 65),Z3920,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1468 u30 30),Z2342,(R u121 Z3039 121)⟩,⟨⟨Z679,Z4088,Z679,Z679⟩,Z1723,Z2482,Z3295⟩,⟨(R u84 Z891 84),(R u37 Z1910 37),(R u84 Z2682 84),Z3519⟩⟩,⟨⟨⟨Z261,Z3780,Z261,Z261⟩,(R u71 Z1169 71),Z2198,Z2858⟩,⟨⟨Z486,Z3969,Z486,Z486⟩,Z1533,Z2367,(R u121 Z3132 121)⟩,⟨⟨(R u7 Z723 7),Z4125,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1763,(R u121 Z2532 121),Z3325⟩,⟨(R u27 Z932 27),(R u37 (R u7 Z1971 7) 37),(R u37 Z2719 37),Z3578⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3829,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1227 84),Z2257,Z2888⟩,⟨⟨(R Z567 u28 28),Z4010,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1557,Z2389,Z3194⟩,⟨⟨Z764,Z4153,Z764,Z764⟩,(R Z1839 u44 44),Z2594,Z3382⟩,⟨(R u84 Z1019 84),Z2051,Z2767,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2113484 ok2113484)
