import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2479892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (lf 125905424130181) (lf 7896134315035445444742) (lf 4353927054535982366758)) (node (node (lf 385041) (lf 139648178307096) (lf 385041) (lf 385041)) (lf 128654538793122) (lf 15906611405) (lf 13503516619794991923246)) (node (node (lf 47832447049751) (lf 1695802) (lf 47832447049751) (lf 47832447049751)) (lf 12282388643) (lf 9076798001593970114710) (lf 7986798647)) (node (node (lf 18144022470681) (lf 125359358771296) (lf 18144022470681) (lf 18144022470681)) (lf 96114251527134608588390430) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 96218610196643) (lf 128107132035271) (lf 7047258185)) (node (node (lf 1187857) (lf 139648446742556) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 53331750363153) (lf 16040730801)) (node (node (lf 2147688470) (lf 126456722931776) (lf 2147688470) (lf 2147688470)) (lf 105015777091751) (lf 6376104027) (lf 17114816747)) (node (lf 106113677910173) (lf 4362592289) (lf 123710025212065) (lf 3227943))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 26940786647049) (lf 745549) (lf 7449976939)) (node (node (lf 11879587985) (lf 100067101294636) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 6107619411) (lf 1007667)) (node (node (lf 119857371898002) (lf 15436636262) (lf 119857371898002) (lf 119857371898002)) (lf 12953526441) (lf 6510321749) (lf 140204578824415)) (node (lf 1335331) (lf 1614019) (lf 7181459491) (lf 3277119))) (node (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 7315693645)) (node (node (lf 1253509) (lf 12214362166) (lf 1253509) (lf 1253509)) (lf 106114751766673) (lf 14564368581) (lf 1859795)) (node (node (lf 4228112407) (lf 15034081376) (lf 4228112407) (lf 4228112407)) (lf 1423172670513840156) (lf 1826911) (lf 3260675)) (node (lf 24741763391493) (lf 112713432342661) (lf 468429893160960036) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 647215) (lf 10469457948) (lf 647215) (lf 647215)) (lf 7315267629) (lf 1695823) (lf 17114718443)) (node (node (lf 118207768879251) (lf 15301640250) (lf 118207768879251) (lf 118207768879251)) (lf 2007225) (lf 123709622509769) (lf 17114783927)) (node (node (lf 53330676293663) (lf 139653278580836) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117047) (lf 8265145767599913156766) (lf 3195163))) (node (node (node (lf 1155205) (lf 11543085063) (lf 1155205) (lf 1155205)) (lf 127005338443943) (lf 114912455598217) (lf 15638257893)) (node (node (lf 3288473609) (lf 105564391079976) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 14027432137) (lf 130857723298000)) (node (node (lf 10268893321) (lf 1695811) (lf 10268893321) (lf 10268893321)) (lf 7010591510958326464662) (lf 14967087323) (lf 1007725)) (node (lf 123708011454623) (lf 106115691389089) (lf 123709890896033) (lf 3195179))) (node (node (node (lf 22541666164741) (lf 14227767303) (lf 22541666164741) (lf 22541666164741)) (lf 468400752277372936) (lf 876611) (lf 7449960491)) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 14698586323) (lf 549504032302579762)) (node (node (lf 414348759850500108) (lf 13893173320) (lf 414348759850500108) (lf 414348759850500108)) (lf 864792845495894168) (lf 6241820749) (lf 1148555360443678942)) (node (lf 11208532131) (lf 1613893) (lf 15369789603) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 10201022488) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034107016) (lf 7315529805) (lf 15906726117)) (node (node (lf 14295474309) (lf 13893025846) (lf 14295474309) (lf 14295474309)) (lf 12953460905) (lf 47834326425623) (lf 16443547861)) (node (node (lf 10805829787) (lf 15436734566) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 53332690001951) (lf 3350935)) (node (lf 10773348923200854310916) (lf 125908377247941) (lf 9003074085041039229092) (lf 3293521)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 468418346611163204) (lf 9076870067985174806694)) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 792728653582860428) (lf 909391) (lf 140203773485287)) (node (node (lf 100615985488019) (lf 13087801408) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680279) (lf 123709622493337) (lf 2056315)) (node (lf 53328528777233) (lf 140200551833759) (lf 53332690051153) (lf 3178785))) (node (node (node (lf 1613957) (lf 475143) (lf 1613957) (lf 1613957)) (lf 127005875364007) (lf 128107668906121) (lf 15638257833)) (node (node (lf 5436219409) (lf 11274936360) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 123709085524113) (lf 130857454665904)) (node (node (lf 14563877001) (lf 14228676692) (lf 14563877001) (lf 14563877001)) (lf 9076653869361651826838) (lf 16846151899) (lf 2089087)) (node (lf 123705863938193) (lf 106115624206496) (lf 1013431976446263456) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 15033171975) (lf 40133852274697) (lf 40133852274697)) (lf 128104447402149) (lf 1679555) (lf 16846266603)) (node (node (lf 1237139) (lf 116559775957036) (lf 1237139) (lf 1237139)) (lf 106114751783085) (lf 14698569875) (lf 2007251)) (node (node (lf 14832345229) (lf 125357748158536) (lf 14832345229) (lf 14832345229)) (lf 4362559517) (lf 123709890977949) (lf 1148553160883421374)) (node (lf 12013854883) (lf 46734143692805) (lf 1876069) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 109961363914776) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861283) (lf 3984911095072614285324) (lf 15906676909)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 531472590289027094) (lf 1040503)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 34638576148527) (lf 105785658228184424664121374) (lf 3195149)) (node (lf 11611185315) (lf 8412634141899923931268) (lf 9003074085041038983332) (lf 3244381)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 468418346611146760) (lf 57731273498665)) (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 1062946280693858444) (lf 1958095) (lf 16040960233)) (node (node (lf 6715326495144419672198) (lf 116561118134336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 531458844581576742) (lf 1008925627905638552) (lf 1007675)) (node (lf 53330676293657) (lf 1144019871287591070) (lf 53332622835744) (lf 3309861))) (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 14026940557) (lf 123156577386536) (lf 14026940557) (lf 14026940557)) (lf 12819226791) (lf 1728595) (lf 974931)) (node (node (lf 10404369013426501156891) (lf 15033983072) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639129) (lf 53332555817045) (lf 572024230805094462)) (node (lf 123708011454617) (lf 565315) (lf 7181475939) (lf 3309885))) (node (node (node (lf 79791760533807327459983364) (lf 15435874311) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318121808009) (lf 1925327) (lf 1941613)) (node (node (lf 1286291) (lf 126455380754476) (lf 1286291) (lf 1286291)) (lf 12953460911) (lf 6174711890) (lf 2023603)) (node (node (lf 4228128799) (lf 14228774996) (lf 4228128799) (lf 4228128799)) (lf 483357) (lf 1008927827197329612) (lf 3195139)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 59930430971973) (lf 3195211))) (node (node (node (lf 918828891648401540) (lf 117657945423896) (lf 918828891648401540) (lf 918828891648401540)) (lf 96218878664867) (lf 14027432077) (lf 1957999)) (node (node (lf 30238650343447) (lf 548922) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 8191327264458147414166) (lf 8523800679)) (node (node (lf 14966579351) (lf 123159664394326) (lf 14966579351) (lf 14966579351)) (lf 69823216705567) (lf 123710025195679) (lf 3260687)) (node (lf 95119098552453) (lf 98530627489893313900199942) (lf 61029808136231) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (lf 11611185285) (lf 8486430125394151096454) (lf 131407143526599)) (node (node (lf 647185) (lf 92369446043676) (lf 647185) (lf 647185)) (lf 1417261) (lf 14832738445) (lf 13503584176538449985582)) (node (node (lf 84023517438318590189256710) (lf 14227767354) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282388627) (lf 123709622509781) (lf 7986667575)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 96114251522628260181950494) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 1122437) (lf 10470088732) (lf 1122437) (lf 1122437)) (lf 100616656707747) (lf 114912455614601) (lf 7047258153)) (node (node (lf 2214731789) (lf 94569274638376) (lf 2214731789) (lf 2214731789)) (lf 4228243499) (lf 12396576851988690042896) (lf 15906709681)) (node (node (lf 1677901832) (lf 139650862661696) (lf 1677901832) (lf 1677901832)) (lf 105015642841255) (lf 6376087635) (lf 17114816731)) (node (lf 123705863954589) (lf 35738356162593) (lf 123710025179345) (lf 3260711))) (node (node (node (lf 1368199) (lf 1695751) (lf 1368199) (lf 1368199)) (lf 216195324652584968) (lf 876621) (lf 7315742819)) (node (node (lf 14027071633) (lf 11543199788) (lf 14027071633) (lf 14027071633)) (lf 26941189365801) (lf 5839151123) (lf 811091)) (node (node (lf 1286173) (lf 17046683715) (lf 1286173) (lf 1286173)) (lf 12953526425) (lf 53332555767837) (lf 140204578693311)) (node (lf 2617548835) (lf 1630403) (lf 106993846205060452603936802) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 8560081976655523119240) (lf 1679437) (lf 7315693613)) (node (node (lf 14295441541) (lf 13087719478) (lf 14295441541) (lf 14295441541)) (lf 12953460909) (lf 14832804037) (lf 1859763)) (node (node (lf 6375596055) (lf 15301640271) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 53332690034775) (lf 3285391)) (node (lf 55528357437477) (lf 125908377215173) (lf 486444291670442020) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (lf 25841275035683) (lf 40136939708425) (lf 8781695141208057757862)) (node (node (lf 9961593105864873607174) (lf 105563585773596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 663631) (lf 17114718439)) (node (node (lf 100615985504407) (lf 15435874362) (lf 100615985504407) (lf 100615985504407)) (lf 2007205) (lf 123709622509721) (lf 16577781975)) (node (node (lf 18143888220177) (lf 139653412798566) (lf 18143888220177) (lf 18143888220177)) (lf 140200686117039) (lf 9371954918371161129118) (lf 3244315))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 127005875314855) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 5435957257) (lf 11274838056) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 15101206733) (lf 130857723297968)) (node (node (lf 14563877015) (lf 1597519) (lf 14563877015) (lf 14563877015)) (lf 9076653869361651925158) (lf 14832853203) (lf 1007709)) (node (lf 106113677893785) (lf 869299194036617376) (lf 1013431976714764496) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 14228185172) (lf 40133852209157) (lf 40133852209157)) (lf 468400752277356552) (lf 876635) (lf 7181459499)) (node (node (lf 1812127763) (lf 109962706092076) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 14295916691) (lf 2023669)) (node (node (lf 88521223397517) (lf 116561655005256) (lf 88521223397517) (lf 88521223397517)) (lf 4228341811) (lf 6241820701) (lf 1148555360443678910)) (node (lf 11476967587) (lf 46734412161093) (lf 15772475619) (lf 3293509))) (node (node (node (lf 6198790635083801870468) (lf 105563317338136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 6241755205) (lf 15906726061)) (node (node (lf 1745053) (lf 116560447045686) (lf 1745053) (lf 1745053)) (lf 11879653521) (lf 52232641372183) (lf 2007269)) (node (node (lf 10805829783) (lf 17046683727) (lf 10805829783) (lf 10805829783)) (lf 69823350956087) (lf 69825498701855) (lf 3178761)) (node (lf 95119098552483) (lf 125908377182341) (lf 8707908163813707907236) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 360328107062231048) (lf 1908841)) (node (node (lf 1695889) (lf 10469629980) (lf 1695889) (lf 1695889)) (lf 1062946280693907620) (lf 1712335) (lf 140203773485231)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 119311307448473) (lf 1040507)) (node (lf 53330676293661) (lf 864796144030826654) (lf 53332690051105) (lf 3293473))) (node (node (node (lf 13221798021) (lf 1105978) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 9731940489) (lf 13892911144) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 14027399313) (lf 129757943038128)) (node (node (lf 7969822190145161576584) (lf 14362001475) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653868811560468630) (lf 14967070875) (lf 69827243663423)) (node (lf 123708011454621) (lf 869299194036617376) (lf 1013430876934635680) (lf 3195197))) (node (node (node (lf 40134926016521) (lf 15033491552) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222823) (lf 1794253) (lf 15906726059)) (node (node (lf 1728659) (lf 117659287601196) (lf 1728659) (lf 1728659)) (lf 11879702701) (lf 1744981) (lf 2056439)) (node (node (lf 990879889489084556) (lf 126457259802696) (lf 990879889489084556) (lf 990879889489084556)) (lf 532539) (lf 123709890928845) (lf 9408965512754617893054)) (node (lf 12013887651) (lf 55530236715013) (lf 59930162520133) (lf 3260743))) (node (node (node (lf 95118293049477) (lf 10201194520) (lf 95118293049477) (lf 95118293049477)) (lf 10994520702001000833058) (lf 14027432133) (lf 15906480301)) (node (node (lf 17044108140563) (lf 126456051843126) (lf 17044108140563) (lf 17044108140563)) (lf 3691405347) (lf 531476438915268630) (lf 974951)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 34638576148511) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 125905692565667) (lf 8412670172895966150788) (lf 1892455) (lf 3162463)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 114912455614661) (lf 7047274569)) (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 1712209) (lf 16040960209)) (node (node (lf 7895918115861830975622) (lf 117660629778496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 531458844581576726) (lf 977398781112287384) (lf 8523833451)) (node (lf 53330676293649) (lf 1144019320927797406) (lf 53332488618016) (lf 3326245))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 1384489) (lf 8560262142083443769480) (lf 15638012073)) (node (node (lf 10805715081) (lf 125355600674856) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 5839167571) (lf 974899)) (node (node (lf 10404369013426501148690) (lf 15301640259) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115288719529) (lf 6510321755) (lf 572024230804963390)) (node (lf 123708011454609) (lf 581699) (lf 6778806307) (lf 3326269))) (node (node (node (lf 79791760605864921497911300) (lf 15436144742) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289445) (lf 1794243) (lf 7315742821)) (node (node (lf 1745043) (lf 139649520484396) (lf 1745043) (lf 1745043)) (lf 106114751766697) (lf 5704925252) (lf 2056419)) (node (node (lf 6375612447) (lf 14362001487) (lf 6375612447) (lf 6375612447)) (lf 532525) (lf 1008927827197329564) (lf 3219847)) (node (lf 24741763391523) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3244363))) (node (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (lf 129204361732267) (lf 14832738501) (lf 69826438324327)) (node (node (lf 47830836387863) (lf 1597498) (lf 47830836387863) (lf 47830836387863)) (lf 1499315) (lf 9076798002144061571222) (lf 8523800663)) (node (node (lf 14966841503) (lf 125358687682646) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 140202833862871) (lf 3293455)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 4353927054535982596166) (lf 3293535))))) (node (node (node (node (node (lf 286739) (lf 3260781) (lf 286739) (lf 286739)) (lf 15369347237) (lf 8486466157489704943750) (lf 135805726941383)) (node (node (lf 385031) (lf 94568469331996) (lf 385031) (lf 385031)) (lf 3288703013) (lf 15906480269) (lf 13503584176538181550126)) (node (node (lf 84023517546408279781031942) (lf 14362001466) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515699) (lf 119311441764553) (lf 17114783975)) (node (node (lf 35736342749209) (lf 139653010145376) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 140202699612319) (lf 3326231))) (node (node (node (lf 11074084997) (lf 11274616839) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 119310502125705) (lf 57731139051561)) (node (node (lf 5435957261) (lf 100066832859176) (lf 5435957261) (lf 5435957261)) (lf 7449468971) (lf 12396644407632502292496) (lf 15906513073)) (node (node (lf 17593863946248) (lf 13422362691) (lf 17593863946248) (lf 17593863946248)) (lf 105015642742935) (lf 6376087579) (lf 139654822969562)) (node (lf 106113677910169) (lf 35738289045536) (lf 123710025179297) (lf 3309863))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 468400752277372964) (lf 745551) (lf 7449960547)) (node (node (lf 14027202705) (lf 105564659515436) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 102157552558725185994768402) (lf 811059)) (node (node (lf 2214830107) (lf 17047249022) (lf 2214830107) (lf 2214830107)) (lf 12416524441) (lf 6510321741) (lf 140204310257855)) (node (lf 3422904355) (lf 1728707) (lf 15504023779) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (lf 8560118005452542083208) (lf 5436448837) (lf 7315497005)) (node (node (lf 1745049) (lf 109963377180726) (lf 1745049) (lf 1745049)) (lf 11879686289) (lf 9003002018649834406084) (lf 1728691)) (node (node (lf 6375858207) (lf 15302516836) (lf 6375858207) (lf 6375858207)) (lf 35738356244535) (lf 69825498701915) (lf 3293443)) (node (lf 55528088969221) (lf 117111478853765) (lf 486445941139210276) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (lf 30239321546787) (lf 44535120453641) (lf 9076843046387410583718)) (node (node (lf 1187975) (lf 10469531676) (lf 1187975) (lf 1187975)) (lf 3984712917445207425036) (lf 647239) (lf 16040911023)) (node (node (lf 118208171548823) (lf 17046683706) (lf 118208171548823) (lf 118208171548823)) (lf 134152768077988) (lf 119311441666201) (lf 16577781943)) (node (lf 35736342732825) (lf 140200686117023) (lf 9371950412022486253726) (lf 3277083))) (node (node (node (lf 13221601413) (lf 12214255623) (lf 13221601413) (lf 13221601413)) (lf 100617059360931) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 3288604689) (lf 13087604776) (lf 3288604689) (lf 3288604689)) (lf 4058562945784431853606) (lf 14027432081) (lf 1071986469257216176)) (node (node (lf 88520954929289) (lf 1695939) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925142) (lf 16846135515) (lf 893021)) (node (lf 123705863938201) (lf 106115624272048) (lf 1013431976714764448) (lf 3178801))) (node (node (node (lf 40134925950981) (lf 14362001415) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824421) (lf 12175328519692063703106) (lf 4501501009324950700074)) (node (node (lf 5570224147) (lf 11543371820) (lf 5570224147) (lf 5570224147)) (lf 11215908654132681342992) (lf 14698602707) (lf 2056437)) (node (node (lf 10537361549) (lf 117661166649416) (lf 10537361549) (lf 10537361549)) (lf 3959840811) (lf 105180088500219139439820828) (lf 1148555360443547838)) (node (lf 12013838499) (lf 55530505183301) (lf 15504007331) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747504683) (lf 7315497029) (lf 130307900350637)) (node (node (lf 1745029) (lf 117659958689846) (lf 1745029) (lf 1745029)) (lf 12953460881) (lf 531476438915366982) (lf 2007253)) (node (node (lf 12819112095) (lf 17047347326) (lf 12819112095) (lf 12819112095)) (lf 69823350956079) (lf 69825364418591) (lf 3211529)) (node (lf 11342749859) (lf 8412670172896167502018) (lf 9003056068993060733092) (lf 3227987)))) (node (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 468414498119122952) (lf 7047274597)) (node (node (lf 1302663) (lf 13892812828) (lf 1302663) (lf 1302663)) (lf 1062946280693907596) (lf 1695943) (lf 140203773452463)) (node (node (lf 118209782145171) (lf 12885549120) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 123709622395033) (lf 1007723)) (node (lf 35736342700049) (lf 1144019871287656622) (lf 53332622934096) (lf 3326241))) (node (node (node (lf 1105927) (lf 12885426183) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 7969930299079227113608) (lf 15638241481)) (node (node (lf 10805715085) (lf 116559507521576) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 15101206673) (lf 1007735)) (node (node (lf 10404224882845128286226) (lf 14362894422) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526455) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 106113677861009) (lf 106115221553312) (lf 1859683) (lf 3244349))) (node (node (node (lf 40134926082057) (lf 15301640199) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 1925325) (lf 16040943787)) (node (node (lf 1253523) (lf 123156845821996) (lf 1253523) (lf 1253523)) (lf 106114751783081) (lf 51132995625029) (lf 2023651)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (lf 3959791645) (lf 123709890928797) (lf 3162371)) (node (lf 15235113123) (lf 55531042086981) (lf 59930162520101) (lf 3342663))) (node (node (node (lf 112711552966797) (lf 13892780056) (lf 112711552966797) (lf 112711552966797)) (lf 10994736874783114616866) (lf 14832771277) (lf 130307497500845)) (node (node (lf 30238247673875) (lf 139650191573046) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 122610110881991) (lf 974935)) (node (node (lf 14966579355) (lf 126458065109076) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 123710025195735) (lf 3211535)) (node (lf 15369281699) (lf 1630279) (lf 61029942616135) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 10200743943) (lf 2483101701) (lf 2483101701)) (lf 88859811084653856798556166) (lf 110514274869385) (lf 7047274537)) (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 53331750395977) (lf 16040960177)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 531454995955236886) (lf 1008925627771322520) (lf 8523833435)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 123710025212121) (lf 3162407))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 57727649128487) (lf 8560262142083443753096) (lf 1049465172316979368)) (node (node (lf 11879456905) (lf 126455112319016) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 6107603027) (lf 1007715)) (node (node (lf 120407194837147) (lf 15302418532) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 53332555816989) (lf 572024230268092478)) (node (lf 7084274890716363292816) (lf 680003) (lf 7181492323) (lf 3162431))) (node (node (node (lf 92919001325701) (lf 17046683655) (lf 92919001325701) (lf 92919001325701)) (lf 128105521225897) (lf 1925315) (lf 59930565189677)) (node (node (lf 1286297) (lf 12214288438) (lf 1286297) (lf 1286297)) (lf 97318390276241) (lf 6174711876) (lf 2056403)) (node (node (lf 2080595991) (lf 14362992726) (lf 2080595991) (lf 2080595991)) (lf 532509) (lf 995415378645057692) (lf 3227907)) (node (lf 55528088969251) (lf 117111747322053) (lf 486445941139456068) (lf 3260747))) (node (node (node (lf 139271) (lf 125354526933016) (lf 139271) (lf 139271)) (lf 129204227498147) (lf 15906480325) (lf 69826438324271)) (node (node (lf 47832447000599) (lf 13422362682) (lf 47832447000599) (lf 47832447000599)) (lf 1466531) (lf 9076770979996205891734) (lf 8523800631)) (node (node (lf 8191210140627843104918) (lf 126458199326806) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 123710025162911) (lf 3326223)) (node (lf 11342749829) (lf 98531217821735768159698950) (lf 4353927054535982596134) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15369281669) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 647199) (lf 100066027552796) (lf 647199) (lf 647199)) (lf 3288702989) (lf 8707854109071898083468) (lf 16040943847)) (node (node (lf 100615582834835) (lf 15033172026) (lf 100615582834835) (lf 100615582834835)) (lf 1515685) (lf 119311441764505) (lf 17114783959)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 140202699579551) (lf 3162395))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 100617059377319) (lf 128106595147913) (lf 7047028777)) (node (node (lf 2214731785) (lf 11274764328) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 123709085556937) (lf 15638077617)) (node (node (lf 2147688456) (lf 13423370312) (lf 2147688456) (lf 2147688456)) (lf 135802505322663) (lf 4501428942933745877018) (lf 8255283293)) (node (lf 123705863954585) (lf 106115691389105) (lf 123710025113761) (lf 3326247))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 468396903785332744) (lf 876623) (lf 8255299691)) (node (node (lf 7674638256168252833928) (lf 11543273516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 14430150867) (lf 679987)) (node (node (lf 6241394717) (lf 13422420040) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 6510321693) (lf 140203773386943)) (node (lf 3615787041520735256611) (lf 1859779) (lf 15772459235) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 100065759117336) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 6241787981) (lf 13429720636300764741676)) (node (node (lf 1286277) (lf 12214460470) (lf 1286277) (lf 1286277)) (lf 106114751733905) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 3468267126628559306774) (lf 15435874383) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 69823350956091) (lf 69825498701911) (lf 3326211)) (node (lf 10773096719422698307588) (lf 125907571875973) (lf 9003074085041039229124) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (lf 56627600613411) (lf 44535120437257) (lf 9076870068535266164902)) (node (node (lf 1302673) (lf 13087506460) (lf 1302673) (lf 1302673)) (lf 130304007577771) (lf 778319) (lf 17114718383)) (node (node (lf 118209782161559) (lf 12885450816) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 123709622493385) (lf 16577650871)) (node (lf 53328528777241) (lf 140200551833775) (lf 1843297) (lf 3326235))) (node (node (node (lf 1351813) (lf 12214919222) (lf 1351813) (lf 1351813)) (lf 127005875298467) (lf 119311039013001) (lf 15638257865)) (node (node (lf 5436088337) (lf 109962437656616) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 15101206729) (lf 130857723101360)) (node (node (lf 10805780617) (lf 14227767363) (lf 10805780617) (lf 10805780617)) (lf 9076626847213796245654) (lf 14967070931) (lf 8188166236)) (node (lf 106113677893777) (lf 106115624272032) (lf 1013431976714698912) (lf 3211569))) (node (node (node (lf 22541666230281) (lf 14362402902) (lf 22541666230281) (lf 22541666230281)) (lf 92919941079177) (lf 1695949) (lf 16040960235)) (node (node (lf 369322658980085779) (lf 13892943916) (lf 369322658980085779) (lf 369322658980085779)) (lf 97318524526761) (lf 14430134419) (lf 2007267)) (node (node (lf 10805813389) (lf 123158724870216) (lf 10805813389) (lf 10805813389)) (lf 4501284809600976371738) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 11476983971) (lf 55531042054213) (lf 15772442787) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 13087473688) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438747488291) (lf 7315628109) (lf 15906676941)) (node (node (lf 954848893111255172) (lf 123157516910646) (lf 954848893111255172) (lf 954848893111255172)) (lf 7084346957107568115856) (lf 531476438915366934) (lf 2023543)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 69823350956063) (lf 105784551419033653416149022) (lf 3326217)) (node (lf 125905424130211) (lf 7822338331541218279556) (lf 9003074083391570215076) (lf 3178845)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 30239724199971) (lf 468418346611163144) (lf 57731273498697)) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 1062944631225090188) (lf 1827023) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 13893107776) (lf 118209782210711) (lf 118209782210711)) (lf 279253416822489110) (lf 1008925627905638600) (lf 1007707)) (node (lf 53328528744465) (lf 1144019871287656606) (lf 53332622934048) (lf 3178789))) (node (node (node (lf 73735) (lf 12886007872) (lf 73735) (lf 73735)) (lf 8486322024707362447494) (lf 8560226109437932765320) (lf 15638241449)) (node (node (lf 11879456909) (lf 117659019165736) (lf 11879456909) (lf 11879456909)) (lf 16040452267) (lf 8265082710607389065360) (lf 974947)) (node (node (lf 10404368998033204142098) (lf 15033172035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639145) (lf 1810525) (lf 572024230805094494)) (node (lf 123705863905425) (lf 1597507) (lf 6913040483) (lf 3277117))) (node (node (node (lf 79790579942186610048679940) (lf 15301927012) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160359) (lf 1794255) (lf 9224444023324234498218)) (node (node (lf 14295441555) (lf 125355869110316) (lf 14295441555) (lf 14295441555)) (lf 11879702697) (lf 50583239802948) (lf 2023635)) (node (node (lf 2214846487) (lf 14227767375) (lf 2214846487) (lf 2214846487)) (lf 483373) (lf 123709890863261) (lf 3187075)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 55531981545509) (lf 3162443))) (node (node (node (lf 918820095555379332) (lf 116558433779736) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994736881380318609451) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 47830433718291) (lf 12885426234) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 9076798002144061571270) (lf 974903)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 69823216705583) (lf 140202833862875) (lf 3244303)) (node (lf 11611218085) (lf 56630687899719) (lf 61029808365639) (lf 3244383)))) (node (node (node (node (lf 4630585349) (lf 10201653272) (lf 4630585349) (lf 4630585349)) (lf 88859811120685952352403462) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 126454307012636) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 53331750395921) (lf 16040927409)) (node (node (lf 18143619768329) (lf 125357211287616) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581478422) (lf 1794139) (lf 8523833403)) (node (lf 87046201075363972919820304) (lf 4362592305) (lf 123710025212113) (lf 3211559))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 57727112241161) (lf 647245) (lf 1925227)) (node (node (lf 14026940553) (lf 139649252048936) (lf 14026940553) (lf 14026940553)) (lf 8781505959783715651750) (lf 5704933395) (lf 1007699)) (node (node (lf 86871888846994) (lf 15435874371) (lf 86871888846994) (lf 86871888846994)) (lf 101717107875993) (lf 6241869909) (lf 572022031244836926)) (node (lf 8264866511433774596240) (lf 811075) (lf 6913024035) (lf 3211583))) (node (node (node (lf 110511187370117) (lf 17046757502) (lf 110511187370117) (lf 110511187370117)) (lf 6789194545579406164104) (lf 1925339) (lf 7315742765)) (node (node (lf 14295474329) (lf 105565330604086) (lf 14295474329) (lf 14295474329)) (lf 11879686313) (lf 14832804051) (lf 2056371)) (node (node (lf 6375596059) (lf 15033172047) (lf 6375596059) (lf 6375596059)) (lf 368669) (lf 1008927826794610844) (lf 3252619)) (node (lf 55528357404707) (lf 125907840344261) (lf 486445941139456036) (lf 3293515))) (node (node (node (lf 253969) (lf 126454038577176) (lf 253969) (lf 253969)) (lf 128654538801323) (lf 13758931085) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 647226) (lf 47832446984211) (lf 47832446984211)) (lf 1466515) (lf 9076798002144061472918) (lf 7986798679)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 140202833862815) (lf 3211543)) (node (lf 15369314469) (lf 127008023060679) (lf 4353900032388126785574) (lf 3342687))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc6a4c6c3e309c9 0x13c24c7c4ef0d8e 0xc624c8c70301fa 0x264e10a85fd0d8a) (w 0x135a22ec45d0035 0x23f44848903079e 0x18c41158266932b 0x26660d983b0932f)) (q (w 0x266e0d881a3013d 0x2676390872308c1 0xb2c3b988190f59 0x1da43b342cb8116) (w 0x205c3ed4767800e 0x1eb6003844d0eba 0x1d724cfc4cd0a01 0x1d7e003875d8ebe))) (q (q (w 0x22c3ac881b0ee9 0x2fc35949a1800e 0x268e31b82eb04d2 0x16dc4d2c1e30bbd) (w 0x26a61a083ac934f 0x23f24d5c4b50b5d 0x72c14049ad86a6 0x264a4d7c299052a)) (q (w 0x8142f449938e02 0xf2426d49b18ce2 0x26d626385009367 0x27a4dbc2150631) (w 0xec24dcc1a90376 0x73c11c49bb85c6 0x26fe2a38596937b 0x1da604587690ef9)))) (q (q (q (w 0x1c414c477d8faa 0x270e29b872e9383 0xc724e2c63712a1 0x271e38085fd0d8a) (w 0x16c3b988190ed5 0x152c26c49c98116 0x7642f449cb8976 0xb0434f869d048a)) (q (w 0x273630e89528d3f 0x11824e7c4c709ed 0x1aca4e8c5570aa2 0x19c417282990172) (w 0x275610a85fc93a7 0x275e29a81730725 0x18224ecc4c709f5 0x158439b49db8b8a))) (q (q (w 0x150c0c9859693bb 0x277e26384fc8327 0xcac19781770235 0x1dd440d87d893c3) (w 0x1cea4f1c08b089a 0x1b8c2f649e586ea 0x1e8e40887a293cf 0x9924f4c2e90d61)) (q (w 0x27ae31c834503fe 0x27b61a183451151 0x6a4e2c9c5115d 0x27a4f7c8fb1066) (w 0x13924f8c84b12b2 0x24c400d49f38dc2 0x27d60fb88d69263 0x13723d4c81b0f51))))) (q (q (q (q (w 0x18e413149f78a86 0x39448c49f983f6 0xb7c17488c493f7 0x7dc1a0825e93fb) (w 0x206c3c449ff85b6 0x28061ff860c8f13 0x19c417184af0d65 0x281625d84da9407)) (q (w 0x10ec21c847307e5 0x282617e830c940f 0x27a505c1ed0619 0x89c1334a0d85aa) (w 0xe141944a0f85aa 0x284e0b6809e9423 0x1b6419842b18562 0x28465088385142b))) (q (q (w 0x121403b4a17844e 0x10e250cc2910526 0x6c50dc3c10786 0xe24384874a943b) (w 0x88c180832e943f 0x1ba41f185ec9443 0xb6c0fb82689447 0xffc38584fc944b)) (q (w 0x1f4e40887d2944f 0x28a60fb82df04d1 0x992515c5c50bcd 0x7ec1344a2d83de) (w 0x89c04f4a2f85be 0x99c0e482689463 0xe2c1c6809e9467 0x12bc28a85b2946b)))) (q (q (q (w 0x28e62b3873a946f 0x248a51dc6dd09f5 0x1c1c3a64a3d86ea 0xd3a520c57b147f) (w 0x1c24196464b8c96 0x29163ec844c9487 0x1402523c5c90bd1 0x1c3c1964a4987fe)) (q (w 0x29361f185e69497 0x13ea512c3411449 0xdd418d4a4f8972 0xb5c3584a518dfa) (w 0x1b0439d4a538d1e 0x1ad439e4a558d76 0x2ac20846b58e7e 0x12ec277473d882a))) (q (q (w 0x190432285dc8e7f 0x289c370860c94af 0x18cc2004a5987fe 0x206c3ac4a5b880a) (w 0x297e2db85de94bb 0x1d5e3ab87d70899 0x27a530c4b3013d 0x1d2a531c2ed05b2)) (q (w 0xf9421c4a658db6 0x171c2f3405f80be 0xb5c04f4a678cd2 0x1a1c2e5860694d3) (w 0x29b60bd809e94d7 0x298c1c6857f0ea1 0x29be34587050d62 0x181c3a4857b0801)))))) (q (q (q (q (q (w 0x29c63458705133a 0x1ba410083eb0bd9 0xf8c31585ec94e7 0xfa42724a758b8a) (w 0x5bc060809e94ef 0x29ee100826494f3 0x1f063bc88110f81 0xeca1c1c08b0706)) (q (w 0x6d41738a7d868e 0x85430f824694ff 0xe401d831c9503 0x26de38089b69507) (w 0x1c2c1ff862b0c19 0x43c1974a858b8a 0x11f401383ee950f 0x80413285e90bda))) (q (q (w 0x1540914a7394e6 0xacc0e782809513 0x8441b883189517 0x1d6c3ba808b151b) (w 0x3e437b80070eb2 0xa623adc2f101ea 0x1d8c3ee4a8f80ea 0x7841254763889a)) (q (w 0x2a46111832a8fbb 0x97a549c63b0d65 0x18b42f44a95825a 0x2a66379898a952f) (w 0x137254dc055024d 0x63c54d4a9d8792 0x2a86087832c953f 0x136a551c3cf09b9)))) (q (q (q (w 0x2a8a552c5e10d86 0x6640904aa78a86 0x2aae10482449553 0x13f22c9c5930241) (w 0x16dc2ee4aad821e 0x2ac625d84d6955f 0x23d23edc7db0899 0x4541974ab38dee)) (q (w 0x2ade31485e8956b 0x2ae60ff83410619 0x1d6a55dc4bb09b1 0x1d6e0938121009e) (w 0x1aca55ec22b0655 0x5d40a04abf8952 0x2b0e2db85fa9583 0x22823bac7750115))) (q (q (w 0x3f40904ac581d6 0x2b2633c86ae958f 0x27a565c18f0b35 0x17fa168c2e105a2) (w 0x1c0c18d4acd87ee 0x88c4f04acf81fa 0x2b4636384d893c3 0x1cbc1e486590bdd)) (q (w 0xf3c5574ad389ba 0x3e407a89a0955f 0x2ae63758ab895ab 0x2b4c56bc6bf09b1) (w 0x2b662a084d895a7 0x2b6e2de85bf0f59 0x12ec56ec3cf09b5 0x2b861a9890c95bf))))) (q (q (q (q (w 0x109627d84250a01 0xcbc19682b91425 0x2b8e25084169427 0x1132572c64f0d61) (w 0x4bc03647e18fc2 0x162a097c0bb0046 0x2b9e27e84ff099a 0x181a50bc33b142d)) (q (w 0x48a574c7050d16 0x1a41334aeb81ea 0x2bbe07e812295db 0x1f22578c3630631) (w 0x1d5400347c9902e 0x1c4c39d47559032 0x13042b184ec95e7 0xbac033826695eb))) (q (q (w 0x8a4346860895ef 0x13ea57cc6cb0d9e 0x267257dc0f10ac2 0x20cc04f499d91f6) (w 0x2bfe2e28ae895fb 0x156a53dc06114f5 0x276a2adc55f08a6 0x260c382868b0c52)) (q (w 0x157e18c89b70412 0x15624edc6350bcd 0x12ec2784b0188be 0x17c436785ea9607) (w 0x2c1635f84d68be3 0x2c1e24c84930d61 0x1d3e3a886d30e9d 0x13c23a8c063018d)))) (q (q (q (w 0x4ca584c4bb07ee 0xe4404f4b0b821e 0xb9c5064b0d871e 0x27364e688ae941b) (w 0x2c3e1e083c30865 0x2734313861b1179 0x2c4636e8748939b 0x125453784ab14e1)) (q (w 0x182457480430786 0x1a2c38286290b8a 0x2c4e1b189b694e3 0x23a445989690e9e) (w 0x27a58ac499092e 0x277258bc387070a 0x11d42194b198cf2 0x1bc454c4b1b88f6))) (q (q (w 0x120432784609533 0x17c258ec6b10d66 0x42c5184b1f8c6e 0x17aa518c32d0656) (w 0x2bc22f5c1fb0b8a 0x42427d4af18412 0x176c35f872e9643 0x28ec3a64b2389b2)) (q (w 0x28ee383857b0a12 0x1d3a592c3470769 0x6ec4dc8a350d1e 0x19ac3574b278b42) (w 0x50c2ae4b298d12 0x2cae0bf83b08abb 0x2cb6317868b0d61 0x23ee47d89d11111))))))) (q (q (q (q (q (q (w 0x2c721f9c3c107e5 0x2bcc48649d1961e 0x19cc3574b0f86c6 0x2cbe17183b4963b) (w 0x241c48685671209 0x1bd437b88ec9663 0x2cd655d89049667 0x2ba2559c6f11565)) (q (w 0x17fa532c68b14ca 0x20443bc4b3789d6 0xdfc3e0808a8ef3 0x85454288d88f83) (w 0xffc27f4b398412 0x1b0c26c4b3b8e16 0x13e436b84fe967b 0x24141e48ab089f3))) (q (q (w 0x2cfe348874a89ff 0x2d06048808f0735 0x2d0e33881fb0be1 0x1e463b988190f21) (w 0x71a5a2c08b033a 0x3c45444b47841a 0x213c2b084f89693 0x1e463c8808a9697)) (q (w 0x1b9a5a6c68b0d55 0x19c42f841d183a2 0x11d424086ae969f 0x2bf64808afc96a3) (w 0xcca5a9c10f09f1 0x104021885f0e12 0x1c3c08b832c96ab 0x120c014807a96af)))) (q (q (q (w 0x206c405407b8ea2 0x120e22686810fb2 0xe561cb80990729 0x1e2a1cbc5610e75) (w 0x1d4609b80070eba 0x2b623aec27d03ad 0x27a3c5c72f0d7e 0x1d3a3ecc2e505a6)) (q (w 0x1a862bf85af0d42 0x16aa3c5c5410f15 0x2d662bd84af0a12 0x1f5c40c88030ccd) (w 0x45419647d7889a 0x2d76389872e96b7 0xac25afc6c50bbd 0xf3c2f242b18182))) (q (q (w 0x2d8e1e7841096c3 0xa4a5b2c5410e5d 0x15e40be4b6784fa 0x2dae10a824696d3) (w 0x2d925b6c3cf0829 0x19645b24b6f8e26 0x2dce2b08af296e3 0xc723acc759000d)) (q (w 0x29743bf4b7581fa 0x2dde0818a5d800e 0x13ba3bcc7790115 0x2dee25d8b7981fa) (w 0x2df638583ff0c0d 0x23f25bfc57b0b59 0x17f25c0c90b0c36 0xe241d94b838b6e))))) (q (q (q (q (w 0x8443228482970b 0xd8c4db83190e72 0xfc09749999332 0x100e1e18402825f) (w 0x100234bc4990d2d 0xf0c20244018786 0x162624b8588880b 0xfc22c6c4970b19)) (q (w 0xf041f643f18782 0x162e24b858a87db 0x8ca11cc0430471 0x10c11a42338086) (w 0x8de0218236846b 0x4624dec2b31379 0x10408d41198082 0x12de24984b68237))) (q (q (w 0x1aa036c03f00d9 0xf041f7406b807e 0x29e624b8a7887df 0x2be253ac6e914e9) (w 0x1bac4d84af98c62 0x40e01c81029363 0x1292082c0390209 0xf41fc44a58916)) (q (w 0xfee01e83fa87f3 0x15a1fec03d07f9 0xdc02c4057806e 0x16e01b805a80b3) (w 0x15c21ecc3b907b1 0x123c2b74571891e 0x15ce24785728adf 0xf6a340c4910d01)))) (q (q (q (w 0x122c25143db8772 0x1a0e24886828947 0x13122e1c3bf0b85 0xec10e44c5877a) (w 0x87e01d821e843b 0x27aa342c4910d09 0x18d450149eb80d2 0x283e19d8a0e9407)) (q (w 0x2942517c637145d 0xf0c52d4a5185e2 0x297e30a8a5e94b7 0x23ea02fc51300bd) (w 0x6e451b48fb9202 0x17ae31685ea946f 0x296257bc63b15ed 0xdc4e44a598e16))) (q (q (w 0x269e30c89a69393 0x2b6a503ca1b140d 0x12442414a1b877e 0x29ce0078a728907) (w 0x274256ac03915a9 0xcfc51849d1960e 0x1d863b080069463 0x22a003c765000d)) (q (w 0x1dcc04547658eee 0x22e3bd808a8ee7 0x1312226c7df0899 0x20042e144c58fda) (w 0x1dde40c87f28b87 0x1e723bdc8190f0d 0x20643de47879032 0x1ef640c88088f3b)))))) (q (q (q (q (q (w 0x1dc23b9c8190ee5 0x206c3d947719036 0x1f1e40d87c68f67 0x29123acc81b0eb1) (w 0x206c2e147df9036 0x1f4640b87d08b87 0x1e823c0c8170f01 0x205c26247a1902e)) (q (w 0x1fb64088804898b 0x1d823f9c811101d 0x1ff43fd47619022 0x1fa63fe87e88ff7) (w 0x1f2a3c9c7fd0f25 0x1ff400347cb8ffa 0x22e3fe808a800f 0x1dba226c7fd0899))) (q (q (w 0x1f0c3c2476f8f86 0x1e3e3e1878e8f0b 0x1e6a3cac7c30f29 0x1f0c3d3479b8f86) (w 0x1eee3e187ba8f4f 0x6a1e3c3c70035 0x114400d43c18782 0xf161e2801a88a3)) (q (w 0x6a1dbc3b70035 0x116c00d43c38786 0x1f0e41c801a88b7 0x6a3fec92b0035) (w 0x249c00d4801925a 0x2026464801a900b 0x6a407c8ad0035 0x24f400d4811928a)))) (q (q (q (w 0x2066447801a902f 0x6a40dc9410035 0x244400d4839926a 0x22b6471801a911f) (w 0x6a437c86f0035 0x5c230401b9272 0x3e0078460802f 0x118200cc01908c1)) (q (w 0xeec1fc4461907a 0xfee1dd83fa87f3 0xfe21fec3bb07f9 0x12341fd43f9891a) (w 0xff624683fc87f7 0x100a400c8471001 0x12542004403892a 0x101624a84048803))) (q (q (w 0xeda41ec0431379 0x1141e143b79076 0x1f0e01a87c28787 0x11823fec8450ff9) (w 0x125452d4461908e 0x20164208804908f 0x203a404c82b1011 0x217c408480f904e)) (q (w 0x205e42b88169023 0x206a40cc8231031 0x213c41c481b90b6 0x20e642589309047) (w 0x22b2447c837111d 0x207c43748ad905e 0x6e429801a90df 0x20e2464c70316f5))))) (q (q (q (q (w 0x1b5430748e3802e 0x1ba42f7460b8c16 0x249e2dd86c89223 0x100a495c6e91319) (w 0x24b627c84fb0e16 0x2682498c2db14f9 0x195a49ac3b70ffa 0x22e249cc6910b96)) (q (w 0x181a49ec9810c46 0xc624a0c7050d22 0x11f41f749458dfa 0xff24c6c5ed0bd2) (w 0x91a3bec48d0efa 0x9224dec20d03b6 0x291656a82110586 0x2b5252dc3d109b9))) (q (q (w 0x1fe42b74a7d841a 0x29f61088a7c95b7 0x2062471c01911c5 0x27ba5bdc019002e) (w 0xc625c3c019002e 0x1bf41788a5114fa 0x1b8427b4b8986ea 0x5c00c88089717)) (q (w 0x54c06c8140971b 0x2e3e1fa84f88283 0xc325c8c62516d9 0x1a025c9c2fd03e2) (w 0xa94324808b1026 0xa9638f8739069e 0x223a5cac8c91209 0x2e5e00c8017001e)))) (q (q (q (w 0x2e325ccc4bf09b1 0x3d40674b8d801e 0x1241234b9b897e 0x4840278ad4973b) (w 0x65c0934b9f824e 0x15ac4f14ba1809e 0x4dc1a74ba38aca 0x2e1e0078b86974b)) (q (w 0x17fa5d3c3cf1549 0x1c0410a86190b6e 0x1d943e883fa9753 0x28e637d8a389757) (w 0x2eb6250849d1745 0xc325d7c3cf0bc1 0x78c4694bb185f6 0x1c7c51c4bb392f6))) (q (q (w 0x2ede2a184d8976b 0x6400780171159 0xf3c20c4bb991d2 0x5dc068811a9777) (w 0x48a5dec32b065e 0x924104832f01e2 0xd9c51c4bbf85f6 0x1d5c3f14bc18e3e)) (q (w 0xdbc3b24bc38946 0xdc0914bc586da 0x3c5bd4bc78072 0x2f2625d8bb696f7) (w 0xcca5cbc917172d 0x25f25e5c20901e2 0xe1c1684bcd9792 0x238a5e7c3b5075e)))))))) (q (q (q (q (q (q (q (w 0x82430448e3801e 0x2f462ef82450b6a 0x2f4e1ef862b0bcd 0x1cea4edc3df13b5) (w 0x14e426c437986f2 0xd8c39c4bd5897a 0x2f661c38a6297af 0x3c00c8017101d)) (q (w 0x2f7633c860897b7 0x136a5edc8b317b5 0x12fc2ebc6c90bae 0x2f7e0ee81e50eb2) (w 0x2f8638f856b06f1 0x2f8e1de83bf0d91 0x2f96248848f0e6d 0x1cea3c8c791033d))) (q (q (w 0xf6a5f3c15902b6 0x12fc26c84db08d6 0x1dcc3ba87c50eb2 0x1c7c0b1837897d3) (w 0x12fc52e810486f3 0x15942934a5d8976 0x13625f5c4bd0a72 0x4825f6c4bd0a42)) (q (w 0x2fc60c28bef82c6 0x2fce16481950749 0x1c7c5f383790241 0x2fde3fa856e97eb) (w 0x2fe61de83b909b5 0x1cec5fdcbed0add 0x2ff638f8375159e 0xa920a3c14709b1)))) (q (q (q (w 0x1c7c5f28375136e 0x1fd45fe821e854b 0x11ac26d4bff8f3e 0x92a600c7df09b2) (w 0x1372601c0490042 0x249c1ed4c0588da 0x1d5c3b387c505ee 0x192c36449278fc2)) (q (w 0xf141e386e68c97 0x119c23284dc980f 0x302e251859a9813 0x303601c80370249) (w 0x165a607c5bf0bfd 0xbc44704c118a72 0x1541234be397c6 0x364073886e9827))) (q (q (w 0x91400e8248982b 0x7c45478018803b 0x13c0ca8126982f 0x306e0b081209833) (w 0x36460ec0e713dd 0xbec19a830c983f 0x308e0ee85de9843 0x30961be837b0ee9)) (q (w 0x1cfa613c4af0b5d 0x14245bf473f8dea 0x13c0c5812696ff 0x30ae25585ae9853) (w 0x238a616c2c70495 0xcd447548e392b2 0x30be1b183750756 0xcaa618c2f90ebd))))) (q (q (q (q (w 0x1c2417d83350712 0x3ce07981209867 0x17ea61ac3730635 0x2f2c1244c378de6) (w 0x30ee03a84869873 0x2f7e0ee8c3117bd 0x2fd2618c18f0241 0x70c1244c3d8de2)) (q (w 0x7941254c3f8496 0x2c343a74c418092 0x502621c57b1356 0x15fc2bb809f00e2) (w 0x311e02a8bba988b 0x17ba624c63507dd 0xfe42ff4c4b8b92 0x30e661c8124989b))) (q (q (w 0x313e1c48335075d 0xc6a628c79703d1 0x912629c31914fa 0x298a62ac1db041a) (w 0x1f72350c3b10d42 0x31543af87dd8092 0xed45ec83ae98ab 0x63c5fe4bd9866a)) (q (w 0x1e243fc8127026e 0x2b543ba87790092 0x2fb452880f5054a 0x844106871f0e76) (w 0xa9617883750632 0x292262bca050209 0x13343734a498e16 0x24ec42a89e298b3)))) (q (q (q (w 0x26cc2f74c5b92c6 0x20a446389e29367 0x2fe44f14c5d919a 0x18ac2f44c5f978e) (w 0x2a742f74c618b8a 0x308a631c6590e5a 0x1241ed4c238b76 0x319654d812709ba)) (q (w 0xf6a416ca831059 0x2dfc4724c679806 0x1bdc5998ab311de 0xef41dc84d696ff) (w 0x31ae17f88ac98d3 0x31b6245848f0b29 0x31be40480d91109 0x31c6103820503ea))) (q (q (w 0x31ce19a82fb061a 0x6a63ac055082d 0x31de44d80d901ce 0x292a521c3891485) (w 0x3dc1a7896f06c6 0xbec13a82f90196 0x23ac3d48759066a 0x124027875b0eea)) (q (w 0x2124090812701e2 0xb423adc957125e 0xbec525c3ab16ae 0xd8c1ba88eb066a) (w 0x105263cc84b12b2 0x3e40924c7b80aa 0x250c4f14c7d830e 0x2f7c2ef4c7f90ba)))))) (q (q (q (q (q (w 0x1462b4bdf8b72 0x1245ef8be907b6 0x48409387c70f02 0x1e443ba87651536) (w 0x1f1e33e8738800b 0xa940024bdf86ee 0x1661e86f117be 0x19343cf867b043d)) (q (w 0xbc417c834d0eb2 0x31042ee84d50d92 0x106448942a58b72 0x26cc2f484d50c6a) (w 0x364073888f0b92 0xa9448f86710dd6 0x30fc124824b03b2 0x13c09380ad015e))) (q (q (w 0x20d44878915000a 0xd363788bdf1116 0x12ec50280f7124d 0x49c39d80490ade) (w 0x67c1bb8a9b0242 0x1e5461e86f118be 0x67e3ef87f50fc2 0x12fc36485b717fd)) (q (w 0x1e7e620875f05f2 0x28143638bfd0209 0x7a40008c0309b6 0x30fc124824b0f3e) (w 0x13c0938123015a 0x1e6c3fa819f0102 0x1f843ef87db0f0a 0x248c3788c3d069a)))) (q (q (q (w 0x318c2e4888e869b 0x1bac10280d901ce 0x16540c385728f37 0x1f943fa84a30b36) (w 0x2aec5d08aa30fbe 0x12f426b479f97aa 0x315e056812697ff 0x2e92640c789026d)) (q (w 0x31ca5d2c6490f12 0x17246314c838dd6 0x321e3d882cc990b 0xdd41a74c898116) (w 0x32361ba87389917 0xeaa647c3531231 0x31e44b74c91962e 0x31e639b87390ace))) (q (q (w 0xa6419a80711921 0x9145c481d911d6 0x24bc15482a1003a 0x32464ab884b12b2) (w 0x23ac649c2f1136d 0x19844b986eb18e6 0x22c40986811746 0x255c49788491922)) (q (w 0x30bc32088970cb2 0x1cec5d088d105c6 0x23441718c79185e 0x2f8438c835706b2) (w 0x1ec41668c3e985f 0x31e63ba808b0eb2 0x219a648c35310d5 0x21f41ba86eb18e6))))) (q (q (q (q (w 0x1c64320865b0e72 0x1d9c0e08c1498e7 0x12fc3eb87e107ae 0x21b426e84d908da) (w 0x2a9264ac873103a 0xc3264bc3d703ca 0x326e3758c99840a 0x2a6c26d815714b9)) (q (w 0x307264ec3cf1512 0x307618682ff05fa 0x1c342e6822f0c11 0x32864858c9f8c5e) (w 0x1dd2651c6790cf6 0xa8c5f882730f52 0x328c32687370e72 0x23fc41885b9183e))) (q (q (w 0x3ce0c280f284e7 0x1ce433c867f1941 0x307c079877506da 0x9cc3f087df0ece) (w 0x306464b8c9d11fa 0x1bc447f88f91062 0x1f82139cc23061e 0x1d643b387750cfa)) (q (w 0x325c5f88c5305ea 0x2fcc39d873906d6 0x328613988dd06d6 0x1cae35f872b09b1) (w 0x1bac1028c85183d 0xd6c461835d1112 0x70460f4c8591ee 0x12f425f87e10ece)))) (q (q (q (w 0x23e441884d9192e 0x2dbc4864ca391fe 0x85446e4b6f920e 0x2f543b14ca58bfa) (w 0x23fc47c83610f6e 0x190419a8ca4994f 0x17143eb830d1216 0x318c5ea85b50dc6)) (q (w 0x23fc47c88c3040a 0x482652c9090dd6 0x922654cbe701f2 0x1d40a04cab862a) (w 0x32b62bb857f172e 0x133407883f50a01 0x1c1c02a8a89082e 0x12ac28d8913172e))) (q (q (w 0x16bc2d6849b095e 0xb4c6224cad995a 0x17ba169c5af1652 0x247c37582050b8e) (w 0x15420c83c9079e 0xb4c24d84af1226 0x20dc48b8cad0cd6 0x222c48e834d05a7)) (q (w 0x24544878835118a 0xd642a0853f0a92 0x1c64397835306ae 0x310e3458c42869b) (w 0x32b63ed85bb0ebd 0xf2431a8411128d 0x259a657c5ef0bd2 0x12342da85c5186e))))))) (q (q (q (q (q (q (w 0x122c6574c378922 0x1cb41a64caf891a 0x82c13781c69963 0x12fc2ed875f0417) (w 0x137464b86c70d86 0x82a137cc6909b2 0x82e17b81dd0b76 0x248c3cf82d31239)) (q (w 0x278c48a8c69187a 0x31a448a88c5106a 0x176c056824a85a7 0xbde02784dd024e) (w 0x31a43ed826f05a6 0x1d22169c835122a 0x1362659c6890e42 0x19841698cb5897a))) (q (q (w 0x23143cd891f0cb6 0xd4c1ab83591116 0x314a169c34d1962 0x1d54628434d86e6) (w 0x314636185fe8f37 0x313c1da82e311b5 0x31146134cb1866a 0x23a447289bb0716)) (q (w 0x230447a88ef105e 0xbc465bccb1110e 0x32e66588b7f0d92 0x49c05682a50491) (w 0x1bc40028bdf009e 0x177426a83cf1972 0x111c1ce8c230b72 0x1932152cbc70892)))) (q (q (q (w 0x9c41fc85ff0d0a 0x2fa4502820d0b82 0x1241ed8cb716fe 0x2a6c3ea87cd102a) (w 0xe743c88769024e 0x32c45e38449088e 0x23cc2038a7084e3 0x2dfc55988f111de)) (q (w 0xd322e0c6f70de6 0xd36224844705e2 0x193654481571535 0x1a1617880f91869) (w 0x314a326c64d196e 0x111c1788b7f86e2 0x26ac51a4bdf8892 0x23a462289bb17d3))) (q (q (w 0x221c46088ef105e 0x2a3261accb111ea 0xa6c61a8cbb85e2 0x32c42e0864d04e2) (w 0x1124223839d000a 0x32c42e04005978e 0xe0432542718de2 0xbe425f80f50196)) (q (w 0x7a43cb879d0eaa 0x28d451d43818892 0x259442b895112f6 0x29c44a945c19302) (w 0x157e2e0855f1406 0x26244c28a0312a9 0x28d4350455f8abe 0x20ac46788d511b6))))) (q (q (q (q (w 0x32dc18a82150abe 0x136c50284190d8e 0x3c41ce83811806 0x9c4124824b187e) (w 0x136c3e583da8703 0x157e0f48a5d0f32 0xfe410f867b0bf5 0x4143c187d30f46)) (q (w 0x300c26d8a050d86 0x157e224855f0002 0x87c17c85bd0d91 0x7a43cb87870eaa) (w 0x157c20c84d51806 0x9241258c3f0892 0x1fd45d28738843f 0xbc45fe831501ea))) (q (q (w 0x9241388381043e 0x48c09380af015a 0x20403f80a1009e 0x165e382a5000a) (w 0x32e210fc5b90bb9 0x1ae437886f7193a 0xa965fc8bc70d6e 0x2fe45e38c9d196d)) (q (w 0xb8c2578b2c8893 0x257c4b5894712ce 0x2dfa2afcc5f18ba 0x26aa2e0c2f10112) (w 0x26ec1c58a35188a 0x257c449896b0eab 0x317c62e8489108a 0x2fe432684490b82)))) (q (q (q (w 0x67e5f2819e8893 0x2fe45e3839d0892 0x92a224cc97054a 0x2b417c84bf0bae) (w 0x13c3ed81270ebe 0x325c15284490106 0xa965fc8bc71846 0x239c61a829b13c5)) (q (w 0x19c465744499962 0x317461b86eb040a 0xbc45468c5f18b6 0x2fe45e3864d0892) (w 0x2f1c1ce819f04e2 0xd3a0cfc27117f2 0x28143638105062a 0x4601813709b6))) (q (q (w 0x92c124827503d2 0x1e643c680ad187e 0x48c093877f0f56 0x13c3ef844d0ec6) (w 0x67c041808100fe 0x15240028bf9054a 0xd5c1ac85410a7e 0x17ba002c7190e5e)) (q (w 0x258c61b86eb040a 0x1cb4002419f919a 0x30f43cf864c84e3 0x2f1c3ed826f18be) (w 0x12f435c82f717f2 0x17ec2af426f89b2 0x21c0448c6d17ca 0xf3c137848d0922)))))) (q (q (q (q (q (w 0xbdc35c86c3097a 0x1c6413884d909ba 0x14330865b0cc6 0xaa4150824484df) (w 0x9be1ac826e854b 0xbe417bc4bf0d91 0x318c2e488ac85f3 0x1bac10280e701b2)) (q (w 0x112647888c1110e 0x1da402a87cd07b5 0xd361a68bdf18f2 0xcd46588bd7075d) (w 0x3e414e8c888abf 0x300c0108123048e 0xd365e3834d0092 0x9241c083150e71))) (q (q (w 0x48c09380af015a 0x1fc050804f1742 0x157c224834d0102 0x11b40cf87d70c82) (w 0x1ae425e84bf0792 0x9c426c84dd06ae 0xe7438c8bc717f2 0x9bc1ac80050cb2)) (q (w 0x310c4ba400585a6 0x1bcc4bb896f11d6 0x256437886f50dee 0x36441c407f9096) (w 0x14647419f81ce 0x9c619a8bce84df 0x1e34169c1370c95 0xd363b28779098a)))) (q (q (q (w 0x278a1c0c0490245 0x14ec5d08545069a 0x1dec169434d8e32 0x15343f887ef098a) (w 0x1fe2169c44b0886 0x14842b786810fe6 0x28d44bb873b0e72 0xb4c3ad87910142)) (q (w 0x24bc4248719069a 0xe744ab884b12b2 0x3d4106821106c6 0x2b3c18d8319136e) (w 0xbc434283b106c6 0x234447582e30dee 0x1cbc1ab835917b2 0xb4e42589590e32))) (q (q (w 0x1c41a6c3070531 0xb8c1d883b5146a 0x30bc468889712ee 0x23ac37b835706b2) (w 0x1964425895917b2 0x280c538444985a6 0x196c39c897312ee 0x1494640454d8c82)) (q (w 0x9ac340834f1016 0x25dc149873b0e72 0x2841258a3503b2 0x1d6c3c880ad023e) (w 0x3d410689750a9a 0xd8c18d8319136e 0xd6446882e31376 0xbc43428cbb06ae))))) (q (q (q (q (w 0x212438c8bd911d6 0xe744ab884b12b2 0x25c403f89710cb2 0x1a0203fc2d30892) (w 0x9ba169c7a91016 0x1ffa002c00500fe 0x12ec081856f0f0a 0x26641bc86c905f2)) (q (w 0x21ec3aa88810e76 0x1cbc5b2853f0a92 0xc6c439886d0e32 0x1bdc17183b106c6) (w 0x207c138886705e2 0x274c51a407f90ea 0x21f444082050c52 0x21d440f865b18e6))) (q (q (w 0x58c2cb426f90ca 0x2f5464a444982ae 0xff41e7873c8a9b 0x1f443b484e710fa) (w 0x2054438851b0c52 0x309c2d686ab101a 0xde42b086790d02 0x1d54440873b0e72)) (q (w 0x1cb4137854d10f6 0x26dc43f807f0cb2 0xb8c1d883630636 0x219c37b82f11976) (w 0xd64432886104e2 0x21dc40f871906ae 0x324443a8873103a 0x196c6514005800a)))) (q (q (q (w 0x1cbc2348c851212 0x21a40cc85410b36 0x1fe47b835d1112 0x46c1c7822d0665) (w 0x20cc2bd857f188a 0x1c2417e80151202 0x12ac4ce874c8237 0x46c4d585af161a)) (q (w 0x46e48088330e12 0x9be2b0857b1729 0x87c1e788fd184e 0xd2418686eb1212) (w 0xbf4434811b11ba 0x5022a6cc1f03e2 0x1d448285af0afa 0xfbc25d84530956))) (q (q (w 0x26c42f789b30c6a 0x240c37586710b92 0x309a0a0c1f1001a 0x237447e836b16e6) (w 0x242410f8273079e 0x153448686f10282 0x14fc46188f7183e 0x240c434872f0a92)) (q (w 0x46c60f421f800a 0x9ce09c8b9a8237 0x2422079c2f501e6 0x7040a08767192e) (w 0x46c46e8c1f01e6 0x21a448188f91062 0x1e3c002888911ee 0x46e0a08c1e81e7))))))))) (q (q (q (q (q (q (q (q (w 0x24343788c231941 0x152410f87e101e6 0x23e4418872f0a7e 0x46c48488f711fe) (w 0x21a448188891186 0x1cb465140f3800a 0x2424079865b0cc2 0x240c03f89070236)) (q (w 0xd6c461835d1112 0x240c395800511ee 0xff420b407f800a 0x126c28d805509ce) (w 0x309c2d785ad11fa 0x2bcc39c85610cf6 0x241c3b18755121a 0x1cbc5b2853f0a92))) (q (q (w 0x21a448188ff11f2 0x20cc13888dd0dee 0xb8c1d883631202 0x24343aa890681e7) (w 0x190432d8739194a 0xa0c48088330886 0x46e17183b106c6 0xe741418143194d)) (q (w 0x309c5b9890c8283 0x12f448389950eaa 0x199c3b181410ba2 0x3cc396811b180a) (w 0x1ed43db87d10fda 0x23fc47c814306c2 0xec41b186f70506 0x20cc13888dd05c6)))) (q (q (q (w 0x3ce481839d1202 0x242c4848a8511f9 0x26dc64b83d10412 0x1b1c4828c530632) (w 0x30a426c84dd1576 0xd8c07988890a96 0x237437b82e30762 0x23e4480883304e2)) (q (w 0x3ce434890311fe 0x313c2bd8b9511b9 0x16e44d2411b8ac2 0x46c5f486a08283) (w 0x319a08dc9011066 0x12fc07a84db1512 0x2e5210fc7c918aa 0x2da2138c5610afa))) (q (q (w 0x2a245c380f1027a 0x309c2d788fd0956 0x20cc1d88a6304e2 0xfd420b42719202) (w 0x1c2c30383d180aa 0x146c24d86290b8a 0x16bc2d6890b11fa 0x158433c867b184e)) (q (w 0x110e434873b0e72 0x2434221836304e1 0x241c0a089090236 0x1bdc31f865f16ca) (w 0x240c4348bd911ba 0x1d9a138c8331202 0x1b141eb8ca904e6 0x308c0f185df0bca))))) (q (q (q (q (w 0xb1c1618c5e84e7 0x1f6c37b8ca9043e 0x46c3c6890d04e6 0x152448387630fc2) (w 0x20c43978b650a7e 0x237437b88ff11f2 0x46e419890117b2 0x171454284ff0bcd)) (q (w 0x85447e890b0c6a 0x91437580550412 0xa2414589090496 0x46c32c872d0cc6) (w 0x22245ec88dd04e2 0x20cc07988c306be 0x1cac43489031202 0x16002890300fe))) (q (q (w 0x311a03fc2e11381 0x81463040f38936 0x248446286eb0ce2 0xd4c1ab891f1226) (w 0x135c23284a28237 0x87e0cc85410b36 0x206a138c5c51361 0x16ca139c89f01b2)) (q (w 0x25544bf84af0a12 0x19e439b4443930a 0x189c311811a89ff 0x227a08dc0050c3a) (w 0xd5c46b454d86b2 0xc6459c88d28abf 0x23041788375159e 0x232c46d8c830de2)))) (q (q (q (w 0x157c2e0c35706b2 0x1a2c39c89888baf 0x2d9432c86ab0cf2 0x192e4c388f10dee) (w 0x17242e382b50501 0x8144d886710526 0x158427f89888c9b 0x12bc6138a6f0d62)) (q (w 0x23c432586f7127a 0x193442b8951130e 0xed45838363066a 0x13fe30982e30762) (w 0x179c574841b0d51 0x232c46c85c50d16 0x1bac5b2865906ae 0x106e38c85d70abe))) (q (q (w 0x158428488c912f5 0x12bc61388f10b66 0x215c4a8893d17b2 0x12bc537455f92ca) (w 0x233c46588d911aa 0x170430983571056 0x184c27f841b0abe 0x1c6430e86270c46)) (q (w 0x26c41ab88648837 0x106c43e887f0b8a 0x187431186130236 0xd5c468411b800a) (w 0x25cc4ba85c51362 0x187431186130236 0xbfc373411b800a 0x2e1c4ce83c309a2)))))) (q (q (q (q (q (w 0x19bc334820703ea 0x2ac41e485e70bda 0x1c1457483ff120a 0x106e37585c51202) (w 0x17a427fc1f5183d 0x2d741af86591112 0x230c375841b121a 0x2e1a20dc5c51362)) (q (w 0x2e522afc66f0cd2 0x16cc46e85610a12 0xd6c47b8bd9184e 0x106c2a08907095e) (w 0x240441989b11186 0x242448585c511fa 0x187408d890310d2 0x1430986230c4e))) (q (q (w 0xdcc1b88764800b 0x106e1ba8bb48237 0x1b222e0c4bb15b1 0x39c40245d78c8a) (w 0x39c456464b9122 0x9ca395c8870c9b 0x2022139c89f01ce 0x279c64c4755840e)) (q (w 0x17244d8475b840a 0x1e1e36184d68ef7 0x8145a7478f8bba 0x1e7e15d82328f3b) (w 0x1cda3d1c6631349 0x307a3dac6fb0ace 0x230c4448c1d03e2 0x9223e5c35b06ba)))) (q (q (q (w 0x1a4c3a547cd842a 0xb942568b1c8d27 0x1fbe07e831e895b 0x1fc617982f50eb1) (w 0x3de07d80f71341 0x3ee18083030781 0x1fce17d8339065d 0x1ce20a0c65d0281)) (q (w 0x124093465d8d82 0xfc601883f08fff 0x2bec2cb484b89ca 0x1f443ed49998242) (w 0xbac53449a587f2 0x1d643e783f89357 0x1f2e1a987ca9367 0x1d840b087830205))) (q (q (w 0x23723b0c31d0632 0x158449649c18e32 0x171430649d381e2 0x7f40f689ee93cf) (w 0xbf419b89e09407 0x36c07689ee93c3 0x12ec269899494d3 0x29be17383b4932b)) (q (w 0x6641d24a71835e 0x2ba61fb85fa951b 0x314a57dc03307dd 0x13ba58ec6c70d72) (w 0x2ce607e8acf0d8e 0x1b9a5b4c71d0e6d 0x1b0c2fd4b738b96 0x11c160825e96ff))))) (q (q (q (q (w 0x2e9607884f8972b 0x13925e7c71d13c5 0x12ec2764bd7898e 0x2f3e38d8bce97bf) (w 0x2d5a57dcafb0bcd 0x13f457386e502f6 0x34408c4ae789f2 0x2fa627e84f702f2)) (q (w 0x1cba5fec2d10759 0x8243004c2f8d7a 0x30de0c789be986b 0x30f614886530501) (w 0x7e40398c438532 0x8c0178264988b 0x313e29b84d8988f 0x2ff262ecc2f0bb9))) (q (q (w 0x2ff60d781a1162e 0x31861b1817f0755 0xc72631c46513c5 0x32ac0924c678fe2) (w 0x1c0407e8b0898e7 0x196c0ee87ac9613 0x320636384f098f3 0x165a642c7f10ee9)) (q (w 0x32460cc8c898a82 0x325617e82ff13dd 0x133c08c81770e99 0x15ec27b84f90dba) (w 0x84410689a09933 0x32761fb84f29343 0x8242fc860b1215 0x1b1c1fa8679063a)))) (q (q (q (w 0x1bf427784f30f6a 0x1d8c3fc85729943 0x328607e8ca09947 0x13b22afc9010abd) (w 0x29c2cc4ca598a2 0x5ec3a54ca78156 0x32a634587050e92 0x1d22526c6e91499)) (q (w 0x18a457f4cab8af6 0x2cb46548a6095ff 0xd040ff8c1c94c3 0x230a657c35f1112) (w 0xfba658c35b1362 0xa6401686e908fe 0x19c40fd85eb0bd2 0x1bac65745eb8b8a))) (q (q (w 0xba42f588c3196f 0x229c2e28cb111ee 0x2e0431086271212 0x241a2f5c61311fa) (w 0x14dc2a080050366 0x240c1e4834309ba 0x171453a85ed183a 0x2df25c0c8a70dd6)) (q (w 0x32e62e28a850f3e 0x2e0265ec4af0d61 0x22243758caf09fe 0x17144d888c306be) (w 0x28bc19d883c89ff 0x2d3c149842904c6 0xba433881fb0d5a 0x1acc21489f8945f))))))) (q (q (q (q (q (q (w 0x195415b8281039e 0x7ec5178b4f0526 0xba465b88c30ce2 0x13fc485861d114e) (w 0x267a214c5eb0c26 0x27c0b5870b07fe 0x12cc1d88b871662 0x240441984a9095e)) (q (w 0x1584345868d0d0e 0x13dc282890289ff 0x150438583ff099a 0x2d745c389071662) (w 0xec432c86731372 0x243448088330d66 0x1ce41b184ff0ac2 0x1a2c48687130e6e))) (q (q (w 0xba433c86870d1a 0x21a465088dc89ff 0xd8c1d589310676 0x5fc2cc49319472) (w 0x24c638985671262 0x1c144ce8a350e95 0x13dc2178a24933b 0x8a45c3809f0b06)) (q (w 0x2df430586e10b96 0x24c4482870b07fe 0x12a4259899d121a 0x32f448389e90936) (w 0xba4480883309fe 0x36c5018c1c885f 0x28d45b744ff8dda 0xeb41da8a710366)))) (q (q (q (w 0x22241a084ff1206 0x10bc461866306be 0x188c48588a705d2 0x20cc21489090c2a) (w 0x10a62f586131202 0x242411286151215 0x1f2c13086eb183e 0x7dc1ae88890c26)) (q (w 0x307a217c35b1186 0x230c1ae88890ef6 0x142452c44ff86b6 0x3f40cc8905120e) (w 0x11c091812701e2 0x7dc60f822504c6 0x13fc48486151216 0xcdc1a288dd10d2))) (q (q (w 0x17ac30982df085e 0xd6c461835d1112 0x32c2131c42911ee 0x188c48589090b8a) (w 0x23dc13188a70c3a 0x27a131c6130852 0x2a1448244298342 0x13fe16f8a8e885f)) (q (w 0x23f41158627114d 0x17ae3098b7d0c12 0x229c1ff822b0c15 0x2424310862311fa) (w 0x243434585eb0b8a 0x1bc4485890511ba 0x1bbc37986f50dee 0x1822131c61304c6))))) (q (q (q (q (w 0x9822f5c6870b96 0x2df2498c2e90682 0x10a24fcc6870b96 0x18a41384429835e) (w 0xa8414e85fc84e3 0xcfc08581329407 0x29661b58af2945f 0x1a5634a838b0e95)) (q (w 0x1a525b7c689143d 0x12cc4ce46958e0a 0x2d34596868b08ee 0x1c3c28389de933b) (w 0x42c1984b81821e 0xb9c16a8b17013e 0x16e46564331868e 0x14f42b285969943))) (q (q (w 0x136c36185dc8a7b 0x32be1c483ac995b 0x2d9a658cad70e5d 0x1c1c4cf4cbd8cd6) (w 0x116c41183c30082 0x1bac0fa8a08997f 0x1c1c58885009413 0x2c4624a84970932)) (q (w 0x3166391870718b1 0x330604d809d0735 0x330e15a82b903ad 0x2434662c3591141) (w 0x2b4e2a08ad2998f 0x1c2c31983ff0c1d 0xca650a83288c1f 0x183244ac89516f5)))) (q (q (q (w 0x171410081ef0786 0x2ad61818ab4942b 0x2dee13080bd04c9 0xfca664c3010785) (w 0x8bc1974027804e 0x1a1c30843f38602 0x1c8c3a64ccb8b96 0x19c1344ccd8aee)) (q (w 0x446088832c999f 0x334624c84970e91 0xc0c58b8111013d 0x1dd42b5873a8223) (w 0x1d2a669c6fd184a 0x4ea66ac38b0d1e 0x10c133413b8a4a 0x36c1e04cd7807e))) (q (q (w 0xffc21c4cd989ca 0x33763f184a299b7 0x337e40b80d91139 0x282a670c0e7111d) (w 0x11f43594a0b85fa 0x99c0338b1699c7 0x13c266bccd70656 0x3441964c5198a2)) (q (w 0x2a461808a9099cb 0x96130802504cd 0x339e113838f0655 0x33a60c785470b35) (w 0x33ae0208043065d 0x10a2676c5510a69 0x33be1da83ad0716 0x337e44e80e719bd)))))) (q (q (q (q (q (w 0xcaa678c7130e6d 0x1eb2679c32f02ee 0x2b321e6c3cd07a6 0x33d630b8acd8b6e) (w 0x140267bc4a10b31 0x8e267cc4cf022a 0x9a42f682af0b8a 0x340118c470062)) (q (w 0xebc16a842899f7 0x1b9427b4cfd875a 0x2dec036826499ff 0x2c5c5ab809e9a03) (w 0x1006022840096af 0x279a5abc6e316ad 0x29c458b49e78c5a 0x18cc66b4cfd99fa))) (q (q (w 0x335e37186d50456 0x269253dc63914f5 0x28024d2c5670aca 0x2806115863319ae) (w 0x183417382d516ad 0x1c3411583ff1402 0xb9c6674a018c66 0x8ac38689e696af)) (q (w 0x1b5436585e893cf 0x2dfe5bf84f099af 0x25b400c80171021 0x34161b28c929a07) (w 0x30c2683c3f712a9 0x2fc0354c3181fa 0x16dc30b8bae9a13 0x13c0248c84975f)))) (q (q (q (w 0x25b40078d02990b 0x7ce0f98b669a07 0x1012201c0450805 0x1144234405808a) (w 0x2d9e4808b86908f 0x25025c3c8cf1719 0x1c8449c49418b96 0x2e3606e8c149273)) (q (w 0x27e20cfc0eb033d 0x1c3c67c49f98c5e 0x2ad63878ab4982b 0x276a3bec03d0ef9) (w 0x17145e949db8cde 0x2fae38e8bea97a7 0x2ab255bc5c5156d 0x1c1c6554aad8e1e))) (q (q (w 0x339e3848ce69957 0x7ca557c617155d 0xbd45cd41f38cda 0x1d6e375875a9737) (w 0x299265cc62b1971 0x19cc27f4a658e0a 0x32de1ab8cb689ff 0x29ca50ac62d1429)) (q (w 0x33ac5094a7394f6 0x29ee4b58c7e9427 0x278252ec03914b9 0x3462249e1802a) (w 0x31fe19d8cfc988b 0x3362088c0110221 0x123c4d24cd98dda 0x280619d8a00934b))))) (q (q (q (q (w 0x2e8a5bfc6ff16fd 0x1f0c49a4ba3891e 0x33e637d8736926b 0x1fba07bc03901ed) (w 0x1c0c59c47ef8e06 0x2c761de8b1c9673 0x263a4d0c03b1341 0x18bc4ce498f8e06)) (q (w 0x2eb62478bac933b 0x32121e6c3b90799 0xee44934c85806e 0x125424c860a924f) (w 0x1c843918b6699fb 0x29761de8a5c9a17 0x26924f0c01313c1 0x8245ee49a58776))) (q (q (w 0x343652a89b697bb 0x173450f86950465 0x1c1430586070db6 0x117422d8724943f) (w 0xad41cc4d0f980e 0x3446679832b03ae 0x1e8a689c0550249 0xdac4784d158c32)) (q (w 0x1e0c0824d179312 0x133c5904d198ef2 0x34005864c9643 0x72c06c88ac8017) (w 0xb8c0a882950532 0x19644e1464d81ce 0x3640f888ac9a37 0x19344e08d1a9a3b)))) (q (q (q (w 0x270633485e88c9b 0x346e460835711b9 0x11ec624464d8c9a 0x1d32624c5ef0bd2) (w 0xbb451a4d1f8db6 0x2302690c3b5075e 0x1544724d2386ae 0x349e04588129a4b)) (q (w 0x65c694c04f0249 0x1cec15587369a57 0x31ae17e8c6a9a5b 0x33bc69081a114c5) (w 0x34c6344874e9a5f 0x12699c54109b9 0x229432680eb01ba 0x34de1e78cac9a6b))) (q (q (w 0xd8c5794d398c42 0x2d9269ec5611a77 0x29b429a4d3f8cc6 0x1b3c36686d11986) (w 0x34d2536c3ab061a 0x2ee45368cc38682 0x31ac68e88ad197a 0xa403a807101b2)) (q (w 0xb8c41788e902a6 0xa42326cd1b0c9a 0x53468e8a6d856a 0xeac5a08173013e) (w 0x19340058cc31a5e 0x346c171882f11d2 0xd360a6834c8c9b 0x1aaa661c4030a01)))))))) (q (q (q (q (q (q (q (w 0xa4223bc6b108ee 0x2c4608d1d029e 0x68453188dd06ae 0x2e326882f11d2) (w 0x36439582791a45 0x20bc21481430016 0x2e46e864d11d2 0xa42326c6df19a9)) (q (w 0x1d414a472b84f2 0x347625c84d89a37 0x2c02691c63907dd 0xdd44a24b0188aa) (w 0x2b8e0298ae2928b 0x344a33ac6750031 0x19b433a4d2f81fa 0x19d63898a388cdb))) (q (q (w 0xa4432c81d90bbd 0x11ac2414d35852a 0x1b1435b83189a83 0x35161e788e49a87) (w 0x351e45a862312e5 0xc5e18f86bb062d 0xc7e0eb82c11555 0x2cba555c3531201)) (q (w 0xd044ff863b025e 0x6e40774d499262 0x2d944b083b50366 0x352e18686ed12b2) (w 0x25724a2c2f11289 0x1d3c58883630fde 0x23a410a84970932 0x8544a2896d1166)))) (q (q (q (w 0xcd443a811911d2 0x1c6404d8d4b0686 0x26e32c8d491166 0x2ed443a81b912c1) (w 0xbc41ba83b1159e 0x23a44ae896d1982 0x1844386870b0e0a 0x2aac48b809b12d2)) (q (w 0x72c0e781d5051e 0x9fc00a800d03a6 0x116424c89010502 0x225204dc495013a) (w 0x6e40d589610a8e 0x72e22b8459089e 0x113c1ae80eb1129 0x74e4ac845708b2))) (q (q (w 0x26d2074c0e91001 0x74a13fc95d0e16 0x74e31d8949155e 0xa3e4948489173d) (w 0x200617a80f50639 0x2562494c02300d5 0x16ba4dac89501d6 0x33f2588c8950366)) (q (w 0xcdc1864cc18c62 0x18dc0ff893099fb 0x95c1298b069a97 0x95e1ad88ce84a7) (w 0x11642278cb70ced 0x95c48b4b07919e 0x8e212bc8b3160e 0x25643768bb11416))))) (q (q (q (q (w 0x944129809d155e 0x18ec4a4863112d2 0xb7c24c84930d62 0x19c44b288b30cb2) (w 0x1c645b3425384ae 0x2c1e22b8459089e 0x1ac25d8c35316cd 0xb7c24c849303a6)) (q (w 0x74c6a4891683a7 0x25a432c8a5f03b2 0x94c33889651982 0x24020e9c8b304ae) (w 0x19c4129c8cf06ae 0x11642278bb084af 0x19da459c457122e 0x113c24c86b105c6))) (q (q (w 0x2512467c4590926 0x3ac50c4cc1842a 0x1bb46108233001a 0x8ec04e809303b2) (w 0x95c46788b28127 0x225406480e8813b 0x16e42a3853b079a 0x308c2ef85e50e5e)) (q (w 0x25845b289590126 0x122422b8459089e 0x21d2049c9491086 0x16bc0bf81cb1536) (w 0x124c24b872f0a6e 0x25245838093160e 0x7646104093845e 0x18442da86cf0bbe)))) (q (q (q (w 0x1264317870d0126 0x3082049c613092a 0x3a652f81d90dda 0x2c1c4b08b6512b2) (w 0x2cbc0d988948397 0x1cbc4ac854b066a 0x24c4b481cb01d2 0x115c22c844f160e)) (q (w 0x5fc14788748127 0x1cbc29b85af146e 0x124c24b87130cfe 0x2c54178890081d3) (w 0x15044da41cb91d2 0x3a439789610a8e 0x1c4c22b8459089e 0x17f40f281cb12da))) (q (q (w 0x18f42db821514be 0x23a437b823b12d2 0x3a630989651846 0x2d942a58b1112c1) (w 0x11642498497089e 0x21d20e5c53708ae 0x14440bf895d1a5e 0x125c2d585af0a06)) (q (w 0x3c413f428f8926 0x24041ba8a510cea 0x72c4ac828f12c2 0x125c389872f0a6e) (w 0x1a8c04988e9092a 0x252432c809b03a6 0x18420e5c09d0c5e 0xbc418c86db0412)))))) (q (q (q (q (q (w 0x1c14480836319a2 0x3a40e5896d0e9e 0x1bdc24a84970932 0x113c33b809311d2) (w 0x274351896508b2 0x24e32c809b03a6 0x19da04dc7071931 0x24c459409d8506)) (q (w 0x3a61ab8b668127 0x165a049c2570125 0x72e2b38a3918c2 0x126435782e304a5) (w 0x24e48b80930926 0x2a8a0e9c4e90bfd 0xa414c42538a82 0x85418b41f983f2))) (q (q (w 0x24e555809284af 0x2a8213fcb8b0c21 0x3c4279428f8e1e 0x115e0e78232889f) (w 0x9120e3c5bb038d 0xfdc2764459854e 0x124e036825e8913 0x79e003879903cd)) (q (w 0x272224ac7670fa9 0x119c2cc4497803e 0x2ec03544678b2e 0x1e66282892a8933) (w 0x3402421c3e50865 0x21d62e28a1514e6 0x21d2459c03109c9 0xf8466d48758c5a)))) (q (q (q (w 0x19c452643e180c2 0x24c4cd48cf8b8a 0x27e049809e91d3 0x298a480c0931371) (w 0x24c50949178126 0x1f6604987d89293 0x2c9a4acc0931461 0x24c51a495d8126)) (q (w 0x25960498b0c92c3 0x2c5a158c0930561 0x24c00c49698126 0xb4604982d08033) (w 0x3a00bc093002d 0x24c5ec400f8126 0x1a8604986a092db 0x305a4cdc0931495))) (q (q (w 0x24c4d549b58126 0x10a604984289357 0x29824dcc09315cd 0x24c5fe49c98126) (w 0x28560498c7e9427 0x2672088c0930221 0x24c198499d8126 0x28660498d208663)) (q (w 0x19b2518c09319dd 0x24c506466d8126 0x24e0498a00941b 0x15ca3ccc4c70f31) (w 0x1822500c59b0a42 0x7241194a358d16 0x8241b18328946f 0x29860b081249497))))) (q (q (q (q (w 0x298e02080430651 0x2012539c68f013d 0x18bc3544aa18032 0x12cc4e84aab8d16) (w 0x18bc50f4ae785da 0x206a583c3ff0d16 0x2c3600b8019001e 0x2c4600b80190781)) (q (w 0xfae1f583e908c2 0x254258ac4a30b29 0x6a58bc6270c46 0x2c9e00b800f0032) (w 0x3c00b80191045 0x2f6628485b09717 0x17b25fec3031991 0x945fe4c1787d6))) (q (q (w 0x96371822b0c1a 0x182a5fec00b110d 0x1822630c6310d16 0x27a423c611108e) (w 0x88c5164c7f80ca 0x33ac4b28958945b 0x1aa406286aa9933 0x33264d58996818b)) (q (w 0x3c00b8019102d 0x336e00b886e99a3 0x33be39185810e91 0x27a690c49b0831) (w 0x1d4a697c1b5034a 0x1aca2c0c7230b02 0x1c8459f4d4985da 0xcc61158330967f)))) (q (q (q (w 0x626a6c053082d 0x336a6a7c7210e46 0x17b266dc00f0032 0x38c1e14d518062) (w 0x17340f68d1081c7 0x344619b822b05f6 0x354e69684830e6d 0xfca0c4c1890b2d)) (q (w 0x2c0c42643f38e1a 0x2eaa6aac039007a 0x64467b4bab891a 0xcac371884699ef) (w 0x28e439b83630cf2 0x1c7c2b3822b0e1a 0x1ce26abc91b11ee 0xd4c5984d598e26))) (q (q (w 0xd4c4834b3195e6 0x35761ae88829ab7 0x20626afc35d1141 0x3540708d6186ba) (w 0x37419c8d6387e6 0x359e2b3873e9acb 0x35a61ae88971132 0x223a6b2c12b1ac9)) (q (w 0x23da6b5c0d501c2 0x35be4458d6d86b2 0x211a6b2cd6501ba 0x31fa15ec3c7057a) (w 0xf42794847807e 0xfdc4484c7f8072 0x234a6b9c89f1ae3 0x17dc3644d759ace))))))) (q (q (q (q (q (q (w 0x24cc2b384ec9aef 0x165a6bcc3bb077a 0x2d126bdcaf30742 0x165c2ca8be7015e) (w 0x15046bd4d7d9a5a 0x14040bd83989af7 0x8d40e4830d0da2 0x1fcc19684030572)) (q (w 0xce417d810f0a1a 0xd7406e8898846b 0x36066b282351aff 0x35fa6c1c35d1131) (w 0x36066c08d858e1e 0x159c33a83a11911 0x1c3c11a4d819b02 0x37444b42359aca))) (q (q (w 0x36260728d8786ba 0x37444d4d819b02 0x36066c08d8b86ba 0x51e2cb81471af9) (w 0x8d448d85670976 0x245408e87130a82 0x27ec6c0891d106a 0x17044bf4d7d9b02)) (q (w 0x8d66be8985046a 0x35f411a80e512ed 0x1afc1cb8500846b 0x2edc44543978972) (w 0x1cec52585fe9afb 0x292e27686bf0d86 0x140460a80e10789 0xcb42018d3b0ac2)))) (q (q (q (w 0x1c3c2868a2119d6 0xbec11a833f1aca 0x360607285169a77 0x35fa6c4cd7b1b11) (w 0x34ee69d8d890ace 0x36260f681fd1045 0x36360f681fd1071 0x34ea5e0cbc11205)) (q (w 0xe5c26c4d3b8256 0xd8c06e888b0a86 0x143419689190806 0x8d419f870f0a0e) (w 0x35f21cbcd6505f6 0x144c48c84bb01ba 0x34ec1cb891b1b02 0x38400d43978256))) (q (q (w 0x1c3c51080d50a0f 0x6a69dcd81067e 0x9926b2c1ed03fa 0x359400d82230c76) (w 0x34ec03480d501c2 0x4ac1cb8235067e 0x8d62b38d7a8257 0x27a132c0e11021)) (q (w 0x7ac12f82cf05ba 0x248c06e8d5e859f 0x3042095c12b05bb 0x126c2cd43978aca) (w 0x34ee1b389049823 0x16626bdc9db172d 0x159c2774d818162 0x8d469d8b309b1f))))) (q (q (q (q (w 0x2cc45e0896e9663 0x17fc3618ad89663 0x1fcc1048d5d0c3a 0x1c3c4dc83f501ba) (w 0x240a5e0c12b021e 0x2cc45e08d3b86a6 0x18d42194b318672 0x16dc68a4bc187c6)) (q (w 0x2cc60728b309a2b 0xe640bd8d1d09f5 0x222c48c82b90a86 0x37407287f3065a) (w 0x4ac387810f05f6 0x24626c8cb310672 0x374072888b1792 0x2cc46c88bc99236))) (q (q (w 0x36461ac889a9663 0x2cc46c9c90701ba 0x26e41f983c29663 0x227a6cac70d021e) (w 0x3c46b14d9786ba 0x3946cb8d951ad2 0xce406a80dd01c2 0xf0a6b1cb310256)) (q (w 0xfcc06a8d6981c2 0xce4386810f1372 0x1c4c2a0814687e7 0x20d448a811d0976) (w 0xfcc48d89fb0ace 0x2cc40958d631242 0x27ee6c5891c828f 0x43c4dc4147828e)))) (q (q (q (w 0x2cc6259843a9373 0x298a227c44f1495 0x292e04a80970732 0x41c09980c31291) (w 0x10e41f38a1d01f6 0xcfc31c8a2d0876 0x159c22740fb80d2 0x362e30a8d6387ee)) (q (w 0x358a598c63b1661 0x186c2274d638c36 0x113a6b9c8911ae6 0x38a227c61b07ee) (w 0x358c4a840e381ae 0x2ebc6c64d9592f6 0x2ebe104825f03b2 0x2b363f982091599))) (q (q (w 0x42c67a89ab175d 0x2b3619f80d5159a 0x2b3444881931295 0x36546bf856701ba) (w 0x2b3631b8613067e 0x2ebe4ba8adf12a5 0x18dc566898712fa 0x42c4a48a2e959b)) (q (w 0x35fe19f89ab05d6 0x206c40b8d8b1009 0x28cc0fe81ff1b12 0xbec5668d7f04d2) (w 0xc32566c33f01aa 0xbec19f81ff0dd6 0x26e45258acc9b17 0x4ac0a3833f0806)))))) (q (q (q (q (q (w 0x3c45108506959b 0x253c4bc83f71606 0x26e4566898312e2 0x4ac0a3833f01aa) (w 0x3844c645078806 0x113a566c1ff0c6e 0x35ca6ccc567067e 0x159c4a5819301ba)) (q (w 0x366619f8d991ae7 0x2b346cc8baf130d 0x2ebe36586d51b0a 0x361606e81931121) (w 0x1b2c5d78d650619 0xcfc06a82fb0a0e 0x28846b44507828e 0x2ebe19f810f1372))) (q (q (w 0x35fc50381fd04d1 0x3ec17d833f0c76 0x292c5d7840501f7 0x4ac0a3833f01aa) (w 0x10c1e04d658a0e 0xcfc4f58a2d07ce 0x18ec06a8439140e 0x3594387840501c2)) (q (w 0x141e09581470a0e 0x27ae06e8aa71131 0x8ac5258cf31991 0xcfc07285070e1a) (w 0x2882283c2fb028e 0x17419f88230252 0x281e6ca89868253 0x159c19f844f1b09)))) (q (q (q (w 0x28b45da890a945b 0x28b617d895906c6 0x28b44ba844f1295 0xfc0948567067e) (w 0x2db2094c06900c6 0x25e44c0861507ee 0x28b64c18971129e 0x26e40238d8b0252)) (q (w 0xcfc28380690806 0x4a606a812b028e 0x1b2c36a80691599 0x25bc4f5894c9497) (w 0x159c2278d7293d7 0x2b34505881a959b 0x28b419f8a0713d6 0x1a402e80471496))) (q (q (w 0x4a406a870f0d96 0xaf2094c1470a0e 0x33cc083809f1a22 0xfcc11589590fe6) (w 0x18c07281290e1a 0x4ac283803f00ba 0x17617d8147067e 0x159c22780fb1225)) (q (w 0x20dc5d784051236 0x35402e8921123a 0x3ee0958147067e 0x247407d870f1791) (w 0x1c3c4dc40fb80ba 0x244c2018d631236 0x4ac49080fb00d2 0x17448e8147067e))))) (q (q (q (q (w 0x3ec1f98d5681f7 0x24740a3833f0256 0x17616e80e500ba 0x7207dc4270805) (w 0x1e0c3f887790592 0xeec2b581030efe 0x295401c84910cfe 0x264c6a185ff05ea)) (q (w 0x4a610a89b704ae 0x4ae1b5836711b9 0x203a0a3c2071159 0x4a215ec20703ea) (w 0x17f21f9c61d06d6 0x230a213c6c90e66 0x232a283c35306b6 0x2342399c8d7079e))) (q (q (w 0xf5c2f0495986b6 0x19e4104860a9373 0x23141ab88f693d7 0x28b60568d80940f) (w 0x343412b8d43166d 0x1e7a525c2150c3a 0x1e7e30686070392 0x23da566c20f0489)) (q (w 0x7d40a34b3786ea 0xe401d8316828f 0x2ebe138889c96db 0x189c0948aa31b2e) (w 0x360c442850d1122 0xdac2a0823506b6 0xd7408e8887112e 0x3746ae80dd00ba)))) (q (q (q (w 0x3944fd80dd1ade 0x27ee36c8cfe8253 0x2f2602e80dd110d 0x1ce42b0867904fd) (w 0xc6c10486c114aa 0x206a13fc70b062e 0x9fa664c1f5040e 0x9fe1ff8b3b01e2)) (q (w 0x17fa4dcc1e51371 0x33fe07884f907ea 0x9fc4488aa3175d 0xfcc2b08885113e) (w 0x19d4579835b1b06 0x37444188970a82 0x4a408e8bc906d6 0x2c416543f386ba))) (q (q (w 0xa8432e83188597 0x3744454675853a 0x2e0a5e4c3f3175f 0x8446314d57842a) (w 0xc640c8818309ae 0x165435f871b0e3a 0x150c39d8a550b2e 0x95c6a18cfe8307)) (q (w 0x2b4a0c8c2150c3a 0x318e2e286eb040a 0x23146318aa3123d 0x248413f891306be) (w 0x15842b3891b0322 0x20d448789150306 0x24642a1805d11be 0x271c1fa8ba48307)))))))))) (q (q (q (w 0x64610a861d0c02 0x22a45e48b370305 0x4a402e83f311be 0x12ec25f81028253) (w 0x4a607281288307 0x1da213fc353114d 0x1a042418815093e 0x127e39685e487e7)) (q (w 0x149a4e9c9d30e75 0xfdc65245278982 0x4a46c94b378c3e 0x124424786b48253) (w 0x1e0c1548778974b 0x136435f81830e72 0x7fc1864783974a 0x282c6b54ba5868a))) (q (w 0xe94058859a9793 0xa84165419b8336 0x622165c3a50b36 0x1e0c18d41898ad6) (w 0xdac0cd81890632 0x337 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522247922920652841),(3,14942159955973048942596),(5,106115087179830),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(14,468400752277372933),(18,609136625549169268745078964393),(19,1026937276964839561),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(46,9371954901326381654134),(47,8560248627436069265541),(53,756688309946753156),(54,900803498022609028),(61,4482927558662444386088048768786577),(63,8707732492637753811089),(69,14942214005766452543494),(73,69823399088026170202333318),(77,77077323008161509486805144),(78,1067481769849749549),(79,95668115996806),(98,130857723297937),(113,117111344349337),(116,128657491853357),(121,63170211452542002473017369),(123,1764762774112797123438590556241924),(125,128108541304969),(129,10256777031044749778962),(130,10256777044239291965458),(136,74356059178275094559613072),(140,819742003801809042),(141,119686534117683002794442758),(148,76775054551657472173531254),(149,100064081485887),(151,13423091849),(157,10404391531424638001170),(160,481942341511651369),(163,1031424381300129846),(193,10256772556582583205911),(196,572010485164548127),(200,549710667369599468961834393641),(201,436900846606229533),(205,21103887997606946430912129405378822150),(207,10872922196),(227,3726467505962992566307),(229,477900472245684997228256264279),(232,75566940623001156505100451),(233,292185285143130405016711774231),(243,163421384845592134983488684036),(249,1058471818326024355),(252,1062946280693899397),(261,454896001111892003),(270,10847144907794660253730),(271,831925025987217026776547139600),(281,819750800968704162),(282,4686004472810408943681),(283,1035927981531660455),(284,1035927981531652258),(297,55531847458889),(299,463904850170945558),(305,860218),(306,1144003376062808190),(311,77077323039615229226311705),(312,15504023725),(313,126454709665820),(319,11274821672),(327,7932955736791659724953),(338,499956736397221924),(344,105015240040582),(350,1031416684718735400),(357,151101489668520391712111645869582424719366),(359,455614226734465457947457683590),(360,869292046472691846),(361,1346637318593495086),(366,139650862882942),(379,4501537032622934736915),(380,4501537032622934810643),(395,34088551759894),(399,4584265330580503260802301173243940),(404,855785096552431766),(408,609136321915757308587025834118),(422,8707696465490606268571),(444,572022027821768727),(448,22541666271237),(449,2555776747748960717202868393869318),(458,139650863194294),(459,572010485097603104),(475,89070240825411),(480,887298196832829572),(481,109412279795844),(482,950348591616016516),(483,1022406185653944452),(486,2150185509078721673959301611405318),(488,7342272559683012468761),(492,11953868503918762827780),(493,11953940561512800755716),(496,574474001664461018863875989637),(501,1053968221517553861),(502,1026937276964864197),(503,954875284611965060),(504,125358017413317),(505,151102985252886795056965713345359145844742),(508,179226167279687),(509,179227241021511),(510,179227241136199),(512,14362935495),(513,15436677319),(514,15436792007),(525,572010484828954679),(530,74357129229057803381031049),(531,2576158204948905274243567503949862),(532,869290396399935622),(535,8523427196880540057658),(545,76774906833566600851537992),(548,53332488216599),(550,14942340130748496445506),(551,455617247499271786557034127433),(552,923326993851793540),(555,819750801170038951),(556,3837206520499544596516),(557,986377388634980484),(558,1058434982672908420),(560,128657491853447),(563,53332622811168),(571,130857454641328),(577,33551602663466231138893870),(580,4353895523839958990921),(585,4056937535863762914958918949142660),(586,12064467880474358890500),(587,193140409339130255956431208457),(588,756693258285949060),(591,468429892825415716),(593,1513254010118275088),(594,1513262256791060496),(598,130855642439825),(603,1008921229187940496),(610,14647120165776485146642),(636,999917878962077846),(639,923333042709495965),(643,1409089),(659,4501428942933745917978),(670,572010485097168925),(678,126454307012667),(685,123160135106716),(686,995415378645057565),(687,130307497607226),(695,12913153249393756520478),(696,12913288357932669026334),(697,12913288357382577635358),(704,9408947493956786774206),(708,1008928926708973726),(709,1144037465621479582),(710,1144036915530088606),(713,436901396898586646),(736,6510272597),(737,14499618279578013556770),(747,4501537039771236974642),(757,1108014716520554662),(760,1062977070777794724),(773,1071984270166769830),(775,8781690628810659405990),(805,900808995714433052),(806,1148553157863170223),(814,572022031244574771),(822,1067479020399337635),(826,4686004453566807679023),(832,1648378493627318318),(833,1648386740300103726),(834,531457195313979417),(841,9408965512754416304303),(842,1148555359436677295),(843,1144045712696983726),(847,604186980938614244832480403494),(848,77077323026163812831330438),(858,69826371108926),(917,6494042138999314997388),(921,8412616112100734443564),(926,468414498119122961),(927,51682885672982),(935,140203706269886),(936,1825580282690812405835944039596036),(938,8449383495615464489004),(939,14352044320389790793794),(940,14499438098204019703812),(941,1044961020786180269),(942,71032730632416633300484259),(943,14647012050793696116740),(944,160627567726412864958653021312499385942020),(945,14794766178158820032578),(946,14610172612439680614406),(947,15089733908562725355524),(948,15089787958356128956422),(951,3350793),(952,3219725),(953,14351918195407746891782),(954,14462598659850004201478),(955,3187039),(956,14794640053176776130566),(957,127558718169251),(958,3763523139640452431888),(960,3252503),(962,3350807),(963,54432000286788),(964,3219739),(965,7248552021),(967,3984965149814021595204),(968,1947304459941199242945950717706246),(969,3318049),(970,3350817),(972,1031445275377049801),(973,247607956756579826726766428164),(974,127558718357677),(975,609136625549358428175966994597),(976,3252519),(977,468429893160771625),(979,3350823),(980,3219755),(982,2150158270771006118228631549427716),(985,3219773),(986,572024230268117079),(989,3350845),(990,3187055),(992,2555776748051376657561661292544006),(993,89070240825351),(995,4686022498755132506159),(996,3252549),(997,16376070209),(998,3837386668332997222408),(1000,3252551),(1001,3285319),(1003,269902968788186869195566759980),(1004,97318390186118),(1005,14610298737421724516418),(1006,3837138964855463813125),(1007,14499618272979467206722),(1008,15053020595190753755202),(1012,3318097),(1014,3285357),(1015,391847256132993049),(1016,14499438109751106387972),(1017,1107986124788408470),(1021,3318111),(1022,89070240825423),(1023,22542136057861),(1024,531454995149824019),(1026,900808995714924616),(1028,774708206148550700),(1031,756693807639068712),(1032,1144003375592931454),(1035,1026909785281298532),(1036,729668911339962396),(1037,1035916984536039526),(1041,963859390498111574),(1046,100063477383175),(1052,954852191243370580),(1054,126456052408487),(1057,70125667490469417988964485),(1059,905319193217540233),(1061,604183656060523895077528502472),(1079,729666712316706840),(1082,40878710350326970631920519491712385170),(1095,864780198695960640),(1098,1053962173263609884),(1110,819744202422255670),(1113,9003002018649834406021),(1124,423386199433338905),(1127,8560329707623531749549),(1137,1053962173800874068),(1140,1013405584475791494),(1149,1053966022694354972),(1152,1013416030708703366),(1160,8707894651364685938852),(1163,106114751643782),(1171,11145265872909527110849665386693454350641667293188),(1172,92369178460297),(1173,8449599696438547857609),(1174,67103352950441143751065734),(1176,1044941227764793508),(1178,3286111874179291240596150509764612),(1180,1148547663124029610),(1182,1026943871617933408),(1184,1148547113166889158),(1186,69822948237350),(1188,74355727132375418508853392),(1196,116559775957057),(1198,9408852909017017884806),(1200,1148524020670529670),(1202,1148522920622030982),(1204,869299743725060230),(1206,106115154313350),(1222,604184865318429938479321612420),(1223,423386197889835030),(1224,391858252256043033),(1225,4058752127206357917737),(1226,8412616068120403681338),(1227,8523224525002375504008),(1228,609131789255712046175146475545),(1229,4361195967071038955705380956799110),(1230,77077544301524303486173242),(1231,9076798003793328914582),(1232,1582191373794258791636246970105860),(1233,8707894628271988703377),(1234,38387305919409498479984711),(1235,486445391383207977),(1236,106115624206505),(1237,97318121750662),(1238,13422362689),(1239,8707917141872414662796),(1240,127558718603437),(1241,212947450041573385342862540804),(1242,71335257415371104779002013),(1243,463904850171019305),(1244,3837377684775725506565),(1245,106115624181920),(1246,3837170490052855488520),(1247,53332622442525),(1248,9003069581441411858596),(1249,14832058476),(1250,1049448671051579432),(1251,4058752127205888016406),(1252,77078245412911491317088390),(1253,5839167517),(1254,126457260343401),(1255,9076798002144061595846),(1256,70125851980432551737630896),(1257,35893517124252781412683822187927814167),(1258,35667370430758769427669033),(1259,5071152112789361013399245108461742),(1260,9076798002144061595798),(1261,1099004218328064201),(1262,1004372544080232558),(1263,9076770979996407218326),(1264,9076761955202013356184),(1265,2150158270771006118235229424582662),(1266,4686022498754260066359),(1267,1040457421293019305),(1268,1071984268623225001),(1269,1044962120431427623),(1270,101715093749800),(1271,89070240825402),(1272,954858789118541908),(1273,9003033546046450606276),(1274,1026913634846801964),(1275,53332018757661),(1276,129208120172745),(1277,999917878962077875),(1278,97318120980524),(1279,869289847181066376),(1280,866596112242180292797012377630),(1281,4353900032388126613551),(1282,5839167556),(1283,12886310976),(1284,15369437347),(1285,134152768004259),(1286,869292046204256390),(1287,8560158545546373832840),(1288,7121271975400382447766),(1289,58337460022478833164984454),(1290,869295344739131526),(1291,869295345141883030),(1292,1148524020200898694),(1293,255045572327589054522597621764),(1294,574469467638996418572978274436),(1295,77077802695573816066187432),(1296,9076626847213192241302),(1297,8560320698775009566884),(1298,1044941228033253512),(1299,8523368657784919367830),(1300,1044936280230928520),(1301,9003074085041173471428),(1302,53332622581777),(1303,65288746528717261757423752),(1304,9408708773486836031622),(1305,8560118009301034098824),(1306,9408947490659057287334),(1307,819750800968704165),(1308,572024229395619902),(1309,9408852905719020109974),(1310,9371810715761507786807),(1311,1148555358832877758),(1312,1148555359034204350),(1313,9408708773487305965718),(1314,1159744929389318345341210996211433194479747076),(1315,9003074085041038721187),(1316,8523395679382683590806),(1317,38387748668284466287271977),(1318,8707908163813708046537),(1319,9076798002144061079635),(1320,69822948237334),(1321,1148545462288375977),(1322,69825297104947),(1323,499958389490360388),(1324,572022030170857527),(1325,50583239729157),(1326,25692736069540179337207812),(1327,59380540940324),(1328,283744370790965256),(1329,104465954168967),(1330,1148545463832068286),(1331,1099007517265797316),(1332,14295515194),(1333,1108014716520554694),(1334,7047448965910344532108),(1335,869295894494970001),(1336,869295894494945425),(1337,1148549307223376006),(1338,1040457422299799716),(1339,73752924596188818204934349),(1340,1004400035360940166),(1341,628911625031406149845175746576),(1342,1582191373794258791633498526580740),(1343,869299193029795985),(1344,3800358072196287201288),(1345,64874877435911),(1346,1040457422434017446),(1347,74356870835014338048475289),(1348,40134926082070),(1349,15704875175),(1350,436884902143983641),(1351,8707786537483153735837),(1352,9076653869361651851427),(1353,1062963874759049385),(1354,455615133428830169469295992983),(1355,73753182900152593737392292),(1356,17047535735),(1357,40134926139417),(1358,13221199957),(1359,436889298781052953),(1360,70730204146716229030150216),(1361,55531511914569),(1362,468429892288544804),(1363,454916894383218717),(1364,53330676228118),(1365,1148547662855405769),(1366,7969961829224420925593),(1367,486445391383535689),(1368,50583374045252),(1369,17047142519),(1370,968375087236694163),(1371,1099008066954502308),(1372,125907034849449),(1373,6174728277),(1374,74357461157846844609806505),(1375,1062977069167222960),(1376,122610177499282),(1377,4353927054535982620742),(1378,139652271947804),(1379,47832447057945),(1380,129756332163183),(1381,436899746758762521),(1382,3837386664484236722211),(1383,391847256133091353),(1384,6174711859),(1385,9003042556540749619285),(1386,1582191373794443236556237485244420),(1387,8255144021),(1388,6510256210),(1389,14757827656764711682078),(1390,55531042127945),(1391,55531176370249),(1392,17046683713),(1393,3837359656632314044433),(1394,1067482319874031792),(1395,70125851980432551267803281),(1396,35667370430758769427931209),(1397,30238247641096),(1398,70125113957525223174881433),(1399,47832447000584),(1400,860279345967980594),(1401,69826907979838),(1402,531478088451285062),(1403,905324691513983121),(1404,134705677983913),(1405,4949492321115697447297210518143141),(1406,95668115996730),(1407,140203236565190),(1408,129207650459860),(1409,531472590490353686),(1410,67626139820100),(1411,9408879927316784357544),(1412,3800421139085892444185),(1413,65289927187904618030112904),(1414,1053968771273293926),(1415,1144019316632174650),(1416,8634058123378244501636),(1417,860244157367992361),(1418,101553347939368097936900112),(1419,125357748199465),(1420,1076482915011870838),(1421,8560284664479895593158),(1422,205521622862499596563317391364),(1423,1062975419295539364),(1424,9076798002144061104275),(1425,454914145604116517),(1426,869291496448458905),(1427,1053965472738410592),(1428,1148547111555825837),(1429,106115624206369),(1430,1148544912532775088),(1431,106115221528736),(1432,7969898772230621503624),(1433,14362787959),(1434,117653918883898),(1435,35667112131296943449382950),(1436,423386197889835033),(1437,8523395679932774949014),(1438,6644531285),(1439,1148553160682168510),(1440,139650796011665),(1441,1044961020786090153),(1442,1582186419313723367543556622385158),(1443,29620711947609596695445539),(1444,83018027180057),(1445,7969885235041178214486),(1446,1148547662922703024),(1447,1044961020786090148),(1448,130856716443824),(1449,8191327264457341984921),(1450,855784546460819582),(1451,70125113998062017867710609),(1452,1148541614803312841),(1453,74356870862036485904154771),(1454,8523710556),(1455,486445941139071012),(1456,3984965149813551734820),(1457,3837377677628564643910),(1458,67077457846357),(1459,128657491853370),(1460,572022031244836955),(1461,3837386668332527419400),(1462,4161200135),(1463,1148555359705112759),(1464,130300315967573),(1465,75566940623006105717063858),(1466,4353823444802960932889),(1467,1744450644276205706123557501714436),(1468,4353854987594686193689),(1469,8560118005452542083217),(1470,8781695141208057897161),(1471,4058752127208035762198),(1472,968391031162069145),(1473,4353927054535982620710),(1474,9408708773487305949344),(1475,1053962173263740972),(1476,2576059158259343650326785458044932),(1477,1053962173935091798),(1478,10872922136),(1479,999917878961684551),(1480,3726625148994528288776),(1481,134152768037027),(1482,6789163018732611969033),(1483,1053962173263904832),(1484,6174711827),(1485,382836206641291283),(1486,3837107435809445978117),(1487,1582191373794443268086383283216388),(1488,53329065615377),(1489,2576128492272046993798200480104454),(1490,1099004215106543769),(1491,468429892288585764),(1492,463926291654434857),(1493,30830265051100522454581254),(1494,2576128492272047016320048250077190),(1495,105563384447004),(1496,128657491853377),(1497,8412679162495584509989),(1498,572010484828979259),(1499,53332018872349),(1500,1053962173263822902),(1501,3837377677628564643848),(1502,74356833941526190629372056),(1503,609122116668086099922378760200),(1504,8449581680390435315910),(1505,262470492148165809933201719312),(1506,119688341966159519812812806),(1507,204807),(1508,9002875900265128730688),(1509,9076653868811559428119),(1510,8486466100308254302237),(1511,2576170576490284032236265043787782),(1512,40878588658345829868817308748528033828),(1513,9003074084491283243209),(1514,6510305365),(1515,9003002018649968648388),(1516,8302034750498034753696),(1517,1053962173263708200),(1518,9076843046387409870887),(1519,531476438915391558),(1520,572022030372134943),(1521,819722210310119483),(1522,69827176611919),(1523,572024230804463647),(1524,74356907868128918665347224),(1525,572010485097603098),(1526,6376087637),(1527,52228950056985),(1528,52231164649497),(1529,292768063391211537),(1530,572022027821768729),(1531,14462679751585358856222),(1532,696387),(1533,12913153249393488076830),(1534,106115086336028),(1535,50583642480708),(1536,118780872892251644050915394),(1537,3837233542096906035205),(1538,59929558425677),(1539,619044377583409274917980520580),(1540,5704917069),(1541,101553347930352102320373776),(1542,2147688455),(1543,4353900032386247475235),(1544,114905475416096),(1545,3837251552646923583513),(1546,999917328065290387),(1547,604185469892033728732838142116),(1548,35736879570961),(1549,34636764012569),(1550,1098979475155296314),(1551,10872922170),(1552,134153372098724),(1553,486445941138989091),(1554,118479416146543790589607942),(1555,1013431976714641568),(1556,22541934731281),(1557,1013431976714674336),(1558,3837125451857222836232),(1559,7248568412),(1560,436896996301971481),(1561,140200686051494),(1562,6161744005855139651654),(1563,53332622417945),(1564,40877614981350712323733611348555407368),(1565,71334740861516989100040349),(1566,71635348849802178288959628),(1567,468400752277348360),(1568,3837377657284981891077),(1569,6494037635399687618700),(1570,6494037635400023122053),(1571,1044936279962468485),(1572,604186074244249558057103949956),(1573,9003074083389556687011),(1574,807172572763133262769930436646),(1575,14831755346),(1576,35667149065317487313469462),(1577,19607695129203419520865495694713159684),(1578,65965048824849939653355528919397318662),(1579,26939712741384),(1580,9408938480160462266546),(1581,564532698138107373520033136656),(1582,486445941139406916),(1583,2150158272886700134573121592303632),(1584,1148544911861424294),(1586,802215371997000541179077722137),(1587,973056536625205464232729034756),(1588,6174711875),(1589,100067571695670),(1590,6510313551),(1591,774708205208305692),(1592,125905154703388),(1593,257510570782376071020819980296),(1594,3837283095438648746009),(1595,123156174733340),(1596,148379895306585960579731324446134734209028),(1597,3837251568591855493145),(1598,436879402505281544),(1599,64877494984711),(1600,531472589483565078),(1601,1031430429821206556),(1602,1582191373794627758048966672064521),(1603,14905257468874591666192),(1604,53332622876704),(1605,38387896044061079367925786),(1606,4686022498755333808183),(1607,116561118134331),(1608,436900846606229529),(1609,463904850439495721),(1610,12013568058),(1611,468429892288323589),(1612,631423775762676315617599103120),(1613,125906430869677),(1614,4353895523839958917142),(1615,1071983718397567139),(1616,2048768509300306193827614299308036),(1617,2555846082063747991168796903096350),(1619,53332622319625),(1620,140204511649951),(1621,1148555359906701527),(1622,486445941139349572),(1623,1148524020201087152),(1624,7248511061),(1625,140204243247326),(1626,6174761045),(1627,125907034775597),(1628,69823915659915026832359586),(1629,531457195314110505),(1630,1058442681066487971),(1631,77077212341178725563400278),(1632,572013781484757033),(1633,74357424408490929508909206),(1634,139648446742587),(1635,17046929534),(1636,1035953819450753126),(1637,1108014716453175462),(1638,1148553160010981566),(1639,70125113957525223174865041),(1640,1053967671761666148),(1641,7951019038277249810684646955024390),(1642,1148555360443310255),(1643,1112518865903722660),(1644,66498890031626627358703748),(1645,1053962173263577112),(1646,1747441190741540880),(1647,125355198021660),(1648,864780199434272832),(1649,1044949476518174896),(1650,9076653869361651925139),(1651,9408668240540568248489),(1652,53331682893849),(1653,1107986675685277831),(1654,75566165760667020611002522),(1655,1148553160883396823),(1656,69826908110942),(1657,9076626847213796245663),(1658,4353895527688249614374),(1659,436900845800628241),(1660,572024230268092503),(1661,604184865318240770800217260165),(1662,1098978926339104932),(1664,574464631308560197744541761668),(1665,1144042962843959422),(1666,463906499706937385),(1667,9371846778646071795783),(1668,941344691298836612),(1669,140204578537530),(1670,4685936917165052977193),(1671,628947897897692317117173514372),(1672,76775866384050297014395043),(1673,328785314934104086),(1674,56631627194409),(1675,9371972910221762240575),(1676,1744480360882367976155257424183302),(1677,8707786537483153784989),(1678,14160724053),(1679,1148553160145223870),(1680,941309501624582152),(1681,70428378556213192811683972),(1682,7379517314305567694857),(1683,13540261456164526620678),(1684,184665178586136593),(1685,436871705521209361),(1686,572024230804963375),(1687,869290396399902854),(1688,140203504943294),(1689,6510256196),(1690,53199119402182096639008866),(1691,486445941139349577),(1692,59380406591561),(1693,14227767361),(1694,122608365330550),(1695,549494686386659373),(1696,274854729019128883985483579438),(1697,54429986775078),(1698,7379517340147044098102),(1699,1026937274548166740),(1700,1062977069368483985),(1701,125907034775718),(1702,3837283095438648746001),(1703,140204578537635),(1704,9003056068993060470917),(1705,2576168112700570624422408457125954),(1706,117655663714311),(1707,35667370430758769628995625),(1708,69826908110910),(1709,15033172033),(1711,139648446742593),(1712,729668911339962433),(1715,572010484829167638),(1717,105563989155904),(1718,12885426205),(1720,7379400247656378327068),(1722,64683877601354501627150358),(1723,36876591429803774273183794),(1724,963840147165290563),(1725,604185469781339749092511187008),(1726,7084252339178356490304),(1731,116558500888641),(1732,963863240063991894),(1734,954856040809250900),(1735,4686004472810408919062),(1736,123155772080187),(1737,15033639008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479892,get4 s2479892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247a3c1c6151585 0xd145e486eb154e 0xd7c51488c4954f 0x2a9c48980690c76) (w 0xd744434aa7868a 0x66a561c8df01ba 0x2db456c85410d8e 0x66e561836b023a)) (q (w 0x1740cd8aa7175d 0x361c48c405d8252 0xfc45eb405d80ba 0x176072805c8253) (w 0x2f220cdc62114ad 0x2a9e37683f1868a 0x268202ec05d1b25 0x3541324ac380a6))) (q (q (w 0x2f261a28a0b04cb 0xb72631c0dd1141 0x159439d405d80ba 0x2e541d242dd8e3a) (w 0xb2c39c4b95824e 0x329633d821c8597 0x1faa67fcca70249 0x103c251805b0ede)) (q (w 0x166c09380ab1812 0x1fac58a405b89ba 0x16a3b7c7691746 0x24ea58ac127003e) (w 0x178e1df83b90bc6 0x104c20c861b07f9 0x30263f88c528827 0x223406c80e7076d)))) (q (q (q (w 0xade15b89ae9abb 0x21a20c4c1890595 0x304435742cb86a6 0x19e42a08b650cb2) (w 0xb040cc87130e72 0x304602e82cb151a 0x128a6b1c36710d1 0x344c2514d659536)) (q (w 0x1da43c087eb020a 0xdb41b7836b178a 0x2e642cd84691742 0x6645b28be50b82) (w 0x1cba3f5c5410e26 0x196c3974d138cc2 0x66460687ea9ad3 0x92a3f5c367114e))) (q (q (w 0x358a6b7c0550c4e 0x1fae02e8c110fd6 0x150439d848f0311 0xb2c0cc8c0d0e26) (w 0x2aa20c4c35b0476 0xdac5e28781020a 0x49a082cb9906de 0x166c0828bc58156)) (q (w 0x1c4c5f282350332 0x21a40cc8c0d0a82 0x1743f5818906ce 0x133c08a84fa820b) (w 0x8d633886b28313 0x4121b3c0391a31 0xfba082c731073a 0x7d4523402d805a))))) (q (q (q (q (w 0x25145ee873887df 0x4160828d5a8fd7 0x228c10181f1101d 0x7b40fe8808948f) (w 0x2af2523ca4703ee 0x7fc15e4abd8e1a 0x2f7625d8488857b 0x30461dd83bf0bf5)) (q (w 0x2ab268cc0dd113d 0x311c6804aad8da2 0x34061118260988f 0x18ec4d58ccf013d) (w 0x333c1138260999f 0x9226b1c63b1356 0xefc2ee4d7380aa 0xaa42414d7f8772))) (q (q (w 0x12442478cf89b03 0x3c5504cf992b6 0x19643544aa1802e 0x2a1e3878a869b07) (w 0x492689c5491a25 0x3744444bcb9796 0x2fb462f4d8586a6 0x1fc418d4c5f97e2)) (q (w 0x10408b809e9b0f 0x31ae17d8c6a822f 0x2cfa159c2b308ad 0x1c1c67744578e0a) (w 0x16063838580967f 0x6221f7c6eb07dd 0x18a446741898e1e 0x33be37f8cf4919f)))) (q (q (q (w 0x2eaa598c0671661 0x1bac5d24bab807a 0x2f7637f8bdc974b 0x921f0c63307c1) (w 0x1c3419840258db2 0x1b6619f8c988663 0x355a167c013059d 0x8ec00246198c32)) (q (w 0x32661008cfa800b 0x328267ac70d1a21 0xd746c24ca1877e 0x266e531899a99f7) (w 0x292a59bc6ff166d 0x12441f94a4b8df6 0x1dbe636876e87e7 0x186236cc7090db1))) (q (q (w 0x18845b046198e02 0x64638081909a23 0x57c0ae8a550635 0x362e50588189aaf) (w 0x242c484842f11f9 0x36564238434885f 0x301a6a8cd511319 0x2b3a6cbc00f0032)) (q (w 0x125a32ec6fd0cba 0x48c6568d37032a 0x1c7c5f14d998242 0x19842ee4d9b91f2) (w 0xf401d85fe9b3b 0x186c30a89509b3f 0x368e67d82ca9b43 0x21ba6d2c3531111)))))) (q (q (q (q (q (w 0x2b0a6d3c0ed01b6 0xcc1e04ac3809a 0x18ec4d58a328067 0x27062e389c09b53) (w 0x3f432e89eb062d 0x27ae1e984148cbb 0x2062260c4c109dd 0x22cc66c4dab81da)) (q (w 0x32066408ace9167 0x274e38f89d314a1 0xe923f5c6fd0fd5 0x3f46404dad831a) (w 0x36be33785e69903 0x12963b987e30949 0x36c6332865f0fc1 0x2b3a6d9c66f0be1))) (q (q (w 0x2fc4944db585e2 0x2fe1f184390866 0x24a62338cdd0b31 0x2b5266ec5671671) (w 0xc6418d821b0432 0xbec19c828e9b6f 0x1f7c5fb8d529b73 0x1a45144bf797ca)) (q (w 0x44004886e9b77 0x36fe31d86b09b7b 0x2ffa6e0c1f709fd 0x1cb426e4bff8a7e) (w 0xd1431d8dba9b87 0x36ce1ef8db29b77 0xb257dcafb0bd1 0x5fc54d402d88fe)))) (q (q (q (w 0x18d400288fd08ff 0x307c2e4877b1892 0x8141a9888901ce 0x1bac269811d0ce2) (w 0x2222624c35d0a0e 0x141c3bd8353183e 0x371431b827e9b8b 0x2fea13fcc4906ba)) (q (w 0x317c3fc85491576 0x163c60c8bf10ef2 0x1bc43898be5020a 0x3dc3968c229893) (w 0x3de3118bf91576 0x18841e78dc31a6d 0x31261528c4897f3 0xe8409080f706cd))) (q (q (w 0x325c1b5836f06da 0x17721b6cc190c46 0x2ffc65085e118f2 0x2bcc624873886df) (w 0x2fda1b6c5db06da 0xaa433e831701fa 0x358a2f0c7390cfe 0xd4c60f467d866e)) (q (w 0xdbc2ed831e9833 0x2e64397827d197a 0x23e4418853711f6 0x23ec2e78c971a26) (w 0x23a43ec872a863f 0x140d1814f1893 0x134c08e88a7063e 0xc7e17e81f10026))))) (q (q (q (q (w 0x97c130863b00d9 0x317e00683370446 0x3664363872d09b1 0x2fc43898be50636) (w 0xafa63cc6f115e6 0x5f404f82790442 0x19e42f08c7901e2 0x2bcc39c856117e2)) (q (w 0x317c09588dd072a 0xe7408e815300e2 0x98c082858f0e62 0xd4c4848d1311f2) (w 0x8ec009871304fe 0xb7c65e80190a3e 0x1bc428381f109fe 0x88639588e88257))) (q (q (w 0x32f447d812b029e 0x4c0f8831f05be 0x2f9428381051832 0x9fc48486f10e26) (w 0xdba095c35304c6 0x2e64397863f06da 0x2f94082853711f6 0x1c4c68988f91062)) (q (w 0x98c13f8909192e 0x312215fc6f106a6 0xafc00281a30296 0x229c60c801303e2) (w 0x1bc408284d3023a 0xafe09583530a0e 0x23f425a8067018d 0x196413c8d3715fa)))) (q (q (q (w 0x4f40a682990522 0x13fc16f8cbd0032 0x52c11040c783ee 0xb7c60c8013018e) (w 0x98c09582bf03ee 0x9fc08283531212 0xd746d285070de2 0x4163898be4818f)) (q (w 0x278a095c5611191 0x301a09ec933109a 0x52e0738cdf0dd6 0x88607380d91021) (w 0x290213fc6f517bd 0x6c457e42bf86c6 0x2c2447e8c270346 0x1a3c344890b11f6))) (q (q (w 0x15843a6874f0e0a 0xd7418fc8891192 0xafc1b188dd120a 0xd8c51f42bf86a6) (w 0x10d447e436d8ac2 0xf2420483f5008e 0x3f45588991024a 0x47428c89050976)) (q (w 0x32441b6849b09a6 0x241c0cc85410b36 0xafe1a982bf11ba 0x1d343a5857f14e5) (w 0xc3c1c180a106db 0xbec1b180c716aa 0x23fc41882bf0e12 0x1cfc52089048813))))))) (q (q (q (q (q (q (w 0x17861b1816102ca 0x1a244d7867316cd 0x1d2c666807105ca 0xd74283888906da) (w 0x2d542f084090536 0x1c2417d8363018e 0x15843a642e5857e 0xd8c17289071922)) (q (w 0x256a15fc2bf0e12 0xdb624682e597be 0x2b8215fc353057d 0xafe15f8409818e) (w 0x1b4c36e8a3b1985 0x1a3c47445e18af6 0x346a426c74f0b5e 0x21324c8c6730fb2))) (q (q (w 0x1782426c4ab0aae 0x1d3c426868b0082 0x20cc4264a3b8af6 0x28ec48288c90ac2) (w 0x2374685835d1112 0x20ce15f836306a6 0x28ec51fc35d1111 0x26442834a3b9a16)) (q (w 0x1cfc07883331516 0x222442685610afe 0x342c51d890506ba 0x31c5aa87210da6) (w 0xafc1b183530dbe 0x37041a443339066 0x141c3e588891067 0x1b341ce8d0b06ba)))) (q (q (q (w 0x213615f811d06a6 0x1d7c12281dd1211 0x23f43f382a713b6 0x1540b284a30706) (w 0x2e64644859b009e 0xcdc4538c390ffe 0x15041cf82630f96 0x342c48384630332)) (q (w 0x31c41888ff11f2 0x1b3436f86db06c6 0x213418782bf0da6 0x31e20483530666) (w 0x306a09ec95b0279 0x123c1b642bf82b2 0x118400b8d968667 0xe0c2ab8c2a8707))) (q (q (w 0x33b21c1c7490d12 0x146c2d64461899a 0x7dc67e46d3984e 0x11841c146df85f6) (w 0x1a3c1c988e902e6 0x5ce2bd87071956 0xe4e33786350d51 0x1186028804b1b6d)) (q (w 0x1f9e257857b17b1 0x105420b83cb0949 0x16162c2874c894b 0x3202426c067086d) (w 0x351447848e98e06 0x28ee23081269323 0x1772539c4b31525 0xfec5814ae187ae))))) (q (q (q (q (w 0x2f66375898696ab 0x95a5f2cc2f0bbd 0x2c5426e4c1981fa 0x306e0cc8b158a82) (w 0x1b2c0228501109d 0x2fcc6294c278da2 0x9bc3a64c2b818e 0xc7c4824c3986a6)) (q (w 0xd4c0a18c390e0e 0x3f40b98904863f 0x3644f780130242 0xd4c64a88dd073a) (w 0x23ec34789d69873 0x13fc659874916ce 0x312636889d78286 0xc7c13781f7073a))) (q (q (w 0x311262fc35311ba 0x317c61c807314da 0x7dc06383a50582 0x29b61a988dd063e) (w 0x275c1c1852b0da5 0x3644f7801302e6 0x9bc0fb84d3023a 0x31220b9cc9511ba)) (q (w 0x9be46e826f03ee 0x5fc13780e702e5 0x237418f839d14da 0x86c24b417386a6) (w 0x6140ca83170246 0x30e407e8a051612 0x1c1407389051216 0xc7c0b986cb0e0e)))) (q (q (q (w 0xd4c46e88ff018e 0x306c48341738476 0x5ce1a9823b02e6 0x2b5459682571215) (w 0xe9416082c5095e 0x6165f988ff11f2 0x4740bf8c4f0009 0x31c5f98b1d09a6)) (q (w 0x61410f8906832b 0xdbc1e788fd032a 0x1b0417a82f31a26 0x30246158b1d0fca) (w 0x2fcc3758909192e 0x5cc1a488a70f96 0x23e447f82630dee 0x4741a988dd1062))) (q (q (w 0x5ce28380c7073a 0xcdc60f82231729 0x120c2c0c703ee 0xe4447d8afd0362) (w 0x32ac5208cb30d1e 0x65638481430af6 0x3dc48486351b89 0x23fc54d812111fa)) (q (w 0xe9416287ff17e6 0x241407bc353018e 0x4740c288a7032a 0x5cc283814309a6) (w 0x11c091418586a6 0x288467980f1059e 0xbec19b8c1f0446 0x14dc0ca8b348437)))))) (q (q (q (q (q (w 0x4740c2817f000a 0x1c2410d88a709a6 0x6161a9850702e6 0x2aa407b8bf106cd) (w 0x32440cc8bf311fe 0x2a3416285411732 0x6144838353018e 0x50c1a9821b114e)) (q (w 0x5cc384830f0a0e 0x5ce1ae8da481ef 0x9741f740f781ee 0xe7408e8832830b) (w 0x2a3a0cac1730f96 0xe941608673060e 0x342c0b987cb018e 0xd4c07b86cd0a0e))) (q (q (w 0x142ab8906818f 0x229c063817f0332 0x5cc68581950dbe 0x1b34269811d06a6) (w 0x31ba063c0f70a0e 0x1c404f40f781ce 0x31c2044195935e 0x13cc2918570818f)) (q (w 0x8ac630421b89e2 0x98e1f58dae843f 0x18ec0fd83e3169d 0x9be1818b5a83f7) (w 0x1aca162c0db148d 0x31c4ac42cf8cde 0xd740758884863f 0x1a0a18fc31f06b6)))) (q (q (q (w 0x29821d2c4911a4e 0xcd4195415982b2 0x186c2ff440985f6 0x17224bc6f507ee) (w 0xcaa295c1b71a5e 0x9a20e6c1c9039a 0x2dca134c1ff0c6e 0xd5c48445718e42)) (q (w 0x1f2e2838a068dbf 0x29d40fa82070785 0x1bb41628c209067 0xf3c3108aa4858b) (w 0x8d631b823491f7 0x13bc27681011755 0x114c22f867691ff 0x3ac1af888a8cef))) (q (q (w 0x36c44781f1118a 0x1c1451a4959805e 0x21824ebc631135f 0x15fc6984a0781d6) (w 0x29062b384f2946b 0x225a530c4b30d61 0x1c546b44a6d833e 0x364504888e951b)) (q (w 0xc741558c84951f 0x2aa610a82570c32 0x10da58ec61f1ae5 0x13c0914b35817a) (w 0x85410881651756 0x13c4464831d159e 0x2a3a5a7c0fd0976 0x1c8c6bd4a8f81ce))))) (q (q (q (q (w 0x10025adc6db0e42 0x158464e44f589ea 0x2e5638c86c896e7 0x274a5f8c71f1919) (w 0x269c48f49d386ea 0x1a4a5f9c8a91242 0xf7458846938e42 0x58408143e587ca)) (q (w 0xed2081c31d0632 0x13420b4b11836a 0x278c3ba849d0eb2 0xe246dc404d95c6) (w 0x133c08484fc95c7 0x18c40128abc8213 0x14ce2998ac0804b 0x43c5c08a2101c5))) (q (q (w 0x2a5a071c33f0e1e 0x1c142b84a978b8a 0xaac07f804c8ae3 0x16fc2de8d43063a) (w 0x2bd430085690d8a 0x8541fb8b37092e 0xd9a026c6270dea 0xdba2b4c77d042a)) (q (w 0x338255ecd13079e 0x81406c8ad30b92 0x2c41254ac18dd6 0x2bd60cb804f0b36) (w 0x1dbc5d181871911 0xa7c22c4b378a82 0x2bd459b82a50e72 0x2a3455e836f0bb6)))) (q (q (q (w 0x247c3118c971a26 0x1744358b991582 0x243c49186f10e26 0x15042c78835122a) (w 0x328a02ec0eb1232 0x61c2ca8bd51576 0x2f545e144598b36 0xdbc2ed8af508b2)) (q (w 0x11662a086231732 0x18d406c83ef19c1 0x21ac22c891f1583 0x246441a8915121e) (w 0x174398865901d6 0xbe41b74b379226 0x175638c85d50bb6 0x52a59bc0dd166d))) (q (q (w 0x36466b83ef060a 0x2a3c102863516b6 0x50c41b891f0dd6 0x3ac64b89188297) (w 0x198459b4b5b8c46 0x19640a5865b16b6 0x297202ec91300ba 0x2b6444784490382)) (q (w 0x296c073830f0246 0x8ec435834900aa 0x2a3c06c80dd0a82 0x2af20a5c0eb1232) (w 0x247c64b87291732 0x243c02e86270296 0x24642a08835122a 0xa2c6b7405d81d6)))))))) (q (q (q (q (q (q (q (w 0x2314435814b8512 0x244a394c0dd00ba 0x198c48f87291582 0x17632c805d118a) (w 0x174075878b1231 0x1ca64de8a4480bb 0x2916334866f001d 0x297639187211619)) (q (w 0x1ce432482d304e9 0x1c4c4a2820d069e 0xb4e1ba86fd05e2 0x2a3e10181f11035) (w 0x27c0388c3d00fd 0xbf41394ac185a2 0x38440d4b37861a 0x34641ae892096b7))) (q (q (w 0x306e075889e9813 0x21fc063897506ba 0x242a490c9211812 0x3742a64c0986b2) (w 0xd54485454d9216 0xcd45c988d906ab 0x2484075889f0dda 0x307e07680db1036)) (q (w 0x120a40dc0ed1035 0x1ce45f68c2b854a 0x1c7c1ea81410e76 0x188c4c58a99154a) (w 0x23644c383630712 0x28240ec81cd117a 0x50c59b8a0b1726 0x24fc00a800d01de)))) (q (q (q (w 0x25d43878921066a 0x9ca61cc54d183e 0x242c61c8c3d86b2 0x31161ab88d89873) (w 0x2e64624ca8d0f59 0x145f681c10a6e 0x344c44f81af04e6 0x188c64b8af306b2)) (q (w 0x25d44b3893f10b2 0xd8c5ec854d183e 0x1c6454c885b12d2 0x24841c4898b1216) (w 0x285444f4a999872 0x216c4908a99117a 0x30241394a999812 0x313e0a180ee9873))) (q (q (w 0x3419a826f183e 0x2484387854d1872 0x266c622454d9532 0x242c2a6889f035e) (w 0x102461c822d022e 0x248419a8a99065a 0x24022a6c2fb0e1e 0x266e1d683af05b2)) (q (w 0x236444f80d9151d 0xeba547c35706b2 0x216c204822d1202 0x311254cc921066a) (w 0x216c490896905c2 0x2a644b481bb076a 0x2a66490833510b6 0x248454c86cb1841))))) (q (q (q (q (w 0x17044ba4a8f951e 0x25f41ac889f01d6 0x2a3c61e454d8a9a 0x28322a6c54d1306) (w 0x2a3e1da83af070e 0x1d7a2a6c54d1215 0x150c5654a9987ae 0x2d6e5048b5a9597)) (q (w 0x332260fc7191215 0x261c44f8b3701b2 0x36c40d4b3797b2 0x23641aa889e9037) (w 0x1bb440d8b9301d6 0x206e383874a86ab 0x260c2a18b2313ed 0x7745cf829b1202))) (q (q (w 0x5fc4b3893f10b6 0x188c2a688f3192e 0x91416083ac9203 0x30a40908a7d1202) (w 0xebc0bf8967127e 0x15344798623192e 0x24061aa8975117a 0x175422c8af51711)) (q (w 0x1c6455e8b651a26 0x1504546890b1732 0x240444f81b31306 0x216437b8623192e) (w 0x15344798967127e 0x22f41aa8975075e 0x1756604889e88b3 0xebc22c887f0356)))) (q (q (q (w 0x116417483ac88b3 0x240642d899a88b3 0x1d5c2b9837b0f8d 0xf6c3e287770ee6) (w 0x2ac07c801f08ca 0x2b5c2cb8acb081e 0x49c09089f717aa 0x139c1edc5430dee)) (q (w 0x21644808983179a 0x15344798967127e 0xd544ba83af02fe 0x2d6a207c459166e) (w 0x261c207887f01aa 0x12842cd440f88b2 0x15ce5cc87ac88b3 0x1dde2ea80dd10fd))) (q (q (w 0x17665b285d909b9 0x24fc42c820d1891 0xd8c363831912ce 0x2a346c047c58dee) (w 0x29c44b047c78e72 0x1f1445e87c71316 0x12f41ea83d70632 0x216c26c84dd0d8e)) (q (w 0x2e6460f8363127e 0x302444f840f0dee 0x242a3e2c54d11e6 0xf5c26d490185e2) (w 0x16ec2dc80f50f5a 0x216448086c90636 0x307c1b18967127e 0x16ee29f85490dee)))))) (q (q (q (q (q (w 0x32b43318b2f11b1 0x260c0d985bb09aa 0x23cc20787c50a82 0x302444f87770a9a) (w 0x16ee0d983b4881f 0x16ec4c185410bb1 0x103c31188bd05d2 0x103e60f8c09113e)) (q (w 0xd56207835512e9 0x2cda14ec29d0ef9 0x2d621aac3551812 0x26a207c7e712ba) (w 0x1b5468f409b8a06 0x3e40c081208bb3 0x1dde0c58d288dab 0x48415f815b131d))) (q (q (w 0x17843a6415b81f2 0x2fea15fc7070af6 0x190434088130ff6 0x25d4002853716ba) (w 0xd6444f81b301d6 0x1a1465d8af30e72 0xd0445e834310fe 0x163c2a688f30dee)) (q (w 0x242c60f84e706aa 0x2842b484a48bc3 0x3c407a82bf12c2 0x1a1465d831b0632) (w 0x273404d805512ea 0x262c207840312a6 0x259c42d88590bc2 0xd0445e834310fe)))) (q (q (q (w 0x139c1aa858f0dee 0x1534479890b05e2 0xafc5a489528137 0xd8c1ba898b081e) (w 0x21fc42d890b0136 0x23cc1a088bd0686 0x2d7204dc3550a9a 0x103e29b82bf8cb2)) (q (w 0x12961b18901159d 0x15442ab8a351619 0x6cc1d886a1122e 0x26c4be84a510b6) (w 0x23cc1aa834310fe 0x1fe410d44a58a9a 0x227a10dc7791756 0x3f445e8777094a))) (q (q (w 0xd0c43f809b12fa 0x153447983550682 0x1294544821a894b 0x21646da837106e6) (w 0x1bdc1a088bd12ce 0x26c4be80fd0b1e 0x23cc1aa834310fe 0x86e485898b0a9a)) (q (w 0x25f407e8a511215 0x23cc1a1887f0136 0x26e1aa821b0a9a 0x86e32c8c1f0e5d) (w 0x15042a38c1b12e9 0x86e04d89830436 0x9ca1b8c0eb12e9 0x114c10d82e3136a))))) (q (q (q (q (w 0x9ce2ea814308aa 0x126c3538b2b0b31 0x9cc46c44a58ac2 0xdc2139c90b06ae) (w 0x206c2b0897d1192 0xd541a1887f1a62 0x1a2452e854d11e6 0x105a1b8c273161a)) (q (w 0x1df456a89530092 0x834309849b0966 0xc6435586af0142 0xe9c4b08acf0636) (w 0x2c34344837106c6 0x86c4b3893f10b6 0x32ec34282f104e6 0x22f41a1887f1216))) (q (q (w 0x153447986f70682 0x654622437186aa 0x216c1d3838d0716 0x12943a745699216) (w 0x1a3c252c6ab0d5e 0x31122f0c3b10852 0x15a42f086a185c6 0x86c42d837108be)) (q (w 0xd5404d89831216 0x108421684f886e3 0x1abc0d78421896e 0x15a635083b10d56) (w 0x2d0435584210d5d 0x158433c8569074e 0x2bcc39c80f112fa 0x262c1ba8a51176a)))) (q (q (q (w 0x1bdc04d898306e2 0x23cc139821b06aa 0x175448587190a9a 0x198c0f18be48137) (w 0x1da2139c6230437 0x120c2a2859b032e 0x20542b2856b07e6 0x1c7c4f243558d02)) (q (w 0x1c5c29d872e86e3 0x153631a8a4c8843 0xc6a04dc09b1241 0x198c688456986c6) (w 0x178617185e08bab 0x29fc697864d0db1 0xcec1748b850e12 0x1a9e2868b0a8d43))) (q (q (w 0x43c3538a171a5d 0x6414046d980d2 0x2540468afc8eef 0x3ac6b0477d812e) (w 0xcd444780c713e2 0x31ac3f98ceb1b7a 0x4c00480410022 0x25c04a808d0086)) (q (w 0xd6440c47c5905e 0x4c00480110fcf 0xcd441747f38efa 0xb8c1ab882a8ff7) (w 0x213c51c88530b76 0xca41b187f30e1e 0x1c7c02080430ff6 0x1f143be870910be))))))) (q (q (q (q (q (q (w 0x3ac40c45bb905e 0x31c1a889f10ff7 0x223c04683391b7a 0x298c00980110012) (w 0x1c2404a85bb0732 0x20bc04b877d0f8a 0xe661b88afc86a3 0x13e442745bb90be)) (q (w 0x64c2a185611576 0x10444780dd1032 0x39441c801b008a 0x64e00980110012) (w 0x10455d8b4b0b2d 0x6ac40c8543008a 0x64c1a1813302fe 0x20e400d803f0082))) (q (q (w 0x4c008800901ca 0x232407e85928327 0x1f160cf88188b27 0x240088c310b26) (w 0xe6240ac3510026 0x23404b83510dee 0x1c1c2dd4399812a 0x25c04a808d13be)) (q (w 0x10427c856106a2 0x150441c45bb808a 0x24008801b0b76 0x1b4427e45bb8026) (w 0x2054427481b8d96 0x24008801b0b76 0x1bdc00981931b7a 0x1f9c4f745bb86a2)))) (q (q (q (w 0x20560cb859a8fcf 0x1f12415cd1d1071 0x240088c311576 0x2fa2417c3510026) (w 0x10400889df1056 0xc3c02280130012 0xe6442f482b86a2 0x13e42b0882b0e0e)) (q (w 0x114020882f109e 0x36f400480110036 0x64e2dd80130326 0x1f121ccc19719fd) (w 0x139c28c84d31862 0x64c00480110036 0x14661a880131b7a 0x2d745f58db106c1))) (q (q (w 0x66441d87c1026a 0x1edc3c68769031e 0x65c01a82a70ef2 0x15045cc8187108a) (w 0x209c1c089a0826b 0x4d41ab880913fe 0x2400885411732 0x10c01f883b0026)) (q (w 0x61c0cc883706a2 0x141441c8197108a 0x36f428c884f0326 0x4c00480110036) (w 0x6c0c787c4826b 0x134c00480110026 0xc6c18e81350a3a 0x36f41a886f70326))))) (q (q (q (q (w 0x2a1442d41358026 0x18ec133438190ae 0x10c01f834105d2 0x325c54288568b77) (w 0x91c10a8a7d10b6 0xd44021883b108a 0x188c30e83808f8b 0x16f460043818086)) (q (w 0x1f541fc85ff0d86 0x92414f87690eea 0x211401a89b7042a 0x922415c3511076) (w 0x26846298ad5053e 0x2a1442b8c9703ba 0xe043e2882b10b6 0x20e45ea85bb104e))) (q (q (w 0x20ec42284070a0a 0x213c37b81930086 0x20dc0c381970a32 0x24008801b0332) (w 0x4d408f835101ea 0x147209ac0131b7a 0x63c40c813501d6 0x64c00480110036)) (q (w 0x26a09ac0131b7a 0x99c1b1863108c2 0x209c1a082e90756 0x20ec4228a9b024e) (w 0x210409a8043007e 0x146442781930a0a 0x4c1a886f71b7a 0x2a0414e82468087)))) (q (q (q (w 0x6fa14ec0551ade 0x254046804301d6 0xe0602a8b6a8087 0x14042b08c370ff5) (w 0x114020870b08c3 0x4c00480110036 0xdac51d45bb898e 0x20ec422870710be)) (q (w 0x16ec04d846106a2 0x4400d80450082 0x36f426380130012 0x210409a83510dee) (w 0x146442781930a0a 0x4c0088009111e 0x1cd430c40438086 0x18d44138857136e))) (q (q (w 0x10da2ddc3510c76 0x292404d85bb153a 0xfc02084d90972 0x126c2b08541008a) (w 0x1c1c68e85008b77 0x166c2b085bb1022 0x11402085411912 0x147409a8519109e)) (q (w 0x6c02188390326 0x10e00980090022 0x6c02186c715b1 0x4d600980090022) (w 0x14439c867f1269 0x48409383110096 0x1b0400980090022 0x16ee1a882f505e6)))))) (q (q (q (q (q (w 0x26c2dd818f0ff5 0x141428088410e16 0x15ac09a89f1098e 0x6c02280410ac2) (w 0x36f40c980090022 0x146442786f70026 0x23404b83510086 0x14144f84135812a)) (q (w 0x12c00f884109b6 0x25c04a808d0246 0xdf41888399126a 0x6c09a8d2d0e76) (w 0x36f40c980090022 0x146442786f70026 0xbd417986c70d82 0x118209ac3510086))) (q (q (w 0x20443838041098e 0x27c40228519109e 0x36f4363813515b2 0x4c00480110036) (w 0x25404680970086 0x91405482468087 0x10c06e8818811b 0x10e00980110012)) (q (w 0x44021835913dd 0x2aea021c0130012 0x1b4c02140958a6e 0x23242b084e709a6) (w 0x6cc1a880131b7a 0x272c40c80dd012a 0x10c00480110026 0xd745c68818812f)))) (q (q (q (w 0x2404b888f018e 0x4ca04bc0130022 0x10428581b90686 0x10440d403f807e) (w 0x4462740a9808a 0x213c01f800909a6 0x202209ac043012e 0x2c3c33183b105c6)) (q (w 0x217c42083711a72 0x215c2b0857b0a12 0x1043758c270152 0xd4404b884f0dee) (w 0x4d440c80430366 0x2a600480110026 0x1f7c05783cb0825 0xd3c0288649024e))) (q (q (w 0x1de428481371082 0x1fe427c87d10f12 0x2fb415487f70fea 0x2fc45fd80f50ac2) (w 0x29444a2837106ea 0xd402082f10d0a 0xd4442786f7008a 0x163c422883b0e26)) (q (w 0xfc6de877d0086 0x4d40218097109e 0xe0a01ac8370026 0x32fc28086e50dba) (w 0xd4408857b0e0e 0x213c02280410152 0x206402181b3012e 0x240088013026a))))) (q (q (q (q (w 0x296442f4009906e 0x142c27c85610af6 0x213c00480c7103e 0x1bdc0228041012e) (w 0x1fca004c04306a2 0x260098009033e 0x1aa2008c53f1969 0xd8c64940138cd2)) (q (w 0xfe314809a806b 0x100a020c9970135 0x17cc34b40438be6 0x1462f98404808b) (w 0x26a04bc5c50135 0x181404d40a98b96 0x64e345809a826b 0x26a1a8c6070135))) (q (q (w 0x182404d43838c1a 0xf2e305809a8733 0x8e2201c6110135 0x17cc11b42398be6) (w 0x10162f9883c846f 0x26a209c62f0135 0x1c3404d44618c56 0x16ee2f9863c8a33)) (q (w 0x26a2e2c6330135 0x18c404d45cb8c5a 0x181e385809a8c0b 0x26a304c7050135) (w 0x173404d422b8456 0x180e301809a8b9b 0x26a305c6870135 0x1a3404d460d8d22)))) (q (q (q (w 0xffe1ff809a8c23 0x26a117c22f0135 0x8a404d4225844a 0x8c6118809a8453) (w 0x26a314ca270135 0x29d404d462b950a 0x18be596809a8c5b 0x26a318c5f31399)) (q (w 0x250404d463395f2 0x1a1e49c809a8c7b 0x26a345cbd10135 0x2d3404d468d993e) (w 0x1a5e5e9809a8d23 0x26a360caff0135 0x2adc04d46d39952 0x17ae2f5809a8e0b))) (q (q (w 0x26a385c9f90135 0x299404d470d9972 0x1f165be809a8efb 0x26a3f9c9c90135) (w 0x267404d427184e2 0x1a5634a809a8ff7 0x26a40dcccb0135 0x292404d460f8c1e)) (q (w 0x209e50f809a903f 0x26a049c0930135 0x233c04d482b90ea 0x20de59d809a905f) (w 0x26a1f0c3e10135 0x2aac04d483b960e 0x2106515809a907b 0x26a22bc4570135))))))))) (q (q (q (q (q (q (q (q (w 0x33d404d43318662 0x1e7e3cf809a908b 0x26a07dc5f301f5 0x197404d484f93ce) (w 0x214e535809a8cbb 0x26a3f5c7eb0135 0x26bc04d421f843e 0x21664eb809a90af)) (q (w 0x26a419c8330135 0x17cc5f94025804a 0x15c62b8809a8be7 0x1d3a04dca970135) (w 0x213242dc68f0716 0x3582426c63b0966 0x13da42fc0c7033e 0x2f9c2cb48758a0a))) (q (q (w 0x2ff446f487f8ad6 0x325c0088572913f 0x15439481228ae7 0xfe460747299852) (w 0x233e1578232917b 0x29e204fc009013d 0x2448b48d98012 0x1f6600487d891e7)) (q (w 0x2592480c00912c1 0x24158490b8012 0x245e00489688563 0x1142490c0091259) (w 0x241e244518012 0x1176004845c878b 0x116a496c0091439 0x241e3445b8012)))) (q (q (q (w 0xf0600483c0878f 0x25b2168c00905a1 0x2460349358012 0x24fe00489aa9273) (w 0x1fca214c0090851 0x2450947f38012 0x254e0048a149283 0x1fea4aec00919b1)) (q (w 0x2450c47fb8012 0x25960048d0e92c3 0x28324b3c0091461 0x2404949698012) (w 0x25b60048d2e8127 0x22ca198c0090661 0x2466748b38012 0x25f60048da892eb))) (q (q (w 0x65233ec0090cf9 0x2401941958012 0x260e00489d28067 0x14aa1f2c00907c9) (w 0x24560452b8012 0x178600485e0930f 0x1b62350c0090d41 0x2454746d98012)) (q (w 0x91c14282488013 0x5ac060809e850b 0x2942060c3af055e 0x42c194416b81fa) (w 0xed417689168217 0x1a861c486a09317 0x265e0128063122d 0x266e30986150d21))))) (q (q (q (q (w 0x4ca4cec96d0265 0x161404f49ab80c6 0x18141e545859202 0x27260c98748935f) (w 0x23ca084c3ff0211 0x36c41941a5834a 0xbf417f801a9067 0x18240c9874a8037)) (q (w 0xfc04b8856939b 0x275e1a38aec93a7 0x1a4c3478477164d 0x279e2e483c693cb) (w 0xba457b89170049 0x241a012c22b0676 0xabc51b49ef86ae 0x1b4c47987f293e3))) (q (q (w 0xbc448346d399aa 0x24023f9c363136e 0x6d64b083ad036a 0x3ba4fbc2f11729) (w 0x3400a830d0dda 0x100a006c34105fa 0x89442c49f98cf2 0x181449848598b9a)) (q (w 0x288a506c1ed044a 0x13c3b24a138c6a 0x235250acc550492 0x82449848d593de) (w 0x10a40a7872a93df 0x23bc4a289848e57 0x1c410482231202 0x39c00d829103ae)))) (q (q (q (w 0x1cac1d58b930d9e 0xd040fb814318ee 0x23546ad891d05b6 0x13743968cac8037) (w 0x3d41a7875107ae 0x3c451088ef05e2 0x49c091801102ae 0x27fc13080470c26)) (q (w 0xd8c00d826b039e 0x1b2c4c0872b0756 0x25c40e08b931412 0x7dc1a080eb18ee) (w 0x50c16d893710a2 0x21ec46a8d5b123a 0x6e483871901ba 0x55e30383ff17d1))) (q (q (w 0x226c0e7c359120d 0x1c8c2c2401b8036 0x161616d89a883af 0x285a020c9970081) (w 0x1cae4b68227152a 0x1cb617183430369 0x265e10787cf1899 0x2a341e785730fbe)) (q (w 0x1364361801109ba 0x19cc5a88c3a9353 0x2c9c28e842d0856 0x160427e869313ca) (w 0x25e425c80f10e0e 0xbc446486c9063a 0x216c48385610e32 0x17f421483f50cf2)))))) (q (q (q (q (q (w 0x1fcc10a89bb0bfe 0x235417181cf1136 0x6c45c861d0de6 0x25c443d80c7123a) (w 0x31c19a891c8857 0x1ffc07a8a1a8b03 0x5fc18e85490a7e 0x10ac4dd86c5167a)) (q (w 0x160447787f3042a 0x226c4af885112ce 0x73c063891d05c6 0x6c45c86f311aa) (w 0x652215c97110f6 0xcd41d58385070e 0x14dc5808b5d0cb2 0x226c00d88b9000a))) (q (q (w 0x23540e7891d05c6 0x6564b8887b018e 0x235469a827918ed 0x260444d8429029e) (w 0x16dc46a82831906 0xa0c1718c831302 0x73c0ca861d11aa 0x241c66088ef123a)) (q (w 0x26144b8887b018e 0x10ae00d88b90856 0x19843e3852505a5 0x2bcc4a28cbb1302) (w 0x14dc1ba827116ba 0x1bc40ca800511de 0x22e446a8283126e 0x241c38c842b0036)))) (q (q (q (w 0x24f464b8c52832b 0x1bdc17882711302 0xe2448088ef0142 0x6544c283b106c6) (w 0x6c45c895f126e 0x21ec063891d05c6 0x25c4483842b11aa 0x253c0798980832b)) (q (w 0x184c209803f0d5e 0x1c8c59389e50ce6 0x18241c586950d26 0x2474171801b1172) (w 0x3ce30888d5018e 0x23bc11883351421 0x48402780f11712 0x22e44af8937024e))) (q (q (w 0x3cc4c287ff0036 0x22e40ca817f0852 0x31c48e889b0036 0x10ac0e7897110f6) (w 0x244200dcd93120e 0xdd43f540f389c2 0x6c0758d90832b 0x15142cd401b920e)) (q (w 0x12442fd41cf893a 0x1504636442b891a 0x275a292c95709c3 0x15042ca458185d2) (w 0x13b4361842a8d27 0x122c30b8b628f8f 0x189c63a4617891a 0x1fce082896a8fd7))))) (q (q (q (q (w 0x214630383ff0705 0x6400b800f0ff9 0x143e287801a90f7 0x6a0d9c1b30035) (w 0x167400d45118a22 0x6c60d8801a8b3b 0x6a0d6c1ad0035 0x129c00d45558aaa)) (q (w 0x155e2ab801a894f 0x6a2a9c5530035 0x15ec00d44ab8956 0x15de2bb801a8af7) (w 0x6a2bcc5790035 0x15f400d457f8afe 0x167e2cf801a8afb 0x6a2d0c5a10035))) (q (q (w 0x12c400d44af895e 0x169e2d3801a8963 0x6a25ac4b50035 0x168c00d45a98b52) (w 0x145628a801a8b47 0x6a284c5090035 0x140c00d450b8a16 0x16962d2801a8a07)) (q (w 0x6a0dcc1b90035 0x154400d454f8a9e 0x15d62ba801a8aa3 0x6a0d4c1a90035) (w 0x68c00d41a7834e 0x6ee0dd801a8347 0x6a0dbc1b70035 0x16ac00d45b38b66)))) (q (q (q (w 0x16b62d6801a8b57 0x6a2d7c5af0035 0x163c2ad401b8b62 0x16262c785888ab7) (w 0x12da2c5c58f0b15 0x163c2ac44b78b1e 0x6fe2c781be8ab3 0x145a28ec58f0a39)) (q (w 0x18dc5a145178b1e 0x14ae048852a8b1f 0x221c9c4a90725 0xcf436c40098676) (w 0xdc637e83708b63 0x42236cc6fd17e1 0x18ec2c041098a1a 0x1bee37d8a408b03))) (q (q (w 0x102244c6ff0911 0xd1c3954041868e 0x1bf637e8d568e57 0xe02131c45304c5) (w 0x1c0c47f43818c3e 0x113e37c844e9137 0xf6a45cc7011b6d 0x1c0455443db831e)) (q (w 0x14540dc85b291ab 0x23cc30886b091df 0x5bc0dd88ff813e 0x9fa483c5ab0b66) (w 0xf2a488c48f091a 0x18845b142b38566 0x24de246848b123b 0xce448a80c710e5))))))) (q (q (q (q (q (q (w 0x24f617d830d1842 0x1aca4a7c57b0279 0x12343e3495f895e 0x16aa3e3c6ff091e) (w 0x21d24b8c5ad0186 0xbf42b8497987fe 0x154c2a787fd10f6 0x15c627280ed01b6)) (q (w 0x7fc10380e51a11 0xf8c31684390866 0x10e6230850f1066 0x1fca2b8c3c90ae1) (w 0x1f1a316c6f50d82 0x1f1a316c62d0c36 0x87c45848338c42 0x3f44b5805511ce))) (q (q (w 0x20cc2798105082e 0x1bd431689630c42 0x256c43989470802 0x122c28185110a1e) (w 0x25aa20bc48f091a 0x41420884b90ae2 0x123c246848b09da 0x12d448045718dda)) (q (w 0x105c31085708c5b 0x12ac2a985aa9303 0x21ec65987f2930b 0x4f430381290a9e) (w 0x22404380831302 0x26142238445087e 0x251c4b184170dda 0x64c59f887a8253)))) (q (q (q (w 0x1bd44b5813d1966 0x20c09486ef0de2 0x111421f8089010e 0x4a620b8985088e) (w 0x256c3a786f50fe5 0x2744385860b0562 0x16ac00d854f10f6 0x26140948413095e)) (q (w 0x1bcc2154129882e 0x4a44c0c6150b6e 0x1bc4082412992c6 0x299c2a7887a93af) (w 0x12bc1f186350b56 0x4a43748417130a 0x3ac0b4813e93cb 0x16b44598535002a))) (q (q (w 0x5639184c90a9e 0x1c1c30d87c712b5 0x5443d8cb30c12 0x1ba44c289d712d6) (w 0x27944a384170252 0x4a60fa87fc802b 0x180209fc9d712d5 0x82411286f30c36)) (q (w 0x39406d8c470ffa 0x101c248848d01da 0xfac2c7416983fe 0x4144b58577063e) (w 0x239c48a88730dee 0x5419b8341068a 0x1ba431b81ff1382 0x25aa0b4c63702d2))))) (q (q (q (q (w 0x20c37886f5129e 0x111421f8089010e 0x122c3f5431f888e 0x1f1c36043eb891a) (w 0x25ac2bd895b0802 0x189c203831f020a 0x5a600a81691162 0x105e294852f09c9)) (q (w 0x21ec2a989f313b5 0xf8c31a8a67082e 0x251a360c6e90a1e 0x5a600a86c102d2) (w 0x1a2a215c5b70855 0x196445888cd03c6 0x64c160893f0fb2 0x104c317883d0c12))) (q (q (w 0x4144b5857f0856 0xc7c0b48963095e 0x26042b846c1802a 0x5a44b186c1128e) (w 0x15c64ad8015063e 0x3f44b5821f11cd 0xfac45884f3020a 0x13d443989471066)) (q (w 0x256c2b885110a1e 0x5a44b1848f091a 0x1fca10fc015063e 0xc7c10f84f58af6) (w 0xf94219421f802a 0x143c2ba83ff0e16 0x9541e54571895e 0x15e443d42558d62)))) (q (q (q (w 0x954308860b013e 0x2cc4219843b07ba 0x956257850f002a 0x5bc43d85530b65) (w 0x19c20e809f082e 0x25f21eec50f002a 0x15e437388b3060a 0xf9429885290a5e)) (q (w 0x184430183dd087a 0x143c3768015026a 0x10f209ac255095e 0xb5c2bc83dd07ca) (w 0x5409a86b1127e 0x954257850f0dda 0x24fc2bf87f2826b 0x12bc09a860b0d62))) (q (q (w 0x188430a88b1128e 0x258c10f86130c46 0x5600a831f02d2 0x16542a380eb1125) (w 0x5600a848f0916 0x104209ac6150855 0x5429241698792 0x10ec34984b0843f)) (q (w 0x20dc086809f108e 0x544ab848f0916 0x10ea12ac50d07fe 0x15f404f88470962) (w 0xaec12a821f0a1a 0xffc31580970f8a 0x9fc4ad425588c2 0x123c2468255060b)))))) (q (q (q (q (q (w 0x255a12ac01512ae 0x245218fc0151222 0x544ab80c71076 0x21cc18f813d0476) (w 0x21c21f844504aa 0x4fc22380830112 0x41637b810487bb 0x133c1e283e110f5)) (q (w 0x18f42bd84f7099a 0x87c284810512d6 0x18ac049822511ce 0xc7c09e860707fe) (w 0x10fc04480870106 0x24542308447088a 0x255c12a8873018e 0x24e1ee88b1002a))) (q (q (w 0x25c2e581ff1aa1 0x95604986eb002a 0x17b2094c2070251 0x2c84094831f807e) (w 0x1044285857b0792 0x25ac43986090666 0x1bdc08283eb043e 0x255c04b848d0916)) (q (w 0x22c431386eb002a 0xcce049894704aa 0xf7637580151aa1 0x189c246848b02d1) (w 0x24c4a382551162 0x1b9c391813e82d3 0x179c337887b09a2 0xf74094816914ce)))) (q (q (q (w 0x239c28c82fb007e 0x25c04986eb0666 0x5449b89568127 0xffc2848432827f) (w 0x255c247836d02d3 0x87c2578413002a 0x12a459a847684ab 0x2cfc3be887b1216)) (q (w 0x239c0c983ff0e16 0x1bd437b896b027a 0x22404380830de2 0x104c2238445087e) (w 0x16cc46c85aa827b 0x33e449b89470a12 0x64c308896b0e26 0x11ec23e86a90d66))) (q (q (w 0x24c4b1801512ae 0x10ec1ff83048667 0x544ab848f091a 0xdb4284830486db) (w 0x123419983ed004e 0x24c00a8957091e 0x104c09f8946860b 0x258c10f83050667)) (q (w 0xccc4b143058126 0x360c2ee43338126 0x251c0c98621079e 0x1adc378813d12d6) (w 0x24c4b1801512ae 0x258a09ec333060a 0x251a09fc093027e 0xc1409e813f04aa))))) (q (q (q (q (w 0x255c27084ae827b 0x251a09ec13d002a 0x1234245813d123a 0x24c4b1801512ae) (w 0x4f6257801a8127 0x1bcc094813512c5 0x260404941298126 0x316c375893c826b)) (q (w 0x21c0418129026a 0x111c222843f0112 0x14240c4801512ae 0x12c40dd801a8253) (w 0x129c0d4801a826b 0x1c8c27d887b0232 0x25ac3a686dd0e42 0x4a44738509020a))) (q (q (w 0xecc0868968827f 0x142403481b90266 0x44c347809e821b 0x1d3c09f86dd09f6) (w 0x4144b587070e9a 0x4a44738341021a 0x1802082c509026a 0x1244246861d042a)) (q (w 0x1fca086c0930de6 0x43445881051202 0x142404986f3026a 0x368a082c12911ce) (w 0x544ab8113818e 0x22c2082c105122a 0x27ec4738191174a 0x31c439850b16a6)))) (q (q (q (w 0x185c62d80430922 0x544ab8105128e 0x22421f8445010e 0x4a604984470106) (w 0x12442468c351a95 0x1bcc30b8c5b0c36 0x21c00a89570126 0x20c044843f088a)) (q (w 0x142c5a94083888e 0xfac086887311ce 0x4a448a80831162 0x24c08289470086) (w 0xb9404986f309ea 0x1234247801512ae 0x27a00ac0930de6 0x87c00a40838352))) (q (q (w 0xd041748cae802b 0x2261ac88dc810f 0x27d2049c00b110e 0x282c11c410583fe) (w 0xe2c1c4834116f6 0x4360ff86eb1202 0x4a643280c71189 0x37409fc0c70595)) (q (w 0x1e8465287de8313 0xaa45fd87f70fea 0x251456786d906e2 0xdd45ae85490d0a) (w 0x87e00a86f105e2 0x184c30a877b123d 0xb9631b877a84ab 0x32b417c802103cd)))))))) (q (q (q (q (q (q (q (w 0x9542db86f314be 0x243c41a885903cf 0x23dc38c823b0382 0x79a12ac2e5123e) (w 0x79e0e0890f106a 0x211446f8b65043d 0x247c12a892303ce 0x13fc5cb851f05ca)) (q (w 0x70448789fd197a 0x23dc38c823b03e2 0x19b40c289b483cf 0x9740f941859412) (w 0x2824336818507de 0x39c0f3888e830b 0x624435812901b2 0x114c69141e781ba))) (q (q (w 0x7c40c283ef1896 0x136c2e98b94830b 0x7ce17886f50976 0xcdc46f8185123e) (w 0x223c47b84d30612 0x62409480d901ce 0x6160f3865901ba 0x247c4f081f311bd)) (q (w 0x6145058a090d96 0x39c44788f71236 0x79c0c480dd01b2 0x14d42c1809e830b) (w 0x534038815104f2 0x32f44da82990526 0x282c36686d113fa 0x364073888f03e2)))) (q (q (q (w 0x3c4528414d8cb2 0x160c491839502fa 0x9e40ea809f18b2 0xa64149814f00e2) (w 0x27f465e89b5069a 0xc2447b82fd03e2 0x39c447833711be 0x19640c2814d01b2)) (q (w 0x62406e812903ce 0x5f602e8556829b 0x120c2c1a30009 0x17445480dd0aa2) (w 0x22a20eac8a909a6 0x1f6414841e780ba 0x68c0d8809f04f2 0x7540a781e7043f))) (q (q (w 0x364073888f03e2 0x223c0f8821e83ab 0x1740a780d901ce 0x5f40c241e79152) (w 0x26414b827d0eee 0x7c465e89b482fb 0x5f40a88004830b 0x7c406e81850fb2)) (q (w 0x54606c80e7111e 0x544339866b172d 0x7540f388a900ba 0x4a40c4814d09a6) (w 0xe1c168414d81ba 0x25040a8c3af076a 0x2a34689857282fb 0x54311854115ae))))) (q (q (q (q (w 0x56c46a8122830b 0xdba0adc01501fa 0x136c65684bf08de 0x5431188c71052) (w 0x1b1418985fe83ab 0x87e104840883cf 0x100212ac1bb122d 0x976427822b156a)) (q (w 0x2dda13ec4ab0b65 0x2514528841b041a 0xc1600a8ad4852f 0x2e7a184c0151711) (w 0x543b24333802a 0xdb600a87da869b 0x22a1cac0150ee5 0x543ba408b802a))) (q (q (w 0xf8600a877887bb 0x1f821f5c0150ed1 0x543ef43ed802a 0x106e00a8762882f) (w 0x113220ec0150ead 0x543eb442b802a 0x111600a8926887f 0x3092223c01513c5)) (q (w 0x54629444d802a 0x118600a879088a7 0x1f0208dc0150235 0x544d0446f802a) (w 0x122e00a8cd288f7 0x2d121e6c0150799 0x54650448d802a 0x124600a8bce891f)))) (q (q (q (w 0x2b0a1b3c01506cd 0x5445c44a7802a 0x134600a87ac899b 0x2f0a1b7c01506dd) (w 0x5446a44e1802a 0x13600a804c89eb 0x1ca21edc01507b5 0x541aa44ff802a)) (q (w 0x143600a8a1486ab 0x118200ac0151351 0x153c5dc4525814e 0x15ec65945318aa6) (w 0x15ce3778ab31666 0xf661ec87c906d9 0x160e30384c712f1 0x27222e5c357114d))) (q (q (w 0xbb41d846038c12 0x182c00946178376 0x18f63e987f88027 0xffc43a84130ae1) (w 0x340a2b8c4c70c0e 0x299c336c5530a9e 0x24aa349c3e30f32 0x305a264c4c90a9e)) (q (w 0x23fa360c6e91382 0x276a373c1bb0352 0x16cc2948d030dd6 0x9a377c4af0036) (w 0x5a42d9843b1636 0x104c28483ff0dce 0x6cc49a4027895e 0x25c00986ee8e53)))))) (q (q (q (q (q (w 0xa3a377c4af0826 0x1bba032c065122e 0xa3e28a89230372 0x2342377c3531209) (w 0x18746a3835b04e2 0x10fa3abc9190476 0x203434047638c82 0x1da669d89188ecb)) (q (w 0x1d323b9c93f0d61 0x257a3bac7070af6 0xad404f47778c76 0x1abc33988e2856b) (w 0x216c2bb85a71652 0xb8c0d4809f0d1e 0x19cc33588e28ef3 0x1e660d983b08f23))) (q (q (w 0x20e23d0c359112d 0xd0c06a80e11412 0xb0c16383048f5b 0xe0458e89bd03c2) (w 0x225a3e0c21500aa 0x6a3e3c3590bc2 0x1e8448147d3896a 0x6a40dd809e8faf)) (q (w 0x1f7e3ec86ae8fb7 0x85430e80fd138d 0x1fce28485aa8fc3 0x18ec3fec12f0769) (w 0x1da449889ff0682 0x7dc48189450412 0xd044b3480d85be 0x240c1ac88970ed2)))) (q (q (q (w 0x2036406897705be 0x1c1c10a8b7512dd 0x142148cd50d2a 0xd6444b872f0a6e) (w 0x1c64391872d10ee 0x246437b82f10f22 0x1d4234ac90306a6 0x177c6458021019a)) (q (w 0x16e43248a570d92 0x374002402185e2 0x8424185450366 0x1b6439783790a6e) (w 0x844106889714a2 0x25dc660894506b2 0x188c1a989190d2a 0x24bc40688b50dee))) (q (q (w 0x25cc48187191092 0x5f21bcc7910a3e 0x225c647817d866a 0x240c2dcc3591206) (w 0xde6338837911d6 0x351c4a582df157d 0x252a34ac5d10c42 0x1c143ce861b07be)) (q (w 0x1a544b986eb040a 0x1e461718c8e8d2b 0x11e415bc2b70529 0x240c3c886ab0d66) (w 0x1e82406c45506f2 0x240c1bc82b700ea 0xf4c247445588aa 0x3242ef85e50842))))) (q (q (q (q (w 0x8140f889731072 0x252c14c81d90406 0x1abc25484790956 0x2034309879108aa) (w 0x118c1bc89031092 0xad60b682b488ab 0xed4231c3430009 0x2d40a780768f23)) (q (w 0xd0414c8b2f0052 0xad20a7c2e303ee 0xad614c8293016a 0x8344b98d470041) (w 0x1b644a282710906 0x21244978cc114a2 0x1782010c8b50dee 0x151401089770716))) (q (q (w 0x1bdc342872f0842 0x6ac475829b10ee 0x50c0be84290366 0x53c48187190fae) (w 0x1e42010c37908aa 0x240c38c80211386 0x11540a788b505c6 0x64c357402186f2)) (q (w 0xd8c48089b7096a 0xec430b877882fb 0x84647445585c6 0x15ec27b40219206) (w 0x1a540a78d468ef3 0x8432c861304e2 0x19e439c8976829f 0x106234ac6ab0d22)))) (q (q (q (w 0x7941e9824b0162 0x1252003c08b000e 0x1fac20c83fd07a6 0x1abc43b849b159e) (w 0x1ce44bb81930e5a 0x129c00388130d02 0x196c18d815d0196 0x104c4a5827112e6)) (q (w 0x181445a820d1976 0x196438c82e30d2a 0xd4c48c814f0632 0x1bdc49788490042) (w 0x25da003c90305e2 0x1a0447187390d0e 0x1d4215880b0a3e 0x9d414a87ab0f52))) (q (q (w 0x834003834f04d6 0x196c30288b51976 0xb8c4b986950cc2 0x1c6432c828304e2) (w 0x841a989190632 0x225c17886f7125e 0x1152003c90306b2 0x25dc1718193094a)) (q (w 0x2464003836306ea 0x8432c890306a6 0x53e3e38454800f 0x330448c89771626) (w 0x19640fb88b506a6 0x1c48182f10042 0xd044db88b482bb 0x8432c82b5165e))))))) (q (q (q (q (w 0x574003890305e2 0x33044bb415d85c6 0x240c2c288b5029e 0x1e00380210cb2) (w 0x323c003836302b9 0x2a4a003c8eb1206 0xb7c130402185be 0x7dc19b822b0c0a)) (q (w 0x240c2dc8006829f 0xebc0d48968800f 0x220aec341075a 0xed213ac9170376) (w 0x24044b4834f8376 0xd5c4814455871a 0x113e2b3844e892b 0x129631d82e913a1))) (q (q (w 0xeb22dcc63b14a5 0x12544684687922e 0x7644f74007800e 0x16dc3798a5f0bfa) (w 0x20c00d46958c2a 0x12bc2bd813510b6 0x6a42be801a8107 0x15f65d08446826b)) (q (w 0x16ba3c8c5770c05 0x4341d947a18a6e 0x1a7a086c63705d2 0x20a2ecc74f0bb2) (w 0x11cc35440838a12 0x28240cf44738bce 0x6c404f469f866a 0x1f1e480874e8f53)))) (q (q (w 0x2f223ebc61b15d1 0x1bb45e4480d8dd6 0x20de2a584dc9067 0x25dc06e88459142) (w 0x20344c483cf1066 0x236a406c83312ee 0x25546318dbb06be 0x14ac4a4480d901a)) (q (w 0x10f2295c6a7021e 0xe92419c63b095e 0x1cf40b182a914ae 0x2f745818cef0bf6) (w 0x1cf61fb85b7079e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,990908476992716841),(3,1736788),(4,106115154387104),(5,106115087179830),(6,7121204410959806038168),(7,128657491853445),(8,745557),(9,1058473471150522470),(10,160630559239966439533585338646578004828166),(11,128657491853459),(12,128657491853475),(13,999917878492004448),(14,468400752277372933),(16,1062963874759024809),(18,905329640255856742),(19,68916704772859192939429984),(22,116561655931021),(25,108312969625746),(26,860244157636468777),(31,15638241382),(32,7121267467952061620326),(33,13423403111),(34,1144045712696524903),(38,255044967753976259272541282310),(40,14362927207),(43,9740061028098951421956),(44,9740205143287027277828),(45,29319845709392280750858244),(46,864777446627999785),(47,8560248627436069265541),(50,532374972536421128723236069513),(53,756688309946753156),(54,900803498022609028),(61,4482927558662444386088048768786577),(63,8707732492637753811089),(65,1148536115969925216),(67,140200686051497),(68,12214255645),(69,1823983139865886726),(70,468396903785332753),(73,12953501750),(74,14831771733),(75,15369789542),(77,9003074083387744747622),(78,1067481769849749549),(79,11678236816),(84,15772442726),(95,574473397201542202150809305240),(96,7121298997548036710551),(98,130857723297937),(99,5704785945),(113,968391030155321497),(116,128657491853357),(121,8707894651364954513572),(123,774708206886027292),(125,128106460422247),(129,688330328327437770552456183826),(130,92919806328876),(132,9076766468696171503718),(133,7010591510957521100953),(134,77077470478514263357128807),(136,74356059178275094559613072),(137,696385),(139,968374536876777616),(140,819742003801809042),(141,14610105065593773359110),(148,864785696656367660),(149,1004350551364132889),(151,13423091849),(154,7969961828124573556832),(157,10404391531424638001170),(158,999917878022242400),(159,10201243713),(160,481942341511651369),(163,1031424381300129846),(165,490932494578032665),(166,105563653054508),(167,100616925159526),(168,869295895434600608),(171,65289927305008105422782566),(172,34636696854536),(173,31133566489229045734383641),(174,106115624149088),(180,70125630574459423805980768),(181,572004985391734809),(185,1278017),(190,5172598814967436902924630859595817),(193,10256772556582583205911),(194,30528955996461941276295174),(196,10536788033),(200,67103352950386161659338793),(201,17114718310),(202,609136625364445089288950341687),(205,499958389288804420),(207,10872922196),(209,88521357631584),(210,106114751668377),(211,88521357598816),(212,106113677910112),(214,88521223381088),(216,88521223315552),(217,106113677893728),(218,1148524020201029785),(219,88520954880096),(220,106113677860960),(221,106113677795424),(223,5940563246247708852321),(227,3726467505962992566307),(229,477900472245684997228256264279),(230,9076653869361651818659),(231,53331481927712),(232,75566940623001156505100451),(233,292185285143130405016711774231),(234,425881902322593325016611627012),(235,9408947483509681143952),(243,35667149065308140458106903),(249,4021845119465507217463),(252,1062946280693899397),(253,1031441426146500777),(261,454896001111892003),(269,468429892758118441),(270,10847144907794660253730),(271,1107991623957405735),(272,139648849649790),(274,92919941062758),(276,96218610196582),(277,100616656707686),(279,100616522457190),(280,100617059360870),(281,819750800968704162),(282,1031438675689709737),(283,819750800968704103),(284,819750800901554279),(297,55531847458889),(298,869299743725199456),(299,463904850170945558),(302,69218382699329952165290086),(305,73753109117679898526916813),(306,139648849617022),(308,1031425481550143624),(311,9076766462650938220691),(312,15369347174),(313,55531511586857),(314,869299743725264992),(318,990910679035936864),(319,51682885673030),(322,468399103009931272),(327,628942758376426354819312910400),(331,172879560624070758934241969925280336232452),(334,17281708413190526589696146536373886992),(338,499956736397221924),(344,12819243169),(345,71939646448133430381445222),(346,8707723487088370548897),(347,8818606645399898136716),(350,125905155538984),(351,15905841244),(354,959372835783278632),(357,10201079832),(359,1044961021591658672),(360,106114751766686),(361,314467599763850286837285593114),(366,572022030372397118),(370,125905692598435),(379,4501537032622934736915),(380,4501537032622934810643),(386,163424709612943488351884935172),(388,314456719431473752424658894852),(395,34088551759894),(399,9003042556542897651814),(404,855785096552431766),(408,7121267468501817434214),(409,163424709612975018497682907140),(422,1783450743219552262),(423,869295894964609120),(424,9076870068534930620518),(426,21103746043025664333762015100636700678),(435,25993897577256564964868112),(438,1783483732595408962),(439,17282012679046653944604089284296753156),(440,69825297080375),(444,1067469671530070100),(448,3800358072196287201305),(449,9076843043636752203878),(457,130857253314761),(458,1751925545827958790),(459,572010485097603104),(460,9076870068534930358374),(466,38085258972452033805811718),(475,89070240825411),(480,108312768168068),(481,109412279795844),(482,116009349562500),(483,124805442584708),(485,1071984267951915110),(486,262473817026188621641226010630),(488,7342272559683012468761),(492,262470492258837264976979705860),(493,2028481146727829771642927361236998),(494,1765436344710070278),(496,1805968741356404742),(498,1053962173867958469),(501,1841997538375368710),(502,1837526928123854914),(503,129757943210147),(504,1098983873537318976),(505,18445188629502782599727253331441336326),(508,179226167279687),(509,179227241021511),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,9076870065234516426854),(514,100067035111527),(516,1107991623957405862),(519,15906611327),(521,15638012006),(523,1769972933713297474),(525,1806001730732261442),(526,1751958535203815490),(528,7248552027),(530,74357129229057803381031049),(531,2576158204948905274243567503949862),(532,106114550341789),(533,1824016129241743426),(535,6124778454614916268090),(540,1031441426145919072),(543,32947139744651717296799788),(545,76774906833566600851537992),(546,1360506088001651258648036183776827110831734788),(547,262470491963644309505084358662),(548,53332488216599),(550,14462819345579271913478),(551,55617339782617703767531593),(552,112710814679172),(553,2393487760056462351299445629517828),(554,9408708777335663698016),(555,140203504681062),(556,436899746289025041),(557,120407396073604),(558,129203489095812),(560,237703832053155936910962720774),(561,8117522261668493787177),(563,53332622811168),(567,311980235037580650697946431494),(569,73753256709648536181686477),(571,130857454641328),(573,163424709428498568361369796612),(575,88515585318937),(577,33551602663466231138893870),(580,463922444504809545),(581,970583378695953333385852747782),(582,158470228893074475671022075910),(583,30529029805961730265759748),(584,314473947251642101741538902022),(585,4056937535863762914958918949142660),(586,14227767341),(587,463924643527991334),(588,756693258285949060),(591,468429892825415716),(593,1513254010118275088),(594,66801195287016281478799529),(595,180759195041015678651917811721),(597,14027432032),(598,130855642439825),(599,14027399264),(600,114912455172192),(602,14026940512),(603,941364485729419361),(608,531476439183843350),(610,14647120165776485146642),(612,8449595192838920413280),(614,255035597656455968619560566788),(616,262470491963644302907209203716),(624,32039854998554296940249104),(634,2089338273013363050635665013391369),(636,999917878962077846),(639,2109551357974814757784664005615620),(641,119311441764448),(643,1409089),(644,119311441666144),(645,119311441272928),(646,1159728594007875671700569129997916985918373894),(647,119311307448416),(648,119311307055200),(650,119310501748832),(651,977398781112287329),(652,16577388646),(654,977397680794959969),(658,237703832053155936910962663430),(659,4501428942933745917978),(661,42207978871308549479995394234097139830),(664,8634071639123921993782),(665,14966546578),(670,572010485097168925),(678,1062975421309165769),(679,121510733455456),(680,121510732996704),(681,121510330736736),(682,121510330343520),(683,121509793472608),(684,995415378645057633),(685,121510263226465),(686,995415378645057565),(687,130307497607226),(692,860252403705200662),(695,12913153249393756520478),(696,968391031362732128),(697,129204831051872),(698,122610245099616),(699,140202699612256),(700,122610244640864),(701,140202699579488),(702,17614238560733868625125099722772783110),(703,140202699120736),(704,905329639316308121),(705,999917329072070758),(706,106115624181929),(708,1004422578033639521),(709,1144036915529629793),(710,1144036915530088606),(711,125907236135081),(713,3579087232899458981913),(718,122610379333728),(719,122610379268192),(720,122610378874976),(721,122610110832736),(722,122610110439520),(723,122609573568608),(724,121510061940832),(725,999920078052524128),(726,999920078052130912),(727,999920077515260000),(728,7933005281335363051673),(729,990910679237263456),(732,1148532267679080617),(733,1049464070926041191),(736,6510272597),(737,14499618279578013556770),(738,128106594902118),(741,11274657832),(742,15235047526),(746,454910296507916324),(747,4501537039771236974642),(748,5172618632889541606768190102511654),(752,77077728732934594094145633),(753,125351573872676),(757,1108014716520022118),(760,1062977070777794724),(761,68915856024422285364953133),(769,140204511576166),(770,15637749862),(771,16577650790),(772,17114783846),(773,16040943718),(774,140203773485158),(775,8781618563517892575334),(776,16040452198),(779,106115623952480),(780,495452590638030889),(788,7969961829224621981798),(789,1031442525658071142),(790,1148532816898154592),(791,1148532267679088742),(792,109962437927015),(793,134701919838310),(798,2875719),(805,900808995714433052),(806,1148553157863170223),(814,574464024742419781414476505113),(822,9371999953267587006560),(826,4686004453566807679023),(827,130307430506668),(830,905324141758152862),(832,1648378493627318318),(833,1648386740300103726),(834,531457195313979417),(835,869295895434625168),(837,40878588658308655252281199112474664996),(838,1071967224515027046),(840,1148547662922252390),(841,5152336224192842668082035069796448),(842,70124818742029761433624677),(843,9003074083390160969830),(847,1031430429822132308),(848,1148524020133863577),(851,64987179224166896868991112),(858,69826371108926),(864,8560320698775345209508),(873,9408965512752134627430),(874,30238650376217),(876,69826370822199),(879,15301640237),(883,8560226105037402456160),(887,14362001473),(893,572010484829044758),(894,571991241227755547),(898,1099008066819752038),(901,129207046316134),(902,69218936178212807294337126),(916,106115154288736),(917,58337423097463289532391577),(918,140200685969561),(921,8412616112100734443564),(926,2555875795345253617333169390428166),(927,51682885672982),(935,140203706269886),(936,1825580282690812405835944039596036),(938,8449383495615464489004),(939,954868681165930537),(940,14499438098204019703812),(941,1044961020786180269),(942,71032730632416633300484259),(943,14647012050793696116740),(944,160627567726412864958653021312499385942020),(945,33551713334923474141462572),(946,1783486482448433198),(947,15089733908562725355524),(948,14228652116),(951,172881056634402425068398018199786461724678),(952,3219725),(953,1071984268623028382),(954,1148555358362910816),(955,1062960024790573152),(956,77078097771412606093410400),(957,127558718169251),(958,1148545461617410150),(960,3252503),(961,531485236082286662),(962,3350807),(963,54432000286788),(964,3219739),(965,7248552021),(967,3984965149814021595204),(968,1148555358630625376),(969,3318049),(970,3350817),(972,869299193499590752),(973,247607956756579826726766428164),(974,127558718357677),(975,609136625364764877852272533606),(976,999913477223743581),(977,468429893160771625),(979,3350823),(980,783714856452989024),(982,1031440875853652052),(985,3219773),(986,572024230268117079),(989,3350845),(990,3187055),(992,2109625636493197938334576721207319),(993,89070240825351),(994,8781695138458540515430),(995,1148548761762930832),(996,3252549),(997,1573036),(998,3837386668332997222408),(1000,3252551),(1001,999917875270656096),(1003,4353927053985891147849),(1004,11879686302),(1005,106114550341728),(1006,3837138964855463813125),(1007,1071986467646316702),(1008,4058747614810167648281),(1011,89070912028804),(1012,3318097),(1013,360328107062009881),(1014,3285357),(1015,391847256132993049),(1016,14499438109751106387972),(1017,8191345278856522702944),(1021,9408744807231656869946),(1022,900826040695652489),(1023,22542136057861),(1024,531454995149824019),(1026,900808995714924616),(1028,774708206148550700),(1030,139649319379070),(1031,756693807639068712),(1032,1144003375592931454),(1034,436899746758729745),(1035,1026909785281298532),(1036,729668911339962396),(1037,1108014714238320742),(1039,8191322758109136601190),(1041,963859390498111574),(1043,77077802695555673788579942),(1045,40878710345366445172223426327276044390),(1046,100063477383175),(1047,1031441426146500710),(1049,7969898771131109802080),(1051,5704810525),(1052,954852191243370580),(1053,9408807862025627959398),(1054,1148547661311844454),(1056,9003074085041038983270),(1057,70125667490469417988964485),(1058,1144000075715485764),(1059,905319193217540233),(1061,604183656060523895077528502472),(1062,905332389907341457),(1063,1031433178601300070),(1064,8560307181928007909478),(1065,1108014716520284262),(1067,1148545463496261734),(1069,140202632290479),(1071,729663412841750553),(1079,729666712316706840),(1087,4686022498754461663263),(1095,864780198695960640),(1098,1053962173263609884),(1101,252568180981081323446043262992),(1103,100059853537308),(1110,819744202422255670),(1118,807172572763133256171920867363),(1124,423386199433338905),(1127,819752450236145826),(1132,122607426191521),(1140,391851654649405465),(1143,8117504251668567629920),(1145,12953460894),(1149,55531042054180),(1152,140200686117008),(1155,70125815077932806009831520),(1163,106115691372688),(1168,8191327264458147430550),(1172,14315110302044345597968),(1174,70125667436400930001584260),(1176,1044941227764793508),(1178,12953510048),(1180,75566940622974765004636292),(1183,11879653534),(1186,69822948237350),(1188,74355727132375418508853392),(1193,106115154387101),(1196,117110874611776),(1198,8117540287063797284996),(1200,140200686059680),(1202,76775866442589394179342468),(1203,1148524020201029789),(1204,106114751733918),(1206,106114550341785),(1208,999920078052008032),(1210,7416419875631530279070),(1217,534855084482621865784955592759),(1218,999917878827917408),(1219,58337091042556414965039261),(1221,869299743792488608),(1222,604184865318429938479321612420),(1223,423386197889835030),(1224,8412616117598292582454),(1225,4058752127206357917737),(1226,8412616068120403681338),(1227,7950996749916597936591788721905699),(1228,609131789255712046175146475545),(1229,1148547659163574373),(1230,65289115531160426537730184),(1231,9076798003793328914582),(1233,8707894628271988703377),(1234,38387305919409498479984711),(1235,486445391383207977),(1237,65288783422205408773849233),(1238,13422362689),(1239,1071965574308085862),(1240,127558718603437),(1241,212947450041573385342862540804),(1243,463904850171019305),(1244,3837377684775725506565),(1245,106115624181920),(1246,3837170490052855488520),(1247,53332622442525),(1248,1099007517265797284),(1250,1049448671051579432),(1251,4058752127205888016406),(1253,5839167517),(1254,140204511314022),(1255,9076798002144061595846),(1256,70125851980432551737630896),(1257,140203101831270),(1258,35667370430758769427669033),(1260,9076798002144061595798),(1262,1004372544080232558),(1263,9076770979996407218326),(1264,9076761955202013356184),(1267,125909316288644),(1268,1071984268623225001),(1269,3837377671030823256069),(1270,101715093749800),(1272,819752450236145829),(1275,531478637602889783),(1276,9076816006643677257830),(1278,97318120980524),(1279,869289847181066376),(1280,866596112242180292797012377630),(1281,4353900032388126613551),(1282,5839167556),(1283,117108189134872),(1284,15369437347),(1285,134152768004259),(1286,106114214813798),(1287,8560158545546373832840),(1289,1031448573777617060),(1291,869295345141883030),(1296,9076626847213192241302),(1298,1044941228033253512),(1300,1044936280230928520),(1302,53332622581777),(1303,65288746528717261757423752),(1305,8560118009301034098824),(1308,572024229395619902),(1310,9371810715761507786807),(1311,10469515322),(1313,9408708773487305965718),(1314,130307497607301),(1315,90719507546152),(1317,4685936913316762279977),(1319,9076798002144061079635),(1320,69822948237334),(1322,69825297104947),(1323,499958389490360388),(1325,50583239729157),(1328,1071984268153323665),(1331,1099007517265797316),(1332,14295515194),(1334,116559104868380),(1335,869295894494970001),(1337,1062960024790573201),(1339,73752924596188818204934349),(1341,628911625031406149845175746576),(1344,3800358072196287201288),(1345,64874877435911),(1347,7932928714643804045465),(1348,40134926082070),(1349,15704875175),(1350,7181475932),(1352,9076653869361651851427),(1356,982954919705794484847643869190),(1357,40134926139417),(1359,436889298781052953),(1360,1053962173263970376),(1361,55531511914569),(1362,468429892288544804),(1363,959372285088833600),(1366,9039877491847981359257),(1367,486445391383535689),(1368,50583374045252),(1369,17047142519),(1370,968375087236694163),(1372,125907034849449),(1373,6174728277),(1378,139652271947804),(1379,47832447057945),(1380,129756332163183),(1382,3837386664484236722211),(1383,391847256133091353),(1384,6174711859),(1385,9003042556540749619285),(1387,8255144021),(1388,6510256210),(1389,14757827656764711682078),(1390,55531042127945),(1391,55531176370249),(1392,3984965149814424248325),(1393,1148536115432972441),(1394,1067482319874031792),(1395,70125851980432551267803281),(1397,30238247641096),(1399,47832447000584),(1400,860279345967980594),(1401,69826907979838),(1402,31435650392684366317953041),(1405,604186074354943536047022768328),(1409,531472590490353686),(1410,67626139820100),(1412,3800421139085892444185),(1416,869295894964674705),(1418,436895895783735321),(1419,125357748199465),(1420,1076482915011870838),(1422,3800358068347996520473),(1423,1062975419295539364),(1426,869291496448458905),(1431,106115221528736),(1433,14362787959),(1436,423386197889835033),(1438,6644531285),(1439,140203706245335),(1443,29620711947609596695445539),(1444,83018027180057),(1447,292180146544197145004463169561),(1448,130856716443824),(1449,8191327264457341984921),(1450,98531808189608669645176854),(1451,70125113998062017867710609),(1454,8523710556),(1455,486445941139071012),(1456,3984965149813551734820),(1458,67077457846357),(1459,128657491853370),(1460,572022031244836955),(1462,4161200135),(1463,1148555359705112759),(1464,130300315967573),(1465,8227779338261177638934),(1466,4353823444802960932889),(1468,4353854987594686193689),(1471,4058752127208035762198),(1472,968391031162069145),(1473,4353927054535982620710),(1475,1053962173263740972),(1477,1053962173935091798),(1479,999917878961684551),(1480,3726625148994528288776),(1481,134152768037027),(1483,1053962173263904832),(1484,6174711827),(1485,382836206641291283),(1486,3837107435809445978117),(1488,53329065615377),(1489,2576128492272046993798200480104454),(1491,468429892288585764),(1492,463926291654434857),(1493,3763460089245669244944),(1494,2576128492272047016320048250077190),(1495,105563384447004),(1496,128657491853377),(1497,8412679162495584509989),(1498,572010484828979259),(1499,53332018872349),(1500,1053962173263822902),(1501,3837377677628564643848),(1502,74356833941526190629372056),(1503,609122116668086099922378760200),(1504,8449581680390435315910),(1506,44532368613393),(1507,204807),(1509,609123930057148783290159931400),(1514,6510305365),(1515,9003002018649968648388),(1517,1053962173263708200),(1518,463922444504834121),(1519,531476438915391558),(1520,572022030372134943),(1521,819722210310119483),(1522,486445941139406884),(1523,572024230804463647),(1527,52228950056985),(1530,572022027821768729),(1531,172883715516359266756832274683508545830942),(1532,6778691657),(1533,12913153249393488076830),(1534,106115086336028),(1535,6107603012),(1537,3837233542096906035205),(1538,59929558425677),(1541,101553347930352102320373776),(1542,2147688455),(1544,531485236149411907),(1545,3837251552646923583513),(1546,999917328065290387),(1548,3800421126440300650521),(1550,1098979475155296314),(1552,134153372098724),(1553,486445941138989091),(1556,22541934731281),(1557,2251609940729498768813571132694564),(1558,3837125451857222836232),(1559,7248568412),(1560,436896996301971481),(1561,140200686051494),(1563,53332622417945),(1567,468400752277348360),(1568,3837377657284981891077),(1569,6494037635399687618700),(1573,9003074083389556687011),(1576,35667149065317487313469462),(1578,65965048824849939653355528919397318662),(1579,26939712741384),(1582,486445941139406916),(1585,139648245415964),(1586,802215371997000541179077722137),(1587,973056536625205464232729034756),(1588,6174711875),(1589,12013568054),(1592,125905154703388),(1593,257510570782376071020819980296),(1597,3837251568591855493145),(1598,436879402505281544),(1599,64877494984711),(1601,1031430429821206556),(1603,14905257468874591666192),(1604,53332622876704),(1605,38387896044061079367925786),(1609,463904850439495721),(1610,12013568058),(1611,468429892288323589),(1612,73753035317168062841823365),(1613,125906430869677),(1619,53332622319625),(1624,7248511061),(1625,140204243247326),(1626,6174761045),(1627,125907034775597),(1629,531457195314110505),(1630,1058442681066487971),(1632,572013781484757033),(1634,139648446742587),(1635,17046929534),(1640,1053967671761666148),(1642,1148555360443310255),(1645,1053962173263577112),(1646,4685909891718998056985),(1649,1044949476518174896),(1650,9076653869361651925139),(1651,9408668240540568248489),(1652,53331682893849),(1656,69826908110942),(1659,436900845800628241),(1661,1253441),(1664,70124486763723117422739619),(1665,1144042962843959422),(1666,463906499706937385),(1667,9371846778646071795783),(1669,140204578537530),(1670,4685936917165052977193),(1672,486444290798067748),(1673,67076987985997),(1674,56631627194409),(1675,9371972910221762240575),(1680,941309501624582152),(1682,7379517314305567694857),(1685,436871705521209361),(1686,572024230804963375),(1689,6510256196),(1691,486445941139349577),(1692,59380406591561),(1693,14227767361),(1694,122608365330550),(1695,549494686386659373),(1696,274854729019128883985483579438),(1697,54429986775078),(1699,1026937274548166740),(1700,1062977069368483985),(1701,125907034775718),(1702,3837283095438648746001),(1703,140204578537635),(1704,73753035317191154599526564),(1705,2576168112700570624422408457125954),(1706,117655663714311),(1708,69826908110910),(1710,10872184860),(1711,139648446742593),(1714,101552757562464905438896144),(1715,572010484829167638),(1717,105563989155904),(1718,12885426205),(1719,328789163828871193),(1720,7379400247656378327068),(1722,64683877601354501627150358),(1723,36876591429803774273183794),(1724,963840147165290563),(1726,7084252339178356490304),(1727,59380608049219),(1730,10268188700),(1731,973056536625236998775969464324),(1732,963863240063991894),(1733,73751264159505613503627292),(1734,954856040809250900),(1735,4686004472810408919062),(1738,534852968530387177594783252633),(1741,100064081920067),(1742,468429893161033796),(1743,531481937547378695),(1744,125357748199527),(1745,532504),(1747,117108861239320),(1749,959355791541944348),(1750,292768063861006361),(1753,1044961021390299300),(1754,391847256401567769),(1756,118210252169369),(1757,110512529809561),(1759,1071971074013790377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21661a08a0b0441 0x150446d81b3165d 0x188469b84dd0cc6 0x220406389230682) (w 0x20de41b88a1101a 0x14dc2a081b30885 0x31c49184dd140a 0x20dc422880d1102)) (q (w 0x211642c8cc6906f 0x24c411084050449 0x27f40fb82930c76 0x248c32c866311b6) (w 0x1ac43c584ae90e7 0x248c17486950cf2 0x1a564068881018e 0x18ec34a8873198d))) (q (q (w 0x25544068881018e 0x10a234ac837079e 0xd0442c83b50c66 0x31c4918cc705d2) (w 0x18ce34a880d1102 0x21121edcc3107b5 0x248c31989890dd6 0x18ce4068881018e)) (q (w 0x25dc34ac0eb1abd 0x2282422c633106f 0x211449148598aaa 0x282c0768810908b) (w 0x2702439c6ed01b6 0xd04439487583fe 0x18ce422863312ee 0x18cc4918953198d)))) (q (q (q (w 0x220406388368c67 0x2e72319c633101a 0xf54268480d83ca 0x1cbc35e85dd1372) (w 0x2d1a41bca8d1846 0x1d7c24781dd05e6 0xf5c3c389b8908b 0x9dc15183188f0f)) (q (w 0x1eac42281c5041a 0x1984215836d09a2 0x1d620e2ca8d106e 0x361c18c80f5041a) (w 0x282411042778fe2 0xc143e888bc8443 0xa8e07e80f9069a 0x1fe23d5c0db1b55))) (q (q (w 0x106c56d48378836 0x1494091484582c6 0x9d41d645258242 0x1f3213ac33b05d2) (w 0x2e4c3d547cd8592 0x3b422847ab8dda 0x159c516487381b6 0x224e0dc83b290f7)) (q (w 0x22c612482850599 0x1d92459cd410831 0x1c6c27683fb0fa2 0x159c51c86b50d7e) (w 0x2be05785948ecb 0x28e05180a50b31 0x184c3b28ca71165 0x82433c83f50796))))) (q (q (q (q (w 0x13b42fc83f30b2a 0x295418c82a90d7e 0x1ad438d898f0202 0x1c745b684e71af2) (w 0x2962b386f71472 0x129c02b80030439 0x1dac3d2846b0832 0xe54045889b0922)) (q (w 0xfcc3098595014a 0xaa41fa85f90796 0x19e418c84ed0412 0x3fc35f871d0e36) (w 0x28e435a8a550202 0x1bdc5b68d79131e 0xe66e856709ce 0x15e35e85f70f69))) (q (q (w 0x13b2052c1d3084d 0x4062b386c300ae 0x13ba052c0a50639 0x1d620e9c6c70622) (w 0x90416681e1137a 0x2be05785968623 0x27b4435834110c5 0x2bc330876e87e7)) (q (w 0x25b2213ca8d16ba 0x149c22342d585aa 0x16540a28641093a 0x151c4df8cf716ba) (w 0x111a0a2c7130ace 0x123424e80fd0982 0x165c05785950c82 0xdac2b386f716ba)))) (q (q (q (w 0x11ae001837b06fa 0x12462b386f719e1 0x129e44180eb1169 0xdd423585411205) (w 0x139c6bc84910006 0x3ac2b386f718fe 0x11ae00183751112 0x139c6bc814519e1)) (q (w 0x1bdc235856718fe 0x516001837b06fa 0x4042fa85f90149 0x74c1bd837d1756) (w 0x11a45ae40a58ace 0x1f8c2ca81450946 0x31fc1bd80af072a 0xc1be85670dee))) (q (q (w 0x7843ac41018a8e 0xd8414681c3043a 0x105c3d386490c82 0xfec3e787d50f66) (w 0x13bc18e84c30bf2 0x1f441b641c398fe 0x15c32283fb043b 0x14ec0e184e90d92)) (q (w 0x2bc051887b0a8a 0xdec1ba836b014a 0x35e43898101028a 0x33c400181d309ce) (w 0x21da001c6f70ace 0x1744454057940e 0x374072889680bb 0x3f400186fa8147)))))) (q (q (q (q (q (w 0x28e08080a300ae 0x159c051800304fd 0x28e25786a88007 0x2212052c71b0bad) (w 0x6e4597888906ae 0x222a080c0030686 0x406080814582e6 0x70e07e8a511111)) (q (w 0x2fa146c6e70b5d 0x70c43040bf8c6a 0x12bc2d941018202 0x146a235c50f0387) (w 0x12462d785ad095e 0x8962e6822510a1 0xf12258c4b1013d 0x69c04f43c58996))) (q (q (w 0x1c1c3bc41a7836e 0x102260c503098e 0x113c40840418662 0x2e0406b8823100a) (w 0x3743f343318086 0x18c48b83aa8987 0x13a63798c508997 0x1caa276c3f70c36)) (q (w 0xca2004c00905aa 0xcfc1278063122e 0x285c4ce40638012 0xb560f68008849f) (w 0x35c16a81fd1009 0x220fec0091296 0xcfc2274527805e 0x1ec2d945f58082)))) (q (q (q (w 0x7ac4498917096a 0x6e4004825b067e 0x224c3e9891680f7 0x116c2c681eb8372) (w 0x144451780df00f6 0x96c19f85f50372 0x1040218b810012 0x246c4873101ae)) (q (w 0x1040218b8103fa 0x204203dc52701ae 0x149c03d82d50d42 0x113c13a407b81ae) (w 0x2ad4521896f12ee 0x10419f8303020e 0x37c6c6800881bf 0x2412881fd00f6))) (q (q (w 0x37e19f824e80f7 0x28ca03dc63b00f5 0x17c517892d12d2 0x283c4b6833f0a26) (w 0x104071805101ae 0x208c10484ec80bf 0x25a45198267100a 0xcfc06f8a2f01e2)) (q (w 0x1040718a0f12da 0xcc206bc05f01ae 0x1444020833f0d42 0x42a02fc05f01ae) (w 0x28cc4b480d7870e 0x38e004833f0392 0x38c004802f00bd 0x93419f83aa80bf))))) (q (q (q (q (w 0x149c06a88388217 0x17e03d80e300be 0x24113896d0215 0x354185896480f7) (w 0xe24004802f0446 0x1ee03d83270646 0x134c2c0851704e9 0x16ca071c07b00be)) (q (w 0x16342948917096a 0x6e435081eb1126 0x1ec19f80d712d2 0x2e9c4a6410b81c6) (w 0x359c68341eb92f6 0x76435081eb1606 0x99c30980410de6 0x1ec19f80d712d2))) (q (q (w 0x42c07180df01e2 0x18ec00481ef00be 0xcfc06b896904ce 0x170441141eb80f6) (w 0x41c08581eb005e 0x17c00480e301be 0xe2422d858a80bf 0x1b94280802f0a16)) (q (w 0x10c06f83291442 0x43c3878a87156a 0x1ec06b805f0b62 0x1060048041067e) (w 0xcfc031812d0995 0x26004804104b2 0x1060048cfb1235 0x28840048cfb1ad5)))) (q (q (q (w 0x10419f870f021e 0x17e0db81328083 0x17a031c6151705 0xc9415c809f108e) (w 0x1ee200840280bf 0x35e42b81930826 0x38410281f51011 0x38e0b8853481bf)) (q (w 0x162a083c5610035 0x42e27e84f90a5e 0xeca096c50313bd 0x3f426241338fb6) (w 0xd6444240cd819a 0x6de070880882e3 0x245a07bc0f71109 0x5e42c541eb8142))) (q (q (w 0x7be1ff8629139e 0x34b4057887f0919 0x7f62b2871d072e 0x8bc18680431559) (w 0x38406a88090392 0xce417d8a870a16 0x89e56f88d68447 0x89a127c30d0dd6)) (q (w 0xce412780d501be 0x3540db40df85f6 0x234c54381c9036f 0x37e17d833901be) (w 0x534113c35d1109 0x1445e0424f918a 0x946257850f0872 0x89c12780eb11a1))))))) (q (q (q (q (q (q (w 0x17141124227918a 0x9660fa8754844b 0x8bc2e6841310a1 0x99e2818bd684b7) (w 0x1aba15cc72116dd 0xb563a0857f11e6 0xc2e42d87db0b5d 0xc8e23684690831)) (q (w 0x7be263850503dd 0x2214192c3591185 0xcc6468832781d6 0x14dc55d8d130029) (w 0x10a446180050e32 0x8b445186f30c3a 0x39c4048a91045e 0x235c192888501ba))) (q (q (w 0x308436586eb0656 0x89c463882905f6 0x35d2116c33109a6 0x43e19880f1021e) (w 0xeb20d4c1a911e5 0x1b2c67240c18182 0x89c11683031842 0xc9647983b4845b)) (q (w 0xcae113898b0459 0x230c48b81af02e1 0x5c6116832b044e 0x6a61d781a90759) (w 0x1f6c192422d844e 0x89c1168385070e 0xcae13a88a2864b 0x234a19fc8470d4d)))) (q (q (q (w 0x236c4618363176a 0xcfa20cc2270712 0x262c113433f92da 0xd9c33f881e8853) (w 0x4845cc84b901e2 0x6bc4428543176e 0x2f842b0842902fe 0xcc418787390e76)) (q (w 0x1bc448b80a106c6 0xe2446d88c30e3e 0x106419f886509ce 0x89c1c28387064a) (w 0x7340178808867f 0xcfc0b8870f04de 0xcfc0608226839b 0x106619f82270812))) (q (q (w 0x1bd43848d8f11b5 0xc9420c83310976 0x106607881cd11a6 0xca40e48bb701ed) (w 0xcfc19281710832 0xcc40e688d30976 0xc9606e8884839b 0x1464387844f11a5)) (q (w 0x2192194c1cd1196 0x228c06f80f7153e 0x73446581710662 0x1474021810a81bf) (w 0x234c06f80090456 0xd8c1c381c91472 0xcc4269832d065e 0x1c7c39881cd02e2))))) (q (q (q (q (w 0x3de11383291186 0x23ec46b820101bd 0x3dc18183011012 0x232c0b881d90662) (w 0x4546ba40df839a 0x5c4198823b148e 0x219207bc0df01e2 0x3dc451810f1512)) (q (w 0x37c07881cd1196 0x3de3138c1281bf 0xbec20480c11485 0x236c085c3890e12) (w 0x8b406fc22701be 0x12ec24f84d6821f 0x234c31388d70e66 0x35411188a304b2))) (q (q (w 0x5c40ec83310012 0x89c06f81cd1196 0x35bc16083b48013 0xe143ed817103b2) (w 0x734465886501be 0x89c195810f044e 0x89a004c00901be 0x3012004c009066a)) (q (w 0x75c5c340df8a92 0x216c25a84ab021f 0x456383857b0616 0x2104082861d1145) (w 0x235c37586130be2 0x4160828b1e82e3 0x228c4ea803f1081 0x1bdc3758171020a)))) (q (q (q (w 0x190c00488c10cb2 0x41632d88d70c82 0x1cdc39c837d0add 0x12bc2c98aba82e3) (w 0x2446088cb07f2 0x1acc33c85fb17f2 0x228c17487d10d56 0x230437b811d0252)) (q (w 0x232a0e4c5b70012 0x72431d81cd97f2 0x4a445182e91336 0x181434841c9823a) (w 0x1964174843f0392 0x231c1b6811d0252 0x72646d88a301be 0x2e842bd81930f8d))) (q (q (w 0x111c46986190142 0x1a1465d81f30d06 0x10ac40988291186 0x10fc08e812911b6) (w 0x1bdc0e480df118e 0x1cca0e4c0091182 0x20a426e8015004e 0x230426986f7118e)) (q (w 0x234c31185d10012 0x16ca0ebc11d0252 0x75439984af0a12 0x14dc2a588850366) (w 0x174408e812903ae 0x7564698623192e 0x2e84179844d08a5 0x188c64b86f7030a)))))) (q (q (q (q (q (w 0x3f40ad8b54830b 0x10fc0c281d515be 0xdb43e884170dee 0x2446081c901be) (w 0x25120adc829118e 0x65c1b0848b042e 0x12fc02d84d1031e 0x34cc56c854107ae)) (q (w 0x1ee420b80c71052 0x23040e487130856 0x231c21f815b0012 0x1ddc0e6405b81be) (w 0x228c21f89fd00b6 0x31c32c88c702b6 0x1b64461405b81be 0x4520adc0091182))) (q (q (w 0x281426e88d30a6e 0x236c699811d0252 0x190408283c902b6 0x4402d41058c7e) (w 0x152c192405b820a 0x4162e8873309ba 0x20c36484bb11a5 0x20f42db8353118a)) (q (w 0x230417886f7095e 0x219432c81050012 0xd0c4b0410580b6 0x2a6426d41158372) (w 0x56e36382f305ea 0x37c21f81051185 0x41646388db0022 0x416082872715ad)))) (q (q (q (w 0x86445181930c1d 0x244608209041a 0x1e04465875f0206 0xf5c36384bf11a6) (w 0x2aec1b6843f079e 0x4406f8d3315b2 0x230437b88c71052 0x150446d805b0012)) (q (w 0x6e41da4105820a 0xd1c4fe87331a66 0x17446d188c510ca 0x4446380df087e) (w 0x12fc081418580b6 0x16040018ad90412 0x19644fe81850eee 0xdb40ad878110ca))) (q (q (w 0x10fc6d188c51052 0x1bdc00888c701be 0x41402d80091182 0x12fc14b81c482b7) (w 0x20a42a08ad910fe 0x325c0088713118e 0x2446086f70c46 0x2aec1fc8ba8830b)) (q (w 0x16cc2b085371aa6 0x101c25785150036 0x7161b687d10dee 0x1ccc56e84bf06dd) (w 0x6140dc81c51196 0x56c4518623192e 0x10fc2e88da3118a 0x414389801101be))))) (q (q (q (q (w 0x2446088c71052 0xbda082c05b10ca 0x1bac2f3415b85ea 0x71626d81858792) (w 0xf841fa849b1a99 0x181c3fc84f70036 0x12ec46981710a16 0x25c01f81c50972)) (q (w 0x1584414862713aa 0x6e41be837b0e6e 0x1bdc39c836b118a 0x6a0b8c0091182) (w 0x5c446584af0a2a 0x15841b588c50372 0x230437b87370e72 0x16c43286590012))) (q (q (w 0x190432187150896 0x5c6082865b11ae 0x71637b861d13a9 0xabc255810f05dd) (w 0x182435580c50d52 0x3160c989d3007e 0x1964062817111b5 0x71432d88d70c7e)) (q (w 0x41432186411146 0x34ca062c0091182 0x25c01f80c5030a 0x2446088a3038a) (w 0x235c32086430cb2 0x6da062c1050cb6 0x1964062863707de 0x196c46b805b10ca)))) (q (q (q (w 0x6cc002405b820a 0x150429b84d30252 0x228c658854b110a 0x152c44280dd00b6) (w 0x2582062c05b1962 0x31442d87db0682 0x6b444241058af6 0x32c429b854b0b5a)) (q (w 0x15ec08281290a16 0xba4592410580b6 0x1242087c0c5049e 0x219455d85370256) (w 0x134c00488c1021e 0x2de2087c10511a6 0x6e442d88650ac2 0x12ec127810f0fb6))) (q (q (w 0x230437b810511a6 0x152c5ae40098012 0x43e0d98885020b 0x43c17483410769) (w 0x2446d80c500b6 0x2602d878b049e 0x12fc02dcd9d06dd 0x15ec20040c58d86)) (q (w 0x64c302874f0efa 0x4a60c98752821f 0x16220b8c5610911 0xc7a0c2c74b02f6) (w 0x19841f641ad812e 0x10520dbca8d0e5e 0xbcc3af83cd0096 0x1f44400831907fa)))))))) (q (q (q (q (q (q (q (w 0x1ce41b682a90cfe 0xc5d1837b0aca 0x2342025c6210dee 0xac400d40098012) (w 0x1bf42b581668393 0x191c2eb416781f2 0x75628784c8839b 0x1aaa0ebc60703dd)) (q (w 0x12c20f7c9fd0c76 0x1f6c2d685b30afe 0x8063ff833283e7 0x77418e808d0545) (w 0x9dc3ac87f10556 0x2ea440083f90f9e 0x188c37b82150c32 0x55e26381568447))) (q (q (w 0x1fbc0e9c1d30639 0x61c1be8166844f 0x26193800882cf 0x8b64b7800311d5) (w 0x1ea127c00310f1 0x173411785190d1a 0x9660d187a880f7 0x32ca14bc5031305)) (q (w 0x135a0c2c689030a 0x14842cc42af8a72 0xc062b28b6885ef 0x105a17bc2f70b35) (w 0x140c43c4303839a 0x140c4e7431f90ee 0xa5e2638296864b 0x1d9a036c43100d9)))) (q (q (q (w 0x5a2193c3ed0382 0x13820b4c4af0826 0xc491432995ea 0x1dba195c8df1236) (w 0x22197c0af1a5a 0x31426b433185c6 0x1543128bba818b 0xf3c64b80c48667)) (q (w 0x8ac41540c58c4a 0x34b4213425d84ba 0x1bc42a081b70aca 0x4441b8bfa867f) (w 0xe1e0d3801a870b 0x22921e6c3471125 0x31c4b744199a4a 0x17341e3442790f2))) (q (q (w 0x262431589548853 0x64c1e5442b92fe 0x274c4a8897b07fe 0x22218c6270c26) (w 0x31c43e443f9362 0x3c00b83c28897 0x12bc477444f8032 0x188c1ab842e8917)) (q (w 0x82404b89b10012 0x127e30982150c4e 0x10c421586d9085d 0xffc1e586790c4e) (w 0x127c58b862312f6 0x10ae1048613042a 0x23f2217c5290035 0xf2c4aa86790db2))))) (q (q (q (q (w 0x10ac27386270802 0x25c104861310ae 0xd5c4864431842a 0x12c60048003093f) (w 0x8fc1478aef1101 0x25c10488570856 0x8fe10a86130862 0x29434085c31015)) (q (w 0xc5418987390d92 0x2aea052c7130dee 0x29439f85610f42 0x85410682110976) (w 0x8fc24a842b0c46 0x12c421c84af0dce 0x215c21582710012 0x85404b82090c26))) (q (q (w 0x141a11fc39d0862 0x215c11f89231362 0x85404b82090c26 0x1ce41b588f6851f) (w 0x2c0c1fa83cb0cf2 0xa3c38980a514a2 0x184c10682110412 0x8fc10a86230dee)) (q (w 0xcaa052c42b0976 0x1d5c21c882f0a0e 0x215c218823f014a 0x139c3098209061e) (w 0x29610a80970856 0x10ac13f85610c05 0xf2c1fa88570db6 0x82430982150326)))) (q (q (q (w 0x3f4072887c847f 0x8ec11f8d470856 0x4a211fc623014a 0x13c42b086c70ad2) (w 0x10ac37b823f09e6 0xfd442b86db0c12 0x184c10a81930796 0x182436941298412)) (q (w 0xa3e0898d46847f 0x3ac43e8dad0201 0xc3c68b823d01ca 0x4a44c4823b051e) (w 0x8f62158623014a 0x16bc43e812b1a8d 0xc257848b08d6 0xb8c36f8008851f))) (q (q (w 0x351c287854f13a2 0x1b9c14785371576 0xc257823d123e 0x29458b81291312) (w 0x8ec30986230856 0x12bc1c340a5842a 0x8f637987828253 0x344a147c6710011)) (q (w 0x22171c3d5160a 0xd644344313840a 0xcae20987c4862b 0x1d3a1c3c57b0c05) (w 0x12b400443cb8af6 0x306060832c8857 0x142196c66f08e5 0x1b9a218c43d0a12)))))) (q (q (q (q (q (w 0x57221cc4af0826 0xb2c435415d88aa 0x1ce410489f888ab 0x169c16a4473928a) (w 0x122e3ed8cd510b6 0x277c256cad910ed 0x158467888810e0e 0xc7407886c30322)) (q (w 0x18041fa81c50d8a 0x12c637b861d042a 0x912079c20501e5 0x24102c28b0512) (w 0x21f4617865901e6 0x151c50340f38b6a 0x12c425680f3098b 0x71410a86c30c32))) (q (q (w 0x19642a640f38c3a 0x12b42da84c5185e 0x3cc43c804d10e2 0x186443e881d10da) (w 0xec2079c1c50d86 0x3fc268801d0582 0x21843e781b307f2 0x14fc2a58549082e)) (q (w 0x20744368407167a 0x12b637b86c5063a 0x7a414f82c7088d 0x136c2058a810492) (w 0x1dfc3cb81030002 0x14fc2a48417083a 0x26dc10a831d02c2 0x13641fb86f70c3a)))) (q (q (q (w 0x425688708003 0x16fc361881d10da 0x26dc10a83630b7a 0x2fa000c61d0d8a) (w 0x277444040bf8a1e 0x21e418f84c10322 0x21dc05f887107ee 0x18041fa80f30002)) (q (w 0x186443e81c50d7a 0x85430e823b0dee 0x744d9400188aa 0x2e841f540bf963a) (w 0x22c64340f38faa 0x7a60568a9a8207 0x7a408183a31535 0x3e401c861d0f82))) (q (q (w 0x12462b41e9853e 0x1f3c3ea875907d6 0xa7c07c81e907f2 0x187410a8039017e) (w 0x71430089930b7e 0x1bdc40089c71822 0x1f8400082150c3a 0xd4c48440018002)) (q (w 0x39456c897283d3 0x18640e286c30002 0x2e4c1e085ee863f 0x1bac1a180d501c2) (w 0x19c40e285b50002 0x24621a9c31f0012 0x17bc1e480e509ae 0xd4c02e86eb0a8e))))) (q (q (q (q (w 0x71436185b50002 0xd4e18f80090ce2 0x914046829f0205 0x12b40ec8352895b) (w 0x8544e381610072 0x24621a9c61d1326 0xd0c07280dd1afa 0x117407444ad9412)) (q (w 0x4256845b08a2 0xd4c18f81c50d86 0x38400040e98192 0x408e876101d2) (w 0x271c01c86f71822 0x16fc36282150c3a 0x3a61a981e1038a 0x1d643b68ca700b1))) (q (q (w 0x3a402680ff09d6 0x3044000811d03c2 0x271c01c86f70c02 0xd4c14281c50b7e) (w 0x11ba02cc61d042a 0x271c0b0803906ae 0x91414f808d06a6 0x18744c9821500b2)) (q (w 0x102c2a2847081d3 0x1cdc1fc83ed175a 0x1f5407480030602 0xa7c144828707d6) (w 0xa1402c8245011a 0x1bdc3008c1106a6 0x8544e381610072 0x16f435e861d1326)))) (q (q (q (w 0x28042cc4059838a 0x3a431e83f881d3 0xa1e3e680ab00a6 0xfe4206839f0491) (w 0xfac3fc87d501d2 0x18741d0828707c2 0xdac0b08039042a 0x271c37b860106d2)) (q (w 0x18744c98059042a 0x1d7c653834c850f 0x24a2180c01d0492 0xc0416483a3072a) (w 0xa1c02680ff09d6 0x5842df805906d2 0x71430089930072 0x187437b89c71822))) (q (q (w 0x18744c94039842a 0x1661fb8600809b 0x3fe25786350d65 0x264c1b183430351) (w 0xa1e30e80010072 0xb2614386ef1235 0xd0c180cb2f0011 0x1a1a9c1b9063f)) (q (w 0x94421983c9140a 0x14401c84af0c6a 0x26b448942518592 0x1bdc30e821500b2) (w 0x16428a825080b3 0xa1c16480390002 0x18640f4891e80b3 0x28f202cc28700b2))))))) (q (q (q (q (q (q (w 0x142c0c8425186ca 0x142c2bd8190850f 0x646000803900b2 0x401c828700b1) (w 0xdac3d68918850f 0x2282164c97712e6 0x1cdc0c8835d0312 0x1bdc2b081c50d7a)) (q (w 0xd0c50482648313 0x39416481891246 0x71435e87371312 0x186402680010dee) (w 0x614385610322 0xd6410a894518c5 0x12ec6bb8bde809b 0xf2c3a7891b0ac2))) (q (q (w 0x1e141f641898cf2 0x1320c8c4bd0306 0x26dc1b187190312 0x1bdc00082f11a0a) (w 0x224c2bf88f2838b 0x1340e283430e9e 0x26dc1b180010cf2 0x3f444c41c585e2)) (q (w 0xb443cc826590c2 0xa1e3a7857b0afe 0x62633c86f70312 0x94445081b31375) (w 0xbc41ab80090312 0x7141ac871906c6 0xc744a28d050002 0x1bdc17889b7042a)))) (q (q (q (w 0x1c1c2bd84fa8313 0x246c0e2c4c70a06 0x1e6443042c99232 0x21ac3a7857f11e6) (w 0xa1c1ab800886cb 0xd641b280fd0592 0x26dc1b18d050cf2 0x854178831d01e2)) (q (w 0x26ec3e080088593 0x15540d980fd0886 0x9444bb8cc50c3a 0x251400082c91102) (w 0x26dc1b18215063a 0xc3c38c8be305e2 0x1a128c1890dee 0x62412882c981ca))) (q (q (w 0x13c5168c728313 0xeec1df85fe84a3 0x128c02a88b086cb 0x22c1ca87b10fc6) (w 0xdcc2cc846704a2 0x1ec41884369842a 0x22c1ee8249048e 0xda4045c197023e)) (q (w 0x19e4400874f0ac2 0xc7465d8d050002 0xdcc1b1830f105a 0xd940c482f1136e) (w 0x47e37b861d042a 0x123405380ad0491 0x1d3c2b08a2c814f 0xd6408f8a068623))))) (q (q (q (q (w 0x60c0e683a486d7 0x46c3c0836b10ee 0x433c82490622 0x6241b1831d128a) (w 0x20b44db8373023e 0x1bdc65d82f1061e 0xe9208dc61d042a 0x2d942cd86410156)) (q (w 0x1c6450388770a82 0xc3c41689451976 0x29c08d82f10dee 0x32ec6828001023e) (w 0x26dc1b9830f105a 0x187410a818905e2 0x22a053c3590dee 0xc0a045c2150c3a))) (q (q (w 0x1fd42a28541019a 0x3a42cd82f70fee 0x2c463940ab81fa 0x1cbc32083a5009e) (w 0x22c1b480ab0b22 0x29c44088010e32 0x251465d8d050002 0xdcc187882d063a)) (q (w 0xd940c482f1136e 0x22e37b861d042a 0x341402e404d809a 0x22053c3590312) (w 0x29c1ab80ab8e5a 0x22026c08b009a 0x173c3ae408b8522 0x2c61eb84d0814f)))) (q (q (q (w 0x33647483f50cb9 0x1f3c57780490eb1 0x2c0c17982f507f6 0xa1208dc0fd169e) (w 0x5641a6411f80aa 0x95c16382c30ebe 0x1f0458e89bd03c2 0x56610a80550702)) (q (w 0x232439a816506fd 0x1b1417885ff07f2 0xaac3df87cf018e 0xc14163850c8307) (w 0xaac0c1831d01f2 0x85440081e10eb2 0x3f41fc41cd83b6 0x7346a183170bfe))) (q (q (w 0x7840ed87590f9e 0x60a0e6c2151002 0xa8c12b831d0fe2 0x91c04682a50092) (w 0x20040008159039a 0x56637b82150c3a 0x23412282a50599 0x13443d7820f0bfa)) (q (w 0x60e379861d082e 0x79a0e6c04f1859 0x26dc12b80f1171e 0x786170800883b7) (w 0x220fbc1f70011 0x80c004428585be 0x7c60f880088407 0x22148c6730011)))))) (q (q (q (q (q (w 0xa6400442df8cd6 0xa4e14980088533 0x2203ac0750011 0xa0c1774295852a) (w 0x1e6141807885c3 0x2216dc2db0011 0x9e4004407380e6 0x9ee13d800884f3)) (q (w 0x22038c0710011 0x28a400442ef93fe 0xc0e512800885eb 0x22182c7d90011) (w 0xa0c5d942d185a2 0x1fe03f80088623 0x221b4cc9b0011 0x1e74004436b8eb6))) (q (q (w 0xdfe3bd800886e7 0x221cac9bb0011 0x32f4004439f9886 0x7e60fc80088743) (w 0x221d1cdbb0011 0x163c00441fb83f6 0xefe14187ca874b 0x2211ac2350011)) (q (w 0xa0c33b40a7814e 0xf2e2f080088507 0x221eec9870011 0x2e4c004427184e2) (w 0xfae2c2800887c3 0x220a8c1510011 0xad400442e585ca 0x53e0a78008856b)))) (q (q (q (w 0x221bcc3790011 0x8400442b7856e 0xfee3d580088043 0x22205c7df0011) (w 0x12042724009850e 0x534445428788fa 0x112c48f414d86b2 0xa5415b82b2881b)) (q (w 0xade0728da68567 0x3c225c85f10dd 0xf5c5524451802e 0xc4c0fb88ba88cf) (w 0x1036206897288e3 0x219a23ec6591845 0x123646f88eb018e 0x17ba256c35916cd))) (q (q (w 0xf3c1b744b196e2 0x18dc4e044bb8c46 0x114600c8450898b 0x612264c633117d) (w 0x252a0c2c45f0e42 0x2292265c871018e 0x2f6a107c219041e 0x1ba434942198522)) (q (w 0x144337869689cb 0x7542728a671a06 0x1ba431a83e31782 0xb3a272c50f095e) (w 0xf5400a42cf8956 0x10f430e86351312 0xf2428484af02d2 0x25fc4aa80470d72))))) (q (q (q (q (w 0x2a6c09384d909ba 0x250c42e854b1396 0x243200ac633117e 0x21740ac8395006a) (w 0xd606389231286 0x13c0138b9112a9 0x114c3e7897f07fa 0x26241b18277159e)) (q (w 0xbc41ab8271072a 0xd4559894310ba 0x248c0d9872911ea 0x18cc45f8977018e) (w 0x15443858d0282d3 0x46c221897f0aae 0xd44a1885d12aa 0x9de06389230366))) (q (q (w 0x22843ff81691219 0x18cc45f8977002a 0x357c0b4c0eb002b 0x36c40843d59246) (w 0x802276c0ed087b 0x243465d89430382 0x13b437b8633117e 0x7c440844f1802a)) (q (w 0x13e661080ed01b6 0x1bb41ea84f111ea 0xd7c4504015802a 0x359200ac01502d2) (w 0x1ef43f486830102 0x199c01c8803100e 0x18cc45f85d104e2 0x2032040c49f002a)))) (q (q (q (w 0x5a63118223042a 0x228419880750565 0x340c0638bb71246 0x75c1ff870b12ee) (w 0x21744aa81690826 0x5431988bf1286 0x2a6c4bf830f093e 0x158c29180811312)) (q (w 0x108417b85970cb2 0x5431988bf0a76 0x14144aa40758a3e 0x22fc2638a9b1332) (w 0x25da040c70f0c66 0x25fc04081d78022 0x23d429d85970ac6 0x166203ac01500ea))) (q (q (w 0x48427080e902c6 0x106c3fc8ba11536 0x22fc4a1801500ea 0x13e449140818c66) (w 0x20407e88f50d2a 0x127c4bb81210dda 0x18d454d89548103 0x36c076881106fe)) (q (w 0x3a624f8633117e 0x188c06281dd0651 0x134463281638a82 0x1ffc2a0859b1732) (w 0x1d41b687c90102 0x18cc45f894310ba 0x308447a4075802a 0x1bac18982710072))))))))) (q (q (q (q (q (q (q (q (w 0x2a3439789890c82 0x31c49185410e2a 0x5424f8633117e 0x2a342a38ac48103) (w 0x25dc00a80e91312 0x188c62e40818102 0x135c4bb80e91312 0x11a4232872f0d7e)) (q (w 0x18cc45f85450b36 0x560408075002a 0x31c0c6885912ed 0x81c0fa843c80eb) (w 0x20427185ee8103 0x1bac33685c70cd2 0xcd428c8bbe8103 0x11ec1a688f50426))) (q (q (w 0x22fc61f875f0492 0x3a642e89430c66 0x23d433480350e09 0x155c2a887291a06) (w 0x764074818b1142 0x296c02a86271ade 0x22fc5cc86eb02fe 0x2044bb85370c66)) (q (w 0x248c47981550582 0x23d20eec01500ea 0x22fc3948ab304ee 0x142409a42238c66) (w 0x88c45089cb12fe 0x23cc0ee8955095e 0x25dc00a80751246 0xd7c14741dd8102)))) (q (q (q (w 0x255411180ff1142 0x25dc00a80751246 0xd9a0eec1dd0102 0x15409182c309fe) (w 0x9c450181028247 0x136435c86c30246 0x6040c589cb01d2 0x248c00a894310ba)) (q (w 0x189c02a8a5b1732 0x2bea074c633117e 0x19a42e38035007e 0x15443948d0311ea) (w 0x101c07488a10aae 0x22fc040897703ba 0x1d449186330dd6 0x1d600a817f0a6e))) (q (q (w 0xc1c4c680310359 0x23d401a803f012e 0x1bac39488bf0442 0x134c00a817f0c66) (w 0x146a01ac0c71246 0x2062d985af0aea 0x88c45084070069 0xd606389231142)) (q (w 0x540bf89cb0885 0x152c074803500ea 0x348201ac0c7006a 0x140c13385b30792) (w 0x3a4577897e81d3 0x18cc45f80550c4e 0x1ba403a801502fe 0xd44bb84e512aa))))) (q (q (q (q (w 0x540c68ac480eb 0x23d2091c03512ee 0x48c49180750d3e 0xd7c1804035806a) (w 0x1d40c5c8f5066a 0x48c49180351142 0x25da01ac01502fe 0x1d6063818d158a)) (q (w 0x152464b8aeb06dd 0x9dc1e780c500aa 0x2acc47a80eb12ee 0x188c4a1885d0e52) (w 0x22fc03a89231312 0x48e00a80350c66 0x152c4e580c50885 0x26240bf894310ba))) (q (q (w 0x5401a8633117e 0x248c0bf818a831b 0x154074897f15de 0x25dc23586ed12aa) (w 0x5fc09188a1031a 0x22fc03a89890c46 0x48e00a80350c66 0xcc427681f10741)) (q (w 0x19b42aa88a106be 0x48c00a80751246 0x3141118cc68317 0x48c29b818b12ee) (w 0x248c4c4894310ba 0xd431988bf00ea 0x82c53d4035802a 0x344c54681b70ece)))) (q (q (q (w 0x25dc2a08c971732 0x2174486871901d6 0x2b1203ac6231286 0x1d40eb8123831e) (w 0x61c0cb818f1142 0x1d62648035002a 0x48e01a81230029 0x255408d870d12fd)) (q (w 0x2acc32c814b07de 0x250c45f88f502b2 0x56401f8cb110ba 0x217409189770a82) (w 0x88419a88f51286 0x63c45080751312 0x6644918633117e 0x2432091c015006a))) (q (q (w 0x23d40918271009a 0x18cc45f8221066a 0x248c45080751312 0x5401a8199031e) (w 0x2e431a84b6802b 0x1abc355829908f2 0xd6189828f0662 0xd2447b8c1d147d)) (q (w 0xe40268679006a 0x47437582710626 0x1eba01ac30f0476 0x12416682a318ce) (w 0x91c0468245006e 0x85437b8365054a 0x59427a40758c3a 0x2fc07e84ef04ae)))))) (q (q (q (q (q (w 0xd9402482410f36 0x17fc17986c71002 0x34aa05cc2150d8a 0x3cc08183f901fa) (w 0x2e463e82490542 0x2e610a86c50bfe 0x11bc0bf856104a1 0x58415583b10e9e)) (q (w 0x2e44db831d06c6 0x2e633c8215073a 0xf601e8ba910a9 0xe419880b90029) (w 0x1bdc01e804d0c3a 0x11dc05084b68173 0x31f415081030d62 0x101c02a8b1d0b76))) (q (q (w 0x2fe33c82150476 0xf405f80b900e9 0xe6198839d0072 0x108c00780171259) (w 0x6143918d4f083e 0x8fc317882708ee 0x18240c984131076 0x31cc0bf8394807b)) (q (w 0xa44550407586c6 0x2cfc22b83cb0173 0x2b3c050894d1202 0xbc449286f708a6) (w 0x8ec198803d11fa 0x1c8c05c40bf8326 0xd8c4e684570796 0x7941ac8891017e)))) (q (q (q (w 0xcc401e895111fa 0x303408140b98476 0xe54516829f02fe 0xd8c63e839d00ea) (w 0x64c1b1874f0ac2 0x2e423f839480eb 0x142948602817f 0xb7c0758d4f0032)) (q (w 0x10ac0d7807f07ba 0xbc4229407f8326 0x180a079c889111a 0x30dc1ac85611a16) (w 0x22740f280f28247 0x284215807f0246 0x2fc1c689010716 0x76405c805500ea))) (q (q (w 0x2c5c0c986f7023a 0x1d611d8331007a 0x35bc3428cbb0205 0x48c44888891042) (w 0x64c37b80a10856 0x32ec51681028173 0x22244108d6f0d0a 0x1d3c2b08c371122)) (q (w 0xe7437b80b91202 0x8ec198803d0326 0x32246a7819e8173 0xf2c2b0817f0522) (w 0x64c4e6874f072a 0xe2c183807e817f 0x259c05f838d1202 0xcc401c80750172))))) (q (q (q (q (w 0xd601a8015023a 0x225201cc3571111 0x216c33780758aee 0x1fe1d981330916) (w 0x1fc479857f0bb1 0x187468a889d0dd6 0x30cc10480871106 0xcd415c87090712)) (q (w 0x220c1a0815c80ff 0x218403f888702b2 0x1fe4468821022a 0xc044db83411105) (w 0x22240dd888705e2 0x21e1b189010712 0x15ec004873f1131 0x221c42d868f0ac2))) (q (q (w 0x6a41d883350fb6 0x1fc0558331010e 0x21e0ac803480ff 0xd0c441888710c2) (w 0x22344108341066a 0x21a05cc8a100fe 0x228403f888d1042 0x2cc03684fc810f)) (q (w 0x97c13080d101f6 0xa640fc84051032 0x12e432c87070526 0x2aec26c8cb11132) (w 0x150416d81f7001a 0x1fc187811d0172 0x3604388831142 0x6fc1f780990471)))) (q (q (q (w 0x7fc31b8d4b1346 0x1964331889d021a 0x21c441800d1962 0x228403f8541061e) (w 0x221a006c11d0172 0x228400680b90216 0x25840d281b4801b 0x3443080b91142)) (q (w 0x3540708818801b 0x25b4180406d9412 0x20640f8829304f2 0x198c070833101aa) (w 0x1b632c806d113a 0x222417881371915 0x6a4443854110fe 0xc0415a80b51292))) (q (q (w 0xbfc068830d0d96 0x9ac01480ef0192 0x1c4c26982930532 0x60a03fc0110662) (w 0x119c44180ef0192 0x1fc0ec81f70406 0x2084008841b0f1a 0x16dc1ce84d3111a)) (q (w 0x1984379800d0c2a 0x1b432c86630cb6 0xa64014881880ff 0xcc41b48c7105fe) (w 0x1b8c2f740879412 0x1bac0178031061a 0x84c1bb82ac805f 0x111c161826d0cfe))))))) (q (q (q (q (q (q (w 0x22240e6801117ea 0xc3444181d90c3a 0xbc07782ff1572 0x1bcc269888d1042) (w 0x197c3758861001a 0x1fc44e80870cca 0x1ce2017c65900da 0x1b24222834b0cf6)) (q (w 0x344c1eb84d50a7e 0xbe455785dd0e5e 0x320c44e86150b6e 0x1c4c379882106ae) (w 0x1b6444802f001a 0x1b641b8867b0709 0x2d742a488890d0a 0x1b4443810116ca))) (q (q (w 0x1c4c379888d10c2 0xc02036c02f001a 0x343898b650372 0xbe01c806d005e) (w 0x14fc1b087bb07d9 0x106a036cb5d0a92 0x5a203fc88d01be 0x11045ff8667079e)) (q (w 0xd843db87ed00fe 0x433d806d0202 0x220c41081591982 0x221c1a188610682) (w 0xe74006802f066a 0x2272006c145111a 0xa143bb402f83fe 0x3540708d8a80db)))) (q (q (q (w 0x40444c407f868a 0x21e30486071142 0x15fc14884ab0815 0x115c3a78723112a) (w 0x2242059c193139a 0x208401e80b9818a 0x150411d800d111a 0x10a41a8403d8662)) (q (w 0x181c1ff81090c22 0x72c1d5889912da 0x104c2a0834301c2 0x2fe3898331001a) (w 0x1d9c2cd839702c5 0x1464b8b9902fe 0x188c446882110c2 0x2a3417184d30ab6))) (q (q (w 0x30ac39c40c98a82 0x7f469983630bb6 0xcfc064811d017e 0x1c4c3788b5d10fe) (w 0x2234410803d1142 0xb8c311839d001a 0x94c4488541151a 0x188c2a0821b028a)) (q (w 0x22843fd8890807b 0x31743898719079e 0x222205fc00d0e5e 0x18b435740c98e32) (w 0x2ce19881930166 0x22245ff8cbb0905 0x224448b83cf110e 0x1aac3578413096a))))) (q (q (q (q (w 0x22341b187390cf2 0x1bc40648661151a 0x2fc32c80b31142 0xf4311821b0662) (w 0x2e2059c00d028a 0xcc405983b10872 0x3444688210436 0x2ce0a2803d0c46)) (q (w 0xd0c0bf8a9b10c1 0x175205cc1a90762 0x10e41d840bf83c6 0x2e600680b91122) (w 0x4e40138265019d 0x22441a18887091e 0x6a449a801f0f1a 0x92c20d8d110bca))) (q (q (w 0x5541ab86c50d86 0x78c0a086630fb6 0xcc416c88f30f46 0x223441080b90582) (w 0x188c2e8800d09a6 0xcc200fc53f0a92 0x99418d40b98072 0x22444438343004e)) (q (w 0x1adc6888935076a 0x1e8c0f186630d8a 0x188c2e8800d09a6 0x32423183008193) (w 0x2e605c836309a6 0x10e44308a9b1121 0x7c05c817f0372 0x3401e80b30a6e)))) (q (q (q (w 0x1c8c44a401f828a 0x9c201ec9cd08ae 0x7c44e800d0072 0x1504551802e803f) (w 0xcec448826104ea 0x34302822b004a 0xbe00f888305d2 0xf3c689819b17ed)) (q (w 0x25c364889d097a 0xbc436c86850b6a 0x220c302888d032a 0x21c3788713003e) (w 0x4ca059c101001a 0x19e4308873906c6 0x224205cc6f10e26 0x1ac425788890166))) (q (q (w 0xba400686050172 0xbc443801f1106 0x2ce00f88830682 0xdc4154864106a9) (w 0x2d9444489450db2 0x3444688210166 0x2ce01788870e26 0x22240ca86cf00fd)) (q (w 0x1c4c00f88830c0a 0x340178887010e 0x12d2017c0b310c2 0xf438c890116ca) (w 0x11dc35886591112 0xbc45081930d22 0x7c441860505d2 0x44c445400d801a)))))) (q (q (q (q (q (w 0x217c6d3400d801a 0x7e07280db01da 0x221a017c0750c05 0xa4a01ec519010e) (w 0xd041fd40758cb2 0x51400688971106 0x134138407f8072 0x51403f8c83110e)) (q (w 0x10a01cc8890072 0x64a03fc4c10106 0x220c2bf874f1a2a 0x227419882e911e6) (w 0x20e0a283890072 0xe2442d83350265 0xec2043c083028a 0x20c1c480b38fb6))) (q (q (w 0x8c406b40b9828a 0xb5432c8291134e 0x227405c8cd50db6 0x12ac2bd87090072) (w 0xae40438577112a 0x19346734087828a 0x1c241c4833b0266 0x2e404388828173)) (q (w 0x35a041c1450106 0xf44e6838715e2 0x1bdc3d18d150b6a 0x22743118083110e) (w 0xb7c017403d8072 0xd8c0be89b70522 0xf40418887028a 0xb24004831c805f)))) (q (q (q (w 0x273402c82150cf2 0xbc401e802f0eea 0x221c37b8145001a 0x16941d840098106) (w 0xc2c16a8743050e 0x1c8444a84ab0aa6 0x2436686dd0e46 0x51400688971112)) (q (w 0x15fc0c9874e8013 0xbb44798d151202 0xe444e80090662 0x143c09e4009828a) (w 0x8f403f88991ae2 0x1d3c3ed86790326 0x2274006889710b6 0x7ca017c1450072))) (q (q (w 0x143c25785b9094a 0xf46b8810e807b 0x15ec44c826509e6 0xf3401785610aee) (w 0x221c37b800d112e 0x2444182e90106 0xd1c4d5402f828a 0x714132403d8a22)) (q (w 0xbc418d80f1007a 0xe2c48088890fb6 0x24441802f06c6 0x225c04188870dee) (w 0x220a004c145001a 0xfec4308341006a 0x51400688970156 0x2600483570e62))))) (q (q (q (q (w 0x241fd8335110d 0x514006889706ae 0xf4c52b40099112 0x160c1aa87511122) (w 0x3d444c85610aca 0x188c65d820d05a6 0x1b6452889451982 0x220c430810106e2)) (q (w 0xcd41a08343110e 0x3444b835707f6 0x223401c889d028a 0x22843788be11042) (w 0x15c414b402f8012 0x220c08081891132 0xfec19a8341110e 0x3444b802f06ae))) (q (q (w 0x2445086f1028a 0x363ed83948013 0x229a004c0091111 0x54440402f8682) (w 0xe60d98008802b 0x5600a80dd198d 0x2201ec35f0011 0x19429540598aaa)) (q (w 0x1fe00188b680cb 0x192041c7910029 0x19617d8ae30e1e 0x22043c359114d) (w 0x172440740ab81d6 0x2a3405840b995a6 0x4426e81c11732 0x22d440785411a26)))) (q (q (q (w 0x22ac07580e701b2 0xd640048719104a 0x39c05c88b48163 0x11c437580d901d6) (w 0xd6400480b11176 0x229a058c5cb114e 0x128402540b99b6a 0x3265e284e08097)) (q (w 0x17445440cf8096 0xeec13f893280bb 0x37e213891a81af 0x22d2077c4cb1225) (w 0x22ea079c8a9018e 0x23c207dc6150c3a 0x406484897b02d6 0x4264d38aaf115d))) (q (q (w 0x195a085c5750fe5 0x272c476410d84f6 0xd6447e410f91d6 0x1ba42a98a76822b) (w 0x3ae07581728247 0x5ca09bc6f7052d 0x1c7c239413d8aaa 0x22a0a2c6d70dc2)) (q (w 0x55617782db1516 0x57647889451211 0xc4bd850502ad 0x2940ae415791e2) (w 0x1ca408d800a82bb 0x21a2005c9cb0012 0x154401e411b86ae 0x37606e8008807b)))))))) (q (q (q (q (q (q (w 0x364004416190e2 0x58e1af805c81b3 0x35220b2c35f0155 0x9540d441698966) (w 0x6a0b9c335126a 0x22a0bec5090aea 0x126c3f5418385b6 0x1524332872e830b)) (q (w 0x62e2bd80148313 0x113c13186e10245 0x12bc31a8bc114ce 0x1ba40ea850f07c6) (w 0x6362558ce28247 0xcd417d80c10811 0xa941bb87388183 0x520cac71f0de2))) (q (q (w 0x96400441998aee 0x213c27384008337 0x3f411340418082 0x6b612689f0833f) (w 0x9ba089c1131a75 0x18d46d941b38e1e 0x6fe1e2895c836b 0x8d20e2c2eb14e5)) (q (w 0xac415a41d5850a 0x77632c837883af 0x4a0f2c63710e9 0xba43bb4013807e) (w 0x60e0fb818283e7 0xaba0f3c6bb03cd 0xef40c841f9897a 0x4a628a81288323)))) (q (q (q (w 0xf62032c33900c9 0x15c401341fd8772 0x84e37f87d68417 0x97202fc32100bd) (w 0x152417140418082 0x88e3758d508443 0x74a113c37b0ce9 0x1c0c0cf41d38e06)) (q (w 0x8d637f873c833f 0x2d3a11cc61f0f81 0x189c14e423f8e06 0x92e5e385248483) (w 0x27620edc70103b5 0x1c2400a424d8a0a 0x956383801484a3 0x5212cc7210029))) (q (q (w 0x182400a425d8e46 0x98e3a3801484bf 0x520c9c1930029 0x1a3c00a42658d12) (w 0x9b63a2801484cf 0x52137c3890029 0xe4400a42758b0e 0x9ee1c7801484ef)) (q (w 0x5213fc38b0029 0x183400a4287871a 0xa762bf8014852f 0x5214fc74f0029) (w 0x1d3400a42a18e96 0x563a480148547 0x1c92022c7310089 0x1cc41cd42a58e62))))) (q (q (q (q (w 0x6ae0d580088557 0x220d7c1af0011 0x1cc00440e781ce 0x1c6038800880e7) (w 0x220d0c1a10011 0x155c00442ad8aa2 0x6c60d88008855f 0x220d1c1a30011)) (q (w 0x50c03b400982a6 0x50e0a181bc80ef 0xf920a9c5bb0325 0x5bc0cc893f15ca) (w 0x12bc235863b0b56 0xac6133809e837b 0x19e40c985b70425 0x1abc0a986b28427))) (q (q (w 0x102a0a9c50f0b46 0x24fc6df42b385be 0x18ec0c6884c856b 0x63421842b9927e) (w 0x27c49f82b900ce 0x246a15cc63b095e 0x6c1788509159e 0x9dc0b688df11ee)) (q (w 0xab42d7416d86c6 0xabc5cb42c98362 0x62c5ee891a859b 0x36444742d38ac2) (w 0x62c20042d581ce 0x2a414b80150806 0xa5e33c829e8153 0x1052171c35f00b1)))) (q (q (q (w 0x104c05142eb87ee 0x1584078881e8147 0x62c126892085df 0x936263850304aa) (w 0x120a17bc41314c1 0x742154c2a914ae 0x5e407141d18b9a 0x1bb426f81d081c7)) (q (w 0xbc44ca890482f3 0x62c44f85730632 0x5e4003855d0ab2 0x9fc29482330032) (w 0xe74150801506c6 0x64c12f85370412 0x336a0e8c413007e 0xec41a18039006a))) (q (q (w 0x9fc1ac8357075a 0x2ee45ed8233119e 0x97412c8b670032 0x67c43e41d183a2) (w 0x9140f1831111e2 0x9d418683430162 0xa7c3668561053a 0x233c14382fd0542)) (q (w 0xb0419888f3035a 0x184c01f81d116a2 0x67e0c9825f0412 0x100425484810d51) (w 0x97412c8275089e 0x1734150829f06a2 0x97c47988cf050e 0x113c1a841ad8326)))))) (q (q (q (q (w 0x1b6c12e825903a3 0x5e42ac424584be 0x9fc294859f0466 0x1ac412282a1002a) (w 0x64c0cf81ad16a2 0xaac30b417984be 0xa1a047c091011e 0x6a41da88f3057e)) (q (w 0x520cfc1b90a6e 0x964668423384a2 0x11445cb427584ba 0xbe6133829e8557) (w 0x9bc1d981330b42 0x20c12f81d08267 0x5ec3b941d1848a 0x97c00a82a10b3e))) (q (q (w 0x12bc4f4430b8c0a 0x9fc04f43118c76 0xe41da431b850e 0x7fc04e81f68653) (w 0xcfe3ed83008677 0x374098842f0ab9 0x1a6424082f501ca 0x64a098c1a70d36)) (q (w 0x4c411b82f596ba 0x22ba098c6590a6e 0x8de45d88b7046a 0x44728aaf11e1) (w 0x64c3188d55046e 0x14540038b3316ba 0x8de33c85110a16 0x6c2948bb1172d)))) (q (q (q (w 0x120432c8537046e 0xd4c147869b0c9e 0x98619d8260846f 0x12040d38131046e) (w 0x4c634e864f0d32 0x4c411bcb5d04cd 0xbd2098c6590a6e 0x44c454833b8002)) (q (w 0xcfc155854f091a 0x120432c8537046e 0x8de098864f0cf2 0x19e45ae80630325) (w 0x153c246840d0dee 0x82415d833f0556 0x14dc098823704c2 0x193c34c84810cb2))) (q (w 0x35b2031c28f0d3a 0xaac156813186ba 0x1a11bc64f0902 0x14dc5cb854f1962) (w 0x44c32784810cb2 0x5cc11bc23701ca 0x9861af806380c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,60480052191273),(1,69825498636343),(2,990908476992716841),(3,1736788),(4,990879889287643164),(5,262717595444945811660136551753039437045766),(6,869299193364873260),(7,128657491853445),(8,745557),(9,129207985897574),(10,1126035162746568830),(11,128657491853459),(12,128657491853475),(13,999917878492004448),(14,468400752277372933),(15,14295515201),(16,1062963874758991916),(18,905329640255856742),(19,68916704772859192939429984),(22,116561655931021),(23,106115287695400),(25,108312969625746),(26,58335319812791835864408089),(28,106113677393948),(30,121510732496941),(31,15638241382),(32,609140252252913194481826996326),(33,13423403111),(34,1076488965479981159),(37,11602029736067659326807039755094706603395811319814),(38,56628808704041),(40,14362927207),(43,83568521084952),(44,121510329843740),(45,17282012711235815049118109347317071876),(46,864783493941952540),(47,534850852541200400581133541472),(49,8818611141853236166700),(50,7933005281335362920566),(53,756688309946753156),(54,1062960024320213036),(56,79724055724060),(57,77524495597596),(58,792727003912314924),(59,918813498284212253),(60,918813498284212269),(61,1071974371340607590),(63,7895963138110584709160),(64,544759813796547567840174211168),(65,1126020311822418016),(67,11274616861),(68,12214255645),(69,792727003912568876),(70,468396903785332753),(71,869294793372459104),(73,12953501750),(74,14831771733),(75,15369789542),(77,9003074083387744747622),(78,1067481769849749549),(79,11678236816),(81,1071986467175972960),(82,57728051781671),(83,8670771446647633502252),(84,619044377251466962980691558496),(85,1744924),(87,53332622934033),(88,11275083816),(89,869299193499730016),(92,6198497856022542352409),(95,454910296507916329),(96,135252883783863),(98,30528771529025054149255174),(99,5704785945),(100,262470492148156800534520791065),(102,70122383470058209267867673),(103,95043827597866265205203291958167811586846163711762438),(107,117654053101635),(108,1204252),(110,1253404),(111,963886881375977558),(113,9224362949183414722711),(115,1089564),(116,4949452701895914988658924764864520),(117,1744961),(119,954873085051469896),(121,954868685393428505),(123,328785315336847385),(125,125355600715879),(127,1062975419631140960),(128,8412679167995894595609),(129,19344621101943064459608070),(130,69826236817437),(131,972891879459520607),(132,60452489573185616528187437),(133,8117553798962057125984),(134,75566645439072129009442860),(135,963886880704086045),(136,74356059178275094559613072),(137,1736769),(138,13422362653),(139,968374536876777616),(140,819742003801809042),(141,10200915992),(143,3837251554846148182041),(145,125908377215072),(148,999909629873037408),(149,1004350551364132889),(150,9076766475296261193824),(151,13423091849),(152,1572893),(153,66800272805683662351745120),(154,7969961828124573556832),(155,64987622018051469314842679),(157,10404391531424638001170),(158,121510329843777),(159,10201243713),(160,481942341511651369),(161,7084274890716094791709),(162,522470543092505875709088456759),(163,1031424381300129846),(165,490932494578032665),(166,864737861994766380),(167,100616656175148),(168,869295895434493996),(169,4787213234525329643263960667897952),(170,70729281651866764982681644),(171,4624916812844554163751995820507233),(172,255041340201673087950111580166),(173,4501537032622934777875),(174,68915486904891576982888489),(176,109955994845208),(177,864783493941952557),(178,1744941),(179,572010482681241625),(180,1062977068898721937),(181,572004985391734809),(182,36890296121938906299965577434357039129),(184,1004359347591594057),(185,12953509984),(188,66800272796668216155816038),(190,8080642292567367745632),(193,869288197913411628),(194,941292458992803865),(196,67075914178605),(197,122609975935072),(198,1044947826713690208),(200,32039670540120756280557591),(201,16040050790),(202,4685941401522220113956),(204,122610244370528),(205,95668316930076),(207,8744752092571197710432),(208,106113677910044),(209,88521357131804),(210,106114751668377),(211,95668317397088),(212,106115624271968),(213,106113677860892),(214,4706066255881937884915459897147494),(215,106113677795356),(216,88520417607708),(217,968378385838825619),(218,125907840344228),(219,15053092658833045274690),(220,106113677860960),(221,106113677795424),(222,4807475834972584935293668211802208),(223,990910679572824196),(225,990910678767501408),(226,129755862343825),(227,3726467505962992566307),(228,8191327260608581476448),(229,477900472245684997228256264279),(230,3837125451857222901777),(231,53331481927712),(232,589330189420595642534363709536),(233,3468379733663284510742),(234,125908041408556),(235,1062954526427062316),(237,549710667369536414716009046057),(238,130306355658796),(240,106114751537196),(242,134156191047849),(243,3837386676579804274711),(244,15301640257),(245,106115691372561),(247,8781713139110066520108),(248,11074297900),(249,1062960025931423840),(251,11342749740),(252,53332421550148),(253,1031441426146467884),(254,32039855012065095822385156),(256,19949305372677614562705433),(257,11074052140),(258,490949537008263206),(261,8412683682045311631456),(263,819747498070695971),(265,1076429586952806473),(268,8744810653109174239272),(269,468429892758118441),(270,1472735358306844738),(271,1107991623957405735),(272,6778691661),(273,8560320698774942449828),(274,968384432145981542),(275,572022027553480751),(276,96218610196582),(277,100616656707686),(278,7896161326732772384852),(279,100616522457190),(280,100617059360870),(281,1126030763625996414),(282,311992325771710000214114377734),(283,1076490617902071904),(284,255037713424214244062587461655),(286,60480052568134),(287,26297272847400128269852697),(288,1744467986620241946654752729407504),(290,9261337509270549151846),(293,29016581061174612428267542),(294,968391027940376672),(295,7895891080516546781208),(296,16577388670),(297,55531847458889),(298,16577650814),(299,463904850170945558),(300,16846250110),(301,968384433085505638),(302,16846119038),(303,16576921702),(304,8818611141853236166685),(305,131406606360702),(306,16040943742),(307,16040452222),(308,1031425481550143624),(310,135804652871806),(311,106115691372670),(312,15368765484),(313,55531511586857),(314,1130528864486801508),(315,105015642677374),(316,96218744381484),(317,105015642808446),(318,990910679035936864),(319,106115691307134),(321,130307430506541),(322,11879653420),(323,106115691176062),(326,70125888882923499357519968),(327,15906676780),(328,15906480172),(329,1062946280492531756),(330,1062946280492335148),(331,122058542399599),(332,1062946280089681964),(334,122606217838688),(335,130856783429758),(336,1126035162746306686),(337,1126035161672564862),(338,138004414546047),(340,2251604988364841823997009664163879),(341,1053962173263904920),(342,121510732496924),(343,121509792972828),(344,131402243899518),(345,1071985917890379820),(346,1071971074013733022),(347,14295515160),(348,61964864630086630942498912),(350,125905155538984),(351,15905841244),(354,959372835783278632),(356,8191340771404375916572),(357,10201079832),(358,70730314890226664668135452),(359,1044961021390094432),(360,106114751643692),(361,552179290609664534924084453440),(362,105563988426780),(365,106114751733804),(366,572022030372397118),(367,15906725932),(368,7084346957107299483693),(369,121510329843757),(370,125905424113708),(373,3837386685926861209608),(375,7933045818124619472919),(378,131398888112220),(379,1071967224045117542),(380,122058542801022),(384,106115221422124),(385,1044941227764547628),(386,11879563308),(388,314456719431473752424658894852),(389,75566645371481844003684448),(392,1071967225186164832),(393,15369281580),(394,10200784920),(395,34088551759894),(397,106115691053182),(399,106113610752044),(401,490949539156008968),(402,9076798001594171441248),(403,403600492662010000414735384580),(404,869295894964207644),(405,1071980970558169190),(406,9003083092240293970125),(407,1416263397510015100891965212185630043409727494),(408,12953460780),(409,3726625152843020312601),(413,8818039122571978793001),(422,1783450743219552262),(423,869295894964609120),(424,9076870068534930620518),(425,106113140523052),(436,125906430869548),(437,1044961020786180140),(438,1783483732595408962),(440,69825297080375),(441,127558718357548),(448,3800358072196287201305),(449,9076843043636752203878),(457,130857253314761),(459,572010485097603104),(460,9076870068534930358374),(463,6494037630451750895660),(464,1058442680462499884),(465,110512261242924),(466,125907236102188),(475,89070240825411),(479,1572909),(480,108312768168068),(481,109412279795844),(483,124805442584708),(488,7342272559683012468761),(493,247617327444445470081857822726),(496,134152767954988),(498,1053962173867958469),(501,106115624149036),(503,129757943210147),(504,1098983873537318976),(505,101709120864280),(508,179226167279687),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,9076870065234516426854),(514,100067035111527),(516,1107991623957405862),(517,1071986467646193708),(519,15906611327),(521,15638012006),(523,1769972933713297474),(524,7379517376978602893321),(525,1806001730732261442),(526,1751958535203815490),(528,7248552027),(530,74357129229057803381031049),(533,130855642210348),(540,905329638778912864),(543,127558718603308),(547,262470491963644309505084358662),(548,53332488216599),(549,729666712316706881),(550,14462819345579271913478),(551,128657491853511),(553,2393487760056462351299445629517828),(554,12886147096),(556,436899746289025041),(557,120407396073604),(558,129203489095812),(560,237703832053155936910962720774),(565,990909029500059744),(568,90716420538408),(571,130857454641328),(573,163424709428498568361369796612),(574,1067410293069783075),(575,88515585318937),(577,33551602663466231138893870),(580,463922444504809545),(582,954868686333870134),(583,30529029805961730265759748),(584,67103500519891230627397728),(585,4056937535863762914958918949142660),(586,14227767341),(587,463924643527991334),(588,756693258285949060),(593,1513254010118275088),(595,92364614205468),(597,14027432032),(598,128657491853341),(599,14027399264),(600,604183958513249628682848051285),(602,14026940512),(603,941364485729419361),(605,2048733842747781322038237747789828),(609,89070710702212),(610,1099007517063979172),(614,255035597656455968619560566788),(616,262470491963644302907209203716),(624,32039854998554296940249104),(628,3837386685926659637270),(641,119311441764448),(644,119311441666144),(645,119311441272928),(647,119311307448416),(650,119310501748832),(652,16577388646),(654,977397680794959969),(664,8634071639123921993782),(665,14966546578),(670,572010485097168925),(679,121510733455456),(681,121510330736736),(686,995415378645057565),(687,130307497607226),(698,122610245099616),(700,122610244640864),(702,17614238560733868625125099722772783110),(705,999917329072070758),(718,122610379333728),(719,122610379268192),(720,122610378874976),(722,122610110439520),(723,122609573568608),(724,121510061940832),(725,999920078052524128),(726,999920078052130912),(727,999920077515260000),(729,990910679237263456),(733,1049464070926041191),(736,6510272597),(741,11274657832),(753,125351573872676),(757,1108014716520022118),(760,1062977070777794724),(761,68915856024422285364953133),(770,15637749862),(771,16577650790),(773,16040943718),(780,495452590638030889),(789,1031442525658071142),(792,109962437927015),(805,900808995714433052),(830,905324141758152862),(834,531457195313979417),(835,869295895434625168),(837,40878588658308655252281199112474664996),(864,8560320698775345209508),(874,30238650376217),(876,69826370822199),(879,15301640237),(898,1099008066819752038),(902,69218936178212807294337126),(943,14647012050793696116740),(945,33551713334923474141462572),(948,14228652116),(951,172881056634402425068398018199786461724678),(952,3219725),(955,1062960024790573152),(963,3837377681477190623237),(964,3219739),(965,7248552021),(967,3984965149814021595204),(969,3318049),(970,3350817),(975,609136625364764877852272533606),(977,468429893160771625),(989,3350845),(993,89070240825351),(1005,106114550341728),(1006,3837138964855463813125),(1013,360328107062009881),(1015,391847256132993049),(1022,900826040695652489),(1023,22542136057861),(1024,531454995149824019),(1026,900808995714924616),(1031,756693807639068712),(1034,436899746758729745),(1035,1026909785281298532),(1037,1108014714238320742),(1039,8191322758109136601190),(1046,100063477383175),(1049,7969898771131109802080),(1057,70125667490469417988964485),(1058,262472306053458114634186244119),(1061,604183656060523895077528502472),(1065,1108014716520284262),(1079,729666712316706840),(1081,14295867554),(1087,4686022498754461663263),(1095,864780198695960640),(1103,100059853537308),(1110,819744202422255670),(1112,752698978318211617057430175752),(1124,423386199433338905),(1132,122607426191521),(1140,391851654649405465),(1145,12953460894),(1155,70125815077932806009831520),(1163,106115691372688),(1176,1044941227764793508),(1180,75566940622974765004636292),(1183,11879653534),(1186,69822948237350),(1196,117110874611776),(1204,106114751733918),(1208,999920078052008032),(1210,7416419875631530279070),(1218,999917878827917408),(1222,604184865318429938479321612420),(1224,8412616117598292582454),(1227,7950996749916597936591788721905699),(1228,609131789255712046175146475545),(1231,9076798003793328914582),(1234,38387305919409498479984711),(1235,486445391383207977),(1239,1071965574308085862),(1243,463904850171019305),(1244,3837377684775725506565),(1247,53332622442525),(1250,1049448671051579432),(1253,5839167517),(1256,70125851980432551737630896),(1264,9076761955202013356184),(1267,125909316288644),(1269,3837377671030823256069),(1275,531478637602889783),(1278,97318120980524),(1284,15369437347),(1285,134152768004259),(1286,106114214813798),(1289,1031448573777617060),(1314,130307497607301),(1315,90719507546152),(1317,4685936913316762279977),(1319,9076798002144061079635),(1320,69822948237334),(1325,50583239729157),(1332,14295515194),(1334,116559104868380),(1335,869295894494970001),(1345,64874877435911),(1347,7932928714643804045465),(1348,40134926082070),(1350,7181475932),(1357,40134926139417),(1359,436889298781052953),(1360,1053962173263970376),(1361,55531511914569),(1363,959372285088833600),(1368,50583374045252),(1372,125907034849449),(1373,6174728277),(1379,47832447057945),(1380,129756332163183),(1382,3837386664484236722211),(1383,391847256133091353),(1384,6174711859),(1385,9003042556540749619285),(1388,6510256210),(1392,3984965149814424248325),(1395,70125851980432551267803281),(1397,30238247641096),(1399,47832447000584),(1401,69826907979838),(1402,31435650392684366317953041),(1405,604186074354943536047022768328),(1410,67626139820100),(1412,3800421139085892444185),(1416,869295894964674705),(1418,436895895783735321),(1419,125357748199465),(1420,1076482915011870838),(1436,423386197889835033),(1444,83018027180057),(1448,130856716443824),(1449,8191327264457341984921),(1451,70125113998062017867710609),(1454,8523710556),(1455,486445941139071012),(1456,3984965149813551734820),(1458,67077457846357),(1459,128657491853370),(1462,4161200135),(1465,8227779338261177638934),(1466,4353823444802960932889),(1471,4058752127208035762198),(1477,1053962173935091798),(1483,1053962173263904832),(1484,6174711827),(1485,382836206641291283),(1488,53329065615377),(1489,2576128492272046993798200480104454),(1495,105563384447004),(1500,1053962173263822902),(1502,74356833941526190629372056),(1507,204807),(1509,609123930057148783290159931400),(1514,6510305365),(1517,1053962173263708200),(1521,819722210310119483),(1522,486445941139406884),(1523,572024230804463647),(1527,52228950056985),(1531,172883715516359266756832274683508545830942),(1534,106115086336028),(1535,6107603012),(1537,3837233542096906035205),(1541,101553347930352102320373776),(1542,2147688455),(1546,999917328065290387),(1548,3800421126440300650521),(1552,134153372098724),(1553,486445941138989091),(1556,22541934731281),(1563,53332622417945),(1568,3837377657284981891077),(1573,9003074083389556687011),(1578,65965048824849939653355528919397318662),(1582,486445941139406916),(1588,6174711875),(1589,12013568054),(1597,3837251568591855493145),(1601,1031430429821206556),(1609,463904850439495721),(1610,12013568058),(1611,468429892288323589),(1612,73753035317168062841823365),(1624,7248511061),(1626,6174761045),(1627,125907034775597),(1629,531457195314110505),(1632,572013781484757033),(1640,1053967671761666148),(1645,1053962173263577112),(1652,53331682893849),(1661,1253441),(1664,70124486763723117422739619),(1670,4685936917165052977193),(1673,67076987985997),(1674,56631627194409),(1689,6510256196),(1692,59380406591561),(1693,14227767361),(1694,122608365330550),(1695,549494686386659373),(1697,54429986775078),(1701,125907034775718),(1705,2576168112700570624422408457125954),(1706,117655663714311),(1708,69826908110910),(1710,10872184860),(1717,105563989155904),(1718,12885426205),(1719,328789163828871193),(1724,963840147165290563),(1727,59380608049219),(1730,10268188700),(1738,534852968530387177594783252633),(1741,100064081920067),(1743,531481937547378695),(1744,125357748199527),(1745,532504),(1754,391847256401567769),(1756,118210252169369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x984156835b172d 0x67c240864f00c6 0xaf40008146833f 0x2d7436081330326) (w 0x3c00b82ab13ce 0x19e432c85370a9e 0x18c04e869d0d32 0x18e0cf864f0902)) (q (w 0x4ce155855d0651 0x1a7409982610559 0x67c03184810c9e 0x196429b82f480c7) (w 0x51e00080868267 0x5f426e828f1321 0x51c55d88ed06be 0x4cc5ae82670fb6))) (q (q (w 0x1a6c33c86590a6e 0x18c11b8341066a 0x4ca0a3c007055a 0x51c5dc8bdb0002) (w 0xcd432786790902 0x4ce03182370682 0x153c298833b17b5 0x8dc19a83410266)) (q (w 0x14dc33c864f00c6 0x5e2031c4810cb2 0x97c0e884030c0a 0x18c32c853716ba) (w 0x3c00b83c7089e 0x5cc240854f0032 0x4cc17182de8267 0x10ec072806a8267)))) (q (q (q (w 0x153c257850f15ce 0xecc15f831a80d7 0x14dc35285a9096a 0x19a420781d0828f) (w 0x1204031819f812e 0x6a45ae831a846f 0x14dc0a386b105da 0xa820a3c0630cb2)) (q (w 0x274328840f04be 0x18c2408331074e 0x103c18d4147828e 0x16a425a83b104c3) (w 0x67c03181470d62 0x8da0a3c0630902 0x6b42f5419f8826 0x2740b9840f04be))) (q (q (w 0x104c3588331033e 0x18c24084af0622 0x5e41908328833f 0x1944054855d0542) (w 0x4cc031848108be 0x67c0a386050d46 0xf1c20140a984be 0x3c2278019002e)) (q (w 0x4cc29680828267 0x97c054817302f2 0x51c30280630902 0x126421a4083881e) (w 0xb7c1f2800f089e 0x12bc24081b906be 0x1642a780630622 0x1fbc48240a98a1e))))) (q (q (q (q (w 0x4ce10a8c9310d2 0x4ce0998d1511e1 0x2a635180a90769 0x4d4028884300d5) (w 0xc4425786b111e6 0x30645c5406b8a1e 0x4cc16f8cdb0a62 0x22da099c54f0902)) (q (w 0x4cc43188a50172 0x48c18883b106c6 0x2a41a183350d46 0x2e6031808300d6) (w 0xea4099cb5d053d 0x196429b80b90b42 0x18c041806b0152 0xea432c81328173))) (q (q (w 0x4ce28784af0036 0x2e40998b5d0315 0x196429b806b0152 0x562035c0630106) (w 0x324c47c88691062 0x1204141855d113e 0x1c4183839e8153 0xc6205cc55d0032)) (q (w 0x1bcc087821515a2 0x2e4156817d021f 0x120429b80a905be 0x1ac0038083073a) (w 0x2a62578343066a 0xbc42db8ae10999 0x22ac45288a71176 0x9fc05080a910c6)))) (q (q (q (w 0xe9c1d4840f0636 0x20c32c83350686 0xd8c00380630622 0x23cc1a7406b80d6) (w 0x1ac5ae82870636 0x20c07d85370cb2 0x982035c0630622 0x1ac31a86b105da)) (q (w 0x1f6a035c4af00c6 0xc92041c5a105f2 0x12b2054c18b04aa 0x153c24082e305be) (w 0x95400a40b980b2 0x1e3c00341338316 0x1a0a3c6590a6e 0x51e05c8147079e))) (q (q (w 0x5f612e82591541 0x4cc4a680951295 0x51c240817d00c6 0xc2c45740958172) (w 0x188458b8193048a 0x120404a86131b42 0x4cc55d897a812b 0x9d405c89730a6e)) (q (w 0x2560318481012a 0xf604a803d051d 0xf414783570abd 0x9bc08c403d812a) (w 0x142c14f81770556 0x62c12a84f70a02 0xaaa04ac017089e 0x145405e829f0636)))))) (q (q (q (q (q (w 0xf0421984370b3a 0x113c00c80170d62 0x12043348635148a 0xaaa05cc03d095e) (w 0x1ac421983310a2a 0x3c1e0844f095e 0x772007c019002e 0x14dc5cb813d1576)) (q (w 0x20c1d840178902 0x1a8c00b808380d6 0xf4240809d001e 0x20c01e400f8172) (w 0xa82041c6a3002f 0x17ca05ec25104f6 0x104c31d808306b6 0xb7c05c803d0cb2))) (q (q (w 0xefc16f4083801e 0xc6c14e829e8173 0x1ac405c82ed11e6 0xf4257800f0106) (w 0xa7c14e88f2801f 0x5e01e806b002e 0xb7c00b835b1235 0x3e240800f1716)) (q (w 0x5e1ae806b1235 0x3c294806b053d 0x2aec3b4406b807a 0xab414f801700d6) (w 0x14dc00785290a9e 0x96404a400f807a 0x5e09986dd04ba 0x3e0318481001e)))) (q (q (q (w 0x18e16580c71a75 0x1aac035c40f001d 0x2560f68d008107 0xa8205cc46503f9) (w 0x4cc20041198326 0xfe411e413d86a2 0x5de0c582a2828f 0x91c12089eb08f5)) (q (w 0x15407a80f901fa 0x18d41f1837281f3 0xc6c1228118833f 0x8720d6c25f0326) (w 0x1fac2ca83fd0aca 0x7b643f832e83bb 0xa54149802b00ed 0x7f61ac89088057))) (q (q (w 0x3642d785330011 0x6ec537421d8072 0x3b417e8816846f 0x90606d86ed061a) (w 0x7a448f83590071 0x9d6242807684c3 0x1b7c18082611211 0x13ea130c1e9123e)) (q (w 0x36c267881f0a3a 0x7c402688170c0e 0x1d8a141c4710406 0x25cc3c58d3308da) (w 0x3c42b082830482 0x294436c837105ba 0x1bc408e893b06ea 0x984484800312f6))))) (q (q (q (q (w 0x6bc16886868483 0x24241ac81510342 0x7a448f824111e2 0x9bc12880c082a3) (w 0xb440fe81a08183 0x7a448f83ad075e 0xd640d783b483fb 0x7f418d890903c2)) (q (w 0xd5c0f4891f02a2 0x158414b41519212 0x7861b184f316fe 0x6b20fec1370201) (w 0x64c3588477096a 0x98637b8b748483 0x4d400088f31591 0x4d625785090416))) (q (q (w 0xa2432f87dd09a1 0x445cc8cb108da 0x1342141c5411a66 0x40c9420d841a) (w 0x169c35742958cf2 0x15940f642978762 0x3152151c7130a76 0x15f416182111002)) (q (w 0xa7a108c6f706da 0x15d466842bb8316 0x1ac16f82910b56 0x23c42578509026a) (w 0x247c1a088bb066a 0x2a6c4a8413583d2 0x5441a088bb026a 0xafe0f4891f02fe)))) (q (q (q (w 0x5fc15f8ac712f5 0x54419a88f10762 0x7a448f86df0662 0xb0e1848908857f) (w 0x2aa113c2270205 0x89c12442cb953e 0x65c22c42e388f6 0x296c57582e305eb)) (q (w 0x15416589730a82 0x1bdc49d885512a2 0x22ec36f803502ce 0xcd447882bf0682) (w 0xbe60a881e9123e 0xafc1a08ba11175 0xbf60f4891f02a2 0x854699815712e5))) (q (q (w 0xbe408e801d1806 0xd40b382fd044e 0x1b7c15f83411176 0x247c19a88f10dee) (w 0xb0c42a81e902a2 0xafc01a893b05fa 0x23c41a088bb0dbe 0x7a448f8151066a)) (q (w 0x14140ed8582803b 0x55c165895082af 0xc4bd83411176 0x741b1873b0ac2) (w 0xcd447886f70e26 0x55e0f4891f02a2 0x16ec02a832303b9 0x77645d893b12a2))))))) (q (q (q (q (q (q (w 0x77421681db0825 0x190435786ab0936 0x25cc2a08b650cb2 0xe9c1a088bb02ae) (w 0x356433c800312f6 0x741b1873b0ac2 0xcd447886f70e26 0x55e0f4891f02a2)) (q (w 0x55c0edc6df0069 0xcd447883411176 0x55e0f4891f02a2 0x7762d7806b0d5d) (w 0x62c15fc295096a 0x24241788acf12f6 0x22ec19a88f10636 0xea41d383630682))) (q (q (w 0x5440f4891f003a 0xf4440d42c382ae 0x1abc66889510936 0xabc09a86070412) (w 0x25141ac806b055a 0x242400286df1982 0xe9c1a088bb023a 0x356433c81570752)) (q (w 0x23c437b801d06c6 0x7a448f8151066a 0xcd416181010586 0x4060f4891f02a2) (w 0x77425781fd1211 0x55c1d483a70202 0x1cec2b08d590cf2 0xb0c389801d06c6)))) (q (q (q (w 0x54419a88f10dee 0x74a00ec1e9123e 0x25cc18b850f020e 0x10e44bd80fd0016) (w 0x24ec42a84af0416 0x2943138b170dee 0x3ec19a88f11176 0x247c0a88341003a)) (q (w 0x57445d400b83d2 0xcd44788341003a 0x76c0f4891f02a2 0x23c400583411176) (w 0x7a448f8151066a 0xed414388f28017 0x761a181ab075e 0x21f207dc35f01b9))) (q (q (w 0x24241ac800b01ba 0x4064798b108017 0xed41d7828705a1 0x4a614e8128820f) (w 0x104c051806b120d 0x6f44194135895e 0x55e03585aa82a3 0x6b20aec29d0b5d)) (q (w 0x104c17b81bd88ee 0x12fc4dc805a83a7 0x36145d7405b8d86 0x102c1488b9683b7) (w 0x7a60cc82670566 0x102c14e816d053d 0x2ac41e78913095e 0x96413281331236))))) (q (q (q (q (w 0xab4157806b0556 0xa7a0b6c86b0a6e 0x134c00241fd84f6 0x12ac00c420b82da) (w 0x4cc05385af04ba 0x64c03d822f0316 0x21ac23f820a8033 0x1234178823e80f7)) (q (w 0x97409980bd1236 0xacc47b82910556 0x6c404f82670816 0x244c25780050346) (w 0x21ac269816d00f6 0x29e055876880f7 0x1ee0ed800b00f6 0x29a05ec0e70895))) (q (q (w 0x1ee0ed807b027e 0x104c35882c10d15 0x64c05f8913095e 0x78c3b489a704be) (w 0x1ec05586630c46 0x1ee03d835b0016 0x76c43180ab01e5 0x14540e1407b80f6)) (q (w 0x11d40e48b50814f 0x4cc14f825d0aba 0x142c0c5807b052a 0x8bc02f804282db) (w 0x36e45a98d6b04ee 0x237c17d8339150e 0x17e0c5850b02da 0x3652094c0990251)))) (q (q (q (w 0x102c133819300a2 0x145403584af0252 0xf241e7835f1226 0x2c02f891b1562) (w 0x17e03d87690a96 0x69c2558267002d 0x62c28585ab0b5a 0x16ac0f481a6802f)) (q (w 0x145425780a70252 0x2ac41e7835f1226 0x2c02f80171236 0x39403d87690a96) (w 0x13640788a4e802f 0x12bc00d817f0242 0x243c41a80c51226 0x244c2848abb1236))) (q (q (w 0x9544878835018a 0x152c55d891b0316 0xa742cf82b280bf 0xd8c60c40a784ca) (w 0x8cc14f825f11be 0x96413280a7002a 0x21ac2a9854f0556 0x29e02a8aee802b)) (q (w 0x102c062c2910555 0x5bc0cc82b301e3 0x143c257846b0b56 0x237c14a80a71226) (w 0x1222053c01510d6 0x9f400c884b0972 0x3b454d888f02fe 0xbec376895901b6)))))) (q (q (q (q (q (w 0x13ac09240199226 0x16b424d817f0fd6 0x15400c85610b56 0xb7c06240199226) (w 0xa740cc830502a6 0x96413b80f0818b 0x3c6119829f04ba 0x97412c84ab0555)) (q (w 0x314109823301e2 0x29c00a89130032 0x21ac02f87691236 0x6603d800b002e) (w 0x29e159842b0555 0x64c1f280510869 0x50c05d80a704ca 0x11ac2d5816f0332))) (q (q (w 0x5400c850f095e 0x17c3b4891b06be 0x2c03d801710d6 0x9641328132802b) (w 0x16b44b881428033 0xaac12e854f01c6 0x131c28189850032 0x54028c18b049a)) (q (w 0x21ac03d805f0ed2 0x121a00ac00b002e 0x99415583e50522 0x50c0cc80b5014e) (w 0x5e23584af02de 0x1ea02fc26703f9 0x5600a807b86ba 0x5600a807b1151)))) (q (q (q (w 0x1da403dc14d11ed 0xa4c13a808a814f 0xa7c5b989ae8117 0x29a062c3630412) (w 0x31413040e38156 0x3f447b82f1159e 0x100448d82130dea 0x36c44740c5880e)) (q (w 0x3c6076825113c2 0x1b403580170b55 0x314489850f095e 0x21ac02880f111be) (w 0x54053800b01ca 0x2743bb401781c6 0xad449f818d04ca 0x18ec25781291066))) (q (q (w 0x2a8c489851500d2 0x5c00580dd0a96 0x26ba034c769002a 0x188411a82130456) (w 0x2c41a89130802 0x11dc5cb406d89ce 0x97c302819310a6 0x1a45538014818b)) (q (w 0x38e3318d3880d3 0x68c156893f13a1 0x18ec257801b0b56 0x1aa2078c18b0a12) (w 0x4a60358b9704ca 0xad20a6c2ad055e 0x12440d181b10562 0x18ec257812b029a))))) (q (q (q (q (w 0x38c48980f11236 0x1a443588df0ed2 0x3c60058015002e 0xf5c0ef871709a1) (w 0x1e3c5f28a8d0e5e 0x4ae11086631732 0x198c078854b1961 0x3c600580170ed2)) (q (w 0x13cc49f83f70189 0x3162b0829d0332 0xc5c1fb8209135d 0x31414f836311d2) (w 0x1bdc48984010426 0x3c2062c91b01fa 0x153c09441538156 0x5440e241298aa6))) (q (q (w 0x16ac14e814300ce 0x18ec257812908d6 0x2c02880c50a1e 0x1a446f886b002a) (w 0x1242028c15301e2 0x272033c1a3053a 0x99413381930572 0x19c49f82b50eee)) (q (w 0x1b431d84af029a 0x1a400b80151236 0x1da2028c76900a2 0x5342d5406781c6) (w 0x244c31d84af0a12 0x2c028818b00ce 0x560558017002a 0x5600a835f002d)))) (q (q (q (w 0x5e67d813f0ed1 0x14625781570eed 0x5200bc0170029 0x336a00ac01701d6) (w 0x10ac15981dd0332 0x62c43c4017896a 0x1a62a9827c80cf 0x1b60dc8343020d)) (q (w 0xec414380170635 0xa4466d40178662 0xa7c14b819905be 0xcc400b87db04fe) (w 0x540368863052a 0x5c06e811a802f 0x2741af8016813b 0x2761328530802f))) (q (q (w 0xec2036c06d0029 0x30400a40c58072 0x1b600b806d10ce 0x34540c940f181f6) (w 0xecc479829d053e 0x1f6c68a8230820f 0x9bc19a8409020e 0x3c4431886704a2)) (q (w 0x1b400b80150016 0x62c59c8904802f 0x3c10e406d8ac2 0x227c14a84b50816) (w 0x3e00a839d00e2 0x40c6208be308a5 0xbc438c86851976 0xd8c3118b6d00da)))))))) (q (q (q (q (q (q (q (w 0xb441ce82bf0dee 0xc6c0dd80a1050e 0x10ac1598bb880db 0x3c625a819904c6) (w 0x1c2dd8509021d 0x14dc035809d0d66 0x77400d85af0326 0x3c03684b501e2)) (q (w 0xa1c18d82d10376 0x3e005801506c6 0xa5c634847d0401 0x188c003854b052a) (w 0x704499875e80db 0x6fc07e80f5069a 0x3b461481210daa 0x62c60687ff00da))) (q (q (w 0x16942d0817f018a 0xb441d887db0536 0xa445dc406d853a 0x1b4133840b0566) (w 0xb441d887db0b4e 0x32036c29d0332 0x3c036829f04ce 0x5c060800b002a)) (q (w 0xacc5ed400d802a 0xc6c13184b50856 0x862007c199053a 0x169c133840b0566) (w 0xec40cc829d0fb6 0x3e00a8331001e 0x16ec5678509116d 0x77403581930d66)))) (q (q (q (w 0x12d417885af0036 0xc6c45388a50376 0x6e00a836304de 0x6c14f82670165) (w 0x540068331001e 0x350c472400d802e 0x1004201820901ee 0x269c3d185b503a6)) (q (w 0xd8c0f186230cc6 0x9bc0c5826304da 0x772007c28711e6 0x269c25a819311e6) (w 0xa1c18d81bb001e 0x9844a6400f8cc6 0x1b6c201820901ee 0x97c0e982a10802))) (q (q (w 0x198c14a89a716be 0x6e00781e30c46 0x1b6c201820901ed 0x74c150840111ca) (w 0x6c4d3825f0326 0x198c14e818b11e6 0x2c00a800f03c6 0xa7c4d381928037)) (q (w 0x3c331801b00db 0x2ca00dc00b002a 0x1b6c20084030462 0x9040c981190826) (w 0xa740c588f3134e 0x2c00a800f0cc6 0x5c006801b04a2 0x5c00a800f00da))))) (q (q (q (q (w 0x172c005800d0cc6 0x541a0800d801a 0x5e1ac802e801f 0xc6c006800f046d) (w 0x3c0d4400d802a 0x5da006c00d002a 0x30a4270400f84aa 0x2a3454f82210022)) (q (w 0x562a3818f0b36 0x166c54680b918b9 0x3e4092401b8842 0x3da017c62300aa) (w 0x2f2036c0551796 0x2a8c489409d81b2 0x63c58a40b38746 0x1cc20284928173))) (q (q (w 0x1c614c829300e2 0x29c039cd6d0155 0x3c63c58768817b 0x1da207bcda30179) (w 0x2f407b80c701d6 0x40418d40c7877e 0x6941d740f7850e 0x7207bc0f7075a)) (q (w 0x39c22e40f986be 0x6bc18d410181b2 0xeba081c3ad076a 0xb9c4b4831b0342) (w 0x4aa083c3410206 0x22ac41284a70a82 0x341af8615020e 0x2c68a800b018e)))) (q (q (q (w 0x6bc47981bc821f 0xed208dc1930342 0x11dc35881ad0186 0x43c0c9860505d2) (w 0x30e2e580c70682 0x5a435484a90359 0x1a092c1930826 0x12094c0e516ca)) (q (w 0x1c4446c812902ca 0x6b408c829f0902 0x23cc17682d9050e 0x198c20981d3024a) (w 0x31a08cc25f0326 0x61c017412581f2 0x20c447e81cd0422 0xd5c210854510d2))) (q (q (w 0x78c10d8d7f0282 0x227a017c6630c46 0xd7c094c39d0182 0x31c08c8125005e) (w 0x3400580c3021e 0x30e2a28210805f 0x43e0c9833103a5 0x177c35b882d091d)) (q (w 0x194c0aa411996be 0x75c05a80bb0306 0xd041f583b50636 0x40a05ac1f705b6) (w 0x37402b40bb8662 0xe741f980ba8207 0x1a05dc02f018e 0x21c412981258156)))))) (q (q (q (q (q (w 0x4a4434804d021e 0x2ec00680c7003a 0x3da05dc02f0016 0x31c05d83150686) (w 0x3de08380b08177 0x31a058c3410161 0x21a07bc00d01ee 0x31c01780f7016a)) (q (w 0x31c0178034816b 0x4a405d800d016a 0x238400a40f7818e 0x41e01a80c1000e) (w 0x1bc0a480cb0275 0x128c3f287710f12 0x484224801b0cc2 0xd643ff8a9f1742))) (q (q (w 0x33a40c789bf0a8e 0x41c269801b8c46 0xbc05d80b501ee 0x36005800d018e) (w 0x32ec36c82dd0905 0x4e45cd402f86ea 0x1be20d84d10f1a 0xdc4528814505dd)) (q (w 0x283443740b586ea 0x34fc00540bb90c6 0x172063c00d0e26 0x2ac24a40cb86b6) (w 0x2f5419340c7818e 0x3de41a890f1ad6 0x1152063c35f018d 0xd7c194410781f6)))) (q (q (q (w 0x41c063834105d2 0x3ec68a8862821f 0x354a090c00b021e 0x152414685610282) (w 0x1c4c13985370a7e 0x188c436800d0de2 0x2c08780fb10c6 0x41c0908413095e)) (q (w 0x182c66d4129818e 0x11ac09a80690a9e 0x10e409480070a1e 0x48407d80c7020e) (w 0x21c45b0810280d3 0x218c0f1862300d2 0x2c331810f01f6 0xdec125406986be))) (q (q (w 0xd0417483288207 0xe402c846a820f 0x269c0a08bf680b3 0x2bcc45b837d0c46) (w 0x14242b080d71192 0x14dc29f85b30b5e 0x227c0038b5d0442 0x5cc01c810700b2)) (q (w 0x1a4389800b0cc6 0x31c25783bf073a 0x35e1af800d0de2 0x1ba071c0e3115d) (w 0x20fc6a98b9b02be 0x325c2f181410232 0x78c31180bf1846 0x42429f854901c6))))) (q (q (q (q (w 0x227c1ab86f10e26 0x198c5ae839d02e6 0x31c1df81070016 0x49403480d7001a) (w 0x4dc48d406986be 0x5ec1d540bf82d6 0x31e4ba842502de 0x166c32c849b0041)) (q (w 0x1504006806916ba 0x1a4059800a8043 0x19e46ac40b38a82 0xa8c20b81ef089a) (w 0x88432c865b032e 0x2c0348b5d0042 0x862a0800d0de2 0x7bc14986550089))) (q (q (w 0x19f407880990cb2 0x244c01088df029e 0x2cc22a8835121e 0x7dc006811313fa) (w 0x44c4548aa300d2 0xe8a010c5410016 0x45406e40b380d2 0x150400580b31546)) (q (w 0x101403a8b648167 0x1d6006871300d2 0x8a426780d1018d 0x24c403a80bb0c0e) (w 0x7dc1a083030046 0xc3c034833110f2 0x1d631d800d0006 0x9ac26886c7038d)))) (q (q (q (w 0x2f1c5ea8ad90412 0x176c0fb89310526 0x31a45cc8d3307ae 0x2d7411086590cb6) (w 0x34005863b00ea 0x1d603483310a82 0x39c06c8a0d1009 0x2d7405c865900e2)) (q (w 0x1d443881f70682 0xcc42a0800d061e 0x444437407180d2 0x19f403086cb0132) (w 0xc0c610809516ae 0xcc443381f70682 0x126c40a40758c76 0x19e433f86ad1746))) (q (q (w 0x31a40f689a5047a 0x196432d86611b3e 0x2c2db861516ca 0x150400687130de2) (w 0x23b436580c6812b 0x34c0688abb061a 0x184456822918d6 0xd041818a0d1262)) (q (w 0x1d404a802503ee 0x1a419885410c76 0x159c27b894c804b 0x196c33081ed0ac2) (w 0x10c36586d116ca 0x14740fb814f1842 0x9441f892511ca 0x1bc4005806900e2))))))) (q (q (q (q (q (q (w 0x8405985410e26 0x15040058aa3001a 0x17fc10784d0804b 0xf5c4d282a302b6) (w 0x34cc32d866103da 0x2c2db861516ca 0x150400687130de2 0x2d44534061861e)) (q (w 0xc03088b707fe 0x94c45788251156 0xe005800d0de2 0x82422381eb0811) (w 0x8f42ff870f0cfe 0x159c2b589a5116e 0x196c33082a303da 0x2c2db861516ca))) (q (q (w 0x150400687130de2 0x3052030c8251156 0xcaa038c1b31a7a 0x1b3c21b82990d36) (w 0x308401180310052 0x104c1988a47101e 0xffc03883ff04b6 0x19840f68567116e)) (q (w 0x22940308b650cb6 0x2c412988af0006 0x8401288ab104a 0x1bc400580690a82) (w 0x552001c00d0e26 0x21cc097845d00ee 0x8dc1f080ed01b6 0x7dc1a081070602)))) (q (q (q (w 0x142010c0690dda 0x8428783111632 0xa1400687130de2 0x7c447402180d2) (w 0x237c05f88f6803f 0x9633c81468047 0x8601080eb00e5 0x229a018c0690589)) (q (w 0x3401888a5026e 0x5ac45340518042 0xc44528051116e 0x1460108863001a) (w 0x144030c0eb1151 0x22a028c0e50042 0x1f6c0dd81f104f2 0x164198846b037e))) (q (q (w 0x162038c50f01da 0x1840288021010e 0xd6453440218042 0x1bb41a080ab1416) (w 0xcd41f082b680a3 0x3d417140598dda 0x89c62080551512 0x188c00686f100d2)) (q (w 0xc2447e40618016 0x89c6208d9b00c2 0x1a46148bc70daa 0x2c311800d0de2) (w 0x612030c021073a 0x158447685af09d6 0xd8c2988af301d2 0x5fc0f883b10742))))) (q (q (q (q (w 0x36c54d8a89115a 0x188c00686f101da 0xcc437680210016 0x184472841900d2) (w 0x5cc18a80210476 0xd6432a8b668043 0x154c03586af0056 0x1c4257808f0a9e)) (q (w 0x3403481730662 0x8607280ab0042 0x4c2011c02308a9 0x35b2010c0ab0042) (w 0x265a015c0210226 0x2aec00884d1082e 0xac034835280c3 0xfac0eb83b480e3))) (q (q (w 0x1ce0fb82db0682 0x19640398aa3115d 0x34034800b16ba 0x92039c54b0056) (w 0x105c35780270f9e 0xcc425781f3116e 0x198463489cb0022 0x1a45ae86590cb6)) (q (w 0x34015800b0042 0x4603984070a96 0x2fdc6a9818117dd 0x32d4551848f00c2) (w 0x2f1c4e58b9918d2 0x198432d87130de2 0x188c006878716ba 0x962a5800b0022)))) (q (q (q (w 0x1acc33c86190825 0x12ea013c4af0d5e 0x219c01388711732 0x1e1c012886d103a) (w 0x5cc5ae86590cc2 0x44311854b0662 0x2c034800d00e2 0x8400340118056)) (q (w 0x17e415440118022 0x229c5ff8411128a 0x12bc4578621079e 0x19e42b081dd0936) (w 0xd8c1108d5915e6 0x41c1d8889f1156 0x44c01c833102e6 0x34378800b0042))) (q (q (w 0x1ea012c01100d2 0x44c012802780d2 0xccc47e40258042 0x174c4fb402b90d2) (w 0x32ec24184bd17fe 0x245c634889f0056 0x126c25784b50b76 0x356433c80830d5e)) (q (w 0x2a3419880c506c6 0x1429b806b0e5e 0x8ec37880210226 0x344c008803900d2) (w 0x34389800b004a 0x1a40088039063e 0x8408980268023 0x16c26d40118022)))))) (q (q (q (q (q (w 0x1a012c6230bb6 0x672008c0210022 0x1e4c2b28397015e 0x44c3db87b90836) (w 0x442a0800d09a6 0xd84660802e8043 0x44c034889f0042 0x2d74330865b09a6)) (q (w 0x1c4c2a0887f18d2 0x4400686f10016 0x2a0c106831c804f 0x2f5426c86c70322) (w 0x198432d811d18d2 0x1e1c389887f16ba 0x1bc40058b990c46 0x23740088541001a))) (q (q (w 0xae08e802706b2 0x1f8c0ce8aa31815 0x2840db841d0f2a 0xeac1b1891705ba) (w 0x47426981130356 0x150443f800b18d2 0x4400686f10e26 0x19447e402f867a)) (q (w 0xbc1ac8253120a 0xcc4015833d0396 0x2d74330865b00d2 0x2c00887130a82) (w 0x42015c00d0de2 0x3da001c4d30006 0x196c3308c971732 0x2c015862316ba)))) (q (q (q (w 0x150400684d30226 0xa015c0030022 0x245c10f4027804e 0x6543b780a1011a) (w 0x134c089806906c2 0x34cc2ed887f0042 0x159c43c80270e1e 0x198432d825303da)) (q (w 0x2074389862316ba 0x2c378800318d2 0x8600680110a82 0x2e8c3dd819506c1) (w 0xa8c0f68af5036e 0x44c0348253004a 0x198432d871309a6 0x1bc4634862316ba))) (q (q (w 0x442a0800b001a 0x7e420b40258006 0x91c45885db0f5e 0xdc01d807d010a) (w 0x134c0898021004a 0x188c5ae86610cb6 0x2c006800318d2 0xc54010c0110a82)) (q (w 0x2c6348021002a 0xac00180110a82 0x243c00a84548043 0x2c015802100ba) (w 0x8ec26981130022 0x160c45b40038006 0x4400685610ace 0x4400681ed115e))))) (q (q (q (q (w 0x860018006802b 0x14400a40258156 0x2d74234865b181a 0x1bc4005818f0b36) (w 0x442a3800d0e26 0x283415b4015804a 0x144452402790c6 0x303461b804b0057)) (q (w 0x166c5ae849d0cb6 0x2c013818f002a 0x442a3800d0e26 0x1a400d4015804a) (w 0x2c00880250006 0xd64013c8690037 0x32200ac025002a 0x12c0088025031e))) (q (q (w 0x63c2cd89bf0a7a 0x367c01285470e26 0x3437885b70022 0x218a017c00b0c2a) (w 0x9c015802f00a2 0xd645ae865b0cc2 0x151c006800b002a 0x33a00ac0250022)) (q (w 0x196c3308c370a7a 0x23ac0c78b5d0b36 0xc00a884910ee 0x151c00687130016) (w 0x9409880250022 0x2c00d80308017 0x2e034800b00b2 0x840058d6d0049)))) (q (q (q (w 0x92005c02101ca 0x1bc46cd401186ba 0x36008800b001a 0x36c07683e1076d) (w 0x24bc00683350dda 0x2c034890f0006 0x2e2e880038022 0xd7c006c2710005)) (q (w 0x2ff200ac0ab0023 0xd6c0b1401b86be 0x9637480028043 0xa013c6390005) (w 0xf7c001402b87c6 0xc63758002805f 0xa01bc1ff0005 0xa3c001403b8c6e))) (q (q (w 0x14621f80028097 0xa02cc5c70005 0x17c4001405b8b92 0x1962f7800280c3) (w 0xa034c5e90005 0xfa400140718bce 0x1d6337800280e7 0xa03dc3e70005)) (q (w 0x7d4001407d8c6a 0x21610380028107 0xa043c5ed0005 0x2c4e2408b8cd2) (w 0x25655c8002811b 0xa04ccc830005 0x32dc00140a186d6 0x2ce64c8002815f))))))))) (q (q (q (q (q (q (q (w 0xa05aca090005 0x352c00140b995a6 0x2fe4c680028177 0xa062c3ef0005) (w 0x88c00140c7857a 0x33e57d80028193 0xa068c1fb0005 0x312c00140d3874a)) (q (w 0x38e1c9800281af 0xa074c1d50005 0x291400140f184d2 0x3de382800281eb) (w 0xa01fc03f0005 0x1c3400141098c56 0x25e04b8002821f 0xa04dc09b0005))) (q (q (w 0xb9400141119426 0x4660f280028227 0xa009c0130005 0x104001411d865a) (w 0x4861b480028083 0xa07fc0ff0005 0xb3c00141258626 0x4ae25880028253)) (q (w 0xa097c4c50005 0x6d400141238246 0x2e00583da8263 0xa09ac19f0005) (w 0xd7c090400393ce 0x7a09cc33505f6 0x10200fc0ed01b6 0x31ea020c519066e)))) (q (q (q (w 0x93c433413b8c4e 0xeec09d89248283 0x1fc45241438772 0x516016829880ff) (w 0x113417982170631 0x1be20b844700de 0x129c1fa813b1295 0xdc3cf810f0792)) (q (w 0x3dc062807106be 0x25c43b803f00a2 0x43e00a86070062 0xc404b81250171) (w 0x1c406c8032828f 0xd7c01f80f7018a 0xc404b810f028e 0x3841e080648067))) (q (q (w 0x2d407d8031024a 0xcc038c34301aa 0xdc04d4033812e 0x1254028409b8062) (w 0x25c3898b65007e 0xce0198659002a 0x90c027804900dd 0x23b41518211014a)) (q (w 0xa2c144865f0296 0x17041af818906ae 0x35546bc8141028e 0x1fc378871310fe) (w 0x15045ae86590136 0x19640388015045a 0xcc116854116ba 0x203a019c015012e))))) (q (q (q (q (w 0x12605a80d501c2 0x196404d80210019 0x543b4871316ca 0xf02019c0330043) (w 0x25405a82ff0166 0x21c027c3410062 0x18140188097006e 0x15045828b6480df)) (q (w 0x21c03483c90cb2 0x5e400285ca80d3 0xfc00e811b0732 0x97c00a80970326) (w 0x760378033001a 0xce09080e118d5 0x1a200ec0110039 0xdc00a8769012e))) (q (q (w 0x1be018801d0c0a 0x34037801d0195 0x15b4081401d8022 0x1be07e88c9019a) (w 0x97c04b81930279 0x64c08e824480e3 0x1c603886cd012e 0x12bc198804b0d65)) (q (w 0x38c00981d080ff 0x64c01f8071095e 0x89448d4013812e 0xfc422a82d500de) (w 0x1da4302803106b6 0x5404b80c9002a 0x1be00680370c0a 0x1bc46f8cfb0919)))) (q (q (q (w 0x21c00e8015009e 0xc401b80970c0a 0x1964082800680df 0x1be03780150136) (w 0x28a038c5cb0019 0xd5c0678b670c16 0x1415682af00d6 0xe40188015012e)) (q (w 0xfc006807101ba 0x22a40798da2800b 0xd2405a82d4801b 0x1400a80dd00c6) (w 0x16008801d00de 0x4a037c09d05a9 0x182002c01d000a 0x118200ec07b0406))) (q (q (w 0x35bc03680ad17ce 0xa9449c406d8de2 0x364073810108b6 0xc428c8335016a) (w 0x14010807185f6 0xcdc0848bbc8043 0xc428c822b0082 0xefc028404185f6)) (q (w 0x1ee2098071012e 0xa9c04381d900d9 0x4ec6ac83c906c6 0xe0c1cc83f50cf2) (w 0xfc028811f0412 0xbec0188519012e 0x3bc31387130de2 0x84020800d00f6)))))) (q (q (q (q (q (w 0x18c0388455106a 0x3606e8005002a 0x543b4813f00b9 0x14020800d0182) (w 0x1606e800d0026 0x12006c35f0065 0x13c05040058022 0x13445a80b1004e)) (q (w 0x14481809911d6 0x2e2008c0ab092a 0x49401880e70006 0x741e0401381b2) (w 0x12c03e80c500c2 0x39c1e34015824a 0x5200ec0d900b6 0x74034401581b2))) (q (q (w 0x1f0c0ac40218062 0x140428083018e 0x1f444f802101b2 0x15046348015073a) (w 0x9e00a835710d2 0x32c41448acd0505 0x31c43787c30c3a 0x2d40ec80851aba)) (q (w 0x9c19a8c2101b2 0x140188541002a 0x8145ae40118022 0x4200ac0050c3a) (w 0x1f403f401181ba 0xbe0178486804f 0xfe01381070b95 0xc461080d9018d)))) (q (q (q (w 0x2407a80788083 0xbb42d781750af2 0x1aa4358806b11e6 0x227c000867901c6) (w 0xe41ce84af00fa 0x5cc01f8027000a 0x35c1e140098022 0x2d7421a81250cb2)) (q (w 0x49c12a804706be 0x63c2cd849b1332 0x3b401580310a8e 0x4606d8505098e) (w 0x4415b80830221 0x2407680db0006 0x23e4418800a8023 0x2e1ac890311ba))) (q (q (w 0x4e40088009062a 0xd7c09a40118012 0x4e4005402b8012 0x272c43c400b8012) (w 0xac004800b10ee 0x384261400b8022 0x461a180d5016a 0xd0c0708c950241)) (q (w 0x2e008800a8057 0x2c004835f004d 0x21b2005c8fd0013 0x2d2409640118286) (w 0xb1c0298248804f 0xe60028215089a 0xd8c3618171053d 0x13a40f38319092e))))) (q (q (q (q (w 0x1430d86f307ee 0x2a8402c810c807f 0x964086404782fa 0x11c01f8b8b00b2) (w 0x102c25a84ab013e 0x6640c5829d0096 0x8540008679053e 0x5140324047800a)) (q (w 0x282c06c864a809f 0x14601880090682 0x2405580131295 0x5429d80c28027) (w 0x433d81670026 0x85441f89250c62 0x140048051115e 0x452009c00902c2))) (q (q (w 0x2447280130012 0x29b41e0812a8027 0xc3405580e70dc6 0xc406c80b5018e) (w 0xa405d880e80a3 0xa4c14c82ff080a 0x12c19883e10242 0x14e0028031024a)) (q (w 0x1c4c058805106be 0xc07280be80b3 0xc4004803b01c2 0xd0c02480d5006e) (w 0x12c198804e8007 0x49401880090156 0x47c02b4049803a 0x4c30f80150a82)))) (q (q (q (w 0xe7444f8049042a 0x111a027c00500b2 0x303417a81cf0a7a 0x19ec33f8547031e) (w 0x440008869000a 0x151c43f83590012 0x15e00286f90e26 0x16402b8a9f10cd)) (q (w 0x374009c013009e 0xd7c1ac802a809f 0x22da009c04f0026 0x1940b5802d026e) (w 0x12c19888a70532 0x240188125003a 0x41c43185cb020e 0x7606e801317fa))) (q (q (w 0xd7c00e801700a5 0x5644384017803a 0x211200ec005107e 0xe412b8d0d1496) (w 0x105c00e811f103a 0x54003853f0312 0x24008861d0e26 0x14000867b042a)) (q (w 0xe7444f80490156 0x1da00ac0170026 0x1abc14c84ab0052 0x494047804b0662) (w 0x5c00086790026 0x4e00a835f000a 0x4e00980890029 0x374026835f0055))))))) (q (q (q (q (q (w 0x3400280170026 0x3600980dd0686 0x229c38c835900a1 0x4e0588053015e) (w 0x561a080090ff9 0xd8c07e800f1299 0x8240be8319063a 0x2ec174812905e2)) (q (w 0x22bc438808d0016 0x5e00280090de6 0xba41a0801501e1 0x1b6c13f800e802b) (w 0xb406b80650502 0x2402180a90032 0x782007c0050062 0x1bcc1fb8db501fa))) (q (q (w 0xa6200cc0050c36 0x12c1988293001e 0x49200ec357001f 0x6445b801d06ae) (w 0x5c00a8863114e 0xd2009c00d0026 0x1410a861d023e 0x34026800b10d2)) (q (w 0x2532005c0050026 0x26dc13083630576 0x85443888fd05e2 0x1400480010cf2) (w 0x1c0ac800e802b 0x76441889050152 0x1400480430702 0x19a003c00d10d2)))) (q (q (q (w 0xd8c023829f0472 0x1c17889b7063a 0x440058015007e 0x4c00082150cf2) (w 0x14379800d0012 0xe00180018126 0x3402680f90055 0xe00280030002)) (q (w 0xd0c001801b0065 0x52c5b240018002 0x214536886f100a 0x10406c8c21016a) (w 0x48401880090156 0xd7c00082fb066a 0xbec19a81210e26 0xcd409080fb0002))) (q (q (w 0x4060800105f6 0xc0b980008007 0x12dc04880448003 0x344039812f0d56) (w 0x3a406981f7050a 0x1401d80250096 0x1e38780268007 0x244a001c1650005)) (q (w 0xd7c0c781351536 0x115400188a900ba 0x7a001c0eb0002 0x260b280010226) (w 0x246a005c0010045 0x35c1e482eb000e 0x15430d8031003e 0x12c00580050002))))) (q (q (q (q (w 0x48c4898043024a 0x24454800308aa 0x3ac0b280050002 0x1e062806e8007) (w 0x18c1df8001014d 0x2f2001c0010006 0x2e0b280098002 0xb5c49f819b02b9)) (q (w 0xec01b8020801b 0x241af800100ba 0x3e000800b0ed2 0x664085819b0921) (w 0x1ac404582ab04ce 0x12bc00686b30252 0xaaa006c0010006 0x40068131055a))) (q (q (w 0x1e0008006801b 0x99c34d819b0101 0x37a008c003007a 0x8cc09988df1612) (w 0x1d4155825d0022 0x3407782d3000e 0xec0188119006e 0x3c005876910d6)) (q (w 0x1e00080050006 0xba006c1990591 0x2dc0068b97055e 0x1aa4132826705c2) (w 0x4257807d01fe 0x16bc133819a801b 0xaac12e81990466 0x3403580750116)))) (q (q (q (w 0x360008003095e 0x4613282590465 0x4e00082ad0599 0x12ac08b899f0555) (w 0x4c2d78491096a 0xb4c02f819b0022 0x94400680ef0086 0x1c454815911be)) (q (w 0x21ac0048835121e 0xc007800b0ed2 0x241af80050002 0x18c055835d0007) (w 0x447b40038006 0xe06e80028003 0xa000c00106b2 0x106ba))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h30 h44 h56 h58 h60 h62 h64 h74 h90 h93 h120 h126 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,Z906,Z1813,(R Z2619 u179 179)⟩,⟨⟨(R u7 Z305 7),Z3959,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1939 101),(R Z2829 u56 56)⟩,⟨⟨Z512,(R Z4055 u93 93),Z512,Z512⟩,(R u121 Z1276 121),Z2222,(R u57 Z3014 57)⟩,⟨⟨Z759,Z4147,Z759,Z759⟩,Z1578,Z2420,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,Z944,Z1850,(R u60 Z2661 60)⟩,⟨⟨Z334,Z3979,Z334,Z334⟩,(R u7 Z1139 7),Z2029,(R u120 Z2895 120)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4074,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1372,(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨Z787,(R u30 Z1609 30),Z2465,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z982,(R u37 Z1875 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z368 71),Z4000,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4094,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u90 Z1431 90),(R u62 Z2341 62),Z3251⟩,⟨Z811,(R u101 (R u65 Z1692 65) 101),(R u57 Z2506 57),Z3610⟩⟩,⟨⟨⟨Z183,Z3939,Z183,Z183⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4036,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1222,(R u74 Z2158 74),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z722 7),Z4119,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R Z1521 u26 26) 30),Z2382,Z3323⟩,⟨Z876,Z1751,(R (R Z2565 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,Z1819,Z2642⟩,⟨⟨(R u7 Z316 7),(R Z3964 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1091 30),Z1958,(R u120 Z2834 120)⟩,⟨⟨Z523,(R Z4059 u93 93),Z523,Z523⟩,(R u90 (R u74 Z1330 74) 90),Z2254,(R u121 Z3038 121)⟩,⟨⟨Z768,Z4157,Z768,Z768⟩,Z1586,Z2430,Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3901,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z950,Z1857,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z340 7),Z3984,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u120 Z2049 120),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u74 Z574 74),Z4082,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1388,(R u101 Z2304 101),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z794,Z1638,Z2476,Z3519⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1883 37),(R u37 Z2716 37)⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,Z1199,(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R (R Z674 u10 10) u142 142),Z4104,(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,(R Z1445 u124 124),(R u62 Z2346 62),(R Z3258 u128 128)⟩,⟨(R u65 Z840 65),Z1712,(R u121 Z2523 121),Z3635⟩⟩,⟨⟨⟨Z187,(R Z3944 u93 93),Z187,Z187⟩,Z1022,(R u37 Z1908 37),(R u120 Z2780 120)⟩,⟨⟨(R u74 Z484 74),Z4040,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u120 Z1226 120),Z2185,(R u121 Z2980 121)⟩,⟨⟨(R u71 Z733 71),Z4123,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,Z2389,Z3328⟩,⟨(R Z889 u26 26),Z1755,Z2589,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R (R Z1839 u44 44) u164 164),Z2646⟩,⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1123 u94 94),(R u37 (R u7 Z1974 7) 37),Z2843⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,Z1353,Z2262,Z3105⟩,⟨Z773,Z1598,Z2437,Z3469⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3907 u93 93),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z961,Z1864,(R u120 Z2680 120)⟩,⟨⟨(R u7 Z344 7),Z3988,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),Z2055,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u74 Z587 74),Z4086,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1392,(R u101 Z2316 101),Z3211⟩,⟨Z799,(R (R Z1656 u94 94) u128 128),(R Z2486 u128 128),Z3550⟩⟩,⟨⟨⟨Z159,Z3925,Z159,Z159⟩,Z1000,(R u101 Z1890 101),(R u101 Z2734 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4008,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1210,(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨(R u74 Z696 74),Z4108,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u30 Z1503 30),Z2359,(R Z3262 u128 128)⟩,⟨(R u65 Z851 65),Z1727,Z2541,Z3645⟩⟩,⟨⟨⟨Z287,Z3948,Z287,Z287⟩,Z1041,(R Z1931 u166 166),(R u120 Z2792 120)⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,(R u57 Z1248 57),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1564,Z2406,Z3373⟩,⟨(R u90 Z895 90),Z1761,Z2593,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,(R (R Z1844 u44 44) u164 164),Z2651⟩,⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1128 u94 94),(R u101 (R u71 Z2000 71) 101),(R u120 Z2886 120)⟩,⟨⟨Z540,Z4070,Z540,Z540⟩,(R (R Z1363 u28 28) u155 155),(R Z2272 u124 124),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z777,(R Z1603 u93 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z969,Z1868,Z2689⟩,⟨⟨(R u71 Z364 71),Z3992,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1172 71),Z2064,(R u57 Z2921 57)⟩,⟨⟨(R Z623 u5 5),Z4090,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u90 Z1423 90),Z2330,(R (R Z3233 u64 64) u191 191)⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3603⟩⟩,⟨⟨⟨Z163,Z3929,Z163,Z163⟩,Z1008,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4012,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u120 Z1217 120),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z713 7),Z4115,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u62 (R u30 Z1510 30) 62),(R Z2376 u126 126),Z3319⟩,⟨Z864,Z1734,Z2553,Z3663⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3952,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1050,(R u101 Z1935 101),Z2806⟩,⟨⟨Z499,(R Z4051 u93 93),Z499,Z499⟩,(R u57 Z1254 57),Z2218,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z749 71),Z4140,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1569,Z2412,Z3386⟩,⟨Z902,Z1787,Z2613,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z907 90),Z1814,Z2632⟩,⟨⟨(R u7 Z306 7),Z3960,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,(R u101 Z1940 101),(R Z2830 u56 56)⟩,⟨⟨Z515,(R Z4056 u93 93),Z515,Z515⟩,(R u121 Z1277 121),Z2250,(R u57 Z3015 57)⟩,⟨⟨Z762,Z4148,Z762,Z762⟩,Z1579,Z2421,Z3427⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3898,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z945,Z1851,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z336 7),Z3980,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1143 7),(R Z2034 u56 56),(R u120 Z2898 120)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4078,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1378,(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨Z788,Z1614,Z2466,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1876 37),(R u37 Z2706 37)⟩,⟨⟨(R u71 Z369 71),(R Z4001 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1183,(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z652,Z4101,Z652,Z652⟩,(R u90 Z1432 90),Z2342,Z3253⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1698 65) 101),Z2511,Z3613⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z1019,Z1905,(R u62 Z2771 62)⟩,⟨⟨(R u74 Z481 74),Z4037,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u120 Z1223 120),(R u74 Z2161 74),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z723 7),Z4120,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1553,Z2383,Z3324⟩,⟨Z877,Z1752,(R (R Z2566 u58 58) u178 178),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,Z918,Z1822,Z2643⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3965,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1094 30),(R u37 (R u7 Z1962 7) 37),(R u120 Z2837 120)⟩,⟨⟨Z525,(R Z4060 u93 93),Z525,Z525⟩,(R u90 (R u74 Z1334 74) 90),Z2256,(R u121 Z3039 121)⟩,⟨⟨Z769,Z4161,Z769,Z769⟩,Z1588,Z2432,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,Z952,Z1858,Z2676⟩,⟨⟨(R u7 Z341 7),Z3985,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),(R u120 Z2051 120),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u74 Z576 74),Z4083,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1389,(R u101 Z2307 101),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z796,(R Z1653 u94 94),(R Z2482 u128 128),Z3524⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1885 37),(R u37 Z2719 37)⟩,⟨⟨(R u1 Z398 1),Z4005,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R u121 Z2930 121)⟩,⟨⟨Z680,Z4105,Z680,Z680⟩,(R u30 Z1448 30),(R u62 Z2348 62),(R Z3259 u128 128)⟩,⟨(R u65 Z843 65),Z1723,(R u121 Z2525 121),Z3639⟩⟩,⟨⟨⟨Z188,Z3945,Z188,Z188⟩,Z1023,(R u37 Z1910 37),(R u120 Z2783 120)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4041,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u120 Z1227 120),Z2188,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u71 Z736 71),Z4130,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1560,Z2392,Z3351⟩,⟨Z891,Z1758,Z2590,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,(R (R Z1840 u44 44) u164 164),Z2647⟩,⟨⟨(R u71 Z322 71),Z3969,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1124 u94 94),(R u101 (R u71 Z1988 71) 101),Z2847⟩,⟨⟨Z532,Z4067,Z532,Z532⟩,Z1355,Z2264,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z774,(R Z1600 u93 93),Z2439,Z3473⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3908 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,Z1865,Z2683⟩,⟨⟨(R u71 Z361 71),Z3989,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),(R u120 Z2056 120),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z597,Z4087,Z597,Z597⟩,Z1393,(R u101 Z2317 101),Z3226⟩,⟨Z800,(R Z1657 u128 128),(R Z2487 u128 128),Z3599⟩⟩,⟨⟨⟨Z160,Z3926,Z160,Z160⟩,Z1001,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4009,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u120 Z1212 120),Z2117,(R u121 Z2935 121)⟩,⟨⟨(R Z702 u94 94),Z4109,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u62 (R u30 Z1504 30) 62),Z2366,Z3263⟩,⟨(R u65 Z854 65),Z1728,Z2547,Z3647⟩⟩,⟨⟨⟨Z290,Z3949,Z290,Z290⟩,(R Z1044 u5 5),(R u101 Z1932 101),(R u120 Z2795 120)⟩,⟨⟨Z494,Z4045,Z494,Z494⟩,(R u57 Z1250 57),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z745 71),Z4134,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1565,Z2408,Z3382⟩,⟨Z897,Z1763,Z2594,Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,Z1845,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,Z2011,(R u120 Z2888 120)⟩,⟨⟨Z541,Z4071,Z541,Z541⟩,(R (R Z1364 u28 28) u155 155),(R Z2273 u124 124),(R u57 Z3116 57)⟩,⟨Z778,(R Z1605 u93 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z970,Z1869,(R u120 Z2692 120)⟩,⟨⟨(R u71 Z365 71),Z3993,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨(R Z625 u5 5),Z4091,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1425,(R u62 Z2332 62),(R (R Z3234 u64 64) u191 191)⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3604⟩⟩,⟨⟨⟨Z164,Z3930,Z164,Z164⟩,Z1009,(R u101 Z1898 101),(R u62 Z2758 62)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4016,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1219,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z714 7),Z4116,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u62 (R u30 Z1515 30) 62),(R Z2378 u126 126),Z3320⟩,⟨Z865,Z1735,Z2560,Z3665⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1053,(R u101 Z1936 101),Z2817⟩,⟨⟨Z500,(R Z4052 u93 93),Z500,Z500⟩,(R u121 (R u90 Z1265 90) 121),Z2219,(R u57 Z3011 57)⟩,⟨⟨(R u71 Z751 71),Z4141,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1571,Z2414,Z3388⟩,⟨Z903,Z1788,(R Z2615 u179 179),Z3755⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3814,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u90 Z908 90),Z1817,Z2637⟩,⟨⟨(R u7 Z312 7),Z3961,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u30 Z1087 30),(R u101 Z1941 101),(R Z2831 u56 56)⟩,⟨⟨Z519,(R Z4057 u93 93),Z519,Z519⟩,(R u90 (R u74 Z1317 74) 90),Z2251,(R u121 Z3036 121)⟩,⟨⟨Z764,Z4152,Z764,Z764⟩,Z1584,Z2424,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3899,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,Z1853,Z2663⟩,⟨⟨(R u7 Z338 7),Z3982,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1145 7),(R Z2035 u56 56),(R u120 Z2901 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4079,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1384,(R u37 Z2291 37),(R (R Z3155 u93 93) u126 126)⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2468,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1879 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z370 71),Z4002,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,Z2086,(R u57 Z2927 57)⟩,⟨⟨(R u30 Z655 30),Z4102,(R u30 Z655 30),(R u30 Z655 30)⟩,(R u90 Z1434 90),(R u62 Z2343 62),Z3256⟩,⟨(R u1 Z828 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3632⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z1020,(R u37 Z1906 37),(R u62 Z2773 62)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4038,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u120 Z1224 120),Z2164,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z725 7),Z4121,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1554,Z2385,Z3325⟩,⟨Z880,Z1753,(R (R Z2567 u58 58) u178 178),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,Z919,Z1825,Z2644⟩,⟨⟨(R u71 Z319 71),Z3966,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1099 u150 150),(R u37 (R u7 Z1971 7) 37),(R u120 Z2839 120)⟩,⟨⟨Z526,(R Z4064 u93 93),Z526,Z526⟩,(R (R u90 Z1336 90) u94 94),Z2258,(R u121 Z3040 121)⟩,⟨Z770,Z1589,Z2434,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3905,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,Z1861,Z2677⟩,⟨⟨(R u7 Z342 7),Z3986,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1151 u151 151),(R u120 Z2053 120),(R u120 Z2908 120)⟩,⟨⟨Z577,Z4084,Z577,Z577⟩,Z1390,(R u101 Z2310 101),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z797,(R (R Z1654 u94 94) u128 128),(R Z2484 u128 128),Z3545⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,Z997,(R u37 (R Z1888 u5 5) 37),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z402 1),Z4006,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨(R u74 Z683 74),Z4106,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u30 Z1452 30),Z2351,(R Z3260 u128 128)⟩,⟨(R u65 Z845 65),Z1724,(R u121 Z2529 121),Z3641⟩⟩,⟨⟨⟨Z189,Z3946,Z189,Z189⟩,Z1025,(R u37 Z1911 37),Z2786⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4042,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u120 Z1228 120),(R (R Z2191 u44 44) u171 171),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u71 Z739 71),Z4131,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1562,Z2401,Z3352⟩,⟨(R u90 Z892 90),Z1759,Z2591,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z327 71),Z3970,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1126 u94 94),(R u101 (R u71 Z1997 71) 101),Z2850⟩,⟨⟨Z535,Z4068,Z535,Z535⟩,Z1358,Z2267,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z775,(R Z1601 u93 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3475⟩⟩,⟨⟨⟨Z88,Z3909,Z88,Z88⟩,Z966,Z1866,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z362 71),Z3990,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),(R u120 Z2057 120),(R u57 Z2919 57)⟩,⟨⟨(R Z620 u5 5),Z4088,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u90 Z1421 90),Z2325,Z3231⟩,⟨Z801,(R (R Z1658 u94 94) u128 128),Z2488,Z3601⟩⟩,⟨⟨⟨Z161,Z3927,Z161,Z161⟩,Z1002,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4010,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1213,Z2122,(R u121 Z2936 121)⟩,⟨⟨Z705,Z4113,Z705,Z705⟩,(R u30 Z1508 30),Z2368,Z3317⟩,⟨(R u65 Z856 65),Z1729,Z2548,Z3651⟩⟩,⟨⟨⟨Z293,Z3950,Z293,Z293⟩,(R Z1046 u5 5),(R u101 Z1933 101),Z2798⟩,⟨⟨Z496,Z4049,Z496,Z496⟩,(R u57 Z1251 57),Z2201,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z746 71),Z4135,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1566,Z2409,Z3384⟩,⟨(R u90 Z899 90),Z1765,Z2600,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,Z940,Z1848,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z3974,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),Z2022,(R u120 Z2889 120)⟩,⟨⟨Z546,Z4072,Z546,Z546⟩,(R (R Z1365 u28 28) u155 155),(R Z2275 u124 124),(R u57 Z3117 57)⟩,⟨Z779,Z1606,Z2462,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z977,Z1870,(R Z2697 u124 124)⟩,⟨⟨(R u71 Z366 71),Z3994,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z629,Z4092,Z629,Z629⟩,Z1426,Z2333,(R (R Z3235 u64 64) u191 191)⟩,⟨Z805,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3606⟩⟩,⟨⟨⟨Z181,Z3937,Z181,Z181⟩,Z1014,(R u101 Z1899 101),Z2760⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4034 u93 93),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1220,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z716 7),Z4117,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u62 (R u30 Z1516 30) 62),(R Z2380 u126 126),Z3321⟩,⟨Z868,Z1749,(R (R Z2562 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3954,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1056,(R u101 Z1937 101),Z2821⟩,⟨⟨Z503,(R Z4053 u93 93),Z503,Z503⟩,(R u121 (R u90 Z1270 90) 121),Z2220,(R u57 Z3012 57)⟩,⟨⟨Z754,Z4142,Z754,Z754⟩,Z1572,Z2415,Z3390⟩,⟨(R u90 Z904 90),Z1791,(R Z2616 u179 179),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3816,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u90 Z910 90),Z1818,Z2641⟩,⟨⟨(R u7 Z315 7),Z3963,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 Z1090 30),Z1957,(R u120 Z2833 120)⟩,⟨⟨Z522,(R Z4058 u93 93),Z522,Z522⟩,(R u90 (R u74 Z1328 74) 90),Z2253,(R u121 Z3037 121)⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,Z1585,Z2427,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,Z948,Z1854,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z339 7),(R Z3983 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2048,(R u120 Z2904 120)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4080,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1385,(R Z2299 u173 173),(R u62 Z3166 62)⟩,⟨Z791,Z1637,Z2470,Z3506⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1880 37),(R u37 Z2714 37)⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,Z1194,(R u121 Z2093 121),(R u57 Z2928 57)⟩,⟨⟨(R u30 Z668 30),Z4103,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1437,(R u62 Z2345 62),Z3257⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3633⟩⟩,⟨⟨⟨Z186,Z3943,Z186,Z186⟩,Z1021,(R u37 Z1907 37),(R Z2776 u56 56)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4039,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1225,Z2170,(R u121 Z2945 121)⟩,⟨⟨(R Z728 u143 143),Z4122,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1557,Z2388,Z3327⟩,⟨(R Z885 u26 26),Z1754,Z2588,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,Z1831,Z2645⟩,⟨⟨(R u71 Z320 71),Z3967,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R u120 Z2841 120)⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,Z1341,Z2260,(R u121 Z3041 121)⟩,⟨Z771,Z1597,Z2435,Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3906,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z958,Z1862,(R u120 Z2679 120)⟩,⟨⟨(R u7 Z343 7),Z3987,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R u120 Z2054 120),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u74 Z583 74),Z4085,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1391,(R u101 Z2313 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z798,(R (R Z1655 u94 94) u128 128),(R Z2485 u128 128),Z3546⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z999,(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4007,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1209,(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨(R u74 Z689 74),Z4107,(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1473 u157 157),Z2356,(R Z3261 u128 128)⟩,⟨(R u65 Z849 65),Z1726,(R u121 Z2532 121),Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3947,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1034,(R u37 Z1913 37),(R u120 Z2791 120)⟩,⟨⟨(R u74 Z488 74),Z4043,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1229,(R (R Z2193 u44 44) u171 171),Z2999⟩,⟨⟨(R u71 Z740 71),Z4132,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1563,Z2404,Z3359⟩,⟨Z894,Z1760,Z2592,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R (R Z1843 u44 44) u164 164),Z2650⟩,⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1127 u94 94),(R u101 (R u71 Z1999 71) 101),Z2858⟩,⟨⟨Z538,Z4069,Z538,Z538⟩,(R (R Z1362 u28 28) u155 155),(R Z2270 u124 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z776,(R Z1602 u93 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3910,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z968,Z1867,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z363 71),Z3991,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1171 71),Z2059,(R u57 Z2920 57)⟩,⟨⟨(R Z621 u5 5),Z4089,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1422 90),Z2329,(R (R Z3232 u64 64) u191 191)⟩,⟨Z802,Z1659,(R u57 Z2490 57),Z3602⟩⟩,⟨⟨⟨Z162,Z3928,Z162,Z162⟩,Z1005,(R u101 Z1895 101),Z2748⟩,⟨⟨(R u74 Z470 74),Z4011,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z710 7),Z4114,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u62 (R u30 Z1509 30) 62),Z2370,Z3318⟩,⟨Z859,Z1732,Z2551,Z3661⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3951,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1047 u5 5),(R u101 Z1934 101),(R Z2804 u126 126)⟩,⟨⟨Z497,(R Z4050 u93 93),Z497,Z497⟩,(R u57 Z1253 57),Z2217,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z748 71),Z4139,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1568,Z2411,Z3385⟩,⟨(R u90 Z901 90),Z1773,Z2606,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1849,Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3975,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2026,(R u120 Z2892 120)⟩,⟨⟨Z551,Z4073,Z551,Z551⟩,(R (R Z1366 u28 28) u155 155),Z2276,(R u57 Z3118 57)⟩,⟨Z782,(R u30 Z1608 30),Z2463,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z980,(R u37 Z1873 37),Z2700⟩,⟨⟨(R u71 Z367 71),Z3998,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1177,(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4093,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1428,(R u62 Z2335 62),(R (R Z3236 u64 64) u191 191)⟩,⟨Z806,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3608⟩⟩,⟨⟨⟨Z182,Z3938,Z182,Z182⟩,Z1017,(R u101 Z1901 101),(R u62 Z2762 62)⟩,⟨⟨(R u74 Z479 74),Z4035,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u120 Z1221 120),(R u74 Z2150 74),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z720 7),Z4118,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u62 (R u30 Z1520 30) 62),(R Z2381 u126 126),Z3322⟩,⟨Z871,Z1750,(R (R Z2563 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3955,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1938 101),Z2824⟩,⟨⟨Z509,(R Z4054 u93 93),Z509,Z509⟩,(R u121 (R u90 Z1271 90) 121),Z2221,(R u57 Z3013 57)⟩,⟨⟨Z758,Z4146,Z758,Z758⟩,Z1577,Z2418,Z3424⟩,⟨(R u90 Z905 90),Z1799,(R Z2618 u179 179),Z3757⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
