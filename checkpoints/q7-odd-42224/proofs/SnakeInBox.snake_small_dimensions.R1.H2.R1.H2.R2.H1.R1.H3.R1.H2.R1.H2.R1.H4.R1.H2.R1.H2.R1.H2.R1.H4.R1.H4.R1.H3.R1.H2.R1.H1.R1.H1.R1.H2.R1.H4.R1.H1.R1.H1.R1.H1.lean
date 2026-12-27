import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1148555360443678910) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 15436636262) (lf 123708011454617) (lf 123708011454617)) (lf 1614019) (lf 122610245099679)) (node (node (lf 7379454317793297612932) (lf 3260747) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 468396903785332744) (lf 1794253) (lf 1908841)) (node (node (lf 5704425477) (lf 16107233392) (lf 5704425477) (lf 5704425477)) (lf 62125695688749) (lf 5839151123) (lf 9298240007368016167116)) (node (node (lf 119857371898002) (lf 116559775957036) (lf 119857371898002) (lf 119857371898002)) (lf 106115288719529) (lf 14832853203) (lf 2023603))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 24741763391523) (lf 14227767375) (lf 24741763391523) (lf 24741763391523)) (lf 125908377247941) (lf 123710025212065)) (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (lf 8560081976655523119240) (lf 15906513101) (lf 128108608430249)) (node (node (lf 47830836387863) (lf 117657945423896) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 119311307530437) (lf 140203907735787)) (node (node (lf 2214846487) (lf 117659958689846) (lf 2214846487) (lf 2214846487)) (lf 532509) (lf 53332555767885) (lf 7986798679))) (node (node (node (lf 1105927) (lf 3195163) (lf 1105927) (lf 1105927)) (node (lf 1026915284114751620) (lf 15302557780) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535120453701) (lf 15369789603)) (node (node (lf 2951695242168969035784) (lf 3219847) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7315234853) (lf 1958095) (lf 15906726115)) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (lf 3691405347) (lf 531476438915366934) (lf 62129722499121)) (node (node (lf 12819095703) (lf 1867834) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 123709890928845) (lf 8523833435))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 16107995248) (lf 100617059377319) (lf 100617059377319)) (lf 128107668971721) (lf 61029942616135)) (node (node (lf 10403094675) (lf 1597575) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 123709085556881) (lf 132507057873125)) (node (node (lf 119307817394327) (lf 13892911144) (lf 119307817394327) (lf 119307817394327)) (lf 531458844581576726) (lf 123709622509721) (lf 1085498367650955440)) (node (node (lf 87046201075363972919820312) (lf 138551351017536) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1581121) (lf 53332690034775) (lf 16980590828)))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 16913031292) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (lf 101716168335525) (lf 1794243) (lf 7047274569)) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (lf 62125695672361) (lf 14295916691) (lf 62129856929895)) (node (node (lf 6241361941) (lf 126455380754476) (lf 6241361941) (lf 6241361941)) (lf 101717040758936) (lf 16846151899) (lf 1859795))) (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (node (lf 24741763391493) (lf 15034081376) (lf 24741763391493) (lf 24741763391493)) (lf 8412634141899923931268) (lf 1013431976714764496)) (node (node (lf 1433735) (lf 3342691) (lf 1433735) (lf 1433735)) (lf 1400875) (lf 13758931085) (lf 132506789159081)) (node (node (lf 84022336846697872777953286) (lf 138548666662936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766673) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 6375596059) (lf 131953610063926) (lf 6375596059) (lf 6375596059)) (lf 368669) (lf 53332555702301) (lf 17114783959))) (node (node (node (lf 581639) (lf 3211553) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 139652204838996) (lf 30239321546787) (lf 30239321546787)) (lf 468418346611163204) (lf 130307497681093)) (node (node (lf 14026940557) (lf 10470088732) (lf 14026940557) (lf 14026940557)) (lf 130304007577765) (lf 62128917192781) (lf 16040943787)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388643) (lf 122610110881991) (lf 508966138500743216)) (node (node (lf 1318945) (lf 17046683706) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 123709890863261) (lf 17114833147))) (node (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (node (lf 127005338427555) (lf 138553901154406) (lf 127005338427555) (lf 127005338427555)) (lf 7969930299079227113608) (lf 4353927054535982596134)) (node (node (lf 7748434236364146507923) (lf 1695751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 132505178546321) (lf 130307900350637)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957911) (lf 119311307448473) (lf 974931)) (node (node (lf 123705863954589) (lf 647235) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389105) (lf 69825498701855) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 116561655005256) (lf 11476967587) (lf 11476967587)) (lf 11953832472922519257092) (lf 53332555735073)) (node (node (lf 112711552966797) (lf 3244381) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335497) (lf 5436448837) (lf 7584161833)) (node (node (lf 117108525670533) (lf 10201022488) (lf 117108525670533) (lf 117108525670533)) (lf 62125695639569) (lf 1744981) (lf 62129856897071)) (node (node (lf 121506572181645) (lf 12214288438) (lf 121506572181645) (lf 121506572181645)) (lf 532539) (lf 9224371956933029675162) (lf 2023543))) (node (node (node (lf 11074084997) (lf 3293455) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130211) (lf 15436734566) (lf 125905424130211) (lf 125905424130211)) (lf 98530627489893313900199942) (lf 1013431976446263456)) (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204227498147) (lf 1695823) (lf 1925227)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 972894631594852500) (lf 8855513644349823500462)) (node (node (lf 3468267126628559306774) (lf 548922) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 11658900736126495326236) (lf 105181121531399715726917660) (lf 16577650871))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 131955757547606) (lf 56628540153895) (lf 56628540153895)) (lf 114912455614661) (lf 130307497435301)) (node (node (lf 14027071633) (lf 12214255623) (lf 14027071633) (lf 14027071633)) (lf 8707655931444491223180) (lf 62127843385361) (lf 1941613)) (node (node (lf 18143619768329) (lf 94569274638376) (lf 18143619768329) (lf 18143619768329)) (lf 303125) (lf 9076798002144061571222) (lf 132507192074417)) (node (node (lf 18143888220177) (lf 12885549120) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 139103053717661) (lf 17114816731))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8560262142083443753096) (lf 128108608413863)) (node (node (lf 5704425491) (lf 14228185172) (lf 5704425491) (lf 5704425491)) (lf 12819226795) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 977398781112287384) (lf 1007667)) (node (node (lf 88521223381137) (lf 14227767363) (lf 88521223381137) (lf 88521223381137)) (lf 106115624206496) (lf 105785658223678075989245982) (lf 572024230805094462)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 126457259802696) (lf 12013854883) (lf 12013854883)) (lf 112713432342661) (lf 53332622835744)) (node (node (lf 253969) (lf 3211615) (lf 253969) (lf 253969)) (lf 128104447385737) (lf 7315497029) (lf 128108608659657)) (node (node (lf 17044108140563) (lf 109961363914776) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 50583239802948) (lf 69826438291503)) (node (node (lf 990879889489084556) (lf 109963377180726) (lf 990879889489084556) (lf 990879889489084556)) (lf 3959791645) (lf 53332555816989) (lf 974903))) (node (node (node (lf 13221601413) (lf 3211543) (lf 13221601413) (lf 13221601413)) (node (lf 125905424130181) (lf 16913129596) (lf 125905424130181) (lf 125905424130181)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (lf 1417261) (lf 909391) (lf 7449960547)) (node (node (lf 118209782161559) (lf 13087506460) (lf 118209782161559) (lf 118209782161559)) (lf 483379) (lf 52232641470487) (lf 1974385)) (node (node (lf 14966595743) (lf 1695802) (lf 14966595743) (lf 14966595743)) (lf 35738356211759) (lf 123709890977949) (lf 8389615723))) (node (node (node (lf 40134925950981) (lf 3309867) (lf 40134925950981) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 126458870415456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 128107132035269) (lf 1044961022799544484)) (node (node (lf 1543675923) (lf 12885426183) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 123709085556937) (lf 68727060930605)) (node (node (lf 17593863946248) (lf 11274838056) (lf 17593863946248) (lf 17593863946248)) (lf 30239992635415) (lf 123709622509781) (lf 1085498367919587536)) (node (node (lf 35736342700049) (lf 123158187999296) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117023) (lf 9298167940976811344028) (lf 8389501021))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 876635) (lf 8781695141208057757862)) (node (node (lf 1677893637) (lf 1867783) (lf 1677893637) (lf 1677893637)) (lf 16040583343) (lf 5839167571) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 13087637548) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651925142) (lf 6376104027) (lf 549504032302579762)) (node (node (lf 123705863938193) (lf 15033983072) (lf 123705863938193) (lf 123705863938193)) (lf 565315) (lf 140202833862871) (lf 140204578824415))))) (node (node (node (node (node (lf 286725) (lf 1148555360443547838) (lf 286725) (lf 286725)) (node (lf 123708011454609) (lf 16107044931) (lf 123708011454609) (lf 123708011454609)) (lf 1630403) (lf 140202699612319)) (node (node (lf 1155085) (lf 3342667) (lf 1155085) (lf 1155085)) (lf 468400752277372936) (lf 1925325) (lf 7584161895)) (node (node (lf 83418980732527781374738436) (lf 16912449543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695688745) (lf 102157552558725185994768402) (lf 8855504637150434525356)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (lf 106115288719513) (lf 16846135515) (lf 2056419))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 2751766563) (lf 14228774996) (lf 2751766563) (lf 2751766563)) (lf 125907840311429) (lf 123709890961617)) (node (node (lf 1433745) (lf 3195235) (lf 1433745) (lf 1433745)) (lf 8560118005452542083208) (lf 14027432077) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 15302066200) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766697) (lf 121510330785989) (lf 140203907735783)) (node (node (lf 4228128799) (lf 123157516910646) (lf 4228128799) (lf 4228128799)) (lf 1024065) (lf 68725987057749) (lf 7986798647))) (node (node (node (lf 73735) (lf 3244315) (lf 73735) (lf 73735)) (node (lf 1026915284316102788) (lf 126458065109076) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 40136939708425) (lf 15772475619)) (node (node (lf 9731940489) (lf 10200743943) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 1712209) (lf 16846266603)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 531472590289027094) (lf 508967238281003088)) (node (node (lf 14966579351) (lf 15435874362) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 139103322218709) (lf 8523833403))) (node (node (node (lf 79790579942186610048679940) (lf 3277119) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 16913301628) (lf 127005338443943) (lf 127005338443943)) (lf 119311039013001) (lf 61029808365639)) (node (node (lf 10403111059) (lf 13422362631) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 132505178579089) (lf 139104396091627)) (node (node (lf 119309428007061) (lf 116559507521576) (lf 119309428007061) (lf 119309428007061)) (lf 531454995955236886) (lf 119311441666201) (lf 1085497268139327664)) (node (node (lf 87046201075363972919820304) (lf 139650862661696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4362592305) (lf 69825498701915) (lf 16980590812)))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 1204357) (lf 1204357)) (node (lf 6644080675) (lf 17047249022) (lf 6644080675) (lf 6644080675)) (lf 46734412161093) (lf 9371950412022486253726)) (node (node (lf 112710479126669) (lf 3227987) (lf 112710479126669) (lf 112710479126669)) (lf 92919941079177) (lf 1925315) (lf 7047274537)) (node (node (lf 86321931657349) (lf 92369177608216) (lf 86321931657349) (lf 86321931657349)) (lf 62125695672337) (lf 14698602707) (lf 69826572574827)) (node (node (lf 121506572230805) (lf 131952938975276) (lf 121506572230805) (lf 121506572230805)) (lf 105565532782744) (lf 14967070875) (lf 1859763))) (node (node (node (lf 2508919334607006007301) (lf 3211535) (lf 2508919334607006007301) (lf 2508919334607006007301)) (node (lf 2751766533) (lf 1867855) (lf 2751766533) (lf 2751766533)) (lf 8412670172895966150788) (lf 8302034753247350751392)) (node (node (lf 1433759) (lf 3178861) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 15906611405) (lf 1080992019110461640)) (node (node (lf 84023517438318590189256710) (lf 139648178307096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607917) (lf 121510330671253) (lf 131407411994799)) (node (node (lf 4228112407) (lf 138550679928886) (lf 4228112407) (lf 4228112407)) (lf 1024045) (lf 68725987057693) (lf 17114783927))) (node (node (node (lf 1122439) (lf 3244321) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 123159664394326) (lf 56627600613411) (lf 56627600613411)) (lf 468414498119122952) (lf 130307766132933)) (node (node (lf 11879456905) (lf 11274616839) (lf 11879456905) (lf 11879456905)) (lf 130304007577741) (lf 53331750395921) (lf 15772442795)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 53328528793629) (lf 12885450816) (lf 53328528793629) (lf 53328528793629)) (lf 69823216672799) (lf 139103322218653) (lf 16980599019))) (node (node (node (lf 110510650499205) (lf 3195205) (lf 110510650499205) (lf 110510650499205)) (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 8560226109437932765320) (lf 4353900032388126785574)) (node (node (lf 1220629) (lf 1105999) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 132506252353681) (lf 139104127639725)) (node (node (lf 7969822186296669536392) (lf 131952670539816) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 123709622395033) (lf 974899)) (node (node (lf 106113677910169) (lf 1695811) (lf 106113677910169) (lf 106113677910169)) (lf 869299194036617376) (lf 69825364451415) (lf 69827243663423)))) (node (node (node (node (lf 1335431) (lf 3227907) (lf 1335431) (lf 1335431)) (node (lf 12013838499) (lf 117661166649416) (lf 12013838499) (lf 12013838499)) (lf 11953868503918561476612) (lf 53332622934096)) (node (node (lf 918820095555379332) (lf 3277149) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318121808009) (lf 6241787981) (lf 62129453998121)) (node (node (lf 702645114753925252) (lf 105563317338136) (lf 702645114753925252) (lf 702645114753925252)) (lf 91880723694654925561987088) (lf 51132995625029) (lf 69826572574767)) (node (node (lf 720662262378037388) (lf 105565330604086) (lf 720662262378037388) (lf 720662262378037388)) (lf 483373) (lf 1810525) (lf 1040503))) (node (node (node (lf 13221568645) (lf 3326223) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565667) (lf 16107044943) (lf 125905692565667) (lf 125905692565667)) (lf 98531217785703672605851654) (lf 1013430876934635680)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 95669055742114) (lf 663631) (lf 7449976939)) (node (node (lf 118207768879251) (lf 10469457948) (lf 118207768879251) (lf 118207768879251)) (lf 132503030800529) (lf 990909030104334484) (lf 9372026984762365821102)) (node (node (lf 10805829787) (lf 1597498) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 105181121517887267174711324) (lf 1144050110474928310))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 56628540137507) (lf 138552827412566) (lf 56628540137507) (lf 56628540137507)) (lf 119310502125765) (lf 1062977070778040516)) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 62128917192721) (lf 68727060930667)) (node (node (lf 18143619751945) (lf 100066832859176) (lf 18143619751945) (lf 18143619751945)) (lf 3355738132) (lf 9076770979996205891734) (lf 132507191877809)) (node (node (lf 35736342732825) (lf 13893107776) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 139103053652125) (lf 1144052860663447770))) (node (node (node (lf 92919001391241) (lf 3227975) (lf 92919001391241) (lf 92919001391241)) (lf 8486322024707295297670) (lf 647245) (lf 131407143297191)) (node (node (lf 15944596496389) (lf 14362001415) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 8855446076609906966672) (lf 139104396091597)) (node (node (lf 50031738724379) (lf 11543199788) (lf 50031738724379) (lf 50031738724379)) (lf 135802505322647) (lf 1008925627905540248) (lf 811091)) (node (node (lf 106113677893785) (lf 14228676692) (lf 106113677893785) (lf 106113677893785)) (lf 869299194036617376) (lf 123710025195735) (lf 572024230804963390)))) (node (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 131954818023496) (lf 12013887651) (lf 12013887651)) (lf 125908377215173) (lf 53332488618016)) (node (node (lf 385041) (lf 3244383) (lf 385041) (lf 385041)) (lf 128105521225897) (lf 7315628109) (lf 128108608659625)) (node (node (lf 30238247673875) (lf 10201194520) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 50583239802900) (lf 110620845065368920025317422)) (node (node (lf 990878240020267148) (lf 12214460470) (lf 990878240020267148) (lf 990878240020267148)) (lf 8389091373) (lf 68725718605909) (lf 8523800679))) (node (node (node (lf 11074183301) (lf 3227927) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 17046683727) (lf 125905692565637) (lf 125905692565637)) (lf 8486430125394151096454) (lf 13060772241828601151522)) (node (node (lf 3288604689) (lf 3342703) (lf 3288604689) (lf 3288604689)) (lf 3288703013) (lf 1712335) (lf 8255299691)) (node (node (lf 100615985488019) (lf 109961632350236) (lf 100615985488019) (lf 100615985488019)) (lf 417827) (lf 47834326425623) (lf 62129856946257)) (node (node (lf 10671579287) (lf 14227767354) (lf 10671579287) (lf 10671579287)) (lf 35738356211743) (lf 139103053766869) (lf 8389615707))) (node (node (node (lf 22541666230281) (lf 3178801) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811120685952352403462) (lf 138553498501216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 114912455598217) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 132505178579145) (lf 62129722466349)) (node (node (lf 17593863929864) (lf 13087604776) (lf 17593863929864) (lf 17593863929864)) (lf 34638307581975) (lf 119311441764553) (lf 1085498367919587504)) (node (node (lf 53328528744465) (lf 15302393920) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 9298154428528259072156) (lf 68727664902236))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786647049) (lf 12175328519692063703106) (lf 9076843046387410583718)) (node (node (lf 46730922074117) (lf 1867911) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715651750) (lf 6107603027) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 109962706092076) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 6376087579) (lf 2056439)) (node (node (lf 123708011454621) (lf 1867843) (lf 123708011454621) (lf 123708011454621)) (lf 581699) (lf 123710025162911) (lf 140204578693311))))) (node (node (node (node (node (lf 286739) (lf 1148555359906676926) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 16107724912) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1728707) (lf 140202699579551)) (node (node (lf 24740957888517) (lf 3178833) (lf 24740957888517) (lf 24740957888517)) (lf 468400752277356552) (lf 1794255) (lf 62129454243913)) (node (node (lf 86321931657363) (lf 16912539772) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 14430150867) (lf 9298240007368015970476)) (node (node (lf 2214830101) (lf 123156845821996) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 14832853147) (lf 2056403))) (node (node (node (lf 2483200005) (lf 3326217) (lf 2483200005) (lf 2483200005)) (node (lf 3020202019) (lf 14362001487) (lf 3020202019) (lf 3020202019)) (lf 125908377182341) (lf 123709890961569)) (node (node (lf 1695889) (lf 3228003) (lf 1695889) (lf 1695889)) (lf 8560118009301034123400) (lf 14832738501) (lf 132506789388457)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 97318390276241) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 6375612447) (lf 15302311990) (lf 6375612447) (lf 6375612447)) (lf 8389140525) (lf 53332555767837) (lf 7986667575))) (node (node (node (lf 188423) (lf 3277083) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 44535120453641) (lf 15504007331)) (node (node (lf 10805715085) (lf 10201653272) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 53331750395977) (lf 15906726059)) (node (node (lf 7895918115861830975622) (lf 123155772080156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840803) (lf 531476438915268630) (lf 508967238281003056)) (node (node (lf 14966841503) (lf 16107044922) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 123709890928797) (lf 8255266875))) (node (node (node (lf 79791760533807327459983364) (lf 3326271) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 17047519358) (lf 127005875314855) (lf 127005875314855)) (lf 128107132035209) (lf 61029808136231)) (node (node (lf 12013723795) (lf 13422878792) (lf 12013723795) (lf 12013723795)) (lf 7449468967) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 6789122479188201341064) (lf 117659019165736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 531458844581478422) (lf 123709622493385) (lf 1007735)) (node (node (lf 88521357631641) (lf 13422362691) (lf 88521357631641) (lf 88521357631641)) (lf 4362592289) (lf 69825498701911) (lf 139105000063196)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 3615787041520735256611) (lf 13422420040) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 46734143692805) (lf 1843297)) (node (node (lf 112711552868493) (lf 3178845) (lf 112711552868493) (lf 112711552868493)) (lf 128104447402149) (lf 1925339) (lf 57731273269289)) (node (node (lf 117108525703317) (lf 94568200896536) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 14430134419) (lf 62129856929839)) (node (node (lf 121506572230797) (lf 138550008840236) (lf 121506572230797) (lf 121506572230797)) (lf 8254906427) (lf 14698569883) (lf 1728691))) (node (node (node (lf 9463472261) (lf 3244303) (lf 9463472261) (lf 9463472261)) (node (lf 3020201989) (lf 1867983) (lf 3020201989) (lf 3020201989)) (lf 1630279) (lf 1013431976714764448)) (node (node (lf 1695903) (lf 3195245) (lf 1695903) (lf 1695903)) (lf 96218878664867) (lf 14832738445) (lf 1049465172316979368)) (node (node (lf 84023517546408279781031942) (lf 92369446043676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030833297) (lf 990910679573217476) (lf 140203773452463)) (node (node (lf 6375596055) (lf 139650191573046) (lf 6375596055) (lf 6375596055)) (lf 1024029) (lf 68725718556749) (lf 16577781975))) (node (node (node (lf 1237127) (lf 3277089) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 15302574166) (lf 30239724216359) (lf 30239724216359)) (lf 468418346611163144) (lf 130307766132901)) (node (node (lf 14026940553) (lf 11275395112) (lf 14026940553) (lf 14026940553)) (lf 792728653582860428) (lf 62128917192777) (lf 16846250155)) (node (node (lf 18143619768341) (lf 138548935098396) (lf 18143619768341) (lf 18143619768341)) (lf 100067571941522) (lf 9076798002144061571270) (lf 132507192107217)) (node (node (lf 53328528793625) (lf 13087801408) (lf 53328528793625) (lf 53328528793625)) (lf 96111964126363120197550110) (lf 139103053717709) (lf 16980599003))) (node (node (node (lf 92919001325701) (lf 3227973) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875364007) (lf 138554572243056) (lf 127005875364007) (lf 127005875364007)) (lf 8560262138234951729288) (lf 4353927054535982366758)) (node (node (lf 1677893651) (lf 1695879) (lf 1677893651) (lf 1677893651)) (lf 16040468655) (lf 8855446076609906966728) (lf 139104396091621)) (node (node (lf 7969822190145161576584) (lf 138549740404776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841239) (lf 1008925627905638600) (lf 1007715)) (node (node (lf 123705863954585) (lf 1597519) (lf 123705863954585) (lf 123705863954585)) (lf 106115624272048) (lf 69825364418591) (lf 69826438225983)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 123158724870216) (lf 15235063971) (lf 15235063971)) (lf 117111747322053) (lf 436900847076114464)) (node (node (lf 918828891648401540) (lf 3342685) (lf 918828891648401540) (lf 918828891648401540)) (lf 128104984289445) (lf 7315529805) (lf 7047028777)) (node (node (lf 954846693886673028) (lf 10201096216) (lf 954846693886673028) (lf 954846693886673028)) (lf 91882494649641645491191824) (lf 46734814781461) (lf 69826438324327)) (node (node (lf 8117288054694580748428) (lf 12214362166) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 483357) (lf 53332555817045) (lf 974951))) (node (node (node (lf 10000375941) (lf 3195157) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 16107823216) (lf 95119098552453) (lf 95119098552453)) (lf 98531217821735768159698950) (lf 1859683)) (node (node (lf 2214731785) (lf 3244399) (lf 2214731785) (lf 2214731785)) (lf 128654404575394) (lf 647239) (lf 7315742819)) (node (node (lf 100615985504407) (lf 105563585773596) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 990910679573102740) (lf 9372026984762097385646)) (node (node (lf 10805829783) (lf 13422362682) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 123709890978005) (lf 2056315))) (node (node (node (lf 22541666164741) (lf 3309863) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628540203047) (lf 139652339056726) (lf 56628540203047) (lf 56628540203047)) (lf 114912455614601) (lf 1062977070778040484)) (node (node (lf 7674638256168252833928) (lf 475143) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 101553310987325458780586000) (lf 62129722712109)) (node (node (lf 17593863946260) (lf 11274764328) (lf 17593863946260) (lf 17593863946260)) (lf 1499191) (lf 9076798002144061472918) (lf 132507057856689)) (node (node (lf 53328528777241) (lf 116561118134336) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 9298167940976811344076) (lf 2072701))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 745549) (lf 9076870068535266394310)) (node (node (lf 1946361877) (lf 14362402902) (lf 1946361877) (lf 1946361877)) (lf 12819226791) (lf 8855446076609906933904) (lf 139104396091565)) (node (node (lf 10404224882845128286226) (lf 105564659515436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 7010591510958326464662) (lf 1008925627771322520) (lf 811059)) (node (node (lf 123705863938201) (lf 14362001475) (lf 123705863938201) (lf 123705863938201)) (lf 106115221553312) (lf 140202833862875) (lf 572024230268092478)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 138551887888456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 117111478853765) (lf 123710025212121)) (node (node (lf 9961593105864873607174) (lf 3277151) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6789194545579406164104) (lf 14027432133) (lf 132506789404873)) (node (node (lf 47830433718291) (lf 13892780056) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 46734747664404) (lf 110621361574202983892762670)) (node (node (lf 990879889489035404) (lf 13893025846) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389091357) (lf 51133398294557) (lf 8523800663))) (node (node (node (lf 13221666949) (lf 3277079) (lf 13221666949) (lf 13221666949)) (node (lf 774711505958748292) (lf 17047347326) (lf 774711505958748292) (lf 774711505958748292)) (lf 8486466157489704943750) (lf 15504023779)) (node (node (lf 5436088337) (lf 3252619) (lf 5436088337) (lf 5436088337)) (lf 7315267629) (lf 1695943) (lf 7449960491)) (node (node (lf 118208171532435) (lf 10469629980) (lf 118208171532435) (lf 118208171532435)) (lf 417811) (lf 52232641372183) (lf 62129856946225)) (node (node (lf 12819095707) (lf 14362001466) (lf 12819095707) (lf 12819095707)) (lf 69823350956087) (lf 121510733455517) (lf 8389615675))) (node (node (node (lf 40133852274697) (lf 3309873) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707747) (lf 139653010145376) (lf 100616656707747) (lf 100616656707747)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 5570224147) (lf 1597447) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 114912724066449) (lf 13429734148749316948012)) (node (node (lf 88520954929301) (lf 109962437656616) (lf 88520954929301) (lf 88520954929301)) (lf 279253416822489110) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 53330676293657) (lf 126456722931776) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 9298167940976408625308) (lf 139105067180253))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 216195324652584968) (lf 1695949) (lf 9076870068535266164902)) (node (node (lf 5704458261) (lf 15435874311) (lf 5704458261) (lf 5704458261)) (lf 1450033) (lf 5704933395) (lf 130307497500845)) (node (node (lf 120407060603027) (lf 11543371820) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651826838) (lf 4501428942933745877018) (lf 2023651)) (node (node (lf 106113677861009) (lf 1867971) (lf 106113677861009) (lf 106113677861009)) (lf 680003) (lf 140202833862815) (lf 140203773386943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1148553160883421374) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1335331) (lf 16912449603) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 8265145767599913156766)) (node (node (lf 9887797121271134789636) (lf 3211601) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318121824421) (lf 1925327) (lf 62129454243881)) (node (node (lf 117108257235091) (lf 17046757502) (lf 117108257235091) (lf 117108257235091)) (lf 26941055115281) (lf 14698586323) (lf 1957999)) (node (node (lf 6241394717) (lf 15302230060) (lf 6241394717) (lf 6241394717)) (lf 106115288604825) (lf 14967070931) (lf 2056371))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 3020234789) (lf 14362992726) (lf 3020234789) (lf 3020234789)) (lf 7822338331541218279556) (lf 123709622460577)) (node (node (lf 1302663) (lf 3260771) (lf 1302663) (lf 1302663)) (lf 8560118009301034107016) (lf 15906480325) (lf 128108474212521)) (node (node (lf 47832447049751) (lf 131951596797976) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 121510599237781) (lf 140203907735727)) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (lf 8389140509) (lf 68725987057741) (lf 17114783975))) (node (node (node (lf 319495) (lf 3178785) (lf 319495) (lf 319495)) (node (lf 25841275035683) (lf 138552693194836) (lf 25841275035683) (lf 25841275035683)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 11879456909) (lf 10469212167) (lf 11879456909) (lf 11879456909)) (lf 97318390243469) (lf 62127843418185) (lf 16846282987)) (node (node (lf 7896026205551489900678) (lf 15302098972) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959840787) (lf 119311441748167) (lf 508967238012370992)) (node (node (lf 8191210140627843104918) (lf 16912449594) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 139103322218701) (lf 8255135803))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 131956831289446) (lf 100617059360931) (lf 100617059360931)) (lf 8560262142083443769540) (lf 4353927054535982596166)) (node (node (lf 12013756563) (lf 647175) (lf 12013756563) (lf 12013756563)) (lf 7449600047) (lf 123709085524113) (lf 139104127639781)) (node (node (lf 7969714099905612644488) (lf 15302197288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957927) (lf 123709622493337) (lf 974947)) (node (node (lf 106113677910173) (lf 13423370312) (lf 106113677910173) (lf 106113677910173)) (lf 35738356162593) (lf 53332690001951) (lf 16980476124)))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 13893173320) (lf 11208532131) (lf 11208532131)) (lf 46734412128261) (lf 53332690051105)) (node (node (lf 95118293049477) (lf 3195229) (lf 95118293049477) (lf 95118293049477)) (lf 101716705222823) (lf 1053962173398220994) (lf 7584161865)) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (lf 62126769446953) (lf 14698569875) (lf 69826572574823)) (node (node (lf 121506840682637) (lf 139649520484396) (lf 121506840682637) (lf 121506840682637)) (lf 4501284809600976371738) (lf 16846119067) (lf 1126035161941164210))) (node (node (node (lf 10000343173) (lf 3260687) (lf 10000343173) (lf 10000343173)) (node (lf 95119098552483) (lf 15435874383) (lf 95119098552483) (lf 95119098552483)) (lf 56630687899719) (lf 1013431976714698912)) (node (node (lf 1695919) (lf 3244397) (lf 1695919) (lf 1695919)) (lf 129204361732267) (lf 8707854109071898083468) (lf 1080992019110232232)) (node (node (lf 87421443301523) (lf 94568469331996) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 990910679573217428) (lf 9372026984762366017742)) (node (node (lf 6375858207) (lf 12885426234) (lf 6375858207) (lf 6375858207)) (lf 8388976669) (lf 68725718556701) (lf 16577781943))) (node (node (node (lf 1368199) (lf 3326241) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 126458199326806) (lf 56628003282983) (lf 56628003282983)) (lf 468418346611146760) (lf 128108474179749)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907620) (lf 53331750363153) (lf 9224444023324234498218)) (node (node (lf 13745439023113) (lf 139648446742556) (lf 13745439023113) (lf 13745439023113)) (lf 417829) (lf 8191327264458147414166) (lf 132507192107185)) (node (node (lf 53330676293663) (lf 109964048269376) (lf 53330676293663) (lf 53330676293663)) (lf 96114251527134608856825886) (lf 121510330736797) (lf 17114816747))) (node (node (node (lf 110511187370117) (lf 3342661) (lf 110511187370117) (lf 110511187370117)) (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 46730922074131) (lf 14227767303) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 7969822190145161560200) (lf 139649252048936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100617327796375) (lf 1008925627905638552) (lf 1007699)) (node (node (lf 123708011454623) (lf 1695939) (lf 123708011454623) (lf 123708011454623)) (lf 106115624272032) (lf 105784551419033653416149022) (lf 572024230805094494)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 15302459464) (lf 11476983971) (lf 11476983971)) (lf 125907840344261) (lf 53332622934048)) (node (node (lf 918828892453707908) (lf 3162463) (lf 918828892453707908) (lf 918828892453707908)) (lf 128105521160357) (lf 6241755205) (lf 132506789404901)) (node (node (lf 1237015) (lf 13087473688) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 51132995510293) (lf 69826438324271)) (node (node (lf 990879889489084564) (lf 13087719478) (lf 990879889489084564) (lf 990879889489084564)) (lf 1024059) (lf 68725987057755) (lf 974935))) (node (node (node (lf 11074117765) (lf 3162391) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 16912449615) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 7181492323)) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (lf 128654538793122) (lf 778319) (lf 8255283307)) (node (node (lf 118208171548823) (lf 10469531676) (lf 118208171548823) (lf 118208171548823)) (lf 450611) (lf 1761367) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 647226) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 139103322218715) (lf 8523849851))) (node (node (node (lf 40133852209157) (lf 3195179) (lf 40133852209157) (lf 40133852209157)) (node (lf 88858040197222780681601030) (lf 15302656096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 128107668906183) (lf 8707908163813707907236)) (node (node (lf 1204243) (lf 1105978) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 101553901283135817486237712) (lf 68727060930637)) (node (node (lf 13745371906056) (lf 105564391079976) (lf 13745371906056) (lf 13745371906056)) (lf 34638307680279) (lf 9076798001593970114710) (lf 132506789224625)) (node (node (lf 53328528777233) (lf 117660629778496) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117039) (lf 8265136760400524181660) (lf 8389615725))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 110512261177481) (lf 110512261177481)) (lf 26940786663461) (lf 876621) (lf 9076870068535266394278)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 1728595) (lf 132507057627309)) (node (node (lf 10404368998033204142098) (lf 11543273516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651925158) (lf 1794139) (lf 679987)) (node (node (lf 106113677893777) (lf 14362894422) (lf 106113677893777) (lf 106113677893777)) (lf 1597507) (lf 123710025195679) (lf 572022031244836926)))) (node (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 139651399532616) (lf 1351717) (lf 1351717)) (lf 125907571875973) (lf 123710025212113)) (node (node (lf 1187975) (lf 3318163) (lf 1187975) (lf 1187975)) (lf 8560118009301034123428) (lf 14832771277) (lf 132506789404841)) (node (node (lf 30238650343447) (lf 116558433779736) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 50583239688212) (lf 132507192090855)) (node (node (lf 1302559) (lf 116560447045686) (lf 1302559) (lf 1302559)) (lf 532525) (lf 68725718605853) (lf 8523800631))) (node (node (node (lf 13221798021) (lf 3326231) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284316102818) (lf 117661971955796) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1646665) (lf 15772459235)) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 3020201997) (lf 1827023) (lf 16040960235)) (node (node (lf 118209782145171) (lf 13892812828) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 531476438915366982) (lf 62129856716849)) (node (node (lf 14966579355) (lf 15033172026) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 139103053766813) (lf 8523833451))) (node (node (node (lf 40134926016521) (lf 3195197) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774371) (lf 15436906598) (lf 127004935774371) (lf 127004935774371)) (lf 119310502109321) (lf 1892455)) (node (node (lf 10134659219) (lf 1105987) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 132506252353741) (lf 13429788191944845393964)) (node (node (lf 88520954929289) (lf 11274936360) (lf 88520954929289) (lf 88520954929289)) (lf 531458844581576742) (lf 123709622509769) (lf 1085498367919390896)) (node (node (lf 87045020344130017658339344) (lf 131954281152576) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1144019320927797406) (lf 1826911) (lf 139105000063196))) (node (node (node (lf 7379454313395251101828) (lf 3244363) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 468400752277372964) (lf 1679555) (lf 9076870067985174806694)) (node (node (lf 5704491029) (lf 15436144742) (lf 5704491029) (lf 5704491029)) (lf 26941189365801) (lf 6107619411) (lf 139104127393965)) (node (node (lf 86871888846994) (lf 13892943916) (lf 86871888846994) (lf 86871888846994)) (lf 9076653868811560468630) (lf 14967087323) (lf 2023635)) (node (node (lf 123705863905425) (lf 15435874371) (lf 123705863905425) (lf 123705863905425)) (lf 811075) (lf 140202699612375) (lf 1148555360443678942))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e45474c438b46146a619c0531865310621b8bb70cea190c2474c39987230fe3b7851a987b047c08d8a9a987713342274c398a3e1f6c20486d10cb530de1a987770a3530d62ef8556986709141414c3182461e941b04a8386520c64058431386262a0c04e4c2f83aa186a415c82b013930b63c28633093a14b2615c1bf030130a604882d4984f027444288bf105130961328376984713e428d4c218d2e195260fc0f718193076266861a983704fc1bd4c198f3226b260bc87f08f5305609c85529827183c0aa4c11848a09fa5f3c0e317cd303e09c8378981b07546044c0b8812147a604c06102b5301e0488c0583e60672601c79514d530063c186a70ca92ffe10f835297fb0e444e44bfb8d3619525fcc0fd0a392fde1ca89c897eb0e544a74b4f81fa0d4a53cc7c91392282c51e8b4f0f9629e25f9c15f05392fc6354876294f328f450583950726253c4c78a790dfe1f9a12ec25d06ed2fbe210865a910308a4142481788f6205c4404bed81220b5a5f5c24d077e0d7a5f4c2ef042e0ada5f3c1bb03012f96030815697c7107c32c4be18e8e1124383842d0cfd2eb631e869b17592f7e5e282390546195432c84a70066109a55fc1ed157d2b4e09c837b02d205b40178ad297bb1a4c266844c97b704e41bd4bd98c7a1eb421b86990cf52a8e3d18aa295570fb41fa83d915552f5e34d829e979701140238362969b2d343f084a5169d090e2dd8bca847f08fc00682428d8b12ac362848e97ab07f41978bd3870e0fca431c82f116e218a5e8c23905452f3e11d823300352f36210852c9797141c2994bc98c7a106c5e3c6990cb12f1611c84250cb12f0e2fc8438978317ec09b8550977f1f2431e87290dce19dc367865504be098c11b82b2977b1c845ddc6e30eb12ee638f86430ce92ede2f9850b0a992ed609a80b0976708043194bb1866e0d825d7c6d10fb52eb61188654863f0c7c0584bab8f6e1f6a5d4c6e10c7e194a5d3c10f0a612e96037841d08d92e8e3c1880097430cd419080b0973f033c17680b0973b1f6c3b787bb0f72146c28c847b02022e6e208887b117e21a2406c80d10f611ea5ccc139086e154a5cbc70f0bca1fd25cac8c1101d2e4e2698748972310f43508438969b1f9c3f186e30de62d325c7c437164a1e2433d4b8d89f215025c5c44b017211223fbc7770a391fd63fb87650fe92e263b587710fe52d861918b60970f1e7c1e1836096b315ac5ac4b858bf602c25c1c95717030e444aa4b7f872a25525bec31d07d60bd41524b7b8836194a5bcc70f0e852dde1ca891096eb10dc2ab4b7390fa11ea5b8c39112212dbe2fe880296db1eac1bc4b6b872a26d25b4c991072625c25b3c393135d2d962fc87a910052d8e1e189e295a70d245694b61845e0a725afc5a30a3d2d760868b5b8ba214142974b5983ea059a40ec47b103a220a5abc5e50fe52d561d08b53872224ca5a8c569021a059a5a7c7cb169b1f342474b4b8b9607d4272856b0c652a4e4a6894f152624ba5a4c39f168f0e444b94b4587ae0f640584b43854a083c1534b418b46186a59fc26101612cf61cf83a313192cee1938237054d2ce61d6896c966f18f43294b358df61952599c6ed0ca92cc63688b2f8b261f7a596c3270dea1d8a595c4a7094a1f7a594c26505452c9e3e487de90eb22dc43a4b25886e1eb42a94b238e4a1d72549c7c915252c8620d8658963f09741a4837a963b0f543d5880096370f4c1f54b1980361004201846c962f1e6458ac33706bd2c4e1308b0f961e0f44588c78106f90bae17581b701612c3e1e88374961b0c7413082a496170c740584b098a0e14ba583c20102cd2bd63c4864115ea14c2582c6f106562c0e272876296031ea42a84aff886e19ea420c8c110812bf637d87e095f708dc35382a095f315a4083816a95ef169428f48579182215a4f9c9f300352bd6083801a95e713e428e4af19366235c00d4aef93b6080452b4aed8ad608040b64aeb92ba285c3528a1a95d30cc43b0483790d222fc41b4ae787861fca572c7110e122b8e04e847b1056230443e4ae1881214c2290c7890a421962549c7e10fc61bac5494adf8ba21f8a56ec7c90fc12b6e282855295b318f434d867695af06ec071814295ab179430b4ad38696006a568c5050aa12b3e2e887e4959b06f42c84acb8da21f82564c2510cd12b1e378832d05ae03243b14ac58b9216e42474ac38a0a1532560c1070a1214ba55fc1ff01612af63458a188ea30bf43a8874f04fe087c32a4abb866207ac1f94ab980a6056255bc7a30cd21dd41b14ab5819a0a82559c08905ad2ac643c8833813a207441945ab8b56185a557c08901a92ab610b8272955707dc0584aa986560fc2553c39714392a960f7820301612a8e128835e94fb1e8c53e4aa189f21de254fc2d705a6084415b4a9d8d4a0ccc15380cd0ec52a6e003809d101e23044154a99800e205640a8812952f273c1c889b4952b142c2ab4a938b7617342474a91866e0d4a547c00708f6204c546c8bd10fd2a2e27583330ec12a26003881d10352a1e50e8a85872e26d2541c829117e216a540c7cf0fa2123a53fc1fb07e120ee34f82650549122e245801a902320ac4168811102a203c41d8007049204a253ec2510cd21dd41af4a7b8246150a53cc5bf0ba6123a53bc2550e2219a253ac5410eee0d82539c41b0a59) (ReplayFast.packedGroup 6 0x33e44e28955137e26c446a89b70d221f5c4de8563026e059c075818b0a36147c0e3876f18d6177c302861313921cec3f747d78d22308c3eb835105091f5e34883371016308c635802301e20d443eb85149a0732143ea8511170a340665f83f099ff0e5c4db8955066e2f2c67189c304a20d8c14181ab19fb0c0c1888cfb879e218e431809c905f22dc4174cf9872e264267bcbd9138533d624f84f299e7134c188874699df2e143ea8511197e0ca41f84b858faa144465f8593170a33bc19183e919e60134025816d02ca158c0758c2311e933ce3ea851119be2d1466a4cef970a33bc678c39711ad33be3ea8511197e337c5a283f5070e335660c83b319c60e5c4c88cc1066e0d7c66b824517b227025c2c7d50a22176465f832900ea0224557c0d5093e17542c281930faa14440c885d88c3f164c30f8b85155e0cac66a4ced83ee01dc657c38907d52abe2c98caf0c3e2e14557804b00a61f542888cdf076633b45a28c19072e264448889bf136223544db89c9066e0d7c1b080fd189a1edc3f88a910a3e076c1728209005230f2676c593195e187c5c28aaf0faa14442ec832b03ee01dc675c38907e92e164b8890d01fa2a4410f851b0a3e1dbc20487db0da2261c351865c955f32bc30f87d50a22337c2ec859306562abc5c28cd599aa33a61c483ec99cf1b4416b4cd58d522eba5d1c7231746319a5d7c593072e24444c880fd1522146c28f821f0ede10243ed86d10cba27020c8c59301d6064461b851b043e1dbc5d782d6970b0cac66a8ce711a6231407e8a91043e23ec28f86f10d462e12673c3b3168a1b7660c8739087e1b74671869d086e1eb41cb899113920cdc1af87b70fe20914383867c99ab1aa466a804f11a6231415080fd043e2a42557c32b03ee2aba66ac3b3168a335460cc793183133561cb8911132203f419b835f1522091410f82a08c3f33946578cd500ea01e430f87d50a2232fc55446dd872e26c44c889c919ae26f419b87b70fde13e43ed87790d721b7266accd519cb0e5c4b94cd58a2232bc66a87d50a22176465f832b155e187c1f84c038956175230fc14b0faa14441d9861f19c61a746014ce3872e26444aa89c319c30cdc551461f8a221f5466f83970c3d337e23e84850ba9336e3cb87991341187e30f88d71689187e3ea861f1982335e4df89c90bca26f2557c4e9155d33563ea8cbf199b0cc46634caf8a2232bc66b8ccd19aa0e2466d81fb19bb0eb41cb893299b70cac1fa4cd98dee1d7a66ac32b09ca1f540a58cbf0ad6187c31885df072e0fc4660c3b318f62722658ccb11981176e06a84ad0112176a666c7d50a2213941958ccd0d521d8c3728cd4885710042154cd7995e263c3c987b712fe233c4bc897709ca1ce421f8593075a24bc0fd8ac50fb61ac436e89830abe18c42ef85fb0fe62e84665c3b307e11b7627c880b0a36126408086dd082231d44574caf999632bc1d6892e999714443ea8ccd09ca0cac6658cd5872e0eb4669c9b3158a24ca668c04d009623245ac88c4995f13944bf88cf12f216e4562872119a20cd46574cd192fe25e466086a3130d333e0e483f0999b11f42428ccd0306176a666c4e5065612fc64b893f0d5207ec1fa86310ad60e22665c7210dca1d7a64fc55f193d33263108203154a2d143938806998f0e1c1fa4cc5968a02c418c83f090db03f4611480b89f2146228ac51509321de420886b510d621a443688c1117e22f4410880b115e001c36e824904fe0a0418880649987001c24c881b0822219c4374b858812197259fc76f0fb52b4e09985508caf08dc31e8656935b0de41bb8135167d187e3c887930f2e1e643958a3d1416241c4958a55135a1a7465f8563180610dc09c861f07062b4c2aa807504da2e12660c7610ec612ac35f848e997f07cc10085d899430ecc620c7070fe1300e2b187ad086e32fc2ea8bb78b0215fc2a6472b8f26300a30fc56b0f5a10dc5db8cbf08de3104247861f09ce1cac6508554997f129424f8466997b0f4c1e880b0993f1ea42fc8631093e139c5408c9e997710242334cb9898212fc4ce89611462201c65bc3b3154532d6113896699671e143ff4abd957a1a543448968996310042018466957b2af44ae4caf97422d142fe8806995b233434a88e4995703fc6114ca987262442585c32f1615329e3d58807100613043c386c706ee09943984ca587b60f740584ca3827205b2650c1370161327e5a28802993b0e5c4dc4c9b80e60352403c8070ef6201264cc39712a9325e26084bb0ec132561cb891082e305c40c94c9389f2150a648c47f09121752647c4cd0e9132361cb89be8bbb01e42b645d98bba12042ec4bd180e22f42645c63d18cd322619883f2990f235c0584c85872e26ba641c1170bbe1542640c33318ff01dc1524c7d89fe178429f4c7b8f6e1fca63cc08903e2067263bc8bf1016001a63ac8bd10d931ce16d874498e303f407f81de98df048c0ab4c6d80f20a92635c5a30e9213342488b9c98d3046c0ab4823917a208a633c7a70e4619d2589c381162531962a985550a161822631c32307d931862e88c5f8a6614d4282857298bb0e8c4f14883910611ea62dc24506fd316619b836298af1dfc2964c558b761642629c4cf089931463c4867e989f03d40ad4c4d81fa056a625c11702a931263bd8376988f01e42364c458c6e)) (q (ReplayFast.packedGroup 6 0x190c39487ff178619fa0c8c5930f320e5c3ea8511197e0cdc66e819107ea0e1c4aa83ad1372334c35889b713622f2c0a589c9126e1edc3ed8c29138a1a3c36b8977158a26f41a885610e7a0ecc53f4b8582ce153c029842d050a1d04226473d86c21fc408b873d170930a63db839714fe0fd41d983870fe2338c5cdc7070eb61a5c4e04b85970a0a12562cc370a3608ac11184fd09f62a3a4bbc68f0f320cdc5e5844306060c4439e87ef102317b42f58ae288871e6419b8bcb09f2202c611840d01e20d44142827f00be110c1268543024e204404e49378b261b443ed87b714162b143748a64831f0eac0c78ce4918f10b45ee48058bbe184a2ecc3ab19c9063e3eb818e88cb1c8c3ad418f8faa14442ec8c8519be164c1cb88d7031e0cac1918319065202c40f3846519de0e241f74465831e0bf42c9818b072e26d4642832b138a1a3c4df84cd0e8e1c1c3a486d10c26177c3ea85110bb2337c46b8329063202c40f38323138232440a58465100a04dc0e3858502f217545e78483094a30a415b887b8c82196a402c5df072e201c66b418f8b260e5c4e087d50a2217646428cdf100a244407e8c370a36147c10f876f08121f6c36882d70cba02240c7887b07120fac1d98cf50d2e338a43dc397122203f428f8409186e087c28d876f0fb61b4432e86a519de0fc2402c7d50a2232140a58cbf100a11941f845158a2a0272423c0f10fb61b4c1a8847b10fe21f445e88c1102621240038c710492017c140481d8c26110429f44658b26062c1cb89b512aa26fc4c889c1066e26dc4d888d7190a1f5428885d90306337c1d98c0b168a338c1b0835f1392330431e81ad048a1edc2f187f119ae1f6c38386b30f5a187c33b842d0d2e271460e86d717ba11ec02f887b08ca077a402c7d50a2232fc663461f8c7a1eb433f45db813a077c28ac82908cb22fc42344558de208dc32e418b8756164c21f8c850c3e062c22a851508ca25dc4be897912fe262c48680fd0bb62b143588c370a36147c3b784fb00522e6c3ed45158f3214541d681fb126111962c984650bb70eb42ed89091296231c49b893d125a03f461b851b0456088c3b784fd09f6001c3ed881b0da61b5c40e45db875a242407e8c370a36147c10f876f08121f6c3688cd1128d119667c85db06460e2467885930646119419481fb100a0fba557c7b7186e146c28f87db0052088c27e84fb0dae2a3a402c3370766330c2af8aae88cb247423280fd0abe308c51345db99e207ec2ed8cea88cb0cdc48e896110da289c2328a2c8bb707ec2dc85930a221f542ed8805193e330c53f4cd18d4e1972661c3b3168a0cdc1b08397022e24444e289c901fa30c43db851b137a1fc427b8b250e1e270a64fc3370abe0fc41d98aaf872e244461889bc900b12ec25e891d01fa146c28f84f90812289c2af8a2d0d4e119a2edc4e700ee176a22acce50faa144465f84550a2b1e6466d8c19132e234c4ce8c9e88ab337430f87d50a2232fc2b58aaf06462ebc194831905fa060c22a8cf90ad61f542888cbf0b260e5c66989c512aa235c34880b10a2a27243e785fd0c6220142aac4c30e0e1d1a28ac691072e26c419b8bcb0ad6052c21f87b70fb614544de81370bf6153c21684370aaa270a232c4bd097e153c08b8363048a09445ec8a3088ab15ac3ea8511197e0ecc1f48cc3175e02c45a28cf9038a07043188aed08aa119419b839719a6338c4e4835f0c861edc3f882450e0e19e2661c04d00962bb2557caaf0faa1444680455584a21c3c3364515866e14522a7c54f0efe155228ac80b1846040407883510a292abe30f8aae98d70e5c4e24b598f5a10dc2aa4aaf872e0eb449983ad02962abc0c88cd0955f0e5c3ea8511155e0ecc2b58cbf03222ebc5a28cc1138a26444e485df066e0d7c1b087b70fe2091408b87070e1e2d644e189c10d3218f431884550cf12ebe25f84bb0c612abe2b58cbf09ce01d42ed857f0c61062e1d58c850c3e10fc2c9818b155e25dc4be89711316243407e8a910a36147c3b784fb00521f6c3698b9b8dae2e6c23d4aaf8b262abc3b48799121e2e7607e851a955f1f542888cdf0bb210fc2c98cf5155e2ebc0f38b9d05fa0c8c18c8cc301612e763ea85110bb22ebc0c781c9087e164c1cb8911138a26fc4d889b701fa2d0461b84c9043e339c5ce4baf8b260e5c21f8baf05fa0c8c48889c5132226fc4d889b712aa03f43488c370a36147c014822309fa31aa661c8eb11be23dc48088c5119a03f43488c370a36147c014822309fa234c635c3371796330c6354baf99ea0e5c1f58389175e1a9c4e04aaf8faa14442ec81f7065202246768aae99eb1f542888cdf0b26302c677c3b3072e235c48889c5132226fc4d888d5136e2d1407e833706be0d844e48c370a3e1edc3f8802904121f6c39d87131682076c61e4c0b8faa14442ec80a303ee0ca40448191032616142ea848309562a7a0c5c3ab031633925c2c05302cd062e3ea8511190a32fc1d5861f170a33bc68183230632062c3ebc79919f1062e17e814b087e164c646818b00a60e5c67c89c512aa26c446a89b70d220a0c3eb89c1048a094467b89bc83170bf43ea851119be33d40a5843f0b26062c026804111d6237c02888f71202234c46687d711ea158c0b3846901d6302a0c5c593072e0bf40a587d50a22337c2ec843f0162) (ReplayFast.packedGroup 6 0x2ab61778aac84e3013c138473189821cc2137c04f04dd09ce02782728c1312fc3044429880210a2397c4c10e5d1cce26087328e6b130439a460b897e182a303c4bf0c0d10f6201843c8873100c21c473789821cda21dc40308750206025808095af013456b4c71968a331a614c5a318e111ee3488397136226dc61487b70fb211ec3a24cc78bfa155640385550c5d110e2218cdc99870f541f94c7b93861a244da4c798bf218b2623c7ad086e19d2546c4f902461502409c437188d11ee385870f10262a3423d4c398d661fba417c82f01392e560958ac5800e2e5441c487d875a251240dc5a31871110e64e8443190a14440c5881b10fa0fc2431c7931709166e3f887450606218a23dc59b08f5204e452881306a608ac11180070c7613f43bc48638fde1d140d78311079b218c1e6487d87a20f4c65e80890332067407081150302003401d848d19a9110e64e8442901f048c1b146dd8efa196a221ccf91036321467586dd103632140c5844307e23212380c80f000d110e2888443168a0f641eb8089033206740708181022a1234006823519a9110e1d987d508861c040488089066e1e641af8b85048a31ec2ef862d0c5e13c42318afb179d110e19b87990a220d7c1b08b850f6e1fc463d85df0c5a18bc27285710a6e0e5c25c87070f320cdc5628bcb0c1a26c448880fd02362a446618bab0da22704221875a8dbb321467c83f10316321440d8cdf10fa1b4463c80890dba331c66fc511168a0f641eb8089033206741cb80eb01c226fc1758181022a087c246800d19ab0adc1664cc78f320ecc5c2887d0f6e1fc4368870718f202241cb86d1137e168c6778ce50eb5302e034829c9037327440d447b8b5a11ea40dcc851816206a660c70f0fe12d860398b609037321440d83f0973709441404b3f87fe1de2562c3cb06c206b463d4aa18d222982454c7430e921c2c1888ae290ff0ac4167487d991a168c1cb8bab1391211e2d187da903732140c58847072e2cfc5a28cc710fa21fc60c83b3029626444e489b111aa25544e283370f6e0d7c1b08aa319821fc412485df035a1c2c5628a91020203c4003881b101e219c46088a9107218ec550812a958b087c16782f1016206f466f819690ff0e5c60c83b3132227244aa83370f6e2a8c3f88b9b138521f63068cc7167e2d1460c83b30da20e5c4c889c9136226dc4aa83370f6e2b144e28bab0b3616b41af8361154633043f88249035a1c2c23d887f10fa22f446088a5113217bc27c863b0ef12b1637889c0908f062c6428cc7167e2d1436ecc8d18320ecc15c818b0b460e5c4c889c9136223544db89550f6e2eac3688cc10fe231e42f185e90d66024436e8cd5138a26d434886d7183a2b1408088468dbb30642d1839713921edc3f8870717561b4467186dd09de270434b875c979f0e5c4e047018332067463c81bd01c20f7c0c082f10902123424482cd179e1c02672c6a5138131e60cc82d3037a0bc41ef4b3f814602840448c79033203ac0828181091a162c54f8b3f191a337e1fa81630c592cfe36885a3167d0bae2d18c36819f033c1754cd78c820872668c5f909ca157c3144b3f967e310a661c2e50412166c2d685ef1136226445e88c11026214c43e800708f608ac38a825886370cb418d80b0997f0ac410e481582ee001c40a8842994f11ec38d887d118222ca64fc5171521062e1d5818b19c900d60398c9b02de12b401a80968317062c66e4c918f6205041bc4c878f0e200a5b7c5830afe200a557c4ab095a0b4a540c04d009e241c3d5837e926f329c40182610d8b1e1c1bb418b831624dc642839713721b124d9c1390a9d1b1646b86c506560c8c18c8329190e32441c1891101fa27142e48183016226cc55787ab15022dba648c1fb0d8a0c6419483ef190f0f4c1cb8a7f9372321a362c6c514fd30a66148baa955f164c4d888d5136e27244aa8cd30d622aba362c3970b72164c4dc88d7136632f40448c91122203f461b821f05ae1b141664c9183f6302e1c183f4926f062c6428c0b126e33c419483190faa144466f8593016232f40f38c9107dd24de6788c0b190a062c2c9893707da32461c08383191a31c664a80fd072e26c446a89b712aa30e6621876f0fb630a636b86d31589302e6428cf118160cac6354c0b831632143ea85110b2624dc60587b7072e27143ed86d1185232fc1c183ea985326fc3ea851119be32442c9891101fa30dc621851f043e13dc27c840917da27044de85d50cba1ec42bf86a30d2e10ec2ba854c98171f542888cdf19220fc40fb81e7170a02c43d58c6b0e4e20045408bc3893e12ac3af4b85872e27224bbc0fd02a924de3ea851119be302c65e473d81fa30da0c8c6f10cb9062e1d5818b19c9063e10c878e8317062c0c7819119b9110e3528cea8323060c2c983971372244466980fd186e087c4e0863f1871062e67c818b072e26d42c98799072e0eb43ea8511190a32fc0c7818b19ba26e446b8cd313661724358819105fa0cac1918319065227144aa80b10d1e110c4e48a81168a17f440188070f521e9c38389bd19fe1d1c223880a88871a3c3cc8397136e26c419b8bcb02961edc3ed84430dae26f456285610bf604dc0758351170906463cc8cdd0b920e5c4d983ad1372334c46b83370faa144465f83f5070e06445408a7f07660d7c67182450f4e))) (q (q (ReplayFast.packedGroup 6 0xf0c61887f31a8b354c2f74d4387fa0fe428e4c3982b601546048d29105221a46698d451846350c57948a99a72353c28d851d0b42184430783f9115230e44514d59931e29946abc6fb0fc935463488d39167e34a44158819109a1c04439806117ca1334227844d09fa047420584351aa21de26aac7c3102a34dc0aa4d5389f615e428d4d4d83b63532562c4f909fa20c6562812c8af734a43e18b3f1a9e20c460481551a6e21341e28d470fe61fc438c82e101b715ec06d4d378f8606b469b484d905220ac434870109fa146c28e8497082120c63e18b3f1a9e20540f18515109621341e28a990fe213f438c871710621de240ac1a3034a1fca28ac51503c5036e06d88149aa318dc4514d4f897212dc3f74b3f87fa2cfa6a6c05b0622134c0604d4582aa056c6828055105620bc435883d1a8a04b26a5c7c30bd234da6a4c3091a261b5436d88a29a271d243a284c91a25351e3e183c50e261fc26a2c4fd0a3614746a1c5a1082134fe4b08d3e9a831c1c33b4d3f801e006400b88b6822b003408a4d3d8e1e1e6c3f74d3b81c2045269cc4fb0b2a146a69bc3c70fe534d620b86990ca534ce3e586e70fc9240600789009a6307340aa4d2f87ea0fbc1e98a829a5b091408b837e99df274c6774b73801e2dca695c227130d34a6022804302ad348669085529a4f10b438386749a4b1afc3984d23933a0064007801711b934860a086090a99347e07b85a50a3534763e18b569a371f0c6604d198cea19ec17b873285db0bb43984d178b2a16844414d158e0e1d12689c70b11453446216844896af1e745ab4cc18f363302687c81910e610ca686c0c905a12e460078b909a17130c3a44d098dea1f9a683c5e30bd22b8a682c05b1a07076c0ad4d0180c21a4c1424c5198a2155a67fc39312fe1f9c3f189870f961f3437c8cdf801e337a67ec05b19ef0c441424cf5802e22fa678c4fd0a3533be00c8017001e236a671c79f049a0d7a5dfc9b9177d0b863e187f1071e0b8435e809d11721c6a5dfcce3177d31566718c5499db13245714ce78a9e1544028850b0a1a00642024ce58bbe10b42a74859800e21641554ce38fc61f9c3e587cd0dfe003a66fc017003222b266ac0610d261334604844f0a2e186a669c3c30f3e0cfc5c38a8d06bd31563f187e70f961f3437f8bd38032005c4624bbf8fc61f9c3e587cd0dfe2e4600c801715e12dce00c801711812ab60308bdc920300644804a8d849a2a32549c57b10292a361248c3c9417103428f4a09849208841404a05896a2ac421a4a018cb21954253842693fb1e7c1af49f98f4e1ca433a49f78376038c0a449f38f0a14ba4f7c7290c861b3a4f6c32317a5279e2a785510f5a10ea4e6c63f0f1d265e03a84e901a925e619d833d1531256e3c9872b04d622f2034c06901a924e63c28530922f1e3429946798cf21df433e4901802e233a47bc4010a6523d634d8bbe91e324fc54948ed8f4a2a3200dc901003523ae47b89cc91cb24144cb48c5918a245a46ec8d312f1236e46d895a919f23c44f948cd91ea24e2464c8ff11b9230646488c0917f23ec45f48bd920e22f245bc8cd116d22b646788ac914f239445348df8f9a315244fc4bd1721123e476848e90cf23ac44f40418082219a201c05108050fde46f83f691c3013c556443d897a10f221cc4bd087110ee25e843a914b23b44524435896a10d2219c4b5086510c625a8430886b0fec21a443387f610ca218c3fb0861123e470848e80330064247400f801e123a00bc017091d006e502801a939b27e400d49979412006a48bc917003525e64cb801a92b7273400d493993ee006a46eca010035230649c801a917f27f400d48bd9416006a45bc95b003522b64bc801a914f279c00d48a593de006a44fc9ed0035219e46e801a8913122400d44038806006a1fbc3f700351016202801a88ff11fc00d44018802006a203c407003521964338864909f219c427483f90ce20fa412c8671049027644f809c800f227c0034877913e21da418c8b7106118ee45e863a8a0722f42814853917a214a439c8bd10e520b6460882c914723045b9470191821c0244bc8c11159223e460888e90d72304435485f9182217a41ac8c1106920a645f8828911722fc44b463b914a18ea418c8a70c7520b6451863a8a07222c281409d90620272414c82901392066416809c800f20640034cb1861e33f24d6c3851359325e64b8cb0987b011461e4bdf801e2f7a5dfc7a7177d2a4e49c8a92994f12e46534c4587fe31125a6c40116992bd62038af496c30e1c5b04c2d8b8230b25c7c7ad171d29de3d18a7695770e1c55d4c818d52320232bc69b0cad331e4dc8cd298ab141c62a4ba58ad22e925c8c40317212e1e19f8b8696771a9459d4b0d87022c32582c6a31609096e023825a84af011c12b4129808a04a212cc04704b1140e1fe85028c770ffc31d44d78966135a208c3f908211c6e25c871a8e3b12e438e45f1896e17c22f7c4b70bdd104e1fc841280cf010c033406580860192031c04300c510d60248434886701242194431809210c226ac4b309a904b6022812c825701140954b9f89822e7a213c401084d01fe025807e80f7012c03d407d809601f2278c4bb09e113d625d84f489df12ec27744f3897613ca276c4bb09d905160268144829301340a44143809a050a0a3c04d028d) (ReplayFast.packedGroup 6 0x11ec3bb834f0a363404142827f0fb2016c6134db393822f644da4db1834206b430b4daf85ca0b7c13f4dad943629445ec8a6697d70cfc5f54d69867e047c6b44dab97ca06846044da98ee619aa6d3c42d0aad369619584429b470d6c1414da18f5e191413586769b3f0e5c5464d9d867e2a8a6cdc3c30fe1366642e83149b2302ec0ad47178e2e1fc26c7c1cd023e05626b5c70b0fe1357e1f58c9115052db61ea8b6c9abb01842264d5b8b5a354636b87da998b12cc25b861298cf053c1404c1187fa0fe428c4347868e10425e5cbcb11a12dd625984b90e852b1e31e86990ca92ace6948d4315c52a36002895512da259c1c987e70df62542440c3d516c92106285878e85c31eb45ba41738e12199a002c173148e24a44e380050d021a54345869114c628745348a6d0722278407e863d05c229c43c9857b1356241451c833907260d4c4c6821f06562b1c65e83f08af70cfc1e1835f186209145ec8a5285c31c8c633842d086e294c27c87970a7e150c2ef8123100e0f544d5400582e624a45238905138e28e46cc89e1000a15ec3c980fd06720e4c1a98c1105c226341ca821f13560cac4a68a6307e21bc45598cbc85c31f0c39c8a37140e240c19f83c3170e2a8c3f9835f0236177c124824d05c2016c682815b14b6357c05d80bd0c5e1c041a384e5089e2872170c33f07860d7c12682490f861fcc6a98b8702360b8461e882b105e0154420889d02b605dc0ea8d5a8af727845388393131a0cac6c7455580aa2202110c221049209fa1e3c35f151a0d82002c929148e29b400287930f8615541e38d371a9620543f98a5b02b2177c2f680610c5a294c2af8a1c8aab1e4c6a387c3146e03f419c83531aba0e5411582231aa215ea002c929148e03f44f08a71120a28e4002819f072626345418d8e800b29c44f08d91148e24a44f08a6d14e215540028a5b072626345318905147228dc503890318e202cc19483f107660f544d5833f18622a8c1b0835f14a629a4122824d151a2f645028055068e112c50e4c7198e23312002ca7113c228dc50389031ad634e4682833907260d4c4c68395043e08ac1118005129915564828a390f3226ac1ea83f105fa15540cf8a83178f0e4c4c645558f3226ac1ea879714a62f1c52d85f90aa936660b98d978722271a6cac5f90c5d35c61428209050530463c98d548f8b07540aa470d84b60a0a002c7c5048e0014441880d151221a427e841117f100161238a1d1a72298c358870d000a1d143a38c550da2130c20b8091095d1f164198d510f8a220a5e3c0fd1a0a0ce41a98a63044608ac51b8a0712061e5c3ca8c11048e2f1c50e4c119ae221325e3c7970f2a2f1c5298a69043e30445ec40059ad6091c3f48a370f8a3654002894d09f22bdc2d281d5068e104430b8869111617c26cac7d105b2241451c8a370f8a1c34002874509ee13e43688a530bfe16440bd8a83156602c25e3c7690f2a147453484090c7a2f1a6b8ca05155935a61e08360984f1d143a482e5184e135262aca390032003c00b88e482e705cc62a89ba9a930e4c4c04c558fce0e4c4c086fb14812406511890082e705cc488891d18aa35225e9c7cd0f9624740078bd29a930e4c486417382e626e43f187cb0f9a35245c84d658812196a6a4c7e70df22702689c6ed0fbd05ce0b98d1283a3016c0e8815a9a271f9c3f18cff8f961f34454c8a919eb1bb437c8c39946a00640078017003522a65308a2d0de600640078cf490af1bd46b843b78f2e2e32155c98b0dda261a0b9cd9301fa1e4c34887c31a9e351c6ae8d291aaa20ac41988a1055635a41d983b70fce1b4467f81730c1f0bf41f842ab8d221e4c6a38d291aaa1f0c6a78d5d1056350c69c8c3903ba0aac1d987e70da2344c17e83f119fd0aae3c986911aaa1f0c6948d471a9e35744158d43187222a43bb8d3903aa21046b281771a92215c3f987f1071e183c38582ab04461cf26b4cd431a9e1fcc3f88d530bde1c2c27c8d6882e734a441988891056350c3e187490e8a35d426a870b1812228c0b9851499ff276c37d8cfe9b2729e43f14d9185fa363e1fa83f107aa0e226c6c309061e25d26c5c3cb079220aa6c4c1ab02a9076602d81d902b52f4e48e87cb0f9a2f4a6c3c1d70c3536163a48d1309a620aa6c1cd530a3635866b18d609b0309fc01082829aff01841404d7d967e0cfc4ca4d7b8b2a185a6bcc6390cd535de25984b90e8d35d624984910a3d35ce04e88b90e3935c637d8a609adf1014203878e9adb12cc25b86189ad713242d08749068b126428f424786060184266828305ca1d1a002c3031a5234e46a1851d1ac600141a382470ef20d1454c8c77182e21a43868d6c848f0c0c1238d6a868f01540148284848f091c105827e800b0c0c0028001068e1de46b5cd6b0d721ad43a24d6b8606203460b88691ad635b63a384cd082135ae388863a9ad3358c4514d67899216843094d65800a00041a38d509ac7146c24b851c9ac3205c44985b09abb1e4c02d815b017a02ec0ab8d050136350c6aa8d290d221d241418747050a1acc38782091aba1ddc19f83470a3a096c014870110a135761048d430f8635746af88970e0200a4114851f09361b7a6afc8511132356c12d4d5d841213f408d877904b620b442842e18f86353c1e18aa305c105ce27d81730b3a354c2be4d5b8f86)) (q (ReplayFast.packedGroup 6 0xcc2154e978692100a74ac29f01960a8a749c0ff01ea247a60dc34b18352dce31e82390462100c33d4b11927e2dca1bacb1106e93a46217879d0bca199c3b687ee8cfb1eb435084370cf921063e887a9108132ce25e84bf09821ea465985569d1700647454e8f8a1e03842c84e8d802e003c0894e8b802e003c247834d1add397e72f83629d1330fc3ed4e8781da0d4a742cd090b26186a73fc4cd0c2539f63c285329cf71c3c334437d870e0cbc18e8cbd016204d41be4df782622be26f9c1390f62157456d4bed8f4e2fb26d9c5930fcd321e0c281890c3516662cc85e30c252ed63d78bb4985303fc61b4bed8e5a0f5c4004b29870a2ca25c7c385026a05b2599c2dd0c36185c05f81af10312c5634b8b36960b07dc6144287850e1e443ca87970f321e4c4e189bd1322272458289c50e462c5431e89c0962b1a046238677136a099434a8954960b1a44582826512a90a1e14389c091af1f9c144c9b90b7e321a143c28711ae271c34089b9051225543488e7a85131a0414489c50d1e1a0c4da89c316921bec11b8ac688c72f644de42898dda26e41d08b49126608dc1938bed166638bc31f8df2850f235c4e3868113720a244aa828713861a0c73e42898d0226e43488e7c850f26bc46b89c708c60914131826513222c541d989c1171e08dc143828912e60fac1d4893303ce07dc53f4b8f8c7a1a0432a86fb12e60ea46fb893288c7235c4e3846312e60ea45c7893298f704bc0b24b8f9bee2702231c463046e2702231c9af0646235c4e38681053e0a841c0838700a62644488833708c60d840ac8b2d8766333a231c68106460a7c1c38911070226441508117024626f458289c5165a39fc4da8463171d2c163478db291af26e446b8c7b160a27143488683138225544e183a3135e0eac4b9823706462f244dd8cdd088607240f381f703e602c44888263189a014c57d4c2983ce02c2582cb0516470e8c4d74b05938231ec3408b0513861a2c4aa8331075625cc37882371646064416786c905e60adc10b876308b62bea591c3310de208dc3ae8191059e116c1508b3b07022382582c3e11372235c31e8c2906562c1437889bf16f626ec66e84430b4607240f381f70c3602c42618b229d0718f45ec8db7188d31ee34089b518f61a3c34a89c1138a25546148e818c7a1bc411b86549cff1a044dc868f1cfb270473dcdeb138939e607a81549cef02dc05c87489ceb164c5464c878ba62e425cfc3d50f560fbc1f68c87173d37fe2bf8b6f1bfe1ffa739c0230825322e34b8c8a9ce317e43ff4e6f817202d430c4e6d9b5214fa23dc9b908f539ae193875a9cd303e407687009ccf0cdc6184e65814601f2731c1db02b12a6e1268249153539862d386129cbf09e40ab4e5d843e196272dc7a3024610bc1b187770a8539660ab80ef01f61c026d1cda302b1395e12883bd0f3e2c5272ac63d0c8209ca729c77f0a6139462cb8c169c9f07241f54c87836a06e46434e4d8bd61e7438787ee9c731a1c71c4e4b8e261c2c5714e4989f2391e07e8c429c8b00bc01d82a29c8713343428b788b5707542d54e41848a19b271fc40b089138ce71989729c7b164c0758c829c77017c2688e349c731c443a34e3781b204a271ac685085e1132643cc8706f138ce119823b15e138c61a487af04d60dfa717c7e50f061952716c4cd0c3138ae2a9854d0386037c0a14e2999821db43334e27844e0a12712c5df0c3131962a7855318ca1e340e28c909c4710bc3364e0b9c16194a70dc7bf1c35388627c853e9c3f14142964e1d8e1e33043fa87bf1a0d386e3e08ae29c33045c2a74e178ee6199a70ac7c10fdd384e20e8ba699db134c6764e11824630c43bb85409c1f03d46064e0d885a1512705c03f084d382621786669c0f1044702ca8910dd380e26686930e8d38063e685bb0fc537b64dc8ded0dc61bcc6ed8def172137fe1eb87309bfb1dbc6dc4dfb83ee37e619783f49bef37dc3f187e70f9a378a6fbc9b90b7e174c6f18b911beb1f2c3f04df38b7e2e426f8c3091a0137be3e687e29bdb1f843f387cb1bb726e42dd8dda9bd71bb43f08b4d0f06194a6f4c4a50cb9379e1878d009bcb08cc11d848a9bc726e437386f91721378631e867a9bbf045c2ef89e69bbb29e46894ddb8b9a2e42599c6a5166537662b485309baf0bd417b88009bab1da427c84fd0cd6374e3808dd190e210c218fc333063d373e3e189c69b9b10c44398c16956319a4333824f1561320e0aa8c830c2d2ac655884309b9706d40a14dc989ca11c25e0c78d0f022f0210cc21904dd371e2da85f50c5903ce02a80f302b537163b887f0976b0e0c65e837706f209b45da4dc386920d2c2004cd98242047454d434186820d0c380432d865a138c66c4dc1883619646dfc7890a6136f62f286129b7709441414db98f3a17943f74d278f3a14fc69387ee9b6f0bdc1374db5827e14345924d9f89a6076c5a04d5b8d721de2572c7490e8a134c2648ae498e30f0c68e4c27867e0f0c55143bf87820efc40c434f951a0d3c34086950d22367c4dd8911138226d44e280fd184e26fc1d189af160a30a61d58972984f168c17583ab0a3e087c204819112e511ee37786e117210d3e5468d9f137624441d189af01fa26dc46a89b911ae0eac4b9844305fa0cac1948a83138a067c61489bf18e227243db87931ab6) (q (ReplayFast.packedGroup 6 0x4a651a8db90e1617944f584b11ace0edc71b8129107e345a094c7930bca0edc27c880b103a04a2016c4bd090a02b405284bf19ea04e47b8818102ca158c0c9802d00fd3e1625e84bf072625fc5168d570b2617445118c230a36289c27b8f5c9f070e544dc4f819ebe274c25d84bf175e08042b385610c5e288c5138f7f8b2632aa7becea9147a3de651a89b90f26351c7af89d3147227ac47484b1090a121c25d84bf08fa0e541c98b1112fe3d445148d4b1ef2164c2e88f4d144613f439e80fd1ef73c4c68288189ef3355c5164f77870607cc1f54f758b26308c51185c3145217947b9c1d50c2d3dc625e84bf13653dbe25f84c10f921eac4044cb98f9232e27b6c76f1a793dae7898c169ed314242024217842e09ba7b3c1d5189d3d9608b85449ec704c41bd4f618eda19a2607c7b1181d28d623e8485090e3d4c51a4f5f890a121c23e8f5387222e4265ccf5319713d7609c85569eb714ec3354f59844e09fa7aac4bd097e1304551835f06c228c4122811718a128d64e98a3509763d54260875f065625fc242848708fa32ce1c98b90868712f425f84c10f221e4c3ca87990f2e28f4518899d144e201c1a18cb30f060dc433f4f55945a28d424286f110ae3d525d7c201175d3d5e3d88ac29eab25fc1d58a3886871eac754411b8686046c1b14f538f4e3aa2628c7ad18a127f619f89fc9ea307ec2e5862e9e9f0aec5484f4d8b2617445ce8a229e9708c411787029e930be439a4365948203f4491435d86ca1dac1ae4f47831627527a2c5f9087129ee27c8a7a8ecf1dd43b3835e9e873044078870098bb31745384f4184663cec16a4bef84661bf45f74f3f8f6e2d5a79dc6e91e753cf637f86eb00313cee37e80189e73107408885309e6f1f8425587e298a7017c6294e699b06055c734882a93fb0f0c4fe4f358b7617346914f338df61f343f24f318f12141c32d86550d4e109a797c0ef19e13cb618883031a0d1cee3e085e30fde1cec309425b8e02214412d4d938b96364a795c2b916d13ca63c38eac9e4f109448b4f258ec212843ad4f1793223c5c5b48d09072e26aa791c3ab13553c8637187e69e3f1fcc17387ee9e2f33e44d585bf0ba63c5c3f087cb1a453c7637086549e2f12ac78b4f1b843e164c39e4f1999f226aa78bc5bf0dc6348a569c50d15a53c56417883d02593c4e115822315313c4637786e118a93c3e1c183789e1b17e42b0862c9e170cdc3d1825106c535061228d408def1bdc3728c549e132dec20d85691b7d3c1e1c3807302c9360e02d8e629a87350c6c14dd587fa3752782c05d18a537fe3e88dfe9b9b0fec6e64ac587fa2b125ccc7b117313c0e3e787d117213b9625e84c10cf1166e6a7859a909b350c4264ae59aee2b926c1c4b71b0537563b98dd48af71e7c2bd4edd866e2d3a599cd6d166537fe2468dfe9c9712e47254ced896633b253ac7a514e92a6e0238a9a9c231e947084cd9808a3362408c4b71021091e34982469a0f12dc6834e178f42385a41bc381106d373625b8dcc9d031e2476e4dfb870237ea726c6971d0134863e08e4c958b0114562400584ea00125efc7b11a412f465e88bde9733158c5cc4b738d362dca770c3811dc138e61818e3897471e9c5d14e838d323a0a43fc6e910fd2bfe1928afe9da31e047724eaf8d4e3aba761c7ab1d8539c63d48e70982b1ec460a4c218c7a308269ac63d1a6928160248a0492b7256c60c4c1b8f62306a67ac7b11da12c563768b14978315845e048578dce33d2155c857055527be3e789ee93f3190c4fc4cdf92fe337a5c8c9b9172119c60278670913f014444f443d80a210f221dc051087521fe119887e9e031dec3be82f105f21b3a6acc3a3073e3564538417389f613f454481729dff085c138417390f2220c21881729dfb1df45004efb819a01ea77cc41b0a613bde37587e08f8b048c3e24ef5899a1a142244ef3899a1122778c5b50b820062777c49d09e13bb6342842f1c2f385c2a14eeb8efa1952774c2650f5e3782771c32f1d4d302e2ab8c650a0a15d257fc235181520de35087af04ca10dc41b867b065e0c7477144578aae115c2a8483784ca1a8441b8afe9b9b17942f18dcc97a31a9c5e848378f161df413286a1106d3b5e0888c609bf73b5c6fd8cbc9bc31a6c6f04ee78dce1f82772c78d06de155a771c78b1dbd3b865868261063a3b84018829e8873014421c4ee1814601f45864edf997a32440584e959d2a01f41514edd8a5a14bc01e80df080d3b6e2e987e69db31e342a64ed787da0fbc18e8b049dab1a143878e909da7191412f86769da3143409f85569d9f133c30c4ecd899e113a765c7b70fdd3b2608b8c929d8f0d2c0a244298a6214bc25284289d8b0134027837a9d8709841ed83769d830a7c01882a49d7f08d4153425d8692097275ec50901be14ca6d4cda90a853abe038841f08d53a8e1cb8bc681c7038c75148379d5e0ddc1528077197904a628d85191b6204040788411106e04a275dc239054d3ae63db8cc09d6f164c3f14eb5910a135a253c4a708553ace21b846c9d630f0c68d4eaf8096013c1524ead87ae1c9c4004eab8bd21fca754c4c1097e1ffa753c077054d2d363768b4d0fc21e0c32d4ea583ba3022751c1bb02893a8607c805702b53a7e2fa87d110053a76321871f0cfd3a6e0b4802f02d919c6338843a9d33) (ReplayFast.packedGroup 6 0x3d46044c518f922b7a4a8ccb51a562542627c61b0af217c2625c5c51817141425f402d805a302a41bc02d106d2c2e0168b0a976b00b479e4baf805a3cea5d0c02d1de12d360168f4086fb00b41be4b45805a2d3259ec02d1d192c160168e8a959700b476f4abf805a37ea555c02d18c92a960168b04950700b46f54a3d805a2ed218fc02d063d28e60168d5e946b00b4697400f805a003a00bc02d002d28c60168a82945b00b46734019805a0062514c02d1979033e01680ce944f00b46524a23805a2d12507c02d199126b601689ac863700b418d49d3805a2e824dcc02d157d26760168aa4931b00b455540b1805a02c226ec63d0de22dea038c07108323aca0c0c193033a16140c04471967a27841d5897488471bf4211406b80d6106426e8470884708ec211865c92ff2dcc5eb493f8d3624fa4b0c52d007a14ba49fc63d16e62f4474a491d8c7a34cc68c47b38ed22e72312c0cd01a60a922eec5890f1d13060758352897f156c53944bd844e0c2414241d383a6313a25dc48d0b760a6a249c52f007a370a242c2ab131a1bc4536447d883614d222ec9811aae29021bcca4d0df6260a1a1c6170926186214dca47129a173c2de8c54851f17442dd85cd162108163228789086e156c5928ac317be01342bf8e80815b1da43b580fd17f20d4c2048e5c805b0d0c01689b8814b02e43a3402d805a0e444e9402d993a28e4016848508fa02941d980ad147a1f241ea8ea9137226743d4833f144e30c448e8387051e2ec408b8205144613e43f185930bae146c0f980eb02ca17740b44205993a28e44dc87c9193a28e456f8d4c815f134c6c340ad814a0ecc51a80af015a1fa41028a2713720f7c68d87b1146231445164205840a26e464e8a39097e12ec71b428f993a28e425f84bb1ea224fc5d789610ace164c4bf4205814a0ecc5148d1d1371029622e8a0f123a28d45658a3d0ef6327451c87e10fc61b4414787ad0f6228c44ce86830e1e1d1417e83f1123a2b2c51e8c9d147228d405680a5053608147a6876f19820de44dc429b8392247464e8a39097a12ec25f8f510b86189449f8e931896153a147c77b144e39a45148acb147a289c2f2877b193a28e401684bd09821f8c2c9861703920fbc1f8838105360a3c33c87b29cd32b2c51e8c9d147212ec25f8f51127e03d47ba87e2941f2b2c51e845d005a0e1c50787b10f5e289c5188e69146a1c3c3418a290bca36e43b6876f0cd21504122811706e939a6016838702512b2e25f84c1100d283e4ce802d146a26e41bc8a0f1a3609145188ee50d3628b222ec45d137125fe6558a22914b2a2443c445d959622944ce8a35097a12fc260833f06f225fc48e8c3106c2289c08b855708ba1e1451888091a3628f24bfc02d072a0e4c49f897f197307cc4f64acb914a267412289b9141f0cfc1bc835e914b327451c802d146a12f425d84bf1ede0e0451e825d197228c4341870f15961e1c3c287b506ee34f44dc82450cda28b45078e6919ea15341ca88a5127e3abc7a88575084a3b5a734cc9d147212ec25f8a270bca26e45148e379ea235361ca893e941f00b41c08cb91462327451c8f6f147a353451385e5085e28a4507856b175d353625e84bf02723b447874acb946a327451c8f6f147a00b41c08cb914621c3c3418a35193a28e46a682fd15961d126a6c02d07020fb265cc02d097a130413283770f1619fa628c02d097a130431e869b0ce927ae191844292c312ec25f82010c5d12c61c08374805b00b44b04487885e14fa016cc9d0059117625e84bf098231421bcc4bf09820ecc1e18807147900b6242848708fa00b45c841898312061430b408384421d241428c77099a134c40f8064805b00b44ce83370f323d7c4e98a39090a121c25d84bf08fa020c51e83c30f863d543f98a270bca28a47a888e8810700b44ce8337147209d465c402d93723d7c4e98a39090a121c23e802d0f0e1e143bd87c9147a020c1c1845d144e12c45148d1d07660de41bb8131048a38dc1c98a3112fe09ac7bc88e9872a2c42258c08314723d7c7b889d288bb12f425f8f5c810728e401687c9147a1e4c51a878313723d7c4e98485015a121c25d84bf08fa24746a3839506720e4c588897f1ea228a46a5845d030239a4103808306a6087c51686fb0cb610243f385930ba2147c5114083946a27ac47484b101d603f407c80ed14462a642e888190336020c6a64e698f9228f43c98a351372352c1c9897f08fa1214243839516220ce46a3877b0f0e1e0c4f588e9097a12c426088a51ef20074122867f1462346c12583b306fe045c6c18e69103209e47438a9888bb28a451a87c9147a24743da877b0f0a1e0c25e84bf0982035c67a8a271b721c3c51886751ef603ac07e8a230ba214bc299845d0ae53dee4f588e909623dec1a94f79890e02bc15b8a350d2212140568181114a023c7bc821f007609fc0cd82fd0fba2a7a7bcc2d50df628b2016c02d0f5628f47be8f7912393df63d58a3d0f5e28c43d88a2713723d7c4e983831c6d3dc62428487097612fc23e8f511f022c4271bca350e1e1f0c68d8db9076628a4094c20107dd00b64dc83551ebe274c51c8275090a121c25d84bf08fa3aa451e87930f863df448e83831f062c447a881f31452352c7c2839301d625fc0168a271a3a0ecc1f58129144617443f282cb0339))))) (q (q (q (ReplayFast.packedGroup 6 0x90c3ca8dad1ce30e5c4e14dad8486052c63086910f2e1e546d680eb01f239c42828eaf9d5e2a12738c14b0eca284c2b98061099a2ab42278435081221c429a886b1ce136b61cb89b5048f091c6d68aac98c31e5c6308805872e26f2121c243100a298a768c7231639201652b8adf100a3b4276bc39513213b464a380f5181a285a402c795100a297a4bbc0170032003c46448059d5214142ad8b25022e2b7c754897703aa251a121c205005a20141218eb3929a2f7e1ca89c684871e643cb8795005a1e44759824317bd3ace7598a591496268c31e850507aa2c743c788030e520d2c1a485ff001e23aa5efcbdf00593ace2e68c658df22c9a5efc7990f2a1f8c2e685bb17be25240ea8c6497bf2f7c07a8c0d16d52f7e588893107171ca458e42438f2e1e540a5824314b2292c28284bf0b760e2a121c7970f2a1e441218a4f129214142ad84bf01ea07542c98c828487106c3b5863d17921a6410f8b7b06a61b9c37c80eb01ea090c58848058f321e5c3ca814b0f22060c56f8a5b135629a452983d50c7a3184282878f143a08641a5834914da23942668425022214cc2c9829b0e52201440442058f2629241028a7917bd3abe03086950f2e1e543b284cd048e2ab42278435081221c44358dad01d603e42998e718826164c24c87da9b5b341460481cd140908163c9820517bf2e1453842058f261e5c52a8a5d0e5630643c88205143e01847b38b5b95be253a478c5d11aad081628282050ab610dc3c78db517be0d242dd896111791176320878e84333ab431e87230d2e1e3c33b8b1d04310d1e21086fd0cb904b619a84e9192d00b65c1812d005a35643c989af03b30e546c98934805b0e8c096860d11e207643cb8795005a1e441a3845d0bf22d6c5318a610f921ffc3918a5e96b71e543cb845d0b622d6c5348a1d0e461a540308e710fa23c447524b5b8f9222be37687e08b630e444e2445d997a29321a3c02d025a183447881d90f321e5c3ca83470bf2157c22e85b1135629a4536869d086e2d643918b5b174516c6096855f005a17e43ca87910f921ffc2d884e50e4618a42e583a1129116c6096860d11e20764530445d8b6229a422e8a6c8b63157c2fc87c916ca16c4443c6a3150516c621f8a67135236b41b88b58868f1e5c3ca879114a6336c5278a510f921a7439184e51b422eec3ff8b810bea1bcc00b800f1199076607e851102961da4187869107420e8c1cf81d9173a2fe46b18593068e30240e48004868f0d1c4358c75110e224445784d50b621d2423c86de9d531e5c5264cbd8872293c6458a5091e30e8c1d0802d11e2298c1c8894718a226ea478c3a10f26074c3e4839f197a2b7c4784ea58e461a5c6458759085a130c2264b818e461a743ac412d825a27640eec391137d04b6096802d0ed207744ea895701fa2e0462189e097031f244ed80fd0ed21dac1a98b9d044e164c6ab897483bb2e040e9812d005a077466a4e958f2a297a66ac3911381117621b8c8a83bb1f243ca876907420e7c1c889c31d2a07742c98b9d137507760ee845d1aae1f944bd8cd505553a563e487970c7a1a6474a80ad147e250421b85d30b7e27e44804e95815a1172746c41d0a6904b60968de783a6356664289e098c3141420d86990ab610dc23684671e723bea50ac019114d074e1d18d96825b2e0c01687c9025a1e544ee83a115be2522096c02d025a27641d08c51128904b6016812d03a6276c3e4879103ba285439187ff0bbe3adc30b4a15942e3a9453083511bcd074e0a587990f2e1f243c8863d18c2276450a89a314960184282878f06920d2c475842503a63b5c4a24c618c7a052c3cc87970f921e4463089d7132614143c78349069626bc46d8425072a3b5c49a4c618c7a1e5c3e487911ab214143c78c611d171a5c5414c6182961e6471e8e8b143626a47528349069603ac07a801b129610946304e8b83ba0c3c1d0839f191e164c2e88c1d1275323e3f28d570da2323c4bd4e3d8d2a1a4450d4d598872284c6458a51061e34041a88ea4825b04b43ca8d5913ba296452f81dd0ab614143c8841b097e38f42984d59805a04b42ad850502961e4421b8b251586045c2ff838b13b6295c0ee897696b70dc433c497782aa03ac07a8b5b128d0e2e21b855b0a0a106c25f86990a6217342e889f9167904b63ca8797149e275c52686990c7a2dec1cf8378805b052c1c5879313c625bc016860d18ba1e4c53c83a11b0e3562016c7930f2e29543cc879513c630640a5879114ba07744bb8e8b143e15d434a80611d4a056407580f501da253c62e81170a221f546308409089e112c262842d086a00b443888790bbe223c41f86170b6604b42bb819f0c113a2e3c9879714aa1cac2ad8a4914ca3a1e34c8e818c7a02b24bbc79313c629740ee879714aa25dc50f80611d4a313407580f51492253c5ad8c5c92ef1e4c4f18a5d03ba1e5c52a872b18321e4421b8aab022e3a044bb8a489d031e4c3cb8a550e5610dc60c87910a0a2b0c5ef857f14e62992734c04d00a2154a72eca2710062004302872701612e7e5cf8b1c9c6f013402783749bf71e4c3d98a489bd729e456f4d8794ba172c4a74d5f943a2bf44bd4d4d83560562697c63d046e196268cc24519cf0ecc1ba4a958bfe2a52664c20f04dd32f65238981194b1f2457e4c9d8b9a33ba632ca191292) (ReplayFast.packedGroup 6 0xe041ba804d02822c2c1f64d1f8f16099433d8ec10485321633e89f3005a052c3c88cdb04ca0f541c0837706ea1e1c1a581450386200a3fcc39714a519f668f8c850746347a038c2650a0a156c6da84370d4219f4734854d0cf627e42ff87f90f1619146b78071001d114e29784530a65347e68f802d13e627843c8879513ba1e644c9879713ae14143e489db1b5b1a6c31e8bc5191a1e3a6cac5cd0f65347e3ca8391138627cc62f879907221414016879113820e4434d863d03a62f143e4878f1322323613282431bc13196288828f0535317e3cb8c03872226f25fecee50cb12e861cb8a7093e71e4c4838c19005a22044e48395157e253a440c79317fa278a431c50d0f1d090e1a58e96815b32644b6402d815a32640164205886a1122016c0ad005a1e4c4b7879912a61e544b4896d07161e5c4b2879107aa1f2440185ff1e6e34fa056c02d07c21e44056820510c6090c44087950f32062c4f983d519b6269c4cf85f90b6a23ae47587cf0e521ffa4f9c3e103161e4474f8ea90bf22d943e784bf11d717042ac8ba1001e005c2018ac2910300b4121886311020f543cc89a49103052c3c9802d015a218c12187950f32220475485f9100e2d943c38a5f134a1cb45408c5e91031e4474f814b1d5217e45b285050ab2201c3e78c791cd227cc0fd8b3d0f0a17e42ac887d11d61cb44ce438b8f9e0e2a431c205015a00b41f082430f32218c3e787d111021fec1ea83d907ae336c4698d230162267443e84e1133e062c31748818486218c3e887cf0f0a0814056802d07c2052c4408c03031631944dd89010b920e544a04c658b8217142ac8ee5185b2cf42984c03805a02b412188810bf2201c43187d10f9e1e1c3cc8795040a1e4c0a58c031ce21cb46328a81180617e4403872d18bd300e2ac8ee51c3d22066d6820490c71e6401680ad048608141f0814b0f22300c0c5888116ca0f5443148818f2e22042e08a3e98071e6401680ad048608140a58c030a2230b41ea83d718cb234c62fc99d069d30b6102802d015a090c60183ad0a221e5c0a58b65128607ec1a74c038f32052c3c88c0307aa336c431c99f0a0a218a601cb651b5923ae2a6862909b210ea431c5590bf22c047348b6507aa0f641eb8143133a039463c8dc7139a1704582484181160672121c863040b02b4016820504862104531487d8ab230b2420c7990f923aa45b283d51349124e2af8630848700b405682050f262992102c7910f2a1e5c3cc820504861e1c3e487cf0fa226ac5348a53120a271c62a83d50bf2201c396899d092636542e48c6089271384250849d01622cdc0a0866f06fd090e3cc879709261e643ca8791048621f444085f916ca1ffc1ea83d9134e18f43948d230b6e142c420859101ce05fa440c7970f2a1e4466d8a4f07aa2c7474f8729048d21f62e38c64892726ac4408a52848f003c00b80191199090e2e587e2840b1e4c5388d93129e29e41d48afd131d04b62e185050ab21e3c2498e1e815b1da409680ad040a391c43e4205840a02b46018795048e297c1238a63048e090c1024247840a1e643cb8795005a1e441238a591496268c52d83d50f922c7440187290bfe3cdc3d9c017001e00644754247840a02b409682470f66300e3e48eb28f671ecc4a68bb5983e28724a8c5931739091e09680ad048e1e543b48d1f1291091e743812c840b02b409687930ed2297468f894e815b04b405680fd191a1da462140ad840a02b462f80ad1d2a02b453180ad040a090e016812d01fa1e643cb87690ed61e4452689a507aa2c7440187290bfe0d4c5ce89510b261f9c37f8bb5002e003c45f40ad840a04b428887990f2e1e54016814b04861e0c3e487cf0fa2296c4d58a6914a631546018a1d0f2a29a407e8797015a091c34b8a6c980724146014243825a090c52d87b38fc6164c3d94243840a04b407e87990f2e1e540168ea504863bc44d58a1d1da2091c5364ef195fa2b743f18f370dce16fc00b800f0032337c45488a71d5f089c6f84ea58f2a29a457e87e31312164c113873c8487081409685110f321e5c016814b0ed218f434c82431356294c4828bd904da2a945ce8dfb8b260012121cafd15ba1f8c79b86e70b7e123c00b800f003208f42008658840b1e4c538812d0f2629e428887e30b2637ea096c205025a1f241218a1898072f6469a826d18062a941a7424384863374102812d0f92090c7594c61872a2532121c243179e31826d6c797100931861218205025a317e3e48a628487081409687c90f2a090c23dce7114d1090e102812d0f9e1f443e487850f06090c64687990296318467c87cf0fa23b943c287831d5e317c1cb89c5136a11ec0308ea498bf1a0471e86590ca61c8c37786f11b422f1e007823c84873b940c189c718aa0a6c2998111021223945f78bc6825b0814096802d0f2a290c3cc899f0f2e28fc3c882431433291c25fc3971375090e1ea8b1d10063cdc39485ff1201086678b89a8825b090c5e7824319ba090c6468243040a1e643cb8795005a052c3c88dad0432269c5278a6707aa2c7440187210bfe04b450c84bf01d63b9462f85cf12ed3b9621284211dbf123c65ec0170032100225fc76b06a6302411381c915522622096c3d5100617fc282855b097e1a8c734812d1cb908663cb8795005a052c3c88c61197a141410c8c6a9b5b)) (q (ReplayFast.packedGroup 6 0x38dc5cf404f805a013c62f81710ac2218a0b8c1cf1ab2073c4ed81cf18be013c01689130ac6273c2ae89d513b204b431e87c90d2a1e644c987690eca1dac3c889f9099a25bc3f285930a36146460e861301d6061420481c90bbe24d432d86c50b7e174c677872913de20241548211135e0ecc159838f058605c20e9ca050891073e6f38cd518be013c2a385630aba0e7c3c887930f3204b475287950ed23a544ad8c6303ba074c1878c8f039e164c1a8851a83a70aac3f041cf87220e7c1878c8f1aee09fc1428593008e391c4da82891596017c60e86b11b5e073c6b9404f8f26013c0e981d880a317e4778872900a107664d781d91bcd074e0e98de68d8b1cb41ed880880a317e4580854f0a1601444dc8f0d0b8e003c51641d3809e04b43e487910722074c2fc87ff0e520e441d08b49198e2efa0e9c7971379013e02789db19aa013e0e98c5f120e276409686c50f32264c02789cf1d4a379c3cc89930272231c4fcce8b13bd231e34a8769099a25bc3f285930a36307430980eb0392177c0b3854f00a6231a4b7c6d10df636343a449078f32241c74a406b819a1d72027c139086e2e646da869917b22d644fc850b009e09b41358605080a02c4035800e92b709d471e8cad1915241e36281d318be04b47528de7073e0e8c09c812d03ba241c4ad84850fc1256e1c8839f0ed20c3c3488c8f0b26146c0758351050a014c0b389b503923072483c43717321a644fc850b15fa3cdc66f48819806275a0e9c6c5025a1e643cb879103a6275c4c987fb13a9074e4408c6303a61b12478c6ed1e791fee2828ba70c7a04e46f9855104861e3c3e787fb16de38c47a841d383a62d745aa4881825a1e5c51f8ea507460e841cf8a53128623c44c1486396e2244a362c02d1226151e0168b70825b30643c9802d1256241c3cb8a55027204b444084bd87063d041368b0e825b1e4c016892b0f2e295460c8139120e1e444408383025a25bc132837d1ee2306c1bd8a29069201cc78386c5117904b63c98a650f2600b4495879714aa30643c8888107062724096855d1492158c50f8561072e29c431e8547097a29ba2a3ca790a8d12f634a879314ba00b4495879714aa306409c8791099a3d341c98409131e2e8453c86fb0cb608cc11d88bd0696218a096cc190f2600b4495888107061e5c52a8139120e05b4096896f1ee201cc514412d8f26299460c8793005a24ac3cb8a55110204e41c18e9b02d22aac5e0827512b629240b683e1120e1e447af807f019a12f4537812d1766062c53844bd8f2600b44958c1907061e5c52a813902da014c48384bd146a263a5e0c38307a62f0464844bd8d2212f24adc7930f2e295460c81390f2237cc083824312b60dea555c793005a24ac3cb8a55183204e43c8838313922aac121837b12b604145fa45478c7a1a5c7bc834904d61e3c2a3867a825b18f4483812d162a29e47bc8b2b001a109a4f9c38504ca27cc7ba4f798c7a241c3768b1514f2308401f88bd1b86218a7bacde104860dea7b8c38504ca0dd25d3c425174d0df6132837c830302240c040718fa201c25b7c5310a5e2dbc7724f6f8c0a02c27b3c26506fa0a927afc63d0d322f64623807505ee02c27aec4251eab08ec32d4f51820e100a7a6c769089e147402980eb02c93d060fe81eb016139ae34f8e6a9e7b18f434b8b15188e1d643ad8b2b01a613ba59ac23716693cee2ae8b5c9e73005c4624f3582d205bc09b807301613c5e0078017003222fa003c71d000e22e272ec72d113d322e3e487230d2e1bb472e87591703034c3ad445199161bb458a843908a22e0277dc6fb0cb53b16135867a944f3b1451389ac9cd327347724d938bbe201a5e8c07501612b2e1878e0293e701b41c2826506ea0dec68f8e45019e05924d1c69b17a11b1601d829c825b170c0968e1f0f961f3477240718bfe200a016c791005a01c473487950f3227cc3628a4f134e17e41ea8381100609743c389a315951b16734807113e61e64016879302961e4477d85f90d8a3c642fc86c51322364c1ca89309df71e4477d8cda906f0e041328c1b106e24fa565cec3159626741978cc29df709941ea83810d8a0dd41bb85fd1d8d1b1613283d507021b144014ef18f921ffa44fc67f113e19da760c68f08913a063ca89dc96470e5c5914d979b2e2782723cb551d0101c6016879113e61e543cc8e6900e2269c1ea838104ba268c23d8a4b8f922e7a4d1c01100122322038ce690f321e5c4f9802d02961e440388a4b134609941ea838106ea306c0268837127e295a038ce690f3201c44f9802d0ed21e44760899f1de2391c4d54ef18f321e4401689f31cd23b043e48b6996d22bf44d24ec184ca0f541c0837506ee01343c38b9e9d5320145294e698f2a39a44eec9dd0722270a752c7c91bcd3a5e1c88af09d2b0e444c84e878b7e174c6914e6980e239a46724e81935e0e5449a4e69805a3a0473489da9d030e444e0802d1cd31a6c7404c5f8f2e317c4eb4ce593aa318e1c889ba8cfb045c672407193e619f4038879508f600b43cc8795134e0e041ea87c915be318c4a483a913113216373865a949f1e543cb8a4e80e31e64642867d13e639a467c802d02961e4413280710702306c49f8bce9cd31e644f98e6913561f2456f893107521f8c3f089710dd63cd2734c02d13e619f4642826507aa) (ReplayFast.packedGroup 6 0xdf23c0c7811a3d204e2b1881298b300b462c4f3189023cc2753c34b1d4d3bfe3d08efe851301241444e138ad2384a5aec07716b93cce3e487e285871e041614d2f8d3634ba26ec69709b93c462df8f3297df19045f74bb1805a2ec274dc7b11d35310e2e18c42809f1ebc02744bb8a2212ea37bc6f50ded0bbe3768f10842f0bbc10b4b358c7a2cd27b7c69112153db634882829ed71d143a3849509a90136026814101613d961a083609ebf10247af4d618f7e1f043b78d609ebf164c4054d2d9a5a05627a8c7b117b53d3637c8cde942b005c0078a149ae31f2c3e68b108e1b35c43864f3d80c20a0a79cc8a10bdd3cbe595842a9d4f04ec0bc80e8863f1aa418f8ea701613c5626388109e1b01cc0b74f0984e20dd2783c3fb07fe199a77fc4f9090d385e3f68e16984b1ebc6124d4193fa35043f84ed987c2235a768c0290a3d3b1601c84269d4b011478a48c78476231a74fc6f10ec53a6e286813f0aa12f0e030869505092abe55784ad17860bcc54f4d619ac230fa65dccbb0a313a5607e8d391e5e3daa334c2e30cd13a2e37f8cee9aeb169461b40678a3e186c0ad80b91aea111c26b8067111320944444e2f8df638ba743ce6f02b13a061228053054101c66898071162939b62d084c90c3538a62e985bf039d386631f86549bbf008407e805b00c2088c4264dd78df61f9a6e3c3fd07f227c45fc89149b6b043c57a4daf80be2a6a6cac70f1c5135ee117825f0541321631f8c849ae726a44d08ed51331346610482589783276c5e08e469a1f12e425b87f4968f2d1c678c39f16cd2d1e5a3897499ab08e466a4cdb846e3baa66ac23111b9331e346842f1cd932b62f28e7e994f377c3f94b3f940e1edc59f4c9d99be34cc4c348bb99da1c6c65388bb099620ca648c5bb1dc92e663878b98991f13e427e812a991b03c46784a4f8dc6240246bca4f11ad2f46128868b0cda2adc2168e1891af235c49a8bd11bcd322e16d82df16a737141af48d78742235c5a94c798506318e6c0806498bf1e0476c4c438b76365260cc0ff186e146c27e8f1298070114023835c97db0f0c4d74bd193b62d9c4ba8bc18df62bf43e687cb1db633ba452c8a50865235e6f38cd507222d2457e86fb0f96235a5d9c67b0cea083c6db49f5817627d25d3c707048a19e25cfc7790fd619a2214c429007e14c25ccc6690eda34f25b7cf6d0a812be657c810f08052ca613287af0d362dcc5944b6980f2106c353846c96bb1aa458049078d1210bc4834b599daa229a483cf65120d2c3e27b853e960313a42374acb986605b2555c5bb19392a060d5854094bb39bc1414a4f8306391a516c41b0d46119a4fcc6a31e1127d605f861893df0a3c4a049d98bc635ea4eac50101b2150a4dcc5931cfd268e76a801a91ef002403688f7062e08d44cec261053925be3e187f092b71c044288256920f14fc3b787730fe6346433548f780da042c0f8816503ca02c2475c42f0895234e20288f683e301cc0f88164918f1bc418d82d6912b0bbc77f487d9cde0a1243bc3fb07fa27d42f2853e906f36e433187788ff710bc49d47d7808a01242a2404b80962f423c8c5e5076d1d962d28caa8e57075c76746c5912a22ec2d984790e35151e43b885487bb17947104289896a343a038c4a500e104b6304855680e32c543768427007e3082027c6451d8900b60278a4f0f2a1e644d3802d124a04e4395879100e20f541c18f0f1c6e1e1c0968b1307b904b63ca804f0f32269c0168925149e04e403887910e560f54787838306921e1c1ba8dd704e104a61cb8a6880e33a04027c799009e01c478c404f851201c4096802d009e099409483d507020dd409c81dc809f01c402780ac851301c43cb8ea880e31e640388791025a336c016890f009e254c46987c90512264c5f683871e820f741ec8b0b07e90f765ea838b9ede200a144c0710f32013c4a989a50c7a1a6c59a839f12e101c6096807102e204a6038879118be04e40948289070a099460d837b06920b0c4ed8265070a04b41ed83dd073e0e444b98a7f15fe2bc2161c78b04ca268c6464289809e2e0a094c07118be04e40278f71170501c6096804f0f2e00b43c889211216151c48983d5070238dc41b8922809f04a4038804f025a0a241f08799005a1e4466d890f135617e42b0820118f2062c4cf8dc711d504a6027812d07aa00b43c98797051201c43c88e9f05860e0c09442c387160f541f08275124224a40e785f916ca201c3c3872d1502267443e891f03160d3a144c0710f320a243eb89aa851304b402783d5051201c43cb87911d5204e4787878705121e5c0278071025a0f541c18e371d521e4409c8f0f0f1a2e6425e86c514320fac17e8375048a1da47688e3d058609fc1a88a571886298a362c1390aba37cc74d82428587013c0968ed105121e5c03883d5070638dc754879102723c3c3c68b991c7a12f41f582fd06ea09143c587690586286413f8283043e089c1a8851d0812196c32c86d10cde20243028a3113161d24223897a858715743fd428980e200b40eecc95125100f601e865880e304b402787c90f3201c40b88b6883b32bf43f087e30dce25c474383a9126105c61ea83831c6e292a038c171025a013c3e48799005a1e4448783d5071601c479b81cf801e006479c4171825a013c3e48797005a336c49083d50706))) (q (q (ReplayFast.packedGroup 6 0x178c0bb8ced1086211430d8f13105e3f547ba48c98c7e297a365cfe91e9205c66528a5e825f25244e183931312321449289dd03e623fc09789a7070628d2097c1290e2e3fa45338c85124a27744a485bf12ee1744521802d13860e4c4c48171197225a40f983e10b2628bc47f88fd17d62b740cf812f0d96379452f46cb9fd2299c34886eb0252164c6468a2f13fe0b5416b82b10d960bf4464801d1aca09fc1428a9b09a602d430d4d6586a2297c6b2851e825f05e40974add91fe3c220b8cc85124a252465c896903e60f8409485931fd2299c0168a2f11fe23f40c6808f02e2232456e89a717d604bc784ca3107e104be0cf812f038e177c30b861309a6176a56eccb907063ddc09883191e1105c6375864705621b3c56e89a702e23ddc18c873495bb1c1c375802d1b362b745354fed816a113238bcff30e2d3216094859308f63fbc7f68a430e7a147c10f84091fd625242df85d312ee321452f4fed825211ec2e88fec9fe7174c7f64ff189a60c443a44fef81ea03f452185d1129104a60948a5e9df713342cc8cad0bca16a430c872b0396392c7da87469cfb08dc77d41619e8205845894b698ad22da26ebcd331e22355c7728e7c8253270c1c989891bae04a2794c079070e0a9a651c5631945330e3f187e70e2e270c37f839313110e2e3d48a230715204e1c0833119861eac5ea8f411e52204a7f4cfe914bd3aee0368eba9fd339c45348fe91fdb25247f5c39513853fa63768edb0e2e1f827f3c5050aba14ba3abc32b0ead334637687e6999f1a8c5bd4ae78f76165c3ed4555861215520d4c3c903512a963e18ae68eaf0fc455287270eb61d7c40385df09861d5c6678618987f171c2db87171dce25da507c4e50aca28b2445c6d11755153e56b854e8927124c5078cd08e2f1f343e58976888f16943cc80f702b6055457b8d39187e185c61784470172047c0118491082221a44458829101a17c41e487169fcb1ea44004c2f8b4a30ba7f1c3f507de0f4c58545af8b5e308a7f0c68116422af27efc6e10dde003a7eec4cf0c253f6e5d7887a985b16d46164fd183b6016c30d80bf0509331e34a879704a210bc6638fb118fa19b42f387750c7218dc3b3836305ce04947e84bfb8d6a1de2151c0790d420a8a57cc63d17f505ae03c855d070a1ec409c8df3163e2be40b54fd980c23132615c58b185512a601c84a908553f5e34f878118493f561818311105d3f4e28681330aa53f466298ae3105613143808059089904ae1b1835f035604aa6e5c15d01be372a65ec78d1f25107620e841519793f3e6da86a716d22f14118840298c33374630423f847e083c44f4fcd925e0e544b94e8b9d1625d27e5c48f0032003c00b8401080a14b268cc2791a312dbe3ce8b6e9f931c44127866c9f8f017c7e2c3110505398e1e18ca69b371f0c6cd47bd8f7a1de202ec05d1cc51f1607a87c49d171bac7454e59824613e42a188ed06c630c41248251049a06bc144843300b639644384a0b81f6282a79ec68d1e793f0e188830315c53f0627487609ed318f45e48a73178a08c47b44fbf8bca15127c3c7091f0d3ef607b87c49c2f385c2a24fbb8dfa1ba400b4fb98ab2387a452c4f9076e14fc09288a49f6f150429f812705113ed63f787f505ba386a74fc6a51d3d39761318e5c9b3b0ed46ce4fb3835a2ec2580c6a316013ec63cb842f0d1219aa6a6c1a31a993ebe37787629f5b01740604fab8246294a7d4c78d0a0e3e4a70cc6e91c313e9e3c388089f133b947c44c35986a38b27d2c78b0c7e3e4a7d1c4ab0e093e8608b8bb09deb0fec1fc89e51dea27fa7cfc22b15212fc62748bf088af155c22b843a9f3b0cdc19c899090af215c45486e314c12ef63518bbc9f3701dc235449389ca17e42494f998dde1a8c3ac4b2b96561be459b4f978d920bcc3984f93891e3e4a7cac4fb0a353e4e00b8d6e9f2325342e48a5a9f1f12dc7c74d89834636227c7c4b51c4228927c6c7971c413b7e3d5825c881f03ec2074ec59a9e1edc51b4eb589523b12705ce0b0ca938461af836104aa094c61e446d8bca384203dc9610a5a105476f403186863ad430c402f883611b423380cd00f600c40178dc09ef31e143e587cd1ef13e2e19f8c309f131bbc3294f878c6e199a342c6850d0e25726a0c79f1a8137166e2852e9f0b0124021844c994f1f0c6538b869b8b14b44b0810908012e9e27f854086bb048c6e28ba706b93c7631f8f1c9b6b106c3538b211b6a3702746c10f1d193e0e38786850ccd3e0631e86971842194c0278f7d807e10027bdc5071dca14d4087840517de00627bccee50a5936be02c8dae9eeb02d41424d7d93621f0c6be4dc58f3e37146184d6f801e00646b74f67809611a2231c9c31382118c4da4f4384122a42776c1a1102a1dc41b0440f881e147a0d4c713049a2d4a0d3c1a9034e2e241b04b358d362cd25edc2650f5e0e143c1878717b6227a0b9c4f902e52f463d18bd09c6f04047a140518f5a0142513c7af1c6d27ce3d789f290271eac51347698d42204a0b9c76902e5377e0218dde9833304460c4d618f6e358245dc4b91175331e3d08cc680a315840284e3787023d9a51cce371471338e1e48ce297331e6c5cc4d958f3636526d6c7af1b5927ce34d89f29a3f1e84776434f84ea0d3a463c009118d0f763ce83dc944f0e14513437d8f5e) (ReplayFast.packedGroup 6 0x283c2b28ba9087a14146058c4b18593ab6016868b1d5712d425c86669ca335b459985a71ca137fe2678fac97e7362475548118fe21fbc1e4881097730f0c5dc4af5883615a457a4325864a0c5c05849bf9a4a09845f98b12907737fc41d438b9d5a0e2a3d9c9bf072e1eca79ac34b1ec53c463518b209e1b1534403843b0e453c26383867e9deb097c1514be38d4e2f8a3dec33f0f793ba60fe8f0c9a5f0ba46644c818d4201e45134bd984ca0e041988c8114522f625b4c41b00f234bc5b48231047210f458c85051b83041c2984c6d870e31b2290c41b1b8214842994ed38c7a1e3a718ce3103d6274a74ec4371fa511463e484509d0f1bb44e14e838e461ffa621c6e70d3628ba03dcc4300f539c63e586430e3e1b3a735c69f06621b8c38f875a935b28a44d64d418ad23502731cd2502d931ce1e4871318e62c5a478c6450f5e0d243c7416b82d610ec6f944518e4623c42284e5d9b6630da726c1431c8307040da83f09c63295c1f683d11a4937fe5ec80731451296e51483f290270f544094a5787060fbc1fa833514511ece52d89bf0f66295a549c339020203fc078885915260e3a6f2c3091eb10b0616082bb0e89378609a83749b8b1c3c341842f1c8230826cdc02d1b3526161c28b72928b04d40584181814206023d9c393072a26144a286fb15fa3b6c78887cb0f65370e1978c9a9b6b0a0415d82829b5b15a43574da58f5e0dfa6d0c5050f5a1e3a6bdc5cd0b7630e2004c0091b4935e60048fe282ef00240bb4171801205c20b0c00902c10e2e004838a90270024409475780121d5a249c009092504a60048128883b002420e4d6f8012398a6b2c0091ef935060048fce93d700244f54d35801235ba698c0091b89329e0048ca69a5f00246da4d2780123dea18fc009063d2eb60048bac91a700244694a4b8012292a1bec00906f934960048f4099ff002479a44bd801212f2513c009144d27ce00489f2961700245854abf80122afa673c0091b85330e0048de492ef00244bb4a35801228d2518c009146110060048400880f002420344898012122258cc0091631122e004848a880b0024202447f801211fa4f3c00913cd110e00484429453002451440cf8012033a511c009144526b600489ac8637002418d49d38012274a4c6c00913192bd60048af4816300240584cb9875a29b2651c2e904dd32162e18fb8988f10c46bc4c3f84be19e2619c5d115be33fc3f34831808a20c210cc219126130562f488150c2d04b63d88c15027215840964c258d5213a47cd4c21885e1a243878d1f022e339c6ca465f8e4e0f5c40342ed8cbe0bb2609c65f1fc12f8632f8f9682533da40944bdb9cba04a211fc23f02512be657c812885470a8c0944bd99fae04a25ebc65f1a49115e32f84569793197c77a4b2b965604a25dccd4102512ece5dc812886bb0d740944bad9f0204a25d1ced302512e6e5ed812896e730940944b379dd204a259acb3502512ca66bd812880e301c40944b25965204a258acbb302510df61be812895b32b6409442c3858604a2478c8f102511e063c0812880a301440944add9cd604a2563cf71025112f625e8128957b36b4094445188a204a253fcd2f0251013e02781288ed31da40944a27944e04a24f9c9f30251227e44f8128912b197c44a497f92fe04a248ec91d0251137626e8128927f24fc09442e185c204a2535cde1025129a674e812894cf2dcc0944a5f8cbe37fa52cce4d0251290e6238128947b2e8c0944a2f966e04a24ffce310251277674181289387308409449a7962a04a24c4cd27025125de51e812892d334d40944949958e04a2232c465025124966d081288af715ec09449058cbe2af230fc61f0251195e32b812891ff2eb409448fd979204a247dcbd7025123d65f0812891c32f6409448c991ea04a2456cb25025109a6134812884db09b4094426384c604a2339c6730251097e12f812884d709ac0944437886e04a2392c725025119be33781288e5b1cb409447298e5204a238fc71f02511916322812884cb099409447a78f4e04a23d6c7ad02511a7e34f81288d371a6c09446a18d4204a2356c65f0d591ebe3d781288d331a64094469d8d3a04a2422c65f11c109c632f82708e63197c39842738cbe09ca33fc67f025119e633c81288cef19dc094467b8cf604a233ac67502511cbe32f872e8e471c8c09447358cbe1cd2321c643025118f631e8128887b197c21e47378cbe1cda355c65f0d5510ee32f843a907720ec09446978d2e04a2357c65f0d5d1c5e37087588d970cc435287628a8f0fc41f783230711128e25184f08a5709fc05b8280891f01845cd40a78866151c12c409f83b63a1a009c8ed0246304a008c11f1a61002604f80a7002600240088393072a22b446088fb0df63c443f08edb0f96123a054c59308f9029e04f83971209027e053809f015229fa23dc019056d0aa61cb8af081c3038461541299ce229a452f812914b230fc661417780f204e46518b131e8105c61c183eb05fa28c409a816518660dd2097c5250a5605ba094c47b02523fcc7f589dd190a24940948717129207cc2df897713860e4c4c4812f02e20e1c19183f482e3252409485d114863fa453383b30dd6270c2c98c8d0d6228bc4ff88fd12d21a4436588c90d9e0aa40bb817114d505de19c802d0f86352c6a387f3071e)) (q (ReplayFast.packedGroup 6 0x52c59e8e0f16fd2cf63e587cd1dca1e142e18533167a1be43f349ef851e060c4f787cb0f9a3b943c286f90fba005c00c800f1ef214cc453856902250a3e3e587cd051e27bc37c8de30df60e4c64e4b69872625ea4f7c51113dd2d963e687cb0df2378c37d839319bd2cbe3e587cd1dca2cbc5a5c7cd0f961e0c32986590df21bec598c019178d2cbe3e58b2f165b2cb46ed4b2f8f9a1f2c3f386f90dda24045e98dad1ef127be3e687cb0fce27bc4808b91165b0e5414749ef965a174c4f74b2d8b9a295e1ca89ba944b289452b48e98f9a1f2c4748b9086b31dd41ac866a8bbb1dd41ac8fb08b0f161c2ee458d8b1a163c3c74b038ba6379a519c33107d928ae38883010e8d28362f880511136226443988a308623e1a4d9c561136525f627382030c61257e21b855f08cd01460288c2c91af1a6431e8b7a892718b4068862880a3124c02844b38b8e1f9a1cfc4e50ec501461cf8051141901ee03d85c30fc50e7e1cf8a330966342458144b98c5218cc0dc8203096f02c44e987250ec112d62b582010c6512ce34e8593198a171c27285b7096e235a1cfc39f12be00b425c84b30d2212d43a3830912fa2bf451548118f3e2042223c1d5088d22963d288a4960f1e8c7084aed8f3e329a483c79b120d2a963cd8dc495171e947db400987c200224f5c3e113d528f60d18eec891f1a3424741a98f3e06a24adc04712b528ee2408f88834f1e7c0d349bf870e26fa41dc387107528de2b48b68944b0e0c71844878f42121a510c5d11bad04a634d8128941f1a1c7e446938d263f1a3cec79d1f7d27a63cd8f8293a31aa45a549b7870e3ba24cdc5631d3924f60fe8dc292371e7c5524177870605da464c3811af11ece26d8f9880f7159403d44558d4a1152306c5691d1915b6306856c8aeb18342ba456f8c1a15ba2ebc60d0bad175630685d48ae718342b944f58c1a13d2277c60d09dd13ce30684f289db183427646098c1a1822303c60d0c0d18c631887b28c5718ac3d9462f8c5e1eca316c62d0f6518a631487b28c6718cc3d941ff83fe1eca101c2030f6507a60f487b283db07b43d941ef83de1eca2f9c5f30f6516e62dc87b28b6f16dc3d945b58b6a1eca100c2010f6515662ac87b28ac315843d9455f8abe1eca2b5c56b0f65188e31187b28c4f189c3d944e189c21eca275c4eb0f65139e27387b289cb13943d946218c421eca2fdc5fb0f6517f62fe87b28bef17dc3d945f58bea1eca2fcc5f90f65137e26f87b28b8317043d945c98b921eca2e3c5c70f65136626c87b28b8b17143d941f583ea1eca0fcc1f90f65172e2e587b28c3b18743d945678ace1eca2e1c5c30f6507ee0fd87b28acb15943d94867895637a225bc71f177512d625b84b90f6a1f243f78a3a873f124c0288a0d1456239c1cf8d331bde235a1cfc49300a2283451588e7073e164c4338a211336235c46486e71476252410f873d123612d449e499b8b2616dc49eccc50f65239e37c896890cf18f435088fd08362f142e685bb0462310c00b8866873f27442498a2b166a0e7a46bc019002e003c43344b58926014450686a100f2289c1c3899b15da045c5c389b680f71e143e587cd00f511463d684370cf501466168493096612d4228868f089228ac31e840900a2257c73e8b0288e708dc57c445188a21ecc028895f087e124c519869f08e628ec3918a8b11ae288c76c89d091af1c8c51e8f45100d11ce01688e688a301444af802d08a2235c2398a330662343c5968d6c88e712dc259893d0da23b146a786130f6a2cba228c4b5096611cc20484511d8228ca228ca3b0c1a01444af84931456114451b8a59141d24f63478b7488e735b425b84b30c2628ec2398a21030e24f46288c2c88e728ac028895f09261a6c5838a370c7a12e425989a70ca628cc368868f0e85014621f8493096a12cc01686951aba246c226844900a60164204847314423e3c51580510f6627a45128a37160f168c6624a258d2a12dc25c84b3134e29e451987431662184a4f4c43f0d2a00b425984b51aba246c22684490812014c02c847314423e3c51580510f66124c25b84b91d8a269c6a7861314661dc428b8e0304f60d4a028c02d185a0144473cd4f0f8626da028c4930f5a28ec53c85f916ca3bc41d982f900a2045c09c8bb1133511ce016840913d211cc47384b7096a14446e48a3b144a1ecc2b38d77190a14fc2a28a370eee140408b8b070446312a583c353074603ac58389d0944b00b425b84b51bba289429f84f7096e12cc3098d6d0b26061c49e810d0a6537762ae8e1f0b2633126e4c4b7096a12cc0168ec5190a1ecc6a786131ada1dbc0c3853f127a3cec5124c85896e12d42b38c850b862894587852c9aef124c51285050f5a17e44f381170272266c5d883b31b9228cc6bb82fd061e274410083f09b9317e47864d5d8d2a3572625ce050825283e1d5897c8927124c51d8a0f160725f41c989b6941f28ac6528c2c892700b4249876d1a9d124e515802d092628cc3418eaa89273ab44af86a5005a3aac3448a0d09262a0c76244938d4a00b451d8c4b1606283c5108ed91f1e124c4e84c4b8f6633142c98ddd185b28dc1cb89b6873f0e7c4be4b4b866231b2581c6a50ad601e46e48b4b13a20cc458186511e512d2e1d183a1146e2d2c49e4a0f985a106c50785650b82387c21e4c2d8836) (q (ReplayFast.packedGroup 6 0x194c24e875899b317d45b24cd38b6e171c4804cc781662c1a662c62d093e18c2658c5c70fbd241e2f28906994f0914216867e993b28a410188c8990b10e433a4c178bf21532062c2d7059e03140db8c1686370c6c3af4c7183de080c0584a4f8de6293a446c5b3101a2232622cc451481312e2758630860f0944030848f1e7a282411482ff060e0602622c51d188629246528a189887309c4dd4c3d814613ba616c1fb07e1189e275862714b5305e17880b0873f1aa41cf4bfd8f5217e44014071811601c225bc20303de12da5adcf1d17f929ce28385b514e5263e4c78a4914f22fdc5ad498f94de29e460b898f15fa299260bc0fd044e3974603c6ed14c921d643a889c8e2f1c7c38b4b658f4e3a0a5a3cc7509e92c0e21784cd1c6a150c2a280570a02179c54c84b295571c1c33a408d816a1452045caab01162c0c0468233168d2c0e0458aab04762d1a046c08b011a26bc3e587cd0fba2d941ca893516061f9a046c08b011901460288efa9037014440d444780a2111a602c051198d2ffe0288fd4978f01447e14bbf80a23ed2547c051151d2c1e0288b06977701446d74b4b80a23582597c0511d292cb60288ea495c701446ef4ab380a2386a1e6c0510799176e02885da82e701440b9431380a20c4a558c0511a2d2a6e0288e1c9303014454d497180a233ea498c05119b124be0288ab0921b01446c243bf80a20efa28ac0510a290f1e02883c6909b014442648e980a2362a451c05115c5220e0288ab2901b0144406481780a2205a420c051114520ce0288882905f0144419482b80a220ba414c05110550276028809c9033014441444f580a2305a259c05110310ba60288cd2852f0144658428f80a231120c0c051187902363e587cd0fba2aac046839112aa08dc5a4408d84ea08f41c88e470ba62efa045caab043e0a3c53c87cd0f960a5c13a808b011a24045c88b3106722d3c5e983951ae207cc6138d23070628d2046c28f16ca2aac10f84b3011a3b6c0c08e93121203f44a0418186a60ce44dd8d75126502365b28a7901160a5c1478aab043e02347ce83531db62d2c6138b2c811b022c14b827515561dec3c38383011a04e45b284b314f2022c14b827505d217940c042e9937a0e5476d8942830329e43cd8aab0f6a1dec3c387f307660ddc22b82e907d902361c1837b1e1e0f4422b408b96ca060427a828f1556087c3e58787011626ec1ca8edb1281022e0468e5d01fa2cb448885d312ee022c597408d86720e541c9835301d603f4046892f121a174c4bb81f31081023676d890912ee028c0468329153d060627a829704ea0a3c555821f0f9a1f2c3c38901002e00640078b9116620ce4474835301d603f4462897703e6060227ac29704ea0a3c555821f14f21f343e587b509ea240400b8019001e2e445988d231aca01041fb83390f260ae41e189a71872338c54889fd170e366c48d82491a6e1c2c54944f596ca25a42598297051e2aac10f8a790f6a1dec3c189311376267c5488393072a03ac4c08941177202442e9864f0d2e067425781f709e924c62598f9d005a087c6be8bcb06a603ac07e80f101fe04044988edb165924c60168d4b07262e544988971121e174c6034b9593fa2e1c63882491729115e1078270852f115c14b49ef8016005411e492d966e099460d8438852f2d945558a790f9a1f2c3da877b0f0e1e0c00b8019172234fc6b286530d361a9414682971872330475883b306ee335222bc92d155608dc14784570a3b35244dd445796ca12cc53c8aab047208c423f87b50ef61e143c387830a3a03f422b89ef0ca52cbe0758b2d180a244222bc2370d021a6c35386a5052e2eec597845713170e4c4c544579a7a3ac42ef8d73121e04cc22b4b2f92e626d45bb89c48a3b2d945558a790f6a1dec3c38783178e1ddc19c8f9d0a3a0e0420486530d361a9414689c5165e0dda5e3cbff15552eee34d828d06f60ddc09883b31982249a496cb6512aa3b6c1ca892c96f71a3c4ae4b75899a1124227805f14092aae3c18aab16e92dde266870f1c860af43a34b758f9a1f2c3c180170032003c5c884010726196c37d8cde935b1dec3c389ac969724c407f899e965b26ec07f893295571be432d89ef894a1f9a147c28f13dd268e3e687cb0f0a00ec00785cd0a651f767a98cee851f1f2c3e68ee50f0639f414787dd0d4e25ec48ec39313691f763e587cd1dca1e0c5b28652851f1f2c3e68ee50f921dec3c287831346194c32c8bc50df21bb43ee8f4b002e14cc201828f1239044e0c1811293471f2c3e68ee50f0a1e0c34d86a51556196c37c87dd002e00640078533051f268c0898183051d2aae352869b0f961f3411c8231051a0a5c14a8b2d0296268c2e6801716963a5c5554b2d8f962cb43e587cd1dca1e14299821f01d61dec3c3828f0306044c06f837b1f3a0d4a5a5c9ef0d4a1a6c14781830f961f347728a790ef61e143c38b4b0a66268c49381131222037c758837b121d2d2e3e587b51af60fb4597c3b31981268e3e587cd1dca29e43c28f790a66159c2ae8107134623324f7c28f13de2dd45974b3d925e0e4c4994b2f8f961f347728b4b0a222cbc34b89ef03062cf45bb839513892dde3e587cd1dca2d2c3408b76967b170c59e85671ef12dde5bb805114f21f2c01683951bb626c446a8f790aba3bec4de4b758306) (ReplayFast.packedGroup 6 0x132c27b85730b2614ba104c6b90f3217947658355066e2f2c0158b3f00c60f0c0758a911222048c35e820918b11af62f285410a02027c2d4815711d2015c38046b986aa0cdc3cc8bcb0056018c1e483cb0bca14dc494812311da1f1404f8c590a821514523809d09ee1dbc42a88b91b7216a4332843f0ae61ae429780eb152234640ab46b98b260a6c65686b10e35198635c84330b6721cc27a45a98bca048c04f8545051317943bb83c907960a2428b86610cca29d2220cf8d10161104309459991da168c494453b8f32179403187770fae14dc43b802b0796291c4b1891f09961a54030812302ae056404f854106c61844280844f004e2602265c06307920f2c1de85e50f322eac30b81870c261acc2ed84c502462e9c451431d863a3492236c5e5103220bc72588a3110a21e438a84d7086618643ce81230bb508a63db806307920f2c2f2879909f2168c3bb83dd106e3e340c38288841b164c445415380c617943cc8b568057018c1e1802b12aa018c1de83c3135e018c1d983bd0786054c015820d12220e1c11442ab830e13e428c881d151508363cc82ab02a611b403183c907960ef42f2820d1ada061c26985930e921b443f342ab80c60f0c143422992aa26bc51989c4841708e45f141879aee185a015c15308da1f5403183c907960ef42f287990fae00ac3488695041623a440c809d05122a2c44788851172061a105c02b0d2a1e6429b887708da018c2f28d6d1cde082c6dc876f0f821efc2a0853f06b610cc13e887105562102105c7990bca39bc6b6802b0d2a1a04031877708da1c1c3f5849b04fa082c27f8228841714fc3bc843304161ae44168870845317947378d6d0f32018c23686810e0e126c13e82290557132c1558612845317947378d6d0f32018c23686810e0e126c13e8229017a185c155c5930555126e122835b1c1a19e2155c21f044e1a4434082ab08ee2a8468489868453140427c85e51cde35b434a87990fae14dc43b846d0faa018c114889110e610cc3ce835b1e2609f223bc63d0ca900ae3cc853710ee054c23687d500c60f241e583bd0bca00ac1068a5d0622134c1ad87470c261d241db85410d66126c27f8817112608a2106c5e50fae14dc43b820d05122a2c63e8dfd0e16392c67683430c2616a42ed420d8bca1f5c29b887700a2176c716402b805617943cc87d70a6e21dc0a9846d0faa018c1e4820d14ba39bc1ad8249076e15042a2876f0a0236e429d8871116610cc38d872b1fba3b3423b86c500522a2229dc22b0e0108a6309861903ae16ca106c5e50eee1f5c29b887707920f2c1de88e91032216c10682290a8214fc092835b031236041418701088a082c30986190ef2176c2d48ab2845312cc2808f12841b0f2c1e4881910b6207c47483bd0bca0a24545879d0a020d6c63c818984f60c541148a090e0100ae3cc85e500c61ddc3eb815308da1f541e483cb077a02144748819013a223c44288b900560d8c140827f024a06241448a8b030f388463e876f1b721c6c23b8b6f09ae061a0c4c5e50fae027445c853710ee016438081890a7e1dbc3b98db9041a1af438d41898bca1f5c29b88770a76111430986190bb616642d48ab31082356c5df402b80c60f241e585e50f321f5c042809d117214dc43b815308da1f541ad83b70a8215143b7850109fe36e4144871b08ee00aa042c5e51ada21f2015c06307920f2c1de85e517760a146b688e910322604447885b062a2dbc0428189005611040c3c613030e18625b7c5db0b66185a0a9c0630796179429b8799024621dc3bb8541013e0d8c280815301f226020a9c5e502461e642a2842d00c61ddc1b1824508da15043b78db90e0e19e434083c907961f5c04f809d10aa0a2427f853710ee0964104896b1c5a35d40a98a9092d725ac4b3869f14c125ae34d869712d511b603185e50f3211b409187770a8215141b1876f0cca36e2236c0630bca1e642368b5784a21a2c28b8a750eef1ddc1ab854094eb29d41b145178bca1dcc28b853e94eb3d6c5cf45178eda198c6dc449780c6179424b446d80c60f0c1de83b30bca11b424bcb6f0d060d6c5cc446d8bca255448889af138a0e1c19883f30392185c4e0859319a1026603c856902dd018e23685e50a6e1e64601887714ea2d5c3fa8b89024e04943b787c10f7e1c1c1af853f048a0b9421686650cf222ec34086130132206404e8a8b1566207c42a8497089e2eec031800304b102662f2879916ae1f04601853710ee1fd43df8a75024e2e241af82e50ede14fc33288bb0c2618641228707085a19e434081251e7e026473781d7089e125c40b84f5112616cc28b840d1e862a626bbc0bd0c25026604c85e50a6e21dc5ab87f51ada1dbc3e087bf0a7e22ec219861310e221cc42088b509361d2438d4d75899a39fc7258497089d35ce1418db5062929762f28d6d14b935c610083f29adb17944fa4d61861a36ea64ec381066232741f6408d82aa02340ab4add8de22b7207cc22b01f22a42623c123023e12cc0c08873188d353e06480c308d5352613b87489a67016c7e24c0794f2301c3f041f589ca07d42b5863293930e4c4e44d178766338215ec747057a1d0a687c6a7164107c6098810503e23a9c0584cfb8216041445e4ce38b861f7a592c27f048a19da4f9c9f302622c9266fc6891c1107e60fc80b0893b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x844117812f01320f5476f409982ee02640fe8d2514520bec3838a65149a2704214c7c31b7102661c28099021a025c49e8a5a825f0e14100812f0c650dce01a86a71481071621e803f007629042b4860d085226dc234849f09e500d618e828d052a01441c28373006a19840e28239007600dc3558599102604e45248a3f120e08046b8816f1452189c64d41c5863a0a3414a8051070a233c109822f04623d443558a3f1026292448382011ae228a455f84eb038a24f2330c051070a0d2c0988c1b06ea2db451f83b3149226ec48387c3193a3304522403580a210ec18e828d052a0e146f983990cca00d43058489117a0f541ba81350c471eac1ea8813070a24dc1f986070401182e028831d0462198201ac6650732014421d8df306e60c7401a88cd045e188a01ac7e90732014421d8df3063a0a3414a83850d7208042b38429171e043401a84890c161af4610801a8d7b08046b88c4b145100d6100831d052a01441c2822f04621aac6b88a2909d600d431946b980a20e14483466580a20c7411c8661944a1aaa311c9830b5f0e4c4de44298402159c0b74373863a28441cc8429114e08e41b94429863a08c41b943998262041c2cc4373863a0a541c283990efe16bc2cc842906e605841f545af821a2dac49d4399863a0a341c289b51e6a0e64453822f16d10e6618e89b5007e08d44bd83ab143a268c56f8399127516a65898e628b330e145898d2502c90a2e18e8385051601cc51483748a8b1a0c2a241c5812e12b40e245458e1e3d84660403d8efa00f22a0c0790ad605b218ec31d119114ee5ac88bc863b0c744df4521870a0fcc5c78b0a8a0310bc34484ff8f2a36a2270c37107d5132e6928385136e25140b4439b80e6296a1bdc5af06f6253c6ca894a86fb294452a8d1b13790dee2d787fa807b00f477e4299887637cc14c436d949233ec3b2894e8533041c121c8cd114e241c45e423f8afe181a096ca6d14e228745528a52821f291c08788e480a30e14132837d00a20a7447d806d00e625dc1a58349117d01461be838500a201cc14c878112ed01464f982650f5e0e1409689851ea20ecc1ea8051045e191411f8707005a0e6a028c265070a04b47a8898507aa00b43d7837b02620ecc02881fd014627cc1be883b1aca090c01d8037046a01a41b68707073729944b789c086db07f41c2816f13e60df441d82650f5e32045cd889f0c860db438184ed0c461f7c4f98a6313820e6c4c3436d8f12127c27085330ad9090e24584070e66227a096c05103fa02841c2878d06960d241b68139158e05941ea803b04861224096436d86920d2c3c5805103fa028c1be883b04ca1ebc1c2889f09960f541b6873302ca00ec24544cb80a207f41be849b870a0faa028c37d0f5e0e144bb8a290f161e341a58349158e359409a813901622f6c02883ea842b2f3c53140518272045c513868113e60df441d8c81040207cc0ae81610a62085401689fb14ca126c47789411422014451f449b8f22293210ac02d070a1ebc132837d138a126c52884cb130a25dc1bd83b307aa01cc0988a6f053a1f0c68e87f10e0e0ce444f8635042a1de420384f9007629142b389b6899727141be8265070a0d2c1a4801b00da0a7411a898a893709941c28f51058629820a4c5351dde0284066816f02ce2b047f383830291125e2ac85050f52305a0ffc6a70a4107b60ff81ed016111b62848404888307fc2738630876f091462c43158c8a097c2284289822e31620e2c48109be18bc0e2860a84fb0e5c494408584023332031c947005602140314153824a040e78984b2810b022c04285c70b6e3b9c58840858116355c59e406399ba2532015c3b7075a018c1e1809f005602140f98932810b018c1de8bec805700ac6f385e500c60ef41e583c90f320d5419b8bcb013e052c1db83ad055600ac59f85970fb20f0c1d984cb08da1ce424b89550f322a442f28441076e0cdc0158b3f013e052c10485111d960eb403183bd07960f241aa8bcb075602144748819051220d442d869502060c5400f8284810b054c3cc85e5076e3b2c38380631cde35b4042827d0d02126a24bc063076600ac04f87990bca0cdc59f814b076e0eb41de83cb07920d545e582ab0b2e132c1e187d908da087c1db806307560f0c4b9895502a6270437889c288db0fc417e89c5050e2432220c501024a15021dbc063078600ac4e342ab830e176c30b4209813e0d5419b8799179600ac03183c907960ef42f2820913c2291c3b283b7129a0d6c0f9846d055613e424b85e51f1a2cfc1d985a10b2a08a445184ff14da11044b6869514b913fe349896d09970e1c1f744978f7e356c6dc4229845210cc6dc88710f7e2102236c09f0056018c1de820913c2291c3b2894d03e60ecc24b815314da25b4220c387191108a63f587790a2e1982104c0630786082411489ba84130eb43cc85e51d960d5419b8bcb00562cfc03183c30996168c4dd409f86aa0cdc3cc8bcb00562cfc03183cb0bca1ae476583ad0e0e0824220891f0246027c2d48c590a82151429d84cb048a13fc216866504ea169c33c8e4b12d5110635c802b0bca166422082288413018c1e182091221114e2168b0f08a50a261e483cb077a179414485db18fa0d0c236420984121e642f286b91d960eb41aa8337179600ac59f80630a6e048c2d48541087e) (ReplayFast.packedGroup 6 0x20de31c824b1cf506460c881ba906b3d540dd482d946a06ea40ec92d04ca24fa3d1c2510f462b2455b86390301205e2178f050f42396c091825304aa2c0a409c4e30ec51fae19581ba8faf21cc25947bb85f20bd433b479d94a2307450946bb8a0a1aea3c0c39513811dde1c08a4b0eee2afc4a747778702292c5fb47359482298c61989468e5f0fe45a384128e571564561471b89362102362c6c50c351c0e2f18e148d8b15e430c45198b2a1462334c2e70cd11af617182568d7715646b746b98116172c6ab41f983d207e2355cb8109dd19f600d895c8ccb0e4c4aa466186162e4a324c23103f90b061608a90813f027c490451d8a3a19240dd44298e1e10a2324c5d1056a18a61c989c0841328fc104899e8c4f1f2c77342438a66090c29a46238f620972306c3931389182e3e18bb88b5b13443a445a9872606ea121c5050ae506ee1218fcd0376261a1ccc6910e1e0e622ccc6830e1e1e6466087711b2a0d8433e87f485130a24456439984a20e622a2c55f0bf22ff44be8a22882b07341e584148a77022c3f045218ad608040b7450383aa3072280c58b037e181a0ebc74903ae072c18943178e020c5a279c5050ab214ba270c56514e5132e3418ae489371aec6ad4461991a1c0471b8ed11521117653b825507721d9a22ccc631ed9105608f81a70bd206c2094c56502510e6e7d0816487332e642ef8bd0870b1d0c16f831286fb2b5c4f3437b8da2192c3248aab0e850dce2ef848686db1ee43dd84f4804b007c0128280817f1d1405f8742868b048c62c431f85fa0a0a13bc839062209dc414812b024e0d8a18ec7990d162b2218bc8e9078d004e0098c22862b16b41a242fb93a60fc215ac08b0fc50ace34a8d7e8533022c769429587de0fb40f789d285270724626409984ca1a8404c428d89321254227428b8e8a1d0c16e80bf817e0c4a12ec34908b9090e75189728483172c593422f8ab2387a109c5df0bca170c2b2821189ca18a2107c6a1062907f63208d0e83e3178c3e089d91e3e061c60a85da838b03b44c041bb81161f843f185bf0dce3d320bbc7a51b5231f43358125051d058627c85e51311057e1d5892881bb03740918502827331c41f941318ab22b6a096c1bb0b2102661c083d314522c2c63f40698df21b9c00b403f984a00fc18f405180d2026400d89af01320e143d88139163e006c1c98e4712ea014447b88da81330e441c287b102722c7c5a48b5500a223dc578406980362202028c34b070a3d44286826103e100de18b899c806b01b475f401b863a006c14983850516057c1cd401b863a01441c281c5025e006c0bb81390f623d4460d843b0b3208bc1ba8b1f0f1a155c01d856107aa1224304401b838a0e140978b0b006a0c7400d822f022e04c40348037013200ec24488cd0f22188c45e4099806e00d4034801b045e04c41c2831d02de07cc04c8239119a1d94460409980360e140b781f3006e00d4034822f0262045c0e28051063a04b44e88813048608d404c89430752260a096c01b136e0e14265831d045e04c401b8d6500d2014421e81c5025e2c2c15286ab08d213cc240848308fe08d431183d10e5e0ad417d403780d2006c028843d038a0e140978b0b054a00d4288831d001a08441098231025a1aa401b84cb136e0f4476182fb0e5e120c21584f308d100de0e28385025e2c2c152812d0d520c74118801b045e01440ae8036825b07141c2812f1616182c15240998132241c53240998f22287a034c2011191006e0e28385025e2c2c1528681006a014418e806900360d2c0988f35162616641ba8b6d0efa1dec07581050766058439a81fd0ad61aac11b864d05661b3c04c812d06f60df20fec161038a0e14034801b02620dd41d98599020a0d2c5b680350a22014424d837d172e0db20b0c1c5006a14440b04069838a00d4288806902c327442b68c9c80d30c741188161038a0e140978b0b00a200de1f583b307aa116200dc161038a0e140978b0b054a00d42888051063a006c52d8239006e11842b684eb0d55006e4668161038a0e140978b0b054a00d40288795063a006c08b8c93085e229c3538a350481006e4668051070a0dd41d983d5117a2bc468e8d1b193a006a01bc03700d107161308d25119105ae3ca854481331f7c2e385b7002d00d601a816b0132071446781310b32041452b8940838b00d4586831d070a00ec2cc8135161602c4152837117a902660b58b0d1a4a0c741c280990076166409a8b0b09c20a920b5c31d070a083c5a18b0b025f0f4c6f04099825e159c04c839900a205ac24588cd038a0cc419782ed003626b458e853a838b02640978567161a34941c282a5048a2c6c1cc805102d62334244848b114e0e143038501022e166414c881307aa1eac5b687311f4d04be04c839900a205ac5868d25070a08bc5c7811716162d0c15288a7119a0914280409980a205ac21e8399161a34941c28569174a2e3c58c8b0b168500d6028831d070a0a54146803502ee1aa4353843d038a0dcc2b48df7013211a420a812f04ba01440fe83b308b1126e4e28395129511665328a611a3627020fec1fd0935097651484f308fe127c62b825c882b01440bb843d0ad211a410084e714521482117c3850b5104be1c283d50f560dd412e81350912188a04cc3851bee15a4353831d051a0a546b28459082a)) (q (ReplayFast.packedGroup 6 0x29b208fc799023e0b7413b40f78da21bec461874480f708543458a7d00f6276c1da89c080f701ec3f487d50d1629f41d9879904a219b4216831d0c6e2adc0d58117008a3c1c00e814b01ee379408f83b305fa0a5c1f881f3072a251a08fce0305061d143a380b9092a116436f8897104103de128868b14c203dc08f814f07e20bf41958d2b04fd053e69281eb0cbe08fc799411f8f921ea47f28563152a0e2c3908adb09d201d478b846901f7106479740f794c21f2413a8a170d5a301452687a91fca2a541c5872110ae0cd44098f1680f7299461389c080ab157428287a915b63be421d401d84a21a2c55b88cf0f323c1c03d801d0cda046c022811f063a18e453e88db05ba1cd4218848f00c2015407b8c3b00521e8a03dc2510d16048c55b401d919e007403d82510d161e6408d8ab71e0e0c743368a7d0c7201563458251008a236c16e811f01f610c443888790e0220bc02a80251b2103ee16e811f008a0944345848f060e03dc0a780f307ce302207bc0bb06a23022079c09d1b3101ee128868b0f32117455b8f07063a29f469980fb008a047c3b686390c6e018479e848f029e056c18185150f4600a422784c70e82228c2cf87da803b03dc00e8a0712061a2c46782511a661e6407d811b156e3cf4247811f0606040a00ec68b119e0944699873901e609d43cc807b01f63c1c18e843f1e7a123c31a86af0606087c500801d0f4503ee34582511a661e6408d8f07063a19b455b86390092236c218811f06061f5a03dc5c301f601ec21d8a13092e15641cc8a1e81f71ce41288275087e3cf424786af0612087c71781ba81ef03cc467827506aa03dc07d843f091e10ec10f81d10b86022c6898a510d5e14142ac84f31c563bac42b85f30a9e237a0e8c0f301ee03ec529843f0876125c5388c27138d03de3458251119e09d43cc83550a8a281c4818a471db2278418e87730c7218dc08d8a7d156e19b41d9811f11b60bf416e80f7129a07ec65740f781ee074428d8d630b3a220a2a2c8cf01e615142e38cd10b260c743b98b9d1889171e07988cf04a21a2c13a8a1b14061abc247831d043e18d455b8655060e12122a2c0f30116233c128868b052a294476c89df0a8a263c1abcc2713890a5604586ed19a21a8c27287590b8e16dc3b187510efa3e9207dc2950b86022c68980fa852b28745298a6d0d46106c2708c0b1752170462a40fb94a2302c50d40f39db2233c5e780fb01e609443458ab714fa0d5c13a835507120a5207dc0f304a21a2c3cc811b14fa2adc783831d0cda0114091811f0c7218dc46d82dd0e6a03ec218473590e221e4380882f004a341207dca7d05ba298c5308251156e0c1c0dd80fb03b6133c74240fb84a22adc08f804514fa053c3d1882f181a03ec39a40f384a21a2c3cc80f302362adc783831d0cda34cc0228123023e18e446d830309661e8c439805508620a042668029089d03ce345879901e61176187825108ba3c1c6998d810f4503ce4ed831d04a21a2c3cc866d0c721dd447c89fb04a21a2c3cc811b06c6048c46d879904a21dd41b18767076618e44fd82fd06060c440c08c2d07e2251c0e480f291b73cf46c08dd2829f053c0a680251b460b740c0429595460ecc4ed829514c1233e0ee892312220cdc5518393078606ec652892a91870c240dd48c18cd20f3245dc4370f5a19ec52182450e0e2d4a457c6ff06562abc684420593fa1fc41228f0883e32dc448988db117a22bc49388cf123e00b4461891512163dbc0f8821f1246022c1158227044606ec37d8ca51aae24ac2c98c8d1e261c0443888bb0c7a252432d8919081232b4266820491771c3c2648e390e8e184c30d8311034a12ca0f8c8af124e2dc4467891f12462304045802d117a3dbc48588c3122a32946ab892b0b2630a40f888f70e1e1c2c38989111a9622ec30d85db016a33da47bc8bd194a24ac381808b1aae164c4618915121238a448886b11a8e352c67687470c360c442ed48af9246022c45748ed88da23a61a5878e919f248c0458911072606ec37d8acf119d236e4888abf119f0e5448448c994520fb2161c33f0ef1026604c82c2917b22f43f388bd0fc62f4c48886ff0b5122f62e385cb117a2f4c4848ef7075206ea460cca9037522f62db88bc8ddf1a5c24ec6ef093922f62e381ce865b0cb40dd476f9aae06ea0fec5050a1211b421c8a6703f91a1e17e83050ec6199e37881ba881f1d2416f874281f703ec5588d39081e220a0f6c4e503d914fe3528cda846f1a9c11b8f2889931a1c38784cd09a6132438188b917321fd43f7824f0eda1dbc3df8ab30cce210429f8dd091731a1c38784cd09a613242f285e9125e18dc6838dcd141d06c62268e730891069e2f483cb1b62069c51e81b0916716e442a489f934e33446488070896b139425a44b7896e1d8c31785f713a508ce11981ba91273be423e878d0a12141c2558d349123134c414488f8032003c00b8402880f1914203488b81162bf2440c237037518963b08f2509de189405180cd10fb2d0c139485b84da02c242ac8550b8e3e4242acc550b962c423b8c6d90e890b0e1618b728a7f179c54040bd817a3fb20f6c1ed0c6108a62f28db90e061fd43b8876f045214fa39dc5970e762b9a41dc5a71aa1008e2668841114621c421a8b8b089a008c05a8b410e5d061e78f81871051) (ReplayFast.packedGroup 6 0x27f45f58d9d003a1c1c13a811b100e177c0a981c903b6054404e882905060a0442e81890e7e06e430987d50f92164c5468fe51bd604aa0a9c25103ea0f0430c834303a2054c04e881910ba221426b80611ae507d61fd83ff0cd5074602d89f51b4506e66f382510d160d540e4815105060bf413a8cae82eb0544789828082a7094469986191c5a1cfc0a7cd81188d018e3e48fe5100e09d41aa87e3071208fc0dc83ee804b0cfc55183b30f3209441b189fd1b3a00743838275072e018c0128395029d00961d98913004a278409187c917fa275a0a7c14f100e17e409581531f5624a20a9c1fb0b963144546414f94e2253c53c8d8703f62b7c5464063872e09444fe839500c629c46c382b514c9018e00e87071b3a0cfc5518397072a053c10083b3100e0e4c2fe80630375053e1d98025126a27842e587c9100e17d43ef83931d1504ae48481231285034e27d8c8f107e20ca031ca3107e100961da8b62803b018c00e8031004a15843cc81d107660c745e8876d0bbe17e42fd87ef14ca29bc06989e304020bea069ca6f07c20e8462e8d8719a1018e00e814b04a21a2c3cc806303a20eec0a7866c80c7007401880250ac209443458de503760e645e885f913c62e1439c85610402018c5388a630f5217e4569862d0c62297c24f8c550dd21f3c6618bfd0ffe288c5f080d31a19018e39c8a79111629945fe87a900c617e451183d707d21ffc31880c917c22f5c16940df82da037c0b7406387ea0fbc1948a22804b0094031868b04a204ac141830901b20c0c188828103a21e64783866d156e01240d581528257018c018801d029609443458799025619b40528747088a11644448f6a82570094031830f061206ec0958bc113c104ae00e803104020bf466581d081b3294c52683790a7500960318031003a052c128868b0f32074418e866d156e1dd402481ab02ea0a3c5ff883d004a10bc09580d903e900960e882510d161e6455b81ab014a19b4024801d029600c414783031032207c13d8065004a2a42147c0a50e8a1d1c36b844509aa222422c40a5862202920fac4450e8e09ec54841758faa3aa43cc868b04a2018c336804905060c0c0e88ab703560c4425982811e0e0494789414f80920ee41878747050602e4222817508b1018e031843d029e0eac0dd8a510062007467083b3074607d44eb414f8bb2053c635828f052900ce03f80331b7e3d7214ac01d00621e6434582511c460e8c4e7820118d633841d98aa8851f00c400e856b09ca28b467083b3074600c400e89db15de2aa20a7c14f18d509063c48e1315e9084637486fd1871053e108814f148108463cc868b04a2388c018801d075606ec378814f142215ac27286a308de0c7c3b1414f875606ec3cc868b19c20ecc1288e23006200741d683a3029e07d61008aa8829f062c49a81f5139d018e21e8031003a0944345879900c6294c5368e23143a15ac2728a63145a1a8c523846f029e014c4f086870505053e27c8e23143a15ac27284b50d46164c65d406380c627146138a6f14c2053c2d4406384a21e641088e5700c627f44de868b1c4626d2031c063184e26f2031c0310d16018c128829513b5018e018801d096a164c2e185cb00c632ac62142118422295401882510d161e647118a1f052a2992108c28f04821bb4018801d04a21a2c3cc8e23142e215c2b585b70bea0842120c03114f20944345879919c60c1c6688241061a334c7118a1109ca2ef2186c03119a2164c128868b0f3232ac14a87fb0cd90c1e0188ce314821f9c2c985cb1956251a147ca790fc21bb452642779fb606ea0e8c68b14f905d641184b280f7294c50e8c0b148d00c6128868b0f322adc783831d0cda29f402281ab0c7201ec1dc8175180a049429e81d1061e0c341f38819006107466c08283153239bc25941758d1629f403d8251156e1e6433683b9077a06ac02282510d160f940ba882b105e227443c811f086211141f1828282eb358405c805f023e21d4218411f989e186203dc31d0eea1a2c53e8251156e06ac0228799003a052c03d811f04fe14ac16e882b107a05d4015812b01b23d3a0bac68b14fa094408f827f05ba14ac03d8ab7035601141c98970823f089c03dc31d0c721dd43458a7d04a22adc0d580450f323c1c00e814b00f6087c13f827717fe20f408f812b01b22a4208fc1ab008a0494147407b83a201ec18e86390c6a1a2c53e8251156e06ac02287990cda3c1c00e814b060e05d4092828f023e09fa147c2dd062212cc54c80251f3d05d6345827502ea0b74188882f10f210c421f84cd0d5e1d0c3688654823f0c7431b876d0d1629f41288ab7035601143cc866d1e0e00740a5811f024a05d416e831104f620bc1478879116210c42668743051a1b7a147c39710760a5c3818bc682eb380c3a3843109a621e44128458823f08ac18e86370c721dcc3b687750d1629f41288ab7035601143cc866d1e0e00740a58f130e02210c41c811f02560e5c41d83ad0a7a0a3c0ba85970af90c7e029831e860f06ec4e28c2714de0e5c0a741d180f61a2c53e8251156e06ac022873904ee087c5a281d084ef09fc29582dd01e507460dd81d11bce337403d86f1072e1a2c53e83b3003a1e640f9875700122e140158ecb0bbe28644de855d17a107463458a7d076600744f0832b07e207cc759414f994a))) (q (q (ReplayFast.packedGroup 6 0xd860d083608d5b33642e246a180562592346cc2501611a1e1c983ab138d19ae016812b147a38b2331c34305ad197e4ae8ed512c9195e50e8ed514a5043608682de8c8f0b7c2368d308c6f06845d845c58b8a299231ac1db1cee31320adc1db1cee056a30cc08b0edd176611182491522319c62c45c7916a12cc38e8cf28b8b27245c2815314e1170e20f87688b57106c6a081070a123762107c5630f5a083a15cc3a905720b7a0fecb370d36099431e87af157a2f140fe45a98b8a0b7a133c267055a335a2cfc0ff1a71131e263874689af135c16f41fb83f60b7a2cec92914a63e2c4e3457d829e1d1416d82dd162d153e63983130e910dee2048d1106f50e8626682bc85630ac41d0454787663ae22a2c667138514f63c98d46846f0c3411b420f8d4201e4107899b1631133e3dc86d3108d008601081c9065511966d88980873b281455685da85bf0b7c499432d81fa341216fcc611266251c1c9815283eb34cc0c040dd899e0acc5e182db01e50126024853d01ba1c8c1aa814b03ea288c1eb832d05be251c2d5839d0bbe3c0c5b242df8fd609d41c4898c83eb09d43f58355029633a206ec025138101263cc83550a7a1ce43338b2307c21fac23280310d16094401281f50e0e1d7c3ad84c30d4626d40308f3d1aba363c16f804901e6076c6c18f9d01b9119634b84648a7f30f43ae4277846609da29ecb85180e29c226fc4df1f5d14ee19886a507023b8409c452b866e086228ec0511341146e3468e088a330abc05842a590fa0a92253ca99039a12ca22bc89508ae0b4201fc0a117e2309401f84a689f7191c15886ce88e31a9478e41bb8f9611c2019c0330375084610881ba89d322bc0dd44dd8a7e06ea11bc237037500d601a81ba85730ae428e4037806e06ea26bc6b90375135656e81ba86370c6c0dd44d39eba06ea062c0c503750c9619281ba893f0ae45984497857227ba239c4730375125653f81ba891f195c0dd4475965206ea238cef70375002600481ba88d313740dd445d8a8e06ea0b8c1710375116615c8fa288ab3eec0dd406780ce06ea221ce9f037510c670c81ba884711540dd44199a4e06ea1f4cb3503750f9e46381ba87cb0ae42384347868e06ea1f1ca5903750efe21181ba877b1bdc0dd43bb975e06ea1dcc87f03750ed657f81ba87472fbc0dd43a1969a06ea1ccccc303750e3651c81ba87170ae46c6437993da06ea1a1ca3103750cfe68481ba8657110c0dd432996c206ea193cb3b03750c8e57d81ba811302240dd42af855e06ea162c2c503750ab615681ba85970b2c0dd42c7858e06ea18cc3190375025e15c809685630ac40dd431f85721c12164c2c903750c7637581ba861f1ba40dd408f811e06ea186c323037508f615c823c812b0ae404a4307953e06ea16ac2d503750b4616881ba85a70b4c0dd4091812206ea17dc6fd03750bae37f81ba859f0b3c0dd42d785ae06ea172c6e503750b3637a81ba852b1bec0dd4235846a06ea11dc23b03750a3e19381ba84f70ca40dd40ef81de31a211fc02b088d07ae2b0862c80cf191c65f402181fa0bac2d18c4d0042019a0e8c9c518d629b41c981bb111629820dcc5b113bd06266358a6c830f0eac0bbc9eb037505d6318862d093e13c20a9c88b037505461c380ab03d633fa0a7c2e505ce2c5a095c1af1f6504963538a3681a70b340dd40a989f6178c3e084750f2630540c38d390a3239fc435802708210276387801c80c7203445586de80ab1efc6b54025867e0074128868b0f320d546ce8beb15462f2c1d983c1004a018c0a5809d072a02d40a780a900aa05d40f98393037604942d185950b42034c5548a6c81a709440fa833f15460f041aa8bcb06c627f45f5870902a2034c451861902561a4c506412587820ecc3838d93055502a60a5801d0e0e1f2440385df1d6e0aaa02ac02500c602741ca814f0f321a2c12881f5067e0d545e5817502a602a45538c0500a902a602a810d04a20cfc1b18125154607cc6ce8beb06aa2f2c1e0814b016a07d408b8b5100a60a0c1408569067e0d545e583971e26298c0548b3282eb0e5c4a640558ff201540a9c397148d0156128833f06c6045c0868055072e298a0a7c09d067e2a8c1d9801d0e0e364c1ca80251b3a379c34582510f322fac19f835517962a8c1e08063029602d40fa801d055618642c9814f0b2a05444ef8d090b5105463848cec829f0cfc6ce879917d62a8c1e0802500c60d545e5814b072a379c49a809d0f920aac2c9851d1aae276a04ec25113fa2fd412889fd072e29c419f8aa300c6052c3cc868b03ea00941e0835517960d8c5f58d9d003a060c60380b514de379438481bb013a29e473680d3071a1de431c8a651aae164c30d8461112104ae384825103ea0cfc55183c106aa2f2c1b18beb025631f40bb8bc71b0104ae38486630a7a1de430c87c719d902766038a6f1bca06ec524810d14422992031c25113fa018c04e8ba081bb048c08f861b0d8a226c44c85a70b46037438d409d804a09444fe806312561e6419f83630246046c34581f515460f041aa8bcb17d600744c78d33077e20ac44e809d02ea047a04ec2511a6607d439f84cd029d018e012833f15460ecc6ce801d0e0e0274489839700c624a205ac5db016a02ec141409d872a1e64345825103ea009419f8aa307820ecc1aa8bcb06c6) (ReplayFast.packedGroup 6 0xcc42408bb70ac6002a09ec2130f9a1f8c2bf85810fc212040dd8071110e1a7437b86790e4a1d3c3a680fb067e2f644e8856f05c2002e726800b027a10ac346433f84261f34038888703761a743f086790e9a03ec3f1857f0b0216fc37b833f144a07c42b781d505c2045c73c433f84261f3403888870d3a1f8433c87250e9e1c1c19f83b30f6a1f0c4e0433f87da0fc4692838884271074109833f0dda005a20ec0710d3a0cfc00c84db08391ed601687f08427084c19f800f0ddb01c426d869d083b1bcc3b187eb07521fca19fc7cb0dc61f82109c071110e22fa0ddc071037621542e841bb9c021a7479087e70fc6107437987830f0a1dec3da852d111e19d42ad8707048e084c40e407180e21f54376833f0376319442ac3951bd91bb603884ad8a220ae21b2c6f70116227c376869716561c7c355407186ca01c425686f58f0216fc3f344ad8c520b32221c38703e60fd21b2c071142e01c4520807108861b8c73586b11b66304447c8967191a0d9472e851f1f2a00a411186f486cb1b8c24186f71e42060c73589671b66323447c8c110e7204041b280fd144a08640d38b951381110e2568901149e1fcc1d48442895b01c439c88571e2e1fcc3f380ff095a0ea43f582d7043e39723f9c5d30fcd0e3e34e8fc081b71f0c1c780db0fe5210e1d4810c8f3f14142ac87a90bf21e7c4f3483f811206623fbc7f706a520f62ef811705c120e62b3810d0b5214ba41bc697199e1aaa00fc027003e1fe2337c4fb0cde019a41ac10d1fcd20ce088846c905716d4584425584aa1452412c5bd1611208e08685a90a691cbe39788a300ae009c68145038b26140c2e848098aa6070c30442df8ba60b7a403c0fd165e30da3f4c35104fd175e38387fc80df01bc085816e89cf190c39487ff0cfe17e421c449383022ec46c4808c80ef01dc273808901a90b7e2df8cee83d318b424981e901610326064819c8307060c2eb40978306025a049c183012505fe0c1817e8327064c16f419983320b7a0cac19505bd066e0cd82de832f065c16f41e983d20b7a2e5c5cb05bd17262e482de8b7316e416f41e583ca0b7a0f3c1e705bd022604482de811f023c16f410b82160b7a088c11105bd07de0fb82de83e707cc16f45d18ba20b7a082c10505bd042608482de8123024416f45cf8b9e0b7a2e9c5d305bd06360c682de82f705ec16f417982f20b7a0bec17d05bd0f7e3f483de8fa71fa43e946098fd2182239bc7e90e6d1cce3f487328b8b20242e247ff8ffe1712401c8030b89200640085c48ffb201c2e245fd8bfa1712394c7290b89180e30185c487b30f642e243d787ae17121edc3db0b8917fe2ff85c48c0b18142e2472d8e5a17121eac3d50b891c9e39385c48e431c842e247238e4617123e8c7fd0b891e9e3d385c48f9f1f442e247ab8f9e17123d4c7a90b891e963d585c48f3f156c568439d873a14520b9c77302e5069e3cf81a6811b34a404643338f4a396201fc333007d13263cd84c890431e6c45c413b869604ea40ec7930fdd204e1e48c8a901b300c7b241298d0604a229dc01b0a751fee028881c8a2f1e6c28b47a18f42337a20cc5090831146e3d0851a8ff31a3c61d46ef8c7a1bba0f6c56b03d91dae3cd88368e2f1fac4e246ff8f6e1fc21acc76b06b113a660986fe83b3022c0ec42b1891a0ac2133c23304cd02661c080988887120c27444418ad61102067c6970e2d031606780c4851f0a3c22144dd80363b8225bc63f096d128e33384dc8423199c108412f870604ba064c0c9094516ae12085aa80a3014459b87f58a6e10e23ebc46d1b8107e60fc82de8beb17d42e247c9890628ea023c045008e3164468449b8936228a3e3c84505a10a062708565083613943518a2d1752223c51d87890ea1010e0218047050117e62fc85c48ebb12cc60c85da8eb31e1c62440a98b2a02a2355c6ab0eb11d4e28385670b6a14ba0cec19d05bd0bd639282f50cf11cd62af85f30c61116e22d875c896f0c3c269413b827e14142c6858701d214a474d4139945e109423b863d0e4a1c7c6388ee50a0e16d425b84eb0ea602c42fb862d0ace1564294843902721ebc6738bad027616340744139962a0e243bd8735027114fe697853f19911b3e10b86ce85df215c1778a6c8f830e4c4e347b9875a291a3d1ca53005626aa3bac42d07b916fe2df82de8de31bc416f476f8f6e36e23b4c6f714391d9e3c988ba8b7b16f416f42058efe1e243e1820486fb17cc1be85908d771e6435d4757875a28723a8c5c117991d0613686768e7f0f0c576441f883e20d2094c6910d1e25b45318129143907ae2f981ea8def1bdc2db833f19a218a239ac5f7159906d60da8dcb09e6051a38ecba3187e1eb421c46ff8d16259a37bc6ff0ded1c6e1138a908e0b1b8c738821714d11bfe31386ff0f020b7a37fc5cb1e410e7e198839e8dfb0bf472746f78dee1f9c3ea88550df70ea41ca815313811bde39c88a88deb102c54746e5872a26ba2d8c5b10dc91bae375802b1e451bae1d58a5287171d1c3b886ea8063069c018838b0fda3382378c18311651bae2668a1c8dd30eac50e46e594da062c52246699c4e25b21c5cbcb05563c7c38c876d0cd21fd2182c3050716277a192cf4713c108d6192823501a51b7e282855b1df11b1620d84e104ed03ee233846f01f63a6235cc3ab12d9)) (q (ReplayFast.packedGroup 6 0x1e64407433f905a079c0fb834311910c960fb80b08407080c6fc42f987b60dda17ac7e10fc63cdc18e85bf1e2d0b9604480b0859b0f543d28800854b148c2128ce71cd10a8e31f823309a623b41cc42898f4e1c8c0c780d102d9099603087f8841f1e9c39487ab0d9e19fa106c675052210e20f6c33507e5060e5ef87c1028d05b63918800828f07cc065410b87aa0fca065c3831059000e4b68a1d14c61a9c085800301961a9c0a340038c7a25b450e86a708a2294c3cb892902da291c6cb84f9013226ac091800282db106c3e084948217298c4b68a1d048a09944d5818314a607b408582651356091435385ab00f2316408b80cb148e3b643b289e103e60e1c0b6410b84ca26ac12f8263048a08342d580790ad6291c76c89e10eca0e1c6928c59022e042c0b2420d84ca26ac12281ed868a24a20c1c2651356298c5038903025224a40f6855b0abe291c6cb8183041907b613289ab0c7a097c15182450511029e34186910d1e298c31e896d143a07b41078929014e091412f826513560d14529855f05120a8e286820b0809083e3478a1d14c61a444b6868303da1a04065c0cb1b2d04a62e1820e819701e44f989ab0ad60e1c10085210a82037c08b83b70546391411888e4814f1a0c531863d0d021a3c50e845114a607b4348896d12523b644f080991356029c523841b0252032c24a40a782461e5c31e84f9000703f46b18af314f610b4219867b10e21e9c435835d08220f2462c8003014d07b63478a1d0d2225b453186830c7a1a040f6845114a6051c49487971db2278404c89ab0f8a00ac09187a714d62b6421687291926150c14d8a4709ee23f420d85330212299a0a3c63d08a2294c2d5807913e6291c4d58ed9028e00ac4f087a7070e3494636876505462c2c533810518f507b63478a1d0d2225b45318683048a098c12f8265135607b403c8ed913c20e1c692823718b2045c0b283a90217042c137c10511c907b66cb89290d061a444b6868f143a298c0f6820d925209944d5825f04c6091431e8c59162e045c09183b314a6083410588e484a717fc62a420d9356091428682e10f82271c4fe8605016207dc22e41ed8d061a444b682651356298c50389030306291c47e83a91101060e7de8446828f18f4131845114a600ac3d3872d15b1050e19c89c6825b264401589bc812f1bdc3e040398dee025c01c873905de298a065c3a90b5100e61068038812f00e43688593175616e437b8bde80733b6401c8727027a025c2bf81ed0b7216d437b84e5064a051c39a87b90b26062c529886d1251025e01c874f0d7e1d2c09e84e509561bdc62a8c970aca24047a9818a807312ac01c82910f0a1f3c3d58142807300e42da85b9012e032c7bf8ce4819704f401c85830afe1ff40968183028e0f640c789d3088233aa04bc6f714a628fc0c586f7074e294a01cc13d09ca094c01c8761012e0cd44e9818f0bfa1ff204bc2e50dee0f9201cc25305ca1bdc065803913b60e945314039827a1a7421e86a90eaa094c17286c3019612ac0a3826f0ad60b342fe83f10ad6051c272818f07ae265c7b384a90072025c2d4414798e20f5c0a3426f84de0f54675426f87e620043d2838884a7032c2558f16819704f427284ab0dc21a8c7ef888f0032005c3b0840108ce11ac30e80cb0ffa063c3ee4143802e223c2fc87a90a9a155c2b087fd03821f741ea8142827b04f4333873904a60eac333425385de0ea42dc413d89561bdc531813d0d7e0a9478b413d895604f41378a41142e1bdc53189fb11f21b442c98291149a1e5c61184f91016009c20582f51dfe10bc2ef854313aa1ff409683b3134a17741af825315320db43ed42f589561ab478b82e5074a062a166c2010c621d34275818f0ff90a961d685b8852317e43d487fe84df16a42da826f075a0ef2137c5a90dee0ebc53142138bf21ea439541478c42051c63841c392da00744d541bb85f21cdc1528073031f0f641eb80b083071aa42728ae8819b034435687a70199051e39387fc827b1f3c3d58f16825b1e943ff40fb8f4a0f5440140d18f4e1e0c3e787ab019b223c33a400b80161c8c3d38a790ffe03342bf87e2819b002c39187a714f220041ec89d307ae02c407d83d5019a003c44780170032101c33a867f0d3e09ba066c6f700161e9c53c872310020f643ff860707aa274c1eb80b101f604b41c783650e7239ac3718f210e0a1d7c0c185490a960334068821907ea0e240b380eb0216041424584fb196a2a42096ce010fc21b8c58240fb8de6138c3af4071838604b201fcce712ed002e01f82cd00e2002c21b842d0376221c37b8a4107ba16ba01fc0710426221c37a400b84261f3400587e30b7e1ebc3d686f7007e00ac76b403f872a26f2005c2130f9a06ec038869d0fc6164c2df85810afe04f4005803f028e03ec170814106e20dac4e983ec81f71bdc51281f103aa1f8c2c988870ade03ea0a3c0710d3a1bdc1378ca305ea1c941f887610392051a01fc645031d002e09e82130f9a1f8c2bf8581037601c4443869d0dee2f64131800b0aae0a44058803f16ba0e1c2b7429186621f343f185bf0b26221c37b833f036e0fd41c382910ade11bc261861b03aa248a19fc3310fc6164c44386f715760fc42b781c901f703ec0a3c4c30c35002e198800b028e39040584147814200fc1c381468017) (q (ReplayFast.packedGroup 6 0x49408148719752040a437cccf020521ae788810290cf219c081485d91ce040a42dce870205187e30f81028d371a6c081485595b2040a429caf9020518f631e8102909b28bc081483f91fe040a41ec94902051a6634c8102905b23f4081482b93ba040a23ec47d02052056470810288d311a408146978d2e040a13bc27702050f8e1f18102901f270c081480d975a040a404c96902052006580810288ab1154081428f851e040a3d9c7b302051fee43d8102886310c408144238846040a3f9ce0b020500be01781028833106408143e787ce040a3f3ccd502051f764fc81028fa3357c08147cd9dca040a0ecc1d9020512162428102877f0efc08147cb9e62040a1dcc3b902050e8e1d181028f8b3bac08147b59642040a3cfce3302051e5e54181028af715ec08141918322040a36ec6dd02051e064e681028ee32f1408147699802040a193c32702050c8e1918102861f0c3c08146e78dce040a32cc6590205192e32581028c9b193408142318462040a11cc23902051a8e351810285f70bec08146f98df2040a210c4210205194632881028c9f193c0814425884a040a329c6530205195632a81028cb7196c081465d8cba040a320c641020518fe31f81028ccf199c08146a58d4a040a20bc4170205106e20d81028d4f1a9c0814759953a040a0dfc1bf0c111aee03387330cfd0ede3e783b681c713cc0fd8197033a038c0478089145227fc469834b0d751d5608187af01320e043fd453f8c16271a0b4c1030f4e18f434b86670e4615143e4853f0ced054608185ab0c7a1a6c5e2883902a21dfc236843904be29aa0a8c1030f5a15741c3810d03e605440b48cff161604cc131897e8ce3040c31e865b08ee3b941078671085505261008567021a16a40cb8ac118560524315474f820618f446b869908d20bd23a5c103061218f450e838b00c22ab43838ca705051cd6081863d11fa1a6410f8b248e63040c14086970cce1fac09c875a823f10d4502887303b6226c08f438f849a0c0c7b640a3820618f434b87c90f4e1c8c14480d10cee19d43ff80a3066a0e3c66484390bfe2d6a392c3ad17bd1c361d689288e0b352c06ec0dd089d1bd655689b486eb0fac0f383748de7079c1a146ed8b7a14ca371c8511052016c188870c867b0cf40788352828b1f8c2df81448dc307cc1cb87170655036e5c383c31a6e036a361c79316960232360ca931a850c6e383831a8197080406546bb9b4a05e442d45ad862216b2356c76914351aa6084811111c91a7e22689aa8d3b042408888dc8d1b0eb410c45dd976e1676404854c88a3174c2ee444d938e0f0c35d859c80af242c7c2879300561054502825900ae113212cc82909661c04429825902350bd652182f508a20bdc39942c38f860b0a322c5050c8715745704205886e0f0c48d8b87040a20f2308c1db1bfd175e37b843d02862d3a04bc0970c190c5e3c983370bb203e418b44cb8b7a162c0cb4385839a076c3088384822b060408a43f591960e0402343638fd60fd20f6c25115460d8c0d58297099502ae0e081ed01560b342eb87fc8c631c9c3ad4629831e0fba310c18102ae3a0462c414d822e053461a441d8f4e190c3948676876b1074058439b8fd60ca668b83f084df07cc00d838706f226ac1d9818f162e01cc122839b06520ed4137461d8766331c0c744658766063c58b8bb1016611922f3c30d0885170e1fa827b0b860d0a2eec5bf12010c960f3832482db1c8c3d3816d07b2274c0f786e88baf1e1c3e78c0f0c0d170e0c781e707dd0fd61f683f503ee063a08ac971101a20a200ac01502290c8619083f283db1c9c0e0c38307aa1e9469281ed04e202c20dbc1c1036e05922b7c7a70a1617fc21b855683cb07940bd81968abf36c42f38b8c870b0e143a44361866e15f42ed81a306c10dde0308d2d05650dd61bb8ec706e9085641f8d3b0339051679b8b0482170f541c0814502160cc458585fd0ffa085407d455b861a150a070c089107e03840ce417f8f9e16d4283882b1d1e05fc2c844e789ce150a138c135025e09c41a48f0e8a970eb42a1c1fb07e115063d387ab0e522002290c7cf0f563152286c089033a20fc0828163185607a2273c2fd06861d142fe85d689c708041c184db87aa0fba0dac5590bf21e7c0da862c89571fac67544a98f561cc2237c7070b890be63d282f888d7059c4fb819685f3098417c446797d20b42223c7850521110621c820e887b22f4494442b8f4e1eac27341ef8d3a0e3c79282888397184c44d81cb0be105161ea838100361e940f78c7104c22c4c1bb8759069603ec2fc8144883b1cb42e24407870635c2175c7a503f60f541c083f306622c2c2fe88030ffa08563c387ab05da2dca081c2eb042903be0308dab1dba03bc0814405861a0e041f543db81fa2d3c39e87f706760cf42d08e06877b3414417886f17ca0994604893108260e7424c8e42863b03f4288814b1a0a08ac1118ae30966313454c81c91bf6323217ac6c10d7e290a009c0fd002508d600682b704690bae31482ea81070c2404142eb877a0c741758f170f9a27041ca82f4866703f419b833300c231ba1decdf50dea3c5c3c087f2876f17d407d43af909a06045f243a783e606740b281930b7e2f9a1d2c43916290dc63e8862e86db173c048819c811b023440a815486bb1a0c3878770868b) (ReplayFast.packedGroup 6 0x18f429a852f0f9a192c2828440818b14143d3863d0a6610943e6864b0f561ca4107878109f6152446985c501ce03140cb40398a0a18f43e785bd0bfe368429985911112192c073817b08020d0c10d82ce8067159c31e810d107216a43a9878d0f0a11b420c83bd077619ba014cde7005200cc4d584750926210c01c83a90ace18f40a888390b52208c41a877f08fa193c1d24039908600e453680a70402159c087869b12da0c2433483a900a616a441a846a821f1d4c416863d08ee19643e686bf075218f441c85a9106a1dfc6424039905a08042b3863d0a221a5c407887f00721d4c25c8ac103d618b4275874d0336043a249c9ab08ea08bc5ef813288eb1f040158a530aba14143a7844d8e7e271a099c567021a16a423e8148806733e40998029006611341d58233047611b41d68838889b20b41d68148855f0abc0e84033826600a422683ab006509a62c9883480670eb40f9802b04d20e5c4de823b046611b4440810d0aba1eb43a7859d0a62100c3288032889b0eb412c83ab105a0eb40f9810d00561edc016863d06da09a41de8681008e0e5c2268a5114262594123883b03521ac439d866b0045113634085050aba1eb42ce8531085a10244da8ef318d50ef632c84310f9909a608685bd1fce3aa212cc3ab0bcd08be1f18730833717dc21c80b104d219e2099c02902661ce4346413387561a5c31e84690cce15141f184d30ca608cc3988401075a00ac0f98397137a00ce083855d0f5a04cc569882502ce1824050803281bb214c1bd8658805303743e0802881bb0eac014c0dd005226ac4818a6d1252029c0cd821f11022a444b680ed19fa0c5a0cdc9ab14da066c5ef822e833720b450e8a6d014e24a4481863d040e066c4b681a901f2096436885ad062e06040768be484b32874494865b08120994226422f925220b450e80a7120626ac1f08511045e25b40d485d901f21a7c0158415155a0ef4529842d140a14143d6814d1b0508be416863d0d361dc444588e48337003434d830d086211d2046c5070dd900a61d68029046608ec440821f01ba13040cd808d0d020e5c63580d7808e26d4578899112aa244468080d706220c5a0cdc233047611b444084c10da2194463582af17560e5c2c9853302121eea046c02911020e2411980dd098218f432984091aca042444a85a903f613cc0cb819d087205f40bc8089058e2c543e680b11e020faa014c0dd09821edc1f0802d0c7a144438e83ad0336081c3fc8681008e124c368864b077631ac1cb85070b7a2644299857d01d62444014822f011a048c7544029952215f41f0802d0fb610540ad89b500520ef412c4493808e081c1f0865b081231ac67c839712aa26d448881a901f20994030844f09a2124a3fcc0dd09821c741d6819b040e0f8431e84770cb21b442048c6b055e0e5c4c880470afa1f6c5428955122216b407c8493862e03b424947db8afa00ac4da84cd0ff219ac2248e7714090abe71e8b7a83370374260871d0712066c3ed8409084a192c2008109112a16a40fd8197033a05f40bc80890f9a0d0c05882af059d22560e88397112724444da826512a91f6e260871d0712066c34087b70c7a196c36883970fb627142c987bb0a12224608485328f7700b43dd81fb045e224407589110d3a044419b8a91116e23340918e5e9123234c047819c8f77090c4da80eb12221a7408884cd0cd6056c015857d116e28146ae419b8c7a10c423b86590f9a109420085bd02fa04240cb819b104a07ec0f381f7059615cc05887ad0f760fb238ec63d0d361dc41868495086211d420083ad111511d634d871d08ea3994399488b8212125434d84310f9a0c3431e87710b7a05f40cb81e703ee01f405882630541130620d8883105a1b4410f8233047611b45d585930a663e74260480588da106c4478403075a042437640dd87c218f439c869708d2199c2a283e30ca6087c3988409100a26ac4818929143a25b434a8061082a0372402c3e30e621ce444587ad075a086401588049117151411986970c7a199c3298d6501ae0f8c39884690e722c5421683ad043232541cb828712aa26d446a8c53062d09b63d7863d0cf619d413686c70e65040e72a8102854b0a94081436586ca040a094c12902050a8e151810289af135c0814837906e040a3e4c7c902051d463a88102896f12dc08142818502040a311c623020504e609c8102883f107c08142ef85de040a444cf270205014602881028d971b2c081437b86f6040a238c471020515162a2810283fb07f408145ab8b56040a26fc4df02051b7e36f81028d8b1b14081453b8a76040a158c2b10205099e1338102806700cc081423b8476040a440c8810205026604c8102846f08dc08142418482040a1ccc399020503de07b8102852b0a5408143e987d2040a0a9c1530205123e24781028947128c081447388e6040a269c4d302051bbe3778102868f0d1c08142118422040a1ddc3bb020508ce1198102910f224c081407b80f6040a30cc6190205221677c8102892b1254081406980d2040a15ac2b50205097612e81028c93192408142998532040a441c8d70205189e31381028117022c081449d893a040a26ac4d502051386270810290ff2d6c08140cf819e040a0ffc1ff020500f601e810288ef11dc081487d93e6040a105c20b020521ee75d8102824b))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc44da8b9106ee04240e4836c805f141c23683a304d608cc0338018802f00e400b891501c6005c48a8039140e3b644e5875512b201740f483ab005d07a61fc83fb03d1017600b8039122a3b644e5875512b20fe41fd805d03d307ac4f240178072005c0dfc1f101c712b40714139843e196a071c08b052a338c76c808b03fa18f414a88830f5e038c30c8295011616ec2e685d1054a383c32d82a31429038e14a888312ba255c00586190a060742027c8830c7a1a5c09c804f101d005e0ee8687002d013e3298925092e359200bced9002e00b401c804f120627843aa822f12da29b405381bf0da20bec1878c550b6a138450e89c70b5a0e546a380e301d630246aa8514837f3b644f08bdf0f5e18f42d480e30d520e8c1a4826b0466087413380670cb611ec294858703d1013e00b80391bce1ebc31e804f0da22eac1cb8593075a038c0fd811102122bc41dd834904d608cc10e858d058a0662027c3ad0c7a00bc26981d3045e1d542d480e302120e5c0278233136a255432d826d081210b40f5404f88060d9a017c41b11061a6441685650d8a125417d830f04762014017401783ba379c34380390eaa3b6402e802d0a22005c4b68a1d1c1e1a5402786d105f60c3c242829b18aa09942668aad0a0e10243a1842d048614b438386a90ae609ac30f404f943a00e43aa896d0f5e144431e84d3009e29b41328aad081210b432d821f04660acc47286a9048a0d2c121867f08da1e3c363829a82770d2c282813b027e33d40df80e8809f18f434a806112061ce434b85450ca6087c4e384090e09005e01c875500ba0eb400b86d10cce0bec1878bab072e0abc2c985a7138a0ff410d857308723f2c5848507021214b4578864b009d086e1fe86d1072e2b9c3db8ed9005a00e43d783550c7a0e9410d813b08a90e961a483a487fb10940888242874b0e5c187866704ce09ac542873312aa2ab4216861e8437010445b88d30b363fc40758bf31c95005e1d6805d007218f4269821b0ae610e400b83670a1204242978593072e3aa44e28cad13690d9e31e81d3038a09b63d7863d0cb61004133826b0d75005e3d7863d0d2e1f245d9880d002e0424412421b8c7a00e426981d3075a1d5402e87af0a0a086c1368233072e04ec3cf8109027e03a40bc89b5138a25543048da7155904ee24485bd021204ec121426d8eaa0abc31e84d303a636841d687af0cb61024136840104ce09ac03387330c3e10b40e88ef3150909b632d84210a0a042409f813b01d2005c0bc86cd06860b3a10dc7af0c7a1a5c3e485450d56194c119871f1aca04ec3e641d38696339c32d81c5872e1e7a02ec68700ba379a062c0a703a501764168699110600b401c87af0c7a1d3c23482fb061e08cc11d846d00ba294c62a88e50bca0d2c4e3878f072a09b42c186a908a50176416823b046611b4441830f05f611a434c87af0c7a0eb4402833f04da19ec1b3878e807300e402e80c5140d0176062805c830b0ae40a9415185720fa2062c4ad02a501760c2803900ba1f0401c89291db227844d580c5043e2204548838901ea170a062c0391db227845ef815080bb00e44948185018a28743e0805c81bb1a6c31e80dc821f1e9c31e8a6d0e461a5c37780d10d561ffc33a82ef0bfe10e202eced913c226ac19b87a7014629b405384cd021e25b407c8aad00c2363c1c7811f02460d14637805d0389028e39184d50145031649487a7087e220c36880c502da029c00181d38612345439a416d9db2278453682ef0f9e05b2062c82d043e26ac54880eb01ea031204fc09f121d061601484ad052a022c67181d3043e0a54441821b121e218c48c86190016164c2e889271522061460e421b852a220c1f4821b12a6266470785d10c31086e548861901ea17420e9c2950116338c31e82950cb6102432a868110b6220c1f481d3121e254c4cc82651351074e1f482951106102401586190b26174410d81a71216246449384cd035202bc0e9421b8b26149429185d101ea07543ce87ad190507ae34a8061089500e601c89950f320ffc1fe87bd136106d619b8b3e80731f541d5803883371a940e84039807200a444083891bce056e1d685c280730eac01480391bce0eb40a8c82d0f4e18f42d485c3036a0e2421c869b0ee21254445867b04be100201cc03919f1043e239837b092900e66f380290f4e18f401c821f07562a441cb8881046608ec07583ad014603144e2810f022a193c32682430b9e1e7c10d8016822b08ec11988810f4e18f458a840308aa194c3e687ab0e521b3c20e410f88da1f3c2de8825091215cc0be85ff0b21031611d823308da220431e841b11061a6429982fb061e2c542de888e807300a41d5882d008e0f8431e8545075a0e5c01c80eb192a04440848c6b03360abc0f58011018a043c3e6864b08021eac39484fa821f196c13b86d1114e22dc2be815b17ca03e42ec8180818b00b4244820712aa26d403080f9071e341408a4039905a0f843d3863d02a2066c0f58039018a043c2e781cf0f9a192c10dc20f085a244437a8954839f196c2988939061e32f2062c63d105a07ac2a282af005a011c2b980c50b9e149432d86d1061e15f469f8a15039e018407c85d90b5a363c08a4039905a209401c857283d719642048892833720b43d38473092a0a1c4da84cd06f505462a289c4821f) (ReplayFast.packedGroup 6 0x5408780d7148e24a44d589c712da03e407e8d0505d1035e3c980471afa12fc2d18397191a0a1c488899112aa0cb418b4015802e1eb4025863d0d32290c40a82f702d2035c4158483001a005415883b90baa0d0c13d809303ce11740de819682d32204186848f059e105c364847a821f005c440830d021e123a02ec4730065012e343804b0da2017400b816d0aee199c0b286d102960f843c9801702d2291c4818a07135612144e38a1d014e0e542f3896d0cd6366c2d68361026f39b4725404b8d0e012c096c7a3072e04b204fc237013d012e02e8577091a1204285804b013e03be3d685370f26005c7ce80c3055e35f402381890046291c4d5896d143a271c4fe8b870cd60f0c48d8beb0f86092408b80550bbe2a4c2ab8353085a09e45ee40238f2635f400b87b7107605a43698397008e26444aa89b50cd606a401140c3802e18f434b817d075a07cc00484be813f005c34d830d070e027a025c63d0ac61a645218437102a22b417b81370e66012c40080b0813f123c43d842680bb005c1f080c30b26160c02e86d11756011c6e38a47125226ac43681a70f82294c00b8a4701fa1b44333848502ca029c3e8857d0c6a1334077854e80bb005c31e805d0dd61eb407383ab0d3605f202ec0c30b26005c1f0805d013e0574523886d14a505760c584be81871234240863d01860574375831f0f5a1a5c1d5817d8a7e26aa0aec0c3002e0574368816d82d21e8a0aec0c30cce1b4400b850b02ca15d40ae81698f6e211c50c41658c7a1a6417a40e78756291c49489ab12da03f438d40c38186039c375415d889a26aa073c0c3002e120431e87ad0a16039c2c4815d002e18f434d87f3102a0b841228117075631644d540e78f5a030c3c98017090218f4073815d80661fcc340869719520eac4b6874b14d9039e3d6863d0a161e3c24080170d36214c41f86530fe608e42008a4301ce1c1c2c885df0fde3b2c6e740c3890211cc061805d88e61204019815d1f3a08ec02e415d802e18f40ae865a80e31804038855082bb12342408eb5084e0b5c16a800d06320ada08ac191021f3ad416b40d78c7a1a64521881505ee035a072c3ad148e24a45da896c81af18f434c8a43086e20543998b15042e1fac16740c3813e00bc061801701ae3e741a7805d03ce08ec047866281af0eb47078a1c8187005c41e821f1f3a0d4c07e8a1880bb1e4c59f863d002e1fcc34b81890d0211cc213865b043e08cc1a980d7143203f413e40338f5a18f434c8437162a20f2014c0e701ca06540b280c30129005e00b84ad005100be35089528053054c00bcde7006600a400b84e3005e1f041d5802f8066005c0c1803300520f54087802f002e01741578397075a25540f9810d02e1043e00b83830ad2220c416823304760b2423683eb110a057425e410784c62152019c6870065023621586990839013e1008387040618a2019c029002e18f4027808d0ace00cc08389c707222784100816d0146134c33881150466193c3eb88e481470bec1878c54811b013c01480170c7a023453680a7138e0e444f0810f020e28742668395021a07cc1b680a318aa1ca43d5830f096e083c27d846d085a10e432184488147005c0f9810d0f4e1f3c2de81e509960674044818f076900ce00b85670c7a16ac34d877111020f8c1a383bd0066141c3e785f50b6a05fc2c880a1036613c4315404f8052013c6f3408d87c611a40b4404f802e028c046804e82db17d42da862c811b028c0878107055e1e9c00b8397075a04340f9836d138a26d4266808d02da10b421c86450891023600b810d061e0dec0468b9082db005c08681f306da043c3d3863d041e2e4428387cf099616f43c78591033a07940be8089068602c41a6879f055a0b3a089c63d0cf636dc33a41078f4e005c31e85690d3220b408a8b15046608ec2838403020e2212087c7a7002e18f41c3869b0ee2220418683bd054e0a7c28387cf00e6098c12f878f031e02c4692848901ce039430181c680bb005c2d580508053379c02e87c10052005c02e80e3938e0e540a3405d875600a401d8016809f0eb4099403b875a051a014c0290f2600e60da8994802f00e40df8016805f18f439186670dde20da00bc1dd005e0f94017801700720f543aa805d076e15041d5896d009e00ec17780c59d5e2872027c75512da220c0278a1d1d5e29b201dc82d0502159424b849f08b211f4250803b022607ec319405d80721d5401780170f5e0eac4b6822700ba10fc44186d1018a05b202ec10f1be22872017cde7002e00e41ea8755005e0edc2a0805d0da20bec1088d3f18aa1a441d684e680bb1f3413b87af0c7a220c269865b043e01744b68a1d18aa239415985c106963af462d405d8f9a09dc269846d072e2e4457885c1075a2242017c0390eaa005c056802f05f60c3c02e80e3021e287462a8e0f04ca141c3e784bb081223c4354824281c7005c1d6839700ce00e43d78fa900721ebc31e88f10f1e0d2c5c88af10b7a0ff202ec30f05f61ebc31e882d046608ec236805d072e315447287cf11d1017618782fb00ba019e3e78b9080bb1e3c1a5879e805f1d5405687af0a2218f444184d3005e043c50e82650812196c707823311ca1aa4236834b0a661e3c3d5829a805f18f4269888307aa1ebc1d681d3005e1e3c3d587cf0f9a196c13b8397043e)) (q (ReplayFast.packedGroup 6 0x3074309820f02561fd402c402792ae005c02b81b90d2223644e5899319ca10fc34c802713ae0ccc03f8227060a3794548833d044209340808a99114a020c09586d50b8d01fe14a86191ebe2132032ced916ce0fa2019cde70027005400981530752022c3d386270289009e34c863d148600cc38380f680273c64009802d002a01fc4b68027143a1f0403240078daa001a032c017148e240c04f8a6d099a01943b285a51832167c0e58c1c80cb027c53684cd002e291c34a8a0712060cdc1f08065183a184c095805909f20ccc40585e10816271c5f585db014a0c4403186b31c05016634a80dd0136016423c843510ea17c2032c09f14da133400b8a470d2a281c48183370b2a168406b84f9138e2fac03280c281af005c52385a10b2a027c53684cd0d2a281c4818337138e2fac0328b750a26030e05280630d6a1adc3bc40a59fe2126c3a1406582560f0431b8e2c804f25b45038903002e291c19b802d0f4e18f421f8699011e29b40538027044e0c246f2833d15222d3c3348221048a040463b8677103e1c1c0528064804f005c52380ef14a61d94503890312da005c523808f14da03bc52983331252029c34c83e10f4e07cc0838c8d1016308c2af8409004e03ac23280d7138e2fac15585df01861ca43968113040e08cc230865d10521b447f84113802e291c089842d1926045c15b811f0b0a063405185d505a60efc23f81790685047e0c981c705c9030e34c80c305f62022083ca071206005c523808f14da294c1998929014e1a6421f85930b42271c5f580d701d62a44579821f0456088c2048411114a1974434812b0da23fc440c40d783e6065c0ce8501012202240c780c30e521cb406b8c5481df1a6431e882b148620541198729048a316408b856f01460064063c4170cb9023e34c872303de1ecc19a828880ff005400b8013005a0f8401485a303160eb40238c11072e0eac04f89c501de0abc2678955103603ac07e89b5183a041c0e485370656065c0ce856d018e27dc047807f02ce2442083c4cd183a184c0d2809a81df0eb41cb80470756027c4e283e10316255440d80eb01fa24440f9832b033a0b2c163883c81bb13340308aad1b1e0e3c08f40d783ca02c2061c7a701a2171204dc059086a21e4439884f0b8e026c0ef405997ba314c02c839d03be093418188491c060d04173835e813f1c8c34b86670fd61d6a009c017002a0284009899f13560eac02e4013802a00a404f869b0f4e18f400983ab015210fc21c86750e0e1c8c0e880a7074102a613a80028027028402e8a530eca09bc009892881431e9c3968106813f1a1c13a83e1008e027c08783e30da2074405083ad0b4a000c0538c1d099a15f40eb40a184ea0f84050826f000624a405384cd01fa18d42be874900220c4a050c5a302ee3a240e481f301fa307448c409f8d3609d431e843f14861cb4001805d875a0c940bb4029802e291c00b84be802b00a400a808b1db2054c1d487e30c4e0b7a02bc6970f2d012e19b879301fa105407c8a911a0a088c1d783c9078d00be0b280328053005400583e10096017436886f90dce0a5402b814b005e23444ca89a91a460ea42bb81f3013e26840b289990d1e13343a4830912a60e1c014409f8f2617941ee87911ace027c34784cd1c5a198420781a10bb5027e11484330e1616ca014c5bf0f5a04a4285899905321a3c26680dd04721f9c0828028805f052c14a86d10f26012c005863d013e011c05080c30d320bd443b802f0d22089c19e80a881870a541d4802b0da21e4c00583e1055e19842be836113b239b406184cd0cd61d0c5028e4b07f21122061c29512ba279407b82271bca1c2c19e8a910492040454740a18c1a0a5204fc02b02960a5437386f90da21e4c00583e10c7a1a6c0e880470752027c43b82470aee16fc0508a130d1e133433586610afa1d0c2ed8136814307cc1c3820b00f22df406180a1065e0f7c1f540c3812a02c4057c17b0331027e1d4800b03a200ac0a583e10f5a027c34784cd0cd619842be80dd0bb6281410f861b193e112204fc63d0d361eb430581291369015e00a805d052a3cac00a805d052a00ac2d7801500ba0a5436880170096002c0b2809f055e011c6e3833703a219842be8057044e0cf45a780a9952204040414057866e005c6e3890b12ba2d3c266822500ad027e00a800b00ba059401582950da2005c025869b03a2011c6e3809f0d1e133433580a90afa19843a18a051c7e392a04fc63d0f5a182c4da405d802a022c3f0404b80960ae414a404b802e267c015800b148a08241f0808b00ba012c508868f099a19ac0a8896303521f942c98c1d0c26178c05782b9013d02be266863d015e28142248c87081204e4548409f802e23bc4f887d508a20e74358805f1fe20a34031405d802e267c015800b148a082447783e10116247c20a87e50b2605444b18033035228447078c1d03b60e7200ac0151bcd012e09480328047102432e40158d0e012c00b80d7025a005402e809f0f5a14dc3c9801701860abc6be80470312008c52389ab138e28744b680a90786246c33587c313fa351c0778055049213dc5498d63058618ec27a4023808e005c25f80a90045027e00b869b11020c341c3848f013e0a7c75a848308cd00560258017002a035e36882fb061e028c5d585a3120100563c980171afa) (q (ReplayFast.packedGroup 6 0x91433d877508c500a60098664802f1a641c1863d052a213441e841f007e08cc6b2808900ea04141d3400f9db2003c3728003001207c40148a9706ca06e45b3801719ca23644e5808b052a0fa426b87e5170609942c982df08161ac44034029802e33940048b6701160a543f28f1b107900660a98008801f002437d80090006003c0a9875500160abc00b808703e20d5400c802903d203f4113802d0fee15542068a1a805b03f41138d29067a0f6c5a78bc305660cec17f825a803328444b18eaf1489003e00480030eaa18f434c885d02a600bc31382b50b7e0064007802c805f1ebc1a58497053220f42878068805b08f4200865880531d5433240098012379a009c05100f221f2004c7250012000c0c1800900060eac0a340099bce00a45ef80291252000c00483d500260edc01982eb03f629b42a0896d014e1bc462a802d143a3abc017402d806629b40168017148e1ebc31e8699082e1364037895f0c5e294c2ef85fd1c4202c42168d4f0cf612bc1228de50145004e49480130eaa25b400b8a4701fa287460481c900c2055c6d58a47125203f41aa814306a608ac1118005158a2542009c017148e24a45038903087e023c04c8a6d12da029c0098555044e0f6a009c69900de0c9400b8a471252026407e83d502860d4c10f8a8d0b26004c61185810afe294c170881506de0dac1c6406f8f5e18f4396874080530eb4001800907aa0f8400b80a90052150403783ab005f000c1ea87af002e150c18c827b00b200bc2b880fb0ffa01343c3878506fe19cc2ab40298756005c6e38755013e029401440a9800600241ea83e1002e026401480a9076e15040c583ab03f600bc31784d9069e34fa054c099011e005c6e380a5872e01564e2891112aa235407e881a80131c9476c8d590012005c001835503f601540528a47087a271c50e80fd06721d544b68061169e08ac1118dab02ae2b1473a8b9c814b005c014818700ad02861a583990cb5015600481fb00060d5404c8055002e015c21e80fd12da271c50389030d321e4c54683930b26019439e8a6d0456088c6aa8c8d014e14f438086e280af3b6402b4055802e3b645238963004705741a74009802e000c6f3802300121d5407240098f26379c0118003005200244818a071252271c07e83391a960e4c1a9821f00aa29b419f853d07020c744b640098b46005c76c83ab0012062c1cb89b512aa24440308293069d008e6f380170006026450c80230d321e4c00187af0c7a240c503892912da271c07e83390f8605846a58a5306a60c7452183c51881008e00b8a190d321edc42386d103ba168c39e80fd043e008c5af400781161be46584003800e000c04dc153011b0ea4043c08b0b961f8a019c63d0e461a5c01984e50f66033c066407f80c61efc5fd4055802e1a5c3f580158cce0452001c00317be0eb4001400997561b4408740039bce00240018687000e07ec1f08017013e170c1c4801500de00bc02c862f0ad60152037c5b90b921bc40c58900802b18f439487ab061e005202cc1fb005e18b202ac163019100be0fd85fd01c20d0c0c78542802b1b3c04640099bce1a1c78c8003000e00b400a8029001225b45038903066e07ec0178a6d0352271c1e187c3170e27f448d80551a6e09245498a911a8608ac27e885901b500be6e7802e80130cdc0fd83e1002e1edc0c5800906560abc17e827b0686067c5e58397138a26d44aa834f0352052c03b8ea909f21de403f806f0106016431d40838492088c13f407f881a040457940778ac217ec0ba406f904e212c25981e100be134418885ad01821b5c043402f8d2e1fac33383f119421d6a00acde7087e000c00b802d000e07ec01780150ad60eac5238903140e26ac4b6822700de29b40538309152203ac08080f1044237943348a89048a014c43c881502ce10cc7648a5280df12d427280cf0de100be34c8003002e00b4003801500ca00bc5238903140e26ac4b68a6d0352271c1e187c3040a2e1c4fe891b00aa0364093853904921b02017c69900ca15ac01783e103f6005c25f832b0686062c63582fd072e25544de869100ee01bc17d830f059602bc5c840778f3e0b1c082819c80df13e43db863d0cba1f1420489891016177c3ec8d0b0c55019627287eb0cce1d8a02cc6d30e161d1200ac0070006005421e89ab0af6271a00ac1fb07c2005c00a805783160d3c64c40158d32005c00a899e8007000c6f34033806618f4391849d01a100ce3d3863d0e460832001c0570066000c3438007014207e400b830d1102117408783d9031e0bec187808901a608d423d85b9042900ce6f3803300af179c12c87c080671a6c0038033087a26ac4e383c30c7a399c52987ad0c1500ce0fd83ab002e05dc50c40039bce001c00180a103f210fc05483ab004f0c342ad8077031d000e6f38017000e07ec0138003133e061c4d5402783f61a6c1c3856b00f2037c0378b1904623bd2001c69b002a10fc13a81870005005600b863d1376247c1e18e670ece28fa009c8670ba9001e00b801319ca005431e8ed9132600cc00380ff07520a545488af7043e102432d4007802e3b6446c89cb132600b4672806512ae015c0dc8691004e273c2668059044e0c146f282bd15220cf41108749049a0404003405980ae06e44e784cd12ae23644e589930c7a0a5430c859305be) (ReplayFast.packedGroup 6 0x2a4410f822d044a0afc15d8611160e0f24310409980060cc400286670846220416b8425059e0224422807d0541023e0a980838752022c3f187e10b7e215a032c0030e1e0192002c00500f7054c1d4806982a6022c79b87e30c4e16fc659406589920c243a3405d81fa0a5430c85930b7e174c39e851f043e102432d86dd0025016600186830581002e2be80be800b002c5ef800480170eb4002c00b0f82001411b896d0006051c01fc03f1355002e1d5800a804f0c241ae400b8006002c00280270d1615ac0fd83e100ba01641c18a1906560bf41a1812f026a2b2a02cccf90016019400280270ad60f8402d806903160162034c00300ba311202dc003013a0d5a013c3ab046e3262002c0690f82000c034800b00b629b40138075000a01c61ea854306320d0c2fe80fb09521ff2002c00306aa24a43ca802712da1a2c0388a4701fa281c0fd83e10e1e2d2c3b587f11b12271c00283391a8e164c5a786c3191a308c115883080eb000c4b689ab071201d202dc02712da0a040328a47044e175a013c7c1000607ec02d8065004e26ac53680799d62271a034c00b00d20eac038802383f60f840114075813a170a034c00b075601a402d8c9880cb1a8c0324069875607ec038806902ee015a034c07100d2258a038c41b0aca16a43628535106614b2034c003008e07ec03481d10d061e541f080270f6e1c3c75c87ef035e01c4368828a80e32204353865d083612fa034c4ab0cce0e7a005c6870015017e00183d50706006c19081c08017000c005805f07c208dc03880691206281c4b689ab03861a2c6708f0b029e06ac03a8a6d013a1c2401283cf052e218443280831562118203ac7070cce1fac351875a80e3051c005406f87d60c64138834280d3000c02f85a3046e07cc1f08c1119321a2c023832b072e0bf438b8991103609443f4405f800607cc02f8a47024a15a4086806912da29b4345805d044e0c246f2828504a2014c4d5838302dd01760f9805c80bf0eac02f40698d46106c2b4810d0fba21c449c8e53110d017e0f98a1900bb106c2b4810d0482221449c8e5306da20943c685091f260e640e7401193a618c4058400b80161f041d5800b8006004402d800b087e017c4818a07125225b44e3868b06722d3c115822300ba29b4034806f173a05cc6ea849909223522037c223045603f428885930b422a3420881c9064a21a4626815505b231dc08c8ae280d3000c07e851f17f216840b9405d8006088c115821f0d161e5421f86670fd61a8c02e865d1a96102418e8bf9049e375202fc05b087e168c6088c8d072e24444aa88d501fa1cf47448b5f062a08ac1118e0680bb0f543ad83f10e4e0c9202dc6a7061a22041c0829f1dc60984514832508090046343800300160f84008802100a326ac4b6803f804a271a010c0030f2a168c7ce8bcb18220e5c4c880199222005c4aa40118d4e220400c8021125200442188c548023000c2bb80fd138e26ac503890311020c34353827507c200fc02881d10d063ac4008805b00061f3c16787c505ae0ab45f080890162063c30185c480a3000c00688810846199c25184090ed20b3c16b87cb15e6147c42282ad0112294c2c983230162117c038403f800615dc24680fd138e26ac503890311021a9c13a803f03a21a0c758801100a2016e368857d15ca18d4189405180061f3c24682cf0cba1f1415b8be108120bc42e28af30bfe294a01fc00311021a9c2118667059e211415b832305e6116a010c003061a09d43ca843f07c2168c608839702ee017402389911222072416c8e4901fa008430b82871d1234e418a84cf1b3e04ac6838a0c806706ac4b8400b80162862017c60f0e8d006644086a705f6031a00bc0030f2a1a2c07c85d904a200746708f0b0236053c0d581810e022a6402d81db10c20a0c7288715079d003e3be80128017002c00b80190f82000c20d843f001e1904119827710d6141c2de8a6d138e01ec214802e801f000c20d86a90dbe003c5298c650c7e12dc187846d10de028453689c708521e943d5878e803300641d580030c82106c119827710d6196c27485070da20e5c4e2895513622354016802f8f4a1f3c12e402d800613245bc401987560e5c00c811102122bc2014c0030f2a145c4608f3e8033106c1cb86df001e164c2e785bd00321e940098b91061e1eac151865a8033000c1cb87b717561b445c889bd0c7e17944378d3d1389005e001800b083610fc00b8929135625b419b8251068a294c03d86df0b7a03ac354871b04ed005e1d580030f2a002c20d8047072e005c3208991046609dc3fd833710d615dc36889c512aa26c404e81ec802f0e5c48880030f2a005c07581110d3a042419b8a9107ee22dc11582231cbe2a8c682801d05ce060200bc003072e1b7c4c889551f3a26f4128834480271e0c3c5863f1f25003e299877f0a66245c3c487850a0e11b426984b705f63e4a005c00b0f820eac005c6490d4e22043da834708621df43c1878b1f2616f40ff811100131aa408482a88007006467880090df600240058003001e0e0c00987af010e07cc26d801700320ae4157808b0c7a1834332822706120e4c0218de5050a26c44da824500be133470188f50e921c4c385840b0da2341c4dc87e4802f021c1c181f309b6002c00b82b90d3210fc3d7863d0c1a00a41c986911bca)))) (q (q (ReplayFast.packedGroup 6 0x24014803b0f7207443f5803f00832ce4707870c807f199c0cd8881051e0d1c3ad865509de1c9c0818ab48077002401881d0802f005c001403186c60e240cd802b81320052014c0051422287448c8a1b13320eb4024895d15d60262010c7f3094a194a004c003004200243cd800500521c3c3418f07005600ec01f88e30062019433e403f80061e6c3878703099a390c7c2874714561b6c36a830b1536228c68381a31c5900ee001814b0f361c3c3418f07000a0f8430c85930076238c018801b070625744da84c91a361d1c30d83b30df900ee00186830e1e133473f8f850e8e186c2f480bb00761d74189403b80060b6c16e816a8063000c002802f93323ac44da402b800600a4341802b16ee00b6002891c805700240108029005600b4266802f185e07c2017c05d03e100b6002891916d60172015c003004218642c9800900521e6c38786831e0e0f84023802d099a30743a380bb0056243c0ea805c805700ac001402d800a24644cc823f00b900a6010808302a60086004802900421f043db86d9108d008600180290e1e0084016802f01c6070a017c7250bcd00b60018029004200ec1d683970bce326404e899080531a1c0018009004200140148383007628745368485120e294c4e3839500061fac1c1801b03e60fac51483d107a60224183845707ce0ee460d848a80531444014802d12da00fc001402d87c20eb43704029800600141c381d103360cc444084230cce0a7c75a87c68043000c002802d0d06029c0018009004200b43cd870f0d063c1c3818355005e00642668e4300523e143a3892912da0c4418180fd00c209943b58dab17ca12cc146840d158a25e403f402f87021c9419f402d8d0e00841aa80090a2200546e38019005224a44b680fd1b5630245f281c9138e2a3419c8593169e32345058c23044620c2014c511072e015c488895503923f62010c003001200141f080210e1e1a0c0548047003213343a380291e3200ae04e80030f3619ac4098312805302ec05b8b41189a24a2010c0090a2200146e3802107560ea407386e9135624a4536852b03360cc407e809e8043011c2888015004200a44d5402187c20082014c5111b8e24a4025896c802b00140e88331002900660028a868013061400440138006121c3b9851a8013286400c80130012000c002843b1be6195c1d58028801300ac00980190d0e000c3cd870f0e0600143428f070e721abc0178903143a24a432b896d005a018470786d1051a00c400480630d620a6a017c0030f361c3c00286851e0e1edc3b78ecb107600bc32f8a1311e6380c79686d31c8500be001879b0e1e3b2c2ef8005075a0cfc75c83b30f6e20ec21d85050f62155c08b836902820d0c1f881c9064a0b64133802f183a164c004402f80061e6c3878ecb0bd21c0c3428f071232238c4ae802d1b061b4c45140138032004c014802f000a1ba2017c003000a10ec6f98383120e16ba014c003000a0e0c21d8df3028e0eb450e890714a5004e34381890056001404a8003003200ac0028905015a004c01781dd0006164c3cd8877000a00a44818a1d14a60a6c030842f11d63a4456a8dbd0d6231f438c81cd098a1cba014c00306aa1e6c1f087b7072e305401c80031d5223542178f05005100e600289b4805f00142b986670fd60d541fe86470c820d2411983a30772099c183865b1f9602242048825016203ac0cf81dd000600141f08d291a0a00bc50e8a5300c223aa017c397005226f2009c0030f360014333843b07c214143d8802f0012164c2e785bd0bba004c293852509a604ec32d88a7118a2394020821f0f6e3f441598bc3182a093c079402f8f62141433387eb0c820d2401c4009800a0ff4004802e807308cc31183b904ce0b5c3e983250112163c2c38a29016201340e340318c8208cc32a402f80061ec4282843b07fa090c469842119ce04ec09f8cf50026162c074402b800a00bc0e8802b0662291c1d58014805f000c002801907021e6c38786831e0e1c0c392833f0dd20e2c2668e4306020c2c7c286d90db61b54683888d1cfd00ae00c800500360e040e8819b0662137434380031102108c193866708e2109403e873700d500660c2806d0032000c1d680508033000c00c814b00da1e6c00283e1120a011c0158a47142227c44cf8963066e3384128801d00621fb41e583c90e2a165c2d380b51d9e228a015c0030f360014482814b07c200ac4d587a312da0cdc050402b80061e6c00289050072011c0f987b700561c3c75c8d3d076600bc00184cd10422572015c0030a561e6c002890502960f8410c802b072e25544de80a184d200c200cc06d0142006200bc025002d02860028095875a28744948e0f12d9006600c80030e1e0e2400281c301523ae41d9845d0de60fb200cc0030f360014482852b167e006450e89ab1252070c4b685d901f21c646708f0b04a206043f689f51e790066001879b0a562cfc023821907c20e5c00c406d80da286200ac88103a2066c00a406d8e4a02842f381f3021a0e1c22183ef16160cbc0db81bd00da065c0c985cf0129028605087250006001405480af00f301e44d540af80061e6c38787030d063c1c023827507c23ae476583b30bd211740e4832505b202fc3698ced0fb2186a054c0030d06029e1d58b771439028639281d103361a1c04c409f8006) (ReplayFast.packedGroup 6 0x2a92004c15303a200244b681d11932002600187eb0cce066c147800900360e1c440803509be13ac14f80930f8d002e00a80010016003400b802d011a25b2016c0030e1e10f4016808d0006001450e89ab07022a92016c003000a016409180f51a3e021c50e40178756002a006c00b002a00040e886f70d72000c00086f7000a1e5464e83ab087a1ab44d581230d1210bc19b8e171861002e0018005002a1e541f08153001a1c3c3418f07001625b44ae88cb12161bfc2178d211a3e1e847c3866d0246048431c82e304ae02fc42886d71081002e0018005002a00343ca800102a61a0c387800b087a28742178d1f1b2a19b408b81230766091425889aa801700540068001075a000c00287b71a7a17b42f5870f0f2a1a0c37f83b3061a3c1c1f081fb07d610141fa800b121e26642178d1f0f4219b408e8639072e0b8c4ad83cd017a3a82005c00303f61c3c3ca86ff07660c341f583f502ee1edc341800507c2002c36986d7102213d463a8a85085e13440d840158006000400b801500662594016851c806700cc1d583a90006021c4b6801b00f100ce0018153006600de065807880670eb400181530ac2080401980cb12da26ac1bc83b30b3100ce39c8133040200141f0802512c60cac13d807706850096001854706f1005600b8001004a23cc0198015011a294a019c0d9075a000c06c8eb9076625940fd8405134200b675889bc804b000401283a9010e1a1a012c02502a61c92012c0030002054c00b870f0e7207ec012896d0f6e20742ef802b00ae258a015c1fb000a156428285a9003e1d44315827b09e1009600181fb02a61c3c00283e1061a007c0128a071252291c07e8b4b103a33046a983b3035e17bc20288991356217c75883b0804b0c340fd83e1065612fa00fc0030876156428285a90ea2258432383b91f9617cc3958f570ef60df200bc00d0002074437b8686801b000c00b800103a21bdc00f86891672000c3f586670336108c14788810eb6137c20484c309d6113c029832705420e0442282f704e60b440068092803f1bdc019401783a2000437b80090159005600186d90f6e0d746608d3d17560c0418581af0af220bc79c4009851e13ac0cd85e70ab628a40154001800600540048683002e0f543d280010116054c40182cd0bbe1c1c00f8383005a133471686fd0e8d007e00180170012000404582cd0e0e1e941ea88030bbe0054341800500d207c40ea87771ee6164c3ef8e2d01ee2572000c017001200940008725003d00ce0028756803f1e941ea86870033000c0f9838300dd00060018005002a009439c86af002e002400c800102be3abc35c4001800600640028bc90f4a0d5421d803304fa000c19c8683099a3e1400080fd169e0e5c4b68e391b560c72000c00306721a0c2668f8500922ab471c842f00020e5c5238a530a0a007c5f28353022e087c2ab8431068e094a019c0030d0613347c2800517921e941aa87390876255448889c704ca2ab471c8055085e00044dd89bd0a0a007c6048be51a0a073408b88190aae21a42ef8e610825007e001806101da0d440a682b31b06056412584a68003000400f8c0917ca34140e68b2c804b1c9400a8017001200643438003099a0e0400d87a507aa001421d8881061a0fac0e481f7064a186c71682f904c200dc2c985df0f1a0dd403e854d07fa15d200bc07b002a00241f080170076011c0128041000626ac0e1896d0e2200ca020c003099a011c1f08c991c7233e4019c0330005009600180051332257401289b480771c94343803a807f0eac1d6803a802f000c00a8009000a0f840238bc9007e010426680170006243c4858e39006709440128f0b19c21a4c019401780061a0c0028bc9007e005c4d581c312da1c441288f0b01f217640fa4017808e33e4001800517920f8400b8c98808300141f08a1d1232266400b895c807f1c94343801903ba000c266830d110209d434180470e7200141f08041031e02cc0fb808905ae1b4417d8749081e00fc276831301aa07340d68ab88083000c266830d110200143418bc9008e1ce402089ab102e294c3d4804b0da2028c3a187cf0bfe11ba025c0030f520b5c167808901222f8402585210b89012e2ff86050a323152020c04719f2000c266830d110209d4002868317921ce41f08397102e26f43d480410da20bec1878743007e2e4438385df0f9e1712020c0030f520b5c167808901222f8402085c50f56019a020c5ff0c0a14645c8403f800613343418e2d070a184a01dc003061a22041c381f306f2063c0398089053a21140694015811e0052014c39b000500560048015005200ec65c800307aa0e0c00d80aa807707cc02f81888053002400a87250d0e074400182190a5607cc01487eb07e20ecc55180ac8053000c002838703360cc41f986250e4206ea00ac687000a002401485110aea00ec00a80950a2200546e3803f014a29b201fc0030f4a0f54002843b0cce1fac1f881c903ee079c1928727059a1d7c3fe87870f0a1f3c26184ef0bbe181c13385530122185409f83e70b46239201dc0290a22001401d83ad143a24a460f8015167100a601f8cb9000a00fc01487570f72010433380050702066c440828f0eb20d1c277403f801200a40c483d5007d01261cb896c807f199c3f583f103920c94393875f0ffa130c7124029800a)) (q (ReplayFast.packedGroup 5 0xeb41d58003000207ec00280070876170c1c4845d02ee3e741d98c95072e26444dd8c31042626f2004c3ad0006001c00880050002002413a80151436249c357860d00060f542a182fd06862f0c2fe821f0ffa10c4176401587aa0eac009c7eb0a850046003800904ea0e241d5815a80130eac004400f800a0f5429d400b866200140c784eb0d961d8409e83708013074400080070fd6002400583d516fe150a005c00703a20eb401840098cce066c14784a3110213ac0c780110bfa200c3c18654800f000c00083e100121a2c003800b001e1c3c04e80130612089c1c98de500860a143a3824f017200e42228d9513d20f343b681af1a79004e001800f0e1e09d43ca80050876054c50e81c30706271c3e18aa50fde03642ef89b2801f025c0a98a6d00061fac0a982010f2a003c4d58407138e1f0c00a400f8652000a005c003000e002413a8001000a002c39c86af004e000c005809d1d720ecc1d680030e7208043458275000a04cc67c801902e204140e2803c80170eac1d680030f6e1e5463580030fd6006c2a1852b196e0862003c00300121a2c13a8001000a002c21e801f0e721c3c357801306121d1436880c50116338c3ef8021000e16dc00740138006001421e868b0f2a054c4818a1d00262f7c0114013800601843878f07085e38d40098e3b1f0e283c78a402382a6373c00183e101b210f40028153143a0184481868b0e1e1ce43ca87f11a7a35342ef802b148e03f46268d45113a22845ff884f0e8e13440f1401f8002007c1d48001003e021c3e0401f800a09d40a98a6d0fd6005c0fd854309560f4c51484eb011203541f38080802f054c5ef400b80060014004800b002e1c3c3db8d3d0bda1e5475c809d07c20e5c542842f1c76347c50780450799005e1d583ad0006002413a87b70f2a000400b8c6b00371fac00a8542802f07ec25581d08017000c00487b70002002c69e83ad0756177c39c87d5004600ac754400b8756000c00587d500120004002843b002e29443d883ad03f6006c18c827b009a04c42d8834e803700141f081fb0656007c522401780061edc3ca87eb0a96005633383b307a628a43f884eb0635002e00480010016016c4d4400b8fd6002c001800d99c233e2005c3b30a95002600187950002001400a800b00121c3c341801712ba10bc68f800d1b29005e0048003070e006c341870f04021e540028f07002e10bc6908d1f13d236547c3866d0c720ecc1ad86bd07e6214417e84c71081005e01780028013074437b8009010a25b2004c3ab000608040a98009006e000c341870f0f2a00143db802512ba10bc6608d1f001b19b41ad89530706) (q (ReplayFast.packedGroup 4 0x54c001400180022d9a001c0030002365a001cb2300030004003800909c6000c00080090402001c002843b001a002c39c80110d5e004c00782130bf21ea42b0854d18be33143c487850a163e4c3f986bf0521004e00681d91355003e002809b000628740e1896d14a61c1c128800e80230004003804f0011002e001800508761ab40058011002626ac37b89a88027000c128801d0e0e003c00985f90f521584223854c8027294c37b8a508023074437b896c801b0004004800700220eac001803f00260ecc0068c9880270eb400186830e72080400283e10a86052417e83430bfa1ff4383874709860574317401187560eb4005820107c2170c10c8011031e0f5c286818b0b52291401489628023004c0e8400b8402066c1c381d100163222007c0030d121e5421784ff06b20d7c7d883b30ee60dcc3fe4009800e00040028009087a004400787390216005404680c512d900560a98bdf0029003e0088009000e000400f81d10dee003c4b6401180220ea40088009002d00460008009010e271c1c9800300021e540038005001210f40438903140e28744d58f9d138e35a400c80110ab601d200cc00307c20ecc0c7861d06be02cc12a8ea0802300040048087000e271c5368393006100261d6801100121ce400380010756005603880028023) (ReplayFast.packedGroup 0 0xed90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h26 h28 h30 h44 h50 h58 h60 h64 h90 h93 h122 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3259 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z803,Z4094,Z803,Z803⟩,(R u101 (R u65 Z1692 65) 101),Z2421⟩,⟨⟨Z191,Z3666,Z191,Z191⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1891 101),Z2647⟩,⟨⟨(R u26 Z460 26),Z3932,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1186,(R u57 Z2080 57),Z2800⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4008,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1425,(R u101 Z2307 101),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z865,Z4114,Z865,Z865⟩,Z1755,Z2465⟩,⟨⟨(R u71 Z320 71),Z3757,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1019,(R u101 Z1934 101),Z2683⟩,⟨⟨Z500,Z3952,Z500,Z500⟩,Z1217,Z2145,Z2834⟩,⟨⟨(R u7 Z710 7),Z4042,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u26 Z1512 26) 30),Z2340,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z88,Z3443,Z88,Z88⟩,⟨(R Z915 u90 90),(R Z4134 u50 50),(R Z915 u90 90),(R Z915 u90 90)⟩,Z1819,(R u121 Z2523 121)⟩,⟨⟨(R Z360 u136 136),Z3868,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u30 Z1094 30),(R u101 (R u71 Z2000 71) 101),(R u101 Z2732 101)⟩,⟨⟨Z538,Z3971,Z538,Z538⟩,(R u57 Z1250 57),(R (R Z2193 u44 44) u171 171),Z2875⟩,⟨⟨(R u71 Z748 71),(R (R Z4059 u50 50) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1565,Z2366,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z161,Z3608,Z161,Z161⟩,⟨Z948,(R Z4154 u50 50),Z948,Z948⟩,Z1861,Z2600⟩,⟨⟨(R u65 Z418 65),Z3914,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),Z2052,Z2780⟩,⟨⟨Z579,Z3989,Z579,Z579⟩,(R (R Z1364 u28 28) u155 155),Z2256,(R Z2910 u128 128)⟩,⟨⟨Z781,Z4077,Z781,Z781⟩,Z1606,Z2383,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4100,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1712,Z2432⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,Z998,(R u101 Z1898 101),(R u60 Z2655 60)⟩,⟨⟨Z473,Z3939,Z473,Z473⟩,Z1195,(R u121 Z2100 121),Z2807⟩,⟨⟨(R u30 Z671 30),Z4012,(R u30 Z671 30),(R u30 Z671 30)⟩,(R (R Z1444 u90 90) u124 124),(R u101 Z2316 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z876,Z4119,Z876,Z876⟩,Z1761,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z328 71),Z3774,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1023,(R u101 Z1938 101),Z2692⟩,⟨⟨Z514,Z3958,Z514,Z514⟩,Z1222,Z2158,Z2843⟩,⟨⟨(R u7 Z720 7),Z4046,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 (R u26 Z1517 26) 30),Z2344,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z4139,Z919,Z919⟩,(R (R Z1839 u44 44) u164 164),Z2573⟩,⟨⟨(R u71 Z364 71),Z3898,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1115,Z2025,(R u101 Z2742 101)⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,(R u121 Z1276 121),Z2201,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z758,(R Z4064 u93 93),Z758,Z758⟩,Z1571,Z2370,(R u121 Z3132 121)⟩⟩,⟨⟨⟨Z179,Z3632,Z179,Z179⟩,⟨Z956,Z4160,Z956,Z956⟩,Z1866,(R Z2616 u179 179)⟩,⟨⟨Z436,Z3918,Z436,Z436⟩,(R u71 Z1161 71),Z2056,Z2786⟩,⟨⟨Z595,Z3994,Z595,Z595⟩,Z1370,Z2264,(R u57 Z2921 57)⟩,⟨⟨Z788,Z4081,Z788,Z788⟩,Z1637,Z2392,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4105,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1735 u50 50),Z2450⟩,⟨⟨Z293,Z3745,Z293,Z293⟩,Z1004,(R u37 Z1906 37),(R u60 Z2665 60)⟩,⟨⟨Z484,(R Z3944 u93 93),Z484,Z484⟩,Z1201,Z2117,Z2813⟩,⟨⟨Z696,(R Z4034 u93 93),Z696,Z696⟩,(R u30 (R u26 Z1501 26) 30),Z2325,Z2999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,Z4123,Z894,Z894⟩,Z1787,(R Z2486 u128 128)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3817,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1056,Z1958,Z2700⟩,⟨⟨Z522,Z3963,Z522,Z522⟩,Z1226,(R Z2167 u122 122),Z2855⟩,⟨⟨(R Z728 u143 143),(R Z4051 u93 93),(R Z728 u143 143),(R Z728 u143 143)⟩,(R u30 Z1524 30),Z2353,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z4143,Z926,Z926⟩,Z1845,Z2586⟩,⟨⟨(R u71 Z369 71),Z3905,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1125,Z2030,Z2753⟩,⟨⟨Z551,Z3980,Z551,Z551⟩,(R u30 (R u26 Z1305 26) 30),Z2219,Z2892⟩,⟨⟨Z769,Z4068,Z769,Z769⟩,Z1584,Z2374,(R u121 Z3143 121)⟩⟩,⟨⟨⟨Z183,Z3644,Z183,Z183⟩,⟨Z966,Z4167,Z966,Z966⟩,Z1870,Z2630⟩,⟨⟨(R u26 Z450 26),Z3922,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1169 71),Z2060,Z2792⟩,⟨⟨Z599,Z4000,Z599,Z599⟩,Z1384,(R Z2273 u124 124),(R u57 Z2925 57)⟩,⟨⟨Z795,Z4085,Z795,Z795⟩,(R (R Z1656 u94 94) u128 128),Z2408,(R (R Z3233 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4109,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1751,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z304 7),Z3752,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1012,(R u37 Z1911 37),Z2676⟩,⟨⟨Z494,Z3948,Z494,Z494⟩,Z1210,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2824⟩,⟨⟨(R Z702 u94 94),Z4038,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1508 30),Z2333,(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z906,Z4129,Z906,Z906⟩,Z1813,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z341 7),Z3824,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨Z529,Z3967,Z529,Z529⟩,(R u57 (R u26 Z1242 26) 57),Z2183,Z2859⟩,⟨⟨(R u71 Z740 71),(R Z4055 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1558,Z2359,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z157,Z3524,Z157,Z157⟩,⟨Z940,Z4148,Z940,Z940⟩,Z1856,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z389 1),Z3909,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2048,Z2768⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z3985,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1355,Z2250,(R Z2906 u128 128)⟩,⟨⟨Z775,Z4072,Z775,Z775⟩,Z1589,Z2378,(R u30 Z3178 30)⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,Z973,(R u37 Z1885 37),Z2643⟩,⟨⟨(R u26 Z454 26),(R Z3927 u50 50),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1175 71),(R u57 Z2067 57),Z2796⟩,⟨⟨Z626,Z4004,Z626,Z626⟩,Z1390,(R u37 Z2278 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z799,Z4090,Z799,Z799⟩,(R u37 (R u1 Z1666 1) 37),Z2414,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3260 u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z804,Z4095,Z804,Z804⟩,(R u101 (R u65 Z1698 65) 101),Z2424⟩,⟨⟨Z247,Z3670,Z247,Z247⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1892 101),(R u60 Z2652 60)⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,Z1189,Z2086,Z2802⟩,⟨⟨Z652,Z4009,Z652,Z652⟩,Z1426,(R u101 Z2310 101),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z866 26),Z4115,(R u26 Z866 26),(R u26 Z866 26)⟩,Z1757,Z2472⟩,⟨⟨(R u71 Z321 71),Z3767,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1020,(R u101 Z1935 101),Z2685⟩,⟨⟨Z503,(R Z3954 u50 50),Z503,Z503⟩,Z1219,Z2148,Z2837⟩,⟨⟨(R u7 Z713 7),Z4043,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 (R u26 Z1513 26) 30),Z2341,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3445,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u90 90),Z4135,(R Z916 u90 90),(R Z916 u90 90)⟩,Z1822,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z361 71),Z3895,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,Z2011,(R u101 Z2734 101)⟩,⟨⟨Z540,Z3972,Z540,Z540⟩,(R u57 Z1251 57),(R (R Z2194 u44 44) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z749 71),(R Z4060 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1566,Z2367,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z162,Z3610,Z162,Z162⟩,⟨Z950,(R Z4156 u50 50),Z950,Z950⟩,Z1862,Z2606⟩,⟨⟨(R u65 Z424 65),Z3915,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),Z2053,Z2781⟩,⟨⟨Z588,Z3990,Z588,Z588⟩,(R (R Z1365 u28 28) u155 155),Z2258,(R Z2911 u128 128)⟩,⟨⟨Z782,Z4078,Z782,Z782⟩,(R u30 Z1608 30),Z2385,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),Z4102,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1723,Z2434⟩,⟨⟨Z288,Z3701,Z288,Z288⟩,Z999,(R u101 Z1899 101),(R u60 Z2656 60)⟩,⟨⟨Z477,Z3940,Z477,Z477⟩,Z1198,(R u121 Z2102 121),Z2808⟩,⟨⟨Z685,Z4013,Z685,Z685⟩,(R (R Z1446 u90 90) u124 124),(R u101 Z2317 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3384,(R Z61 u130 130),(R Z61 u130 130)⟩,⟨(R u26 Z878 26),(R Z4120 u50 50),(R u26 Z878 26),(R u26 Z878 26)⟩,Z1763,Z2483⟩,⟨⟨(R u71 Z330 71),Z3810,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u101 Z1939 101),(R Z2694 u124 124)⟩,⟨⟨Z515,Z3959,Z515,Z515⟩,Z1223,Z2161,Z2845⟩,⟨⟨(R u7 Z722 7),Z4048,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 (R u26 Z1518 26) 30),Z2345,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3471,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z4140,Z921,Z921⟩,(R (R Z1842 u44 44) u164 164),Z2579⟩,⟨⟨(R u71 Z366 71),Z3899,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1118,Z2026,(R u101 Z2745 101)⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,(R u121 Z1277 121),Z2214,Z2886⟩,⟨⟨Z762,Z4065,Z762,Z762⟩,Z1572,Z2371,(R u121 Z3136 121)⟩⟩,⟨⟨⟨Z180,Z3633,Z180,Z180⟩,⟨Z958,Z4161,Z958,Z958⟩,Z1867,(R Z2618 u179 179)⟩,⟨⟨Z440,Z3919,Z440,Z440⟩,(R u71 Z1163 71),Z2057,Z2788⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1375,Z2267,(R u57 Z2922 57)⟩,⟨⟨Z790,Z4082,Z790,Z790⟩,(R Z1653 u94 94),Z2394,Z3226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3321,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z845 65),Z4106,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1737 u50 50),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z295 u69 69),Z3746,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1008,(R u37 Z1907 37),Z2666⟩,⟨⟨(R Z487 u90 90),Z3945,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1203,Z2122,Z2815⟩,⟨⟨(R Z699 u94 94),Z4035,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 (R u26 Z1505 26) 30),Z2329,(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3390,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,Z4124,Z897,Z897⟩,Z1788,(R Z2487 u128 128)⟩,⟨⟨Z334,Z3820,Z334,Z334⟩,(R (R Z1070 u69 69) u93 93),(R u37 (R u7 Z1962 7) 37),(R u37 Z2703 37)⟩,⟨⟨Z523,(R Z3964 u93 93),Z523,Z523⟩,Z1227,(R Z2168 u122 122),Z2856⟩,⟨⟨(R u71 Z733 71),(R Z4052 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1553,Z2354,(R Z3050 u124 124)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z932,Z4145,Z932,Z932⟩,Z1846,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z370 71),Z3906,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),Z2031,Z2755⟩,⟨⟨Z557,Z3982,Z557,Z557⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2220,Z2895⟩,⟨⟨Z770,Z4069,Z770,Z770⟩,Z1585,Z2375,(R Z3155 u93 93)⟩⟩,⟨⟨⟨Z184,Z3645,Z184,Z184⟩,Z969,(R u37 Z1873 37),Z2639⟩,⟨⟨Z451,Z3923,Z451,Z451⟩,(R u71 Z1171 71),Z2061,Z2793⟩,⟨⟨Z609,(R Z4001 u93 93),Z609,Z609⟩,Z1386,(R Z2274 u124 124),(R u57 Z2926 57)⟩,⟨⟨Z796,Z4086,Z796,Z796⟩,(R Z1657 u128 128),Z2409,(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z4110,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1752,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z305 7),Z3753,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1014,(R u37 Z1913 37),Z2677⟩,⟨⟨Z496,Z3949,Z496,Z496⟩,Z1212,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2829⟩,⟨⟨(R Z703 u94 94),Z4039,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u30 Z1509 30),Z2335,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3425,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z4130,Z909,Z909⟩,Z1814,(R Z2511 u50 50)⟩,⟨⟨(R u7 Z342 7),Z3825,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1988 71) 101),(R u37 Z2714 37)⟩,⟨⟨Z531,Z3968,Z531,Z531⟩,(R u57 (R u26 Z1244 26) 57),Z2185,Z2862⟩,⟨⟨(R u71 Z742 71),(R Z4056 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1559,Z2361,(R u57 Z3111 57)⟩⟩,⟨⟨⟨Z158,Z3545,Z158,Z158⟩,⟨Z943,Z4151,Z943,Z943⟩,Z1857,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3910,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2049,Z2769⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z3986,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1358,Z2251,(R Z2907 u128 128)⟩,⟨⟨Z776,(R Z4073 u50 50),Z776,Z776⟩,Z1597,Z2380,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z188,Z3661,Z188,Z188⟩,Z982,(R u37 (R Z1888 u5 5) 37),Z2644⟩,⟨⟨Z455,(R Z3928 u50 50),Z455,Z455⟩,Z1177,(R u57 Z2070 57),Z2797⟩,⟨⟨Z629,Z4005,Z629,Z629⟩,Z1391,(R u37 Z2291 37),(R u121 Z2935 121)⟩,⟨⟨Z800,(R Z4091 u50 50),Z800,Z800⟩,(R u37 (R u1 Z1672 1) 37),Z2415,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3261 u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z806,Z4096,Z806,Z806⟩,(R u101 (R u65 Z1703 65) 101),Z2427⟩,⟨⟨Z264,Z3689,Z264,Z264⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1895 101),Z2653⟩,⟨⟨Z467,Z3936,Z467,Z467⟩,Z1193,(R u121 Z2093 121),Z2803⟩,⟨⟨(R u30 Z664 30),Z4010,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1428,(R u101 Z2311 101),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z869 26),Z4116,(R u26 Z869 26),(R u26 Z869 26)⟩,Z1758,Z2474⟩,⟨⟨(R u71 Z322 71),Z3769,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1021,(R u101 Z1936 101),Z2686⟩,⟨⟨Z509,Z3955,Z509,Z509⟩,Z1220,Z2154,Z2839⟩,⟨⟨(R u7 Z714 7),(R Z4044 u50 50),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1515 30),Z2342,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3446,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4136,Z917,Z917⟩,Z1825,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z362 71),Z3896,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,Z2022,(R u101 Z2736 101)⟩,⟨⟨Z541,Z3973,Z541,Z541⟩,(R u57 Z1253 57),(R (R Z2195 u44 44) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z751 71),(R Z4061 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1568,Z2368,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z163,Z3612,Z163,Z163⟩,⟨Z952,(R Z4157 u50 50),Z952,Z952⟩,Z1863,Z2613⟩,⟨⟨(R u65 Z427 65),Z3916,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1148 7),Z2054,Z2783⟩,⟨⟨Z593,Z3991,Z593,Z593⟩,(R (R Z1366 u28 28) u155 155),Z2260,(R u57 Z2919 57)⟩,⟨⟨Z785,Z4079,Z785,Z785⟩,(R u30 Z1609 30),Z2388,(R (R Z3209 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z833 u145 145),Z4103,(R Z833 u145 145),(R Z833 u145 145)⟩,Z1727,Z2435⟩,⟨⟨Z289,Z3742,Z289,Z289⟩,Z1000,(R u101 Z1901 101),Z2657⟩,⟨⟨Z479,Z3941,Z479,Z479⟩,Z1199,(R u121 Z2106 121),Z2810⟩,⟨⟨Z687,Z4015,Z687,Z687⟩,(R u30 Z1451 30),(R u101 Z2320 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u26 Z881 26),(R Z4121 u50 50),(R u26 Z881 26),(R u26 Z881 26)⟩,Z1765,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z331 71),Z3811,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1050,(R u101 Z1940 101),(R Z2697 u124 124)⟩,⟨⟨Z519,Z3960,Z519,Z519⟩,Z1224,(R Z2164 u122 122),Z2850⟩,⟨⟨(R u7 Z723 7),Z4049,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 (R u26 Z1519 26) 30),Z2346,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3472,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z922,(R Z4141 u50 50),Z922,Z922⟩,(R (R Z1843 u44 44) u164 164),Z2580⟩,⟨⟨(R u71 Z367 71),Z3900,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1123 u94 94),Z2028,(R u101 Z2746 101)⟩,⟨⟨Z547,Z3978,Z547,Z547⟩,(R (R Z1282 u90 90) u93 93),Z2217,Z2888⟩,⟨⟨Z765,Z4066,Z765,Z765⟩,Z1574,Z2372,(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z181,Z3635,Z181,Z181⟩,⟨Z961,Z4163,Z961,Z961⟩,Z1868,(R Z2619 u179 179)⟩,⟨⟨(R u26 Z443 26),Z3920,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1165 71),Z2058,Z2790⟩,⟨⟨Z597,Z3997,Z597,Z597⟩,Z1379,(R Z2270 u124 124),(R u57 Z2923 57)⟩,⟨⟨Z791,Z4083,Z791,Z791⟩,(R (R Z1654 u94 94) u128 128),Z2401,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4107,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1749,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R Z296 u69 69),Z3749,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1009,(R u37 Z1908 37),(R u60 Z2667 60)⟩,⟨⟨(R Z490 u90 90),Z3946,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1206,Z2126,Z2817⟩,⟨⟨Z700,Z4036,Z700,Z700⟩,(R u30 (R u26 Z1506 26) 30),Z2330,(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,Z4125,Z902,Z902⟩,Z1791,Z2488⟩,⟨⟨(R u7 Z339 7),Z3821,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1074 u69 69) u93 93),(R u37 (R u7 Z1971 7) 37),(R u37 Z2706 37)⟩,⟨⟨Z525,Z3965,Z525,Z525⟩,Z1228,(R Z2169 u122 122),Z2857⟩,⟨⟨(R u71 Z736 71),(R Z4053 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1554,Z2356,Z3105⟩⟩,⟨⟨⟨Z155,Z3505,Z155,Z155⟩,⟨Z935,Z4146,Z935,Z935⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨Z386,(R Z3907 u93 93),Z386,Z386⟩,(R Z1127 u94 94),Z2033,Z2757⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z3983 u93 93),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1341,Z2221,Z2898⟩,⟨⟨Z771,Z4070,Z771,Z771⟩,Z1586,Z2376,Z3158⟩⟩,⟨⟨⟨Z185,Z3647,Z185,Z185⟩,Z970,(R u37 Z1875 37),Z2641⟩,⟨⟨(R u26 Z452 26),Z3924,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1172 71),Z2062,Z2794⟩,⟨⟨(R Z620 u5 5),Z4002,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1388,(R Z2275 u124 124),(R u57 Z2927 57)⟩,⟨⟨Z797,Z4087,Z797,Z797⟩,(R (R Z1658 u94 94) u128 128),Z2411,(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z859,Z4112,Z859,Z859⟩,Z1753,Z2462⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3754,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1017,(R u101 Z1932 101),Z2679⟩,⟨⟨Z497,Z3950,Z497,Z497⟩,Z1213,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2832⟩,⟨⟨(R Z704 u94 94),Z4040,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1510 30),Z2336,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z911 u90 90),Z4131,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1817,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3854,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1091 30),(R u101 (R u71 Z1997 71) 101),(R u37 Z2716 37)⟩,⟨⟨Z532,Z3969,Z532,Z532⟩,(R u57 (R u26 Z1245 26) 57),Z2188,Z2863⟩,⟨⟨(R u71 Z745 71),(R Z4057 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1560,Z2362,(R u57 Z3112 57)⟩⟩,⟨⟨⟨Z159,Z3550,Z159,Z159⟩,⟨Z945,Z4152,Z945,Z945⟩,Z1858,(R Z2593 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3912,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1137 7),Z2050,(R Z2776 u50 50)⟩,⟨⟨Z573,Z3987,Z573,Z573⟩,(R (R Z1362 u28 28) u155 155),Z2253,Z2908⟩,⟨⟨Z777,Z4074,Z777,Z777⟩,Z1598,Z2381,Z3192⟩⟩,⟨⟨⟨Z189,Z3663,Z189,Z189⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1889 101),Z2645⟩,⟨⟨(R u26 Z456 26),Z3929,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1182,(R u57 Z2074 57),Z2798⟩,⟨⟨Z632,Z4006,Z632,Z632⟩,Z1392,(R Z2299 u173 173),(R u121 Z2936 121)⟩,⟨⟨Z801,(R Z4092 u50 50),Z801,Z801⟩,(R u37 (R u1 Z1677 1) 37),Z2418,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3262 u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,Z4099,Z811,Z811⟩,(R u101 (R u65 Z1704 65) 101),Z2430⟩,⟨⟨(R Z272 u5 5),Z3690,(R Z272 u5 5),(R Z272 u5 5)⟩,Z997,(R u101 Z1896 101),Z2654⟩,⟨⟨Z470,Z3938,Z470,Z470⟩,Z1194,(R u121 Z2096 121),Z2806⟩,⟨⟨(R u30 Z668 30),(R Z4011 u50 50),(R u30 Z668 30),(R u30 Z668 30)⟩,Z1437,(R u101 Z2313 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z875 26),Z4117,(R u26 Z875 26),(R u26 Z875 26)⟩,Z1760,Z2479⟩,⟨⟨(R u71 Z327 71),Z3771,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1022,(R u101 Z1937 101),Z2689⟩,⟨⟨Z512,Z3956,Z512,Z512⟩,Z1221,Z2156,Z2841⟩,⟨⟨(R u7 Z716 7),Z4045,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1516 30),Z2343,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3469,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z918,Z4138,Z918,Z918⟩,Z1831,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z363 71),Z3897,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1114,Z2023,(R u101 Z2740 101)⟩,⟨⟨Z544,(R Z3974 u50 50),Z544,Z544⟩,(R u57 Z1254 57),Z2198,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z754,(R Z4063 u93 93),Z754,Z754⟩,Z1569,Z2369,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z164,Z3613,Z164,Z164⟩,⟨Z954,Z4158,Z954,Z954⟩,Z1865,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z430 65),Z3917,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1149 7),Z2055,Z2784⟩,⟨⟨Z594,(R Z3993 u50 50),Z594,Z594⟩,Z1369,Z2262,(R u57 Z2920 57)⟩,⟨⟨Z787,Z4080,Z787,Z787⟩,Z1614,Z2389,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4104,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1730,Z2439⟩,⟨⟨Z290,Z3743,Z290,Z290⟩,Z1001,(R u101 (R Z1904 u69 69) 101),(R u60 Z2664 60)⟩,⟨⟨Z481,Z3943,Z481,Z481⟩,Z1200,(R u121 Z2109 121),Z2811⟩,⟨⟨Z693,Z4016,Z693,Z693⟩,(R Z1473 u157 157),(R u101 Z2322 101),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3386,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z891,Z4122,Z891,Z891⟩,Z1773,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z332 71),Z3813,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1053,Z1957,(R Z2698 u124 124)⟩,⟨⟨Z520,Z3961,Z520,Z520⟩,Z1225,(R Z2166 u122 122),Z2853⟩,⟨⟨(R u7 Z725 7),(R Z4050 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1520 30),Z2348,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3475,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z4142,Z924,Z924⟩,(R (R Z1844 u44 44) u164 164),Z2583⟩,⟨⟨(R u71 Z368 71),Z3902,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1124 u94 94),Z2029,Z2748⟩,⟨⟨Z548,Z3979,Z548,Z548⟩,(R u30 (R u26 Z1293 26) 30),Z2218,Z2889⟩,⟨⟨Z768,Z4067,Z768,Z768⟩,Z1577,Z2373,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z182,Z3641,Z182,Z182⟩,⟨Z964,Z4164,Z964,Z964⟩,Z1869,Z2627⟩,⟨⟨Z444,Z3921,Z444,Z444⟩,(R u71 Z1167 71),Z2059,Z2791⟩,⟨⟨Z598,Z3998,Z598,Z598⟩,Z1381,(R Z2272 u124 124),(R u57 Z2924 57)⟩,⟨⟨Z794,Z4084,Z794,Z794⟩,(R (R Z1655 u94 94) u128 128),Z2404,(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4108 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1750,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z298 u69 69),Z3750,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1011,(R u37 Z1910 37),Z2674⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,Z1209,Z2135,Z2821⟩,⟨⟨(R Z701 u94 94),Z4037,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 (R u26 Z1507 26) 30),Z2332,(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,Z4128,Z903,Z903⟩,Z1799,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z340 7),Z3823,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1075 u69 69) u93 93),(R u37 (R u7 Z1973 7) 37),(R u37 Z2708 37)⟩,⟨⟨Z526,Z3966,Z526,Z526⟩,(R u57 (R u26 Z1239 26) 57),Z2170,Z2858⟩,⟨⟨(R u71 Z739 71),(R Z4054 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1557,Z2358,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z156,Z3519,Z156,Z156⟩,⟨Z938,(R Z4147 u50 50),Z938,Z938⟩,Z1852,Z2590⟩,⟨⟨Z387,(R Z3908 u93 93),Z387,Z387⟩,(R Z1128 u94 94),Z2034,Z2767⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z3984,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1353,Z2222,Z2904⟩,⟨⟨Z773,Z4071,Z773,Z773⟩,Z1588,Z2377,(R u30 Z3167 30)⟩⟩,⟨⟨⟨Z186,Z3649,Z186,Z186⟩,Z971,(R u37 Z1876 37),Z2642⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,(R u71 Z1174 71),Z2064,Z2795⟩,⟨⟨(R Z621 u5 5),Z4003,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1389,Z2276,(R u57 Z2928 57)⟩,⟨⟨Z798,Z4088,Z798,Z798⟩,Z1659,Z2412,(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z4113,Z864,Z864⟩,Z1754,Z2463⟩,⟨⟨(R u71 Z319 71),Z3756,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1018,(R u101 Z1933 101),Z2680⟩,⟨⟨Z499,Z3951,Z499,Z499⟩,Z1215,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2833⟩,⟨⟨Z705,Z4041,Z705,Z705⟩,(R u30 (R u26 Z1511 26) 30),Z2339,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3430,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z912 u90 90),Z4132,(R Z912 u90 90),(R Z912 u90 90)⟩,Z1818,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1093 30),(R u101 (R u71 Z1999 71) 101),(R u101 Z2729 101)⟩,⟨⟨Z535,Z3970,Z535,Z535⟩,(R u57 Z1248 57),(R (R Z2191 u44 44) u171 171),Z2869⟩,⟨⟨(R u71 Z746 71),(R Z4058 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1564,Z2365,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z160,Z3599,Z160,Z160⟩,⟨Z947,(R Z4153 u50 50),Z947,Z947⟩,Z1859,Z2594⟩,⟨⟨(R u65 Z415 65),Z3913,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2051,(R Z2778 u50 50)⟩,⟨⟨Z577,Z3988,Z577,Z577⟩,(R (R Z1363 u28 28) u155 155),Z2254,(R Z2909 u128 128)⟩,⟨⟨Z779,Z4075,Z779,Z779⟩,(R Z1605 u93 93),Z2382,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨Z190,Z3665,Z190,Z190⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1890 101),Z2646⟩,⟨⟨(R u26 Z459 26),Z3930,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1183,(R u57 Z2076 57),Z2799⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4007,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,Z1393,(R u101 Z2304 101),(R u121 Z2937 121)⟩,⟨⟨Z802,Z4093,Z802,Z802⟩,(R u37 (R u1 Z1678 1) 37),Z2420,(R Z3258 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
