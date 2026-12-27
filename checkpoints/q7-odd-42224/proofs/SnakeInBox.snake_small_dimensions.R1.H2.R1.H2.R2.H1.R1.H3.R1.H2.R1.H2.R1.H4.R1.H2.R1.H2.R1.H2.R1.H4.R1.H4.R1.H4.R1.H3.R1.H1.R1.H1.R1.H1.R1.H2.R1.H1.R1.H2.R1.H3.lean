import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085063) (lf 57349) (lf 57349)) (lf 2885984291) (lf 1630279) (lf 136905372803301)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 1053937981860438178) (lf 778319) (lf 110621361574202983892762670)) (node (node (lf 99516071190675) (lf 12482797626) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607889) (lf 136903762043081) (lf 141304359002353)) (node (node (lf 88521223397517) (lf 14228774996) (lf 88521223397517) (lf 88521223397517)) (lf 69823350956063) (lf 141302345490593) (lf 3326247))) (node (node (node (lf 873787397950718084) (lf 647175) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369281699) (lf 468418346611163144) (lf 15906726059)) (node (node (lf 1433759) (lf 105564659515436) (lf 1433759) (lf 1433759)) (lf 6936768500368374268044) (lf 132505178579089) (lf 508967238281003088)) (node (node (lf 1237015) (lf 109964048269376) (lf 1237015) (lf 1237015)) (lf 103366241058964) (lf 423388948615282714) (lf 141303956119745)) (node (node (lf 4228112411) (lf 17047347326) (lf 4228112411) (lf 4228112411)) (lf 140200551866551) (lf 1876069) (lf 3195205))) (node (node (node (lf 13221798021) (lf 16643981319) (lf 13221798021) (lf 13221798021)) (lf 11745419427) (lf 745539) (lf 68726792233005)) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (lf 11879702699) (lf 50583239802948) (lf 6577340466)) (node (node (lf 13745439023113) (lf 1597519) (lf 13745439023113) (lf 13745439023113)) (lf 1531963) (lf 68725718491165) (lf 3178761)) (node (node (lf 18144022470681) (lf 126458870415456) (lf 18144022470681) (lf 18144022470681)) (lf 9445602264933595480224) (lf 1892455) (lf 3195219))) (node (node (node (lf 10268778629) (lf 13892780056) (lf 10268778629) (lf 10268778629)) (lf 1908913) (lf 6241787981) (lf 139104127590573)) (node (node (lf 1220629) (lf 12886392896) (lf 1220629) (lf 1220629)) (lf 11215908654132681342992) (lf 51682885550102) (lf 8389492828)) (node (node (lf 10404368998033204142098) (lf 16912449603) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 123710025195679) (lf 3277079)) (node (node (lf 87046201075363972919820304) (lf 139654083887216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 97926681079912863791333380) (lf 62129454243913) (lf 3244397)))) (node (node (node (node (lf 155655) (lf 1490951) (lf 155655) (lf 155655)) (lf 11476983971) (lf 98531217821735768159698950) (lf 15638241481)) (node (node (lf 647185) (lf 116558702215196) (lf 647185) (lf 647185)) (lf 59926672416811) (lf 1827023) (lf 132507192058031)) (node (node (lf 117110136283283) (lf 13893058618) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 123709622493337) (lf 141304358969569)) (node (node (lf 103914654638221) (lf 15034081376) (lf 103914654638221) (lf 103914654638221)) (lf 11732696719070832476190) (lf 1153045214564909264) (lf 3178801))) (node (node (node (lf 4630585349) (lf 14227767303) (lf 4630585349) (lf 4630585349)) (lf 12148121765) (lf 128107668906183) (lf 1941613)) (node (node (lf 2214731789) (lf 11543371820) (lf 2214731789) (lf 2214731789)) (lf 8707709974640019669132) (lf 132506252353681) (lf 508966138500743216)) (node (node (lf 10256777031044682629126) (lf 117660629778496) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581239) (lf 53332555817045) (lf 9482770506747171569856)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (lf 9371806279240076607646) (lf 59930162274341) (lf 3227975))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 15503581351) (lf 1695949) (lf 139104396091627)) (node (node (lf 1204243) (lf 12080242740) (lf 1204243) (lf 1204243)) (lf 16040452267) (lf 119311307415701) (lf 2072811)) (node (node (lf 17593863946260) (lf 14362001475) (lf 17593863946260) (lf 17593863946260)) (lf 105015911211163) (lf 1826911) (lf 3326217)) (node (node (lf 53328528793625) (lf 139653010145376) (lf 53328528793625) (lf 53328528793625)) (lf 680003) (lf 495453140528185382) (lf 3195229))) (node (node (node (lf 13490135177) (lf 125354526933016) (lf 13490135177) (lf 13490135177)) (lf 32438613270563) (lf 6241755149) (lf 8855504637150434525356)) (node (node (lf 46732801122323) (lf 1491023) (lf 46732801122323) (lf 46732801122323)) (lf 106114751783085) (lf 122060287959238) (lf 140754468831420)) (node (node (lf 120407194837147) (lf 13422420040) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472861) (lf 140202699612375) (lf 3277083)) (node (lf 123708011454623) (lf 112713432342661) (lf 66527500738633) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 12885426183) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 8486466157489704943750) (lf 16712016073)) (node (node (lf 647215) (lf 126454307012636) (lf 647215) (lf 647215)) (lf 486415151055323172) (lf 62128917192777) (lf 9372026984762365821102)) (node (node (lf 117110136316053) (lf 125356808634426) (lf 117110136316053) (lf 117110136316053)) (lf 3557179428) (lf 123709622395033) (lf 141304224751857)) (node (node (lf 846764701413228692) (lf 15436734566) (lf 846764701413228692) (lf 846764701413228692)) (lf 140200686117051) (lf 9445746397715736690848) (lf 3326257))) (node (node (node (lf 4630814725) (lf 15033171975) (lf 4630814725) (lf 4630814725)) (lf 15369412773) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 5435957257) (lf 125355869110316) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 5704933395) (lf 9445818464107210014896)) (node (node (lf 100615985488019) (lf 131954281152576) (lf 100615985488019) (lf 100615985488019)) (lf 16711606425) (lf 68725718605853) (lf 3187075)) (node (node (lf 14966595743) (lf 139652204838996) (lf 14966595743) (lf 14966595743)) (lf 4362584096) (lf 486445941139210276) (lf 3244363))) (node (node (node (lf 1237127) (lf 98966247473176) (lf 1237127) (lf 1237127)) (lf 8486322024707295297670) (lf 1794255) (lf 139104127639725)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 14295793812) (lf 2089179)) (node (node (lf 88520954929301) (lf 15301640259) (lf 88520954929301) (lf 88520954929301)) (lf 106115557187757) (lf 69825498701855) (lf 3244303)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 1613893) (lf 1071984270166769830) (lf 3342685))) (node (node (node (lf 9887797121270329483268) (lf 138548666662936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218878664867) (lf 14027432077) (lf 69826572574827)) (node (node (lf 46730922074117) (lf 15033876576) (lf 46730922074117) (lf 46730922074117)) (lf 12953460909) (lf 122060220711062) (lf 8523726910)) (node (node (lf 981886983952621714) (lf 123158724870216) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905906333) (lf 53332690051105) (lf 3277089)) (node (lf 123705863938193) (lf 125908377247941) (lf 128108608659657) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 10773132750418740527108) (lf 44535120437257) (lf 7315742763)) (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 95119232770189) (lf 101553901283135817486237712) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 138550948364346) (lf 117110136283269) (lf 117110136283269)) (lf 3557064724) (lf 6376104027) (lf 141304224686273)) (node (node (lf 2214846491) (lf 16644694136) (lf 2214846491) (lf 2214846491)) (lf 140200686117039) (lf 6778806307) (lf 3277119))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 630851) (lf 68727060930637)) (node (node (lf 9731940489) (lf 138550008840236) (lf 9731940489) (lf 9731940489)) (lf 7449468971) (lf 102157552558725185994768402) (lf 9445818463007429755056)) (node (node (lf 7896026202252887867526) (lf 13422362691) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1581209) (lf 68725987057741) (lf 3285391)) (node (node (lf 14966579351) (lf 136353804124246) (lf 14966579351) (lf 14966579351)) (lf 12953575585) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 40133852209157) (lf 10201096216) (lf 40133852209157) (lf 40133852209157)) (lf 1450149) (lf 1925339) (lf 139104396091597)) (node (node (lf 10134659219) (lf 136351522422836) (lf 10134659219) (lf 10134659219)) (lf 62126769446959) (lf 52232641372183) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 16107044931) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3178773)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 55530236715013) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 95118293049477) (lf 12215091228) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 1062963875027648652) (lf 69826438324327)) (node (node (lf 46732801122309) (lf 16644489336) (lf 46732801122309) (lf 46732801122309)) (lf 132504104607917) (lf 119311441764505) (lf 17114718431)) (node (node (lf 51129505521685) (lf 136352864600136) (lf 51129505521685) (lf 51129505521685)) (lf 35738356244527) (lf 53332622835744) (lf 3309861)) (node (lf 7084274890716363292816) (lf 7822338331541218279556) (lf 16175145191) (lf 10200743943))))) (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 155653) (lf 155653)) (lf 3422855203) (lf 56630687899719) (lf 132506789388489)) (node (node (lf 139271) (lf 109961632350236) (lf 139271) (lf 139271)) (lf 1053944579064430763) (lf 909391) (lf 132507192090855)) (node (node (lf 117108257235091) (lf 13087752250) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 119311441666201) (lf 141304359002337)) (node (node (lf 86322065875085) (lf 14362001487) (lf 86322065875085) (lf 86322065875085)) (lf 69823216705583) (lf 141302345441489) (lf 3162411))) (node (node (node (lf 1089541) (lf 1695751) (lf 1089541) (lf 1089541)) (lf 99517413499043) (lf 468418346611146760) (lf 1958123)) (node (node (lf 1695903) (lf 11543273516) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 132506252353737) (lf 508967238281003056)) (node (node (lf 47830433718291) (lf 12885549120) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 1827035) (lf 141303419248833)) (node (node (lf 6375596059) (lf 117661971955796) (lf 6375596059) (lf 6375596059)) (lf 140200551833775) (lf 59930162520101) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 16644104312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282290339) (lf 876611) (lf 110016382146554406048989228)) (node (node (lf 11879587985) (lf 12080144436) (lf 11879587985) (lf 11879587985)) (lf 12819243183) (lf 50583239802900) (lf 2039929)) (node (node (lf 18143619768329) (lf 1695939) (lf 18143619768329) (lf 18143619768329)) (lf 34088820293674) (lf 105180088500219139439820828) (lf 3211529)) (node (node (lf 35736342749213) (lf 131956428636256) (lf 35736342749213) (lf 35736342749213)) (lf 1597507) (lf 495453140528414790) (lf 3227987))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881714614408) (lf 6241755205) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 1491011) (lf 29138736029715) (lf 29138736029715)) (lf 11216124826914795126800) (lf 122610110881991) (lf 8389492828)) (node (node (lf 10404369013426501148690) (lf 16913031292) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472885) (lf 140202833862871) (lf 3326231)) (node (node (lf 106113677910173) (lf 138555109113976) (lf 106113677910173) (lf 106113677910173)) (lf 97926681115943859833552900) (lf 66527500755017) (lf 3309933)))) (node (node (node (node (lf 286739) (lf 1491079) (lf 286739) (lf 286739)) (lf 93469629776035) (lf 127008023060679) (lf 136905372803273)) (node (node (lf 253959) (lf 117658213859356) (lf 253959) (lf 253959)) (lf 59926403964965) (lf 1958095) (lf 140203907735727)) (node (node (lf 86321931657349) (lf 116560715481146) (lf 86321931657349) (lf 86321931657349)) (lf 3959840787) (lf 136903762026697) (lf 141304358904033)) (node (node (lf 103914386137229) (lf 15301640271) (lf 103914386137229) (lf 103914386137229)) (lf 106115691405495) (lf 1013431976446263456) (lf 3244337))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (lf 11611185285) (lf 119311039013061) (lf 62129722712165)) (node (node (lf 3288473613) (lf 13892943916) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 141303419314385)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (lf 12953510041) (lf 68725987057755) (lf 9482770504547611443392)) (node (node (lf 10805829787) (lf 131955623329876) (lf 10805829787) (lf 10805829787)) (lf 1581121) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 15503646887) (lf 1679555) (lf 132507057873069)) (node (node (lf 1543675923) (lf 13893009460) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 14497259716) (lf 2072795)) (node (node (lf 13745371906056) (lf 14362894422) (lf 13745371906056) (lf 13745371906056)) (lf 12819325083) (lf 53332690034775) (lf 3244301)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 811075) (lf 495452590436827174) (lf 3244381))) (node (node (node (lf 7379382255801213173892) (lf 126454038577176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 7315496973) (lf 9298240007368015970476)) (node (node (lf 29139004497941) (lf 1695926) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849709) (lf 999917878962077846) (lf 2089087)) (node (node (lf 102814874558611) (lf 13893173320) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 9371954918371161129118) (lf 3326235)) (node (lf 106113677893785) (lf 125908377215173) (lf 66528037642313) (lf 3244399)))) (node (node (node (node (lf 1204357) (lf 12886007872) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 1646665) (lf 1925227)) (node (node (lf 9961593105864873607174) (lf 131951865233436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3984712917445207425036) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 99516339626117) (lf 126456320278586) (lf 99516339626117) (lf 99516339626117)) (lf 3557179412) (lf 9150562459341049888920) (lf 141304224751841)) (node (node (lf 846764701413228684) (lf 16107044943) (lf 846764701413228684) (lf 846764701413228684)) (lf 106115691372719) (lf 1153045214162190496) (lf 3162431))) (node (node (node (lf 9463472261) (lf 15033491552) (lf 9463472261) (lf 9463472261)) (lf 15369281669) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 3288604689) (lf 126455380754476) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 6107619411) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 136352327729216) (lf 118209782145171) (lf 118209782145171)) (lf 1581237) (lf 53332555767885) (lf 3195139)) (node (node (lf 10671579287) (lf 123159664394326) (lf 10671579287) (lf 10671579287)) (lf 35738289045536) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 1368199) (lf 12215058456) (lf 1368199) (lf 1368199)) (lf 1368229) (lf 1925327) (lf 139104396091621)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 118761551593620) (lf 2089147)) (node (node (lf 10805780631) (lf 15302418532) (lf 10805780631) (lf 10805780631)) (lf 106115557187741) (lf 69825364451415) (lf 3260687)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 55530505183301) (lf 127558852591782) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 139648178307096) (lf 95117487743109) (lf 95117487743109)) (lf 102816082665643) (lf 15906480325) (lf 69826572574823)) (node (node (lf 46732801155093) (lf 15302312036) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 123709622509781) (lf 8523595838)) (node (node (lf 1286173) (lf 125357748158536) (lf 1286173) (lf 1286173)) (lf 7084401006900703232156) (lf 53332555735073) (lf 3178789)) (node (lf 123708011454621) (lf 117111747289221) (lf 15638257893) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 468418346611163204) (lf 7449960547)) (node (node (lf 1695889) (lf 98967589650476) (lf 1695889) (lf 1695889)) (lf 130303739125901) (lf 101553901350691461298487312) (lf 62129856946225)) (node (node (lf 6641530511650192507012) (lf 139650460008506) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058197) (lf 6241869907) (lf 141304224555201)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 7181492323) (lf 3326271))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 745549) (lf 68727060930605)) (node (node (lf 10805715085) (lf 139649520484396) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 1744981) (lf 811091)) (node (node (lf 7896026205551489900678) (lf 13423370312) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 2040001) (lf 68725987057693) (lf 3293443)) (node (node (lf 14966841503) (lf 138552827412566) (lf 14966841503) (lf 14966841503)) (lf 17248559295) (lf 127558718357668) (lf 3293521))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 1351817) (lf 1053962173398220994) (lf 139104396091565)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (lf 35737416605713) (lf 51682885648454) (lf 8389492828)) (node (node (lf 1269787) (lf 16107724912) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 105785658223678075989245982) (lf 3227925)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 55531042086981) (lf 66527500755045) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 102265050841116) (lf 112711552966797) (lf 112711552966797)) (lf 102816082649251) (lf 1695823) (lf 69826438291503)) (node (node (lf 83418980732527781374738436) (lf 16912924796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030833297) (lf 123709622509769) (lf 17114718399)) (node (node (lf 144131132739452940) (lf 138551887888456) (lf 144131132739452940) (lf 144131132739452940)) (lf 35738356244511) (lf 53332488618016) (lf 3211559)) (node (lf 8265006124671624741008) (lf 8412634141899923931268) (lf 136904835915977) (lf 10201653272))))) (node (node (node (node (node (lf 286725) (lf 12080021511) (lf 286725) (lf 286725)) (lf 6644080675) (lf 98530627489893313900199942) (lf 16175145189)) (node (node (lf 253969) (lf 10469629980) (lf 253969) (lf 253969)) (lf 1053944579064422562) (lf 1712335) (lf 140203907735787)) (node (node (lf 99516339626131) (lf 109963645616186) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 123709622493385) (lf 141304359002305)) (node (node (lf 88521223348365) (lf 14362992726) (lf 88521223348365) (lf 88521223348365)) (lf 69823216705567) (lf 123709622460577) (lf 3309867))) (node (node (node (lf 1409359877) (lf 1105999) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 119310502125765) (lf 16040943787)) (node (node (lf 927837191354318982) (lf 13087637548) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 123709085524113) (lf 508967238280806448)) (node (node (lf 47830836387863) (lf 13893107776) (lf 47830836387863) (lf 47830836387863)) (lf 1499317) (lf 14967070875) (lf 9482770506747171700960)) (node (node (lf 4228112407) (lf 123159530176596) (lf 4228112407) (lf 4228112407)) (lf 140200551833759) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 1105927) (lf 16912449543) (lf 1105927) (lf 1105927)) (lf 15503515811) (lf 876635) (lf 110016824868412175078228012)) (node (node (lf 14027071633) (lf 13087703092) (lf 14027071633) (lf 14027071633)) (lf 16040468655) (lf 46734747664404) (lf 140754200363224)) (node (node (lf 18143619751945) (lf 14227767363) (lf 18143619751945) (lf 18143619751945)) (lf 34088820293658) (lf 105181121531399715726917660) (lf 3227913)) (node (node (lf 53328528793629) (lf 136354475212896) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 495453140528414758) (lf 3277139))) (node (node (node (lf 13490004101) (lf 117657945423896) (lf 13490004101) (lf 13490004101)) (lf 1400875) (lf 7315497029) (lf 139104127393965)) (node (node (lf 46730922074131) (lf 1597622) (lf 46730922074131) (lf 46730922074131)) (lf 91882494649641645491191824) (lf 122610110881943) (lf 17249050861)) (node (node (lf 87421711769747) (lf 17046683715) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 123710025162911) (lf 3195163)) (node (node (lf 123705863954589) (lf 139654620758136) (lf 123705863954589) (lf 123705863954589)) (lf 117111747322053) (lf 66528037642341) (lf 3342701)))) (node (node (node (node (lf 548899) (lf 12482723847) (lf 548899) (lf 548899)) (lf 1351717) (lf 7896134315035445444742) (lf 16712081641)) (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (lf 59926672416805) (lf 1712209) (lf 140203773485287)) (node (node (lf 99516339658901) (lf 117660227125306) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 119311307448473) (lf 141304358904001)) (node (node (lf 6936696433977169445004) (lf 15302516836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691405487) (lf 1153045214564909216) (lf 3260721))) (node (node (node (lf 2483200005) (lf 14362001415) (lf 2483200005) (lf 2483200005)) (lf 15369347237) (lf 128107668906181) (lf 68727060930667)) (node (node (lf 2214731785) (lf 116559775957036) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 5839167571) (lf 141303419314353)) (node (node (lf 118208171548823) (lf 125357211287616) (lf 118208171548823) (lf 118208171548823)) (lf 1499289) (lf 68725718605909) (lf 9482761497348356702400)) (node (node (lf 10805829783) (lf 136353669906516) (lf 10805829783) (lf 10805829783)) (lf 35738356162593) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (lf 127005875298467) (lf 1794253) (lf 139104127639781)) (node (node (lf 1812111379) (lf 116560312827956) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 14497259668) (lf 2072763)) (node (node (lf 17593863946248) (lf 15033172035) (lf 17593863946248) (lf 17593863946248)) (lf 12550758555) (lf 69825498701915) (lf 3162383)) (node (node (lf 35736342732825) (lf 131956697071716) (lf 35736342732825) (lf 35736342732825)) (lf 1614019) (lf 130857454854342) (lf 3277149))) (node (node (node (lf 24740957921293) (lf 131951596797976) (lf 24740957921293) (lf 24740957921293)) (lf 10994736874783114616866) (lf 14027432133) (lf 1957999)) (node (node (lf 46731190542357) (lf 14228570196) (lf 46731190542357) (lf 46731190542357)) (lf 16174686383) (lf 122060287959190) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 116561655005256) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 9371950412022486253726) (lf 3178785)) (node (lf 123705863938201) (lf 117111478853765) (lf 132506789404901) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 548871) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 40136939708425) (lf 7449976939)) (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (lf 486415151055273996) (lf 62127843385361) (lf 1974385)) (node (node (lf 117108525670533) (lf 131953878499386) (lf 117108525670533) (lf 117108525670533)) (lf 29140413874196) (lf 9150593986187843141784) (lf 141304224751809)) (node (node (lf 846763051944411276) (lf 16107823216) (lf 846763051944411276) (lf 846763051944411276)) (lf 106115691372703) (lf 6913040483) (lf 3211583))) (node (node (node (lf 10000343173) (lf 15301640199) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 5436088337) (lf 131952938975276) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 5839151123) (lf 9445818464107209818288)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 1482905) (lf 68725987057749) (lf 3227907)) (node (node (lf 12819095707) (lf 126458199326806) (lf 12819095707) (lf 12819095707)) (lf 4362469408) (lf 129757943210180) (lf 3293515))) (node (node (node (lf 1630343) (lf 102264782405656) (lf 1630343) (lf 1630343)) (lf 1450151) (lf 1794243) (lf 132507057823949)) (node (node (lf 3422740499) (lf 126455917625396) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 1761367) (lf 1925307)) (node (node (lf 10268876937) (lf 15435874371) (lf 10268876937) (lf 10268876937)) (lf 139101174472891) (lf 69825364418591) (lf 3293455)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 55531042054213) (lf 130857387475110) (lf 3244383))) (node (node (node (lf 95118293082253) (lf 94568469331996) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431523) (lf 13758931085) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 15436529766) (lf 29139004465157) (lf 29139004465157)) (lf 16174686381) (lf 119311441764553) (lf 69826371108926)) (node (node (lf 18143888236565) (lf 126457259802696) (lf 18143888236565) (lf 18143888236565)) (lf 9298023808194401697964) (lf 53332622934096) (lf 3195173)) (node (lf 123705863905425) (lf 125907840311429) (lf 136905372803303) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 13422362631) (lf 1597587) (lf 1597587)) (lf 11611185315) (lf 360328107062231048) (lf 7449960491)) (node (node (lf 1302663) (lf 12215222316) (lf 1302663) (lf 1302663)) (lf 103915728511117) (lf 132505178579145) (lf 62129722695729)) (node (node (lf 7822230218758660702340) (lf 12885450816) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12148056213) (lf 6241869851) (lf 141303956250849)) (node (node (lf 6375612447) (lf 16913129596) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 6913024035) (lf 3350935))) (node (node (node (lf 11074183301) (lf 16107044871) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 745551) (lf 68726792429645)) (node (node (lf 14026940557) (lf 12215287860) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 51132995624981) (lf 811059)) (node (node (lf 1253401) (lf 647235) (lf 1253401) (lf 1253401)) (lf 2039961) (lf 68725718556749) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 139652339056726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197728433) (lf 129757741613220) (lf 3342673))) (node (node (node (lf 9739988966106397196292) (lf 109961363914776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1908901) (lf 1679437) (lf 132507057627309)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 51682885648406) (lf 1024108)) (node (node (lf 50031738707987) (lf 16643981379) (lf 50031738707987) (lf 50031738707987)) (lf 103916399599773) (lf 123710025195735) (lf 3211543)) (node (node (lf 53330676293649) (lf 136355548954736) (lf 53330676293649) (lf 53330676293649)) (lf 55531042021381) (lf 57731273498697) (lf 3162467))) (node (node (node (lf 774704907479523460) (lf 105563585773596) (lf 774704907479523460) (lf 774704907479523460)) (lf 129205167055019) (lf 663631) (lf 110620845065368920025317422)) (node (node (lf 83418980840616371454885892) (lf 17047142526) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16174817457) (lf 136904298930391) (lf 17114587327)) (node (node (lf 414348759850450956) (lf 139651399532616) (lf 414348759850450956) (lf 414348759850450956)) (lf 69823350956091) (lf 123710025179297) (lf 3227943)) (node (lf 1335331) (lf 8412670170696942895236) (lf 16712016103) (lf 10469212167))))) (node (node (node (node (node (lf 548869) (lf 12080701492) (lf 548869) (lf 548869)) (lf 11476967587) (lf 98531217785703672605851654) (lf 16712016101)) (node (node (lf 385041) (lf 13892812828) (lf 385041) (lf 385041)) (lf 1417261) (lf 1695943) (lf 140203907735783)) (node (node (lf 117108525670547) (lf 12482895930) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 136904298930389) (lf 141304358969585)) (node (node (lf 103914654638229) (lf 15033172047) (lf 103914654638229) (lf 103914654638229)) (lf 11732417495893935505438) (lf 141302345441441) (lf 3326251))) (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 114912455614601) (lf 1925291)) (node (node (lf 1187857) (lf 109962706092076) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 132505178546321) (lf 508967238012370992)) (node (node (lf 10256524826167014998022) (lf 116561118134336) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282405017) (lf 1794203) (lf 9482770506747171700928)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 9371810785588751483038) (lf 59930430971941) (lf 3211591))) (node (node (node (lf 73735) (lf 16912539772) (lf 73735) (lf 73735)) (lf 12282355879) (lf 12175328519692063703106) (lf 132507057873125)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745452199) (lf 50583239688212) (lf 2089213)) (node (node (lf 144128933447761928) (lf 14228676692) (lf 144128933447761928) (lf 144128933447761928)) (lf 32438948806682) (lf 105181121517887267174711324) (lf 3293449)) (node (node (lf 35736342749209) (lf 138553498501216) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 468430992672604198) (lf 3178845))) (node (node (node (lf 13490069641) (lf 123155503644696) (lf 13490069641) (lf 13490069641)) (lf 25841543503907) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 29139004465171) (lf 13423263816) (lf 29139004465171) (lf 29139004465171)) (lf 11879702701) (lf 122609976533143) (lf 17249050813)) (node (node (lf 102815008792731) (lf 17047249022) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 140202833862815) (lf 3244315)) (node (node (lf 123705863954585) (lf 139654889193596) (lf 123705863954585) (lf 123705863954585)) (lf 125907840344261) (lf 62129454227529) (lf 3162479)))) (node (node (node (node (lf 9518817198302440767492) (lf 12483354682) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 8486430125394151096454) (lf 16175145161)) (node (node (lf 647199) (lf 125354795368476) (lf 647199) (lf 647199)) (lf 216197523944275980) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 29140480991253) (lf 136904298930377) (lf 141304358772929)) (node (node (lf 720662262378037388) (lf 15435874383) (lf 720662262378037388) (lf 720662262378037388)) (lf 106115691405471) (lf 1153045214564843680) (lf 3309873))) (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (lf 12148056197) (lf 8560262142083443769540) (lf 68726792478821)) (node (node (lf 3288473609) (lf 123156845821996) (lf 3288473609) (lf 3288473609)) (lf 3288719403) (lf 6107603027) (lf 9445818464107210014928)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 2039991) (lf 51133398294557) (lf 3162371)) (node (node (lf 12819112095) (lf 138552693194836) (lf 12819112095) (lf 12819112095)) (lf 4362584112) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 127005875364007) (lf 1925325) (lf 130307900350637)) (node (node (lf 3422724115) (lf 117659824472116) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 118761551593620) (lf 2089195)) (node (node (lf 17593863929864) (lf 15033983072) (lf 17593863929864) (lf 17593863929864)) (lf 855787295844155546) (lf 69825498701911) (lf 3211535)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (lf 1630403) (lf 130857454854310) (lf 3293533))) (node (node (node (lf 9887797112474236461060) (lf 136349643374616) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736881380318601250) (lf 15906513101) (lf 62129856929895)) (node (node (lf 29138736029701) (lf 14362787926) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 118761685827734) (lf 8523726942)) (node (node (lf 120409073885339) (lf 117661166649416) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 1843297) (lf 3211553)) (node (lf 106113677893777) (lf 125907571875973) (lf 136904835916005) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 55528894275589) (lf 57729259986953) (lf 7315742819)) (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 97318390292621) (lf 62128917192721) (lf 62129856946281)) (node (node (lf 117110136348821) (lf 136351925076026) (lf 117110136348821) (lf 117110136348821)) (lf 29140413874196) (lf 1794139) (lf 141304224686305)) (node (node (lf 846764701413179532) (lf 16643981391) (lf 846764701413179532) (lf 846764701413179532)) (lf 140200686117047) (lf 7181475939) (lf 3244351))) (node (node (node (lf 13221568645) (lf 15301927012) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 647245) (lf 62129722662957)) (node (node (lf 5436219409) (lf 136350985551916) (lf 5436219409) (lf 5436219409)) (lf 4228243499) (lf 6107586579) (lf 9445818464106941382832)) (node (node (lf 6715326495144419672198) (lf 139650862661696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 2039989) (lf 53332555767837) (lf 3252619)) (node (node (lf 14966579355) (lf 131955757547606) (lf 14966579355) (lf 14966579355)) (lf 12953575613) (lf 129757943210148) (lf 3342667))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (lf 1908903) (lf 1925315) (lf 132507057823917)) (node (node (lf 5570224147) (lf 131953475846196) (lf 5570224147) (lf 5570224147)) (lf 62125695688749) (lf 52232641470487) (lf 1794235)) (node (node (lf 14563942553) (lf 15436636262) (lf 14563942553) (lf 14563942553)) (lf 103916399665325) (lf 105784551419033653416149022) (lf 3326223)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 46734143692805) (lf 1908841) (lf 3277151))) (node (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 129204227498147) (lf 15906480269) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 16107618416) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 136903762043093) (lf 17249067247)) (node (node (lf 51129237069845) (lf 131954818023496) (lf 51129237069845) (lf 51129237069845)) (lf 1564735) (lf 53332622934048) (lf 3227941)) (node (lf 123708011454609) (lf 125908377182341) (lf 132506789404873) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (lf 12148056227) (lf 468414498119122952) (lf 16040960235)) (node (node (lf 1433735) (lf 102266124582956) (lf 1433735) (lf 1433735)) (lf 130304007577741) (lf 132506252353741) (lf 62129722499121)) (node (node (lf 7822230220957683957892) (lf 13087801408) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103915996881045) (lf 6376087579) (lf 141303956250817)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 106993846205060452603936802) (lf 3178821))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (lf 1324083581831888902) (lf 876623) (lf 68726792429613)) (node (node (lf 10805715081) (lf 102266661453876) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 51132995510293) (lf 679987)) (node (node (lf 18143619768341) (lf 1695811) (lf 18143619768341) (lf 18143619768341)) (lf 1116998272919437464) (lf 68725718556701) (lf 3350935)) (node (node (lf 1318945) (lf 125359358771296) (lf 1318945) (lf 1318945)) (lf 17248559265) (lf 1062977070777794724) (lf 3162451))) (node (node (node (lf 9740205138888510980100) (lf 10201194520) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1450121) (lf 5436448837) (lf 139104127590605)) (node (node (lf 84672462880915) (lf 12483739706) (lf 84672462880915) (lf 84672462880915)) (lf 62126769446929) (lf 47834259308566) (lf 1024092)) (node (node (lf 10404224882845128286226) (lf 16644595832) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021037) (lf 140202833862875) (lf 3227927)) (node (node (lf 87046200935750735069642768) (lf 138554572243056) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 97926090784102505085681668) (lf 66528037642343) (lf 3178861))) (node (node (node (lf 918820095555379332) (lf 10469531676) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167022243) (lf 647239) (lf 110621361578709332567638062)) (node (node (lf 86321931657363) (lf 105565599039546) (lf 86321931657363) (lf 86321931657363)) (lf 16174686353) (lf 123709622509721) (lf 1153061708313116862)) (node (node (lf 88521223397525) (lf 14227767375) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956079) (lf 123710025113761) (lf 3309863)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 15638257865) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c56382790dae116a5abc35d00f60a5c5ab4b8185f60bac0524b7f85362d5e1a7816f16ad2a261ae819315120a825bec5350dbd1fb617980a48e6b058400787350ecd1ebe223867d0f5e1fdc3f4434986ba064c1a482a08f1b1e343f6877096f70144029832296f304bc2754b4792122d1a5bbc0f316292dd60538a3c96e7195c2df4b718c0a1ae25b7c5550aa628f25b6c33910a52dae38686870d612da6049874d0fea1db25b3c6570b710ea604c809707512d9624484850b211dd63fb87748f331e6404947538fda1d4a5b1ca1705552d8632e86b487ff0f341ff4b5f8bee1a1c35b4b5d8d0a192c35a4b5b80ae10ca5acc56309f613b25abc6d508b52d5611685ba8b7308b42dc43958c0a16fa1c9c395072602925a9c35310f12d46194885687470e8c1d280a4969f18145a6c6470b6d2d2e25684de9693180c2da4b47901e02925a2c8ff0da624da312c62505012d0e11985b69683087413a82a0967f09d41054b3d82d606422a5c4b30a96136a59dc7f50e5e003a3d1c7f30f451d163f9874496731a1c2e64b3781ee2b465688312966b14ec36f47b78f6e111a599c61f0d6d2cc61ab8320965f03cc1894b2d81d60c4a595c4f509992ca628284d2964f124c2104b2586ee0c8a591c0f3029d2c8631986e2963f0f542624b1d8b3616745014b1b8a6a130a57ec3d515f92c662488422962f0f4431485bc962b0c54568c6bf098529f620185c693ef0bdc17480a485c30b844fb809294670c7c37286c71342259c57089b114fa1b3448d884b07e216f42688ad1021228ca588c5fd0d892c3616e83b48e9f1d3c0494ae388da1ae218fc6c7063e2b6e58088dc863f1b1c18f89d3162221cc4d0896714fa1b3448d8b0d08e62b6c0708ae2961b1b1c57089b109a2038456d431f8d8e26844b38ae1136229f4366891b0cbe0fc437484d10b7a038418f8b0c962716542e14b118d8e2b7a587cacb09a12b8e1818313062203ac106821515c52c3650888dc961706dc0b845fb8bf61b12154c07b05510b063328ac685070b041414b0983aa0ed2583c4750b792c162f685b6960712442bd4ae195c21b1c58047b18f62111a580c32511f92bfe0e683b095fb16542d54ae391762b8c44c4afb81e6076c0a441b381ba06ca528ca510b5d2be61ea8a5695ef279457ac32f11f92bce11685b68e2b0d9c38a86e895e307ac0cb4aef842a2812576c6090b6d2b863638ae111b92bae106831495c70dc45714ae980f6065a573c0f309892b9619488fc95c701ec0ca82a902b609941a34ae18d8e2b6c079887315bf0cb447e4add8c0a16da56dc6c715b31b3456bca1112352b5617e86b895a719943744ad1959a2372567c91b159b0c0c565c0e106252b261f885bc8f671f3439cc4470e721eca563c07b05552b161f284f5099508261638209050906ce0d981709457079c5154ac3881617c42e94ac181e60c6255fc09307121e663a987ed0f312af631986dc9577030c0524759801e03ec39787f50eb108e611c822500412ae61f884ca956f0fac2f885ba956b08cc1fb85ba825b04b42764ab38aba13a2558c1bf07612abe17680a4955b09142e9406380c60fb42184aab8d0e092c2e74aa987ca132a553c30105de02923d6c0c3058a0292398c7310f5a111a552c6730a9e1bd2551c5950b592a863fb8732953f0b7c24b86a8953b07fc11f461b8c2a186c2d54a9b836e14942b54a99895a137254bc41f0162106a54ac0f315270c4c05cc6bf098900ce131832d006602e40354a918d160bb435b4a8984e62a22547c32510a52a363d78446951708c41904a8982ce0292543c32d11792a1608784cc95071b3436989e6871f0e341c74a818a9e1bca14ac2e7014909be14782950c3209ba53fc60b0d8929f636486cb08b529ee0f684a30a22164a53cc3990736029253bc5350af529d6012831894e709d41514a7186da088c1904a6f8cc216da536c6530b6d29ae17a865b0d7129a605783b494cf16242c981b103f1299620584ee94c718fc36e4a6187d616ea120c24104c5297e2ca85db0b5d297601083cd079e10c21c7c38f0149296e16181af014929661f585bc94af12b42624a558816174a529c75d0ecb1fdc3b24a518d761312527ca4f05e20bd44984a4f91420bf445a4a4d8a6e131a525c3e70b79251e4a380209493128c2194a4787d616d2522c82b13020292481c903101e0082521c7031255290619a8339118128fe2f786c4947b024c223874f0fee1eba51dc6010d8928e630385b6946f17cc2e74a35839a0ed2519c22704760082518c103099928be29f86de945b0cb44734a2b83ea0292514c4ad144f14fc2614a258126017c3a687f50e81288e08b8320944301d415547578f561cfe049873f0ead287e29d8576943b08341884a1b842a0c4250cc20904a1285e31486e0942b195c11b85b69427195c2db4a1186060c4a507c2ab054e081c1424a0d83b60ec2505c4a90b1d28260ea83b0940f003c04987330fee1d3a39bc00f0e6b1cdc39a4a0586060c42501c00f088e1cd43f987b0940318a436e49ff89520bfc35b473d801e1cfc39e49fd85ea1ac24fdc0b313f3024c17189f78e9a1fd43c449f586ba0d2415349f383e2079405249f186ca07cc1e0445788ae00824f7c3eb099527b64f689cb0bbe27324f6c5e50bb627524f5c8f30bca23da4f4c2dd075d) (ReplayFast.packedGroup 6 0x19345d64bd186fa2a025d6c8cb17592f3e0ed81cd11192f36475801f002e00744154bcb826a15ac2744bc98bde16da5e3ca8111dd2f162e685d3059a1a425e1c37d075d2f0633887c2977f100420d4bbd8ce61bc25ddc73b0f52101a5cfc017173d2ee61b38bb78cb61ba25ccc01717312e8e4cc8ba717452ed62a6855114792ece45588b50cb22e9600b8ba4976300743f94baf91961ba432486590d962eb600f801d002e205a5d5c01f003a005c40d48c58d961ba43328651124a2e9c00f88c48a3f147c0b04ba192122e82280c5010d892e865d38ba09753123c51e4785801e1e141364ba78dd21b243658665002d2e9600e801f0fb92e8e37486c90d9619945cc4ba18dd21b243658665173f007c00e8902973b007c00e87f49277007c49d4b9b8fae155a5ccc01f003a20ea3abc47f0eae10225cbc5bb0b6e11cc0354b1d8bea1b120aac15504c52a364df821112cf25344c38831140d258e16c862d1479257e37983b1075e1b7c0ce85190aae02cc39f87da8ccf0fdc02086670555256e36a801e92af1b5400e4953860a0c1c39b494f88ea13424a5c47309a10ba61a882e905ee250a3aac54d0a9e1edc39c87550e7a251e2cc86c092870e3c0528167069d25064c0827504f2005c49dc01d1005247e1e684d08f9f09cc13a87cf0149239659d87370ee61ec431e821a918b007440d4021907e0082452c83312752206423891e90b71fec42d483b90862392415c80b1189206e40988a4902f201c44048039056251a3ffc82f102d1fde41d87f68feb1ffc3fa47f3906e1fca3f3c84b0fcd1f7640187dc8fb3207c3ec445b904e116a3e4c8250f911e76022879c879f01541e743c390320f0a163c053058d10462438410881b121c206440f890e103a3e7c8270f9d102623f8408880f11fc203440588fe1012204c3c70811101e1e38406880b0f1c202445b9036116a00fc01f08b5005e00b845a803b007422d402192b6008249dc94f0041247e4b1802090b7216c01048e592be0082462c8e50041229648f8020910323140104817929600823fbc95700411fd644080208fe7254c01047e792ce00823eec8a500411f6649d80208f9f250c01047c9928200823cec8170041115622a8020879f0f3c01043c387860082225c44b00410f361e680208f371e743cd47918f3a1e423c3c79d0f0d1e063ce87808ed71e743b547638f3a1d8a3a4c79d0e91111e3ec844681271f64049400f8fb2003a3e2c7d90f9d1eee3ec87ba8e8f1f643a344b98fe612e23bec7f30ef91dde3f987768ebf1fcc3af475b8fe61d6a3d4c7f30f511d463fb87508f871fdc54647338fee1cca3e0c7f70f911e863fb87a08b3f1fd42cf47b58fea1ed23a6c7f50e991efe3fa87e68f271fd43c947838fea1e0a2cfc7dd0b3d12e63e184b88f6b1efc25c47558f8a12e23a8c7c10971111e3da844681271d54049474d8e9a024a39dc7510125003e39d800e8f5f120c3d74a9d87962c72512c047144916e62f985b880c714340314a19808e2a723d6c5db154508fe025823e824f012409344b9879212e22cfc3cb0b3d19fe241867e893311f424c43e1878a0f8233ec4830cf91a0624186808ab712042ad45578902155a2acc4810ab10f8e1e283e287bf0f141ef405f808e017a02ec04700b910260268408880f01342034405809a101224dc47d093504a6024812887f3122c3d6406b879a0fe2027c04f00d512ae24284aa826f014409b413b80a204ea163c2c71431094602982508ad712242b543fb879a0fea1fec3cd07f91a4624586908adb12242b64411879e1042206c3cf08191a4e2458692881f0f3c207413980a204e2312c2c90c492a6e2448a9a9727129405241af8ac6163208ec1af065204745c7ca2f10f12e2e20585cc8ea71d4c0494aa1801e2a843ae47998f320e1a08ec11d065206ba08ec8eb02392a262f985ba823b2a2408e885311be2e1e0798a108e671ccc00743498c0a1ac208eca89035e0d9425d830d0692239408e434986ca0d241c74b838c520a8a5bfc56103792d5e13b82a2962b14d436d4a89867206ba52dc3d5083508e629a8b14835f2e1c11c81af102624945be892b05ce27ca50bc0c314b508e65c38a17123e08e4492835d102606bc5ab819302ce0a561798294847308e450bcb8f11fd08e60d782c311c2204c492839f0fd906be5c6885701e62e540d78b8d10ae28bc43e8a8901e6204c492891f06ba1b5450b8535125627cc13986d7069e116c0c0816b05420a9c11c820d0c5219744968b8b12612d8e35e85ac942f2e3442b8a2f10fa249448f8b77041a285c5c141af971a215c0798b95151206bc5c68857145e21f44708813124a0e741ae80a513e602ec495853516ee08345b14a89971a215c0798813124a247c25d830d145e21f45c98b9506ba047636a8a89023a01ec14c845b02de0d3a544cb8316fe2a225c9cb8d10ae03cc4708813124a12ec1868b93172b284447f4b93873a0e7c1ae80a5069301d41a4811d832e064c01e816b02392e46018872f801e086c39787f50ee52e3e36f8923123a204429e852d06060c4c07c80e9097a0c0c36086dd0622081430b8a02971b0cb44704b8b8bca2e262d686bd06292e1e517887c970b158c25184fb0b112dfe1ae807b16fd2a261ae8a89032e064c150816f02d6188408e845b006a11bc0634b8386ba)) (q (ReplayFast.packedGroup 6 0x254c69187330ece1d0c696805f199606940a34c939a4a0eba63dcd1f063131e61968854964b038418c407180e233dc48b89050bd2348418c85af01c203dc1e884d11215203e159857b0aee02dc0d4873a80e333dc48b89050bd234844078211164a17042078d29121601c4584890f101a241c1da83af038607340e888550a12237c63d890d0806170c2e382bf047e1df439d407199ee245c694890b042e08442f48d21101a2404483807101c2039c075800f0e6621543c7877f18f202dc057842308420f44201890d09f2133a63ccd2119ee245c2f48d231a52242c10b8211101a2404483874f1a1e070c69283810352246c657823f121e171c63c8c9280e3348c10b8211042a0c4c1838953001e1ccc3a587670f161dfc11f85c51a560f4c696874f1a1e01c40e1866f02f605f428e87b09a5b02140e880ab02f605f428e81629a5716ac34d8d0f016e02bc2114d2981ee349e1ea8a929a4b0ec40e181d11a461cec39b89531a29348e15a82b10b892c964898d1f11be092c68d8855039a05241d881211649348635e83131a3f03ac68ec8551a370cb446f4d198e2e29aa68bc211042e254c3998d1581ce0c4a689c3110d7a16ba688c2110e6d343e10a82e29a1b17b42da4d0783de341a5c5c6831715342e34185ce9a130bd45634d0783c60292682c4f509d1340e32b8af29a0302bc05886a899ff00a41f14cfd8bda2ce267dc0b1015a15e267cc60f0d6d33de19788de99eb083c6654cf383fe0c42678c4f7099933be31886dc99db1c243624ceb8132013a674c2110621258e16f863912c5339e20184e08ab31f4c2ac4ce58a5614e43e14ce399a20c4a670c4f719bf04dc2664c718e3a31c266ec0e501e21cca66dc10f09a5336629586de988314e46204cd78dbe335636e84670a561ec2669c0eb0631334607084cc999f0c641888ccd81de254a53fc50b14fd332e3a7873b0e66254c071831299932d8c1884cc78c5e1ec2662c20d0631330e2a98be699830dfc1c08a3c997f18b436e4cbd92c61b7265dc6770ce228f265cc4ad01e62c6a65bc22b00f20aac1508621050932d606581269967100c2104cb18bb219cc58941b98a9213a209bc4ef09d206e406c813699432f2465085b4995f12442bc4cad85be0ed2655c4ad09b532a61bf82d90765329e1ec895297531aec2e14497892e2ea2652c6010b6a11b4651c6b90d5e0b143494ca1808201aa64fc4030b8532761f0873d0f49326e28585fa97432e8444f4c9992121ba432486590d962e7a64bc215063132560d8856c9927100c4864c918a1e1b12647c1cf02913236484864d0cbe2e7a536c60514d9322e28684ce9913072c1d84aaf893a11e2305c21706290bfe17f8aae8beb1c7436285f50c16103a643c32f11f5321620287a90f61320e0ff85c4990306b409b4c7f8996133401f83fa972716342c98567172531f625984b5140531ee09784ee96c31234359427f84fe082a250c1250246281a17dc2fb09422d8263cc50918ef158c2744c7585f20d941e04c738a9e1bba638c4fd0d8931be2d586bb098131b638e84a30a1e164a635c52d0dbd31a643c81131055319e1b58105064129de24b81d914ed31961bb86fe989719b43774a21930e312a17bc2f7144112c625884c498c701d40cb419986f606641d84c61863a0aaa62fc113020a200a4a3c309128d0c2e18584b10d8106660cc834498bb0ad43d74c5b8b4a1b0262cc5970b55315e35d85c698ab1ec42cc873698a71ff443f8a3c98a309342e747e38c86111c3f14c4f895e1302626c83d12b228f2625c831129a28f2624c1d70769311e10286c0988b19c437847b38f66150a621c53d188318e436d4c3f88fa12042ba4c3d87920f142604c3b88fa120c3504c3997b2300451e4c37915220044518a3c986b262c4a88835147911ae02d814e852304a40a4428f83ae1cea037c291051e11ac0374c3383fa1cda618c07b08f130be31a862b0b521edc39e84b101ca1312616c99d003e005c00e888098571524379493b930224ea614c6c90d962eaa613c6c90d962ec66118bb0984b127c2c74c218cb619946104c238ca6197c610c995003e005c00e8020976327344c68659003e005c5d84c1f8946163a60ec8930ca6223a60dc6c90d962eb2462c8c5114130660ed83b4982f254c3d84c158392304e0d28148891f1aa424784970e9d304615a86f0981f0124023814c8e0b1c1438d89c89487290c49b4c0d981a278438b89c8981b1c0c38089c2981711f424186a688bf118422f84c698130db41b78874980f11f42408578980b1ce43e6854497f72fec3a687530f8e1f5c2ab84ad14ae130c231854498072fec2ab4c0187920f142624bff838e0dec1d84bdf97e62f7c0a44bfd838e069c0a44bfb895e14642614bf98a9e04a25fbc4af0a5214862a6852097eb12b42588aa1954204a25efc1a717bd2fce0cd819d0de507865b481e097e3120c24086ee97df0f241e586c0978315445ef448f8d521a8c2478bc097db0e0c33b86f097d70df43794be986fa2ef25f3c6730ddd1eee3dd877e97cb18ac2cb85ac97c712bc29484c297c319c431586a297bf0e143794b4987ce2d225eec9990dd2192432c86cb173124ee00b893a97b70df457f4bab924a2eaa5cec01717392f66024804702952f2e5e584ee97af15440944bd586fe0e0439d4bd38cbe) (ReplayFast.packedGroup 6 0x1c7c23b8d888307060c630447791f2202c08e88ed08ee01ec355847103211aae03c8107030620ac13a834e88ef065c08a8107168220aa1d4c30100ee0be440588eb071e01d40c989f502de0d2e32e864b17990c06180819102b601dc46f8bb911f60ccc45e830305f20d1c18886dd04ca08345c1430191be0ccc56688bc850308dc511407780ee23f41a581910da6237c14088fb02b63624145889c850323f4386831e80ef0a041a5819700ee064418086eb08ee23ec38c8d8b07822f340b783a888ef0a041a5889d0322065c03b8d8902b60a2c23888de85170c0c1a3831105161b72238c16f0daa2f321a5c33308e223ec070889d11d2202447188bd06961c8c4788313063233bc583434b917a1aac140830107820ea423b834b03252c1e66b89438426254a23bc8bd0d560a0418083c1075222740708077017a325c4798b710c8e11da355c0e10da6284446f44718e321ba41ddcd8b0cb21b2c5e643958bd20f5468e42819b120a0446f8acd07750bbe32c8bcc85030eec44e880b11d60e3c36688fb08e223cc14083c10e4623c417786ab072a041c5be88ec872b20ac01e803f07291aae323865508ef1b5c5e642ef802a0bbc323865501022f340b7819285df0384177818302de1b545e6847707a20fc44768535098d11de23c86ab0b690bbe00a8193069e02041038b0685032a9c17781671286064c01c8081089e11d423b8281040e16f2238c0e1192e36221ddcd8f032e11dc23883bb11f511c638c8d568777065c6c7847108ee11d40c883bb036a36446c643bb901623ac55380a507760f046c8c7231b210eee1dd82cf0d69363e0c88197101623ac04080131b1e2a9c6c983c1071e149c0b84d93832e00ec38c872311f636464788b7d09a223b26c7c0230322056c44e88e91012238c0b38169036a237c5e686131b1a1c6439188fb11e20ccc19c88bd10a60c0c18986df01c614e429587b1068e09a439b4d8d85fa0f026c5c6490dd1362619988bc9b0f01e41554d858de60afc3774d8381261fba13ec38f04fa0d3a6c0c6b50d62183c2554d7f84e60a826bec64917990406080835903da2cf26bdc37d11be1b3447d86d50dae2f34474880911c635ec4798d7d0a6a14ec29588ed10f20f9426880e1022e041c08a88bd105607f41898307199a298c36e8d25042e23926bec37d11be1b3436f88fa9af735ec0ed837d11be1b3447d86d50dae2f3440488e307020dfc5a488f70a9e31cc2bb85790ce214ac24b4d7b86fa237c36688fb0daa1b5c5e688ef1af61b7a065c14d029e032c0944d7b8a6a2b1447647618ea61d840944bcb8dae2f2a6bcc63d1aef14e43714d759a4a1b7436f863d0a5628f2666c319062233346a54b6996d2077a6b9c223046a220259fc21d167d35c632e864b185935be0b781949a1b1834362475597de1d52652c6551949199e1f98666990b0f1c6424bf587922fd2684c6d30d9e1b445cf4cbd890e122c2e8475589021d5265dc2df19792fee2408bfa901f301c40746678076199a5c9c4831975125e23e8496894301242504b6f89022dba5b2cb6517252ed62408bb4990b12046424d038bda340a63dc3c518f532de00a8cb698fb0f2463e4bf580922fd2626c9931899314e4428c5292870d4c4a14b9d8be62e7262fc65d1a1117d602a85f496af0c0c5964afd8c9e2d5a2eec5dd15f92d2632a8b4885ef0d9417b4757809a1d5a5d9ca4317652e2e2fb8b8a9847194c6864c21822e317a521c651184119363268c228e0b1c145214bb98e322ee25d2c8ab17492e7e4848b9e973326645cc4d2d8daa34b2208c0550821103e02a840e922f33dc48b4b57844a2d5a6b6c35d032e064403c816b0fcd359e4d080171acd33ae67582629ad70bd43594d698922178420d43d987b2085c2d74d679342007c00e87e69acb16542ee85ac9ac70dc432886e88d4b02d405986a497532ea426f4d61849635626afc11510752c7e0798b1e885313c421484ec990b153c2a68c849abb18242da4d5b822a041c40b4d598be6174a617c211185d32862e68bc5089e187c650440d80aa10326abc3690dd134e610a86371a712f2631988f30c5218ec5e4822d113935563398c729aa709142e74d51826613c2249c49303ba15ea6a7c4930af135361ae816b032929f62ee859514f9352e6928cd69a93124c2114a9b953613c26a3c3f30085351629d86e29a8703642684c5798ae137a6a0c63b0db911ce1bf867b0de10ffe1ff84730d71289e0768a269a7f1e443db4d3d899a132c08483cc9a7715443794d398b2a17642d64a0783ba0eb41a18201055e281a69bc5cf08521752645c10f191534d60778059029d34ce27984cc9a6303dc0758862973b08cc11083cf0ba5221e4438b9c957706ac55d4d2f933219643248b989a5b1b3436b8c2c9a5711dc5834a2386d6288a694c0e30629349631786dc9a4318fc68fc2151991347626286bb0b5530be2d48c2f095e131262ac4910ae9165e2cb8c54825f04bc27c84ee80e301c447f832911bd331e29886de99270c6418880e701ea0c1436f87370dba14c42a08cc698f72cec3cf83de966f14dc59b40719a3a31ec6498913039a0ec41da82d306ee03ac03885ff041a237c125832304c6048402b8146992731ec10b821100e2104c6908cf7122e203448089070bb6324c68d885501d6073418983b5060e))) (q (q (ReplayFast.packedGroup 6 0x1acc169893f104611ec391870b124a268422488ab08a61b7c1da81cd03ae071c1d786dd19de0dfc3208a3d0e7e14b43e887f10ade26042a180a30a0a111428d8519130a25ac37784db080619f25c1ccdd0e9d0ef6413899d09161214630899501361abc3598999077a1c8c385892513422e0c28484ff0a2226144b589810916121463089950d660b4c17a88ab127e208c23d86df076a14f42968bf3075e33bc1bf88eb147a02b405a8d811322100c2f18420970724941698453890a12241da81bf0b150ef6413848b090a31844ca809b0d5e1acc1de88ea88a30bf44924449932a026c6308485091635aa1dec449077a1ca4369832705ea0dd2224c449064e232a224cb83133a2624169845108a6112417e82f5124a1ca445586d312120ed414581bf03aa056c0c88886970726244ce845108a6112436f853b0a6a221c0878980904f026c6308995090a122c35986af0e321c5c4c4892505a61ab460c88608d5b0cb4475409b9706026c4ce8827090a318424589950e2e1ab435a4d8b86c21ba2413c09b1706209c4754ac984522cc2413c99d064a209c4654a0784ae0c8a413c45308a211244c486c71342209c3668b9e904f24fc411847b0fcb0c0c5e08a0514220df41a2802d075e0ec40668a068137265404d88ab14c6365a04dcb831b16232c4ca893f1046121c23d86df1b2615bc56489a111d61b74233809b104e1f946ca8319199e03e44308981025e03d43d98d9b1309365610b8d96904f208c23d845108a612142448449088a146c66385190a5a221c3798d850dde26041c080a3130a209c2c585090a0a136c430896b080634d433e81d71b05209e0df81ed10c21ed6077814f004e0c62051c487091213cc274409b9592268436e846711d62654356856f0bae318449f88271046121c22880a30136114c24484490f6a28441898319173e1af4182830712a6083400787eb0efe1f942228cc70a32221c6c286ef06ba19f411f82a30556183c2e3807912d6100c3e78d5113091f963ea893f08f636523dac6dd08ce0a1c4ca893f104611ec2288453090a122422487b5130203dc07480f30a5a221c43081ed0b1613fc4c28d9b0f621f8c4a98ce90e6d1ed656489a10dba119c47589950d5a15bc14385d718c224fc413882308a2028c04d845308921ed4222851b198e146444386f31b0a1bbc1be8b9f06ba3674106830f05460aac3608079040a168c3e7864301921cf43f24d9d8976038449f882306221af4182830712a62cec00787e10fd61e7c3bf86430cfa16bc11f83d107be171c269840309e626123dac467132a24fc411847b0f6a0c444a987d51b2b1ec430a8d9b0de21bbc1c085568f6b12ec2338995127e208c243847b061e1ed4430812f130a366c3d987e301ce084450147b588ce24fc23d80eb01c6150c3d987c70c2e366c3da86c09b27175c6c588cb132a262436f86050bf2183c4c6899112d616541ec8d931b29366e2eb86170c2a18bc4c686030bda25ac64f89908d5b121424482d30d5a0ed40df858e959331844ca84850912122c38586b50dfe0b4c5644d9983ba1cfa0c6c2990319365e302898c9707175c6308995090a122c49286050bf2183c17e898d132225ac35a87230e3226244ce8595124a2e0c19988cb07b236526c3c22b1b0d365649f882308f6352c4a983129707249436f8b831b2714ac2ca893f104611ec69083d91a96349436e895306221b0410880d111c91756243848b0ba936461ea85b098c326546308451148628046b84d8f85b628f2630c8ab18c211442298bb10d9a23ac4848d8f064a28144654d8f842a0c944654d8b864a23aa65eccbd049623aa6c0c5f9049632f2630ca01133930be5b8892497070ccc4654b71865223aa59fc32f06762382583c45108a611241978bcc8cd3088410e866895930ddc1d74a398a0e1b124fac221147113f628784fd0819256e5c0865d054d1fb62b1840c858b0b14348471f96761d02161c245167d0a5613a86d706ba0b0c4ad834f00f6059c00d829516810896112866315910b0e00d871f13ea285c1618b07036a1fb2583c35d03251c7e36b871e93eb1b5c1ae8b410e3f01ec4ad46ab8cca194400f4625978e23c2261c8fd0e1223c223bc9e5138a1c2c4ee40818322065405d8080877703d44a943b98a1627ba1c6c0f30c1630bc18a434b81e6130a13ec6990cee15ec2ba81d9176909ee1c6834e80ef01dc1dc827d04f60ccc45e820d0603281446f427d80ee0efc13d81f303d623ac40581e3154e341c199827d113a22f4478830114020eec47d430191be0c0c42988e91012238c37488fb08ee1ac4336868b0d1223f447a86df16fa0c4c295853901de038c54e8c7319de1b0425c87b084fb01dc1df81f311d6202c0f18aa703de341c5dc88fb18be280415182c91b0109ee40588eb00ee341c1a581e3154e0c041a7827b0c4a07bc13e889d077e1b3436b88fb179a0ea46c484778bae348430288f287531adc23786b086970d2c03b83bf0dd223ec0f181f3101623ac683817f154e0c041d4889c88e3103c27843a991e22df44768a6311e613441f88470869701dc0b7880b11d6341c0f18aa70602227436a8bcd0caa196423788f311f60cec47c83bf069634846c4434b8bae176c35b868911e90c06139834f02de06041a582a680ef0eac03b82f9177223ec18083a918ea) (ReplayFast.packedGroup 6 0x23bc36f86250a9e385429c852b07020dfc63987af0db9391e19a832d1c8e22f268bc74f0e76345c1dd4e558d9a3892723c32d1c8d392619688ed1c920cb47144b138bb62c4a729c0f90c15394619a88cc896303a425846f58906120437a4e438466390a727c22b043a20aa724c32d1c960cb47244e4d85ce35fa725c335117939264708e4791d2238c40487e51c8b1b3446f4e43844220aa720c5710de51c7e4a9820f0621017638f805c9c7f0dc45db4e3d8c9224ea539c5351c65088e1118a729c6303fc7184e278d9a243a6ccc1cb1b31089e1138e269c771b243658e399b56134271bc03b07f538d623385190b2d38ce36689349c6304ac6ef493f927e101a717c4670b6138b605a8b689c2702cc7094e2b91da38a65be88fa9c4f08ec4154e2586fa237a54dca9b01bd388e10a8d129c4308ac3f34e1f99de339636f8ce50e9d2d0e5a1806b0b69129e30784a69c3b005c0354e1b8eb603ea253c4a7086538660d284dc9c2f0fac301842e88cb119463d4e158a9e1b7c29c852b08e61bbc65a8679147a07741da8e13816e15e2708cb7d11b5383e3f4867e9c1b07fc2e34e0b85ce0bcc0524e09880625da703cd55004138161d883af01660b545b44e038e661dec11f4e01843e08bc40d4ce7920a339c4864dff8806107a6fec4050b9137ee11e85c69bf32f4448b4df79422245a6fac889166a26ba6f9c3c7079225242a784da9be3100c4414def809201342704ded85b60ed26f5c30306fa17545088175068937a6038891083a7074c6a74d15860e345265ac3811911035665a812701aa0c4a6f3c54f19552eee23f8bba9bcb01240268b4b10590eee1dd83109bc70df450447af8c2a28f44c087ae9bc3000407d4ca1821e37823d7cd850f5e1bba2f7c5ef1941378607f810b10050b2e19688f4825b13fc2b186870bf21c2c6e489ff0dfe0b2c09680a49bbf05ac06f4ddd883e2a5c02e4dd3802e007c6e94ddb82ce02926ecc48d0835375e246842293fb17e44fe4dd584920292537c22d14dd0fbe2f98503081601a45618a650862091409583ee9ba7007442d4dd1802e007400f87f29b9f19842de4c5d8c2a31726e6c6c90d9636aa6e5c13d067d372634385f90b9d371e2fc86870ba1357e0838d5e833f0ca449940d3833e034a6e2c32911e9370e19488f09b830ca447c4dbf899a10942684dbb9b7627342f489769b7b118c20d43a187420c8a6ddc5eb0bca25ca6dccdab0b7536de0c88195035a02ec0fd4db58812106a6d9c4fb0b2136c600e8017003e22926d7ca111b5b03842684dab87ee0fc46d4c45b1b4f007400f83cc9b4b007400f80170fed368e1f886630b7d368652a883a9b3f036408d4d9d824205326cdc5f71671365e00f87d89b270fc42684d6b80a201542774b6593e62d92683c22d116533c60d2814c997b0acc6654c6187a2108a617c6870b9d2f2e36389ae92b7084c67a409b8136256a355c09b0d550a5604d82949577026c55d4ba78136341a17fc09b05fd005e04d8016803b026c00e4b8181362e9a4abc09b12ad27de04d89f685d3026c174401f8136007a1c9c09b0725285e04d8a168747026c1d14a79813629e25b8c09b17012a9e04d8aa69457026c515438f81360e3a052c09b014927ce04d89f2960f0b641d74af380f60a8401e819694ab04541f984d294a70f4426940378456098c01b803509a5268636a86d71731267612585ff14a92666265803f099926463648bc493132df44ec492589ea27ba484c6c90d962e62069c0d302c2294c09446018c0231c21f7c3ef079923ae6788107022a20ac1e78bca90c30fac26946ad8aee11842bc45d586fa0ec2244c0150509028e0ed8b0c81372dc4492809b0146267436386cd13420df44844485880635a204dc0a3133a2dc4492809b090a12241d881bf11d61ab443081db1312163c38189a1177a264412585d4932b0844665498d965e2b0435f8203098a00c4665898585be31224c0c1dd195925ae02083fa927f1cf43d548cb81c603bc39e48ab85e20472411c6331629028e0518c2e8917003c3bc82188147028c47544878dba18e423dc345075e066436f851d1975028e192809b160e028c4c885f31979028e63080a30dba2634303809b0c5218ec57988aa814731844c689951196121c484830301360eac36c86950912122c4cc85df0dba18a431c862d0c7622ac116819914220c4436f802d1ad60ddc1bc8aed0b7a25ac1e88d93076a028c39686fe814724fc411847b014628f405a80ad0845028e29685190a36260405189851b2b100c26d4d93813618ec49f882308f60b7c4b1874f0a361dd46c0c6c10b3a086a6b5c8cb090e2424181809b033224fc411847b068a0ebc28e896298c32af404d4995890e242404d8be91341121e36989a118c20e041bf88eb090e264436e89a1013618e43168995013624fc411847b17ce0ed436f851912c534a62958962932b0eac49f882308f606fc4ca898903ba336451e4995932a0cbc4cc4c618da6268404d8bbd132223ac243c09b090e092c6ac8b07957a26324cac6d901361a5424284890d861c9c2c7482782d60d740c844538c7211462a086e2889334a439b43bb87760c6204dcb0701350ef61188a6c81370ef4430848b090a31844ca809b0d6611244c4845105a63062224c3bd10c2209c4ce848b090a31844ca809b0d5e)) (q (ReplayFast.packedGroup 6 0xc9447b40d597922ba425d80d5027a03cc18986df0d7e14f45f88ac117b2395c2628cbf0062305a06ace2d07020dfc57480d50dba35042fd86290c66227447a88f3045a101e2f985b681ab0dfc1c085fb0dbe14b436e8cbf188638442b78bf11cba1edc3e18ca50ec61e9c3e985eb0d2e035420386ef1696155a72ec32d10b1329636e863306fe0e042fd8bf1194a1b7c2968cbf188632ec66083b5016a1a9c336832d10d6397443445fb8dbe14b465f8c431c2215bc33985df1d3a2fc45f387c30fa6155c26a8de5197617ea716c06512ba21044cb8e2d1d4a21ba716c065163f0cb447c4ae995d22f221d9c1d705be0eca574c37d15d22c7c7124ae995d238b4461880518862fc41c086df197e3aa42968e87876a075c6604e2d988635045f88a2f07020dfc36f852d1c5a08a41ab8e8e9c5b32fc40088a3186e32ec6244bc98de23abc36e4ae997922ba2652c32d0ff12f261968ec2963f0c9445f4ae99c96214a524c6f10de619dc5fd45fb9c2215bc33985df076a28bc71686a68bdf225c1ac82951d0e2ba4696425b852a3ac212cc0791075019670884bb00ca181c12d85ef0e3a0cbc58f8a6d0ca63a7c11985fb082601ac24f82590d7117be12d80651c221bac25d8a490e260cbc2fd84130bde23d2524cc8704b60cbc47a860191ee2f2436e425b80ca384437584bb0b82292438e860108222c7c5368e9f0466096a58fc33d065e214c47d8e8d00ca03cc3038cc5140216da524ca491d1a0cbc19e8b1f10a5292670a832f11ee23ec474880911c63b0212dcca500d6143c12d8a489d8f198c3278bac80cb019475d45fb9c221c4c473850f0bf5324619e886a80cb01947638e11065e1c4c473861119213b1e74683ff1c293b0e192885080cb019475d4ebf9cc60f5c54a40659d7e3a340328e111c2a0cbc1ff88e70a1e1c742fdc5fb11e901963068e1118e20cbc2e08e150c1a384438e84bb08223b0c28780649d873b0c4738ec581e62be2761c96f07ff0f5454a425f866e22f2032c4a3085e292412f806507fd3b067528bbc9d7f3ae475ec32f11ed3ae675c8ebb865e23ca75ccabd190d3ade36b807b17593a560e38e949c2b0cf44a04d97875e0ec416f82d91c292b4e00e80171b2d221e56986c90d96221a75ac665179928fe1b886e88bdf17bc51f4ca5889e3292636c3b1037e31b211ac23516613ace6a6807b12ad06760ce8b68851f071c1474e87912e04147434eb18322065c0b5807900413abe34d83ae9d5b0d3c13989f3032517be27e85ee9d570a540cb819100f205ac40b4ea587023a94754cc6b1d4e32ea752cea51d4f14f436f4ea5989231ac65f8cc09d4700c44a94ea190f2319c6348b3082cb32fc60b41318262059406f4e9f8c0a194c2da4a498c1e29225bcc4ff16f13a761e383cb0b853a6e2568d94845f08a410f822f0fb93a6616a8d8e85130d0c14486dc9c23384437583ab0976126474bce8511a13a560eb874e9b6f05ac6db80de9d0f3a1c44b4e938d9a3a22748c03b00d53a3e1908325113a21e414a8c6718d1384637583ab09763842746c33714991d8602487609d17195c35c4e6d826613b2708c4991cda38445be8e89864a23ea743c113110139d61648a0e9cdb39b473a8e85864a23c2177c8f70d961b2417788f70e221ba2736ce6d1cea3a0e3668e81864a389273fc6cd122d39f611483209cf71b3444f4e798d9a2e8273bc2b513f10a4e19288f884cf099c1494e6d941a39b2608cc1113f1293619788bc8a6f14dc526814f005202c273ac49911a239b4738c1db1ce20ec2739c2c90d2539c61be8e6f8d9a22fa736c4990c4a39ae54788509cd32df449a4e6785761712724c6cd172929ce3328baa898f39944994499882a117e312892b124e215c53986251c92215a058c4c70af6053c058845f0832126402f87490f7929ce5c38a7311fd399619788e09b1f33bc6c744b992a612e43604e6399de305e36f83130a5a305a730c32f11d9250e5978943158137d619788f0963f2e1c3668cf695f70cbc43c4ad187b6131a4a0c32f10a510563128afb082a218c4d28829128a25fc4d781db076a37d43f282d3121632d450686dd163e18a4146820d115a0d741518ac70dae250220acafb0c4a10544338987129a20c44e380f306261b7c35f8305060e14b429e831915ce1b7401885a912a62cec3d8877319de086a20ace6116fa03cc4b08845082a14cc5684e6196fa21c272ec24b146d39260798ad095f7189457d8867134a2e1c7134afb8c4a392472b8e5d15f625fc3f28e5e97f302bc0138cca963f076c1888319199e0c1418380ef17aa1ccc0578e130eba2fe40a64afb8a66398420ac1db16462cbc57d8b1f08293986312885f1bcd39763128e571c9230fc3f28e5d1cbf1b34485495b92b6333a72ec62515a203cc7248e57187e379e3f28bd78d9a215220ac6bf060a0c1c57380290e662cec3ae879f07c2106420a85791bce2f5a58fc6bf060a0c1c58f8ae707ba1ccc3a1875d00be02145fc8cfa9cb708445fa4e598a9a1bca72bc3c9078a251457388589c5f118c7174e49809220a457d87f89c8f1d9c0b14aad8dae1b5471c46258c4a2b7a2fec5fd155938560e18d16978708741228262950b0b745e146258c4a1ebe19688f08c4b0cb44708e49065a391c31288fb166a2a1443c462589f2202447188e911f6) (ReplayFast.packedGroup 6 0x17f44f189cf132e210458f8d43163e17f423589c5139e278c09e86eb0756356419288d90932298c45b8b35112a0a541ae89a100f6357c61e8195032e20ec0b381fb017e08ac6a34d59963e17f423589c513c6273c09e8515166a384444a89ad14c622dc475c9a1052a01ec52a88ea88d717f458f8841132e278c4e7846b1a87245c1be8a63156317545ff83af03ae2af4608446b8bfa23e42fe89cf13c625e419288d908d62ac458f8aff112a210c53188b7052a0ffc4d684f31dcd2ac62fe89cf08d60c9446c89e306ee298c45b8ab113ae1d9c1618121026620ec1158d43112a0d744d08c5f1d1e26b42798a549a87350c58f4ab18bfa2c7c4ae8841132e278c4e7832511b2298c45b846b12f217042078ab1135a13cc27781331a9e225414a8da11341353e0758ef719a52ac64e783ff163d11ae2fe832511b2278c4bc8b1f08d62bfc44a8abd13ba298c45b8ab11a9d354e62f89a09a9f268414a835d00f6317c0c9822b02d620ea235c46b1371350e0e680eb029111ae58f895d1082265c53188b71d8a26b455e89dd08d622541ae86d5052a1b5c5cc8c5f00f608ac475c83b020e3532235c1cd01d6053c02c8ef3042211aa3dcce3709a1187e3a687b9093517f664388eb163e398430f85fd122e0df45e2c32f1477283447845fd8bfa13dc76b45fd865e2fc44788bc7081a181c375838106fe239c471880911de2cd443c8ab5147623d42fe85cd178a20ac341810702d6037c66f8d429477076c2a786df0a5614e451d867918e533ae32a85b499bf1b5c6d54a3b9a9e28f24fac59b0b85187e73088eb163e04f437585071d1a181c1978a3b163a2ad466f89171c4a2d5c6ac8d6b10f23b9c1d789f5048a354c16982210c3e33ac3484d598a0e0cbc20688790bfa35640298ee699bf141c76b4bc58daa2f1251dc8eb1cc2141c1978b1f027a103c66f8efd065e28ec47b4efd9d962c7c47488e31012202c47a88ef1a82227475d8efd10f1337e2838cde9dfb07341da83811986258c36e48eb91d6321a2fac6d71a5a17d45634efb822a065a75dc37d1dd2245a475c8eb1d7526ce071876091d739844d98b1f027a0cbc6708efb11e22cd443c8a0d0dd638944758a63113923ae14a88ea9df713f477e4ef987020dfc6654ef78422085c10a8ef6936726cc75d4ef19c2627e24d9ce8d1cc22c7c1978efb11ce3be477889b29df32fc4471880911e2076c36f85390a56333410b82111df13bf655e88f688d711ac77a4efb957a141c47b871d1a1926ce50689b29df334943d88cc10e6e016c071814e9def0c4c36e8d25198e0c1c4724047809a011c2104ef586fe12840a44ef380b6333c5ea4ef1950223c2777c6390f653bb6083811511493bae08380209dd30a547734d3d933234f2773c4cd0996266408383cc963b141c58e4ee58a3212cc26d4ee385b20a3a730c0651cc130c624f865d18613b8603288cc9dbf18245304edd84fe36aa2f0c6730bc2170a76dc04107993b661078a02963f385458f4ed78daa1b5c769cdab099535f632c8d7c9da338dc0c74b1d8e3a2c7251dc71d1475374e36a86d71ba53aae083811510b531e608c810910b529262f185db12e51fc6026804b0b8d14be3c087f0817302e42978c7901e62bfc5244e2d970e245a63cc52f1d5631e405c88c31192201445f8e11177a15bc46a8bed0de21bcc1d98bdb0cda292476881c71d2a1cfc66e87db117a092c51b88d3128e12b47164ed1876214be7558c7907020dfc1be852f117d1d9e12583228a5f02e40798bd9027a12ec72b8bf1131901b61c08ec901da07344a1876717aa01b40bd817d0a5e058a63cceab18f23b447408a4901c23b4c76b82dd1cfb0c9473e889c9daf3a041d74ed5832e01e44154ed393d23022768ceab01723b3e5ed8ecd864a237a524c0b917b202e41d98e110ade31e436c8a489d972ef447a4c6393e6318a63cc6951d1d30f60998dde81731a5463c8e110ade02e47668eab101223a476588de8a8b151461e4ecd81721a5463c88e910a60ebc16e8e4b01721a5463c8e8f1d9a2274471880911ea365c4798a6f8be629ba766c69518f22ef205cc32d1c2215bc34a8c791d5602e442a885f0ff23b2e5f686f3033b0ec41d780b3033902e634a8c7901713aae34a8eca9c6b120471a4d918bd2364213ec67104f923ae27b88ea87770f141dd4e35879638d212dc35d04b535c61ae8eaa8b2f0f2c2cb41838636060a6b6c2951ad92f7638b8bdc977701345dd44a780ce129a111c35704452d562f98b548beb196c6b844fd89fa17d271bc4751c6d02e642f87f9075e0ec416f82d903861cec05c8ec298f33a3c1be8e4506fa31e4765c6cd1d1d3b260748ec1860e0c4a05cc7f910b203dc18983bb01713ac6028813501492c7e58f886e9d5f0b7c752c1d107690eee1dd8ea306253a3e708856f01aa21144ef8d8f1d1e03cc75283b315fe29263798bfd14913a964cd8961108a0dfc1c0898d81e62632747c0d51cbb3a2446d4e2d895e155a6c7c0d5182d32961968870982f21c45e4c32d11f51a5e2ce86c081ab035441e899312b21a5c46b86dd0dbe14f45e480f306261afc182830706322b9c2d480311cc61cba5e4c0d515d321b44fdc32d11ed1f4e3788e110ade1f4c1d7895f856a257a3e9c6df0a5a14f437986f1075e0ec42aa82b51b1e27ea34bc0d50bf7)))) (q (q (q (ReplayFast.packedGroup 6 0x278c53188b7094e02ac4e280bf027a0eac27a89b915022cd45e8838106fe225448b829506ba0ee46af807b032a065c0b381fb014e35d2055c4a7017e02ac28289ee8157019458f8841132e273c4f18a63116e02fc253850501562bfc44a88eb1562245a055c065163e273c4f1829311b2298c45b80bf094e14141be838106fe245c4758895039a0ed40328b1f12ba21044cb8a63112a2af407581cd13f202ac18c831302fa05ec10b83070a62254c72344a780ca278c2538501135917f629e87e28a03019428080b913ba02fc2fe88b70c0308b432b8aec8bfb2c7c032895d1082265c6358c5c8a1f0ec41d781c71d31140603280b913ba0df448b88f9064a236451788950a0222dc11682f50cae0ee41ae8ac68a032c7c280850b83ae37b2280cb1f00ca265c420895d1285129e03289ad1c2201944e789ad13c60a4c46c88f900ca129c4dc899710822c7c0798c970172277405f84a3133a275c5138065163e02e44ee80f3192e22dc17a80bf0c1e1bac1be8917145e22541dc835d0daa01ec32e82a70d6609cc34944a780ca2c7c0798c97116e02e44ee84ad145e225457383d11862268471643b980ca0df44d0891685270a4c032c0bf00ca39844928b1f017e04f40328e61065e0ee42fe8ce10802102c47988f5196223da1dcc0651cc202fc492832f163e0ee447886e714190ee605f861100ca0cbc63882ef8cc223da032c0bf1cc20194280832f163e23c4506832f017e3984032850111e235ec58f4065817e3984285832f11f601944f7850e80cb0194730832f163a1802032c06507720cbc17784a7065e23bc47a8aa50dcf0cbc58f8d7b017d129e05f8e61077214046fa43b9817e3984285832f094e0ee4287c8f111f6202c4798bc714c62cd4712889d1dd221e2253c0bf1cc20ee41978e61082223cc75c8995017e142c58f813d075623ec40588f714c61c7444e8ebb094d140628784fd8d921b2c4cc84cb07ca36a2032c0bf00ca13f430886e70a0117f63888a7e89fb019427e80bf163e0cbc19b8713117a0ee447888ef17a2245c479835f06c217f444e47138dd60eac24c8ee080cb321c05f80650e26249458f84fd065e23c40ed88f314ce175448b4a6794c622741ae8b3510f11c4e05f806507720cbc27e88f111e623bc5408b3514c621e444e835d1c49019627e83ab066e01946d046c590fe0d7445146618b0623ea27ec0bf0a1e13f438986110d89129e25184a714cd13f627e80bf0772398227ec32f11f60cbc33084fd1c4a265605f8c6d11ed13f633080bf065e143c58f813d075623cc47b8a6309461c7427e889d094e0d745334661865e160e55e88f287670ecc43b835d11350ece1ac835710e902fe58f8b111d96245c1be8ebf1622265405f8d3301c2354c46c8ecb1bed02fe58880bf163e26e41d98ecb122e2f444e28e9f17ba277405c8df9135a2f6c45b88950cc22e8c36586c9173236ac762807b0b0611e274fcb111d96245c05f8b1f1d3e22dc1b88bdb11293a7e1d98b11017e26546fc89dd1b9a3a7a6fccecb150a245a4cacb111aa623647658917163e2e1c4d643b3962226e41d989c51d9637e21d9cb11139e354c46c8b1f132e21044ae80bf1d96245c7698bdd13ba0df41d98bff075e0b64502821713293b4e05f8b11163e354c46c8ecb122e3b4c1b88b5711293b4e4e788d9122e2bbc45b42599abe0962765c6cd017d354e5888292978b016c2104b119aa62c7c5e28e611aa602fc3898507065e2c446868ecb11ed3b1636486cb1da53686375849911992ede1b68bb69aa702fc1be8e7e8bfb08546698878817f17f405f88f898bb0ec41d781c703ae0b544d9c73f1a861b724bcc6550b7d256e36e86df08ce146462e42898b7e035628b8daa817f17f44f180bf163e26cc4ad832511b20a2445b80d5135a25e448b8303141a27142798ce292f317f458f89e3017e0c9446c8289116e03544d68da1112a256c14a8d5f187a20ec235c3f709a1035611680d50c0a2dcc1e88a94851317f44f1832511b226cc144846b122d0a261818289075d11ae2fe80bf12f2278c4d9895b064a23646a989ad163e11ac75fca0d138936862fe89e3064a236458f80bf12b62d5c59a891708d627126a9cb1f132e21044ae8da092b717f405f840d1ac2275c58f89b3132e21044ae832511b2256c513c3b1075e071c0eb8bbd08e627e24adc3b1075e071c0eb82d512b61cea4d9c0bf0bfa278c4bc89971082257458f837d122e289c26a8d53135a11ac4e2832511b22cd444a89b3116e0a544d08d5f1b2526ce1bf83811d7e076c60c814f029a0b6c4d94ebf86fe0e0402d8e1e99eb33d46674e8d8dba1b7c2958d429aa70df448b89971082257458f80b913ba28bc6a94a278bfa02fc4bc8b1f13720df448b89971082257451389ad064a236474688b7045a3afc44a835d052a26846af866300f60aa6154834d03293afe0e680eb029e03ac0e6805900b63bd418283129d1b0dfc7468ebf03ae0a3c6678213041e3be275fcd3506fe0ed40a682db17aa1c7c2504e8d80b2016c5ea871f1df1289e58f837d122e278c4cb884112ba12b406a8a271aa7225419288d91b4222dc116835d1aa5368636f853d1ab303cc75f494392862f526a3c6dd0dbe33bc413c4670f65096614a835d032e209c12c4d438c8218c43db446b89e63b5a05fc5fd11f2) (ReplayFast.packedGroup 6 0x2fc436f852d0a7a0104677810503ae30e4079880511863302082c6df0a7a14b436e8bf1076a303c1468e991582230a020c6dd0c521b7c29e852d01ba0dfc1c0806d17e23a3c708856f020a06fc0eb826918022f6461c828f0ea6185c30a87d70dde300c2568a570d820a641d9889b008221da14ccea3158109a607080f310ee35c444d41058dba18a406e8bf1076a0fa416980e101e621dc1d9889b052a361c389881681bb01b474480dd04d22fc41bf83810dbe33bc531852d0a7a04140eb8c53187230d41ac80e1151504161da8c0f1d320c9447140dd84d201b474780dd037e041436e8629053208a417a8223064a3a820c6c32510f103761868269076601b45f8837f07020ddc7478e1101720ed4607854505a627e407080a701ba1b74314818d05330c9444e418d84520aac1518325053209cc43c880b1bb504162f788b881bb0c341d98897108e22e4082818d01ba0eea2a2cbf107d30ed40a780af181e0dfc1c080b913f1041618683b3112e22e408283bb9ae617d2134c06d145e3a22036ce110ade02e436c86cd0a8a01b41dd837d170e2ffc37a83af07621bc440288c307d202cc15a878704d22e0a1ddc91510f622fc38f8ac1113e083410a8a6d122101b62a286cd17b60eec03688be8a8b15142fdc32510111516366878d1d020ebc05c8e11076202cc0e3856f0bf61f3c16a86f50db23a543e087870fa610e422085448fa733747668269861209a41a147cf8dea30243e7880118211f3e38b871f110d1e363668ece8f132f541478dec80db03b460081cd181e0ec45f8806c877702e40e680ed07620ed4607814f07020dfc05782e313f21e2c1dd88c88f0f2fec379476f8de21bcc5fe8e7685330a641a7418d869e09cc19089f3031904160828dde85330a64190476d84e6318c3e7471f8e2e38fa38ec0210022382c6c34041852a201c17a86d50dae2eb46188c5f00f60104153881704e605ac4f9871c87d30fa446b471d9d6e064a389cd4d00f61b5c4ab471188ea3a42308c23f0b890d26054810d017218444fd83af05a602fc14986530e2e1bc433683488c230cb472a4601852a1fda054c10d1792180405482930ade02e451786108c03180447d832d02190eee07b83bb152518060548bf1052615bc51786df0a5a14f41d783b119de0b6c16a8bf303be2da43b788150f8502a6086837d1a3604346c78bc9015202fc302832d113a195c11682f516e61804517887906ba317c155807900d502a608684a701521b9e1968e4a894f0cb447440a9821a02a41dec32d101102a6086837f07020df40548357865a238a086c10d017221b405f8a6d041a0ef442886cd140a2152086c85f10b21fe443884a706ae213443880b910da217c42c87f9017e0a4c1bb837d07020dfc42a8853021a213c19280a910a114061fa80f904df084c18c40a98dbe14b429e8e991d921b7467783b51a8628f43d8878701520fd4002821304dd0fd638f8736821b1fec1ae82951ba630c403d83f5021a112a1fec3e712f10d5e5178870817f0ee41ab80bf11e50fa638b88771c7e226a05fc0bf06ae214c05c829311ee0ff443c86e707d2239c2808e4a8dcf23ec471880911d2129a1feca2f11f60ff472546618a5a313a280c065017217a41ea84b10e2e15bc3308e3f10fe1ff428046619a26085440088a30a010d5e19683568a030ebc1d88d130166084410b821516761db43c481df011a0b8a1abc501017202fc149856f0ff2217c434886d0e2e0c944288357109a38fc4278e0517e60ec21abc3570525184637883af07620ad40598bf305c61e340ef4501865a02fc3fc885910be21c4253c0b90fa5105600c801110b50ee615488ec817f02fc1dc8e5487fb02e447b80f71a4e239c2518319042a183c68c889c87730cb41dc43e98e2e29ea1dcc0bf06fa2f5a1abcd31017221b4693885d09460c6410a860f1a32213a05fc0bf05271bac1d586251c22218a05fc0bf020103fe19688f2817f02fc14980ff064f0cb447640ff9b1e0cb471288fb14c62274517887903da0a541ae86d50dae2f3403d8c31032e0fa407f882a8527218c6c7887106fa21541bb8a63109e28bc4268dd3052a0d7403d8c3107d2216c00c810d82d63ab205fc0bf020323cc1968868817f040403280bf021a214c47388ed117a3894474880911f622742f483d51b1e28bc36f84b118d621e429e835d05261b5436b88ef179a38c47278c5e821b0434154c32d10c50436196810c852712b41ea8af901f2165c360830f0b5d04366c78101017e0df442a8871109e28bc36e884d0c520d746e9807b18620ff4020803f055102fe03280bf052604342f48a2c821b298c4bd88db07aa388a080c3b9064e214c4768e2511f622741ab8a2f10f207b40868101052a3b52193c30d064e3b0a1dcc32514c623ea149ca6310e102fe53189ae80cb019405f89c5163e076c05585d51cfd02fe05f806501560a4c2828aa912110a4e05f8065135a02e44ee829301562d24484429380ca23e403289ad0172277405580bf163e1bac1d5832511b2105438b84a3158223644e78215116e183c535417d8c523572055c06513c605f405589c5094e02fc59a889507d6182453082211abe13420becb1f00ca02ac4e281db139e0ec40be806513c6298c45b84a7015627141be8b35122e23ac44a417d80ca2c7c4ae8841132e)) (q (ReplayFast.packedGroup 6 0x230c11b88d687471bd425d813d07461354289870b001e0ec40df8593093e2cbc1818d088747003c1d189b9136a20b44c1894912de2cbc1d785e30d7a0c141d88a95038e075c69183d719950e8e007850f0762071c1d1450f878a2a521d1c5630e16003c1d881bf14161bf4287882507451bf602283a387462cbc36983030ed9143e00783b103ae06fc1d785630e161a5420786df0a5a14f4505850f13f20ab475884f08deb1a5400788c9100a230c46c88c711aa178c1d883af038e1f3c2fe8d230df917f663585950b361b7c2fe86dc8307044c0c188bd170e1b4c67b4183830626344d086f4931b003c1d881c71319268643c800f09461c2c1d883af037e071c16988bd11c6202447480f315261f3c1e8889d183e30c45ae855f1799263600783af117a238c40488e911ee0b644c646f58e161bd420689a119fa22f447383ff11e5268625d813d0a2623bc47581bf11ea239c2018cab0a921632475c00f07611bf600783b1075e071c0eb87cf13f1044e19b8113064a23ec43c800f06d61bf426a8de507620ebc0e388e311d21f3c44e46fd93420dac37e88ef0deb1c2c37a46fd801e22744f488f68deb158c37a86d10d9e1bec4058bcd140223aa0ddc00f1419044e19281128273127c32e8712822723ec08984d5001e12ec09e8de507620ebc0df81c703ae076c16988e311d2202c43c88f11d521f3c47b889d0e161b7431489f904520ab41558075027202940dd8c1f0a26163211bc3b1075e071c754411391f6044c4f9800f141a238c40488e911e21c2c47b800f075e2ffc754411391f6003c50688f1001e12ec36886cf046e1bec37e880b10f22f3436e862911d623dc55e89e911e622740898a2691d7309424f8a170d6908de36786d1001e12ec477880b10f22f342b185f511ee2af44f488f3113a044c11b866311d5289e11b88eb91d62b1c1308b9693e7003c36984711a1228344868901101a241c22e890f0ac60ec41d78c6b037e071c65d89150e1630924d0c00f1475265663582dd053233bc16a8c4c8f9f0a646358e98801f1f3c020899511ba01043e780f3001e267656c89e6932b0c9402087cf11f925e62ef85c492871c0471f425788fe120465542558646095c12a86b88f9f1f3c079800f142211c2475c2371495221e0908a988f9f0104570800f0f9e236a3e9c32511ad1f3e0078e8888e31b1c134c6d31231003e020826908e2003c46e4795815e053a0b2c04116fa27240798965133e212436f8b2f0a5a14f429f8305060e22645608a9300620f440b28e631406278445d861318621e3636b8d6688e311c4369878d16fa2e1c487478d84d211c45be88d088e311c4007c0f3008212ec09e83130dbe0c0c18283070a7a2b042a28bd91cae2a4c36e80310b521ccc0078b3b0f2a1de43cf838907c202446ac821a84ef120413b478789aa379237cc1a91c3115160cd8c1288e309a44618805119215141bb86d3117e0de41bd878708e2147c46b44718da21b3c5d688070e1611c42fa88cf0a92159c37c8a9902420c8c12b82ff07511e1e51788768edf31ac5014545830609a445e88e911c6202407983130dbe0c14183852d0a7a14fc43c8ac1152600c41e881651cc6280c47b889d0c2630c43688bcc882f172c2e2841708090c264c18308845f232440288c3045e234a134c04116020c94134854506f20dec47488e31012147a134c269064a060a134c32504d11c4e38585670df21c4a3b6cd0908e228bc43d426991ee1b3c368826906ee1c2c46f837906f62f34474880b11c6202422e849f145e21e463586dd0bea0fa431485670df22274389cb710d691bd636786d1179a2e3c238c70b0ac61bfc2fa868700a211c22fac49f0bdf1bfc2c7868b13e511c62b18b5908e109de23f8cab1305060e5be88f0827321e41b5880b04520bd462f832118ce0a8c155818318d204e413b8271030a01d400f8b7f01490fa66778e9907d1151613488de8a3f310c6358cbf19760fa66248a3c877703b451443b383b6301a1acc737014e1cea11dc3590319044e089823b06410c264a4882d14790a6629e86410dc509a602086d3160108be6358d251d4e28f206ec63d0dc501b619288f280832fc406e83af076202cc0e380410dbe1b7411786f10a5a14f430a82b5187203cc40288c31479010606e83b1038e07341d780b3008201b45f88e110ade211448c89610de21bcc15a8787051e3a5407280f10e6e1d94184851f068908be06e83b1038e0ebc059806d17e23a3c05c86df0dba1bc4296853d0c520ad430a810514c630d430282310b6d04164fc82e3102a34fa06ec04100da2fc41be837f101a240448c86df0a5a14f408280dd117e03cc5978a9307d20a641474105870233bc74c8e8681bb3a04020c06d17e202e402083af076202cc0e380dd045e211446d810501e60b543b7422f81ba01041d881c7039a06fc1d780b317e21b7c36e86f10a5a14f415a8615187203cc134880511863a6206ec06d1d1201041d881c7039a06fc1d780b317e2384405c86df0dba1bc4296853d0c520ad430a8c3918a603841ac819102ce05ac1ac80dd14c62a2c61a40dd86b20b4c4fc8c37045e01146c3876d054501061c0837f01ba0414517838106fe0374020810580da2fc442288db12c203cc5608b2f15260c14018829919960a3c1da80af1645010606e837f0702) (ReplayFast.packedGroup 6 0x1aaa4e7c4f3099526e60848e00932b0454083881a931b33bc66b45ef820e17ba4afc109166125763028e8a908317e4555483b9152228c40087e51cf51f566928cef116104c604e813107991f3e37883af141a257a3cac4030bc6171a389c19b19e11c1e23185aa8bfb120c6c1867e87c323ec1f0889d11e2306416a82db11d2202447186d30bfa237a326c0d10d810f8647d825907c21b0c1d58dca8c1b1f3c1098cce8c0f0f1c1e484de87c30bbc3068607113a15bc007864d0e0e073440588e311d223bc43c83e1081a239c67786df0dba18fc32088f30f6633f4772840311e91c1e471880911d20ed416d82d517fe1b7439f86290c7e350c4798517046218145a68dab0b7d1bee16a83ae8c9b1b4c46f460d835e181e3c3889c835f13cc2b184ed1ad61bf40d786f50b1206b420784a91baa372227bc1db076a0b6c16a8a0d19de13dc39d8abf0f9e152e0778a1089ef076c0d485450d5a15dc27b80ef01c614ac76c42ef801e26bc4568945105225fc17788cd0c0e152c4d24607801e22b44a2897f0ade181c369890a8c0f33bc14586df16ae1b7428e86410f6517f65ff8e1e8987195435c42ef864a193212cc6c7027304e4197825884bf0de458342598da6245c177825911c6202447488fb11ee23c40ed83b106f61b7c36e852b12c60ed212cc25f0da6245c09c825909861c1c30682f51422038436886cf179a197457184d085df04e412c850719da17f430382ee8ccf2cd447d45f5845601e46c38c5f1ade192c00b45ef86ba36da021c35d00f2010c3338279054111de32785b684bf04e4197825f0271096609c832f0c9904e63638138845f07ec04c82f3196d04e61178ebf045e278c261813911f20c9446c86eb0ade11dc2f781bf039a265c4ae800f135a225412c8917060615bc1a286df197e1b7428e8eee8bdf0ec4117c37713c6130c09c88f9064a236400789ad12ba265c42086eb075604f436986d10d9e1bdc48b8b99045e271439682f50cba17bc07080ef01c613342688dab07ca0fcc23689cf0a2a1acc50381331a9630cc41d45ef91f20c944c688d8845f003c4d6856f045e11da1acc0b70252384c2bd875f0a321f542ad41398d8e23e409c8358835f13cc0d7435993c6277419288d9001e26b436986d10d9e245c117ca1101c213446d58abd139d04e647c832511b226542618895027227140ed822f076104e617a88430da21b3c5cc865d0272127c35a86fb0be908be1bb8895045e130c47c86d3122e0c9446c800f135a210c09e86d10d9e2e6432e8a1101c2133426883e508da145438985ee84ab1e544fc422f801e08bc4e281db0762003c4d684c305ea23e419288d912ba265c42083770da6245c1bc837b0da21b3c5cc865d1422038407780e309a20fcc23682550d6a04cc345883b1d6207f41ac49b381c6284212cc29504b10f8630784a30a0a0f824d0c60f045a0fac5b9499d8c6635124cac0eb131b1b4c6fb49479b5633aa475c24b1b8d08be26a88eb0dea103c42185630da21b3c1178b9891d726b437e89b8898723ac19784c2921b0f1c1e289391ad22552475c6c711d6273c4f18a63116d23ae261832511b2003c4d686d30da21b3c48b8dab1b5d152e36e854b18311f3e4a988ea8a971904318828d09ef333c66c87b089871b1c26181db11f20cdc45e83b111f6003c476889d0a9623cc31f8215014623dc383860d14fe17f447384f7081a2ce46b288f48a9722743e7854b014623da475c8eb0625152e477800f11da1c1c53f88e7081a33f447a84030a96306447d889d11d2202447182db05aa1b4c48b837b136523ae07183f48f9f23ec00788ed09ee17f43c3cd4111ed1db60ff872e8bfb1c1c68644c391f223ec00786eb098622746a085fc8dfb13cc63b464d801e23b22fec8ed11e223dc3068a3887c32a445b243a3842e34420b2c94707c101065218bb30c9222d2007c041001e0e8c46e80f302ca2672299c30308531b3448d4165801e01041d188dd165e0c0c0b2891a87470c94020800f11f90ac615883ae846f13c4214840e801f003c0e688ea845f127c34385f907521bfc50b858e837714cc56841838606237a089c64d176219244e6400f80822b84089800f11b62cbc1818470801f044c00781bb11a22cbc18186d3121d003e0898183065e003c25d813d045e08dc0798b2f075e0c1418383b1038e075c5608bd91526395c36e8995006216a4397422f845e0e8c0798b2f06062b0454986dd041a16a43148b050a3f1b4c48843a38e16003c1d184a316be0b4c1d743a3801e0ec4463870b097604f40df83a30a2610344678cfd11a60f5452b858d027e152454c43a38e16158c3688c250d9e2eb2117c4bb027a0e8c209822f046e03cc59786df060a0c1c29e8ac117b22a4c72b85fc845f0e8c251870b0a3e08ba37ac70b1709147e079800f076206fc1eb851f078a295c4a4451f801e0ec40df83d701e6104c28f87870dbe14f45978305060e2b0454985fd8dba00c42d48c9c885b10b435c451f965e0c0c287c6d3121908be34a800f1192201446188d507620ebc0e381d705a61f3c2fe86dd0c521ae42eb86031a4608ba1ebc70b0946158c6d943a3874608dc28783d7001e0ec40e383af12d220744bb82d90a3d0f5e00783b103ae071c1d780f3165e349c1828307152a2b045ec8995172108de00788c9100a))) (q (q (ReplayFast.packedGroup 6 0x18723a1c74312ea1b3448949758c4e235443581b313822d5c5028891041a1c7c5368bc68e8727545b286cd12262a1431388d512aa20e41818a11140a0c7c165c37d0c39071630e8310836706cc4eb833b03662dd44eb41b3838a26244ec897513521b1c0d941c58c4e23545928a9313da272c664898913b2189c46a8a93038a22444e5820d042a22cc1b882cb05e22942165c62711aa2a4c4e58211042e2c944ea89ed131e255441c892f153e0b2c43581db141a306458382b30e66332c3a18713035232bc02f4989964a27545498abd139507ae10a8b88836707144488a9313961b0c4c48b2513aa15bc314863711660dc43668a3f099a1cac5c186cb09a201ec1f28197032a103c0f581e302e206cc54d851492eb2a4c4e58b2513da27544118b8512ea26744ec84bb0c4e23542b786eb0932083454989cb042a22cc17881c5112212ec31388d50ade1bac24c836914a30b045c1499d964a27545f18a5107b62f924bac62711aa12ec5c2856f0dd612640798bd6838b189c46a81c5166e26a20e9c73b181228f20e2c62711aa071443580eb16ae300460141c593122fe44da8c330a1a25d441c8955131e189c46a8b2513aa2a4c4e58491133a276436389db0a9e15e40e981c51b0a345a619c98909992676592899d13a930c61f584d0862f0f8c0178031062d30961bd837919c9305616c83ad160632bc29581a914792a4e31388d5152626a460a81a313b1307e1168dce982b262454989a91b262e0a549c2cb10d6189c46a80f316fa2e1c5608a9313b2244c10683d10d9216f436b865f1b49304e07c8a9300620c62608c3f505312f9631388d5131e255441c8be514a21ec41ee8953062930261d18be497fb0e8c3d8498997fa26a460489130d9a2622604c62701c2284446a417f82fe09ea5bacb7519212ff631388d517fa2b344894bfd97fa0b2c59289d5116621ac0518c039b8a24ba600c62711aa073c59289d5131e255441c83b515fe2d744c282d9182a2afa5fec60111222cd45ac4601822a041c3004b25964a23d25fdcb0716612c965928329125d2fe627c84cc97bb0c0c1a3498d8c1a2632137c0ef04dd2f5e19c886a964b189c46a83ab0ade263c4aa883917ae1bac312849910d628345928bb3139603845ee8e3b13b12f765eb862711aa15bc1d586eb0c4a21ac5068b251396068c24c4bd78c4e235434a898f12aa20e44ed82cb10d6076c5838bb307620ed407782b317ae244c1818bff0d8e276427b86df0dba14e429589f91c2602bc0a6835909ae1b0430b8e350fc52f5e36989da978f22cc10a89ca97670c4c182831903b605240a783b1076a0694057802719792e8e3018a469733128c2828e16972306a426e4b838d961b246d24349801e0d225bacb83125d2bb603c8efa8c4f0c9447a449586ba09ec0c941a38346244c51384950c0a1b744ea86290c76341c2de4495940216d20d1c1a307e236ba0d1c303131e255441c8b9913b628045c889d5092a369430986270dba27d431c863b125e22cc0d182b9045a0bc42de82a505460fdc1b2889100fe331c5ba44959732276c5c889d514020c0c4c789551072145c0d182b914220c4436f86dd197e03841068467147a13442db8aed07a2175c4ba88f5092a0cb4211805b10d52e6636886cf1b492e461818605140228742db4b118dae1b546d244bd94220c0c36f84670ede12f45884b8f87d6322a5c2cb6513112e0e032825913b52dfe3238655002d121e181848696cb1b1c4ed4b5d839a03ac57f8313076a0e041bf830506322fe40a74b2586fa244c1bf8381160e003c4c7895510722c945948b5d0d9a276436e86df1a4a18f43d985190dde19f458f87ea96bb20e44aa898f06fa244c5838b3116b31b344ec4b319a960e8c6664b2981d6073468b8a6994d2053a592c985160e24fc58fc3a3199d24fe5ea83b11dc60eba216c4dd09b6048c49f442b899a1344215842c963b0f946454995852a26545564b118c2e1b02585c3eb16512c1e0718ec08edf3b243b74af9897a1b02571c303165e2b6618186df1a4a1b7423387b30b462b4628d86c0853333bc14c8c6b0f612ace307892d07d616fc558c9b909a115a62748ab30ad21892292c52516152aae18186c0825704ac277461d857200b41a183450de2187410080cd0f092aa665f8cc708a628f465d8ea4954b054406c8c8095330fb41f28da69517179468f4a7f8d7a0c4a22dc45b003e005c00e83cd099529ee36586c909a2252c00b83fa94e700b46654a6786220c6418180eb11fe0d8443e4a578cc6193c5d5434d86ba01ec0ca834d02ce026a525c05b03b205321c1c3831261290e3288a7289c7138c2064a3b940a23fa51cccb9125128a618883030beb1b3447f43839142293c14a835d0bde0e0c2fa881a944f1b5466f4a0b8c5e1b6a4fac37d12b527ce14a884e92b71bcc37883af0dba1a6c4ad43858d9a21c2086c10d10c5068e1c2834503461bca337c66f13e9278e66383af0762070c65d427b86ba2e9c139827a8047219c1d5885f10b21fe453189f3109e21544f186df16fa352c29d886312a6213401182950bde216a4f1c7f910b2217c1888313042e08446a586dd13c61cda4f9c30316fa28145088b350dba085c108875913c7168c3264383852a17bc08a881a85730e0c1a182b90de126e64dc88c1041a2c92355c6e90d96) (ReplayFast.packedGroup 6 0x4b204dc011013523ae0088aba91ab00445d342ff80220bfa459c01113ed0f3600883cc88ab004422a486b80222972174c01105d1112e008844a823b004408e439380220e4a425c011142d211e0088a78905700445b843f980220fe2401c011154d00ce00880328fbb0044515438f80220e3a052c01101491f661948930877f0efc0cb479d86d2309c37446f98a161be237dc6dd0dbe0a2c28e8d428df30c0c188820f06262ffc53983790df51bb61f9847880930124550461d91c201de43c807711ed17062a88bf30aed115e0758c8e863b0c6c199881a863700441d5813910b61bac312844b08aa115c42386f8827304e44488880827304e400883e90b82205c00787c90f3a0f0c22b861d01c230843fa81cd198e0ed41d8814f02920b4c15983770a8a02bc090884b0e7e0d0436e882b0c52350c19187dd04120c6c18e82a28c3b0044007891f100517062e081398db2019409c87e68b830044007880307d2247c0708a1110950fa644880111102003c40187c90f3a0f0c1e683e90ffe170440b89cf123e187445245c1802222041f487ff001e200c2e088a5166a21aa1f4c0110dda205c00788030f921e741e186df0dba119c48f80e118421fd40e68a35198e05240a783b10566049405783e9155227e2376c011001e200c22587c90f3a0f0c1e6845508ae0f3c36e86291056116c48f80e117660c64452820d0a0a16f43ec87f3157a0084376871e9123004400788030756210436689030d8e1f9c5ed886b8fea045c48f484b80221f9c22b844b08aa1b4c5cf48478a12116a420c8171036003c40188410d9a210e508890290830044070891e8e3f104412580a88ddb00442f4856f001e200c3e483c3080629f42ca83d90b8619ec33c86ed15fe1fd448f80e1192e1f7438f88810dba1b7c31e8ee50f651bb63ce83c30dda136c35f84b519d2380a2e0c01109e634f2167c5c1059d101e2e08e728347101c0d1483f9082068a41ccdc9034520de61781a2846f170411b48338b822432417c8eb03451d9e3b381a2904f35840d1482594de068a40fca89034520665e181a287df0fbc0d14813946e068a405c9fd0345201e6cd81a2825b04b40d147fb96aa068a3e7c99103450b0e16181a28e8734dc0d14693973a068a347c5c119451a3668181a28d132e2c0d146879a16068a341cb050345189e64d81a28c17308c0d1460199fa068a2ffcb6b034517e662881a28b7316e40d145f796be068a2f9cb39034517c655b81a28bdb2b0c0d145d394ca068a127c24f0345092612481a2848b09140d1424d849a068a205c40b0345174634481a28b9f1a3c0d145cd8d1a068a20ac6830345092e12581a2882317e40d1440f8be6068a1d3c5ff03450e862f881a2865717dc0d142c78b820b1a128c5c104a10a162e881a2825f173c0d140a98ba6068a04fc5cd0345027634381a2812b170420840558b821a4a029c5c1081d01462f681a2808b0bc41e0401b8e361ba200cc0ef0c15004630083a10682202c04f809d00a6014400886eb074e0c8a008c0450036004400c86c70fcd01160228601102501160548847101604bc14286270742210c417801b082a006400886df0dba003c405830306262c1c50280e101de01144528a0d06ee2dea022c3a116ae119c04a809f013a2914405805510322094022856f15c620dc6b08b0b0346207c20185e31dca1ecc54e86150b850a16197880a825f0cb440540a9908e202c02a801b002200640978803050a206c00787fb01521f9c5be88330ac62de2142c80b050a0cac3fd428580360064008812f10060e843a18b87100d04be1d08743100e0c0c1a0880b013e015440c8825008a006c0088051003213bc09784f309ea105427888a5103e0c442a48525166a0c4c10687f501c2263436e86df17f61f7431484670a561f3c4098365032206fc657883f0fc60be4309828505451f3e36f852b0dba20644128045131a0c0c0cc8a0d1832258c1bc8ef08e870c9440543a19016027c04e809500a601445a383a110960c8c1bb838b0e861b34423801b0032004440d86f909aa01544128045003604bc3e784148e871d0c36688468e870cb402880530742212c00d801900220c8c1c5881b105e0ddc40c84150e861fd44ad805100a60e84425832306ee006c00c80110716206c37886790de6154c540800f103220940b986df104e1b723a1c01b15fe105237cc3491005189e19288068c3b03845d946018652202a06dc0db0a4912f61818d270dba03e41888211097906ce18980f901d230420d1c8f5065a06cc4e0862711aa255441c8dc5125e068c4ec87430e061c5c4ed89d50c3a2d640d1c6271b8a24bc46a886b036627044c78955107226744ea81a31122180438588b28c0326244d4883912aa263c31388d510d6371449781a3112218044e586f9136a06cc4e0899d13aa06bc459cb5d13b51be60758a3506262bfc15986bf0df22ca2300c98912ea26a20d1c62711aa26244d481a3133a275453188b313da180448949ed82e6189c46a89890366263c4aa89d786062b641884601931226a417a86010cba2c424cec62711aa26244d48abd0347068c4e542cf859e1a4a4c4c86b001e300a3fbc0eb0c5e18f4583831306320c1410b8cc714051806300829506ba361c3fb8d4d00f62c424bac6270346235230ec91306062844502837d13d2)) (q (ReplayFast.packedGroup 6 0x10a2103c1690086076c6038c0f0baa081c65a8a0d076a0acc3c480bd05131b344804207893205a4312804303b61754361830d05120dc43668e790e561b2436586e5173e0bd40fdc07b06e20b041538a0f040e026405081fb15da065c0838840851320ec0b440bd83b60ed416d8c07181e2ecc0778cf4808705a4011862510b221c43fc885f1bce21ca011c625051202f402188730706213c149885f0ff221640b480230fca21a442a82951d562ab21c1c85f0ff221640b483830dbe0ed429585390ae207743798cef19810e0e42f87f910b205a4150c6df0a5614e465a8e98808702f40078043093226c2021c1690c4a02f40ed83b505a62834159828900860f241e584390882110c4b28aab07021b74480862905420b6c531828d186a0d6618c82e581c22ab2150c17311461b1414a85ef1b0e0fa2021c169017a076c6038c0f160e0ed450682b3001e2ecc077804305421b7c1c0898d0dba2cc4295853913f21f8c70980af0c2e153c0a6804902520c143ae87510d810a860b480bd03b6301c60784f70542010c0b480bd03b618946078c071766038458383b5141a0acc14488bb13f2029c70980af016e05342bd852b0a720b9448d8303140a1b7417483590c2e0bce26b86c085cb0d7414a85ef1ada04e40fd807902ce0652150c04313c205a405e81db0c4a301c6078a0d05120dec0d484f7123615e445d82950bde1b5424686d70272359c03c865d0dd9010e0b480bd03b618946078c07176603841da82d3141a0acc14486d90d2a0b7465f8981184a0a8448d88bb157e0a542f787130272015c11580428543076c6038c0f076a283436f83811a521b7205ec62505121b0c36c8729126e117c4918169123a215c408898d11422c1c36f86dd0a56119c31482a1041a0b944988383149e0ba43098d25125a2acc302895d1b4602f425542e997fa1f8a172c20d0dba18a436f84670a5612ec48e881112462af465f892d0f6226540d188ff0ce62844639802d153a12e2150c857160e2474408892306220c6451d830501de0e0c65f8a0285131b6436187290c4a05a459a887d1132126443f86dd02d2213436f852b110a30643fe8cb512c6224c1698a0d06fe26345838b31176621d444780e113f2029c26883eb07e212ac4ae408d829a012404680850e260ec41724235823208d2140c35105d20a82104c35103c623544598d7e81830bcc17380a4817b02f406082a50412098a09bc40b026d095611686570c0a0a8c16486b082d326a40b4898e845f12f44eb416987560a244b38987129a04f400789a504aa05cc14089bf02d208a4115822f11a105a600789a504aa0a2424388d1050226fc0b98967130e25340b4835d0f5d05a61d5813d001e269412a828908d6270c17a848711a20a044df817312ce261c4a68c5f02d208be11787af921e18865718a04845f0a2414a85ef114905a61448079022a361c15086211b622bb40ca8d6f02d208ba243ca23051111ae14089bf157a259a140c255001e269414487af138611ac14088d088d7003c4d2813d07560a24243890f052a17bc776846b1149121e4b38985130e25344188a11090e2ffc50286df10720de4539851d04022f7241cc967197e26144c3894d1062121c5ff86dd06f218e451047af851208b43028a1284ab259c5e7888d1d0a23440758831129a261c0a48289050e1b7c1da83b1198e150415981a5197609523a4c24510710a261448e968007154c2f18cef0dba19043d887a31a861d8c3a4855508061ebc093800310cf0f8c6ee47af88062ea426f867b0d7e2dbc18b8a9685131ebc4b388af051235044e1428992ce22bc1448a63137d0a2643388f112ce22bc4c3894d1062183414489c90dbe1b7467786410f6214643798d850f122622144c60510ce22bc4b386d9130e25344188dc312560bbc37c890f0512038436a86d11c710a26583831306320c1410682130dba1cf45a686290512350a4c8c2bf0cfd133e1f580691dbe0884119886b0206133a41bc6d11b5512560288836852f0ba4459829702ce1252095c40b02550a16208828492cf259c74b4989865224aa4b8c4110e320bf432484150d61259e4d483ab138e259c4c488af0d8e18944338831129a261c4b849898d9a2624446890f0d8e0eac3128b5710cd26261b886cd0d961b244878db10606287462f49718df2389a4b3c9911312271c36689c5139e270c487830306220834478824b12e226fc4ec88af136a259c44689c5121e270c4e7830306220834478824b12e226fc4ec88af0756272c51f49b58ca219943658db092e320942f881a3102622bc4b886290cda0b742f586a292cf273c4e186cd121e26d441288af06063abc4f489c1062228441bc8213041e259a4dac303138620c44a68987137e28446cb80e701ea3abc4e089b5062127664e189d58c6e2a2a4e7c9cf0d9a270c4878be9063d273e1d589cb8d8e1caa4e0c37b03860ec24dac3791519259e0738966932326444d4cdc31255267605380a493232694007898f8f5e219a4c4c98f0d8601944c4498f938e1b1c4e44989867624aa4bac4b101f2165a4aac11117f124be02d8b268fb308543d6417f8fb223da008c01102fd12560088494869b00441a6427b802209ea48fc0111531244e0088eda91570044455490d80223b9a481c0111a7923d6008891e87df00441f7412d8022) (q (ReplayFast.packedGroup 6 0x19162b787288a2b15bc28a46258ade1caa2c8c56f0e5912ae2b784aa8ad715bc2b541698b2205a22c5c58b02d1163e2c781688b1b16340b445898b1205a22c9c59302d107d60fa816883ef07dc0b441e583ca05a20f3c1e702d107a60f481688abb15740b4457d8afa05a2279c4f302d1161e2c3816889ff13fc0b444fb89f605a2288c51102d116162c28168895312a40b4457f8afe05a2252c4a502d1128e25181688acb15940b445818b0205a22b3c56702d115862b081688abf157c0b445638ac605a224fc49f02d1182e385816883db07b40b441f183e205a22ffc72302d1142628481688bdf1c5c0b445cb8e0605a22adc72102d1141e38781688a0b141c0b441f383e605a227bc70902d1136638d8168894f14140b440238e021c5c01143d7803e007400b87c880bb2fc402e412d865223a2054c40b01510176363899e8037129c491801b0672217a00dc029003625fc13b899708fa11fc09685eb08360f544c583d101e6331440f401b803618a413b899707ae04b200dc4a7124609dc4cb812d0bd601740b480291876006c4c5840f035e16d4454863b1b9a266a00dc6370c6622a44cd83670035129e13b8997025a17ac014847f08fa30ec605862905ba22a40d7898b0c66266c3668907140a16a420d41af845a068a096c05d02d2104c014899308222fc44cf809d0e1627fc26c8847124604b420685f2825b1c2c09681af094e217a26cc70b013a17cc3f686fe80bb2fc413b899708fe11f402e83d109b2264c2f5841a89b3267c0148252892b0f4423f847d0835094e41f88e880bb267c13b8997005201744c5840f0b7616d431483d71326094c24a43d78bd630ea02ec99f04ee265c241847d0bd201744c986a10c660f5a02ec99f00ba0c0c24c405d933e13644bf84f712460ecc02e885e89ef00a420882fd0d8e17fc500899a89b309dc4cb847f08fa13644c585e914b5136613b89970052103c25e899b090611f430585b5132618a42f586a0897b14d461f405d890211f42ba8c0700ba1344087888484ef0cf442f86c3067609da014c029132e0cf425e44cf8c661a8225ec029132e0cec42f802904ef248c0328259133d05f626d81798d76121a02ec179062500a649e8437104211fc23e82770d7a16542ce805d02d205f44b485e30836108401484cf097a0f8c3cf87a316761f2c21e8437090211f42ba8d150a8d133e1e8848108fa15d429a8b0f12fd05f60be897f097b01740b48bf1133e30fc29a83d78d8e266a0bec2770b2a262c241847d07d60f5c4c985df02fa1a8224cc6d3120d0f5e5d186290ca61b744cd405d84ee16544c584991326017425e82770b2a262c24c899300ba1af459783d710bd129e007897e80bb09dc5f8899f0b3a1aec35e893d01122084240847f08fa014c4b485e31b2a260c37e897f06220c4c5978ec9084200b402e44998ade09dc2ca859d0d7a120c23e85df0932248c35386a105ba24f421f843d086e20841888313005a086c3b987790eee2cec3e287e101d2039c2a186df0c8912662ef8bf1133e09dc2ce86bd090611fc23e870f0672217c2e488e9072e126445486a705a627c45968884893324f4048882106222c1c1098e0284ef09dc4c585db090d09de13b89930bbe121a13bc4870bc625a45f8899f094e12644bf86f504ed129e0b484a710be0ecc491899f0e1a05a461f831f13361b4c29a890712fe28441f58dac87af181428884cf00d2128c219809507ae267c26c8339124513661a4897e87af128c3858a910fba0f5a25ec97f09332e644928094890f11fc24185c288d7301c66a880e88bf21fc22c844f11461b1414a89570c96361c1e144578dbe076c6078c07176603bc58383b5141a0acc29c852b0852335c39c844714062a743068ccf0fae1e3c3f781ff05c619fc04280af1c26172c0a684d90ab510a64c0852b0a72076c6038c0f076a28345d98cd7182a32ec077874500be1c4a1c1c52b0a72076c6038c0f160e184c2148901113e245466b8383199e2444106860508ed10a61818a050dba2fbc17443e992b220f44c9898c87072c1c58f4043852a2432011c0230086019457b41fb86462382021c4c7004718940b4804310ae24dc22f8023126a24744088923040e21f41c180e107d20c440fd83711142085471d892c83f710a431281690086215c49b83e906220e0c0708023126a117c4918811123a081c43e830d1c7624b410a88a10d921b2c6148a4300f607ec0cb819505ce23aa214c043004638ca1f4c3830046010c49a830f14510e0e01180431c9224d2103cb0708ae2d5c07581cf0626053c18c8305004e081c024854f150233ec6c28798840f151469d404382d2010c0ed8c0f180e081c1c1889912ca03ac5d94383840e05a402181db180e32d450683b5160e0acc1c1887f1be6115c07584d5029e02bc3b0438382d2010c01181db181e301c10383830baa2d74366887a817b076c1da8a0d056632d46038c0f01790e0e44b896116b9081e0b4804303b6301c6078023040e279c4b08383196a28341da82b3017b02f43c443838046081c312804313ce05a40ed85d5123222e400789af0bde0a541f4800f135e0a4e08a8d2d07e61342103c043001e05a40ed86250d860c3410389b1052622ec18f86cd0e56196c36486cb1ace0ed416981fa8527010c103896502d2076c6038c0f0df2) (ReplayFast.packedGroup 6 0x6c3cc472380361f9238dc01b16d10e3600d838c85c3006c170470f803635d2386c01b1a951c2e00d8c928cd3006c65d465f8036335a329c01b1995189e00d8c7c8943006c250448f8036123a0f0c01b03c1176600d8bd48ac3006c51e455b80361f8a27dc01b0f65111e00d844689f3006c39844f780361ce2271c01b0f85133e00d87b6898b006c39f44bd80361d4a24cc01b0e9d024e00d8092890f006c3a6448380361ec2240c01b0e7511fe00d88e488fb006c4b1447580362a7221fc01b157d10f600d8a2487c328cc0be820d01561b34502834912150c26079831484ef127c2c940f787c209dc184831d06d205f410680ab0d9a0ca40c180f7062910de125881284ef09dc0be86cb0d92007400f891304ba16d2184c3e102fa083405586cd06122334502890a86130c7413b817d041a02ac366843701e609742da8475140a03841848af110a910de36684370652060a21bcaeb02f90f86118817c87671364374427782fa1b2c364865f003a005c00f8a330b422ec4055893b0172206c1948e4284af0cec6e0417d82fa09dc12b831d865222f213bc2570d961b2413b8329179909de32f85bd07a202ac366827706261afc18184c5121509de32f8d2b04ae02ac36680e104ee0c0c18e830884ef038432f8d2b04ae02ac13b831d86d20efc6ab427784ee0cb407b42779a6209da07bc87901ee23b2184c90b01ee21ea13bc889165e213212bc0ab02fa1b2c364825717562304493865f0b7a0f44470832d152a215a12bca6d015628cc36586c90d9a0d2449d890b1356197c5f481a282fb0ccc519817d01560d24047417d82fa197c0558a330d9a242c5368333034626ac5f4892682fb28cc36586c9003a007c00b831c825b2eac00e801f002e0c6a055c6c90d9636ac363817d0b6a16ec55a865f0ca619a4118801d09a20f3c5e987cf025a02aa129c173023505f636486cb1b5628cc207860504ba16f432f801d003e005c268812d0636206c1998bd3015702ac08d412d8d921b2c6d58a331d8a134428484f90206381c3ff40ab8d921b2c6d584d101c21b3409680ab0b7904b6083811501c2088442140ab94223232048c6051429023e19288e08113003c5474029909e003c450401b825a248c00d802907c2232200dc277132e006c4c5825302f9017627d84e8803701744b4801b119202ac2078231172e16dc5f883b3133e264c3688b7e80bb10fc21e84370122023c04482570612102c02e84fb17e2267c212c56309d1095e055825712fd0f86055870d12fd0ece13b89970bd61c6a02ec05d133602ac25e897e81571c2c1f0898b015605f60be8992815702ac464802904a7120424186ef04a6267a055c3e1131602ac21285e912d230fc055805d133614ec4428117066613341d98922884b12641e883e1131601744cd80ab0902120c23f847d090e1bbc20d8575133e25a429d8807110a109408b84cc89332fc44cf86d3120e23a41928daf1191121e2ed848687c3120424183e10dde267a1f0c3e11192006c4b480290be20834502849887c30f8402e899b0156120423e85750a76221408b84d087c32fc44cf81798d9e20da055c17917e2267c30589930e4a2324055843f087a10dc048808f0112120c23e817d186a1c3c35086290e5608c452c896882fb01744cd848308fa18cc2f286a0815701744cb855b09ee02aa0bcc70b02f205f44c583e10bae17642f485db132625a425184cf082a1adc17f85670e45133e25184a702f2138c35b82ff05da1584267891f0869138e25184a702f2174426784350a46247a267c4a702f2019c05281b10b25125625184a70aba102c344891f085d0f860bc83e10ac61c8a1f0c3e1132605e40be898b1306125425384e30c4e25a224ac49507c2264c0bc817d1316128c5f8899f0ace121c17f85f6890f165424343e180ba266c0be84cf131505f61f089930e4a1764464872d12d21ca4492817d130502ae49180ab133d1cb639288c90e5708c438dc48308fe11f420d8b170d410f862f383e112d1179e25389ee87c3181400d88c904622d3402e8179064a0ccc19a892310be2fc44cf855f07c236ac37243d784622d320bcc5e702f214145f8899f0da21b3c1eb4505893e16220bcc5e70a0a13cc2538997130625a420681788c4f189c2f4817c82f305e4313c71f11d1179e02e899b13261c6c2f389830bb2120c23e86a10c5218ec454817d035d179e4c5805d1336264c3198c3b0bb31c3c4c585e50bce17644cb862712d11c3e39288c90e56177c387472b8e4a232439489690bd61c3a394c2310be11c9621f843d086e0244047808904ee006c4cb8969094e1c9461d85e513de30d2392c01b12d200a402e899b087e10f421b8091011e02243148633186a0e861d08a468e472fc44cf471b93261c2c279843f087a10dc048808f011213a438d872300a61c944928c348e4b01744cd84cf890611f4267472393261c2c38d84f3081612564b4849509951c862058d048e37177c2f5840b12d103162c680c50b1105f6240847f02f91c5e25186b882f3178c24081791b291c3e19b8996815309140544431886610c423680168e1b003c19a885e8767143425383b310bd1c2e13b89968e13029440185d10d6d1c0e1d588aa8dfb012c70146f5889a251a095c503025513f625384fc8dcb18145b340238e32008a2b7c56f0e49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x604008878d052a01ec0c9816b02ce1f9c01e8af3006a0aac139846f018e02920c0c2951ada09ec0c0816b1c4208223e4c31f00462b6a3bbc60516851c5e25181ed0a22164a34bc0230c491a1e385864d8c7a18bc3198cc71a2a0ba230dc32d10e5185e36e85fd8c2e185416545dd89a2129c1fd4501880616541ea8e9b169629f42e185dd152e106c0d382bd0c361a642fe44358c1e128c21a44d78822092c343449d857a17f216fc4e31c1d0aa6018802f06310a467648500838b1f9448582a9052207144d883b9052226ac3f288cd105225145ff8a05160e083416f837906b6269c5e583838dba18a40d1435b87460a3c656848085bf1f944668829128a0abe1818343075e0ec45028a11160e0abc100828f005a1cda0e2c9ab121623341818829128a0df44f481c50f910a4614889b1107e23b2148c2df135e1a543f288cd06fa23b4378866d052210dc41088ac85bf1b64363835b13610b2e2f18c9e85531a5c15487e5119a242c1818829128a135c4d385db0b2a0c4c5028aef005a084416f896d0706127416589b0893b1f9446684d7134e2bbc4568829128a1bac24e822f1a4a115a24ec889128626ba1c1c7e5119a242c1818829128a19343ac42df934e0ee430787e5119a242c57788ad05ea281418183130d2a1f8c38b86b90e12123424e81db0af624ec1c182de89af1f944668829128a1ddc41d83b9108222b432b870909ae1c8c4d848418fca233441489450df120ee3bb896d0bc60ee43f288cd06060c4c4b686050d2a20a44a286f9115a1f8c32b86e512ba1ac41e8848d08da108c49d81450d0a17544d8477785ea22b43f288cd1052251437c83b88d2f242c3f288cd14220c9c69842a9921626ac5f489b105522f2a16fc7e5119a085445689af060620a44a2888906e2358c37486290cca16ac49d84630a2e151c3e5864d07450aa63f288cd12160c0c4d58313140a00b441489451a821b7c36e8abd0332119c23d837905520b7c23e84870a361dcc6c042a9921620a44d587e5119a0c0c4a286dd0dbe119c23d88ed06f21ddc0cc8cbf0626281401683b5055230640eb84fb0ca6146c34b4839886e23b241bc1f1014920c62da846d0d5d208653189a6903f0ca4476480786f632223bbc9c10ef20de43bb47ff813a202a153ce75054d1fde41586b48fdb07a40fb80a48fcb0c9447647e38a2e0eac4d587e506fa1f8c1ad47e58da226c226bc8ad1796281426b86dc86b726bc07b80bf1052251436686cb12161f94374835b11120dc41b788ad0df223321adc9af0d9a242c36580f7017e0d6c5ab88cc86b726bc3f286e906b6242c1be80f715fe02fa3f2c6591c791f8e49386dd0dbe119c414894507620ebc05986f117e6185415a85608faf151c27c87c68f7f183c3584757894610ca38bc65d0c9624ea384c60f0e2d186612c833d10c5135e47682870d2a20a44a286d312160c0c196886303b62cd450686df06260ed41bc837b0a5614e4071873105d2384c057814d0c32185c5ee86c101a7135c069449580ce098a068c3a30b460c1c36080d106250a463368287135620a44a28291134e02fc36f86dd0c5218bc31e8495160e1ecc1bb837d0f322224476890b05ea13ec1ae82950daa145c6c3893b0272127c1a680d9140e1aca148c6df0b420a1c4a287090dba119c30a85150c86145c29585310a361f843ef88890ebe1bcc3df89ab0cae20a41be837f0702242c33e8487052a1b5449d849f00f60d3423c80e1194200fc5a48863027225b40eb80c91b2a0a42384c9450a32160e36e851588ce18542ad4495875e0ec405982b517e61cc2234c2ad01490b5e25185ff03ee07a43844267969a36e2113c40b1a0a0cac24a40818102253c0ca420781ee0a1c103869513d623cc13387d7117a089c5c4426791e608543eb88bc844f22f4113821504cd089e45e82271a72099e07b88f2844f1b1c47e80e1050e1a5413384d50a9e0b5c473822711e627ac103858314a616c216bc13d01c21b0c20985eb092232bc28a814518c2134a133c8bd01d61b1c47e84bb0db2038c07780e11012238c4778b2b09a2239c1e885eb0922106c211840900b605143d38b03195e1f0439985190aa2151c3ab846908ce0b5c1334583827a1a544f588f3050e081c361880911c6135428a84130b0623ec3eb88bd042a03bc2d686c70d76166447e854f08591f763d184828faf0ccc05188e0844f17c41f584d101c2331445e8109044d1f3e30582d310560ebc2b38c648ca3194475a47c994222332103c89d0c6e23ca0f0c259117505f6336809e815b02b40f040f7840e03dc36688ff02fa08341188a0511810f8604c80550d69081e519817d01560f8411883491199006e00d82068543006c15042e980360ba2117c01b045d188600d86208f8b006c6a740038036000a0d9c01b03651f0e00d89748f6f006c74647b380361fda3d8c01b16b91ebe00d893e8df7006c37d479980362cc237cc01b0df1074e00d81d28f1f006c612478980362eca3b7c01b0edd0a6600d82988ef3006c55447778036278a3b0c01b180911ee00d847a8ea7006c6a147518036280a082c01b02091d3e00d8d468c3f006c30f474d8036330239fc01b1d290a3e00d828e833b006c0ce473b8036345a39cc01b1d311cc600d89f88e5b006c3b0472b803638122cbc01b0b2d1ca600d8d988e4b) (ReplayFast.packedGroup 6 0x19f414785d90b2a36541da8d35015e1b04182808c8bef13cc26541e183c222e4158c6cd0101078634888b1065a00a44278081114207843e288a310022af445a860f160e2c7c158824b108617dc1d7837f0ed917de45182d3056628344ad84a31176182c2fb48438f160cb442788a110020a3c1da83b105c60ddc0578d9d06450ac65838b1f0826176c2ca83e9042e0844399877b05621714336883d051e0ed436e879905a618a425186b2907b0afc15a83ae856308fc15d82b08f7b170c3de85c68fab1ccc2e185c70ef61ef615e823e8d23020419680290d221b3445c8605115a1b743148a270b691a4604086d5116a1ef437580810faa0ddc1ce8691177a10da3eac8b511421ef41968029115a213c04087c51146200407b86d7144e22e45d2845d0faa103c12587670b6a16ec4a580d90d251f5636e8bbd0c5a0e041bf877917ce1b7c28c842909f51ef6040876d8da622ea232cb070dfa0c1467943e98622344c6648305060e0aa4232437594fa0fa41654081810222b41968028810302043de42338eda0f7a040c0810f8a227c45088a310020abc1be86c7117502063e2889f06060c3445088a3100222e41ba8081114e1f54188820d1dbe08cc45847d5914e227c18184a70faa22c418980e110c11f564518b570c4108ce188821106261b7c46585390a561f542674081913e1b743148a0506060c4c075887511462004157837b01c603bc070883d045e22c4397823304022f740ad8080907b078436f86dd08ce18a410688a31002051c60c852b11621cbc33481a303fe167428a85e30b8902a61d380a88f8b0c9444d47bd865a213a2acc4031dca137c6ca84e3024a15620f0c8b706760cf4450884f00ca07823d9c1ed10851e9609984f309dd1e56317863d05d11e064cc8d9f0999067e196886f033e019412c89e4893b183c24e47578a121f8c48984d28e3b08fc326c781099d169e2718558893b01a42888756884b025412542b986060df439186f3057206721f4c2bd0df90f7e3ca8a7d0b3a1cba18bc3050e5d09fe1828c130e5d096e62b849d1751010620185e318ad008657480410042256441e86f883030b5416d81638a8a10fa010c0210083058c48a402193f621b445a802113be2d5c449837103021b2c02041818042277c0158959107a1ba4606817b86fa0aba0b1c0210d9a277a015c02113be256441e802b0e461b1c4f0402b8d9a2452010c83d12b2008401589cd028e22a438686df0dba1e8c29c88f702c605ec2d3832d199e21b20bdc0d11a25058e15483de828f17a436e862f0302034432f402b804222a44d58959107a00ac0bd8305060e096c4bb86df0a760c6436e80e10c52051c2f1827f10da1d645fc802f004a058a13fc25b12ee22a44d5802102f61b7c36e8629028e178c2958307060a1af42d08959141a076c69a8c1907d20acc28a86fd0b89096e47b88a9135600844ac883d07d60cb44368dad0f1105ee188802b841a22a44d5802b12ee18241f58a010b7d00ae106802b112622a44d585a10042256436f852b0a721b7431481a30bc605ec436810f17f226dc30b84030cbe156c3d187450426219a0bdc6dd00421b7c29c852b12b220f41f48789160e03bc28a872f08ea320a0b1cdff136d008601086dc828b13cc212402184b6058c45489ab0c5200842eb85e3148e25da010c8a91356096c2d081630056224c4fd886d12b220f4583802106260c44077817b0e5e19040a2417b83fa16740ff890d0b8e129c2798977080626da0a2c9fb10da22a4015816304b62c1c010831301de0c442d08959107a232c39787370f561e943de8753051a0c5c1da83af0dbe075c147813f028a146c28c849b057e0aec26e84231bf9008631489ab1126256418183050dbe23dc48a846704fe05ec45a863109f6145c11980210442090c76e85bc804300844868c3d094e26dc7048ee4846708cc1fb85bc82f70a5436b817a84ff18a44ac883d01c2045408383190042083412182950b7a09fc45a83f1003e084c31885170ea1096e45489ab0056224c4fd886d12b220f44e68a63116a188448a8b07163e349414a825a82c722a44d5802b112627ec4368959107a2c1c0b189cd0c422c7c6928a63122a22d4161825b8dba18a431e84830a2e05ec08a8eea82f70d7412d8eb303ca1c720b1c9ab1402051e20781a30b6a08345028a27122900ae4fd886d12b220f407581cd00562bfc1da8b0706320c4c1bb88f704061d9c36e81210f660a340a380270e5d00ae41e895913f621b43e289cd01d622a44d58319041a00ac2f18edf12ed00ae07583130d7a0c641018b57160e20f44ac87c5039a0ed436e828d0dbe1cbc6918aff198e1454013802b0b8a051c0bd823f034a1dec3b2816283eb0c6467782130ea1079e0fa81e701490a66326870a85230a4414c48a9801e2ba2452c00f09762b8407b80be86e70a1c1b9488d830e07e2442c2db05aa1202326c64d0db9217e254838e908f15b42c748438a121632420c4a71077128c2c948218bfe36323f1c50914611e3642a884d13e63aaa2bac7a90905116630a86dc852f14344f7427b84f615da140c6150cf909ee05a857484f3153c70940ad829202b40a5420989ee2e6a0c0c6dd0c5e0c446898ca70cbd00f624f806a806b195c4054011852a0044227845904f2255c3f3807904560a02008c351052e)) (q (ReplayFast.packedGroup 6 0xa6c014427184e200a214ec29d00510a7e14f802885d70bac01442e785ce00a232dc2870cd5193e327802880f301e4014427584ea00a21b8c37100510bc6178802880fb0a1c03e464b941e00a2152c2a5005101ee03d80288c2b198c01445a78cca00a2151c2a300510aae15580288aef192c01445318cba00a2260c65b00510d7e1af8028845708ac014421d843a00a217ac2f5005108a6114802886cb0d94014435d86ba00a21b5c36b005105fe0bf8ebd0efe2772257c6df06263454298854103eb0c140fa4223844600a211cc6dd0dbe18c4320828b0a3a13ea058c0f3047214d45918027016109ce46b8021126106760ce81a90b4d05d6381802882cb09cc01440638256102c03483a70152018c435415f895e153421d86ef0cee2fdc2e088b517c6130462a827b0aee12043d08765005e05d4066873702ca057a021c04300510db6088836d14e21d5c1904585878e0f2c2e342df998e1b7436f86150a820b7a2b8c87d0e2e24821c2c38510a5155e086885688fb0db4014438596a20d3608686c710e50a8615080038b961364439800310ad0bee2ae858c85430a8442b810d063d0a86194885283a3195441841c385f600a2086c8590ff2043446a8854821b04341c241278c921964096410d800604343fc8859166a336436f8cb50dba213406a8029024e11f443681c307620df442a878d069a374a0e1c3ad1c81049e29c83af076a07742b8874d0c2a1bba06ac0d705421edc39483b4800723944388003005204343fc88590dba18a406b80d5109a049c1be88550f1a0d746e982950dae3acc03d885b032e29542c286ec824f067437940d788e60dfc4ad40d590b21fe447288710006019436f88530a621b7408680d707620e043bc80d50d0e3b0a06ac86d0dba119c314802909762164434855b0a2a26840d780d50dde014c43286fd0371035e472887100ca1b7c29886dd08ce18a40018029021a1fe442c81c303a21de4262856110da1f6c317861510d21bbc2ab80d5934206bc30b885c8007214c472887100ca1b743208d4110da298c4348cef0dbe043425d87f910b2181419288510bce217406a84f30dfa1034413800308061bcc6ca84e11dca0e0406b81270ec61d4a06ac4cb099a338c0708307060a0c641068213169a03543a848e58d9a215442c87f911ab39ac15ccdeb057123465db802891971b745de86390c5a0dfc1c0877917ce1b7c28c84fa8caf195c0144169894605a2464c115020e1fca45dc29515da1fcc0838eb286a3108467f841a85f30be41a883c09173007c00b801d079d22de00788688f1f2fbc3c7472b90ca003c4d1422d845a00a2228c3af05b633bc39584c5198e1d4c22884ce8edb06fc3b6416983ce05a23cdc8d30bd2231a1c3c4cf0f360e1a45acd8504f61262459cb73005122c60078850915f0be401448ad86a200a2455cd5b10ed0d9e1b3802891530ca443c48a796ae37a23f3c1070fcd1e7649689cd13a2223c38c879c8fbb0f143ee83e2913b016c21080b50299219e2018d9509c212cc0928560906f1b24365812d063d1f8e3f288cc8fa713cc274477f80421f4c47b46fd90c613cc43244b5896a15ea2e1c54d0ddd12d628c85788397072c0ee8498834f100c2e182bd0fe21ef437e877f096a024c26f81a71b29130629484c08f670afc7334747857608fa292c7bd1bba1d1c3bf436183ca20da01ec4a3007909ae04788c083d700a4135852503d60da4490836906de23041b088ff0f662e3c577892c8f67215c5778a6710ce24b20f5c26b03d624843a1c32911cd07ae10381eb0a4a1d0c36486cb123e13423a1c0e10d9a1b243658c1b14222e7a225c2211dbd081e199808e83d71cd429281eb040e13f4470832511821b0c3638696840f1b3437488ff1296038408b8a11118107ae58e84fd005207ac38c8329040e05fa0f5cac509fa0f94366831f01ee1ba431486591296132c0708117022a041c22587b30e862844488817f0bca07aa3a1c8cf18e622f4336824d0e851ece3d988cf1aaa235a3d9ca11122234e40bf4735967e227a135c26b0a4b207c49343bf821e1ecc0f685090fc614947688cda86871424266426b805222741df41a1860611141358bdd0686068439a48a387a2134244ec36906de23041b088ff060603dc50d892c877f22741df863786660c721dfc89d082618dc45180f709a238dc1df48a381ee29ec3744637913a00a431b8acd11431b3407b8910840f081c429463781c21b345778215122e17a45c486290c6e1ba438c8914913f067c47c489d8052023c46080f7125a226e57785f490eb016c17047bf8d2a293c3df42d78e320b5c4204867841a3b7a430c6dd0c5e18f418886df01a2168c5688482805300a444e484f89e613320b8c01302e1210e00780be8f7313f407b87b88c3f02dc30f42b58d420ad417047c594161b6c31e84ce8f0b1b0428d86de8b6713444a5896b064105f631485b302fa1a822f9c60b013a104437f85f30ac61032046c6a3011a1a823b6c5490b1500a619480288d23104435b42b18bfe1c220f0c6a30d420acc046c0b705c1020658387848053020445087c5065a213c01486911162078445382b1117202343b648018b2a171469182bb075d19fe41e867e811b228c4008b07163e1fac3e5878b1a4a0a6455e86dd0dbe1e6431e85430a32146c3778d850de6) (ReplayFast.packedGroup 6 0x85444781a3081e17c43148ab511061fd4064873706b20b744f485eb076a1aa4351819b016a0afc2404359831a21dc08c81df069a083c43f87fd0426085444784071112103c55a87f501921cf410681a31126307413388970df61b5c43d434d90ee281443d846b06320384502887b080e22245318aad111d097e206871e8233063443b8119140a21ec235825f111e063443b8afb112a046420388890db20c6455e887901c2224c36e8629099a13441e88d130bd2220c17a8dbf0856129c417864484bf063443b8119140a21ec20383591111046643c820d10fa063443b887f0ffa097c44984c3111e0cb4426811910f605ec41f8898823321fc3fe832d109a2c1c1d187eb042e084436688971a4a13dc06b86dd0dbe19f408c847e84bf21f40c688770b82223c43f87fd157a225c235887b065a0d345838bff04be0d6a2e0c1af0ea6165e31486dd112d130e32b868283bf21f40c6887703be224c261887b140a284401681fd10fe1ff443c832d109a2ffc4c282af06f2194a261c87d031a077c26184f78da62262261c89310ee21fc3fe844710f60b0c6a0846b8d9a225a223c17b0571077e208887d031a21dc43c85f90cda1d2444c840710fe1ff4196884d02f621ec16186cd112e03543a786df02331464377409381ae1b7c1c0874d012614643f7867d0ddd042646a82c30222042408c813918f104ae31d82dd18d6310c65f83af076a2c5427b844703361dc43f781df010e1a0435240a9874e01a4054812b10d502c605881bf023910ce17a8708884b0cb443c440790f222a443e800f07170cb4426427b8d761eca12dc2050b2e1cba0a1c5c1028639642a685c3057e09ec39241438906254c2e084e3116a0ba45bb87548137026c0a181db0f4d050e0a189d30f92279c04d81bf160223745728937039a226400789b112ca188448d8a630e2a0a541ae882b0fcd050e47e8143065224da12ac2951235050e04d81cd1132241c4f288fd04aa26c42f387c913ce1a5458088dd04b608341108319121a038427984d107a2050a12dc8fd0c0a026c12a89b10bce1f244f3890713ca1a545a785bb160223741e88dab0286213c07086d715ad050e0e381d712fa21244de840d104e178c2018617083e050c12d42f789e617dc2c983d11bad05b6083816c81372b6c34a809b0f92279c59a80b1113226c4583838b126e1ed466c896510921a54172801112361b7436f8a050a720ba431789d30efe259442482e50c0a0bf4372822d06ca195c34683f1169e0bdc15184ab080e1aca1c5c09b0f92279c583896510920ed450687990f12274c077860505f208b432b85b685f333bc1fa846a85cb33bc1fa865e8137026c4d88255801e1e9a0dac49f0985026e3d381b50136274c4b28849076a1be416d82d512360ec412a8849087d09561728544836b026c4e9842512fa241c4f2896510921a540da8937076a0ec469a891701c2213c4de8255155a246a12ac3b105662c1c32b8a05041a1a0c23283de836b026c4e986570bfe22bc0da889901d6284418c891b11fa08341c582f90fda22b40b282a2836b004448d8acd03e622bc2ff83650dfa10cc0c88075036a0954052409b8f4e109448389e512fa17a41da83b101362bbc6908a831235026e4b28849027a1a5448b80e101d622643e489e70c42246c1ae87150daa1b5c0f2836111ae059403d809a922f0acc0a7854500b61cc2219c1f308651e9e572893688670d940cb44258976241c4f289651092104c2f389d30c1e109426a82270bb6165458383e90422085c39987a70ef610143de44258bce274c25384a319a223f418c814f041a085402b82f508661094131490786763994483891692571d5c42d4799960e1e62492c6d512471b5c46b49178d86019457a49158756060c5a9861c9227132c4cc83fb089a127c2828c950b2505b60b6818e921f0cb44774907867a0cec73286c304b22502478c871001e26ba400c85d001e25b23acc8e111be22b430e40b38bb61654059467f8422085c2ca85db0fe20c1c4a987330f161fac3bd829901670ebc1d88d230166343a14cc9910e8e1712067c5db1a4a16543f88a630f5a297c18c83110c7a0f141548305019e254c3b782990fd61d6433f880108ca171246bc01f11ad23a647088ed11cb003c42948b7916e269a46bc01d002e216e09c885a916f22dc496436d8dae20c2014c36d005122ee45d802885f30be401442879d8e00a20f5c28703d523565648028802300440144035806a00a2328c65100511fde3fb8028854f0a9c01448319d6600a23e7c7cf00511ffe3ff802885df0a1c1774235846a00a2048c09100510306060802884ab095401441af835e00a23fdc7fb005116e62dc80289033206401442c3858600a2405c80b00510116022802890572bb401442c1858200a2412cc1f00511f6e52b80288f6f257401447a192be00a2355c6ab00511e36726802888ef11dc01446e58dca00a23bfc9a100511d9671f80288eaf361c0144753904a00a2394cda300511a3634680288137026c0144295852a00a201bc03700511c5e57e80288e2b35b40144225844a00a2381cc5f00511bf663a802885ef0bdc01446ed970200a2343cbb90051047608e80288cef2d04014466b905600a2141c2870505199656380288cc71c54014465d94d600a203ac075005101ce03980288537))) (q (q (ReplayFast.packedGroup 6 0x1b3411b8151030e1d940f5818900aa098435a41898d8e00442f787650cb21ba424f80a105da15b435a858f0cda0624378847906fa0f4445f8e231221061e2f78053002e1b1c00886c9025a1964374890702a60b5c11b81510d9a127c1b982f50d6a015404c80a103f50546279884f09de09dc0c381510f0108de00b86c700221b2409686590bde241c0a982d7093e1a3c374836f04c21ad402a8099014207ec4aa84f30bb907ee00b86c70bde244c28481f9108d054e2f780170d8e0044364812d0cb21ba402984bb1086044c1aa88c106de054c26a8335120e144c2ee41538cb217bc36386e906de127c49481530bba08dc2c7856509ca0bfc35a8055059e0b340fd42378bde1b1c374836f0d1e15f411b81ad07c1177624f86590d8e17bc13b858903620f8617f83e103f1054e49484ff04ee054c27743558d8e17bc08d833101661ba41af88ff16ae2e3415043318bde1d9216bc9270bf21f944668829128a02fc3d88d8b0165046e198821515820a82089c92d1086269a00bc5ef120e0d542eb80171a5e0bf435c849f1211005e1aa85ef0d2a03dc00b85e30bb6044c3448972802f17bc32480f70d0e0eac25d81eb05fa0d542eb897105ae1a0435c86e9093e0d8c00b801d08b619f408d85dc8d031a5432c86a31761192632489710d0219244b882fd06aa175c2f786890d7203dc24f8dd10d4717a4569464985fa0d542eb85ef0d2a178c2ed81130d121ae44b9849f15a6192422787768d130bf438443558d920d52310c907113d0d56199831d0bde18846ab80b307660d5407b8339114e0a82310c6210d0335f432c8017003e00741e7871e8c43196434a8bb1098218a455182150c4119f6284845a8c430ccc5d6461b864a230230bc801124117e64d681c5124d17de39589288b831fe442c829110e1165e52688d88ad3230448e88110522249a299c8090521140e30285ba89ef2c340bf446b84561e32231c8e111da02e447b446180ca24ca218c1071679045e08b80b28853100c62b433186620042054c50300d2183c344840b015215a421843318b4212ec4218b8c865f165438f41ed83da02ca18fc4d3021f043c05942f7921a02ca173c365016509560ec8d0116450906110824081370b34131401191fa186c58088dd15ca24dc12a89e70022259404d817f05831b7c65f842884ff0cc40cf425591fa0ca400888fd065e2c0446e8697063d004600880f711fa186c12a8b0111ba0044299831084ab2c0446e89d3042e084400888fd04fe02cc1948937001e09544d8427f92ca212458088dd160e1ccc3ae809b02fe03ac5728937039a261457f83b50292151415984a1025109564e98b0111ba085418f870504fe038408a810714220954448427f93a62c0446e821506e2083413f807b0582065c0ca82e711d509fe36586c91acd00464f38adf10e6026c0bf8011157a274a008cb0111ba279c56f8873160e259442485a1002226c41488b2f04fe2b02008cb0111ba118447e8011104e1034279884f1dae2b3a008c4630166168456f8873013605fc4f38b0111ba2bd44f28461197e25f42f582f700220c6217bc4bb12ca038442789bd00b3100c1d64011813605fc4f38b0111ba279465f8b070bd6259442483130dbe284435f830512361b74233863b0ab2004439789bd0e4e34d402c81bf05ed118e56f8873013605fc4f38b0111ba118465f8b0712fa259442480eb198e114c18986df0632120c35f875f12a61b741098d3500b218a40d781c102961564094446193ce2b7c439809b02fe2af44e98ae5126e003c2f389b088a303ac05941f383e602ca203c30310c10e2e50286dd031b0344386417d87a22efc0be40b3915202ca0a2ca050dbe1bec1458213041e13ec0ae873c816b2c1c13782e48167063443b838b01662bec44a87fd10fe0514447870d016a176c20386dd028e0b7606883e8816705144478afb112a21dc1c58d2505ba02d42ca85db080e21fc05984510b561b8c23184fa88a321dc16e838b016605144478d25080e21fc31e842589f61b7a059c0b315f622540a2888f016a16542ed840711121ff436f85190a361b041878a5f07d20f446ca84d309e6222a1c5c877112e21f443f87fd0d9a21ec22386c711310b760708a1110f611ac059c879071602d457d8895028a223c43e887f06320c4c6928abd0cfe1ff418383a30f1602cc2ec80d7057f0a3c534419b8dba1bc437985190a2905e60e38730828b0afc43c818d10ee066c116887d080e222405a887f02f221ec16e86eb08d632fc196884d08ae3b7c57d8895197e177c203888910fe220c0298145111637c41d6c1df0dbd0b7643e80b5080e21fc3fe88990d9a225c65f86dd01ae1b7c5de863911962f9c29581a9130215820bcc18d10ee21f443f87fd088e22640bc819b045a20942cb85bc82f3101c0bc8888857f066c11688930cae2b720cdc87903360c9443b41df9dca13ec2308dbc833721fc43e80b5033603dc44b8cef0ffa035422b82dc833721f443f87fd057e066c1d782dd0c1a075c14785d906f2077a1acc71b069b183424042bf90fa21fc3fe83b1076a0afc442860d05bb109442642bf86f60e040efc4f710f5066e43e80f7112e21fc3fe83ad10f204640e3838a82330b54442860d08a102d643e840711122bec44a887f0ffa063443b81df02320d341068213041e) (ReplayFast.packedGroup 6 0xb5a08cc13f038e179c09180ef005606941d782d50232119441680411039069607581230056003c11c813f038e075c0d285e3037218341ac85d905760044214850e837301340258c57105906962f380e1030f2ab4482414187560c3413985e70246103401583b50762303c1598141029a02bc0218bff070206a400886010da6339a0a0c3b107560c3413983b50566303c01581a500860b6c32b8605019f08b42db4043869a1cc2015c049001e0f1c1e48815078a10e44a289510056010c2f38939019e048c4a484df024a04fc0a083b507621074159861e819f003c4a2804912a200ac02189590bce24e421c83c5078e0c6410681890bc62a5c74e8585083e106c41e8a190f76126a021c00d000e20540248985008602cc0e680eb15fe0ed458683190a8a0acc10d87750931010e6a0800f128a00ac0888901078a0f1c02184a7019e24e40df85eb08360ed434f86dc819f0d7421880ce82230c0c5f740cf852a0d7441583c28057003c4a2804912a204f450680cf00562614051822d022224040c384770e52248a0c3c6091066103a088c443102a0c0c3c740cf80922544007894507960f2436e8aab0c52240436a86050dae36ac2da4049801e033c40a83c5128a2af44ac8049141a076c1da82d30566298c0c38111127217a448b8d13061e2fba0c3c37707920f1c4a48df309be04844718767088600342ed8e9d0b0a2644297823e82230f2c1e284f50222176c52f8e9d0b0a16ac106866d047a18a430786b304c6123421381b90af1044627a832b0e42102c2e98549024215e40a6848d16b5033e02481db181e1e62024c13d14c6012440a8e57157a256406783030dba24043148111063208340c381cd15fe0ed40a78545056602bc398418785ea02cc362845f0e06248a088c30312020f1409e80eb061e02cc68986d70bd21b5446b81871271033e5f7804980920c4c136845080933494531830d001e0eac35e830506061b7c55e86dd04e618a431e82bf063203ac27d85170a32012400880cf0c1602743e786b5093e3422024c6dd157a1bcc3778381063203ac05980e10c520eac186827314c604f4024880d05ea0a541ae88311255012606b831901de2c1c0078b1f0ca61fac1478281076a176c05783e9029a044402442bf8dba1b7c1828d2514c62c1c10b830f17b22c7c23f8519059e004406b86f3057e1762167c6dd0c520eac1868abd04e6349453186eb0c1619fc3ff426d82e6003c188808b9a4a1b7c36e863d0b462b4427d40818c0e2522018c441001e336455e80810dbe146458386dd0c5218ec01880ef05ae09b4045883d057606bc4bc86bd0b3a1cbc188426d801e336436f851900620b5c077851b130a11041d783b105b2071c1478653199e254c623403188822af436e863b160e1b7c28c851b130a0c4c18c8bd90d7a0c1439780270062053c0a581c704da0ebc16c869d0d361a7c147872d08461df426d823f0b8a2eea136cabd01021b7431d83130d7a18a4045883d057625e40d7408b84da110466c8abd01021b7431d86290dbe146428d8985088a10ec007808b17b2151421f88cb035d022e3148b07130a003c07782cf0d7a0c14232808b0e821e7c1f182d70ca61cf40e381a50e261eac1da84dd00be1a7434d869f082e36d216bc8291bde048c416408b8f262cec045838917ce06ba167c6c10622081410d872f0ee6022c3c9859f17ce0e22136cabd0dba18ec36f851d088a0c0c5028a11068e0de40778201049f086c13687830ee508de2b18010810304f41d588b70102244428b86dd0c5218ec66c8cc701660a541ae88c9117620c40f282370fe502061278a05059e0de42228303106a254436f851d0a36152c3608347040a0202141c24f140a05cc41a8951059e152c14142cf906a254437c4283850626cc397428386f20dec181800b04020a0c1a3429d8dba119c27d428382c21da44c284bc849f20d44a882ae848b20d44a88447002108de060875680c71434031421f867221a20afc52902bd07ee0cb80b283d702cc1b28190830f0f940c341a78266149c29180df099239b20c4ca010d05024e4ad86410c62024a0c3c07b155d054e127812e82a31054405413b82460c4a093c59d1c19048e070884e823723c449a411391da23bc1dd88528223100c53e85e906ea069c091889c81871ec405940178bde005c226883680fb0c9447440398d96005e36380110bde005c0a88127022612ec41b86e9093e1b3408d82d302a606fc0618187022204ec0c480390eca0ed40f5403981861ba422781f9035600e426880df07e60f3417a83730506087c122820a8073132423c829d007201f20c4c589099a06c4446411182a6046c3638011002e049c2f781130d9a1ba427e80f70a120efc0f384cd05d604441b941878236054c0a8884b05fe06b43b341538d8e004400b81270bde20dc24f81510b1e15240a984110d5d054e6258010823717bc3638011002e049c41b849f02a2046a09dc1ad154a213c09d411b88221ae2089c6c7002203dc08987e51086005c04741138bde005c363801101ee241c16b801701ee1b1c0088843118217bc364812d093e044c0a88411023619720a8c0f7002e17bc0a8844f106d05460a884a30d8e004400b85ef025a1964307868e82a31b1c0088907002e11842f7805314921b240968659093e1ba4347815305ae)) (q (ReplayFast.packedGroup 6 0x1b344e8412d81a624440cd8161008604b416d8951106a0a3a0b0c043025a0b5416d8951106a086c0dc83b0825b0ebc069891112a220d4021860d106a0ed40eb85d90335034e4a888350df2010a043c1350aca13b2021c21b001e021c363812d106a25444e88043160e1b4c488830317fe284450286df0dba03bc397846704020d1c28e854302c21dac3e84043810e04b428f80870d8e04b44e8883512a21e240778b0703b60ed450682b319b2086c059880706062814141872f0086080410280af1c260d1c36080d3029904b6043821b025a1b443638049108a25843c480ef03b60ed41d882b3160e003c09e817b100e281410883a30ca61f2c40780b7096a151c22e86cf11ad05ee3638049048904b602480870d8e09a4181800f0006021c363804912c2211418980e101de038c5ff8a0504221ccc157875d0ef60ddc1bc823f0e7e194c1ad83b5015e00840a68129025a04fe25384cc825b2584422897b07be17ca043c21b0166003c00183ab002208e4024824f010e0c0c0bd83710d921b2c096807b027e2b2c0cb8587099905ee024884512c205ea043c21b0166003c00182390092093c043891906ba0a54098836d04562202043c21b0472012412780110166003c00183310d9a13f4010880d120236ec482808706221af41828307130a0f6439b87ae849f004405986c30756076c2ea824506e21b3434b8ba0848b076c60780b3001e000c4b089190f120a54070836d0526220211cc011043602cc0078003106a254411c81db0e460ed448882d306ba1b3414a89d111921b741b686290eae1fca11cc21b0166003c001824512220d7414a88c906da1fcc115c079105611ac1b0421b843608ac4a88835039a03ac1da8aff02c60acc18c814f122e151401380af087908ae10d8951106a08ac0c0c1cd01d60ed457f86f9030108ae10d8951106a1ec210dc1cd076a07340758aff06260ddc15986bd06060c6464b814f0a8a05245ec8217015e1cec090843d087e1cc41e388e30bc21d9a08cc0d702320e043984163839a03ac1da89850f622bfc18982d90606058a0eec6150c9e235a043cb0707461ebc043808506b5072e483886e838b019412c80108357000c00780c3054106662e58010832b0a54478813106da220403c8195105606ac23580a482630454083888081cf03d40738750817f113c37a406f86220c144a987330e9622141da83af03ba072c15b806e812f000c05f8096818702fc06188a50005030e0018097801e305a039c097018201cc11582aa817f2df4001c00311d9024e16382a4800704c405f800300220eac0e285f9065a218c0ed809304720662049c32d10c607141928093045a04c40ed80bf135a0eac2fc890b0186000c0088945105223341da880707620de410d896d0c121b1c4d7859108ae0ff430986d1127508e638084f68437178c10d86950c0a22cc39883d1015e352210dc6c70b210716001819b8da600420ccc00305de0042098c00300221b4c098416d86ba02ca098c0c3017e024c2d080030022251441483ab121617e430585cb02fe26bc3f183031422350436e862d0c7211ec0cc8a050dbe0de4016877909f6146c28e86c1068e167412740c3875602fc00180110da617e437b8839012502fe00180110d861862049c3b90006004412c8093135e000c05ec6c70021024e09889a6800701940018093134e04c405f40938006024c6a08829128a000c0b687e3045a01941d586d90d861bac04986950e4e071409e88ed0336232c21b80c306ba1b5449282c50179066e09e8b3503b602cc1da835d124a0b4c05ec6150cc9024e0cd8945000605b43f18065027a1b6436186eb075605fc0498b350c8a02f405982390389066e4a280d7000504660cd86de812701940bf8829128a000c0b687e30126086c17a822d0cae046409e8280843720a44a2816d0fc6086c147c60d0bb1086e414894502da1f8c10d83b0812705fc0b681d7076205b409e837d1216024c059828f0473195c11682f504710a3e285816c8127024c0b64281818608e6492835d0cc9069636e86df08ce08e41c085d9090e010c30687c70fbe0ed40d281cd0a8508e636f83b10336086e57f81b9838e0d620b6c3270219050601c89e902fd04fe2d386e88127251441487b10fc5000e4d78e5f06fa000c50680650d860eac1a085f90dd626bc001869701262332001c9af027e019436183ab068217e4001894510520ae4728413f935e00e41d5837d128a20a415788cd02470c9423141198232269c091813180921f8a08cc6d90d860eac2fc890b0dbe1bac393869506fa251408c41238d860eac2fc890b0dbe1bac36c87270d2a0df44a280bf023316840cd4093866a0432025c60b0021010607580e301de03841d5830d04e600ac007813d0bce048c2068141037e075c0e3813f0126012c08c821b061e06e439b86e503fa08141fb885b0dba08e43c2873703fa0fdc0ff820501660ba43098dab0dbe12e40b68543008201d43e688e7097a04c423441b98092003c0dc426d8bc6108a11cc4670dbd069621d81a4843700ac024800f199e06e636f87cb0fc21b742338543034b11143214119898618041068011199e17644ad404b809a012c416881d09be010435f8a1d0985024e0a081d707560c3413985e702461034075802b001e046430080110dba1d3c36f80930a32) (q (ReplayFast.packedGroup 6 0x236a105c01700ca0eac1268341064a230c4fa88db0de22bfc336812f0822097413086c9183609cc1058a8504e208fc2d3807b0c95090e30d8243137203845ca827584ea082a146c07501650a2635c858f03ca19aa017c509021e1332012c02f004a04b2141c10f17f1033e314863b019d0a060838115103509be31c871c826f04dc266426d84ea206a063c319062203e4182875080cf019c2528075018d09a603d82aa84b702940608494837b0e7c0b381bc818b1634062825983ca02920f8c1f10b1d093e17f8cf883f315dc3fb41938946210430785890362012417f8b33123d05ce0b981f8823f05cc08f407f82e601fa059c1930165063e0c780b283230644059424586d602ca11fc371016507960f280b283e307c405941e383c602ca03ac075016501e603c80b28217042c0594115822a02ca0c2c1850165062e0c580b283df07bc059423986a602ca119c36f016508ae1b480b2820f041c059407b80f602ca0b7c16f0165059e0b380b282d705ac059421b8dd61892102c6eb0add0806375864483fb1bac39341c78dd615aa02ac6eb00a900462b380108373141c00841a58b9a00420d0c39b0021065e1cc8010832b0e9400841898b9e00420c3c391002106061cb801082f71a2c00841798d0a004204ec09d002105a6367801082c737bc43341619bde10b209dc443034102b65ec80ac82630f2c12d401b802e006a096c5eb16310466288816881df0bf415840ab8c0a0f5a051c2f50f6d02163cd859680bf210c00140438692000a020c003124d00c649a803902fd00ae70a8017802e0712010c3610165005e015800f0006134401580310042005c0708319041a140a015c00f0006010c015804112c2211400b83f11a5a1be448c4043808605cc020802b00be091402f81db076a005c0158031004201041d882b3108a003c0018a05100e083439884c30efe1b9405b80af12f60f44136405f802e00ac018802100822c1c0218961108a003c00185a10bce25ec02f891906062814508813b041a26ec26180ef0465017e0078003027a0d7402f81f10329010e015804112c2211400b85a1016603ac0e68043160e0c64189814f004e0c5a021c02b008221144b080b30f620602018c0310056003c001801715fe27a41d880b3008606fc422896100be0abc48c405f852a0d74098882b06da23d2020c043002d00c60078017008200c4137800f000602140e680b30056005c42289610df2246402f81fd005625844228b07130a1cdc3d7819a8063003c0018085039a02cc0158017008600c448c829500bf04c45564031802e00ac021822d108a00c40078003010a071c4c28a1106f203bc76f805e810b2c3400b822d00860ed416c8c0f00622614015800f00063b7c4bd8d3500be0dec1c084710021017e4bd8961160e1204329895302760c444dd840d03fe0f7c41388fa8087003c020c0ab000500c601580170b42076c60780310f1228444508960806328341bb8c1905b2076c60780a3130a1a5401580170d86003c00183ab01d6093c07b8591045a00c476f897b0bd6124465784b50a9206a437f84990cda1f0435084670a8d00c65818edf12f500ae0158031058200c458381db181e00ac3c480ef05ca005c01086570082175c021820d0b6d010e0188b0703b6303c66c802b0f1203bc1728c19141a0acc00b85a1199e2814188878b0f2e203c18282e30dba1ccc04280af0a2a1d741c4814d18e604a2020c01700622c1c0ed8c0f00561e2407782e500421a3458380310056076c607878901de010418883050e661dec00b85a119b20b945068c19199e203c36e85150d7a0acc3084041804200c458381db181e00ac3c480ef05ca005c10684c3008216742cd87370cbd01060188b0703b6303c66c802b0f1203bc1728017004208342618c190b42010405b872f0af607fc2c185c4808300c458381db181e00ac3c480ef05ca005c010820d0986306450682b30b420464232845708b21712018c02b001e000c00b85a1008600c4010804117b20c4c50883190d7a08340c485e300be0ed41d781d7038e1ecc0d2843e80bf010c0078003002e00c4020831300420c6410681890bc61b7435e8bd9051a348c02f81d702f1017e00b800f000600c402086dd06320a345ec8043122e0ec2018c00f0056010c096803100bd04b6583802b01d6073457f8bd906260ed469a854502c60c1448b87371109017e65f805e81a71b44008406f853a1b7a021c02b002e003c0018043008232fc01880eb00bf1b7431c84248087003c00180170632083436e862900be010c26485bc8087003c0018017008628440c3405f80862844482800f00063b5c00b40498abe0042021c00f0006179c00bc04301a6286c35e8c9701c20eac4ea802100be005c0078003042a012403789bb09e6134c1e885af14be17a4113897a80df010c0698c9701de01241d589d50042017c00b884512c2286c4a9806f075e0ec40e3888480df010c0698c9701de01241d589d50042017c00b884512c2286c4a983050d7e2bbc48c806f076a075c2ec8a8280df0b6c16a888509422e4202fc04301a60124577805f0512258202fc04301a6286c1828c9701de076c6078b0707620ed416d8215043601bc59d871303521d0402f85790bd2106471140d3808620d44a880d3122204b40ed83b507622c1c3c480ef05f2) (ReplayFast.packedGroup 6 0x2160dc81870089012605e804901fa005c72e808501fa02240368049038a298c09e822f157a05fc025832101760c940cd81cd076a2bfc1598c0f11c623bc47388df0bd21b74193862900b602dc65981f0845f073400b813d117a2bfc1da82b3157a05fc02583210176233c0bf88c3118e103419782df05961c7a09fc117027d0216042821994c601b2042c04901fa005c03680890976028446186dd0c5218cc317817f009610cc0f888c7010a014c0d081cb80b2233a07ec06d011203f4438885314c63b0c3fc885901ce1fe442c8331045e2af442e817f094e0c6c30784a305ea012c010817b0d6d03f603680fd0327298c5e440fd866a2a1c5e48089038a01b455e817f009603f40c9804b05ea072c0f8809d08220a54237809e8397176c2ca87f101ce0f1c003800d078a149449c41938a12064a0e2c049049e07140e540a1848a045c73e4089817a012405080410432003c2e0808910a1028610c804101422f220ccc04b03310286127806d065a0cd413f817f009618fc45e82150fb2364404e82a109460282150c81d12720a4213fc9d51c95093e13f824e852b0274348421980920104007806d054201b4024832d11f60a5410c8041145e08dc27f81ed0b190a56020800f052a012c0bf8347157a063a1a3c32d157a23ea14ac041001e0a54150c18f05420c9400787f910b2214436f852d0a7a3b246098d25018e08443a8433183362152150c8e500810a56020832d049e23ec51781ed157a05fc19885db0bd207c429882a105290cc655e817f10121b74314843303e223bc28088e6849f0cf447c4049817a24d40368a6300910666251809d01430284127417393aa05fa024c049126a06640b988c1171a215c19888a706be2312198c199047e2312024c08f00da204448e88c101ce012446084bb00da066c045c91d11fe0c0c0458a0484b30cac0bf4049808228bc03680490433012c55e817e83e30274405404980da0cac0478a4f12620104460821910ae0ffc490860f094610cc35b85770a6205ec5d5804903e209642c742199262131c48e88110ae217a41ea84b10cc2344c3ca83d50cc2086429e86da86572af40364217866a23a2073c0dd0e16084410b8cc71a4a1d440738ec0864f03741d886dd06f618bc66385608363034c0b488d68177129c25180bb0b1103762a080dc82e711f446240bb9082128c0d88173009202ec0e18179051e247c2988478864308dc279850502d20c7e069828e838707e40e1828e823314c414740a181420462150c5111075063e150887082e32d8c18440fd8a120c7c08781ed0096210413b858d01fa38dc1fd8011009205b40b8818e8637012c41d421987aa17a41ca85b10b56316401685990f8613e43b98218862f00442c74193886601a40c984348233004408c414185fa10440a041458dba19043188144861f07cc0c38239104105060dc830e820331cc36f8cd90b0503f6284810f028101b607e892d00da234c00b810084d3169c134429b82de0a34059838f05360d3a07ec32911e5002e03d81fa800b001400580fc815b02b45f98148861f02741d482d685f307bc05242ef83b6283436e8cd9076a0acc1bd86310c820b6c2b042eb8dba18a4111890285d3060445e42d98aaa154c5b784c50c7a1c1c3e242d7813a027a167c871002e3972162c40516250b064948017119d0afe2db81690cb5042e03c810b03f50ae647d88db065224d400b8ca4856f27445e482b712f501c646d801700e10ade43882af126a046c00b85f10462236a105c33311b501c61578934805f23ec00e8029865224d200ec029003a236c00b8c16803b00a402f801d005e00e403888cf17a239ba038c03900e2378c7374071850639c4086402f80ca007402f86c3075609cc03886cd117e2a145f4823f056e1ba410d82b9005e0454083810d0416205a15bc065003a1b3445f83ab04e62a142d38c1a8477142408781ed028308ec18f4071803a1b3403840ff86ee1d9c45e4071875622fc5ed81411179007607f86cd00ca0afc1d5801d04e601c410a80170aae0cb418040718046130415b86e8803b019436183ab0d2a275410d86cd00e208fc35586ed0dd21b2c364831b0b4e007215fc3ab002e155c02f80ff005e1b3403842b780e208fa119c01702830cb42ab40ff8756005c07f855680e337ac03841378baa22fa014ce89026e0adc014805f0282045c11985b30571055e26884cd1c6e055a15cc6e9099a1ee40abc58703f5050602f811704660eac506855709a2133471b815703f500a615b8e891d260504504805f00523b3c08641419412050215bce831d1104de74482b7064a0ae2031c4f500c604da15cc3ab05720cd42ab42b99af6283215bc4fd00bd0ac608b84cc847738dc0fd419184760c820b5c16b03210abe19488fa853b0434001c00f00050a56069816915a5068611b87d2832f06840cb80a4851f235c5d5409f81a605a445c809e843f02f438c821f051e0ccc5d7428f843e0d8c18e421f8d0e0a3c07b86d90d2a0eac3ce803901ee20d44a8801b043d0a3e14785a106720a4e36688a707090a3e38c86d90d2a0eac11586cd01ee3264577879c84e3104456a426184561ba212ec22d0e5211dc36b8bac8417019436183ab027a0cfc0078003002e082c45f824d11a6103c1108a270b75082e1be820a849b005c16186cd14c6))))) (q (q (q (ReplayFast.packedGroup 6 0x21c40b40058002155c03684bb0b2a176c3f8800502e60d0419282c10016005c48e892101ce0b2c1ec84030cf619e40ef86e10c7a02942a982d9090622744a982f2814b100c3798d9509c212cc0928386801701b42ed80010b2a230446188c708060b2c33c80b707590016052806d0bb600042ca85570fe2014c25d80bd09e613bc27481210a92157437786f31b0a19e419280a7000a005c48e80e702da02b436a80e100160a3a002c0010aae02f403688c11186231c1c0800502da1b54147807b001619dc06d40058bb616543f881cd01ba05346638004814f000404588bf06fa2302052c06d0bb600042ca85570fe2014c0df85870b0213a40e281d5064a0ddc1cf839d05821bc437980a50cf619e405383b1123a0b6202dc001034a241c23080fb02fe016c26b810504be13cc13b82fb051d04160bf80fb034a241c000846100b6092c05e83250aae0bd403684bb039e230408c840d05820a1433685d10de21bbc010837f01fe0e042a98a3501ba06b4692899d0209073e0008557017a01b400b891d1022022c07380210ba2070e1ce81ce823313cc0df805b049602f419284110002155c17a806d118204dc08c824d006e0f3c043c1331cda03fc615405b8002155c05e82f500da12ec2ca85db00a61fc40e18087064a0b040eb8017123a2484073840314fa0b2c15e866d0cf2016a0ebc06d0bb600042ca87f10582230446188c708e6100c165866d0cf202dc02dc1df0dc218a431e86b5091a108402d82d902c502de0e680b682e701b42ed80010b2a155c3f884bb01160c9403685db0b2a000416088bf026e230446181d708e62fac69282d8810f000405e84f304ee021c27485490aba1bbc147866d02e607e20e1c00100a602f417a8119038a07541bb839f073a1bc4052866d09521b5c0e141d580da176c0e280010b2a155c3f880bd064a0b040ea8017123a24840738a7d0596008411e866d039d07560df800100da165405e88c11186231c2018a7d059608f43368679016e00840e7c16505a102de000806d0bb616543f883b101ba331c1da874d016e2f120e2c1bf000212ec0458325026d022e000855700da005c453808a826f04dc4604119817a0004279808709d215242bf855d0dde19b435a81f9023105462bb8150834b18dc07d83ab065202f403688e31012101c0738758832718a411140ed96fa01360268083903e0102026c00100be01340bf8a410106082c05e871911a20c72041c0bd149e000449a88c10aae11f411480ed04d230a2026c00100be0694026819301da020a026c0bd02fe000449a85570982008c076804c834b0ce45c64193870a21c20c6c00100be1cd20c3c0a502ca0d3a0c0c2c900a902f610c8187030202f20c3c333017905ce265846d18fd02f605e817280c723b403188ee817b01b40c389d50179061e00080650e6902f610c80bd066602f40c0c001003a023a076c0ed039e14da05ec219017a03ee000801d006205fc01c82ae817b01b4531817301f62cd4000801d01f605fc05e8177043e006e4228961003621c20bbc91d1022006c2ab40fb80da298c07d81738002007418e88c081f70864000801d0106000400e806d113624d2041c329010502f619c8076810723ec115861c80ef000400e8b8c809307240ec8573030d000605e8001166a0122000c06d017a00040418abd06520b9c03b40bd817a03ea097c1a5025d03ee1578000810703ec041415b83c60be2041c083063a0002041c08300da000453182ae8107020c0368001043e05ca07dc3330001020e12b8001817a000403681eb0106298c16740d190a6005c45e40838002064c0364001817a0002026c23f0dd1003e0908766800b016c2b0400182b6000400b8e5d02b6000400780410092076c00b806d065605fc483889f166a028440288c3117a00242ca85db033622fc60c83b11a4a33643868bff1a461d6c3be8d7909c615843f480af053200140a74009882202740264001982e056c024806d0656025c0008621001205fc2ed809d0bae214c026c24b025d00262ed85d70012075429d817f013a0bd40e28d44801317a419680fd11cd000604b862100021b7400484bb1cd61fe442c818d07d1002631080010dba18f431780090dce07541da8a09056633641ab84cf01ce1e4404182e280131b7425d8335150e0d5c386875b00120ef4068400986220fa418c83071bc100060008e6b0ff221640a340018dba18bc31e8009066a0002004c53b03aa2c245048a1f0926336415981a90209000636e84bb150e0d5c38681470e8a1d6c02680010012377407d85a90631056e024806d126a05dc0c0815b166a02820f5c08f0092056c0364187856a1aa20c0c049008206040c341c58af618a45b04187898e010452780b104d5060629a8b2100d905de42b833502b723040cd8139926a2474408838b11fd03f6087850d0999036e08381150271012605e80490652036c47d408985e2022206dc049065201b402480fd065605fc06d81770c7e0ccc0ad814082ef066c02482fd06660ce40dc808910a6229c45e415b8f5a085445e40db81b601240cb81f703720964254858e81b701240c081870666056c06d82e903062cb206dc06d00920edc0cb81f7030e298c03a828d01b607ea0adc3390302214a07ec257009102ee50883450dc203840ad817703d502260f982e70781) (ReplayFast.packedGroup 6 0x1bc463985c3008e120c3d48409125e1d344704063802e238202fc629009b000401b80190082001405e815105ea202c3368c730dde15240528117048a134421588d51c6e0a9a00cc32911c60ca403b80bd00321b2c328401980ee02f400c866311f1012608b88aa803300dc476800100da017c0028077014e179405e83ab00923624404804d01a20c0c5f68bc1003202343398671016e084403181d909320b84399848f02ba12dc2904063800a2c0c03140b780da2e242d880e111450136000806d00be00144048077006e18d431586cd04fa060c3778019160e1d52024c00100da017c0028077014e17941d580bd016e3624404804901a20c0c5f68bc100320234339867101b608440318491195e12d4354854f0099018e0028001006e239c031854f0d5a189c0b040db80da000400285e5003200dc5c48e2f0b5a16c407187550b3232bc63d40d19c8a01da026c875009902de03b800100da017c00280a70db200dc233862b0d9a1f5c2a6851b0b86361434c84b503b207246c488090306120400c86c10b32168c22440a7817a1a1c0bf40a5919e1c844634087800a14e4295803700da18bc0a382dd090501de19488fb00da02f417383ab157a187202fc32916d90136002849100da1084096840907a615d201bc005097600dc026806d000201dc00285e5010e12ec01b813d014e036c05b805f126a0c9446080f303762044052825501a217d206dce5701af0c9446140d1800201dc03680050bca2f045f6815f0976017c05e82e117c2158205bc329014f000434a84bb08c602dc40480a6816f021c09e84bb1cae0ccc46140a7866622f40368087000a01dc00085e501e606ec053815f014a09540b88d1d0b4a1b3446f8bed17820c2c0e940a7806e23ea043c0010976017c043808b971a155a043c32900021a5425d8b6d08c501de25d818c806f12ec002806d104603b2002c001000a017c01b84c70676227c01bc037000a020a01bc001011601dc002805f010e2304408891d006e02f403680a7149e04740df81ed0042155c079840711fe052409080ad048e0e7419140ad8d860cfa053c32b0117021c000800500be2384045832d031d022e0438001000a017c49a8031011617d2052c06d071a1afc57385a91581022e03b8001000a017c04388c101e601b42f28037123a20441818bed17be394c184838d015a084468e8bf518b5021e1948001006e02f4173800500be18741958037017a0b9c000800500be021c194861c810f0ca419c8037017a063c04381f305ce23ec1d9829b0ca1021e000806d0bca01dc01b800500be02f447188df17da23ec26c8261011218a41bb8c450de6021c63783dd117a03cc0b8834b17be396c056408780ee00dc03680bd0a321d841ed8e2f1a3a16ac07980f101ca1664402848a80ef0c941998005042d00de03b8005103e00da03bc037066628bc03b818f006e02f40458367010d022e1578036810f00dc19480bd006e136445e8b571cf101de19c8037806e0004002805f171900de000800500be01042ab803711820196517893516ae17d201bc0050002017c01b80310d2a048a01bc005145e0102017c065098d0016002806d157a01dc0178001003a13f449a402f806e00ba03bc005010e022c0368abd00ed022e19c8087800a00040368087157a0072043c037005e09ac01b802f126a063c05e86cd114e238411f88c502ae02f41218280805f000405e802f00b70d9c26c83290d961944374403786560012005c6df146a077a002c17f120e02f4000806d05ea069423080050a12002c3078069093a10d420083d107da00dc40c8a31079900de2ca85db14be08346fd82628017002c00280fb066a2a1c05e806d11c620240738861047605b40c1400b865a001607d8001034a02f40bf82f50aae0014253800b11c2000405e80d1056207341758e250761002e0bf80050c1e129c2518001034a155c4838461017a0bd407d800b006e005c19288cf1186021c4fa88bf0586016c06d84cc80b7005c4618001100a02f40e68aff146a035c07f83810e620484057814c806f05fc07d81a5120e000423080050016183c25384a3017a0bd425d891d102224a404383250496230404582c3014a016c01b837710361d9c06c84cc814b039c0364087800201b42ca85db012a10bc1e88a5f0b5618a4317863d0d6619b437885c50dde07fc2a9864d0e8d002e192806d044e176c2ca84d50c1e129c25184130002155c05e82f5010e005c46180a5001601b436e8cc71a4a037431484830d661ea433682c4814b22fc09b876d17d5021e03682270bb6165430784a7094602f417a891d10222304073840711fe002e02d83770daa002c20085c7047a0c8c01b8133079e087413a405b800202f437886f30cda15242c58021048e070a005c4a71a0a10bc2ae891e800b00040d2855701f6241c23080bd02fe0bd4002808700160cfc470810900b60282005c0010aae12ec05e88e1002e002c11480a100b608d43d086dd0326216a005c00b0581021e05e82f509e600042ab80bd010e0ac4175805a810f0344470405b91c2389457f400580020694483846101f602f40bf82f500b6001412f824b017a0c9420880010aae0bd425d806d09e6021c00b81cf123a204404580e7058605b401b881b020e05aa043c4f30496000405e88c1118627d445f82c3006e)) (q (ReplayFast.packedGroup 6 0x43602188e0820f000419c8107117a060c4768b2f10a5041e06b84130002041c476880911c623ec14888bc820f07cc1d58001035e0bc405e80dd000a029c0d68103823a24ea053c239014d01b603680868013062400440e58186238206bc0ed01ad033e0008041012e24d448e881111820a440678b1481af000471540238002070c17880230375029e0b7829b03de078c1c7818680bf2024026c0b511f5011e07280238e220aaa000c023067a03b40538000801309240ab400191f2000402380d711f60024186804d00bd000600088f8803302f406e8c2c800323ec004830d01ae0064139815d00021b72078c1111201035e19c8022814f0cb4011400980460cd4004404780460cb4023400991860022023c8e3008d008e483802280530cec080402381da008c0148859064a03c446140298052035c43880a7004605dc04e8d4110d9037e6a0817e81af037c0538023049605740e1812f0117034c04540a7814e216401180d701e3005c194891c81af029c06b8022814f03b401181030053002401180170052092c0bb815d029a054407886231402068c053810d0819037e1948022803b041c0998d51003a037a08ac0a9022a1342083c455020e069c268410d834e0412081c3290aad008e07688fb11c61b640048047004608340cd830080ef01dc0bf41019cca00ae0158a4c80470024186833f02060404023815d0282008a081c04702ba034c09641018012202442980b50386052447388f9038e23dc2f58491035e05f40db406390de005c499404791f6018c00481d50202011c1a181030219011e023802f061a35040a1827282030754031880911c2035459a86df19b2256c29c8381050623bc0808c7313022e4a031c00903aa018c2ab412d81b604b408241d5867223ec0ea8009029a08340eb8cd310a5075e3c38695122a0c420a1ca010285053636e86290299075602388fa819f18a40d74047940206ba004c047064a0022045c105051e02f40454001819e00020e9c3ef0001001600282b683a309740004101800a04020e7cab9000105f60be800083932d3c00041c7898600020dac1b5000107161208000838708b400041bf800a0d420ddc5b9000106be0d78000836f1fec00041ad850e00020d2c44b0001068e1d08000832700143ee418d83a2000201ac035000105de21b800082e7179c000417184ce0002055c0ab000105ae002872e82c330c40004091812200020afc29700010576207800082af204c0004151904e00020a6c1a3000105262f88000828f17b400041438d06000209cc7db0001028e0518000825b11dc00041258dca0002091c77f0001046676b8000821b390c0004109972e0002082cdab000103fe38b800081f7089400040f794c20002078c693000103b607b800081cf00142ad40e591660002071c64700010376327800081b716ec00040d184420002065c6030001032600283e2817f195400040bd8c2a000205bc3f1000102a61fb8000814f16d400040a58b6e0002045c5bd0001021e2df800080f3195c00040778c0a0002039c231000101b61f3800080a30fac00040378c120002004c04711b601441968008803b06dc0e340098b2e00dc00e800900bf3504139401d800200dc4608597100a27d406a8d41117e09cc00e85e704bd00de00088c1006e034c0ee81ae806f23044fa803680a30ca4023c04711f5008e0118000809b000402880bf05ad011e45e800104620e0a01bc8bf000206bc36b81dc804716ec1f882be803b00042798ed680331a3400040058b4200060118001003a006459a8004804700dc1968022806f238419c8023804600640028001006e0ca40bb401b966a006a01bc023006e0a4c00c4037800a199c00c40238046186c19480239b12238200cc001003200bc0118357000200640178023123a00dc02080bd021a005c05088c28047006400280bd00021b0c023804d0db208fc00e88c50436008c30d404d80ee00640238001009a08cc03680470c52013400c805f0c660c3413980730bb6165405e800505ea204431e862f00021b0c10084070272034404383d9011602f40b68019102218a4002800100da050c064830701c60c5410682ab054601e41364073817a006400286c300020804405866d0ba200640028001017a01b46398929027205b416186f106ee1d9c758813300e6206a026c047014a006402f806d009a176c2ca80a9000204343f884730dbe01b4002800103b618f4317852b0906306465a870f0ebe02bc13c80ca809b011c02680a5864a2a1a026c047064a00140548001021a076c0368c0f0032017c319817f0c7a18bc31486c3040202f4405804d0cda1bc42e1874d01fe048452540478d8600dc00c8041000a02f400080470db208fc00e88c50436008c053404780ee006402f806d008e176c05280b681a301b431e862f0c52000400280bd12421efc3368b13190a1bba05bc001003202dc7258556816f006401b8041017a018c05088bc8153006401b8041017a029e05088c0808f011c03bc0190dba017a023c01900be1b0c0008005040201b4319817f008e155c7258077014b202404386de80ef017c036863302fe18a42f486c30002001410080bd101619b463988e7015223ba02fc001003a24d2023c629003201b4317863d00c6017c03685e90002001405e82f50822202c35c866d091a) (ReplayFast.packedGroup 6 0x3ac0164035803600e403b82fd065223ec2ff8005117a202436e86df19de18a432086b10cda1bbc2a988e3009e0a4427d40158036016c1578001001e0054002801b063a19cc01a8329009f000442988e701d629fc1654035800200145f385530ce6177c74e81f302ea0ca447384030cde01ba00ac01b001e13540bf8035002a22bc03c801b0bfe001403b81250146070c19486b10952044c00080a90392013c04d8054801f0ce40074033800219cc3788be7198e32fc229807e801f003c19488ee801f003c01980ed1a820aba019c0510036016c02f8033055d017e028800f0002006c0028053000213cc33986ef0a9213ac427899901b2094a028c01b063a0b9c02d800505e2014415782f103e60eac08e881e80a3000402984f3039e0bdc07f845b0aba1f4a007c33900ae006c0bf85ff0072003c4a489bb00ee0bf4044400f80ae05fc18e805100ee0bf4194801b007223ec51788ed003613cc00085ff000a017c2f18089078e0f146ec800e80bf217449c881d01d612ba028c057003605fc18e81f30bfe01dc02f82fd00ee17fc01c8e57011221c44d7832900a1022636f86dd19de119c31486b10cda1bbc378851900ff06a41044015800205fc01c8005002a25ea02bc001006a006c0bf8089002b178c00088af00f217fc03b81250146070c35881b507a21234254842300ae098c19482c7059a0944152801500fd02260028742806b05fc00d803480bf13cc2c682f70aba01360688170806b17fc05184a900ee0ce404482e7072600d200dc01b033e23e400dc3290035009642a80b51231006e0768339117a023400d804d004a214c00080051066017a012c001000a20cc02e809d10e2280417382f103860a8c132833110e2284465f8b7d0cbe2f7401280cd1c35027647d8001000a20cc404819b11be31045088a05170e32fc66c8b070cbe00940c98131090a12e2046c0ed06720ca433388bd00da006c47d8809122a0c4418982130336020607880b505ca2154066828a80db05fc024c07900ee070c0524035806a0122033c2e100020acc5de401b81da0ca4714801a80bb00144734051922a2cba024c00502fe0bf400c401d809200040298115003a23d200dc32901da006c4764019838605fc03b801880370ce400d4047880606fa00dc01b008e013659a82b8808f23e434a8205008e23ec00081c305e20b9c33985c30bbe3a74404800507562ef43778c4106ee1544022815b055a0234314862d0556125c5da81850d4e134405783d11a92239a023cd4111f5006e45e801b117a05fc03b8035122a2fbc404804d10e20c4436e820d004500d600082fd000a0b9c03c812503860aac05482a300ea0b1c0278262800b03b400282ae806728bc40f402d9a2a07d4189400f8bfe16242c9854903d2200c62586b6800b1b7c00780050a7e207a007c00f02e5008e31480a4801f0abc59a800586760ccc44f82af000a0c74194800f01be2804077400f83e605d4000880903e6003c0bf85df0756019c3398bbd0dde06a4011862903c1008e0e18037010e0144476400f80f203ba002c339065238a4002881e8013070c01b80bd00d9001619488fb000a0024429880911c602d2004c1a500920582002c037038603da000c005066e0002002c00102020cec000c005033e03b4000832500090006002832d00020204020811b145e02040078005004600cc0008041014e046c30b803502fe395c2f581510012100401080470b821fe46218cbf1d9231ac60980c709061d4410187450626377425f83d1005a1b8a023c0010082000c0798bd9052203745ca4033800202040208b7d0235008e00080810082029c08d800f000a00cc00083a700460104125815100ba10042fb8de51696395c148812103860c8c0ca825a806702040008041014e046c00280c310ae092c0a38a38804706240a9400f80020a740078081008228bc49a400f808e000414e80050102010449a88c10aae247440880f30522284447f800f02da092c0bb815d0046070c0f2802107f200cc3c6400f800a00040208557049605dc0a881470cda100416086f116960ddc007408186520012023c0050652033a002c8f901da001419a8001000a0ccc4744035882200d2002c00511f6000451788ec805b18a40dd401980f2011a002c0d7000a020400c80b3117a00b409588fa806b0274025818d013d00b647d8001006a05fc45e80410206060c1888313005a03a44048c4318d604c4083caf90dbd00d604e804b0069040e0e18009004205740b680010216042206ec00102da008c02040b38002006447440a791622302040c01900020432011c001023a03040b380b30e220a7c0dd40198672006400280d7117a23ec0c18001004604bc096402385ce2804011401981ae001400c88bd055e08e40f980811a8224545f78532810300046a086dd135618a42ff882110be09c200cc23903e60eac00082f1004602f406e80a7035a040c00c40058002035c2098111001200840838041117a066c0c181330a2201a40e9819902fe00140a080810ad105060c180010082202447784ad06261b7c07c80e90a5a14f43608131060104ae00080411012238c1484081827a0c4c0708159025604840404133800223a202ec23708160172097cb2f10b21fe40d9412d928a20a40a2890a80cf06e4178808900ce065a088c001020e))) (q (q (ReplayFast.packedGroup 6 0x10400181ab012e063c5178005001600540d58097000601040538011001d005e0008c6b09061df476480c7024e1dbc07c801e802300040c78c4318d6216465f84831d921fe4609847512a6041c189400f800a002c00880150356025c0018041014e17040048273001e012c03c81c3024a0bd403b80a30e220064358803d054a05b40bc817b0911003e004800e802b007400a8017003621643fc88511a2a331c67786df0a8200b424180f507e9006e0028015002e002c008801d003600240e68a35161a0b4c1398077009600860da81b0802f000400d801d0976004400580090042005c42c817300a621740d085e310ca100c67783ac80430004008801d003612ec00488c302e633bc02988c70342178c0e5401b802a008442c801d0ff2214400d86d9004a281450882130101008600e800b0012005c0ed8a0d118620141da82ef05aa0b6c45f86d5087e151407084d10dae041200fca7f0f7900560768014803700240cd401580e221c2008c005001600ac0318596801700140478005001600446a0802280230014460801110ae00540328040802b00140768935000a000442b8011118203ac7328933002a002c2ef8811123a0c4c1828307063232fc663845302d6133c0b9802705521d8c490814f029637fc0e081288023081c002800b10ae002400a88c100360044020401b8002001473289330bbe247425d801b00a624840d08929080619bc0ef800501da1b7c49a4015800a005402080ed000a39a200ac00510ae00740478035002900760e1800902d20014004808a8017002c10380050012010442b88c100232e1c5a2400b800a215c00488e10016186c0028b571689002e0058005001224c403b8011017e038c18f4011800a00040b9892100a6068449484031cca24cc2f1804b00220f4420d848d0d720bb417f8021062d00460028ab1010d002e002800b01da24d40028857011e00d2007c04b00f2032c251870905120044335400b800a012449840098012003c005817f003a00c40028001005e177c3398bbd06fe0e0474e85fb0ef1007600280010012155c00781cd002e230c4028be9195222fc36680710ef20e045de400f840e0014004855711822d5c47f800f008228bc00e400f800a23042ab800916ae23fc007801d8d9a01c2007c0050002155c01788c1001624c400480eb0ce6247459a8033062605cc35e82cb001d002600280010016155c0bf800900e600740018045064a38945de401d840e0026002800b02fe00242ab8d410029006e00281a505020582004c005003a0a74004801b11810026002801d01da046c000800503860074020855701e600bc005817f0ce60a7436186d9142207f437788ff0a9205b400f88e90daa1b5c09c828f001201ec3c682ab004203140608513026a06f200fc005000200bc07986730de2151450885df102229dc58d827b0e4900760508001000a155c0768071005e002c139801d02e6014c0078005000219cc01785df1d3a1bbc2a48bbd09761f4c1608cc308060b2c33785c903be167437082bb04dd007600080050aae00bc00582730ce631cc160801f002e076c09b88bd03a200dc00e401f800a0004017867318e60b042ef86ef0aa21524408801f00a6003c278849102421a9c5258066803f00140d282811655006e14e808e80170014005807d003e00e4005801b1d11011608b81908037001400580ab0d2a01dc039801b0aae007c25d80450dbe1b7467786290c82021c0828517064a01340e68aff076a303c1c088e30e71013647184fa808b0244005401f8016007c018c0ed1d11008e0768934803f00142ab800b0036076c6078005005e1b0c36c820100460c9447180d48037081c005c0050d2a155c017800b00820a74053891d102203cc00d8031145e0a4450888ff000a05b403c86950062070c17a811d05460594010401b802a00140178695006a006a005c0050aae002c00ac0ed00e1002e0028001005e155c00f8173001e178c25d8015008a013c00b84731186201467786dd0c820134160840300160b6c5b78162809b000434a807702e6014c3e984f30f4a26642ae804d10b5013e0028001005e05cc00785e3008a1a5403b84bb123a204446086dd0dbe33bc32080510582100c772804f03bd0146000800502e6014c3e9884f0aba26e40b840458d2a012200fc005005e1b64361855704020114011401d8daa007407d86d7003d011601a80171186201406a4035800a247440880b51181008e000869500ee01e4051812503860bd409180b703921ac4255809900a9006e17a80b0802b0014056802e801f0014463801712410016199833b000a067c47c800586720ca400280ed11f500161948001002a001400d800f00a622f40118a2f08a632fc40f81a111ce214c00080eb11c623bc18986df0d7e1562011c0151a82006c0f988bd001e06e41738085008a0bc40e1818306ee065c03a82ab0c5202ec46f40158652000400d800f00ae0c74002805300ba00545178023034223b2011c0010bc6202442988e311de2c1c075840306260c6435e830504261f5200ac001122a0c441078213041a20240bf830f01e2178c17e81b900ee06d4002801511de214c46f8403160e2e1c09d81df00461b8200ac00100a606840b480d31c3a036a007c339001e03b4157400f801e350400a400f802a003c01a817e809f) (ReplayFast.packedGroup 4 0xf3401e80a30d66012c00e80690a2212740e2809503ce0564273858a803b001c000871100d60a9422781808037000c00081c300c200ec0498262803300540028007018639a200ac083000f0044001832d0006005400680e1000e1424508811911bd00560018343000f03b400189071792001c008c3350005001e44f80030022001c001800119b2310465f85df0976006400a883309f21e7c51680010922011a00cc003065a2fe4477401582be000a003c003000e004659a810e800f2cd4003400d950e000a003c06d113e000c004800119de03f425d8a87002200642f1801b002a100c00e865f000e00341e283cb0a4900763d18745003a0aa4064401d8012107c6ee821314e9006e3208d76803328b40014015921e000a008cbf90005003e002800b971a000a004c13d0007000c19b889f000a002403e800280130064008800f0016073400a8b0d02fe002402583b505a601dc0104015800603b474480010016003c0088009000605cc66381cd181e0ed402981a1064a066c47388df13821b7c47186dd0a8219a447785fd01cd003e00180ed1d12000c0078011027e33bc08b884f09760c9447380010bc6238c02c88ee802303b40088b35002900665478002802b3a2400140118006045c2688009001602dc0d8400f8142000e002800b002a)) (q (ReplayFast.packedGroup 3 0xc196800f000a02e40cd88fb0006001c0008015001a003c00285df0172030c11b84ff101203c46218cbf002e1004274400580060cb400380050016006c0bf400b803a0084003800f0186002c009817f0032012c0038125007a028a00cc0070085002e003800502fe002c00e8021003205fc03b80030002001c03c81c305ea04940aa803f058e047c151818b05490066003800502fe0064005c0390186002a00cc003065a0064010c8bd11f6202447182910029006600e8018803f00544b78905095a2aaa00ec32d00050066003800502fe006400dc0e5007100660008003000e05fc03c807703860bd409280190036) (q (ReplayFast.packedGroup 2 0x600880ed0002000c00e88fa8003004c0004003945e0052000c003001a002c5e48007000200240018015001e00142ef8c1309aa379406181ed1d9202e40788c4318d632fc3b78475002e031c18281ff08060c4c4bc801f01c219d42888069033a221c0ac4013802a003c00280b90335002e001890f002a) (ReplayFast.packedGroup 0 0x880010052067c000802911f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h30 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3901,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u1 Z817 1),Z1765,Z2684⟩,⟨⟨(R Z296 u69 69),Z3967,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),Z2832⟩,⟨⟨Z469,Z4051,Z469,Z469⟩,Z1228,Z2257,Z3292⟩,⟨⟨Z680,Z4115,Z680,Z680⟩,Z1563,Z2471,Z3506⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3917,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z894 84),(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z4002,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1123,Z2053,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z493,Z4067,Z493,Z493⟩,(R (R Z1339 u89 89) u122 122),(R (R Z2299 u61 61) u173 173),Z3309⟩,⟨⟨(R u7 Z719 7),Z4131,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1592,Z2541,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z944 84),(R u37 Z1882 37),Z2773⟩,⟨⟨(R u71 Z367 71),Z4019,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1158 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z548,Z4083,Z548,Z548⟩,Z1447,Z2349,Z3351⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,Z1656,Z2594,Z3699⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3950,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u92 (R u84 Z1014 84) 92),(R u37 Z1907 37),Z2797⟩,⟨⟨Z440,(R Z4035 u27 27),Z440,Z440⟩,(R Z1203 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩,⟨⟨(R Z621 u5 5),Z4099,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1536,Z2412,Z3427⟩,⟨⟨Z782,Z4164,Z782,Z782⟩,Z1735,Z2653,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3905 u27 27),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u65 Z849 65),Z1791,(R u84 Z2689 84)⟩,⟨⟨(R u7 Z306 7),Z3971,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1080,(R u101 (R u71 Z1999 71) 101),Z2839⟩,⟨⟨Z476,Z4055,Z476,Z476⟩,(R u57 Z1253 57),Z2262,Z3296⟩,⟨⟨Z692,Z4119,Z692,Z692⟩,(R Z1579 u27 27),(R Z2482 u110 110),Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3921,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z901 84),Z1852,Z2753⟩,⟨⟨(R u7 Z336 7),Z4006,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1127,Z2057,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z519 u27 27),Z4071,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 (R u84 Z1425 84) 92),Z2330,Z3313⟩,⟨⟨(R u7 Z725 7),Z4135,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1605,Z2560,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z950 84),(R u101 Z1889 101),Z2781⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,(R u71 Z1171 71),Z2158,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4087,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1487,Z2382,Z3359⟩,⟨⟨Z765,Z4152,Z765,Z765⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u59 59) u179 179),Z3743⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3954,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1028,(R u37 Z1914 37),Z2802⟩,⟨⟨Z450,(R Z4039 u27 27),Z450,Z450⟩,Z1210,(R (R Z2217 u105 105) u123 123),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z629,Z4103,Z629,Z629⟩,Z1542,Z2420,Z3446⟩,⟨Z794,Z1751,Z2661,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,Z1817,(R u84 Z2693 84)⟩,⟨⟨(R u7 Z316 7),Z3975,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1098 u30 30) u150 150),Z2028,Z2856⟩,⟨⟨Z482,Z4059,Z482,Z482⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,Z3301⟩,⟨⟨(R Z701 u110 110),Z4123,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1583,Z2486,Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3925,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z905 84),Z1868,Z2762⟩,⟨⟨(R u7 Z341 7),Z4011,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z2907⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,(R u92 Z1430 92),Z2339,Z3318⟩,⟨⟨(R u71 Z740 71),Z4139,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z969,(R u101 Z1895 101),Z2788⟩,⟨⟨(R u1 Z396 1),Z4027,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1177,(R (R (R Z2168 u105 105) u110 110) u122 122),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z573,Z4091,Z573,Z573⟩,Z1528,Z2392,Z3385⟩,⟨⟨Z772,Z4156,Z772,Z772⟩,Z1712,(R Z2643 u113 113),Z3749⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3958,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1050,(R u101 Z1935 101),Z2808⟩,⟨⟨Z455,(R Z4043 u27 27),Z455,Z455⟩,(R u84 Z1219 84),(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨(R Z651 u69 69),Z4107,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1546,Z2439,Z3472⟩,⟨Z799,Z1755,Z2676,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z885 u20 20),Z1831,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1108,Z2034,Z2862⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),Z3305⟩,⟨⟨(R u7 Z707 7),Z4127,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1588,(R u57 Z2497 57),Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,(R u37 Z1874 37),Z2767⟩,⟨⟨(R u71 Z361 71),Z4015,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1145 7),Z2086,Z2911⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,(R u92 (R u84 Z1437 84) 92),Z2343,Z3324⟩,⟨⟨(R u71 Z749 71),Z4144,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u92 Z1638 92),(R Z2590 u113 113),Z3689⟩⟩,⟨⟨⟨Z156,Z3946,Z156,Z156⟩,(R u92 (R u84 Z1007 84) 92),(R u101 Z1901 101),Z2793⟩,⟨⟨(R u65 Z415 65),Z4031,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1191,Z2188,Z3158⟩,⟨⟨Z594,Z4095,Z594,Z594⟩,Z1532,Z2406,Z3412⟩,⟨⟨Z776,Z4160,Z776,Z776⟩,Z1728,Z2648,Z3756⟩⟩,⟨⟨⟨Z290,(R Z3963 u27 27),Z290,Z290⟩,Z1058,(R Z1957 u110 110),Z2817⟩,⟨⟨Z460,(R Z4047 u27 27),Z460,Z460⟩,Z1223,Z2253,(R u125 Z3251 125)⟩,⟨⟨Z665,Z4111,Z665,Z665⟩,Z1555,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨Z805,Z1760,(R u84 Z2680 84),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3902,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z819 1),Z1773,Z2685⟩,⟨⟨(R u7 Z303 7),Z3968,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1974 7) 37),Z2833⟩,⟨⟨Z470,Z4052,Z470,Z470⟩,(R u57 Z1242 57),Z2258,Z3293⟩,⟨⟨Z683,Z4116,Z683,Z683⟩,Z1568,Z2478,Z3517⟩⟩,⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z895,(R (R Z1844 u44 44) u164 164),(R u125 (R u101 Z2740 101) 125)⟩,⟨⟨(R u71 Z331 71),Z4003,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1124,Z2054,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z497,Z4068,Z497,Z497⟩,(R (R Z1393 u89 89) u123 123),(R u125 (R u101 Z2316 101) 125),Z3310⟩,⟨⟨(R u7 Z720 7),Z4132,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1597,Z2548,Z3635⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R u84 Z945 84),(R u37 Z1883 37),Z2776⟩,⟨⟨(R u71 Z368 71),Z4020,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3052⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2351,Z3352⟩,⟨⟨Z761,Z4149,Z761,Z761⟩,Z1659,(R (R Z2615 u59 59) u179 179),Z3701⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,(R u84 Z1019 84),(R u37 Z1910 37),Z2798⟩,⟨⟨Z443,(R Z4036 u27 27),Z443,Z443⟩,(R Z1205 u20 20),Z2201,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R Z625 u5 5),Z4100,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1539,Z2414,Z3430⟩,⟨⟨Z787,Z4165,Z787,Z787⟩,Z1737,Z2655,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3906 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z859 u89 89) u113 113),Z1799,Z2690⟩,⟨⟨(R u7 Z311 7),Z3972,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1083,(R u101 (R u71 Z2000 71) 101),Z2841⟩,⟨⟨Z477,Z4056,Z477,Z477⟩,(R u57 Z1254 57),Z2263,Z3298⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,Z1580,(R Z2483 u110 110),Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3922,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z902 84),Z1855,Z2754⟩,⟨⟨(R u7 Z337 7),Z4007,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1128,Z2059,Z2902⟩,⟨⟨Z523,Z4072,Z523,Z523⟩,(R u92 Z1426 92),Z2332,Z3315⟩,⟨⟨(R u71 Z733 71),Z4136,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1606,(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z952 84),(R u101 Z1890 101),Z2783⟩,⟨⟨(R u1 Z389 1),Z4024,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4088,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u125 Z1489 125),Z2383,Z3375⟩,⟨⟨Z768,Z4153,Z768,Z768⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2620 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z189,Z3955,Z189,Z189⟩,Z1032,(R u37 Z1915 37),Z2803⟩,⟨⟨Z452,(R Z4040 u27 27),Z452,Z452⟩,Z1212,(R Z2218 u105 105),Z3211⟩,⟨⟨Z631,Z4104,Z631,Z631⟩,Z1543,Z2432,Z3449⟩,⟨Z796,Z1752,Z2664,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,Z1818,Z2700⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3976,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1099 u150 150),Z2029,Z2858⟩,⟨⟨Z483,Z4060,Z483,Z483⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2273,Z3302⟩,⟨⟨(R Z702 u110 110),Z4124,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1584,(R Z2487 u110 110),Z3606⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z906 84),Z1869,Z2764⟩,⟨⟨(R u7 Z342 7),Z4012,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z2908⟩,⟨⟨Z535,Z4076,Z535,Z535⟩,(R u92 (R u84 Z1431 84) 92),Z2340,Z3319⟩,⟨⟨(R u71 Z742 71),Z4140,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3943 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z998 84) 92),(R u101 Z1896 101),Z2790⟩,⟨⟨(R u1 Z398 1),Z4028,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,(R (R Z2169 u110 110) u122 122),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u92 Z578 92),Z4092,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1529,Z2394,Z3386⟩,⟨⟨Z773,Z4157,Z773,Z773⟩,Z1724,(R (R Z2644 u113 113) u123 123),Z3752⟩⟩,⟨⟨⟨Z285,Z3959,Z285,Z285⟩,Z1051,(R u101 Z1937 101),Z2811⟩,⟨⟨Z456,(R Z4044 u27 27),Z456,Z456⟩,(R u84 Z1220 84),Z2250,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z652,Z4108,Z652,Z652⟩,Z1547,Z2450,Z3488⟩,⟨Z800,Z1756,(R u84 Z2677 84),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u20 20),(R (R Z1839 u44 44) u164 164),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z322 71),Z3999,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1112,Z2035,Z2863⟩,⟨⟨Z487,Z4064,Z487,Z487⟩,(R u92 Z1326 92),(R u37 Z2281 37),Z3306⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1589,(R u57 Z2499 57),Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z910,(R u37 Z1875 37),Z2768⟩,⟨⟨(R u71 Z362 71),Z4016,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),Z2117,(R u57 Z2926 57)⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,(R u92 (R u84 Z1438 84) 92),Z2345,Z3325⟩,⟨⟨(R u71 Z751 71),Z4145,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u92 Z1639 92),(R (R Z2591 u113 113) u122 122),Z3694⟩⟩,⟨⟨⟨Z159,Z3947,Z159,Z159⟩,(R u92 (R u84 Z1010 84) 92),(R u101 (R Z1904 u69 69) 101),Z2794⟩,⟨⟨(R u65 Z418 65),Z4032,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z599,Z4096,Z599,Z599⟩,Z1533,Z2408,Z3415⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1729,Z2649,Z3757⟩⟩,⟨⟨⟨Z293,Z3964,Z293,Z293⟩,Z1060,Z1958,Z2824⟩,⟨⟨Z462,(R Z4048 u27 27),Z462,Z462⟩,Z1224,Z2254,(R u125 Z3252 125)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4112,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1556,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨Z809,Z1761,Z2681,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3903,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z821 1),Z1787,(R u84 Z2686 84)⟩,⟨⟨(R u7 Z304 7),Z3969,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2834⟩,⟨⟨Z472,Z4053,Z472,Z472⟩,(R u57 Z1244 57),Z2260,Z3294⟩,⟨⟨Z689,Z4117,Z689,Z689⟩,Z1569,Z2479,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1846,(R u101 Z2742 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4004,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2055,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z500,Z4069,Z500,Z500⟩,(R u92 (R u84 Z1422 84) 92),(R u101 Z2317 101),Z3311⟩,⟨⟨(R u7 Z722 7),Z4133,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1598,Z2551,Z3641⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R u84 Z947 84),(R u37 Z1885 37),Z2778⟩,⟨⟨(R u71 Z369 71),Z4021,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1165 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2353,Z3353⟩,⟨⟨Z762,Z4150,Z762,Z762⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3952,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1023,(R u37 Z1911 37),Z2799⟩,⟨⟨Z444,(R Z4037 u27 27),Z444,Z444⟩,Z1206,Z2203,(R u125 Z3186 125)⟩,⟨⟨Z626,Z4101,Z626,Z626⟩,Z1540,Z2415,Z3443⟩,⟨⟨Z788,Z4166,Z788,Z788⟩,Z1749,Z2658,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3907,(R u1 Z17 1),(R u1 Z17 1)⟩,Z864,Z1813,(R u84 Z2691 84)⟩,⟨⟨(R u7 Z314 7),Z3973,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1089,Z2011,Z2843⟩,⟨⟨Z478,Z4057,Z478,Z478⟩,Z1288,Z2264,Z3299⟩,⟨⟨Z699,Z4121,Z699,Z699⟩,Z1581,(R Z2484 u110 110),Z3548⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z903 84),Z1858,Z2755⟩,⟨⟨(R u7 Z339 7),Z4008,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,(R u57 Z2067 57),Z2903⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R u92 (R u84 Z1428 84) 92),Z2335,Z3316⟩,⟨⟨(R u71 Z736 71),Z4137,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1614,(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z958,(R u101 Z1891 101),Z2784⟩,⟨⟨(R u1 Z392 1),Z4025,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4089,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u125 Z1493 125),Z2385,Z3382⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2641 u113 113) u123 123),Z3746⟩⟩,⟨⟨⟨Z261,Z3956,Z261,Z261⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2806⟩,⟨⟨Z453,(R Z4041 u27 27),Z453,Z453⟩,(R u84 Z1215 84),(R (R Z2219 u105 105) u123 123),Z3231⟩,⟨⟨Z632,Z4105,Z632,Z632⟩,Z1544,Z2434,Z3469⟩,⟨Z797,Z1753,Z2674,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,Z1822,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z319 71),Z3977,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1102 u30 30) u150 150),Z2030,Z2859⟩,⟨⟨Z484,Z4061,Z484,Z484⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2274,Z3303⟩,⟨⟨(R Z703 u110 110),Z4125,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1585,(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1870,Z2765⟩,⟨⟨(R u7 Z343 7),Z4013,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z2909⟩,⟨⟨Z538,Z4077,Z538,Z538⟩,(R u92 (R u84 Z1434 84) 92),Z2341,Z3321⟩,⟨⟨(R u71 Z745 71),Z4142,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2588 u113 113) u122 122),Z3668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3944,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u84 Z1001 84) 92),(R u101 Z1898 101),Z2791⟩,⟨⟨(R u1 Z401 1),Z4029,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1184,Z2170,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u92 Z586 92),Z4093,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1530,Z2401,Z3388⟩,⟨⟨Z774,Z4158,Z774,Z774⟩,Z1726,(R (R Z2646 u113 113) u123 123),Z3753⟩⟩,⟨⟨⟨Z287,Z3961,Z287,Z287⟩,Z1054,(R u101 Z1938 101),Z2813⟩,⟨⟨Z457,(R Z4045 u27 27),Z457,Z457⟩,(R u84 Z1221 84),Z2251,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z653,Z4109,Z653,Z653⟩,Z1548,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3489⟩,⟨Z802,Z1757,Z2678,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3915,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z891 84),(R (R Z1840 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z327 71),(R Z4000 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1116,Z2049,Z2872⟩,⟨⟨Z490,Z4065,Z490,Z490⟩,(R u92 Z1328 92),(R u37 Z2285 37),Z3307⟩,⟨⟨(R u7 Z714 7),Z4129,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1590,(R u57 Z2503 57),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u37 Z1879 37),Z2770⟩,⟨⟨(R u71 Z364 71),(R Z4017 u27 27),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),Z2124,(R u57 Z2927 57)⟩,⟨⟨Z546,Z4081,Z546,Z546⟩,(R u92 (R u84 Z1440 84) 92),Z2346,Z3327⟩,⟨⟨Z754,Z4146,Z754,Z754⟩,Z1647,(R (R Z2592 u113 113) u122 122),Z3696⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3948,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 (R u84 Z1011 84) 92),Z1905,Z2795⟩,⟨⟨(R u65 Z424 65),Z4033,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1534,Z2409,Z3424⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,Z1732,Z2650,Z3765⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3965,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1064,(R u37 (R u7 Z1962 7) 37),Z2829⟩,⟨⟨Z465,(R Z4049 u27 27),Z465,Z465⟩,(R u84 Z1226 84),Z2255,(R u125 Z3253 125)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4113,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,Z1557,Z2468,Z3501⟩,⟨Z811,Z1762,(R u84 Z2682 84),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z843 65),Z1788,(R u84 Z2688 84)⟩,⟨⟨(R u7 Z305 7),Z3970,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2837⟩,⟨⟨Z473,Z4054,Z473,Z473⟩,(R u57 Z1245 57),Z2261,Z3295⟩,⟨⟨Z690,Z4118,Z690,Z690⟩,(R Z1574 u27 27),Z2480,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1851,(R u125 (R u101 Z2746 101) 125)⟩,⟨⟨Z334,Z4005,Z334,Z334⟩,Z1126,Z2056,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z514 u27 27),Z4070,(R Z514 u27 27),(R Z514 u27 27)⟩,(R u92 Z1423 92),(R u125 (R u101 Z2322 101) 125),Z3312⟩,⟨⟨(R u7 Z723 7),Z4134,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1603,Z2554,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z948 84),(R u37 (R Z1888 u5 5) 37),Z2780⟩,⟨⟨Z386,Z4022,Z386,Z386⟩,(R u71 Z1167 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4086,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2354,Z3357⟩,⟨⟨Z764,Z4151,Z764,Z764⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3953,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1024,(R u37 Z1913 37),Z2800⟩,⟨⟨Z446,(R Z4038 u27 27),Z446,Z446⟩,(R u84 Z1209 84),Z2214,(R u125 Z3188 125)⟩,⟨⟨Z628,Z4102,Z628,Z628⟩,Z1541,Z2418,Z3445⟩,⟨⟨Z791,Z4167,Z791,Z791⟩,Z1750,Z2659,Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,Z1814,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z315 7),Z3974,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1097 u30 30) u150 150),Z2025,Z2850⟩,⟨⟨Z479,Z4058,Z479,Z479⟩,Z1296,Z2266,Z3300⟩,⟨⟨(R Z700 u110 110),Z4122,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1582,(R Z2485 u110 110),Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3924,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z904 84),Z1865,Z2758⟩,⟨⟨(R u7 Z340 7),Z4010,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1132 7),(R u57 Z2070 57),Z2906⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u92 (R u84 Z1429 84) 92),Z2336,Z3317⟩,⟨⟨(R u71 Z739 71),Z4138,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z961,(R u101 Z1892 101),Z2786⟩,⟨⟨(R u1 Z395 1),Z4026,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1175 71),(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4090,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1494 u89 89),Z2388,Z3384⟩,⟨⟨Z771,Z4155,Z771,Z771⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2642 u113 113) u123 123),Z3747⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3957,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1049 u5 5),(R u101 Z1934 101),Z2807⟩,⟨⟨Z454,(R Z4042 u27 27),Z454,Z454⟩,Z1217,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨⟨Z635,Z4106,Z635,Z635⟩,Z1545,Z2435,Z3470⟩,⟨Z798,Z1754,Z2675,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z884,Z1828,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1105,Z2031,Z2860⟩,⟨⟨Z485,Z4062,Z485,Z485⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2276,Z3304⟩,⟨⟨(R Z704 u110 110),Z4126,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1586,(R u57 Z2493 57),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3928,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,(R u37 Z1873 37),Z2766⟩,⟨⟨(R u7 Z344 7),Z4014,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1143 7),(R u57 Z2083 57),Z2910⟩,⟨⟨Z540,Z4078,Z540,Z540⟩,(R u92 (R u84 Z1435 84) 92),Z2342,Z3322⟩,⟨⟨(R u71 Z746 71),Z4143,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u92 Z1633 92),(R (R Z2589 u113 113) u122 122),Z3670⟩⟩,⟨⟨⟨Z141,Z3945,Z141,Z141⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1899 101),Z2792⟩,⟨⟨(R u1 Z402 1),Z4030,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1186,Z2183,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u92 Z591 92),Z4094,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1531,Z2404,Z3390⟩,⟨⟨Z775,Z4159,Z775,Z775⟩,Z1727,Z2647,Z3754⟩⟩,⟨⟨⟨Z288,Z3962,Z288,Z288⟩,Z1056,(R u101 Z1941 101),Z2815⟩,⟨⟨Z459,(R Z4046 u27 27),Z459,Z459⟩,Z1222,Z2252,(R u125 Z3239 125)⟩,⟨⟨Z659,Z4110,Z659,Z659⟩,Z1553,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨Z804,Z1758,Z2679,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3916,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z892 84),(R (R Z1842 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z328 71),Z4001,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1118,Z2051,Z2875⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,Z1331,(R u37 Z2291 37),Z3308⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1591,Z2511,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z938 u20 20) u27 27),(R u37 Z1880 37),Z2771⟩,⟨⟨(R u71 Z365 71),Z4018,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),Z2135,(R u57 Z2928 57)⟩,⟨⟨Z547,Z4082,Z547,Z547⟩,(R u92 Z1443 92),Z2348,Z3328⟩,⟨⟨Z758,Z4147,Z758,Z758⟩,(R u92 Z1651 92),(R Z2593 u122 122),Z3697⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3949,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R u84 Z1013 84) 92),(R u37 Z1906 37),Z2796⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4034 u27 27),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1202,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨⟨(R Z620 u5 5),Z4098,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1535,Z2411,Z3425⟩,⟨⟨Z780,Z4163,Z780,Z780⟩,Z1734,Z2652,Z3810⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3966,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1067,(R u37 (R u7 Z1971 7) 37),Z2830⟩,⟨⟨Z467,Z4050,Z467,Z467⟩,(R u84 Z1227 84),Z2256,(R Z3262 u123 123)⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,Z1562,Z2470,Z3505⟩,⟨(R u1 Z814 1),Z1763,(R u84 Z2683 84),Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
