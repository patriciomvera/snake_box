import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952938975276) (lf 155653) (lf 155653)) (lf 127555161342116) (lf 14832738445) (lf 69826572574827)) (node (node (lf 385041) (lf 14362001475) (lf 385041) (lf 385041)) (lf 12953460911) (lf 119311441764505) (lf 8523833451)) (node (lf 100615985488019) (lf 1135012671898615964) (lf 69825364451415) (lf 3211543)) (node (lf 6375858207) (lf 125908377215173) (lf 60480052314150) (lf 12886007872))) (node (node (node (lf 2483200005) (lf 16912449588) (lf 2483200005) (lf 2483200005)) (lf 129205167055019) (lf 62127843385361) (lf 9372026984762366017742)) (node (node (lf 14026940557) (lf 117661166649416) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 14967070875) (lf 140754468831420)) (node (lf 32437539397651) (lf 106115691405471) (lf 53332690051153) (lf 3309873)) (node (lf 1335331) (lf 8486466157489704943750) (lf 7449976939) (lf 16912539772))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 6936768500368374268044) (lf 6107603027) (lf 141303419363561)) (node (node (lf 29139004465171) (lf 16913129596) (lf 29139004465171) (lf 29139004465171)) (lf 450613) (lf 51132995575837) (lf 141304359002337)) (node (lf 981886983952629915) (lf 1581121) (lf 1013431976714764496) (lf 3260747)) (node (lf 10773132750418740527108) (lf 8560262138234951729288) (lf 68726792478765) (lf 125354526933016))) (node (node (node (lf 110511187435657) (lf 13087801408) (lf 110511187435657) (lf 110511187435657)) (lf 16040468655) (lf 119311307415701) (lf 1007667)) (node (node (lf 117108257235077) (lf 125359358771296) (lf 117108257235077) (lf 117108257235077)) (lf 104466222637210) (lf 139103053717709) (lf 3252619)) (node (lf 121508719730837) (lf 811075) (lf 55531914428452) (lf 3342703)) (node (lf 12282290339) (lf 1679437) (lf 139104127639725) (lf 123155772080156)))) (node (node (node (node (lf 1335429) (lf 12885426228) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 778319) (lf 69826438324327)) (node (node (lf 1433745) (lf 15301640259) (lf 1433745) (lf 1433745)) (lf 11879686289) (lf 123709622493337) (lf 8255135803)) (node (lf 84122774184073) (lf 69823350956079) (lf 123710025195735) (lf 3244315)) (node (lf 12819095703) (lf 125908377182341) (lf 132506789404901) (lf 1105999))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430763) (lf 132505178579145) (lf 9372022478413690945710)) (node (node (lf 936845489248239752) (lf 131954818023496) (lf 936845489248239752) (lf 936845489248239752)) (lf 3557187605) (lf 68725987057755) (lf 2089087)) (node (lf 10404369013426501148690) (lf 140200686117047) (lf 53332622934048) (lf 3277119)) (node (lf 11208532131) (lf 40136872591368) (lf 7449960491) (lf 94568200896536))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 141303419347153)) (node (node (lf 29139004497941) (lf 123159530176596) (lf 29139004497941) (lf 29139004497941)) (lf 532533) (lf 123709890978005) (lf 141304358772929)) (node (lf 51129505521691) (lf 141300197744829) (lf 1153045214430691536) (lf 3342673)) (node (lf 125905692565667) (lf 876621) (lf 68727060930637) (lf 139648178307096))) (node (node (node (lf 24740957921293) (lf 116561118134336) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 118761551593620) (lf 67076786634802)) (node (node (lf 954848892909928580) (lf 139653010145376) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115557187757) (lf 9298167940976811344076) (lf 3350935)) (node (lf 990895282651873428) (lf 46734412161093) (lf 130307497435301) (lf 10200743943)) (node (lf 15503646887) (lf 6241755205) (lf 139104396091597) (lf 138548935098396)))) (node (node (node (node (lf 1335443) (lf 647220) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 1827023) (lf 110621361574202983892762670)) (node (node (lf 927837191354318982) (lf 16107044931) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460881) (lf 1008925627905638552) (lf 8389607516)) (node (lf 84122707067016) (lf 69823216705583) (lf 123710025162911) (lf 3309861)) (node (lf 53328528793629) (lf 1630279) (lf 16175145191) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 13893025846) (lf 10000375941) (lf 10000375941)) (lf 486415151055323172) (lf 123709085524113) (lf 62129789829200)) (node (node (lf 5570207763) (lf 14362992726) (lf 5570207763) (lf 5570207763)) (lf 1499191) (lf 68725718605853) (lf 69827176546398)) (node (lf 120407060603027) (lf 105015911309471) (lf 123710025212113) (lf 3227973)) (node (lf 1351717) (lf 119311039013061) (lf 16040943787) (lf 105563317338136))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 51132995510293) (lf 9445818464107210014928)) (node (node (lf 46732801187861) (lf 138552693194836) (lf 46732801187861) (lf 46732801187861)) (lf 549473243359494186) (lf 121510733455517) (lf 141303419248833)) (node (lf 414347110381682700) (lf 1153027620231151792) (lf 7181492323) (lf 3211615)) (node (lf 125905692565637) (lf 1794253) (lf 68726792429613) (lf 105563585773596))) (node (node (node (lf 95117487743109) (lf 126456722931776) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 51682885648454) (lf 1892567)) (node (node (lf 47832447049751) (lf 139653278580836) (lf 47832447049751) (lf 47832447049751)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3326217)) (node (lf 2214846487) (lf 55530236715013) (lf 127558718357668) (lf 11543830572)) (node (lf 15637733541) (lf 14027432133) (lf 139104127590573) (lf 102266124582956)))) (node (node (node (node (lf 1089541) (lf 15033172020) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 62127843418185) (lf 140203907735783)) (node (node (lf 3288604689) (lf 17046683715) (lf 3288604689) (lf 3288604689)) (lf 3691421747) (lf 6376087579) (lf 141304224653501)) (node (lf 118757524684936) (lf 96111964126363120197550110) (lf 8265145767599913156766) (lf 3326247)) (node (lf 53330676293661) (lf 98531217821735768159698950) (lf 15638241481) (lf 15435874311))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (lf 130303739125901) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 10403094675) (lf 15435874383) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 68725987057741) (lf 17114587327)) (node (lf 120409073901723) (lf 140200551833759) (lf 141302345474265) (lf 3342663)) (node (lf 29140078338053) (lf 128107668906121) (lf 68727060930667) (lf 13892780056))) (node (node (node (lf 10268778629) (lf 131953878499386) (lf 10268778629) (lf 10268778629)) (lf 7449600047) (lf 414377900465750036) (lf 9445818464106941382832)) (node (node (lf 117108257235091) (lf 126458199326806) (lf 117108257235091) (lf 117108257235091)) (lf 4501284809600976371738) (lf 123709890928797) (lf 1157564758318907584)) (node (lf 121506572230797) (lf 140750441906352) (lf 55531981545509) (lf 3211631)) (node (lf 56628540203047) (lf 1794243) (lf 139104396091627) (lf 10469629980))) (node (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (lf 11215908654132681342992) (lf 122609976533143) (lf 8523849851)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 139101174472861) (lf 69825498701915) (lf 3260687)) (node (lf 4228112411) (lf 97926681079912863791333380) (lf 61029808365639) (lf 12214919222)) (node (lf 11879620745) (lf 14832738501) (lf 8855504637150434525356) (lf 116559775957036))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127554490237064) (lf 15906480269) (lf 69826572574823)) (node (node (lf 9961593105864873607174) (lf 14362894422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686383) (lf 123709622509721) (lf 8523833435)) (node (lf 7895918115861830975622) (lf 1564735) (lf 69825364418591) (lf 3227927)) (node (lf 10671579287) (lf 117111478853765) (lf 16040911047) (lf 1105987))) (node (node (node (lf 4630683653) (lf 17046683700) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 3959840803) (lf 122060556427418) (lf 140754468700348)) (node (lf 50031738724379) (lf 140200686117051) (lf 53332689952801) (lf 3326257)) (node (lf 2617548835) (lf 1646665) (lf 7315742819) (lf 17046683655))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 5704933395) (lf 141303419347177)) (node (node (lf 46731190509587) (lf 17046683727) (lf 46731190509587) (lf 46731190509587)) (lf 532535) (lf 68725718556701) (lf 141304359002305)) (node (lf 981886983952621714) (lf 4362592305) (lf 1153045214564942040) (lf 3293515)) (node (lf 10773348923200854310916) (lf 8560262142083443769480) (lf 68727060930661) (lf 126454038577176))) (node (node (node (lf 13490069641) (lf 109964048269376) (lf 13490069641) (lf 13490069641)) (lf 11745452199) (lf 121510330671253) (lf 811091)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 855787295844155546) (lf 121510330736797) (lf 3285391)) (node (lf 121508719730829) (lf 1614019) (lf 59380406452260) (lf 3252619)) (node (lf 15503515811) (lf 5436448837) (lf 139104396091621) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 548916) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 909391) (lf 69826438291503)) (node (node (lf 1302663) (lf 15302418532) (lf 1302663) (lf 1302663)) (lf 16174686381) (lf 119311307448473) (lf 2072701)) (node (lf 119307280507029) (lf 69823350956063) (lf 140202833862875) (lf 3326235)) (node (lf 14966579351) (lf 7822338331541218279556) (lf 128108608659657) (lf 1695879))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 1053944579064422562) (lf 132506252353741) (lf 1974385)) (node (node (lf 1204243) (lf 138551887888456) (lf 1204243) (lf 1204243)) (lf 29140480991253) (lf 53332555816989) (lf 69827243663455)) (node (lf 87421711769747) (lf 140200686117039) (lf 53332622835744) (lf 3350935)) (node (lf 11476967587) (lf 43985364631560) (lf 4501501009324950700074) (lf 10200973336))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 1744981) (lf 141303419347121)) (node (node (lf 46731190542357) (lf 125358553464916) (lf 46731190542357) (lf 46731190542357)) (lf 434201) (lf 139103322218715) (lf 141304224686305)) (node (lf 51129237069845) (lf 141300197744817) (lf 6913040483) (lf 3227987)) (node (lf 11611185285) (lf 12175328519692063703106) (lf 68727060930605) (lf 10469408796))) (node (node (node (lf 24740957888517) (lf 117660629778496) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 120960574849172) (lf 2089191)) (node (node (lf 1237015) (lf 126459138850916) (lf 1237015) (lf 1237015)) (lf 106115557187741) (lf 8265136760400524181660) (lf 3178761)) (node (lf 990895282651873420) (lf 55530505183301) (lf 129757943210180) (lf 10201653272)) (node (lf 8486322024707295297670) (lf 7315497029) (lf 139104396091565) (lf 139648446742556)))) (node (node (node (node (lf 1597587) (lf 1695796) (lf 1597587) (lf 1597587)) (lf 96218878664867) (lf 1958095) (lf 132507192090855)) (node (node (lf 1187857) (lf 16107724912) (lf 1187857) (lf 1187857)) (lf 16174817457) (lf 977398781112287384) (lf 68727664902236)) (node (lf 972861642219094152) (lf 69823216705567) (lf 140202833862815) (lf 3211559)) (node (lf 18143888220177) (lf 56630687899719) (lf 15638257865) (lf 15033171975))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 486415151055273996) (lf 132505178546321) (lf 62129789829168)) (node (node (lf 1812127763) (lf 15033172047) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 53332555767885) (lf 69827176546366)) (node (lf 120409073885339) (lf 140200551866543) (lf 141302345490653) (lf 3211591)) (node (lf 29140078338083) (lf 128107132035269) (lf 130857723322538) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 123157785346106) (lf 40133852274697) (lf 40133852274697)) (lf 7449468971) (lf 50583239802948) (lf 9445818464107210014896)) (node (node (lf 46732801122309) (lf 139652204838996) (lf 46732801122309) (lf 46732801122309)) (lf 549473243359494170) (lf 139103053766813) (lf 1157564759124345056)) (node (lf 414348759850450956) (lf 140750441922748) (lf 6913024035) (lf 3277151)) (node (lf 1026915284114751620) (lf 1925325) (lf 59930162339885) (lf 10469531676))) (node (node (node (lf 95118293082253) (lf 131954281152576) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688749) (lf 51682885648406) (lf 1892535)) (node (node (lf 84022336846697872777953286) (lf 131956831289446) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3162383)) (node (lf 4228128799) (lf 55531042086981) (lf 129757741613220) (lf 425991)) (node (lf 11879637129) (lf 14832771277) (lf 130307497500845) (lf 105564659515436)))) (node (node (node (node (lf 1409359877) (lf 15301640244) (lf 1409359877) (lf 1409359877)) (lf 129205167038635) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 3959857203) (lf 4501428942933745877018) (lf 141304224522429)) (node (lf 118757524668552) (lf 96114251527134608588390430) (lf 9371954918370892693662) (lf 3195179)) (node (lf 53328528744465) (lf 127008023060679) (lf 16175145161) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (lf 103915460010125) (lf 8855378520966094717072) (lf 141303419363565)) (node (node (lf 10403111059) (lf 15436734566) (lf 10403111059) (lf 10403111059)) (lf 12819292311) (lf 53332555702301) (lf 140203773386943)) (node (lf 120409073868947) (lf 9371810785588751483038) (lf 141302345474257) (lf 3162443)) (node (lf 55528894341157) (lf 8560262142083443769540) (lf 62129722712109) (lf 116558433779736))) (node (node (node (lf 110511187370117) (lf 138550948364346) (lf 110511187370117) (lf 110511187370117)) (lf 11879702699) (lf 50583239688212) (lf 9445818463007429755056)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 105016045559979) (lf 139103322218701) (lf 3187075)) (node (lf 121508719730843) (lf 565315) (lf 59930162274341) (lf 3244399)) (node (lf 10846928735012479320070) (lf 1925315) (lf 132507057873069) (lf 13892812828))) (node (node (node (lf 918820095555379332) (lf 13423370312) (lf 918820095555379332) (lf 918820095555379332)) (lf 11216124835161333678096) (lf 999917878962077846) (lf 8389615723)) (node (node (lf 100615985504407) (lf 139654083887216) (lf 100615985504407) (lf 100615985504407)) (lf 139100905906333) (lf 69825498701911) (lf 3293455)) (node (lf 6375596059) (lf 97926681115943859833552900) (lf 60480052543558) (lf 12482723847)) (node (lf 15637815461) (lf 15906480325) (lf 9298226494919463764140) (lf 117659287601196))))) (node (node (node (node (node (lf 1106053) (lf 12214255668) (lf 1106053) (lf 1106053)) (lf 127555161342088) (lf 663631) (lf 62129856897071)) (node (node (lf 1187975) (lf 15033172035) (lf 1187975) (lf 1187975)) (lf 132504104607919) (lf 119311441666201) (lf 8523833403)) (node (lf 7896026205551422750854) (lf 69823350956091) (lf 105784551419033653416149022) (lf 3326231)) (node (lf 12819095707) (lf 125907571875973) (lf 131407143297191) (lf 1597575))) (node (node (node (lf 4630814725) (lf 102266795671606) (lf 4630814725) (lf 4630814725)) (lf 837765199746654370) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 3959840787) (lf 1810525) (lf 139104060407996)) (node (lf 10404224882845128286226) (lf 106115691372719) (lf 53332555735073) (lf 3211583)) (node (lf 6644080675) (lf 44535120453701) (lf 7315742763) (lf 17046757502))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 6107619411) (lf 132507057856721)) (node (node (lf 46732801122323) (lf 17047347326) (lf 46732801122323) (lf 46732801122323)) (lf 450585) (lf 68725718491165) (lf 141304358904033)) (node (lf 1286173) (lf 35738356162593) (lf 1153045214564942032) (lf 3342667)) (node (lf 11611185315) (lf 8560262142083443753096) (lf 62129722662989) (lf 131951596797976))) (node (node (node (lf 13490135177) (lf 12885549120) (lf 13490135177) (lf 13490135177)) (lf 12819226795) (lf 120960776315076) (lf 811059)) (node (node (lf 702645114753925252) (lf 131956428636256) (lf 702645114753925252) (lf 702645114753925252)) (lf 103366643761306) (lf 139103053717661) (lf 3293443)) (node (lf 846763051944411276) (lf 1630403) (lf 130307766132933) (lf 3187075)) (node (lf 12282355879) (lf 6241787981) (lf 132507057823949) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 1597492) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 1712335) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 15435874371) (lf 1433735) (lf 1433735)) (lf 106114751766673) (lf 123709622395033) (lf 68727664902236)) (node (lf 119307280507017) (lf 34638576148511) (lf 123710025195679) (lf 3178785)) (node (lf 14966841503) (lf 8412634141899923931268) (lf 15638257893) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 1543675923) (lf 139651399532616) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 68725718605909) (lf 69827243663423)) (node (lf 102815008792731) (lf 140200686117023) (lf 53332488618016) (lf 3178821)) (node (lf 11476983971) (lf 43985364615176) (lf 16040960235) (lf 100065759117336))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 51132995624981) (lf 132507057660081)) (node (node (lf 29139004465157) (lf 126458065109076) (lf 29139004465157) (lf 29139004465157)) (lf 532505) (lf 123709890977949) (lf 141304224686273)) (node (lf 144131132739452940) (lf 141300197728433) (lf 7181475939) (lf 3277139)) (node (lf 15369347237) (lf 1695949) (lf 62129722466349) (lf 100066027552796))) (node (node (node (lf 42334217805837) (lf 123158187999296) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 990910679573102740) (lf 2089175)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472891) (lf 9298167940976811344028) (lf 3211529)) (node (lf 990895282651824268) (lf 55531042054213) (lf 129757943210148) (lf 10469212167)) (node (lf 11879637157) (lf 7315628109) (lf 132507057627309) (lf 11543150636)))) (node (node (node (node (lf 1597603) (lf 14227767348) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 1712209) (lf 140203907735787)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 16174686353) (lf 1794139) (lf 8389492828)) (node (lf 118757524684948) (lf 69823216672815) (lf 122610245099679) (lf 3227943)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 132506789388489) (lf 15033491552))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 103915728511147) (lf 132506252353681) (lf 62129789599792)) (node (node (lf 3422740499) (lf 15034081376) (lf 3422740499) (lf 3422740499)) (lf 279253416822489110) (lf 68725987057749) (lf 69827176415294)) (node (lf 102815008776339) (lf 140200551866527) (lf 123710025179345) (lf 3227975)) (node (lf 55528357404707) (lf 114912455598217) (lf 1941613) (lf 13087473688))) (node (node (node (lf 9739988966106397196292) (lf 125356808634426) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243495) (lf 50583239802900) (lf 8892402629997261095088)) (node (node (lf 83417800140907063963435012) (lf 123159664394326) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 549473243359428634) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 103914386186389) (lf 1153027620231151792) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 1368103) (lf 1794255) (lf 68726792233005) (lf 13087506460))) (node (node (node (lf 112710479126669) (lf 138551351017536) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446957) (lf 47834259308566) (lf 1761463)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 106115557073053) (lf 1826911) (lf 3211535)) (node (lf 6375612447) (lf 55531042021381) (lf 1062977070777794724) (lf 1105972)) (node (lf 15637815463) (lf 15906513101) (lf 139104127393965) (lf 109962706092076)))) (node (node (node (node (lf 2483101701) (lf 15435874356) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 62128917192777) (lf 140203907735727)) (node (node (lf 5436219409) (lf 13893173320) (lf 5436219409) (lf 5436219409)) (lf 3557187619) (lf 14967087323) (lf 139104127525053)) (node (lf 1269787) (lf 106115691405495) (lf 9371950412022486253726) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 7896134315035445444742) (lf 1080992019110461640) (lf 16107044871))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 130303739076749) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 84672462880915) (lf 16107044943) (lf 84672462880915) (lf 84672462880915)) (lf 12282290327) (lf 68725987057693) (lf 1153061708313116862)) (node (lf 837756402579759250) (lf 9371810785588483047582) (lf 141302345441489) (lf 3195211)) (node (lf 55528357404677) (lf 7969930299079227113608) (lf 68726792478821) (lf 117657945423896))) (node (node (node (lf 13490004101) (lf 139650460008506) (lf 13490004101) (lf 13490004101)) (lf 11879702695) (lf 121510599237829) (lf 1007715)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (lf 105015911211163) (lf 123709890863261) (lf 3195139)) (node (lf 103914386137229) (lf 581699) (lf 59380406698052) (lf 3285391)) (node (lf 10847144907794593103878) (lf 1925339) (lf 139104127639781) (lf 116558702215196))) (node (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702701) (lf 123709622509781) (lf 8389615707)) (node (node (lf 118208171548823) (lf 139654889193596) (lf 118208171548823) (lf 118208171548823)) (lf 864795044787617948) (lf 53332690001951) (lf 3326223)) (node (lf 4228112407) (lf 117111747322053) (lf 60480052543526) (lf 12483354682)) (node (lf 15637815433) (lf 13758931085) (lf 1957999) (lf 123156845821996))))) (node (node (node (node (node (lf 1204357) (lf 12482723892) (lf 1204357) (lf 1204357)) (lf 127555161325704) (lf 647239) (lf 69826572574767)) (node (node (lf 1302673) (lf 15033983072) (lf 1302673) (lf 1302673)) (lf 12953460909) (lf 123709622493385) (lf 8255266875)) (node (lf 1253401) (lf 69823350956087) (lf 105785658228184424664121374) (lf 3195163)) (node (lf 14966579355) (lf 125908377247941) (lf 1071984270166769830) (lf 13422878792))) (node (node (node (lf 2508919334607006007301) (lf 105565330604086) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1053937981860438178) (lf 101553901283135817486237712) (lf 9372026984762097385646)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 3557187621) (lf 53332555817045) (lf 1153060608667254972)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 53332622934096) (lf 3244351)) (node (lf 2886000675) (lf 43985364631620) (lf 7449960547) (lf 85772107743256))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 8707709976289488486540) (lf 5839151123) (lf 132507057856689)) (node (node (lf 15944596496389) (lf 117661971955796) (lf 15944596496389) (lf 15944596496389)) (lf 4362510361) (lf 105180088500219139439820828) (lf 141304358904001)) (node (lf 18143888236565) (lf 106115691421873) (lf 1153045214564909264) (lf 3244369)) (node (lf 15369281699) (lf 745549) (lf 62129722662957) (lf 138548666662936))) (node (node (node (lf 1155085) (lf 13893107776) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 120960776315028) (lf 679987)) (node (node (lf 954846693886673028) (lf 138553498501216) (lf 954846693886673028) (lf 954846693886673028)) (lf 104466155389082) (lf 139103053652125) (lf 3326211)) (node (lf 990878240020267148) (lf 1613893) (lf 130307766132901) (lf 3219847)) (node (lf 15503581351) (lf 7315529805) (lf 132507057823917) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 13422362676) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 1695943) (lf 110621361578709332567638062)) (node (node (lf 1433759) (lf 15436636262) (lf 1433759) (lf 1433759)) (lf 132504104607917) (lf 1008925627905638600) (lf 8389607532)) (node (lf 119307280490633) (lf 69823216705591) (lf 140202833862871) (lf 3178789)) (node (lf 999903581552459926) (lf 8412670172895966150788) (lf 132506789404873) (lf 14362001415))) (node (node (node (lf 13221568645) (lf 12214460470) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 1812111379) (lf 14228774996) (lf 1812111379) (lf 1812111379)) (lf 29140413874196) (lf 51133398294557) (lf 69826438225983)) (node (lf 102814874558611) (lf 105015911309487) (lf 123710025212121) (lf 3195205)) (node (lf 93469629776035) (lf 114912455614601) (lf 15906726059) (lf 102264782405656))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 46734814781461) (lf 141303419314385)) (node (node (lf 46731190509573) (lf 131955623329876) (lf 46731190509573) (lf 46731190509573)) (lf 1531963) (lf 139103053766869) (lf 141304224555201)) (node (lf 414348759850500116) (lf 106115624304816) (lf 6778806307) (lf 3277149)) (node (lf 15369281669) (lf 1679555) (lf 68726792429645) (lf 102265050841116))) (node (node (node (lf 86321394720901) (lf 125357211287616) (lf 86321394720901) (lf 86321394720901)) (lf 8781505959783715651750) (lf 1761367) (lf 2089143)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 103916399599773) (lf 9298167940976811278492) (lf 3227913)) (node (lf 1302559) (lf 46734143692805) (lf 1062977070777794724) (lf 10470088732)) (node (lf 11208532105) (lf 3984911095072614285324) (lf 139104127590605) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 14362001460) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 6376104027) (lf 141304224653533)) (node (lf 972861642219094152) (lf 69823216672799) (lf 9371954918371161194702) (lf 3309863)) (node (lf 53328528777233) (lf 98531217785703672605851654) (lf 16175145189) (lf 15301927012))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (lf 97318390292621) (lf 8855446076609906966728) (lf 62129655382064)) (node (node (lf 10134659219) (lf 15302516836) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 53332555767837) (lf 69826371108926)) (node (lf 120407194820755) (lf 140200551833775) (lf 123709890961617) (lf 3293511)) (node (lf 55528894275619) (lf 128107668971721) (lf 62129722712165) (lf 109961363914776))) (node (node (node (lf 9731907717) (lf 126456320278586) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 46734747664404) (lf 9445818464107209818288)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 549471593488007194) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 121506572230805) (lf 140750441922736) (lf 1876069) (lf 3195235)) (node (lf 56628540137507) (lf 1925327) (lf 132507057873125) (lf 109961632350236))) (node (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672337) (lf 51682885550102) (lf 139653413519542)) (node (node (lf 100615582834835) (lf 139653412798566) (lf 100615582834835) (lf 100615582834835)) (lf 139101174472877) (lf 53332690034775) (lf 3244303)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 1892455) (lf 12214255623)) (node (lf 15637733513) (lf 14027432077) (lf 9298240007368016167116) (lf 13892943916)))) (node (node (node (node (lf 4630585349) (lf 16107044916) (lf 4630585349) (lf 4630585349)) (lf 129204361715875) (lf 53331750363153) (lf 140203773485287)) (node (node (lf 9731940489) (lf 116561655005256) (lf 9731940489) (lf 9731940489)) (lf 3557187603) (lf 14832853147) (lf 140754468831452)) (node (lf 32437673631771) (lf 106115691405487) (lf 1843297) (lf 3178801)) (node (lf 87046201075363972919787536) (lf 8486430125394151096454) (lf 1925227) (lf 16107233392))) (node (node (node (lf 73735) (lf 138550679928886) (lf 73735) (lf 73735)) (lf 130304812884109) (lf 5839167571) (lf 132507192107185)) (node (node (lf 1220629) (lf 16107823216) (lf 1220629) (lf 1220629)) (lf 104465886920854) (lf 68725718556749) (lf 141304359002353)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 9445746397716005191888) (lf 3244363)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 59930565189677) (lf 123155503644696))) (node (node (node (lf 10268844169) (lf 12885450816) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 121510599237781) (lf 1007699)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (lf 104466222637226) (lf 139103322218653) (lf 3227907)) (node (lf 121506572181645) (lf 680003) (lf 59380406698020) (lf 3309935)) (node (lf 11745419427) (lf 1053962173398220994) (lf 130307900350637) (lf 117658213859356))) (node (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783085) (lf 119311441764553) (lf 8389615675)) (node (lf 118209782161559) (lf 1135011022429847708) (lf 69825498701855) (lf 3195157)) (node (lf 6375596055) (lf 125907840344261) (lf 56631426072614) (lf 12885426183)) (node (lf 96768164659336) (lf 15906611405) (lf 62129856929895) (lf 126455380754476))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f4048415b859626342fd8a8b045a261454c829105022a7c246852f09062a8448984a508961a2c4d5809106a6245426e84cd02b6187c55280eb031d2a96160882d107620d4551c3931519187e35e861f07be2a2444949158d7a2454335862295430b043bc4a9f8a8e10442898091153b0124023811895331a2c1ab835906460bfc0b18a9b152e244e16088308bf72a2c165822d0d161b144c28293153226341ab835906460bfc26e816315362a5c20983d70cae244c2fd4a9b80be02a254cc2930d8a1a2c2068435131a2a5e1ab835906460cac19682ff0122058454b491587a62452549c5971523175c2b64a8b85962a2c54889870d16112c2768a9312271b1c149835902c2244c54bc049008e0442489c6c70526165c54a835706520cac3358912952b104c206865895271b1c5494a9195162a444c34a9385260b043d6832906ad2a4636384a5131e1a542e8885505260c8c1ab4a8f8d22197c2294a8d887e11d2545c4a5058219bc41e8a898b961a52543c3cf07b213a2279c41d0c6d13b627983d109d92a16160866f106d2a0e3be80909503258c53fc67510d529f60e7856c94f701cc53c801700ae072c0548241085a086c1ef4a79838a085c1204a77852a29d6031820489ef111427b847094e719e435a4a7180e605b2398c7630e6129be08c811b016e0412536c06504091bbe3b186ee94d717a434f4a69850e0d42533c40100f5299633f8a63897a1a423a2c745079529862da86a494bf11fc4e04a5d899e128a52dc59711e129662e1869494af037452ac0d7002d294e330869294a301941e041d786de293c2bf857b03ae17fc48d4a4f8aa2154c48d4a4d896a1152525c65f08a929261b68a2a948f10741d64a45887e1152521c3930afd2906146827f01211c7e13c871f010528fe0ca852c947b28ec41146f58dea020a51dc2cb0f9128e61c98a378a9615ea51ac30306ad28ce0c38142942717d45094a318cc6157a517c5890ad91cfe39f83ca945b10fc2294a2b8a961572514c36d0ac5289e0688a20944b0db44b0c9610ac1288e1b68962944312dc50fc36d08b528760e6856c94370d9c22d4a1983760aba50bc2930cb528562fa86a68e9f0b2443b47418e9e1b8e1e586e30e81284e03c82489423098c0d6822a941f0e142b84a018b1a2802506c58d0401282e2af865d0d1d2826267846a8ebb0c74170472985220d5a37cc6f90eba1ca20e8c5c30d1d07260e881c9002d281e0e783890ae128162ec865094071b442a44a01838e15b24ffc283012127f62eb856a93f7038423449f980b60e0c1e049f786ce258a4fac59b0cb5044e0188035022611e41de49f3852e0a14048473b886a151a36dc6db0e760f2a4f8c60309f61ada4f7c54b0abd27b6211863693d719e434749e98b42169c2ae49e7887e11ca04bc3a9012e0e9a4f2c54b0af9278e34282d093b7198435a49d384d6098410249c9850e272210ac9db042a274a4f0c281069e277e134820493bb0e042b549db937e02424ecc6030c61275e09780bc93ab1cf41e549d3865e0b7a4e8c66f11d1273e41a866d1081273606c8110866b0a6c157433386660cd404849cb90de178c43949c9838a07fa4e3c66f1045271610b82e49387037c4e0c4e508cd26fe096833105c10c8618f8320937b0b243e549bb84fa02424dcc675102d26de16f815505cd26d627d86b49367079419782be936313944d7c2f90d4526b6193834e93570cac1968090935308140d48206934f0a0c10249a58516073410349a3838e080a4d0c5f10ad9054e0a985b5133f129434f499d851617ac32d499b8516081a4ccc3fb07f21a7a4cbc1ff04b606ba4cac6790ba21a3a4c9c0d908d12646261898f8cfe1a424c6c2c10f59262e3678358931325cc4374987858219bc41349858582209a4c1c1e103fd260633786d292ff005c4bec36306ca0f024bdc2c1106525e6160883692ef0d641a783290da50c86190809092e307944b8497583c20afa4b9c54b0ac125c619282be92df0a040f2820492db0e042b8496b850202424b4c207040a06a40e949678bd61a824b2c3c307820fc41c74963887e115a383c7670e0d2586331845692bf257c143828b10e5257e3f982931001045e24580d9022d257625b845a8e371d9c38d487f90fe005a4adc42f0785256624583c0908f211c3be801692af1b0443649558702254e2cc856a92a3123408c494f8d9e15224a6c2930ca525064a088a492970c3c35a49498c0a17fc4a3c08307961bd43b3873c928b0d9c234494389ca1a8a4a0c597115124fe27286a4927b04bc172493b89ba13341ef493990c60b24407493781b2119a49ac4c30d2124ce1948912926310fc2618454925f0a4c1ab492d835e005a37ec7390dd3020c37486fc92571fd417a87d6925301cc0544927835a07aa489c32d0526024402f8912924b0d9c22b49238492091c0d5822a924310d42a2414f82a6053c0358121023e247e00180830dba1d9c37a46e180061b7e37086de923b0b04416491b80060f2c36f87630e7d2466337882d122f0b04407491587ba13c2489c205040e06a40f54911886a0a5432c46e780061ba4373490f8cfe1a3a38fc6f30eca1c7a486c2ef05ba091a485c59103d20812484c3db002d07660ec86050af9241e20d84bb0a59241625584f70a51240e1c0846492030b0c47fc2c91009) (q (ReplayFast.packedGroup 6 0xe6c52840e784be056422582f503920b2c560834f0f720f6c07343cb895a0f2a36ec6f90631039e17a8325064e039c4a844e98dba000a073c07302d605b405c814301ce0f7400481cb04560902226c05703fd0f6e17a88650641072612f82f502b2041c1608359069e0c0c0e4840d106224f4578829b0cfe22d436888bf03a213a445b41c985ea0d3c1ac868b07b624ec4a88325064e01cc538816b01ae03740a183d107ba0f644918017039201cc194844c92771a2c1ed82f5069e0c0c1ac82c1104a0a6c57888370da220f433f82f503a220e4274c1cd05a21a3c10485b504850f6e17a834f05820c74190882b00e629c456784e901ae03741ed492d8a8222d21e5c4bf0795072636885f7039209040d686488dab180c359464980be2722226c68b0da6192454d43db953629e40e683590c920fd400b83db0bed097e4c2893b04be11344c2878110ce218416587b104fa0a2404880fb15b625d400b82bf01ae07cc0884339851226ea12fc9851276113412f89850f02219c430822d02b21a2c54088430cfe2b4443682cb0f62257c145828903a20ce4048886f0daa06340c281cd0a861514246843b07ea0fc41fb857502d6059c0fa823501ae03744964ad195022bc44214a81889a097c4c2878110ce0cc4568444d889a2aca52bc6650abd219603984e902da05ac01b812f01cd113652b88430cfe0a6c4c2886510be1dfc348868f097e12b454080d3018a11343348a4f15612a0652b8843130a0cd40d885b515020d9c2ad857310dd2bc625a898e94af261449d89850f02219c430815905de08540398a7114f2295a49dc7d1098624ea577c5490a8a120c28e4aed842e0b7a567c2ef00e629c412380d701ba2b3a575c0f5017924a6030892895c30d9c2294ad185120242384c1270dbf000c36f87088e7b0f2c306873d0ece1d62274c2ef02d60b74120415b80b204620acc4a502b60564274866f153e200a565c05f1536046c200803100fd29ee07d811109db07cc15f44e982b213a453d82870d16112c2768acb069e0d5c17486c915a12b2e18e832915a12b0e02f832506521b4421a890b06b22a6c314823f0cad2ace16587b08c3b187432b4a7b894a056427487d11277034433a8a4510d513a60ac84e912760a1c53d4a9d95ca0242541c84d150529ee17a834f05ea129416583590a76263c49ec31d109a1df43d78a9d12a124ee27484a510c2219c49d8ab3127a219c3c0815902b60c0c4af8289067221dc33c8a7a95672b0c5654a87891a29ba49ec15909d2219c430893b127a2b0c42184a5131d24f6252893d05de2b2a53dc6b30c062ac249eca8710e6133443088670f0224ec49e88430cfe2b842ef81d110dd24f610d8215127a29ea543c86710c224ec3c084a5150e2aca570c86710c212945708aca95d303dc05e4ac385de2ae610d82de950f1b1455c833889d32a1c1438a8702b22ba425284e9131e1df2274c2f5069e1a2c22582cb15d20bd45618329064a254403983590da613a45758aaf0f912bae345844b15862a6c4a844e987e6192427483dd12452ba617a8ae7863a0d3a572c04900960afa543c4a5150e2b2a56dc0dd00b20442543c7810d16112c561815905961ec410a8289150d08561778214959f085c00b4acb931e210a543c2ef150e01cc53c8a9b07e613a424f8aca9577179c2ba415982b6056455d4acd80be044255cc435157129562cb865a82b3056456045398b2e1f9a0acca55094a26141608adb10621de422582e902b20a1c1a78359064214ec29c805f1536046c08c8071159d056617488310ef220ac49d821b02b22b341a78359064214ec54d4acd85d209fc146832115992b8e2818501128d2b8649d821b02b2091a56fc6d106b12b76227845282b30bbc0ac4a5582b62aec4c2868b08962b0c54384ed094a0b04560877914aa2b6e4c7882494ab0bd4143834f06b20c8c19086d300e6017c54d8a790c9e1924103890d039629540b24ad98a4e0e94238419d8106067437987650e192b5e2f3856e95ab0224043833e95a71044206854695a312944c78a9f10b92b3e05b80e8959b024409682e3042e08dc565ca5702c91be637c8082959313ec5394ac787220efa562c49f05c12b0e1e683d509d12aae429885d09f62142494c4331251187e30f8aaa95830b0416587ac957f072c103438f86c60e3a55ec30306a92aee16087ee89e305142784ab98c2a176c32b4ab781ae03d408a415982b20b9255ac65f0d19113e331844f0ac12ab60e68570953b01cc54d456f839a15ba0adc15b153a2ab42528ab3953e21da558c67310e12ab65568aaf894a2a7a556c2c1108212941498691131e197c42e8455063a03441a782eb0fd52aae32c865b07fe16b41ef4aa9863a0bfa553c0f7154b035c0884aa1806e03a254ec15b094a2a7447d8a9f8cf21a4254ec4a515112a6633a88a0952f03fc2428a8b80ca0462537c065023525ae1a98359031225aa4a8c327064a024248ac2eb0f99187e1b183650775056e337815a8bf70a444b54339866e0ce4048415b9516056c364898482b717ec54582cb0896056c4c689850a6214dc116868b0c3e08b43458985153a2454043805f14dd24561f9840d152e10ec4d5828100ca0d4c08d81611229187e29b861f0522017c394835902360c8c0b082fe8c3f0fcc2068a9708760a0403289510092) (ReplayFast.packedGroup 6 0x2dee3fe82f50fc1252631b86330846106c4a44b7992a20d4a5bbc65b0ca20a141ed4b758886115a5b9c17102fe14a25b8c54d0ab92dbe331857e96db1cfc2a786e096d70a3c0734b69861e1aca5b3c44108a51e8e3d18899128d22463ce8891128d1d0630086b2898f1d04263417782ee0b4a5b2c4050812149a5b1c35f06b6114a5b0c0bf12492d7e2ff857a92430c0c4a886b509ea248258ac359162a0d4a58ecb11163a17143974b5d9182005400580130f152d6e27a86b496b310542a0480d915e20325abc5e30d3d29de5a88a7696ab27e42f4887296a717ac2fa8b4e96a3178c2f78b4f917e00540058013002d29de47688b70bd200540058a76969b207c2f1881a96971fb42fa85e1149d2d2618b83150de92d1e0cb852c95e718dc57984230de92d1659182a110512d0e36186cf11d1255e4ab8876968310142058634967f0f941f1845a91071d1436d86e70e5a0de6151888306f12cf620d84b30a4d2cee22a83e908ad2ce636786cd11c9126e2208123095e2cac24d4b379656141259ac35f06b6115a599cb3110ee1afc4394b318d861b3447d4b2f90461b0c4044b2d8be21a92595c441092e1152594c441094e13e424d4b2782e605d435a4b25881610243584b2386be0d843344b218c021ac2586c68509fe2c32579c6370c66106c5794b1f8d0a0c4430386b2963b2c442b183730e5d2c6e2da869e9633171439f4b1785ee2c1a58ac32713e52c4e30186b0962316dc2a6855e961f11042538454961b0c4c35a437f86fe162c2b54b0b823a13d42514b098bba1a92406c00b10192c1e1ac8353064e29024fcc86713f125ae005896a960b17bc2ee8a4e96071a1418289b4949f204c5274b018b5a188a57fc831002a002c009878495fb1a144da4afb8d0a1b5257cc2610c452bde1b6856095eb107c20b8a9c95e718043974af18dca1cd41cb4aef8a9615fa4bec00b12f92b460c2818d09452b3e17b8ac38bd61a9a54ec4f909fe251a540c2f70d4529de009874c94e3110c22a4a4f802a004c005876493f30054009800b0ecd27562e38a28937716a4041875f0c19269620d89468e3b000c38e8210930b16d431b497d802a004c423496b802a004c3aa480d802a2032384c7530a09126624c8708923f082c48f46fd880e1bf41cc496584ea18da49ec5710ada0fec1c5493b830602ec0824933851209f454e492d842e07140f081ae9137036407b887f022226cc02f8090912f0c741748893850e0d3a447c12f05c10a7e030843301510a7614e829f0dc1222e1ff83fb08d521ee41582e080af015c054427f85d209fc146887a910f13e427d87450dc61bdc37388838a9e19a243fc0f5026a02f243dc321012204b41714861823604442408104905704ec1ec480d80261dba3eac03500f51ed619589328227121408940178f3e005a3c6c79510551e2e3d0880c8ed71dac3da47858ef21f523b3c7810ecd1d963ba87648edf1e3443f47638f221d8a3abc79b0ead1d563b787548e9b1e5c3a6474b8f4a1d2a395c7870e550f7e3c583de86cb01341b24629809618a21d0c40f07410e76207839c873f103c1cf4399880e0e621cbc407072d0e56203839487330d741cc439786ba0e5a1cac35d07290f7e3c283de802b00541ef400b80160f7a009c01307bd005e44980169057221c00b480d912e005a3dac7b5002d1f5641580168ecf218400b4765901a005a3b1c883002d1d5e44780168eab1f5400b474d9116005a3a5c89b002d1cae43d801687b30f6400b436586ca005a1e7c3cf002d0d8e1b180168e471cac39147198e561c62385c72b0e151c1639587048de31cac37840838eaa020a001c75500051cde3aa873688931d8c22447158ec61c52381c7630e051cd63b187348aab1d9c2aa472f8ece2752274c76709d11bfe3b3872e8df71d9c37f46f38eca1bca2aac7570aa911263a584488def1d3422440838df6020a379c6f301051b9637b808280071b9400141d786d2075a493c04912d5187e54a861e822700a4089473d88161cf2491c97d12c91f662cd8a768adf16342b747d3891627e23b6c5971349076e02181da81e7010407941dd80860772224c35f089115561b085548c1f102c3074427880a109a1bcc35b06f11836205860c8c23102c308450588121412283c4090a0d0dee1ad837a86ef0d6c1bb4055807e01521ccc04507310e5e0228396872b01141ca4425880a10921c5c363071510ee206843a8873103421c443d881a10f221bc40d086d040e0248102820b0124082462984c6249a311c4130c4507ae02581ea871b0d8c1c6462188261882312c4130c49189e20986268a3b104428e45198822146228dc4110a35145e208851687430d941d0439d86ca0e721edc4130c510e7e1b2839e84bf1044206892c834b105431a40e784be056407383db03491d0e19485a38d8e0d5a1e5c60313c906960d284c301a2070e5258690834b0b2c16087cf0f4e1f344c7867f05361f6c3ec87d30eda08b425a84ad097e1f8443287eb12461f9c0e887e3039a19d43ef843f0cd2069406980c5149e1f940f48a0c834b19fc14d8335087e19a44f581a50b461c441e587550e85069621f89630cd200940d281c2924721943688357064e2544561843507ba2bba432c3290df31b241ab43db81ce097c17482c1069e0c7419187cd10820e6e2618a9e8393))) (q (q (ReplayFast.packedGroup 6 0x279a290c44b10162044318841b0a421ac432e86810d06157c2ae86db004a1cb2290c5230a42318a61fc60318b1146e2da85990702146c410867912da281c0e38765188e1a3228dc3810a3e1aa458284cf14123134481847f0b3225b450381c70eca1fc461f851b064e0afc0f6834e989b2c14267890308fe0e0450485ef0b321dd428f862b0d521a644b68a07038e1d943f88c3f0a3619cc0438327074210f41ab82bf03e60efa255cc5d0f9606546308c6505da0bdc40387ed18be1a143b9880b1022313463184ab09762c3458f8af304ee2f2c4a3854d1855319663184a50d49318e29484fb1371317662e8c61904219e40e88c5f92aa206a62ec2f9127d316e07180db0ec9315e62b8c48989b170c2e38c4d1041315e62b8c598ce6207262bcc45137131561c4857298a717743504c5186062bf2492c663124a15c21cec04d0739313e17c84e70d4d313617b87ec9897171c4f74a6985ee29a2624c2cb058a2012623c4a5097a11ac06d87ca988b180c4904c43807215c2620c0cb144130fe08181010a36128a61ec38d08d530ee33c86b295ef152c57b4c39883e14aa61bc54b148530d61b58371123530ce27d89b50cbe11c2618c039071530be32d8c030cb130b62ff8c2b841e16aa614c5c7184f06ec4f74c258f9a0bd43f74c238fbe0bd43fd4c2188d2119c1fc838c983f0804016820496df2dbc23a4c1d80ba0e141df4c0d981a115260dc5cb13d5040e05d810286130c2430586b29833017460bc1cf040d30560cc84b70a51304e2da89ea98230c3c57e4c0f860627c2606c667055d302e1878afa981309941134c07808e012c1024c05863a0d42601c5ad07b53006150830f05692db61af835b08b12b1e03182068207060c0814a5794ae0aba017c02f071d2aae10080a304052a0606880c90f7525ae33c8a628fb71f6c4b54921872613ec2bd865d0d61212e1328269035d1fc605c84a28ef719ec2de868e8dbf115c317c6630ab910b625584f90a51054620e852680cf0b2442182cb0f5e248442d8067094a0b04412842d02a20abc332855f0b6a1b7c31787f08dbf16d4490885b0592210c2e388590d9a1a7a317c2f70d49054616488431242216c2ab81b103761fc41438a810d861b3442e88590ce6054442b442d885a214c25b884f097612ac252892110b60b24421877b108a212c05f80c1019a0ab431788590d9a1b7c3bec54d16d91b7e58d855e8c5f1dec422884b16221cfc370854f179a1582119c0f7022d05462a586030afa075410081ff025301942ce40678582209433a82c9108610b442982c1104a0b2c3d78129109a1df4033815104e20a4c143828110b21fc404885c70c6e10740dd80fb1092157c0328665022202fc157415190a20b24421842d10a60b2c3d7892110b60d3c1ab82f70d861b343f88aab10b206ec29385c7083a157c4f78563082a2124331885706ce01942388593158d019e42882c9108610b442982cb0f5e04a4490885b05221ca41a786c30d9a0bdc42e8aab10b21fc429385c7037610542af8a9b0cba019c5bf862f046504a61648843085a214c160882505961ebc426877d0ef62114181895106520a4402f885d1802214455589b50a52276c293865f0d06064420a8473153603ac0338111017e0abc0a881b7037e02cc36f8128980303fc0888119017e12142408849143e213a490c42d10a612f4348867910ba0b043378824885b0b2442182c1059620943d7842d10b6300c600886510ba19e4426877d03a221643688357176e2482601c48d09122124427836d09862a3a216c2c910860b2c3d782c1104a05142ab8c030d9e21343be8c0106ae10b44a84c0385961ebc241848d091221444248bed109d10b602f811b02320adc05b81ff006e03a426b8549086210b41c68464980321343be82910502254404884ed81f613b45fc4bd989622f624c5c2f7050e262a5ffc4a50d4d2ff625584f90a4d1cb6396837697f7171c3f84bf981f604625fbc251049a15f25fac065040d2fce03283c297e306dc3704bef8b1215aa5f6c0d114452fae27385e90d492fa62f38a1c97cf007c1bd4be596de11c25f1c063077d2ad655a845297c319ec2e0868e97bf170c4f54bdd86ce11925edc4a917b319f43484bd789722f562e4869497a70c0c1a74bd1894a119a5e7c50116250c2e1858946979b0d9c23545b98b7219ec3474bcb8c0e18044a34bc9887e2932015c02b006e080a5e3c41d13b12f160ea85809787181431a4bc1815a03ca5dfc0eb15192ef61c983aa97771c0c0794bb98c0628da51cc60314712ede2528690976b0fe41c74bb38daa19742bd4bb1823602dc0824baf883a14aa5d5c68117552c6621f84708b6f16dc58c4bad8c061b5435b868115392eae34189469753198c2bd4ba7899e119a5d2c6830d612e8e1c189fa934b108c4d24ba18cb6194413083da973f178c5cec56b0ada266401d838a9737171c3194b99899e1a8a5cbc4fb0a4d2e5632f8b7e96f32de45c9c29106b12e462458468971f209433f883e971b0b9c16f82eb027d2e2e13181ad044d27fe14a89fe97130e5439a873e970f16dc48d4b8588ca119c5c1c03907192e0622284471235088e11181ae96ff13ec3584b7d88b62c3c1b4894696ef15ac2b6803b07160f4c2158b768e1715743318452824f0b4c05982d105a61694093870b0e89) (ReplayFast.packedGroup 6 0xf74267881290630e0423643e58a520f94295481391a21fa427184d116b91fde17686a08f730bc4352425f9026097c63447118726315a2d5c6010b550f3634282d284bf097c1e688c506522bb2208c423168d0f361e6825f060624ec418831d109a2bec63c440f887e034422a425f8f721044462825f11820f344098aed0cea19cc45888bb0e22262c367840f0fee30a445b4711879a180c45a84fb16fe197432f857d08e6075407582be881f097c4608ad3081e1234244835306ae129434e8b9d115e07ec2b98413887e2b82208c25f118210442098a78881b1b9c39c43d78cfe074212fc81304be2314160866f1061097e1e68beb0d1618ac20684110d520f5c3698c4f0f72204c12f88af02b21504241848d1162227438888bb0b1a2b54489425f879a18ac354868b07ae1b4c3dc851f09122abc12f47b98f72204a63cc673117531ae14380e6989f313c45b43d787ae204a632c5c318ed0f5e1eb8beb02b2103c5b688b4881f1034208854487af22bc4098913081e0f5a627cbdf0799103e33c83cd189e22ec20781d1116d103e2c6840e989f1c4444e83cd0c0619e4206841116fe22d42438aaf0a7d1c461e686030cf20e4c5c485810daa03ac0ea82b306060afc418400380061c440e04bd3872611c22e4c5c9098a1a525e5c5cb0d1d21ee43d82e0952b065c295410382060afa45fc4fb13cd219e32f8b128fb703ac23b43cd8826103454a88bf079a1954409829318d10f5e33a88b087ab0bcc35343cd97d62a5445f840d0826219c2cb8293116e195c36386d10d9a231445a88c110260f541eb83cd058220c44ca8a9f0fee12f43ed82f50cea22c433c8b4397a626d254ac8bf152a0f545a18bcb0b6a204c489868f0cf219bc4624a95917e2a5462786c7118a1b3460988c0952b1fdc2da88bf081a104c5f5886705262a5432c88b70b22319445d47b985961ee2634c2c910cd31966138812952b165c1498a94989f219c5f5c2c91025103e20781e915db24ec4184ad583d2103a53cc6c30d7924ee160881290970bac5c9832106a517b60ac886886730db4416421585de085c10a8339025a0b9219ec48512750856177821515d90ce6007833914f1085610b800f0bda0bbc03c8073002a0c8419982e5030a085419e884b04da08f42d949c58b86158a486c6a107fe1a8a320c4cf09c22bfa2f6c2ef0266271216ecb090d4a17bc57f40758cb20fd4329402980520a3c1a7807500520a3c5f5877910620c84039816b121a04cc2f685db15fd01d65f5807502d20474014882512fa201414d8b8f051e0d3c18182d280eb2fac014897d107e201414783410ef2039c634402980522104418877918d500a6354802917d6313c0b6809f00ea05a4632829706b20d3c56a8133025e0b7457f87851352190c32085b298ef12d43464c4f80520a5c63b883f06b21b4441b80bf0fde20145608c4f01be20e441985d1037612d4529ca53055d31de5f586cd0d4531d61b686de805320c43bc8c6b108200a43f7829306b21b3441f8c77189f165c4028ac101ae037406f8785038e26a4032893c80531fbc5f58779106205b40b4802908060fdc627883f18d631d44208779106227cc048834f04da19542cb8c77932a20e2627c6cd189d00a65f5816d00fa31dc4188779012227cc5f5816d005200cc1a7826903fd31de5f5816918eb0614639c293069d31c62ec86a698d71b1c6354c6f8d6a09643584c6d81061d7a110c31f04420b7a635c35906a60a5c4d546938ba21a4a5f5cc6717d61b1c557884097d72fac41f4c699066037c5604c6785260d625f5c6cd17d53196037816c97d71a845f584d3186b176457f4c1d8bb21a8260cc6790ef627ac34885cf0952251a5f4c5e50bae2d725e5c5ed0bb62d725bec4cf0d3d221e59188869137003444d452186ba148209dc00d0275103e20784130b0d2db625a8a9e910f1024443488386b6220a5a0cb6d16f925265a0894896ef1b445bb41d786b6075a57ac35b18692b8e2048af4934b102c5e54405880a2692344c40915c5126e344849a953b102454e4521881214825e7c58917d12e063418bce917b0d7c5c047a391861e8a448c8bd11211136144844c97df166460e4b538b323062594c68316511bf602286fc96a3178c5f74b438bc22d4a567c5dd16a1255e5a1895692fb1b34567487f909a25f23eac0d910fd0e861fe87d4809b01341d0439f809a0e7a5afc44108861b9c39c8745072a2d7a631c49d0a393186344866898bf086c1724c5d870211a262cc5e10d41315e20e83a6989b0e4c4564c47810e017c0828118987f0dc40df8560981f203c622881698130fc421d4b8d85ce060c5c6487b863e0b940d58226827704ec008800707ba21ec60482e497130e4c4f2cba908e912ae16584aa8e5b0d3c1ab82ed0da5148e1488ac68a3717c4124444d83961132081c675020512ae62482cd1012315c40784ab0a35148627d84f9171112ae2da84ab102a30fc339881d0a4607542be865d16fe26e228dc80f187e1dcc40588110a42206c339881d0a36205429186310c66075420d84230afa19742a886b10d66093c54e45238cea205c27d89e701d6303c15f451b820e146c2554521987e1dcc40588110a42205462c86310846106c31982b10a9627942bd89ef17ee07540d18bad03b60c0c38b82bf0e6e020c075839509fe)) (q (ReplayFast.packedGroup 6 0x1f2c4a1c96b1041088e0cc867502ee270c06f846708d21344545804700b201946108387128603dc15e8cb506c6071c1114943992e250a545c0df0235270e33a81771386011c02f8065196a32ac07589b301222adc198811512ea32ba4e1c675193a13ec66280eb0592279c40a4199833219cc404878102ee21c433a804d10d613ec53f886313861f442078869151603ac07b80fb08e60c2c32f8cc1962621ca65dc0e10ecd270e27d89c310d232cc07589e6996713ec53f8a8b10c529fe1c98928833319cc0cc430b80ca33020ccca7f196619d40268177197613ec164881d0f960c2c2a5819900ca14ac2948415094a0f0c1de859b06ce1b6458d855c9983166c4a887d3198132ee33a8c9c9867019465f4a7f996619d4026817714fe30cc0328cbb197f0e042cc83c0986719d46194a7f996619d4026817714fe30cc03285990782268c1c28c9501ee0462659c177138632fc33a82c9103a205c65984fb00ca0bcc66289bf01d6012415e89e708e6197c58988cf0b3625441024cbf8cea0b2465f4cc794fa0e2c2b54cc582ee0462661c59b103d33064d4897e997f20744078817197b0e4c27d8928861713ec185881c99770b2440d4cb9988a1caa494c7db125132de3f287e7188a1f5a656c433078532660be8472982b25ac3ef4c0f89ca0bec3524c07813a14aa0bbc177104605dc3a74be5838a07fc13e828901212c1e47d8c2910052a96607881e94ff305446549f383ca07fa0bbc1770fd3326443647d981ba1f62274c4e90e26076a3ecc0d70f19192e5b687e882ef192c0bb84fb14fd05de325867310e205dc07580ff10d61f64434848b160e218a3ecc9e710d505de32588090ce621c40bb87d10cea21ac3ec88690916218c1c9892988e2197c33186b513e615fa3ecc40f10d505de32587810ce621c43ec88690902122c0bb886b10c6210c1c98afd06060afc0ea8be48fb3192c3398871089619d4435848f00ca1f64181897515b62a943b347d980ca1e0457e86b713e229cc42185fd10e621d44d982f30b362b6c4df8951012224a44b484330bc619520bbc0df159a26cc0bb8c0706620242325c7d90ce632b432580eb01fe32ae64b82c9103a203c40b8b07872611da325c64b0fb219cc583848f1956250e65a894301be2b344d98177180e0c0c198809114e61e82603cacd12ea2b9415f8b15025a26fc08882e705de01644848b8a8c971f643398c0701d6012407f80fb02160434325848b118e233427d84730cbe2c4c467859b12a2328e15e82048c97123c65a864b1867325c4a1cc331951192e27282f31286328c35281690db217ac2f485d90c96190c099800b12d1301e3ec8c07195b122c4de4c078fb2301c655c4fb160e3272603c67319521f646038b0718670b24185c7731016204440787cb102e0e4c0cc89210c12182c61984f718720f941854c078fb22c1c24780df159a32d427289b305e6250c4df86a50db202443258643180d2c1e24089bd859220523ecc7d90592223e5b688208fb31f640758cad090a22fc64e47d9995a12143ec8c9d111e06644de488f89f632aa3ecccad00ca1f641818305194e0afc179888f0222037458347d98ce632a465684850fb232d61648cb3900e2c0c40b47d9995a019408880dd01ae12144d982f3137e2c1c3ec4c9789f63272583c2f300960ae40f0890905be2c1c5c58157192d1f6616488170eca003c04887d913e2207a658c00d000a003c64a4b1595ca2c5415f4cab995614a2657c0dd192932b62258675091d32ae25b89bc99530b2440e4ca78592201a652c35d06be220427d847099471a9435185e30db132861c987d6993f01040228476993b0b2440b4263865e0afc13182de9707011c5c14c9b8bd2293a0a1c143030a0592207c4b7081d326616488189873065c61c47378e6e1c5a58cc4fb16312bc62038af0945f0fe45174c978d461a942f586d8992b0b243b24add86da2b7450f4a2f96a2178c1c5803b145d305646b87e309f6305239ecc6f0e7a1ac2649c0d701ba1e2a4ebc0d701ba1d8a0bbc0f713ad049e0bb8126992300b401d83be991f0ea404b8054991b06ec3fe4c8b80b207fa644c4e118f3002c00a8c78990f1b3c49949fb871227ea642c2970cb5320e240811b190301640328c2098ff017c4624c7d83d20afa63dc05f023126860e689a098f3004c3b54c69822a046c07e805f0121313e0058013002a1d325f5c2f10d412e760538652934707844d14b8380c202425bcc03703fd2d5617c89aa935f1b0c4d74b478bba15ca58bc4e115a92c560f28090960f0bcc1704aed8016004c00a876295ab004c00580150f19109e2138526870f0e241c383df002600541b14ad380260054005875693631b0c4d84383870611b253cc0150e55290643985d916a910a62f484290ca127fe07589f383aa212e18182be8acb159434f425f84be212a2fdc25f0bf5085612f82149357097c5bc498b84be2c1a4a8c25f13fd24ee12f8b149267097c58b400b84be002a009c25f0025226e12f889a924f097c520491384be24ca13fc25f04fd005612f8014918b097c4a8433384be0cca460c25f135522ee12f8926916f097c4f9432184be0c823dac25f0f69024612f8090828705940b6849f028522d6232803908cd22c6232846713322e0a457c0a5014e081244ec47f1205213601c83bc9027) (ReplayFast.packedGroup 6 0x19ee3428b688147028c0448433185d16f633d85bd0d191d1e39887469a0310cc32c4cff842a1ea267ec4fb08ed334e1c4846a82f70c4c169817b0d6932260d283be9567133c64445ff8bfe334a132c2db04ca0892180c3010a3e202416582c10f62209c558c66f01a90c0667e81c7038a2acc0d8886d101221bc3f98cf901be0c0426b82c1104e33fc34f86cb10e630a45584cff8b6a33fa67ec809006e340a559cab3130f21dc4c38808956734144378d01101200dc3548ab301b203543b381c50fe633f4683c99510e9094e18882d104a61aca682c809006e3412680c809006e34040e28d029a03202401b8d011a0b071c681c76701b22aca680c7f3101206c443785c70582209c67fc9ef156133f643986cb19f7135c3514cf98f6233de165880899eb11cc23880f1158d33ce35886b7049e2eaa678c1e116b133762cb8cdc99df001c01881051599282e2e88a0a99db022c0808362995b25cc42a44218b2a32b2204c41908421022675c3e90ab931b62058c6d0c1d0d761ae835f08e917962f2865a99d307345a34cdb870e336a62bc1c7040121e61ae835b18ae21e2672c5d1184d2fc60df8bf088a312cc253845119c927d621989f499a312cc6684ce785320a6c4124acf95aa17644724a77959e29dc2ec88ec8a0f05fc2834999933217bc2b545b18b62099c3114bd5897e175434a48ff897e2f5233ec67d11fd33963be8560841b0a8c10689e287fb077c0d7403587fa00d25b3c2150ead12b62568b66815b02b44de4ce180a2232a4e1c7ff042a270c3ab49db8d0a047c27f89db05a5131e4f58a9f17c20fb426345c18baa17043a24cdb8bca15aa669c5510af501160288832807f011401f83aa933701942cd899a994f1e041c683fb048925b62cc896c870703841c14c95871203842364c358c0615ea616c03b06c52fa62f48c3497cb038400b4ba380a220525cfc0db01c61daa5cdc045008615fa5b2c5cf0ab92d7e46e80ff0f8d222642286851689068e1ad83610ac22222001c1a300050c161b985c5060926862c689a0818f10fc5af4027818e009a58bc5bb173507262c981c8884f2d94213440988122c5a013c371004d1df61b0877c97371a1c6164b59801e2f920e4c48503912bc61788cd2958f01145784aad89162e8a4e1c2ef138529e62c68aac90cf135c43348138896204a50ac5e317d11e061fe878092b72c1435249358b1a15b2494c1a713c524062f985df149d21362f58bea8e03004c0058a788c5f136c50a445986b60d842ae43438b961fd2028c2cd0159009e03581bd00a2009a184c59b12a20c240f282008203040409580bc8613166c4a88ac701210c163178458815b240433980ac84eb017c08d40ad85921dd466f830519b6207433a804d015a203c246806512b6207c30186d50cba1a142be81d506861fb413a83090c6a206c20a859907850d0e6538343125a0cbc426430984ea2e6a056c675193a10fc164881d10161dcc1828cdb08960e8c1c98a7f176624a440f83090d661824056882116b2206c1b68a4908a60fb464a40ad859220741828675193a0e4c49486b30c120c245d9881f151a29fc28185011022202c3b982b1126a02b425f8c9506da206c2cb870096b31b2c2cb8b9e925319745ac8928992b025c344470186ce0da42b8872f19c2071c3808c95015603ca5acc6ab0af5256e2cd895a950f19e436a49b786ba0d842bd4913887e2f4a47fc4ad0d210c1618388ff19be0b241824343857e03dc653892d1226072c64a4305860a329c181867519ca19cc15f80fb01ee03ac64e8ae50686336c40e89b716b22a1c4074b5994fe0e4c35789e4936f03ac2258cdb017e042c08489b703fe254440f860313ce291431a84f5094a2d62672c3030cea32745728cdb03aa07840f481e5009a2134164881d19c6203a426c48d00ca2fe408d8119012202dc218884d1929338e53f83930d5e1602670c1cb039e0b243f68995103526de01b80e9192a06ac4db4c8b9836207a489c2bf01f603dc653892d1226322c64a4cdf85921eaa1c5c2cd0f8d00d601a838a99b71aa41a08cda99bb179c32d4cdb859a035466b87aa99b319d43de4cd781aa1d261648ab2884f1ba454e8749084d335612a857c945f2d5c5178b50829b01a40a64cd38bc2086c1214cd186e6116a37dc3e90df5333e26187e09767180c5d94ccd8a9619a253ec5dd14f932de65b87de999720f441a8c45105933266628826998332cc6608cc585822022660c2c31965259640f85c7083a259206accc110120b0c06a4b75818a2dd2204c40b08121ada660c2c101a932ae0e78caa9977072c0e28784996b17d435240d581aa32ce4028caf8592209a655c1c70f09325e06c8cba984313ec0a84b23912a19e4591413f85be04fc1724c07899e0e1a111c60304452c5e4d28bab0d6529c60628a7095870bec561413f830a04fa55bc0fd08f52a2e2ec880c938704bc62f80129247248c01d83c090cf133c58b4781806a0e32206c40d072d1bee1f68562861702646034177984200ec23440d582ee0c2c41140ad887e0e4c23a847108aa114c0bf80ad00462f0406a86fb0e010c2e0bb874e844715f432e8b1282ef05dc3f4419990ce11ca0bbc199044619cc43a88710cf21e040bb8675009a21ac27d8cb314fe03dc07d886316da21a41858cc0844719cc0cc82230592)))) (q (q (ReplayFast.packedGroup 6 0x241640e823111e6052404088eb120a23d42368ba706ce244440e89810ac606ec3ff82f70d4a17842fa8ad2930316d42e386a505ee1ffa482c23111e6170c34ac4bd0d2900961bd8023004a0aba0a4c81d12220524466823111e6207404082cb05821f0c41d8675009a1494453841d120a013c5e683ac920b1e6c08880fb01ee17ec44d8cd30ead226e0e389828a4b122c619419b85ee2cb20a4c081089604a43f282310a3e20743cd82cb05920b043e18871107619d40a4806500be123c462811501f617ec1a7835705f226020a4c6750f36044408d80fb091e17ec2cc8aa68253052440e4081903a04a446680810fca05262078a648103052447b8129119a020405f819b11b210fc52688f51a360a1c361872088af2074160896110760db445382cb152e1f0a0a4c14909f6066c46c440d97e22c420cdca19103905262068129103a147c3548cd7119a02fc11888f3161e020445c888d0f322cf422b852503361f0c0a481970fc9052617a814910ae1a1435a8303112514964d286b119e6292c292863488af08c44798129119a2074206851f0d52335c05f8b0f010222e444687990a5214ac25a842311ea241417b8a60881b04a440e88cd01022c3427f8857081a1f940a48d3e881b12dc69240818252233411888f3017e22e444687ff081a2c3c22b88571a3629c447a86c305da23dc530889b010213fc59e89bb0e5e1a0459049bb903a1ccc1cb8b1914c902063cc888d1172207411888f3161e020448284fb14c9241659e8904810302044dd4905934a33cc319489b846223cc20e8a7111ea0bb440e863704e20d3c18e85a288af04a446680bf103a08c44798b0f081a1ffc45c888d0f320a6c44d82c9055e241443882c1036223d441d86c311ee1a1458f8b0d16ce198c22a8457096e0d9c3f2857305f234f42da834f04e22bca5b3c81d053619a421f8d3894e308c45b388f2881b1ffc09488cd046223cc40e840d10ae244453888f516cf12d45444a7185da1a8a532c8d914330b0433a883a881b04a4466823111e602fc40e88b9111a1e6414d82c9058221c441d889b081a241447a869f0d4616d42ee82f915a61f9424a84b7055e292c53881b303721b8468f825302f61b944ddc27715e5103605f8129119a103447a890596da2f2447b866d11b1226e40e829b143223aa206c81d017e0a6c15781bb11d617bc34f428d86b20d4c14683208293035c06e8b668253207444d8857053608c4479840d0f86037c06c80e10fca1d5c16482c110e220ec33a81e111b204a40e381af041225b44538d1f083a1a1427d8c211a6205242954129903a02fc47582af036206ec3ff8287139204a4100489b903a34fc07080d90eae08c428f879b1a3220ec396c66f01aa0c744ba80fb0bf61cb239ec35306b20a5c190472185f20d62118c81d0462168e160883a846308c42d0c7c3081b0b2c40e427b886602242cd8659180627d2118cca910e208c419488f7063a215c342881d05361e6c4628093060618ac45c879905a2094c0bd89bb0d6508c633788f704621e6c65488710cde23dc14985a30aae01942cd8207135225bc1a783570d9a23d413d829f01222fe4245840c84f708ec01981d28463168c453889b0fca32a443882b1052618ac45c888d0f3219d446c84fb187208c442b827b0cf223d436682ed180909ee27d8c39136a2dfc63786dd032205f4295890507ca33f439e83a513d108c640e85a3195221c431588b90f320a6c5328685161a094c47a8b7f0dd2020c3668a690ec21c843ff860d04f606ec2d0820f0461226e65488710526168c69b874310ae23dc342889b1a7b0c0c4da8d3891370d3c17c82f511ea26543ff45a3995221c440e88eb0526165c68c883b18ae226c16587c3154e019402c875701ee035c2d18114954f315c10381cf154e1d5a69bc2eb15cd226e654887111d6165c68c883b0526315c69b88f5103a34f442b831d05961f0c6a08207039e1d5c3a1889b081a23da6a0c05900be1d5c33780f711ee2c545b687d5119934fe16587c29a7b1f94654887111d634dc53288f49a77036408a4d398cea236269bc81d0f360b04165883b0f860a4c2cb8d3518ae1d5c60bc059182d315e0f08c569a6b1b3414985e30b2e194c07b89710e860d5c1ed88c507a62b344fa80d9198d34ce24084669a630a6c16b4d2f8d7e1a7a4a5c685129534b633f8bcb0ffd34ae26186929a53132c5694d278cfe19e442b832311ed34960c88528947f12dc51f4d238b6a34861b385629a3f19bc47b49db8626276a68dcca910e1270e09989c296ef0bbc0b54911859221c23dacb090712282400545a38f360a4c2d18d1b0cea1ed42478b770da2175c1ab8325118a0f6c48847b585261e6c50387b500be043c08688c5162a25d41ab834f057e1d5c36681ef113604042b68d1d8bce0bfa3dac9a9040a1d5c15e89cc8b470a4c3da85a29a3720ec68cc2c11039345e36686a0881b2db446640ed88e611c4076840c9a2b01942c9820297ab2f845ea867d0e7d16ae342820f0b5528ce2508a329a270a6c34286689a2312f45444b658576045248fc68505a6278c08f8121123d22f63348c3f088e111445e8af516c9343e09981689a1b25b42cc8c33140e071c1b24d0b9892342656087aa9a0b19bc3c24d03858a209a617c3df002a002c009836308c92da642182f30fa1) (q (ReplayFast.packedGroup 6 0xb0412f883b0a8e03fc07d866f0a390aa604088e3036632a44388231129e097e04088e3195221c411886cf0366168440e879b0582045408d883b01f6029446285fb06ad052604088e3046206cc26b84670102238c654887104621b3c26b81490ffe207405f825f05561a8c47582ed03760cd442b425f846206cc04088e309ae119404088e3195221c468c883b0b4206cc11884d7126e03843ab894f0d9e0fc412f838d16ae10ec0538c5684bf02044718ca910e21b3c1f88565071908c611888f30102238c65488710da2097c0d98a03086a0a4c1e4425f8102238c12f88cd099208c4479881d0366168c65488710102238c368829306ae1e6c33783270cea231428e873a8463097c46681b30102238c2d08ca910e2207431582a904620b0441d8675009a0d1405f80d901c21d5c1f4835712ea0f34084853b025226a444d83bd0b390fa60f08ca910e2168440e879b063a231442b805f03fe06c419a43cd8b42097c46680e101b21d5c0f088f5036625d4084846503fe226c1b381b1138a23aa1a2c8f50102238c6548871055208c440e82c11076219447b867904be23340d98bd10d210aa665488710b4206cc043825f119a1e6c68c883b118a2fe407d8059022a25d406c875684bf23d46548871103a097c42b82a911e60d143ff88970b450d1604088e3195221c40d9881d02b20d1411883cd183623da1e6c6c90a26150a1a2cca9103a1e6c07387ff0b9602044718ca910e21a3c4f58d270df223da154c25f10ae32a440e81590366020447188710f36280c368843506420aa41ab425f995220740ac81b30102238c438825f068a280c3688435079332a4438881d0f360d5c46285a2868b32a440e879b01ce1ffc0ba88f284bf19fc12f87ff05522f2c47942a999520a4c438425f903a32a4438879b18d508c665488710f3617ea0d9c5a10102238c24488cd090623646548871103a1e6c0d988f5068a08c4154829b12620f2442b87e511e61b4412f4345903a32a4438808111c6168424488cd0f3606cc47a8c6b0ffe0b0441d81bb11d60f2447986d105260d144d58aa906ad0f2640e8ca910e2020447185a1091223343cd81b311ea31ac3ff82c11076172c4f58d1e8463207465488710102238c2d08489119a1e6c0d988f518d61ffc160883b055e03443f28a0b11d60d1447985cb13d608c447b86c913550d1604088e30b4232a4438879b0da20a4c2cb835718fe2a9a0d9c08111c6168440e82c1107612244668ca910e21e6c367830510ae0a6c5aa87e501a20abc04088e3103a0b0441d879b195221c464387ff037623ac40e808111c61684160883b0f3632a44388c870ffe06cc0d88489119a1b3c5aa87e501a20c1442b848311b210fc24688a712c60dbc1a283570bf603ec68f82bf1a2607d44924345903a0a6c6548871117222343cd879906060ca446288f70126247a182c2ed06b20d4c14883208557020447184d70b421224481423185d60bd4696885682eb19fc5e541498102238c367808111c60bdc04a862f1a521a8a040c81d1a7e20742d1881d059221c411888f30f3605244538065152e013446c866f11ee13ec04080eb057a03dc07d89e70bf623340ff8525155a06c4475875716b21ffc2e38a3108e502060a488a7152e23640328081094a044408c80bf08be29144664149846223cc04084a5083a149c33788f709f634e2094c45d08c6046a076c31d05bd025617b8c5881032074118814902521f94475851f01021a2c68d82c1107602543ff81bb1415025617a828712ed020615588cd103a04a43f288f5010223dc4d8891081030aac4668175029204a43f288eb010203b45e6809481db04a43f2814911d608c447985b50b8e303c3ff4095846223cc40e88b9111a1e642b18b710aba06ec0df81b70cba198c3ff80ed083a0eb431b8631012a094454e8baf0d6a2c9c1a2871e81db0bec354851f111a1e644538a5f11b213ec4da80ed06061f0c44980d482eb0aac466881d046223cc0a481290fca23ac04088b90f320f8420d85c50c6e18c4128817509721bec1f488f503761ffc17d893f0bc22b4c6878ba710ae0b2443889b111ee2c3438f809506160eb427d88a708fe23620bac14911d608c447985c5083618dc318825107920aac46681290fca020445c87990a4e14b40ba80990dd21d8430884fb0d56236437e868d11ea2704235847f06ce0e9c45342ab846223cc0a488eb05560f342598304879b20740a488eb046223cc4c188f5120a0aac1e681b7037e2c3c45c888d0f32115c36f8b75170d115e09487e511ea207428f86a919ae0be40d8814911d606ec3ff8287142602041b68559114e26ec2f08ad31a1e215c68982cb087e1f0c22b88d8937704a43f2881d0a3e1aa466b89af85f21a9222bc065090a046a1e6c23111e62c3c45c888d12c22c741b68733072e115c58c88d88557207411888f3029223ac4c188f502521f94482851f0d52335c17c808111721e6406280d302d205b408e8b290556113c228845306e61df4530855e85570474475881d03760aac3ff807700f2224c4e18303079a215a4c1c4b514b1241647b81290fca26bc68d4129920a04a4466440d8dca10344a34905903a34fc40e823111e6020469988d9117222343cc89050916229c160883b1a3e260620e8bfd184213ec25d852b187206444d28cf30c69) (ReplayFast.packedGroup 6 0x18ac16088370f371194235848b01b2038406f810b086e01fc3c68975035a1a3a3cccb39159e1a7a3cbc48b1a191e4643683b908ca11ac245810b01b2043c07083cf0f2e1e444b482c10bf620dc19389748f2f17bc0e385728f23049c31743b98d9a29aa0a0c2c911ce089c3ca886d0282219c17b86a5165a17d456a83b9039607143c6893701b2122c61e43b992f20bdc35285f50b6a2cb414380470f22282423280d901c20ee43c6479191c20d9c51581e90b4207fc02c838c877307840ff82010772049c1e6414190da0bdc0a0821b01da25e20a0c5e1181e0bdc35283dd008e0a1c429829b05820b2c41b87bf11261a3c193805f028233c40948ce90f22092410381ff00e207a415b878d022e049a3c8c1b103960abc3c680bf15d1011e17b80468e3b122c4814227844e17e6164886c85c30c8417042278596089a2d8c2ed0f05089e3c888c911ce1efc11388e50b6217ec1608837079a0c9c07d82bf0cde17e447445b192f21c74429822711ca0d5c181832911d22bec317422791920a4c54282c1106e0d5c149873b05ee1a3c02f808b04f6228c2d8859711c2152c1b682268b630a4c347805f0116081c10289a9056e2b3401b89690b621e3238ec2ed06b11266347835685b30a6c06980d1018a1c7424c82d88f231e443cac2cb0f7d1e464bc82c910da239c4ab8b390c5e232433a88d5087e1bf445180650bf21e1c102859911c2152c6148d130ffa1e2644b88528f0f0d2c2fd877d81f60afa2fcc67511aa1bf445180650c06239c0ea83cb0afa238432e85990daa0c0c39680bf01a204443f080fb05f217e2396c665055e06c449246fd8c060e4c5e286108c5f0b041e688368c530d3c170812d0bf5189e0f485a087fb03ec048422785ee32342b0421d96ea034c3be4215843a0ff20d6c2911535060e0c18858827f004410b8215027d060e43982270cd60c740c18017103e0b2c3e280f701b21f545668b1483070c743ae80ed035a0afc0c185f98bf60d3a1c4c85910e6089c1c485f90a3e207c313801705820b2c41e872d0f89189e0088629103e1d743134629802e1bf405c862e871316bc1c445f991ca2ce467d4227844e21cc1c4c0ed0cd5089e43985af071217dc335831d103e089c31487b5112e17e2314c0e10c45089e2d780090bea089c12d834e8bef13842678b4e871321cc33585af07120c74314878687130e241fd85f68f0f11ac07086708cd719ac41e4005800a2daa3c1c00513551de60028b54860b0014182428d800a0a32396c0050e591cf6002873c8b6300142d84775800a30b23b8c00518d50c2600283088ec300146344757800a262a3aac00512a11cee002893a8e6f001449946fd800a20aa37dc005124d0d8e002836287b300141ec46f9800a25fa355c005121109fe002827e879f00141e740e7800a039a347c00511890cce00283328cef00144604673800a22da190c0050641024600280908ce3188c40f466b8582207a2fdc0050bf518be4458b4e8c530ffc5628b4e8c4f0b0441e462385961f12310c1e30555186e41387cd005220f230cc4ff164e14a2118c00506820b343b586a901aa0f3c1ec89090462147c2448867185d184e2cd843317c518461c98603171203ac4258bb28aef130c0688a5284f715dc13d45b18aee34d22d2c57715f1028e2bb80a28b4715dc2d84081926a02022d0cd15010116762bb8b008b2726840404591945e02022c7c577196d163663e80808b1729e404041c9839202022c4c5771741161e5e780808b0b2d44040437f86fe02022b7c56f0101160e50080808acb283404041e783ce02022acc5850101078e0f1808089db186c04044c78c2602020f4c1e90101115e335808087ef19c404043e98b2202021efc58d01010f6e2c98080879b19cc04043c98b1602021cfc58f01010d162bb8628867715dc31141eb8aee07aa155c58701010aa62bb862084bf186404041dd8b0602020d9c5770c4d01362bb804c829315dc1ed41278aee1672046c577073d022e4858080810b1624040404b8aee19da024c2930cad00361498a54800b0034002403d87ee10ea007c3970e6e0772006c2c10ee900163bc808d010a0b3c337808b000a0cec5724005810a1de433787a50d0a19d43c886730102012c3c18789009200f40a280050f420afc1818a730d6626d4280800d05ea1a3c54f87710eea0fb4263829b087e049c3348579151900363bc86730102021433787a50d0a012402582bf06061b543cf86750f2226d43ca829315bd001601e80850ef219bc3d286850cea1e440078005001a0be40d986cf0d9a1e343cf84fb029106ce04287790cde1e9434286750f22003c002800d0d421a8c48684df09a61e341ef84fb0bb205243cf403d800a00340078755007a1dd2023c6cd12cd00f604287790092012c15f83030cde1e94342829b05a6048c09089e30ce6020433a87910daa1e7c02387830f1200f4149820503fe165c2cd81b10f2e1e1c1578973186e27bc066836b034e169448d40858ef2022c042808d1506003c002800d03660c746588766846301443b741b395ca1de20a4cb130ce61e6a040c25f029202044718ca910e208c436781b30b4220743cd82c1107626ac5aa82a90bf60d1c27642a986ae231402f8119016e0adc5bc80e884bf08c404088e30552132c65488710d9e06cc2d0881d022a))) (q (q (ReplayFast.packedGroup 6 0x2cc2e047bf8166246a3d0c0b317551b7605986dc833b02cc0ce40c78166031a38fc0b30e3d1e6e0598c188f2b02cc57a479381662eb23c6c0b316811e260598af28ee302cc5a447478166251a3a2c0b311051b6e05986da8dc702cc371472f81661cba39fc0b30e891ba605986e88deb02cc37a40838166020a379c0b30de51c16059873e8dcb02cc37241d78166075a0a7c0b3029d1bc61608afe8db31f3406888328daf25ec40a423193f2004c00a800b046103960a280e48da70b2c3db46d188620ef2139c60504e618d2367c4b503851b2e28986bc8d9310d433b46c587922772360c4d70a7e10bc2f188b08d7f10bc32d40b381662042333c4d70d451926246854884a71a14129417b8d0a05ea274c3410ee1010e02184e88c5f0f4466d40d58b3603522fcc59715ad0e0e245838286ef1b341bb451f8a3e1b4a2eac51f0dad123e28f848e8923147c24844ef8a3e13ba275c51f09d5151e28f86d88873147c21c443d8a3e10f221bc51f086d146628f85188a2f147c28b40058a8e00122a0c541000915162a280048a87150c002453f8a7e00122a4c549000914262848004899b133400244cb89960012264c4c9000911f623e80048907120c002448d891a001229dc53b000914d629a80048a6f14dc0024435886a001229ec53d000910c62188004885f10bc00245318a620012288c5110009144e28980048a1b1434002450b8a160012287c50f000914ce2998004885710ac00244d589aa001226ec4dd0009136e26d80048b431b1400244d989b2001226fc4df000914be29780048ab71b4400244898912001226bc4d70009121e3658004884b1b04002440b8d920012203c6cf00090f8e243800486ff131c50243778d7e1b2c66b42a78bde0dfa144c2ed044f1b3463341a7839a0202059c0b305820f34417414b85da1a920a1c48b044d02ce05988c3058219bc41740b38166197459240d5852629b2059c407081615ea002c3e3103225e455880050fc202cc0d380d5029608b45bd8d37069e050c347878d03c2192206ac0f701ae2b343378091162a0c9406a41a782960014059822d0cde03545bd89ac829702cc40c82870bf10506144827d0121001621283e30166050434587e9050e001447081cd0296069c0ff820100be165c34786d306ad069e0a0814b11d210941f180b30fd2001447081cd112e0d040a281e910321dc4464896d0cea207447285e706ed052e3378424800b001445184250166050445988850f2619bc474867910321a444f58bd90ef6131439f83cd0a9619d41538c3f11aa156c14e8a43055e22f40a581a71a621e22153c425028222cc00288a310321dec33c87930a9625cc33a82a7036e22f446a400581660a1c1a0842507c6050403285a111ca166c1d089a91032072c3c68005046623222d0c42502822f7c4e84425906e0b0440c43e38f7e0b2c40c4143800e037403b814284d709ac0f543a18b362fd21bbc28b0eda165c548805f157608041d082459422091216bc3e306ee1d1c212427f8cba157a059c0b31031045e0f185a0816b166450740b38ffa050454288e90166265447040b38ffa0b0441b8795150a23a406a862f028202cc05a8327057e07a44ba8065152e013408b811111aa14943f080bf1262232205ac7fd05821e5454280b30b3220dc06a80b504fd045e3ec8110816b1ff41608795150a02cc41b88e901aa18bc0a0801100ca25c454b8117012223544648acd087e02fc3ec8ccf08a902ce2ab883711d2035405a82d701660f3216bc837114618bc0a08679020e22cc4428793064e19d41e688d514fe1a4427a85d5031e130c09587e0816b155c41b88e901aa0f3405983270c5e05044f585cb11ca25d42cb8293182e1e32059c83711d2035433a88a3106e050433c8107116622143c988d5103a0e4c3488a7f11ca1404281867313d6170438285d5151a130c5e080f30fc202d40598d37055e214c11782d68bab14045f089eb0baa1cfc39885c10e0a1bc428183930cce03cc000837b191d199e1c989e508ea182c333879b0d1118be0a088b3110a1e4c07580f701f603fc46a83cd132a238431788a3072629fc28089e508ea2a34304860b13d6199c2ea873f0d121cc43cdc025012d18be2cc827f8bf6315c5a9878c846f0fe41f983c4844f0e04032896d038e073c4c986f8825b09fc37d8237025a2dda0a0c81911ce089c164886d02821ff431783d1099e0b0416588370f7e1e8447081bb0fca18ac2e38d210f351f963fe81bb099e2ce434f85b513de0f323d0c86d0f42239459c8b568f430f3433a804d0a4a20744e8462f8f2a050416488e70c5e089a3c8c4c70b6511e623c81188c5f1ff43c8862f070e23840dd897906ce1e664b983cc8c5f18bc3c887fd12f20d9c43686750f321f943ff895716721e8440ec8d50dfa228a3ffc7ff08ba118c33a804d11aa1494451866f16ca23a449786fd11c91ffe1b388e1037625ca3f2c6970d3a1e0a3ccc67507a621b43cc87e50b6a177451588e08fcb235434f89570dfa228c3d0cc290fc91e4643687a10f211f964aa88e08f431e844bc47c38bba25523dac3e90d9a0a4c2ec84c70ca51e863d0845f0f6a1e7c53d85fa8f6b117c34782bb15991e96106891e8f4311a406c80e10f1a1e8434782bb18f51e864ba80fb0bf61e7e1a7869b06ad1e4643687910f32) (ReplayFast.packedGroup 6 0xd341e6888b0456123c1f5c8e7080e2422115c66f069225d433a83cd091208ac070824581b2242a115c48906920afc0ea866f12ea25c433a834d079a0444566804f00b2242c115879f0d9a11ac1b38245071b22a445283cb115909161d683a9083a0faa115c0910faa040417f824508d60e3465383d304550916080809109de299c1e9824491170d24337897512e2118433a834d079a1a6448488e70c86123c103805900be043c048888b071a11ac277890b8ec61cac65e874a89df040405e813709dd11861a4834d079a11841008c57040e305c0f2805f021a043c048893d0ada15c434c836319da24243ea8d1c88c30d2433a83cd0b2e244448582bf121215cc0fb840702221184247490b869a242a48fc0eb16be22ac48dc3931486198c23a49118b2e0d241a683cd0d322424485c10d057a07fa484c6750cde0afc28f81d50912234c468889f119e231c33c8ce30da9241648288f88387130c0e1490591fa22ac37e88dc91ef23dc3f1490391ce123409348f7952e123420788d691e7206c19a885491d71acc13f868517f5216e42d85c30abd216e47e8b5f11a2208442d87cf8d0a10fc14d8668879f1d341ec83cf03a61d2c5ef82f716b91e860ff805f09311e262368c09014a046a1f5c39311b50f9e1f583e7074d149633a85250ebf01341e642fd845a0bf238ec4310a911ab6691869e8c4303645f245a78a8a150c21784928af30f8c217854887a30f442158545031a1472293c48909ae24da1f2c48d14dd0f5613a832087930a141f481e704010d5604d819d0a5104b6096839716fe1ccc340872e825b1ab4334857902590c2e160804a860f1ebc3d38cff173d04b62d3839701e31cd4382404b809603c418a8317061e0c1c18186a910161dcc4108807101219e41e4880f07aa147c40f8c21094a12f425484b90f960bac5bf89a506160d543c4812d0b961fb21eac04b104203c41838809061e201c1818293069e0bac4b587ca8793012c410867901e20c1c404830f100e0c0c5b688150792206c16287ab00ca074440f82930b362fd41a788f505d200dc4b443c98aae0e8c02588210cf2112c1f283c907aa277425285b50d190f96237804d058a1e5a1eac71d032f0b143d5418387be281c31083d88297207c5a68d16809703c41838cc501e20c0c183830f0096052c18a831703060b04403418389f6327c2378ca505da0a240cb85270136020c3af83d5119e060c35285f70b3e18345bf865f0f42105c67a43d5813610fc2298ad919e9065e14482ed094a18a43f384b7119e060c352414b858a012c0788315062e0c3c18384fb0d5218ac1f2830b0136108c252852b0c6e065c2da814b1086151c1ea87d0829716d40a585b5135e1f3a05ac1cf0169026e04d852887cb13ec64f846f194a23ac5638cf509ee2e5430089a5080a0f9429384bb033923ae27d8c9f08de32943f0819d175d15e627d86630af211c2025c6a9056211bc02545798cba15e45bf4721908621643e782930d9a1c821fdc3fb101103c616089b50cf203c44104797902a1eac4078525103503c607882c10586202460889f1100e0fee144881e84d70a4c06a86cd0ca601944d4826a81e30b0407882c105860fec56488211012202c27d83a3136a1a143418681100e0a2440f8b19072e1ccc59e872e87f70b0c16082c5102a1eac40483fb0f2e03c640782c3058220241628773101613ec6088ac9136a1adc40388210cbe0bb41448473103e03c4610841d0fc22ebc30384a5033a1a9418589848f2f0f6c032848b023603843b281e31392080c06a87970fda06c440f881b0b8e09fc4da43fb85860b044048ac910420fec17688ea87f70b045648821058a1eac06c82c3101223d440788f708d623cc1fd86a491ef129427084cf1842004c3da881e91eb0194245811a91e70364003846708d6122c1c6859312b604ec475cc11100d23a63668b568137026c29348e78ab60d5a185c4fb061521361bb884c91cb101c3c148e38ab61e0a384c6e30e111d4e371875291c3191434f48d98ab6253246ac2ab07ee0e72170c2e1026a0242466c597198d23262178648918b019445648c38582208a40cc55b1031230633a88de84bb09740f5462d8726152c1b68913151a30dc2bd8a49012e0e9c0bf825713d218b463648bd8b3610bc1e246e783ce269a257c36d0aba31d42b18b710cc6153c01080c308a61b9c25784c10e7d22e6229845b0882110c067844f036a1efa45bc0d11791040607b80d7159a040404848b381ba035c3a548a781a2116a451c4d70d3d226e30189e5176627fc2c0488d8eaa195a442c0fb0221220e33c869114c6129421a8b5b0a8921c619082de8d9719cc1a386ca90db0f3441948678a220012432c29504f5187e2cd82930c3d0e9626d869e86e306f41b88560833f152c04985c713de157431b81b1037a0b5c1d283a315de049c0ea8aaa829f067c0a748578242048c3df4853865a17ea425c18b0a8520f616680ac907717a4545483785962052417c59b0ca520ae21783c2903b10d40024819886a126235fc59b0d7d0a36174828c90231d6c30647ff8b9a1cba3fec4cb09b608c23f4c4c91205027e04f81fe8fcb1cc438242198432178412147a585820f3441340b381661e9210ec0b304391f860598980881b02cc20647d981662f522dbc0b30b6d114605984508b83)) (q (ReplayFast.packedGroup 6 0x53e32781d5079a188423b8111186e181402087830cde0464115827b09120e341a38207029e14e43f1414f8d0a0f3432781d50c4211dc08c80410cde0444115827b09120e3433e80bf186e1814347809306060d040838a430cca0d842a985510f0e278c1698123023e094c3ce86f50de6224438d870d0982053c108478788ee01043c183cd0cde193c3108111023208ac13d8489071a0d1c103868f060611bc40c859711062a6c47780310e6e1d4603f83d188020f4234cc81f0b2e206a33ec60508ee01043c183cd0cde193c3108111023208ac13d8489071a0d1c10381d5113e233c2cb8c371195181623b8041079a19bc327862102220464115827b09120e3418181d50c0a126446946058c4208ac13d847700820f34337864f02220464244838d0d1e024c18e8303017e07840ea8499115a22cc42e87eb072610fc48d8bd30bfe160424d8b3b02fe18143d144998c061b541d0c65d0af90e360ea8357052607d41d08499071a229437e88f08b831fe46148814871b30dc1c64499915230dc47644778c9e010402f81f3093109ee032848d023108ae1e686210c9e078402087830cde11dc2e0806502320444245827b06ae0a4c47d88cf16da163c115427b86061a3c18e834704f623ec57e88588b8311bc31085c10cfa1a3c02f848f023119f6310864f00821ca41ab8b1503e6123c5fc45c18b82193a310c64f03ca0104310464f80821e0c3d085fb068e1df22e0c0410cde0f340f281e10cfa170402c81110c4303ec15b87290121170623784770b8219bc02083cd197a242c45480f705262b3424c45c18cde01041e688fb05261e841ab81e10d1e0adc02f8acd0ea204622c7c2f91925141e65c874a88ef19bc02083cd0a0e1e841ab81d503c21a3c15b805f159a11dc08c450780821e0c33783cd0bf60d1c07d8975057e07540f98bf9022211de111848b0cf9088e10988b311a6141c411421389f6088a0e1c35717f217ea020c67503860104037c66f11bd010603782130386010415e866f118a0462020c1c3079a01bc10981e5042a07840ea83a312360104075866f0232056c0fb874b01b2234c49e862d11e1070e10982bd03861aa41e6806f0426079410a81e103aa04640ad806500be07dc0f9868f08ee1cac06c80d7101e227c49e87d7071a103c473447784260794037811903e6017c347834f00ca070c35483cd042a07840808cbd0ab601c437e8621119d070e0e1806f04260ff415e811887fb019454c41c38d520f34037821303ca08540f081d50746070c08c815b03ee19d43b189d701b21f7c49e88c707362374366834c83870f341d1806f0426079410a80bf03c2075408380f701f603fc15b81090bf602443b189d7069e081c070803900621f7c46380570c9e049c0e1891f0d3215ca10ac27507fa0452109c06f079a041c1588787040219d40ff804f00ca016402f866f0d1e0afc07580f701f60424048858f08ee17043b18215035e214410987fb132a235c2cb817511b5170615883cd0cea1e1c10081ff00ca016402f866f0d1e0afc07580f7069e042407d8091020e01bc027858f08ee17043958215035e212410987f5132a05d44a045c18cf21a2c1e68cbd0d22156c25280710dfa119c46744778496237c44c88ad0e960e4c0d08215035e2174109867f10062dbc348847703b6243c24b87190b81163e1a0858f11be22b447e8407166610745de458f81d60d3c1a18b5f102e0be436684070f3e1a642c7812708ce15cc4638367113712dc4534343868622ac36684071152222e27d81988687040465e855b1209040665e840680df0f3403783430906102c2ad848d0912101c29e8101069e0c0c347831d00be2a6c0ff81e1056e044405f8031120a1f54445834b113e233c37e88d2911722cc06b86790daa005a1a5c93106961fac5d987e68fab236c46f8afb10a10d2e4988ca082030d0c2038489091a156c2058483079a17ec3c3834b01f607540fa81f30222242405f81010743310c49e4101879a24141c6834d1262288c08088f086870f341a183a10bf61e1c07d866f0cea07840f981110ea3123c33ec0e104890e86037834f0d1e017c15c81fe848b19d4122434386860a4c1d04343879a2a5c026848b00ca19f413885fb0f0e03ec33781d503c207d408880bf0686236c46f88c713ae180c3ef8c89096e286a1a1c0fb079a0d0428f8461068613ec56d80d70446005a33ec48b152e019403783cd06820d3c5fa81ff06061a3c194831d056e16640ea81e1159a147c1a68461068627c457e81450e41118659788d31166141a1a6c8db08c2237a037c3cd069a19d40378065091612345fa83a10b3207fc0ea866f0682147c17c84ef165e237c4698507881e1faa277c34311b611861e588d6868713ec11188cf04571f9c207881e80df0d2433a834d079a01bc225848f0816239c2038071115222b445588a10cf21a4444d84c3194227ac17a834280e319d41e6890500e227ac54f84c30202236c2e58c2282030f341c986fd151a1f9c075897112ea2b6c080801680e319f446f88fb1132244c1c988ff0b721cbc54687510a0d01be1a48675069a0f340838461045603dc07d810d03fe081c0ea81e503c2240c09380910e861b343278a9b121601bc038891f09de1f5445288ad132a1fd23eacc37197a23c2277cc1511bd08ae23083490cea) (ReplayFast.packedGroup 6 0x1cda0f6c763079a0afc1818329063a1d2c4238afd15f6057400b41a98eca01bc00c83cd008206c40e780370396205c40d81110fda03ac07d8aa30bf6203c102859b1896207a037c2bd00dd00ce019805680df0ae403740c18d3e136c265801280e30cd442e406f8cde010408881ed069e0d5c0f081d500320f3433a80c100de205c0d4827b11ce101c038880e8353208c2258b6d04462084366881e818319d402081ed069e0d5c0f081d508960f3406082110fbe06a411186cd0fcd084605f858f1792275a0d4c64b0fd5030602081ed06ae0d3c01b81e104f6239c20380710e56035c3eb406f808204440f6834f06ae02fc00c81b100de09ec473840700e222ac2618c0c80df06c401dc4b71819006600c81a900de00ec3b780f7102a044408c80bf01ae1f7410880c1057d084602081b1063a0cd442740c1808207b40ea866f079a19d41ab88c7018209ec1f540c191a6088c46786cd12d6234201dc01900de25bc02083cd039e00ec01b80330222085407d80ff0bf60244026820500ae0adc394853d091e184c060406f835201040378037022203ec2fd8ca2835301040d489a90bf607c6193877c80df07c4244806f04560f3433a876304220a4c00b866f0a0d084603781f1091208140ea822b079a19d43b1872b123603ac088866f048907c6037822b079a19d408c8bf901d617ec4d482050e561d8c0ea891a80df0f3433a804d0456122c3e98bf90df217ec4d44019879a01040fd8019152e166c2cc804d018201bc245823303e20ef420a811901d60844337831b06fa1d8c00b888b0e950df613a80bf008206c41e681c506fa0c0c18e83b3088a14ec2e38539100514ee02081b1103e0cd442c45398c0623aa222c8f111da2bec42a43b393de23c44ec88ec86fb1ca41a7851f0d36119218dc43d07e61192108c3cd152e013424583bd08621a3c0e1853b08c907c6119848b0b32166c54b804103e207ec1b3877507660df40d581c5042219bc24583cd008206c447a80bf01be01fc0d6868f03860d3c28f82ed06350e0e61487fa863725cc6568335103508461e6838d17f204a406f85490a8201fc205851d035a0f743478091055209ba037c3cd0082006454b859b0b3203040f888c7119e232c037804103620f344f785c70ff2225c0e2884f0ede19bc07b88d318a20afa037c3cd0082006454b859b0b32030413d80f70ede071403740c1809a00ec01b81cb00de122c1c1838d04ea0ef41f9843c80df233c2e088ca803301040f881fb079a084400c806f0182073c01b8033024e044433780ff11a6231c65e88e70d1e206454d40c1808207ec1e6876f038a071c33a87f91196049c463866f11a632f44ca88e70ab623443478779086a1d440d6406f879a03dc33a82bf0cde231c181831d11a6213c65e868502ba1b544674019842208ac00c80c100de05e6337874a80df0f3433a806f00820d0415881a1038a071c093862b0cde200c4788823088a0c6c0bc885c863701040fd831d06ad05e614d854b072630dc2bd825703b61c54393875b0c1e1a1c10782d11a6205e418d40c1803208ac1e68675042201040d886110f1e22043b18817034207140e387fb024e235c4ca854b11ba0a24366877910a21f7c14d86850a72094c4ed82af12e627bc61f80c106d616fc44386e118721b9229cc4890a711846354822b079a19d402081f103f60f44244838d17f2037c29c83d90a3a181430880168c0b239c2ad881d0d1d14e602081fb079a07140e3812711ce156c347843508ef2b2c2a443d1997a0f3200cc3cd0cea08440208037022219bc1c68019102e32f44114019879a03ac02081cf024e19bc31581cb0cea0f4446f88f110060064222cb3119ca23f200cc3cd0cde01040e788f10a960e4c0e58803113200cc00c81fb020e0d5c181868f063a024c02b885d082a0a6c22284770a721a1c10782d08a730e4c38286ef00aa0eaa23bc36b0ba61572222c44508e90f461e68041039e049c0e580190cea07ec0d88107197a1e3c46b87fb0a9626545af897313de0a24366836b0b7e214414d86851a260abc0588887146a1ad21c6c48902350846020889f04560e3439581cf04210e3602081c704230844407422b81ee2732108c3cd0cea228402081fb114a049c33788ad042204440bb80eb057612241a783570686265433c8a63125508460d880bf006e036439581c50fea26544558289066a21220aec68f052201040a78111006e238c2ad8819153608ec0ae8750829f01040f7805f0d1e0afa020c67504560f34108814f0c4211dc08880bf0c9e07840ea80410cde236c1c68603118e12641818357102e07d41a6872d0af90e3606c80e10ec508ae0a7866f11810846020864f05260ae41ab414f8c4211dc08881190c9e075402087830cde0f34115827b09120e341a382070c0a053c45688fb186e296a0a7c2110c0a0f34020866f0c9e188423b8111023208ac13d8489071a0c741e88859029e22a21e8c21108ee01043c183cd0cde193c3108111023208ac13d8489071a0d1c347830308de075440c8a9b006214e41e88c3700fe1f5c17b8883115514e623b80410f060f34337864f0c42044408c822b04f612241c68347040e165c10887870fc5084630280410f060f34337864f0c4211dc0888119045609ec244838d068e1a3c0f08adb02ba035c0d68819002d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb40598210834307a41ed81a08457156c35f4229880e199a111c6c70a8908463f982c90fd907c62bd857f04ae076a059c2cb016507b626788b0839f133c23240b3802e1ea2035c06b00d20a8405941c38d1e0d24432409f839a027c0d9c2f70a3506ae286854483430c9c34785fb14e9067e2cd80a6829f142c2658544821b02445c186d101ff04641c88bbe80e3017c054811b08ee057c2a4402d805a041c05689c6805b00b440d8071091203fc07080d90eca04340a780fb19e21fb40d083cd0a96067c0d5866f1046265441084d70a9211942438367103e171c2ae41ab886207b20cfc02d079a068408680ff01c203643b2814f01f633c43f681e10896206c038820504e20a540cf881e83430f34038802d1036043407f80e101b21d940a780fb19e21fb433788230122265441084d703c212242328367132e06c44b9414f821a01c42448118821b03fc07080d90eca0684016881b101602f4158804f00ca203c33783cd1046152c1c98a7f0a022bbc2bd83a90c1618241b581db0e321cfa07fc0ff00e212240168c8081ff01c41c6402d80e203fc0168815091227ea016c02d021a03fe2ab80ff01ee03ec0d5881f0d32053a0d5c9c7017a014440a8525101e057637e83cc81ff271c2ab80bd08de041c1e6804d01fe014437e879681ff271c2ab8071103e1a6400c87651746122469d40a780ca12344154071817a11bc03880f701f603fc0538525079a06ac2cb815c835702f423783cd029e057655289c6829f1d5400c8c170ec9029e03880fb029e02440ae80a70799057605e866f104613ec03880eb02b9053e05e866f104613ec40d807101f603ac0a7815d88e6197c5bf83cd197a180c661880e829f02f40a7806507a2203a0a7c1e5040608140d887550282207c3f68c4b0799029e02f881b017a03fc03880f708de01340a7880f186e075405382050fda0a544b2414f80be122c3e983c30eca078445740a781f603dc02f844d19e21d92016c0fb01ee03ac05e846f029e01942cc83cd134601343b281cf014e00b4101414f901e2a8c1e6407180e203fe33780c080e302f40ae897501fe1d9406c866f10462b34038814e81ff016407f41a98246047c3a341798cca1974169415d817a05e4197833702b905e605e83cd0cde030441181790662024402f8119091632f44074179817a0576411814f9606201a086c66f00b2030407fc0e10221030640a8051104502f633a80bc814f2d4c0538bee817b005c64e886a80e302f409a89b3012101be13e89f28083016455f4033802e24e2016c1e5012100660f081c7035e315c12d8755051603ec15f8331152208a200bc3cd002e01940a780eb01fe042402081f900be1a3c1ab8019038a071c0f781f1012219bc0868177006606ac13785fd036200b41fe8af711ad00b64f28393115a1fd401688a48067231c46588d30ff200b64ca83428033010400b814f0212043407f80f701d600b403283cd0eea1d8c3958393151a11a43b740178cea00640208033023203ac07b801700de01c401b8763117e05e2038c033023501be00b8033079a013403781f10bf6081400c844b008200240d581c70182166c038821504ea0c94337826f05520f4c1c7843d077901c603781f10bf60814060859b0082071c0e28019002e00cc08c80f701d6112c1e681b1154201c469b8303065211140858539117e236a060c041038e006400b8033023203ac1e681b10cde046c05f80c1151a22fc62640c191ae28944504017806601bc0f885fb040a01041e68017038e0304093866f0c0a239c2ad851d093a1a3c21a8548818301bc0f885fb008200cc08d811901ee00642258017154234dc0e381c5017e08140d883cd0b36057406088f3102e0e0c46d415d8236070c3c1868f02c21c72060c019087e01bc0f885fb040a166c020811b023203dc2258aa11a6e071c0e280bf079a06c40838407081623cc2a5810b10b6207c6898858802f0104019811b006e046407b83cd009a01bc0f885fb040a00640d887750d561d8c060874d15ee1cac2cd83bd002e10c43478357069e102c1e740c18032010401b80f701d601bc0f885fb040a0f342cc8aa30e5500ce03781f10bf6081400c83cd008206a401980f712e2044415f866f017e035c181831d02ba06cc108848d024e07342b382250b660304482834b0fa9030620380c08423057403781a9006603dc15f831d0606044405f81f112e2024433780070bf6081400c844b079a01041a0848f0b320edc29d81d3153608ec3c187d50a3e27c4230415d835200cc07b866f00de0afc00c844b01aa123c0ae41a980de07c42fd82050032112c02083cd038e06a406a866f091e240c15d815c835301040e381c500de07c42fd820500320f340d88127091a01c41818329063a11143ea810b15fa27c442c410b960e208a038c2bf06ae0d3c075866f0a3e084408588bf00e2208a085c8170706235a019c06f03e217ec102801908960f3402081b10352042c0e780370396044407580330d1e240c1ab834f091e166c108822305f201c447b88bf0705088e337851e80e31b0c17682f90fd6034403842119002236c4768a0b117e2cc447c4033839e00cc1db848f03db10d4093410b8ec601bc0f885fb040a00641e6804103da03ac0858a8d07261cac2cd859907ca005c0e9874d130622fc3c5874b0d86) (q (ReplayFast.packedGroup 6 0x541e3444388c600e45da40c38886030c22a40c786ea031a2e2cb110ac625842b085c508a2153c28c43c78026002c166876a81670f1c05945c18b8202ca0e6c1cd0165010602080b2813f027c059422d920202ca038c22d00e101be03780b28e37266c05941b3836602ca38cccb501650a3614680b2843308640594717909a02ca09fc13f016505060a080b2808f011c05941a7834e02ca2c5c58b016515be2b780b2812b02540594265845a0992386ccf101651c1e66e80b28bf317e405946ff98be02ca37dcac301651bd63dc80b28b27164c05946e5997602ca368caf101651ade5ac80b28b0f161c059469b845a21ea09dc22d02751a6653480b28d1b1d5c059467d912602ca338c6fb016519ae4be80b28ccb24b405940e781ce02ca32fc9c90165193e3b680b28c9726740594623845a25a2039c073016508e611c80b2846b08d4059407f845a01fa10dc21b016508fe11f80b2847b08f405945e18bc202ca2efc5df016501de03b80b2842f085c05942fb85f602ca143c287016501f6116807c844b08b41124247848e02ca03cc079016517ce2f980b28beb17d405941d3845a074a121c2430165092612480b285ff08b417f45db8bb602ca2f5c5eb016517c62f880b285e30bc405941cb839602ca0e2c1c501650a2e14580b285eb0bd405942ef85de02ca310c36d151d14a633c868c89d3120c2a14241903e188c1208873002e19aa210c4e901650f1e17a889286f321cc120c2c9103d087e002854307e610ea0efc1df043e06ba081c6c30205051e0ff820100ca049a0a1c5990285049612080b2815f02f4413409b888213e434183c70d62181c594861908422c3c28d8151013614a437286ff0e0e008c0a380af0dc20de409245b78d021d02211c119016e046a1ccc42f0b2a196a13cc4cb0a1611e20ecc4c913f102762a586031772076429c8395013a1ce439a87230b6e18c4319842304f1040608083988b630db445c850716e1066e0cd80b285ef13ec3428b1281db0bb4076415d82ba101c302415d8f56192c3e287490c422b043bc85b10f4e1a7c17b87c10bde177463c866f0f92193c05f8a8104b609f40ae464f8f5e19d43de815d0b32193c12d87ba8c9f10fc3968d1282bb1ef40ae87b685ef192c3e287490c9e0bdc0598ac118520f32310c7490c421a74327462189be1e9c3a48621012a02cc26b8a810f7612943fb87af05360abc0d881bb0f82286c2b9464b8c52337c3d88293090e197c3d58ac106ae192c0e1c1c30341192e3db87ab15820f342438cdf0f62192c3d5897d01662d5c3e081bb15ee309c3dd85b51145197e243864b0d45193e4728ac08c9718842ec8cdf0f62121c14986bf0c42176426b84df0f4e136c25287ab15021edc3dd8a1f119a1f02314c66f1a11188626584db18f118462ec85e90461183e59680b28c0b1d243d545e78bce02ca2fbc3e309ae30f2128c63704a218c2016c2cd0f560b0c01688048b83165c50e41cd8b3207345fa45bd87562f9c1d3458f8b0a2d5c60385908aff131c46a4551802a002c00983648a7b073405940758cb201d4044c439115e0224052853b935207aa292c5cb0c65147620286308a23154458b42e981660ba440344fd89fa3262277c2c3101111e621785a10a7d04b627d8b7f0a721adc330865f025a11c2213c2a1061e278a210cc6f01361bd2147c28f01650fee2ec8c9a877313841dc438f85d202ca1c4cc5b0f950dee5f580b286bb026c6378426814f209c435830b10ed028e2ca8487091a10bc34f865b0ca2132c26d826113f218541bf80050146024405385110099028e2ca80870146147423c8420869b12ac3d5431d85ee02ca063c54b06da0dcc063410b85960b043d380170f99040e1a9885306b1040639a85b681db239433780170b620c741e680ed0eba0e3c081810b06ba2e2c1e983dd0bba2c24275867512aa28f43668aa50da60404167c2cb0f79042e00b831d0eba040c0ea85b10cde0f3436688e50cea0d34167810b042619c2085c10b11e10b3e2d886cd002e0c743ae810303aa19bc1e688e50cea0d341c782cf06822ae41bd84ef042617dc1c487b886f7005c51e435d850e2b9a0f8c82107f6201a0bfc35b0fca0dea041c54b06e2152c2b08393012e30dc2a581b505860e4c2bd8257173607c4292871706be0d740bf80828a7313e45d24525872615ec12b8b9b03e2010c38b8447010611d40bfc17f17a5146e25384528a33114c22184410f7d096612c8cd483b709540ed45078ba616fc1b68b63117111de34282d3041a215a239cb9d087111862458466889b203c222c2cb05821edc218c0171059106e369880e87fb09dc4f643eb838e25b21e8c2c11035012e0258804879f1b3440a82c10e7620ca18bc3030f3d027630183950e721cd41e789d90c66027420d86e9062e1e4a1e7c5bb0b9a14845d287048767173431843a9918e0c2c419438f863a18a21c6c37d070720dc3dd437d802e1b5a1a5c2c110290d0e402832f8096205a18dc3e113f10af60dd8562821b17ec53640b3816604343f742bb85420c3c34282d31616252a15cc48d02350ade25081870a310aa61c083e308c90a5e315895f105d09f623e846684b70f8c3f4424580be0c8211dc5bd0d1a173c39f421186ee2d5a0f4c2970151043616087ec80c310fc246808900c204345b0811a8167) (ReplayFast.packedGroup 6 0x2024434862b00520b2c0ae40ad815a12240ae8cf7015a1224166815c815b02b41668cf68183121c05184cb0d3d02b605180c10a1a057433a8083090e132c056842f0ea1044e24380a309962d5c4518478815b1d3c5ab862b015903060ae80830e9e121c05184cb16ae18ac29f842f015b07b40a780ad101221a401485eb0d3d028e041874f090e044c30888a30226184c08980c101061d3c41e8809090e08bc118842b029e028c31583e9053e192a117c48701461a841f481130182020c24380a30c26131c3c8862b0ca60d9411a40c18146044c041874f090e2d5c2f1808509b6135c3fe822f198d028e041874f0226121c1a58b570bc6135c3fe80a30182165c1e38a9314fa0e640e381f90d560b1c0ae848d0845028e2f1848701061d3c5ab87fd09ae20243a480a3078d0d2e0418113090e18ac22b85d91146109422b85d9090e1cfc1a54479890e1cfc041862b0849115e1a5842f01061d3c0898487046217a42cd8588884b184c1b2c74f029e20f414f88088697020c3a78113090e0d2c11887fd14d50d2e041874f090e1764451814f0c2620f44318809010618ac14f82db021603441b682c1059605744b180ae85b7121c26f86fa853f00a43a4414f99c221ba089c487029e17643a084250216044c0ae82db078e0b2c3a0848705b62054407881b0196267c50f4113829e044c3da422f890e0d92089c14f084a115c18e85d90e820f4c041874f090e0d2c241822f085e219c00286730cae185c048829f022601fa117c10b0cea1b5c11788050db211e4402422f8682245c160868b0c5607c41e3822f103517b626083ee845f2bdc524822f084d0d2e0a7801708ae0c74212810b0bb21d04243834b100a20cc06882db08f30f1c01d88388697020c3a785d90e82121c1a0868b0c560d2c16081f1102e0b6c34282a1087e0f1c666881a869717643a0834a88af121c60e4425890e137c17c8c70878f17641e988cc86ff0db41b983750e890d96217839f06fd0b6e14986be858715342df855e84f3032c24d41a985a20b4c10581a8844709c41ab414f890e053c26d8a6a829f293c16582c102ba005c57f410389ae122461740838106053c08185130a1619cc1fd874305822fa2081c1030106121c11186c90bed040e0a7869d0206020a0a7c2db029e10ac69784cb0cde05563788a4e829f020c13c82db090e053c0aa84db149e005c3784155890e020c0aa82230a2619cc04886570d761ca213cc083084a121c31482c306ca088c13c85130ce608aa1b2c6290586121c0a782db09b60b2c52742c385b610ac69784cb0cde0b1457f427984461524287849282ab0a1430e40838106055426d8d2e82ab0b6c0aa89f90cde19da0aac083099634ba041c08305b6121c2f482790bda27e428586c108f221a40aa886284f317a42f1808305b6121c16482c304f20d9426581ed1232055440a4365802a002c0098d0484f30b6c13c80150016004c1e38365033d0556337866681070b6c243862b02aa143c285852f16ae19842f485eb14822bb41e3848d09121c0441d808308ad19860aa852f1a5d0556330842f0a6e19bc0aa84891232184c333c48716ae115c34f85b5149220e4161886e8107020c62745f78d7a0cce31e869e82ab18a4681866d0cc210ac16d83c7090e14dc5ab84350b4e199c212871d14ba18f432686450d7a0ccc0c2809104d20bf40aa8c1f0bed198624386610cde0b6c2a2814f09b619de1618afe8cc3121c16d85450bdb132c26d89f885b7121c30a85d90bda1a7c330853705b5198630a84870bda1af4330881d0ced19863378cc081070db40414613937a21a22f6c5d90c2a17b216dc4870bb2195c35e86a10d9616cc34f82db046a137c17e45ed9a5e176424385130a6222322b0c8090bda21d228cc2c1195d141e40a805110110116022882684c7141c25741c988ae1d3a053c1c9106900ee0dd801705820abc3308ce71a560a2441f40298e9e112c41e88730052112c41e80d100760b0441380af08de103c3af819e8077218c1608a23015d00a63a7844b107a00a43bc803b0a960fdc2bb80a680771d3c225883d00521de428c8863007606ec160844b107a209c43980af08de1d7c21f810b089620f468988bf0e42158407582f306ce098c4df861301211de6085844b107a21cc01d81bb09be2324431836d05821e6441345778a960f3228cc36d089620f43bf885f03762dd457b82bd12c215842df85d301a6087432e854f0a32125c37086b118de204201dc44b107a341a014c1bb0e9e112c41e824106ee00a4085803b0aee21d201dc0d10076156a3b7c017107d00a612083770e9e112c41e8d0704820ddc2ad82c10052005c41f8b8f0ba231da014c2eb002e00a23b6c05f0846311a3aec2870eb70c741ac47578b6a172c29e856c8ea31524631800481bf037c08542f585ea042a3a7c8c30e9d0186246806517f201823a7c8231476208c42080170e9d136626c810a82832fe40a0474d81a22c3a3a5c4190c691d0620388a28e7b156c39e47398ba2243a085c10b0e721f2a212c4251145073614381cc8e7f0a2c35f473985921f42030c06101211cde2ad88c88217042c3e545e58856179239ac29311cd1cae1a0829919ce1c9e48a861a8aef17442bb4723817a20d238ec5eb114514ee29d82048def1da43bb80170efd02c605886f6878f))) (q (q (ReplayFast.packedGroup 6 0xa4017820317ea0194648862283571b34180403b844e02541cf86cd0d3a00ec14281aa807700a401d84cf07ee1384113831d05da0e14112847315da002c009830b079a1e121c2c03b099e13843da8014807700ec1f08814807700a404a822705f200ec2c28367070a1b3434e889b06020f0c2c183b1076a1eac211876480770fdc01d43c3879a312201dc03b079a0f0a01dc029044e0be418e830b079a00ea0a7c14f103500ee4198839100a00ec56043c3906a0aee1608816805f0eec01783c284070fdc24840958d9a0aec04a820305a90fee18583f70ec50b5635184cf07f61a82101c2bb012a1b34176880704060fec16a406d8ba612ec036836b07dd0b561f482930ca617f433d81e0812b1b3415d82d50cd60c7404a873b0582190216ac2bb088a1b343da858f05a9111622286cd03760b0422682ed00ce0b2c19a80bf0f6a0ee42c88aff002e31e22c8c4cf0d5a2822226c6cd0f6a113435182cb1565113636680170c821a8a222c6cd05f216aa15dc6cd0b220aec22685b107c200a4366844501a2288416ac2cb05820b543e045b18d9a205422682bb0b221b342d8844585f211122d8c0290d9a12dc5b1877310360a4c131875a888b05e435142bb8f6a0aea180c3e9142d0aee366859105761114366859105760c041f0c2c110d90c063668591029e00a43158341144e0be41e682c10c350aee014877310162054527880f10360fec1f082bb063a0be425b85b085770f8436686a7094a10042738add0b6206c4147824884130e7c6804203899e1b3435182ed100e0aec0f0c3cd1009042615880af192e20240f0861110c60f341a586fd197a042422b41e1992e078440483010412218c03283eb0c4e080c437859b0376312c4394209992e0d2c1e682b1015e32f437e88730052006443a81af932a21ba084cc9703c20c0433288430cfe0a6c08482bf060606bc10482d0821303ec084870c8c230784245806517f21ada0e8c86f06da170c2ae865d03a117de242804c8bab01cc0b540238912037c26c84668037008c00d8a468b83037c69942ef823a119a172c3c10776018c21e413f85de085c09f813305c916ae27286a28b4f04bc3b3457989ce15e22d0c12f0dfd016e02d80dd0235162603c82488af305e44fc44eb81ba035c3b342fd899a15120a2c14505f90bfe0a284ea82cb051417f40e9828a03a203fc14500fd01ee0a2807a827b051409e410b82ca042a0b5c16b0215059e0b3810a82d305a408542fb85f6042a26fc4df0215137626e810a899b1334085407380e6042a0b1c1630215057e0af810a80ef01dc085415782ae042a06ec0dd0215038e071810a82c3058408544e589ca042a179c2f302150bae175810a85f30be408540d781ae042a06dc0db021501e603c810a89c7138c08544e789ce042a099c133021504ae095810a826304c4085412f825e042a2a3c6a90a8d147e354851e8a7f1aa42ea433f8d520cfa28bc6a90a2d052635481488a371aa431245138d7a1d3a287c5130e9d102e205874e865b0cb43a7432b86561d3a19bc3370e9d0c8e191874e86530ca43a7450d8d721d3a285c6150e9d097e12f874e8a131aec3a744e98d8e1d3a26dc6c30e9d0e66336874e8693204c1cc429f86920a7a04fc287013d134e00b8cee85471a1c15144418882146a15ec5c7057913462dd85aa886700b421944c78902264a1e7c3cf0c2500662cb801884570a4c115449387d21b9a243c28b0e0d0a5614a89f483db155c0f644798bce1702239c5d90f2100f6050803c88af10ac43a443390120b04057442b80520902212c50b0e9d0f1e27087188733042c3d783071a1d0e2e1e9862e805b0b24016436585961eea177c2ef02150d2e337874e85c316843a742db8a1e1d3a163c2930ab60d62059c093064202cc08584b70821026e253809a829f0b1c0a782c105ab005c41c42c785961f02152c4730ca1028e24480a282db05b4085426989da09a415542a38b7e30aa14fc68f068e10d432d422184420b8211ac433190908be2ad857883db29dc50a88f883872374185883e82f3134c085411d89a2042a081c8a30bde17740814113858210c2060c5090fe102b61c588748147132423340838a1213a2014c029015a044c060811d0926020c2438087086a1d42014c11d014603040ae802902f21a3c62440a3818202b401480a30996121c339850d0b4d06ae276865282f3121c1ab8028823b03040ae86751891044e060815d1892121c01480830526238c0e183568193032c0648814818300a406082f90239030608580ad0146132c014866b090e2d5c06082c1002e20e401d88328183030405184cb0052121c0898b571036232440780ad102a020c2da8a290362292414980170792239c19f850d030a128a08ec0290146132c24386a706b219cc32681aa822700a4176873c8077034401d40ad890e028c2658b57015a232424481ec815b121c05184cb02ba15e424380a309962d5c01480830e9e08a417687410b6a19ac165881b100e203c3b980ad06061cd40144027854a0a8c01386e0815b1a1424a820d0d6a13d452e811d05a605e416a82a50aba083c3ca4029805200b416480299992020c3a780ad107a020c3a784870146132c5ab80ad029e19d4404886910d600a42f582db0226042c5f688628053020c3a784870146132c5ab80ad029e) (ReplayFast.packedGroup 6 0x1342ae8367077a0f0421e84e108c90f0600b876c818f30a440587730b8e152c25b89ef036a06f43858511018e030c1b98c610f7d0efe1808065002e0ec21dac065002e0ec4120823b05e230a44108983102908ee26d82f906a608ec1ac43b1852613a42cd83af85c60d5a1d5c5d10d290dee1e285f7077d0b8e4ef853a806700cc41642db87ae1eba15ac1d5056900861b684410e1612cc01042bb86da288c5ba8a2d01a60ab4228423f93521dd2082c10503eb0d2c6244105847e00a4180840b02ba005c08284890e82135c2a483f50a86143c16d83250eda10ea082c301047e057412f8029081609043ae85c705760e641ab81c90a9601346148773102a205c316855d101e0d9c2468065078207d408242bb87320c0412f823f05c620543b9832d02ba005c19282bb06f6203a142c0170eda14dc297828485c70cb4205815d0eba00a41208399002e0c94160883305c620b211fc34b047d0dee31681c8850b06b42a284d3080201fa11fc0ad047e0c04142873504810a1611f830108160a1411f83010677102c1ab82710bf6143c28985fd0a490a161438356847f08fc142830102be0c8c205832982ca2e4a17ec067100d0a1611f830102be0ca4191839906f60e14685423f8a1a0c040af832d0bf60ca4191840b04be0a1419d8241086a08fc2a282fd0a16129426e887f0cfe1a4a142c30108160a121cfc5fb1536134c201807e870b12243b6437b86ba201c4c8881486bb10844bd433b97260bd4199833782ea201a199c2c102ea209215dc7bd05761c8a192c065091a2ec413d4301805a261a030c06101790bc606f88f485c706ec4ea41d18a321d240e8895f01cd07460e8814190c6039c246806502810afe1b684ad004212fc55a421d8c42203a0e0c15d0f8d00861b68c750ac615745b880210a9e087436d870f038103ee07d87368573143c2a242b788160c8c175835285230c0c33e428585ea0cb4338835884bf097c016886e847317d42c4416b826617540b5832104720b8a137c4cb0105097e1e8883910360b2c12f426d8ce60d6212fc0170f8109762848544847f15140188656847b144c1cc82b680f3138c03c816c84770a440af41fd88661d22029c029104230ec18187348093156c3d580530756105402441f983fa1b5412088210ee6202c0fc880f07262b2461d86b50bfa182430584f50476206c2a58203012e0db440a8489005a20242ad8aaf0a8508ee2cb8209044b00b44044209982623620fec9b5005207f2101c5030a021a2437485cf19d608ea0fec6d5048107e6237804d0daa09040cf830b005a201400b880883ef102c02f815f06ae0a4c2fd828103fa07e428785130b3a15b2082c02d1012102c237801700ca035424682b904f6108c05f8c47020a057c45d808f03160d5c2898543050e168c2ce833b094a05841ee8b8d02ca228c522881483e718641ae41dd8906143c55b406d882e01b20d7c821015a06bc0ecc02d10e906be00b802b85961f1a004c0090056097460b41ab85d60d3a0b1c2f1078e0dec5cc85e10461056e014814f802e02b2038c8e702ca0c8421a80708077059403f8321086a06b2018c14f0c7e16b431c85fd00620ffc0148d0b0076239c181814904be30ec056414984da052429d805f02bd053e0188d0b00520ffc0a7803b0526239c25280ad02aa133454f82c700520c8c0af8165086a08fc0d6414f8062342c1ee85db029e190c323864500620ffc2da84a50052330416388e702b6122427881631536057c29480ac82bf0cb4195809082b70c0c002807109ea0634048832b14e602b20a7c0310bae176c014815b0ab60a4c16388e70cb210d429b832102ca13640b081150312024419580ad132a053a0adc031198103ee246806507ca110c45e40ad907e0b04410403b807600b40ec4031805200c407d80ad0b6a1294294834a81f700c4014829301f6129454f81578f8e04ae165882081f7156c1948356817300bc1ab4095859a337a018c095017200c400b83ff005213240168875021227e410a85d70bb606bc19b4095802e129430980170b6a00a404a40b9802e16d425280290912184c04ac34b00a214a443a4031802e00a40188489007700b42b04031817200ec3aa83ff012a024410a843500be2a6c0af80050062190c03f823d040d025601d809501d60f3405e846f009a067c0198393002e03ec2648a8d0c2503ee0f280b900761d541ff84a5005204ac31d80fb05c104ae01480050c7a144c07dc26f0b5e2a7c5ae40b980760f3405e846f009a067c019839309ea14bc3ed809598f62c5201dc0bd002e129404780fb12ea00ec26c8613012a063c2978a45017e085204ac1570256044402c81aa807703ec1ff8029012a14bc244803b031d025607d89750b1a0afc0478017042a2fe40ad81f703e602e40c78533012902e605c81ab805a1d9a04ac08f0a62143c32c85ad029100ee24f84f0805f1a3c1928347086a052432c40158392002e3668095073e00bc214803b079a253401485d917d2002c009801507f500ee0178095073e1b3401d867304121964048839f03ce0aac1d78492807700ec56886cd125d00be366803b066600ba09bc013026e2baa017c02f012a0e7c0ee81ab09162fca0d5c3f7079a2b041a18028805f02541e6802f0ab20354685402f812a06ac31f82270bd200ec474831d073e)) (q (ReplayFast.packedGroup 6 0x4640e98489074620fc20384d70a9211941f88b848233001c016802704be209c05780ff94720f32065c25f004e001c0dd802d0b8e107413f8459057a2c441fe825106d60b04165841d0dee2a745d78b27033a2ff43a3400f800e00b407f880f0242009c12f85c7001e20540658805079a001c12f80270b8e180c2a589ef0c6606f431840cb9012208426b83e3080e032c16281c081970ac403286490232150c20a818b13b20fdc192400f81fe00b4404882110160484013825f0b8e003c40280ed002e239440381c105f2032c161849b0dbe0dcc3828715079a009c003825f0b8e27bc57d83cb036a076a007c0ff005a208409082b11a162024203880f000e019424683050232201c075830f032a0fdc40b843f001d03fe090802d058203fc0f8886305a620b20f8c25f004e07c415182d3802e0ed2151c02d10ea184c26b83e30e92099e084846683e332cc41f8833080e135c1f18c2903e22b0207fc121058200b416581c101fe10c443140ff8596070401682670546005c3a483db089602bc313848d00ca03fc49142a384be06ec625802684cf097c01385c7158206ec1f280bf14ad04861518267004e001c0908805002e0d32161c027000e097c2a684d08243009c12f85c7037627bc090825f004e171c00381bb13de13ec13f86b10c0e26d42af83fd0cc611c427e8ac6854700b4003830b004e097c2e3845905821dcc144c817013a0fda133c02d1012097c01385c7037627bc1a8420b89be0be435141a98f0211aa091c4c108320fba08fc68505a2083c10582d3023e048c204863704ee17b40d44195800e0c3c0ca41bd8aba06f413b82d683e30fdc13d884b0649003e6008427041a11d4105800e832b009c57d8006829b099c28d4121879a0fdc41a40cd85420c3c21383590cf502c61fb87bc80db0fdc4354027800e097c013806d103e00a44ca882080e3156c01482c7052601c2036c25f000e26540368027076901b612f8007132a009c016845702b60902013c00704be2654066881f10161dcc00382db04be00b44108809002a152c0f887ab1a16065407682fd161a10b41518c41197a01b414480070d0a097c38286e3004e19a4129844901621d1c090814c8547005414986cd101e166c15181b106120c9c1ab42a3800e097c4f782c30b6a174c32d8653082a17f41df852a83e3097c0668007005a202440f8821002a152c405877305b6005c0f88805061e0a84151880f00da109c33d837106b316a423b42a38526005c00a86cd0b360194171892e8513182415141f3802e2012066c2db04be0eac16d825f0376001c01682cb0582090437b80cd0e92342c01587b3079a03b436689ef05fa19d42da85d30b7e1a1434f87bd094a13ec65e81f2819b0b040038359019a002c3b740cd86b2005c12f81bb000e0d644b9835b13de174c161802d05820b2c37b80ad0d9a0a2414982fd19ce0cd40668a3508ed0d66003802d04be06ec219851906a211bc65e804d10c6166c032840f12e6184c1b3895885b7001c1ac82da878712041ea8c7285b70b6c0168809103e208436682f918cd0efe2908a3685b70ef416d42f185e2074a1dec00706b3265412f42db86b20b6c12080070e92002c01543b5859607021acc25f05b609043a481bb13de16d401582f91a2d0b6e16d8241000e0d4400b800b01590d4601687a485b7090401682db002e0b04179c83f05f2186a16dc02d04be06ec43a837705b6184c2728b1b13dd0b6e003802906ee097c2a581bb13de16d44c48af706ce218c2cd806506f6105416080af087e2e5c68984a510860bcc353426d8e5e1dc20fac11d094205a2019c4e90065001e0fa8006820b03640708764800f09b40038301020a097c16d84bd050e296412084e914c619fc17e8323071e0d421a7c3570606057c02f81ff076a046216dc26d000e0c04082825f06b2098c2748241077a0a1c16d82f506460d3a1dec24107ae0bd41df82f507790efe42783230cf90ef633e80df05e2057c03c843700e606b21acc25f04da001c1808105096a098c2748a5904810d4e1ed8bf484db0c041368821029e00aa136c0070602099626d875c84c70bd4143835883d30f3468541d3802e20ca003c1c9000e031e06381f50f55031e165834b131900ce1368352800f031c180810504be001c01985c71852203c41084f302ea0eac052c2710356201a019c24109d200cc41083ab0e72319c17588068067005c274803305820eac41f4033802e319c17582c1104a1ce441f400784be031c08280070c56171c6148127101e10744f781b10c6e09c410081d5186e0e6440b40078602136c12f80c7020a090411d8033014a1dcc405829303a620541cc81e9125e0c0400b800683d30c041dc829309b6038403f83570526005c26d815f0656017c3b681e90a76117c47041d3896e098a052c25f020a0c040638241047600cc51382c109b6005c14988330772074c2da8b7d0d421a7c57f850b0cae10e405280870e52099422f83990781074e613825e800f0cb40af832b00be2184003801103a607ac0ff4033901e0b040194177990205dc10341ab864606aa132c8610b660044132426d865a09b21dac0eb0569031e12f8105077e09046148301076a031c1d58820818f0c0400b825f020a0efc1208c29100a171c1da80650a96136c18282fd0542031c40a848b0732) (ReplayFast.packedGroup 6 0x115452586630c32015c15886f7134a103435982590799015e12f801d004e001c25b80d11496186422d836708aa198c668840f144e1d342088b630186112c41e80dd134a10343598259062a1eb4053882c803b001c225883d003a015c404401d803a0ac4003825f004e112c41e800f0dee015c30280af057622fc43180eb00ca02a442182f7079902a6332808f89d6044202bc01d004e014c00380570f8e0f34076867500c31ebc17b87bc80af005c00ec007089620f40478809000e009c0478805003a1a1458f8b0d168a19ec4a5830f0daa180427c8007004e0c2c3b980c5080a008612f8027001e0db40108101074d007604787ab011e1dcc007808f00c20a1c40382fb0cfa0c8402f807301521054003825f004e0c0c2db80b3100a015c59a8cd1161e1cbc37680c506da0eb44b0801d00a9031600380270616097c225883d051101de1fb881680af023c0038027100a0c2c007806105f618ac05f805700ee05a42738179002616844034077825e201a02bc00f05f6009c4038817050e19f4062831f064201dc0e5805700821d8411c83b7086d031609f8764811f1464003844b107a097c01380dd001e018417d808f0d0a2c7c5868b45013603140d881b705821eb433e830315f616dc35a806f0672032a062c007089620f412f802701ba023c3428b45018a003c03082fb058225843d6836706da19f4089830315f62bf405340c5804e097c003809b0d0a031406982ad1622113c1bf85c4811f001c225883d01ba003c03082fb011e03fc0d882c1104a0a1c368823915fe05e4099867d0baa0c8207fc25f004e2c3c6688b35162225843828375053a0aba047c007089620f406e800f00c20bec156808f1581037616086f6811f097c01381a301a6031405f800f0b8a0b041b6867d105a2094190807304ea2b3419e810a80c318ac0298007089620f4013800f10ea147c1314053800e19e4225802704be319408c4027804e014c309806106fa1eea030c027106e014e0038027107a003c047880903a2001c013883d011e2024030825f001e21d426f87490a3207f4029843f108615dc689405385f604fc2758052811f018400782f501fe023c346855b0482001c33c800f002e19f4210830310161dcc36a80dd0342106a047c0ff00c2003c17a8d0b0cfa0b1c210881f10161dcc06e808f101d037612f85c3001e0afa047c00f00ca09ec1f2848d0846062406e8765011e1ada07fc061001e0bd407d80170d1a0704203812a81f7025c056408f800e097c0ea83cb03c501860478061004e0e32047c08f00c2097c00780fb0482156c146899105f903ee26181b4811f023c030800f03820b2c6248821063a2392047c06104be065404780ff036a090407d821c836b001c12f85c30a51023e030800f0316003c0478060832b018400784c3030d023e00b82c1011d062e04b8820811f025c41f406f850e0d4a030c0070316009c309825f107a003c404851908660344511886300ca0184047806f0e1a06c40e583350ece210c07b89b28317001c013883d19f10256188860b1875010e09f816d08da05a403b812f06c5009e02180950316097c013802d10121464016887509ae1224133418b8086025412f8027001e061e0a78097880e1d7204ac095012e061c40480970e92061e00783b510420c7420384d717322d2c35340978086009c12f405382da05a403b85a6808700b402980431991014e0298489001e090414580970b36019438d8233047e22f204bc053008609040c3802d04be02f4237839d0aee12244318109042a092c0f2809707d213b41554097800e097c3bf885f091219e41c98a7f0af618241018945012d014e02180498e920892021c241030e010c2ad800f000e0a2c1ab8303091219e434884a516b6150a021c241008608ac018822e8087061c12080430f56003c407880b0ee6001c2ad825f18920a3447183cd100e0bd44c7890f0ef613142da8675102e0e4c61b805314fe17f412b80490d11010e00382410ab6097c00782cb0f661edc1608d0b051a1ebc14d83cd0a9619d43de839314fe344c1298c37146e111c61f86af1252010a0c3c241005a115c0ad802902ad048608c837d0c25046604584b5153e001a07fc00f0841022e120800f01162344309831d079d022e003883d0116003c1208809008e2082045c241000e097c41e800f0582022c51380ff19f20bd4179868d06ee00aa07fc25f144e0db4120800f020e1bdc08c85b501fe005c17940ff90ea02bc1bb82fb17fe28b2045c2c1001e001c41e895f0482002c3a482cb01fd002e00780070116005c41f882d0d9a002c34c80650b360b8a045c007001e21d44318827015e17ac1bb80650b3613ec14b808b040a17f40ea83a10d61046612f800f08b2008207fc00f008e1f1a065cb75000e1a14007825f05b233444b081bf0f7d00f60f1865e801f0ef4007402797be001a007c007001e032c013825f007a201433a80ff102d00f600780cb104200b440482b11a161dcc4058119007a205426b8407000e12241828543100e13d44a5403d880e0e8c01380070c56097c2e3836d0e16129436f84af0aba02fc17c865d02da05a401e854509ea061c35a85fb15790466013800704be171c5e381e1000e0c2c40b825f004e171c0038bc707ed032e06583b50582046400b80cb0582097c01381bb13aa)))) (q (q (ReplayFast.packedGroup 6 0x8c24481f481430084160801d12d605dc06c814300160fa4070822507ee20d405d80a1023a2bfc0de857f03de04a2050c46b02ce021405040bb82ee0fa405d813102222bfc0f7857e814313ec149867900fa028432a85fd0d61007614983e901c2089400e80c50402081c1e481e300be0d8c04880d9026d07d61498177058e239c211824502c904ce560802080130bac09981f50945000e004800283ef07dc001422f8eae000a116c8e9000508961c580028207040c00141ed83da000a006c00d0005087654980028437179400142198a7a000a10bc7c3000507360e68002842317c400142058b26000a003c0070b79080e2b7800283e311e400141e78552000a0cdc19b00050796307800283c3317400141d9845a000a0eac2110005027e04f80028033006400141d187d6000a0d9c1b30005072e362800282ff001c0bf41c798a6000a0e2c25b0005060e0c180028297001c0a540b5816a000a0e0cc17000506fe39680028287050c00141bd93fa000a0ddc2a7000506de1ef80028103020400141b58b06000a0d8c999000500960038024835320c400141a7890e000a0d1c5f9000506866638002832b3254001418992b6000a0bbccab000505b665f800282d32d1c001416393f6000a0a3c9a3000504fe1c38002825f2274001412b92aa000a093c2dd0005048649e80028233254c001410b98aa000a082c00713950406582800281ff001c5a640f5800e1552071c57300050386503800281b7193c00140d38bae000a067c5df0005032e2ee8002818b15c400140b38ace000a058c1c7000502a62ca8002813b17cc001408b8bde000a042c569000501e62b5800280e315b4001406f8aea000a033c5e70005014e2cb8002808f178c00140438702000a01ec599000500861e6882118921eac40284ef0392008440280790912008c0388c8a804307240108804804f122406f82f509b205a449b804314661e242a0402180060f7c503853d034e0a1c2c5822d0aca081c0f381e300be0244082836301ea04540518481065d007600180851521003e15b88068017161c00140078aae000e016800310be001c00580170f65002e01680030596202a003c02d000620a4160880a8007000c02980070c26074c00382c100062052003c053004e001c0078021056200f44048067003a1a2c0238843015e32f417b887312be002a00ec027000e00744b581d880cf0f34010403d8042005c0294021804200f428c4047804e003c0548006807b00840298027000e097c00782c1050e022c41f8047048200f41e581d5028e06c4372806f12e500f60038027001e0c743bb8287003a019c41687e1106a120464180e101b21b943c2803d0432013c3208bdd148d01be06c83671722131c6654067891601bc53780d90dc90086404800f100a0a1c0458821063a008405880070482180c02980270616205c2408773003a003c12f809d074619ec5e3812702ee0bf42da8067020902c6003802700f30c2c03b4067842e0714121404b809601da029c05300f2019c3a440a98e2e151c0b1406784be0074013800f000e0b2c04580670f8d022e013800712d60072033c3cd008e19d407687c50f7a0bdc03340799582014e00188151012009c00780070f56014c18e84ab00420902029c027003a250c00340218d9a0b5200ec003003a184c013800f000e008417d84e5005a1a8c2a383771011008601082c9004201e4003801d03b219e402982b1004e097c007808b13de06c43a480af09f632f458988630e3621ca045c3cd00a501e601082c9003a076412f85c300420de42da80070cf2009c29f8053001e0f343a4843309f632f435888630bfa0a5a029c01d0a320086112801d8006007443e836106b60d7c007800704be0084272855d0b6a1bd44228d131015008600e8895003a0084405801705961eca010c25f003a116412f801d000e170c1208889003a001c013882906162204001887d001e0bd401087b301be0f0a010c01d058a20a200ec05300f2001c00e802080f31a2c013800f01160904272866a80a7008409580210596014c00780070cf2009c17a8287168626e2029c053100a0b1401040538596008600782f50006009c003805300f2008434580170f7613940238675078e1a943e287bd0bc20bdc1a48c78804301e4003805304be003c17a8003004e02a43dd87690f8e1a3428f8021012a2c343cd8093014f1a3c33e402185ea1ebc18380a7004102a600b80799a1601e400180c50dad01e603c8d0a814f0a1c17a85db0436091c039887080f301e40038027014e0c2c16080b2814f003c17a8341004e029c0034079800602a43dd4053879a009c003805300f203143d6830b01610316272800f05ea037c0b681a901be1394230407980061b5a029c0c51a150086010807900a605a2062c007001e0bd41a08027018a029e053861a818b009c003830b058202a4059c0df1906205a054c027001e001c09080a784c618ac28f405781c6036c3b54053826631e2010c4e3023a31e2001c0270896014c0458003000e007625580268007015c3d58057000e112c41e8809002e015c3b98057000e009c00e84b716c6201418580c5004e001c12f801d096e2d8c04d80570186003c20e8a2100422b74067854b0c06000c2be4057800e097c013801d096e10445b180c3089620f43a680d119a2) (q (ReplayFast.packedGroup 6 0x14e431986350b6a16ec2e684150d4a1cbc1bd84a50e660d9c5168453072a2ea2031c241001202a4009804704d501860a180339a160d2c004801300660574013842b1a16016c0648407012e180c41b89b7008a0b2c0768773100e09e42888afb163e0c4c3a3819304ee01a40a98632808b2cfc1d9403b8d4601f435040278026101c00a81c507c6135c01387408067031c004803b00ae0d0468582b1008613ec01982f716261974340868303322e6c65289f102fa096436e8405152900ce009803300ae00ec6858043008a1f143668047045a02a411a868f05261e7a022c0c9106e12dc522403b80ae342c00482b100260be401d83410482180c6528539008a010c27d82f70426327c4f88b7f033209540be83190d0214743ff872480870b3c40b403b844e004a019c0090086004c01e8033048200ec68580ed0956018201dc217007a010c097847f099e13842a882e48067011c03c4013802600cc0a1801382ae004c0198143002500ce00b80090066123401d8003807a000a02ec03d14a1000e03283e50006021a009c0c70cf21a44009803b09860e0a009c00900ae0134019808303ce00cc26a840b07c60714021803b007a05b41dd806300ba14c40af851303c2039400985ad0255020e0198679176e079a019c033029e020a019c083002e020c0a1803b014200cc4028835116e20ca019c0090076020c0e68065007a12f405080a71512090406a829309d200cc1a282e30a7605944e9823d05cd029e16083428143020c0a7803b12d60e62041c1570076342c4b5834a80af19d4685403b8076053c02b403b8076015c00b80a1048207342e5848d0682026c041880502b200f4032842302ee2fd42fd89eb0a1e102c2a14083839a02841208083056e0b0419b4083839a020c050c48d0e6e10bc2ad84cd0c3d0276605800880af055c01d8d0b00ae0d2c0418009007a08ac471855b0526034c05c403b8076005c01d809d014202b400b84b5014e2a2412040a7801201945b683b08143073401d409d81360ac4178409b82861b5a045c03d021900ee0ab803b1a1601ae5b6834a80af342c022c2f5007a086429180a680770e0c685815703a201141658057007601465db8679069501160e8803d00861eac1c4803b09c6047452781bd048212ac1a54041858220fa01dc04308d500261e68008806b00ec17582c6801300240e4401581160e92004c009002a184c028880900120b040224015802a00d402d8407040a002401481b7048206c468583050136068406580411066201457f882501a209bc0df87cf106901062da805b00120b0440a880b0ee6203c40382a1061e01ac020836f023d026e00480b5091a01941f28087884603a2040c40705da1fdc351807d8996040202dc4070415010618780cd00d60da42e68122806b07240568041006a0024160839b106500ee2ad829304360b1c47381c1007501060e48035104200241cd8814806b00d40e4400f904205d400740358136016c00a80351a160204056804100fa020e60d824080fb0d040418159008206dc2ad829306ae086c0e083f7073a09a419f8087031a061403e854302ce035c0878207058205da041c00912f502060048815100a20844038679008205d41fb8817087e0c3c150866905a2094c106867b041e183407a8758808306dc0048287043201040904035802a016c1758035058e090460d80ac806b0bac1a08009050e00d404e80cf0102076404180c481371464004850680b7005468581b7091a0194211805b0df202c408b408381ce2032040c2eb099a05aa03bc07907f20682036c2f9121a0be40e386a302f2293a00ac1c9002a00240364053838e15e200ac053002a0d040048c491a160814120807710661ddc414880507ee20d404081131842129425384b705f21a942da80828103014c00a800900ee20cc3bb882907ee20d4120809b074613ec1208b19167a020203bc30b058201da041c4fb163222fc59e8081083a2ebc1fe825102e20672040c12d072e1804078406d8c260144413830b00d901fe1a08726806b002410c8287006a080a029c00907ee0ea45b681c280972b4407e85150272063a01ac035049100261e680090391002e27285c080130024005804b00a60fdc1ce81e909ae12240ca80290a4e06dc03f8083010206d43ba807880ff06dc1ee83d90306078c058807e8107022c06582308097012c00485190685012e0f4846f086600260e4800b002a07a400484d70912014c20381030a92020c0e7876d18110026004800b002a0d0409481e9020e050c120804b014216d41fb82c10eee20a441a8825105a13ec342841d0d622bf430383130a560ff43f0819c8143012c00a824103d2050c05083f705821ddc41488350fc220b203fc51b04c20802004c00b05da08a41fb8015025207a40a181b701c20c141ce81310116032c34b8437001201fc0d683210266049c1858aec826704a409d8183029a0b7a004c0df08d6002409f4131836e038417681e9036a1a9403c84cf08ba0d8c09f83c1044104a6102800a81b3139417d81e4818b02740678b5c801707241e6800a817720a459182991015028627282f90d49014e26b81cb038a0f8c0dd8027819630ba010c0530481002e0108519001602b200ec48901be13640d480268017002c12081b7045e27aa005c13300420b04005801d0142) (ReplayFast.packedGroup 6 0x120c60d8017015a0b04203826f002a0c1457f882501961a14002869f0daa09c418b401d830e005c00e80970069010e00486790c0630ec5898bd90b7217240224035801219e430186b10daa2a7c0c084b1098a02ec28285b90ea500760c3862b003a005c1ae402b80660b3c0138033000e00ac60d83b4805700d400380970066010c01586790d22130c1b24043806a001c04b8027006600ac004800700060234004867908fa180c358869109ea129423d827d116a02dc0724035800e009c0198097008600aa013c007004e00bc120802900420a4c00b803502b6156c444804a805f090400380211a16156c39a88e3001200bc069829e809719e434889eb17c20fb42da86530bfa1ac43598497008b060438440278012001c120855b00ce0a3c013800b8042086400b865300160d5a013c0070482009c2ad81a3034e0d9c20a83ad009e036a019c0070066012c02b8045002e018402f40458012180c40b880b000e1eac02f8081100e1a14031881501921b5435881810a222cdc59580450ea5018e23e84d70e8222d423381010182039202fcc1b1041015e0048007102e00cc04b88210cf2015c36a8055802e2014181830f05d219f2025c03300b6208460d805b1042010e33c800905ea0a4436a40338482008400d8029104200cc00b8035100a201c33d80378bfa0822019c55b005220840cb88050f061cd44f585b5053d006e0f88240801708740a44007800e002c1a540078012002c025826509b600dc1a080630066041c11d83050086107406e827305822094288800702be024c00d84b701a214b40c8878c8037002402188250036144420e82730682041c06e8399106a0e4c38880551779006e00d81b90669001e004800310f2136c1cc8835081e0e4c003805f09ee1f92003c009083a136c1cc88350726017c00340638012002c02584db006e000c407806d1a160c144038107083a20143b982650a2209cc031815f01260e6440b876d091e1c445de83930896007c02ac4f700aa05fc375890703221bca031c0090006203c20e84db00da1dcc1cc88170e222ef41c9801f09ee017c0bf84b70186075a02fc41d07ce088c31b404b806e002c0258d0b020e000c1a0804301ba018c02080ad0582172c0ba882500be13ca031c00910f210740d784bd17ae16e45ed8a63082214b432e81910e8e2fdc5e1404b806e002c4108d0b0006203c02585cb02ea344405284f280bf09c40d5404b808212f44c7880706460e3c33e404180120a1c10c82f50cfa057c02f807303fe0d1409240378066005c019800b04820024274800300420a4c1ab80750a160522019c0c700170024020800b0c0626dc01980370096010c01fc0090c0614e420e8bc7007e18d413985cd0b7609dc3c98747153a05cc5d7404b8682066c25280430012180c20e8151007e18d429684ff01321c7c004824d049e1262021c003022500de0048041001600cc6858037188a19d4021403780061b4a019c0090c0626dc0018773101e12ac3d58033009607ca019c0090c06000c407841d0c6a0c740cd84a502a214b427f809900121dcc1a0867d0e3e0c0c126849880170104019800b0082018c0018d0b006e0022031c241029603fc36682f900c61eac019c0170065018e51f841500190106020800b002e2db40564041801601045b6802a8083223c00540278006106a005c0090006002c00b8027006f106c65e82cb19b1009e0048003101e32f44dc400b804e342c01b800b12f500ce0048003048200843668047045a0a4c32d83f30111002e00480030066180c020800b058220b44148777083a14e4034400b801200cc315800300160b0466540418012084406c831d078e0a1c10c81b30216090c03d8345013d00ce0048003048200843668047006500de0018815100a203c1a1803700c60102034cbc70c6a09cc2e685bb04ee2a743a38191175d018e3b9880b009700243018539083a2f1c31a82730b9a16ec13b826d0f25010624081630016084418e819b078e0a1c10c81b301c601ec2318274806f002400180ff04820084366803385260ee4044800c804f1b5c013896b0159009e01380330c56147c1318c1b008100ce685802700121cac00183410066044c16088290eee186c03f8825184a2a7c25284a9097205ec04a8be10b821c143a388350e62107c1c980068067008406f81c309020bbc234811503da01c407c80b10ee9009e41086790686342c4b58481020e000c407877310160d0406f85c105de11a408d8761094a138c5278367009e092c30c859f075a2b8c1aa4013806e03a2001c033002e000a002c0090d0a180c58984f5034a0012001c0090066012c24680270026000c02d40618102201404e8806809700cc00b803300c2004c025823b00c6026c160840f139d018e009804b09b60c14032803d00c608ec40a8805100e12dc03c806907320464209881680f30a840b7830d16e60ad4045406980121dcc40585b5020212544a48271075d012e0048069039a018c301803d0136012c160840f01a21c8c4ae81bf090a0d9c2bd839100b9012e0048065007a180c0098343100a121433d880705da0c1402582370d2e0bfc1ee849f0d3601c2025c00900260bb4032803d03121a94530804b13b217ec20a8bf5010a0dea034c00900260be40e680630c060e8c01e806513c214ec138809b136e))) (q (q (ReplayFast.packedGroup 5 0x3e002800110ea01ac006c0011981001600180010c25000e016800b0002001400e800b0002000c24484d70a4e06543b380b108ca028c09f81df042a3322002c00b0002202400b8001000621d400a885f001a330400780050695003e000800b00061224660821510ea0de40108019050607043b38051126d00360058023000700b4000800310be0054006803f060100360008219198a002c0048001002a107400788750896209c057810907262ef438884f70bfe0d9c00f817f141205a418d4003805a0004005800906f2003c404801510ea07541bb814300420034082800309c20a9405e85fd1241007640480178582042441340158002002c0a18862801f00b40008987005a0004004800b0cf2050c4318a9f14c612942e0886b061613ec53f8826801b00044c3400b80020122003c2cd000233da001ccc90003003400b8009000e0004006800f081607dc00e800306460cb40af832b0bf60b8c05680fb047600541cc83c1050a1a7c065839f0166055429a8024800700240fb800b0c56102c001808d0e520d5c2fd82810a1e0774289821f0bfa16942ce848907a606840fd80e318620444075811305822e2441a401d800e0004006800f001620840c5801d0012016c205803b010207dc196815f06560d1c1cc82e3050a1a7c08080b3084a00960ff81eb0946004409e401d8012102c00a80030c561ca41cc83570876205c2fd82810a1e144c10f85450b3a12242528077102a07ec21f8ae101c5003e003800d0002003c005801d06760c8c199401d88161084143835702be0b0401381d28017102c0108241001624ba007c01d0d16102c012800f06760c8c194815e804b20142058041050e08641468025100d009e1cc8384804b0a84205834f1322122440a401d903e0084149800b11cd003668580010695002e149840b02be10d4006865900620972002c0090dfa010a000c007000a0074000800b002e009400480170c06000c4db8027080e24741c98b81171230d45d985ff0b02154c18182b303b60d5c38982710e961cba013c0090c0622ac41f839317122ecc1598580804b002441088050102201c342830f03f100060038005003a002c60d800080170904014814f0482008414988e7060600dc61d4001812e002c01381870012108400b86790c06041c00186d516260c0c28085030cfa26dc17a838f0b72172467387050e621bbc3818025058220b41c98b89191e000407940278012208402a8a8680170904004828f00ce156c005401d800a00bc00e8d0b0012000c37e86d2803b00243018003101e1eac5c480ef0dfa2012002c0070066009c015800505821c8a002c01d0012) (ReplayFast.packedGroup 3 0x400680bd08de000c07b801b000e09040238029005a20241bb86a103aa004465e886300ca0a5400981451366024409a8331031e127428b40138002023c0054007805a0024000800b000602ac120800f001a02f4237804d033e218c0f8834b00020024002800707260ac443a885f14fe140c5468bbb0fb1000e00180010482005400b8047005a20240ea83770d4205840748013007200840374017805a000400280030016003400b88750ac200541208021003213ac3b384c3002600e40e08a9f00de1d54170864d0571005e000800510ea005405f86ce802b00b400682410002002c01080190ece01640e088850ea9)) (q (ReplayFast.packedGroup 2 0x12344fb805c801b0024000800d0016000401e806507ca051c2754007800a00040038809000607f4660840f06960024000862b0a8e0bdc5b4800100a61a8a006c8630dfa0d2a003c00110ea001c1808c1b0005001e0008301001200040058005001e000c43a880903fa330437e8140800700341a580090016) (ReplayFast.packedGroup 1 0x16800500022024001800703fa330400680d106960024000800b000a11bc02686fd10c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h28 h30 h44 h52 h58 h59 h60 h64 h80 h84 h90 h92 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4013,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1940 101),Z2808⟩,⟨⟨(R u7 Z305 7),Z4087,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u84 Z1213 84),Z2253,(R u57 Z3116 57)⟩,⟨Z531,(R Z1552 u90 90),Z2394,Z3424⟩,⟨(R u7 Z725 7),Z1752,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1064,Z2030,Z2853⟩,⟨⟨(R u71 Z364 71),Z4106,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),(R u101 Z2317 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z605,Z1582,Z2437,Z3550⟩,⟨Z811,Z1817,(R u37 Z2703 37),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1123,(R u57 Z2070 57),Z2890⟩,⟨⟨Z446,Z4129,Z446,Z446⟩,(R u60 (R u28 Z1398 28) 60),Z2347,Z3293⟩,⟨(R Z649 u69 69),Z1606,(R Z2483 u80 80),Z3666⟩,⟨(R Z885 u20 20),Z1868,Z2762,Z3954⟩⟩,⟨⟨⟨Z185,Z4066,Z185,Z185⟩,(R u71 Z1165 71),Z2158,(R u57 Z2925 57)⟩,⟨⟨Z481,Z4147,Z481,Z481⟩,(R (R Z1496 u89 89) u125 125),Z2372,Z3322⟩,⟨Z697,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩,⟨(R u84 Z945 84),Z1905,Z2788,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4019 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2817⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1220 84),Z2262,(R u57 Z3124 57)⟩,⟨Z574,Z1562,Z2409,Z3445⟩,⟨(R u71 Z748 71),Z1758,Z2674,Z3919⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1073 u69 69),Z2049,Z2858⟩,⟨⟨(R Z386 u80 80),Z4110,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u28 Z1291 28),Z2332,Z3211⟩,⟨(R Z625 u5 5),Z1586,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u65 Z840 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 Z2716 37),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1128,Z2086,Z2899⟩,⟨⟨Z452,Z4133,Z452,Z452⟩,(R u60 (R u28 Z1407 28) 60),Z2356,Z3300⟩,⟨Z656,Z1636,(R Z2487 u80 80),Z3696⟩,⟨Z897,(R u37 Z1876 37),Z2767,Z3959⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,(R u71 Z1172 71),(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z491 u90 90),Z4152,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1528,Z2376,Z3328⟩,⟨(R Z701 u80 80),Z1723,Z2586,Z3895⟩,⟨(R u84 Z952 84),(R u37 Z1910 37),Z2793,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),Z2832⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4095,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1225 84),(R Z2272 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z593 u80 80) u92 92),Z1568,Z2415,Z3495⟩,⟨Z762,Z1765,(R u84 Z2680 84),Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1098 u30 30) u150 150),Z2055,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z396 1),Z4117,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1341,Z2339,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z632,Z1591,Z2463,Z3635⟩,⟨Z864,Z1855,(R u101 Z2742 101),Z3945⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,(R u7 Z1139 7),Z2135,Z2906⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R (R Z1469 u30 30) u157 157),Z2362,Z3310⟩,⟨(R (R Z677 u30 30) u142 142),(R Z1654 u92 92),(R u57 Z2499 57),Z3752⟩,⟨Z909,(R u101 Z1891 101),Z2771,Z3965⟩⟩,⟨⟨⟨Z285,Z4074,Z285,Z285⟩,Z1182,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z512,Z4157,Z512,Z512⟩,Z1535,Z2380,Z3359⟩,⟨(R u7 Z710 7),Z1728,(R (R Z2591 u113 113) u122 122),Z3902⟩,⟨(R u84 Z1000 84),(R u101 Z1932 101),Z2797,Z4001⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4027 u90 90),Z35,Z35⟩,Z1056,Z2023,Z2837⟩,⟨⟨(R u7 Z342 7),Z4101,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1239 57),(R u37 Z2291 37),Z3199⟩,⟨(R (R Z597 u80 80) u92 92),Z1574,Z2430,Z3506⟩,⟨Z774,Z1791,(R u84 Z2689 84),Z3929⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1112,Z2059,Z2886⟩,⟨⟨(R u65 Z418 65),Z4122,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u123 Z1385 123),Z2343,(R u123 Z3256 123)⟩,⟨Z641,Z1598,Z2473,Z3651⟩,⟨Z881,Z1864,Z2755,Z3950⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4061,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1149 7),(R (R Z2142 u58 58) u170 170),Z2910⟩,⟨⟨Z470,Z4142,Z470,Z470⟩,(R Z1473 u157 157),Z2368,(R Z3315 u124 124)⟩,⟨Z687,(R (R Z1658 u80 80) u92 92),Z2551,Z3820⟩,⟨Z935,(R u101 Z1898 101),Z2781,Z3969⟩⟩,⟨⟨⟨Z293,Z4079,Z293,Z293⟩,(R Z1203 u20 20),Z2214,(R u57 Z3106 57)⟩,⟨⟨Z523,Z4163,Z523,Z523⟩,Z1542,Z2385,Z3386⟩,⟨(R u7 Z719 7),Z1735,Z2606,Z3906⟩,⟨(R u84 Z1008 84),(R u101 Z1936 101),Z2802,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1941 101),Z2811⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4088,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1215 84),Z2256,(R u57 Z3117 57)⟩,⟨Z541,Z1553,Z2401,Z3425⟩,⟨(R u71 Z742 71),Z1753,(R u123 Z2637 123),Z3913⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4033 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,Z2031,Z2855⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1253 57),(R (R Z2325 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨Z609,Z1583,Z2444,Z3551⟩,⟨(R u1 Z814 1),Z1818,(R u37 Z2706 37),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1124,(R u57 Z2074 57),Z2896⟩,⟨⟨Z447,Z4130,Z447,Z447⟩,(R u60 (R u28 Z1401 28) 60),Z2348,Z3294⟩,⟨(R Z651 u69 69),(R u28 Z1611 28),(R Z2484 u80 80),Z3668⟩,⟨(R Z887 u20 20),Z1869,Z2764,Z3955⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4067,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1167 71),Z2161,(R u57 Z2926 57)⟩,⟨⟨Z484,Z4148,Z484,Z484⟩,(R Z1497 u125 125),Z2373,Z3324⟩,⟨Z698,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3854⟩,⟨(R u84 Z947 84),(R u37 Z1906 37),Z2790,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4020 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z2824⟩,⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1221 84),Z2264,Z3158⟩,⟨Z576,Z1563,Z2411,Z3449⟩,⟨(R u71 Z749 71),Z1760,Z2676,Z3920⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1075 u69 69),Z2051,Z2859⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,Z1296,Z2333,Z3225⟩,⟨Z626,Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u65 Z843 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2722 u181 181),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,Z2117,Z2900⟩,⟨⟨Z453,Z4134,Z453,Z453⟩,(R u60 (R u28 Z1410 28) 60),Z2358,Z3304⟩,⟨Z659,Z1641,(R u57 Z2490 57),Z3701⟩,⟨(R u84 Z902 84),(R u37 (R Z1888 u5 5) 37),Z2768,(R Z3962 u90 90)⟩⟩,⟨⟨⟨Z264,Z4071,Z264,Z264⟩,(R u71 Z1174 71),(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z493,Z4153,Z493,Z493⟩,Z1529,Z2377,Z3351⟩,⟨(R Z702 u80 80),Z1724,(R (R Z2588 u113 113) u122 122),Z3896⟩,⟨Z969,(R u37 Z1911 37),Z2794,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4024 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1050,(R u101 (R u71 Z2000 71) 101),Z2833⟩,⟨⟨Z334,Z4096,Z334,Z334⟩,(R u84 Z1226 84),(R Z2273 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R Z594 u80 80),Z1569,Z2418,Z3500⟩,⟨Z769,Z1773,(R u84 Z2683 84),Z3925⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1102 u30 30) u150 150),Z2056,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1358,Z2340,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z635,Z1594,Z2464,Z3644⟩,⟨Z869,Z1856,(R (R Z2748 u113 113) u125 125),Z3946⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,(R u7 Z1145 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2907⟩,⟨⟨Z460,Z4139,Z460,Z460⟩,(R (R Z1470 u30 30) u157 157),Z2365,(R Z3311 u124 124)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1655 u80 80) u92 92),(R u57 Z2503 57),Z3754⟩,⟨(R Z915 u90 90),(R u101 Z1892 101),Z2772,Z3966⟩⟩,⟨⟨⟨Z287,Z4075,Z287,Z287⟩,Z1186,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z514,Z4158,Z514,Z514⟩,Z1536,Z2381,Z3382⟩,⟨(R u7 Z713 7),Z1729,(R (R Z2592 u113 113) u122 122),(R Z3903 u90 90)⟩,⟨(R u84 Z1002 84),(R u101 Z1933 101),Z2798,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4028 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1058,Z2025,Z2839⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1242 57),(R Z2299 u173 173),Z3200⟩,⟨(R (R Z598 u80 80) u92 92),Z1578,Z2433,Z3519⟩,⟨Z776,Z1799,(R u84 Z2692 84),Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4045,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1119,Z2060,Z2887⟩,⟨⟨(R u65 Z424 65),Z4123,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u123 Z1386 123),Z2344,Z3257⟩,⟨Z644,Z1603,Z2475,Z3661⟩,⟨Z882,Z1865,Z2757,Z3951⟩⟩,⟨⟨⟨Z182,Z4063,Z182,Z182⟩,(R u71 Z1158 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2911⟩,⟨⟨Z473,Z4143,Z473,Z473⟩,Z1475,Z2369,Z3318⟩,⟨Z688,(R u37 (R u1 Z1666 1) 37),Z2560,Z3821⟩,⟨(R Z938 u20 20),(R u101 Z1899 101),Z2783,Z3970⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4080,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1207 u20 20),(R Z2218 u105 105),(R u57 Z3110 57)⟩,⟨⟨Z525,Z4164,Z525,Z525⟩,Z1546,Z2388,Z3388⟩,⟨(R u7 Z720 7),Z1737,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3907⟩,⟨(R u84 Z1009 84),(R u101 Z1937 101),Z2804,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4017 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2813⟩,⟨⟨(R u71 Z319 71),Z4089,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1217,Z2258,(R u57 Z3118 57)⟩,⟨Z545,Z1557,Z2404,Z3430⟩,⟨(R u71 Z745 71),Z1754,Z2639,Z3914⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4034,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1070 u69 69),Z2033,Z2856⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1254 57),Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z620 u5 5),Z1584,Z2450,Z3608⟩,⟨(R u1 Z821 1),Z1819,(R u37 Z2710 37),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R u57 Z2076 57),Z2897⟩,⟨⟨Z450,Z4131,Z450,Z450⟩,(R u60 (R u28 Z1404 28) 60),Z2349,Z3298⟩,⟨Z652,Z1614,(R Z2485 u80 80),Z3670⟩,⟨(R u84 Z891 84),Z1870,Z2765,Z3956⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4068,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1169 71),(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z487 u90 90),Z4149,(R Z487 u90 90),(R Z487 u90 90)⟩,(R (R Z1498 u89 89) u125 125),Z2374,Z3325⟩,⟨(R Z699 u80 80),(R u101 (R u65 Z1698 65) 101),Z2579,Z3866⟩,⟨(R u84 Z948 84),(R u37 Z1907 37),Z2791,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4021 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),Z2829⟩,⟨⟨(R u71 Z328 71),Z4093,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1222,Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z581,Z1565,Z2412,Z3469⟩,⟨(R u71 Z751 71),Z1761,(R u84 Z2677 84),Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,Z2052,Z2862⟩,⟨⟨(R u1 Z389 1),Z4113,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1302 28),Z2335,Z3226⟩,⟨Z628,Z1589,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u65 Z849 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1135 7),Z2124,Z2901⟩,⟨⟨Z457,Z4135,Z457,Z457⟩,(R u60 (R u28 Z1413 28) 60),Z2359,Z3305⟩,⟨(R (R Z673 u30 30) u142 142),Z1647,(R u57 Z2493 57),Z3703⟩,⟨(R u84 Z903 84),(R u101 Z1889 101),Z2769,Z3963⟩⟩,⟨⟨⟨Z267,Z4072,Z267,Z267⟩,(R u71 Z1175 71),(R Z2169 u122 122),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1530,Z2378,Z3352⟩,⟨(R Z704 u80 80),Z1726,(R (R Z2589 u113 113) u122 122),Z3897⟩,⟨(R u84 Z997 84),(R u37 Z1913 37),Z2795,(R Z3999 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4025 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1051,Z2011,Z2834⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1227 84),Z2276,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z595 u80 80) u92 92),Z1571,Z2421,Z3501⟩,⟨Z771,Z1787,Z2685,Z3926⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1104,Z2057,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z401 1),Z4119,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1367 u59 59) u155 155),Z2341,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z637,Z1595,Z2466,Z3645⟩,⟨Z871,Z1857,Z2753,Z3947⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4059,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1146 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2908⟩,⟨⟨Z461,Z4140,Z461,Z461⟩,(R (R Z1471 u30 30) u157 157),Z2366,(R Z3312 u124 124)⟩,⟨Z684,(R Z1656 u80 80),Z2511,Z3756⟩,⟨Z917,(R u101 Z1895 101),Z2773,Z3967⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1197,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,Z1540,Z2382,Z3384⟩,⟨(R u7 Z714 7),Z1732,(R Z2593 u122 122),(R Z3904 u90 90)⟩,⟨(R u84 Z1003 84),(R u101 Z1934 101),Z2799,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4029 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,Z2028,Z2841⟩,⟨⟨(R u7 Z344 7),Z4104,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1244 57),(R u101 Z2304 101),Z3204⟩,⟨Z599,Z1580,Z2434,Z3524⟩,⟨Z779,Z1813,(R Z2694 u124 124),Z3931⟩⟩,⟨⟨⟨Z88,Z4046,Z88,Z88⟩,Z1121,Z2061,Z2888⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4124,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u123 Z1387 123),Z2345,(R Z3261 u125 125)⟩,⟨(R Z646 u69 69),Z1604,Z2478,Z3663⟩,⟨Z883,Z1866,Z2758,Z3952⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4064,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1161 71),Z2154,(R u57 Z2923 57)⟩,⟨⟨Z477,Z4145,Z477,Z477⟩,Z1487,Z2370,Z3319⟩,⟨Z695,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩,⟨(R Z940 u20 20),(R u101 Z1901 101),Z2784,Z3971⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4085,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1209 84),Z2250,(R u57 Z3111 57)⟩,⟨⟨Z526,Z4167,Z526,Z526⟩,(R Z1547 u90 90),Z2389,Z3390⟩,⟨(R u7 Z722 7),Z1749,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3908⟩,⟨(R u84 Z1015 84),(R u101 Z1938 101),Z2806,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4018 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2815⟩,⟨⟨(R u71 Z320 71),Z4090,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1219 84),Z2260,(R u57 Z3123 57)⟩,⟨Z546,Z1560,Z2406,Z3443⟩,⟨(R u71 Z746 71),Z1755,(R Z2643 u113 113),Z3916⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4035,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1072 u69 69),Z2034,Z2857⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 Z1290 28),Z2330,(R Z3210 u122 122)⟩,⟨(R Z621 u5 5),Z1585,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨(R u1 Z823 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2712 37),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1126,(R u57 Z2080 57),Z2898⟩,⟨⟨Z451,Z4132,Z451,Z451⟩,(R u28 Z1406 28),Z2351,Z3299⟩,⟨Z653,Z1634,(R Z2486 u80 80),Z3691⟩,⟨(R u84 Z894 84),(R u37 Z1875 37),Z2766,Z3958⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,(R u71 Z1171 71),(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R Z490 u90 90),Z4151,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1499 u89 89) u125 125),Z2375,Z3327⟩,⟨(R Z700 u80 80),Z1712,Z2580,Z3868⟩,⟨(R u84 Z950 84),(R u37 Z1908 37),Z2792,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4022 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),Z2830⟩,⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1223,(R Z2270 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z587,Z1566,Z2414,Z3488⟩,⟨(R Z754 u80 80),Z1763,Z2679,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4039,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,Z2054,Z2869⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2336,Z3231⟩,⟨Z631,Z1590,Z2462,Z3633⟩,⟨(R (R Z859 u89 89) u113 113),Z1851,(R u101 Z2736 101),Z3944⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u7 Z1137 7),Z2126,Z2902⟩,⟨⟨Z458,Z4136,Z458,Z458⟩,Z1447,Z2361,Z3306⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1653 u80 80) u92 92),(R u57 Z2497 57),Z3746⟩,⟨(R u84 Z906 84),(R u101 Z1890 101),Z2770,Z3964⟩⟩,⟨⟨⟨Z284,Z4073,Z284,Z284⟩,Z1177,Z2170,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z503,Z4156,Z503,Z503⟩,Z1534,Z2379,Z3353⟩,⟨Z705,Z1727,(R Z2590 u113 113),Z3898⟩,⟨(R u84 Z999 84),(R Z1931 u166 166),Z2796,Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4026 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1054,Z2022,Z2836⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,(R u37 Z2278 37),Z3198⟩,⟨(R Z596 u92 92),Z1572,Z2429,Z3505⟩,⟨Z773,Z1788,(R u84 Z2686 84),Z3928⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1105,Z2058,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4121,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1384,Z2342,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z638,Z1597,Z2472,Z3649⟩,⟨Z873,Z1861,Z2754,Z3948⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4060,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1148 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2909⟩,⟨⟨Z467,Z4141,Z467,Z467⟩,(R (R Z1472 u30 30) u157 157),Z2367,(R Z3313 u124 124)⟩,⟨Z685,(R (R Z1657 u80 80) u92 92),Z2541,Z3767⟩,⟨Z932,(R u101 Z1896 101),Z2780,Z3968⟩⟩,⟨⟨⟨Z290,Z4078,Z290,Z290⟩,Z1198,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨Z522,Z4161,Z522,Z522⟩,Z1541,Z2383,Z3385⟩,⟨(R u7 Z716 7),Z1734,Z2594,Z3905⟩,⟨(R u84 Z1006 84),(R u101 Z1935 101),Z2800,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4030 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1062,Z2029,Z2843⟩,⟨⟨(R u71 Z361 71),Z4105,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1245 57),(R u101 Z2311 101),(R (R Z3205 u122 122) u125 125)⟩,⟨Z602,Z1581,Z2435,Z3545⟩,⟨Z783,Z1814,Z2700,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4048,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1122,(R u57 Z2067 57),Z2889⟩,⟨⟨Z440,Z4125,Z440,Z440⟩,(R (R Z1388 u89 89) u92 92),Z2346,Z3292⟩,⟨(R Z647 u69 69),Z1605,Z2482,Z3665⟩,⟨Z884,Z1867,Z2760,Z3953⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4065,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1163 71),Z2156,(R u57 Z2924 57)⟩,⟨⟨Z479,Z4146,Z479,Z479⟩,(R (R Z1495 u89 89) u125 125),Z2371,Z3321⟩,⟨Z696,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩,⟨(R u84 Z944 84),(R u101 (R Z1904 u69 69) 101),Z2786,Z3972⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4086,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1210,Z2251,(R u57 Z3112 57)⟩,⟨Z529,(R Z1551 u90 90),Z2392,Z3413⟩,⟨(R u7 Z723 7),Z1750,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3909⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z1939 101),Z2807,Z4012⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
