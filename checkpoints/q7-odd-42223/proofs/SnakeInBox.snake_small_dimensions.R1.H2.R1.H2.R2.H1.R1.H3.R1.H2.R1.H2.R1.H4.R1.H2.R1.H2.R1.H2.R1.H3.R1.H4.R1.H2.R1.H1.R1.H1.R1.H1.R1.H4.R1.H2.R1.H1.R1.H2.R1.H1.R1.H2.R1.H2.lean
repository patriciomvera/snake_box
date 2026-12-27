import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 155653) (lf 125905692565667) (lf 1925325) (lf 7986667575)) (node (lf 1216014783430770704) (lf 792728653582860428) (lf 53332287348809) (lf 3178789)) (node (lf 118209782210711) (lf 12282388627) (lf 141302345441441) (lf 1695879)) (node (lf 53330676293663) (lf 4228309023) (lf 876587) (lf 12080242740))) (node (node (lf 1409359877) (lf 30239724216359) (lf 1712335) (lf 141304358756543)) (node (lf 5436088337) (lf 11745452199) (lf 778331) (lf 3342661)) (node (lf 972865490711134344) (lf 531458844581576742) (lf 15772475619) (lf 117657945423896)) (node (lf 123705863954589) (lf 1581121) (lf 16040943847) (lf 139650191573046))) (node (node (lf 1122313) (lf 6715398561535624495238) (lf 1522266157846519826) (lf 3195139)) (node (lf 1812127763) (lf 11215841098488869093392) (lf 1826911) (lf 3178845)) (node (lf 103364831715482) (lf 12953493673) (lf 1892455) (lf 125354795368476)) (node (lf 1335331) (lf 9445602264933595480224) (lf 140753462165680) (lf 15436636262))) (node (node (lf 1206980094371930116) (lf 3020251171) (lf 52232641372183) (lf 3244303)) (node (lf 10182836931262867980292) (lf 12953460881) (lf 140202699612375) (lf 3285391)) (node (lf 10805829787) (lf 106115557073053) (lf 57731273498665) (lf 98967589650476)) (node (lf 29140078338083) (lf 1468229558850879559) (lf 2056403) (lf 15436734566)))) (node (node (node (lf 1106053) (lf 125905692598437) (lf 1925315) (lf 16577781975)) (node (lf 1695889) (lf 3288719403) (lf 48934106505241) (lf 3227943)) (node (lf 7896026205551422750854) (lf 3557179412) (lf 1153045214564843680) (lf 15436144742)) (node (lf 35736342732817) (lf 69823216672815) (lf 16040943787) (lf 125356405981236))) (node (node (lf 4630683653) (lf 56628540203047) (lf 1712209) (lf 9445881521099734106302)) (node (lf 10805715085) (lf 16040452263) (lf 6376087579) (lf 3162443)) (node (lf 120407194837147) (lf 12819292339) (lf 1876069) (lf 139648178307096)) (node (lf 106113677893785) (lf 35738289045536) (lf 16040911023) (lf 13893107776))) (node (node (lf 22541666230281) (lf 22542605918217) (lf 14698602707) (lf 3285391)) (node (lf 10403111059) (lf 106114751783081) (lf 53332690001951) (lf 3244383)) (node (lf 1302559) (lf 105565331554472) (lf 4353900032388126785574) (lf 98967321215016)) (node (lf 6644080675) (lf 1859779) (lf 140753059315888) (lf 14362001480))) (node (node (lf 112710479126669) (lf 129204361732267) (lf 4353854988144777674774) (lf 3178773)) (node (lf 30238650343447) (lf 434227) (lf 9371954918371161129118) (lf 3187075)) (node (lf 10671579287) (lf 103915929829532) (lf 7047258185) (lf 11543314476)) (node (lf 55528357437477) (lf 40136939708425) (lf 1728691) (lf 125358687682646)))) (node (node (node (lf 1204359) (lf 99517413499013) (lf 14027432077) (lf 17114816731)) (node (lf 1695903) (lf 4228243499) (lf 6510288921) (lf 3326251)) (node (lf 48929945346069) (lf 12148170917) (lf 7181475939) (lf 94568200896536)) (node (lf 53328528744465) (lf 140200686117047) (lf 876589) (lf 13087719478))) (node (node (lf 11074117765) (lf 96218610196643) (lf 15101206733) (lf 9408965512754617893054)) (node (lf 14027071633) (lf 26941189365801) (lf 14967070875) (lf 3293515)) (node (lf 1286173) (lf 105015642742935) (lf 468429893160960036) (lf 100066027552796)) (node (lf 123708011454621) (lf 12953575585) (lf 9372022478413690945710) (lf 126456722931776))) (node (node (lf 9740061028098951421956) (lf 468400752277372964) (lf 1769682) (lf 3178761)) (node (lf 15944596496403) (lf 97318390276241) (lf 105784551419033653416149022) (lf 3228003)) (node (lf 6375612447) (lf 105565197238424) (lf 9076870068535266394278) (lf 11274879016)) (node (lf 11476967587) (lf 178127595151364) (lf 811059) (lf 17046683720))) (node (node (lf 112711552966797) (lf 128654538793122) (lf 122609976533143) (lf 3211543)) (node (lf 47832447049751) (lf 3691405347) (lf 6510338081) (lf 11275395112)) (node (lf 14966579351) (lf 4362592287) (lf 15638257893) (lf 123156845821996)) (node (lf 29140078338053) (lf 3837319128084159971336) (lf 974951) (lf 126458870415456)))) (node (node (node (lf 1597603) (lf 8412490009117514285188) (lf 663631) (lf 69826908110942)) (node (lf 2214731785) (lf 7449600047) (lf 123709622509721) (lf 3309873)) (node (lf 396330512580509704) (lf 34638307680279) (lf 13060772241828668530722) (lf 13087473688)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 69826438324327) (lf 117659958689846))) (node (node (lf 1122439) (lf 127005875314855) (lf 1728595) (lf 17248821441)) (node (lf 1543675923) (lf 26941055115281) (lf 794715) (lf 3162451)) (node (lf 88521223397517) (lf 12282405017) (lf 127558718603428) (lf 10469629980)) (node (lf 7084274890716363292816) (lf 12953460897) (lf 16040730801) (lf 1695939))) (node (node (lf 684626317392527492) (lf 15637749897) (lf 1761367) (lf 3195149)) (node (lf 29139004497941) (lf 11879686289) (lf 140202833862875) (lf 3244397)) (node (lf 4228112407) (lf 3355787290) (lf 9076870067985174806694) (lf 123156577386536)) (node (lf 1351717) (lf 1026932878448541828) (lf 2023651) (lf 15034081376))) (node (node (lf 647185) (lf 3020251173) (lf 9076770979996205891734) (lf 3244315)) (node (lf 118207768879251) (lf 12282405043) (lf 123710025179297) (lf 12886007872)) (node (lf 18144022470681) (lf 69823350956087) (lf 128108541542568) (lf 100067638165556)) (node (lf 88255274414894044026257412) (lf 876635) (lf 8523800663) (lf 139653412798566))))) (node (node (node (node (lf 286725) (lf 125906229436579) (lf 1794255) (lf 17114783975)) (node (lf 1187975) (lf 846773498580123788) (lf 6510288983) (lf 3227941)) (node (lf 6715326495144419672198) (lf 1482805) (lf 1153045214564909264) (lf 14362402902)) (node (lf 18143888220177) (lf 8523341879) (lf 7449960547) (lf 13893009460))) (node (node (lf 2483101701) (lf 56628003282983) (lf 1695943) (lf 140204578824415)) (node (lf 5436219409) (lf 12819226795) (lf 745555) (lf 3211591)) (node (lf 1269787) (lf 531458844581576726) (lf 15504007331) (lf 123155503644696)) (node (lf 123705863954585) (lf 35738356162593) (lf 17114718443) (lf 13087801408))) (node (node (lf 22541666164741) (lf 8486322024707295297670) (lf 1761491) (lf 3227907)) (node (lf 3422740499) (lf 11215908654132681342992) (lf 53332690034775) (lf 3277149)) (node (lf 846764701413228684) (lf 12953493657) (lf 61029808136231) (lf 126454307012636)) (node (lf 2617548835) (lf 1614019) (lf 130857454665904) (lf 17047249022))) (node (node (lf 1206988891270258692) (lf 7181017131) (lf 4353854988144777773126) (lf 3260687)) (node (lf 1237015) (lf 7084346957107568115856) (lf 140202699612319) (lf 3309935)) (node (lf 10805829783) (lf 103915996946589) (lf 7047274569) (lf 100067101294636)) (node (lf 55528894275619) (lf 1468229559387799623) (lf 2056371) (lf 17046683727)))) (node (node (node (lf 1204357) (lf 99517145063557) (lf 1925339) (lf 16577781943)) (node (lf 1302663) (lf 3288719399) (lf 5973401625) (lf 3326247)) (node (lf 1253401) (lf 29140413874196) (lf 1153045214162190496) (lf 17046757502)) (node (lf 53328528777233) (lf 69823216672799) (lf 16846250155) (lf 126455917625396))) (node (node (lf 4630814725) (lf 10846928735012546469922) (lf 53331750363153) (lf 9445881521099733975230)) (node (lf 14026940557) (lf 16040583343) (lf 6107586587) (lf 3195211)) (node (lf 120407060603027) (lf 12282388647) (lf 6778806309) (lf 92369446043676)) (node (lf 123705863938201) (lf 4362469408) (lf 17114718383) (lf 117660629778496))) (node (node (lf 40133852274697) (lf 26940786663433) (lf 14430134419) (lf 3293443)) (node (lf 12013756563) (lf 11879702697) (lf 69825498701855) (lf 3277151)) (node (lf 2214846491) (lf 105565331554456) (lf 4353927054535982366758) (lf 100066832859176)) (node (lf 2886000675) (lf 1613893) (lf 974947) (lf 15033172040))) (node (node (lf 112711552868493) (lf 129204227498147) (lf 122610110881991) (lf 3195157)) (node (lf 47830836387863) (lf 3557187619) (lf 9371950412022486253726) (lf 3219847)) (node (lf 12819095707) (lf 1564735) (lf 7047258153) (lf 11543371820)) (node (lf 29139809902597) (lf 3837319128084159971396) (lf 1126035161941164210) (lf 126458199326806)))) (node (node (node (lf 1335431) (lf 125906229502117) (lf 13758931085) (lf 139654822969562)) (node (lf 1695919) (lf 7449468971) (lf 5973286937) (lf 3178801)) (node (lf 18143619768329) (lf 12685058213) (lf 6778806307) (lf 98966247473176)) (node (lf 53330676293657) (lf 140200686117039) (lf 827437) (lf 12214403126))) (node (node (lf 13221601413) (lf 100616656707747) (lf 14027432081) (lf 17249067233)) (node (lf 14027202705) (lf 35737416622125) (lf 14698569883) (lf 3342667)) (node (lf 2214830107) (lf 9076653868811560468630) (lf 125909316706469) (lf 105563585773596)) (node (lf 123705863905425) (lf 17248559295) (lf 17248936169) (lf 139650862661696))) (node (node (lf 9740205143287027277828) (lf 468396903785332744) (lf 14497235140) (lf 3211529)) (node (lf 29138736029715) (lf 11879686313) (lf 105785658228184424664121374) (lf 3309923)) (node (lf 2080595991) (lf 4161159210) (lf 8781695141208057757862) (lf 11274936360)) (node (lf 11476983971) (lf 15369609413) (lf 679987) (lf 14362001487))) (node (node (lf 918820095555379332) (lf 1417261) (lf 9076798002144061571270) (lf 3227927)) (node (lf 10256632915856673923090) (lf 3691405331) (lf 6510223393) (lf 11543830572)) (node (lf 14966841503) (lf 8523358271) (lf 128108608659625) (lf 125355869110316)) (node (lf 55528894341157) (lf 3837319128084159954952) (lf 974935) (lf 139653010145376)))) (node (node (node (lf 873787397950718084) (lf 1368103) (lf 647239) (lf 69826908110910)) (node (lf 3288473609) (lf 11879702695) (lf 15101272217) (lf 3350935)) (node (lf 396334361072549896) (lf 30239992635415) (lf 15504023779) (lf 10201137176)) (node (lf 87046201075363972919820304) (lf 864796144030826654) (lf 69826438291503) (lf 123157516910646))) (node (node (lf 1237127) (lf 100617059360931) (lf 6107619411) (lf 141304291655872)) (node (lf 1812111379) (lf 35737416605713) (lf 745501) (lf 3227987)) (node (lf 103914654638235) (lf 12953510057) (lf 1044961022799544484) (lf 13892812828)) (node (lf 8264866511433774596240) (lf 17248559281) (lf 17248886961) (lf 14362894422))) (node (node (lf 756683911430455428) (lf 8560081976655523119240) (lf 52232641470535) (lf 3244301)) (node (lf 29138736029701) (lf 106114751733905) (lf 123710025195679) (lf 3342701)) (node (lf 6375596055) (lf 34088216248346) (lf 1908841) (lf 125355600674856)) (node (lf 24741763391523) (lf 1630279) (lf 2023635) (lf 15301640271))) (node (node (lf 385055) (lf 3288703013) (lf 9076798002144061472918) (lf 3326235)) (node (lf 118209782161559) (lf 12148170915) (lf 123710025113761) (lf 1597575)) (node (lf 35736342749213) (lf 69823350956079) (lf 1925227) (lf 105565196386356)) (node (lf 99517145063587) (lf 181426532859982) (lf 8523800631) (lf 99517145063587))))) (node (node (node (node (lf 286739) (lf 99517413531813) (lf 1925327) (lf 17114783959)) (node (lf 1302673) (lf 846773498580074636) (lf 53332287348761) (lf 3326245)) (node (lf 7895918115861830975622) (lf 29140480991253) (lf 1013431976446263456) (lf 15033491552)) (node (lf 35736342732825) (lf 8523341871) (lf 7449960491) (lf 117659824472116))) (node (node (lf 4630585349) (lf 56628540153895) (lf 1827023) (lf 140203773386943)) (node (lf 2951695242168969035784) (lf 16040452267) (lf 745499) (lf 3227975)) (node (lf 10404368998033204142098) (lf 531454995955236886) (lf 15772442787) (lf 125354526933016)) (node (lf 123708011454623) (lf 4362584112) (lf 16040943791) (lf 12885491776))) (node (node (lf 40133852209157) (lf 1384489) (lf 1794259) (lf 3252619)) (node (lf 5570224147) (lf 106114751783085) (lf 69825498701915) (lf 3342685)) (node (lf 103364630364300) (lf 12148088985) (lf 4353927054535982596166) (lf 139648446742556)) (node (lf 2885984291) (lf 1630403) (lf 140753461969072) (lf 647240))) (node (node (lf 86321394720901) (lf 10994736874783114616866) (lf 4353854988144777773078) (lf 3293455)) (node (lf 30238247673875) (lf 1466419) (lf 140202699579551) (lf 3342703)) (node (lf 12819112095) (lf 105565801316524) (lf 7047274537) (lf 105564659515436)) (node (lf 29140078370853) (lf 963883583311200390) (lf 1859795) (lf 17047347326)))) (node (node (node (lf 1335429) (lf 125906229469349) (lf 1053962173398220994) (lf 16577650871)) (node (lf 1433735) (lf 4228259887) (lf 6510288969) (lf 3195179)) (node (lf 18143619768341) (lf 3557064724) (lf 1859683) (lf 85772107743256)) (node (lf 53330676293661) (lf 106115691372719) (lf 1126030764498763946) (lf 139650057355316))) (node (node (lf 9463472261) (lf 10847144907794660253730) (lf 1513254010252492816) (lf 9445881521099197104318)) (node (lf 14026940553) (lf 8781505959783715651750) (lf 14967070931) (lf 3244363)) (node (lf 119857371906203) (lf 12819292327) (lf 7047258149) (lf 94568469331996)) (node (lf 106113677893777) (lf 12953575613) (lf 140203773485287) (lf 123158187999296))) (node (node (lf 40134926016521) (lf 26940786647049) (lf 14564352197) (lf 3326211)) (node (lf 14161240211) (lf 12953460911) (lf 69825364451415) (lf 3318163)) (node (lf 2214846487) (lf 100067639099544) (lf 4353927053985891008550) (lf 105564391079976)) (node (lf 3615787041520735256611) (lf 55530236715013) (lf 974899) (lf 15301640264))) (node (node (lf 95118293049477) (lf 95669055742114) (lf 122610110881943) (lf 3227925)) (node (lf 47832447000599) (lf 3557187603) (lf 1843297) (lf 10201653272)) (node (lf 14966579355) (lf 4362592311) (lf 57731139051561) (lf 13892943916)) (node (lf 55528894308389) (lf 3837283095438648967176) (lf 2023543) (lf 139652339056726)))) (node (node (node (lf 1335443) (lf 125905692565637) (lf 114362968211596) (lf 2089087)) (node (lf 927837191354318982) (lf 4228243495) (lf 15101272279) (lf 3211569)) (node (lf 18143619751945) (lf 103366241173668) (lf 7181492323) (lf 100065759117336)) (node (lf 53330676293649) (lf 140200686117023) (lf 200118230614060) (lf 12214460470))) (node (node (lf 13221798021) (lf 127004935774371) (lf 15101206673) (lf 17249067201)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 16846119067) (lf 3178833)) (node (lf 1946378261) (lf 12953510069) (lf 128108474179749) (lf 13087506460)) (node (lf 123708011454617) (lf 12953559217) (lf 16040927441) (lf 1597512))) (node (node (lf 9740205152083120300036) (lf 468400752277372936) (lf 1720516) (lf 3227913)) (node (lf 29139004465171) (lf 106114751766673) (lf 105785658223678075989245982) (lf 3342691)) (node (lf 4228112411) (lf 4161159194) (lf 9076843046387410583718) (lf 13892911144)) (node (lf 12013854883) (lf 13758931077) (lf 64877763379250) (lf 14362992726))) (node (node (lf 918828891648401540) (lf 26941055131685) (lf 8191327264458147414166) (lf 3277079)) (node (lf 10256777031044749778962) (lf 417827) (lf 436900846807679008) (lf 12080701492)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 15638257833) (lf 126455380754476)) (node (lf 55528894275589) (lf 745551) (lf 974903) (lf 126459138850916)))) (node (node (node (lf 1089541) (lf 30239321546787) (lf 778319) (lf 69826907979838)) (node (lf 5435957257) (lf 12819243183) (lf 123159866687640) (lf 3178821)) (node (lf 396334361072533512) (lf 34638307581975) (lf 15772459235) (lf 10201194520)) (node (lf 88521357631641) (lf 1144019871287591070) (lf 13503516619794991923246) (lf 125356540198966))) (node (node (lf 1368199) (lf 127005875298467) (lf 5839151123) (lf 3162371)) (node (lf 3422724115) (lf 35737416572945) (lf 794653) (lf 3277139)) (node (lf 103914386186381) (lf 12953510041) (lf 125909249589412) (lf 117658213859356)) (node (lf 8265006124671624773776) (lf 17248559265) (lf 15638077617) (lf 15033983072))) (node (node (lf 756688309476966532) (lf 1400875) (lf 52232641470487) (lf 3162383)) (node (lf 29139004465157) (lf 12953460905) (lf 140202833862871) (lf 3211631)) (node (lf 6375858207) (lf 106115557138605) (lf 7047274597) (lf 126455112319016)) (node (lf 29139809902627) (lf 56630687899719) (lf 2023603) (lf 15302516836))) (node (node (lf 647199) (lf 216197523944275980) (lf 9076798001593970114710) (lf 3178785)) (node (lf 100615985488019) (lf 12148170899) (lf 141302345441489) (lf 1105992)) (node (lf 35736342749209) (lf 69823350956063) (lf 909419) (lf 13087703092)) (node (lf 125905424130211) (lf 1695949) (lf 7986798679) (lf 125905424130211))))) (node (node (node (node (lf 141839281831940) (lf 95119098552453) (lf 1794243) (lf 17114783927)) (node (lf 1433745) (lf 1433647) (lf 5973401673) (lf 3211559)) (node (lf 7896026205551489900678) (lf 3557179428) (lf 1153045214564909216) (lf 15301927012)) (node (lf 53328528777241) (lf 8523341855) (lf 16846282987) (lf 123157382692916))) (node (node (lf 2483200005) (lf 56628540137507) (lf 1958095) (lf 9445881521099734106334)) (node (lf 9731940489) (lf 12819226791) (lf 6376087635) (lf 3342663)) (node (lf 87421711769747) (lf 531458844581478422) (lf 8634112179769926238370) (lf 126454038577176)) (node (lf 88521223381137) (lf 4362584096) (lf 17114718439) (lf 12885549120))) (node (node (lf 40134925950981) (lf 26940786663461) (lf 1728659) (lf 3260675)) (node (lf 5570256915) (lf 11879702701) (lf 69825498701911) (lf 3211615)) (node (lf 103364831715468) (lf 12953395353) (lf 4353927054535982596134) (lf 94569274638376)) (node (lf 3422855203) (lf 1728707) (lf 1153052362061512880) (lf 1695816))) (node (node (lf 95118293082253) (lf 96218878664867) (lf 4353827965996922093590) (lf 3326223)) (node (lf 47830433718291) (lf 3691421747) (lf 8265145767599913156766) (lf 3252619)) (node (lf 14966595743) (lf 105565801250972) (lf 57731273269289) (lf 13087637548)) (node (lf 24741763391493) (lf 1035941177349128326) (lf 1859763) (lf 123159664394326)))) (node (node (node (lf 1597573) (lf 125905424130181) (lf 14027432133) (lf 17114816747)) (node (lf 1433759) (lf 7449485359) (lf 53332287234073) (lf 3309867)) (node (lf 13745439023113) (lf 12685058227) (lf 6913040483) (lf 92369177608216)) (node (lf 35736342700049) (lf 106115691372703) (lf 876645) (lf 105565330604086))) (node (node (lf 13221568645) (lf 10847144912193109418018) (lf 1513262256791076880) (lf 9445881518900173848766)) (node (lf 11879587985) (lf 1450033) (lf 16846151899) (lf 3260747)) (node (lf 119857371898002) (lf 12819292311) (lf 6778560549) (lf 98966515908636)) (node (lf 123705863938193) (lf 12953575601) (lf 140203773452463) (lf 125357211287616))) (node (node (lf 40134926082057) (lf 216195324652584968) (lf 14497235140) (lf 3350935)) (node (lf 945853788618670227) (lf 106114751766697) (lf 69825364418591) (lf 3342687)) (node (lf 4228128799) (lf 105565331456152) (lf 9076870068535266394310) (lf 13087604776)) (node (lf 11208532131) (lf 178125716103172) (lf 811091) (lf 15435874376))) (node (node (lf 112710479093893) (lf 128654538801323) (lf 119311441649815) (lf 3277077)) (node (lf 47832446984211) (lf 450611) (lf 6510338129) (lf 10470088732)) (node (lf 12819095703) (lf 4362592303) (lf 7047028777) (lf 117659287601196)) (node (lf 55528088969221) (lf 3837319124235667931144) (lf 1040503) (lf 125359358771296)))) (node (node (node (lf 1597587) (lf 125906229436549) (lf 1695823) (lf 69826438225983)) (node (lf 1187857) (lf 7449468967) (lf 14564384921) (lf 3244337)) (node (lf 396334361072549908) (lf 1499191) (lf 6913024035) (lf 105563317338136)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 1957999) (lf 13893025846))) (node (node (lf 882795696314450053) (lf 127005338443943) (lf 1008921229322190992) (lf 141304358772929)) (node (lf 1204243) (lf 35737416605737) (lf 1126021967331868826) (lf 3211601)) (node (lf 2214830101) (lf 12282405033) (lf 127558718603460) (lf 10469572636)) (node (lf 123708011454609) (lf 141300197728433) (lf 16040927409) (lf 1597519))) (node (node (lf 92919001325701) (lf 468400752277356552) (lf 1769668) (lf 3178765)) (node (lf 15944596496389) (lf 12953460909) (lf 123710025195735) (lf 3178861)) (node (lf 6375596059) (lf 4161093658) (lf 9076870068535266164902) (lf 117659019165736)) (node (lf 8338730055520019054755) (lf 15369543813) (lf 2056439) (lf 15033172047))) (node (node (lf 253969) (lf 3288703019) (lf 9076798002144061571222) (lf 3195163)) (node (lf 10256777044239291965458) (lf 417811) (lf 123710025179345) (lf 12214919222)) (node (lf 1318945) (lf 35738356211743) (lf 15638241449) (lf 139649520484396)) (node (lf 88255274378863047984037892) (lf 876623) (lf 8523800679) (lf 139653278580836)))) (node (node (node (lf 872488965) (lf 56627600613411) (lf 909391) (lf 572022031244836926)) (node (lf 3288604689) (lf 16040468655) (lf 1794139) (lf 3227973)) (node (lf 14563942553) (lf 279253416822489110) (lf 15369789603) (lf 13892780056)) (node (lf 106113677910173) (lf 1144019320927797406) (lf 13503584176538449985582) (lf 126456051843126))) (node (node (lf 1630343) (lf 127005875364007) (lf 6107586579) (lf 3187075)) (node (lf 5570207763) (lf 11215908654132681343016) (lf 191321466421276) (lf 3342675)) (node (lf 87971467575436) (lf 12282306713) (lf 127558718357668) (lf 123155772080156)) (node (lf 8265006124671624741008) (lf 141300197630113) (lf 140753462165712) (lf 15302418532))) (node (node (lf 756688309946753158) (lf 3154485291) (lf 47834326425623) (lf 3211535)) (node (lf 10182728842672787832836) (lf 11879653521) (lf 140202833862815) (lf 3244399)) (node (lf 3468267126628559306774) (lf 106115557138589) (lf 57731273498697) (lf 139649252048936)) (node (lf 55528088969251) (lf 1468220762757857351) (lf 2056419) (lf 15435874383))) (node (node (lf 647215) (lf 846773498580123812) (lf 1777753) (lf 3244321)) (node (lf 118209782145171) (lf 12282388643) (lf 123709622460577) (lf 1105999)) (node (lf 53328528793625) (lf 4228309039) (lf 876643) (lf 12080185396)) (node (lf 99517413499043) (lf 1794253) (lf 7986798647) (lf 99517413499043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fee24184910e41 0x1ff63f384870f95 0x1ff4241848d0f91 0x11942e983228ffb) (w 0x3c426483770fff 0x151c2e883209003 0x102400d4803844a 0x1f3c11c87508813)) (q (w 0x252402c55d0ad6 0x15e2403c1af0342 0x1a4a404c2050426 0x204160865d0dd2) (w 0x1c327864c9017 0x10d416f85c6901b 0x204615783a4901f 0xfec32186e70d59))) (q (q (w 0xb9c1844813800e 0x205e1748306902b 0x1c321c6450c85 0x1904375865e8c8b) (w 0xe9a40cc0070102 0x10d4284481b831a 0x207e0c983a6903b 0xa1414181d104e1)) (q (w 0x2086174830883a3 0x200a411c1ed060d 0x84c29c48038bfe 0xd4c13b83a4904b) (w 0x20a61128320904f 0x20ae0d281b70129 0xc1a416c1d30485 0x764183482f83ca)))) (q (q (q (w 0x20432786669063 0xa12419c6a70ccf 0x2b412d483580ce 0x20e61778324906f) (w 0x17fc2a385d10649 0x197437486509077 0x1f3a02ac08100aa 0x111c22846518aca)) (q (w 0x20fe2218472907b 0x151a420c48b0f91 0x130430c4843844a 0x211e0c283aa908b) (w 0x21260b480c90205 0x11e2425c12306a9 0xf2c229484d8886 0x197c37586aa909f))) (q (q (w 0x1872428c08107f6 0xd143a648538706 0xb742e048558686 0x1ebc0da87ee90af) (w 0x216e22380ce90b3 0x2176287855d0a61 0x1d92346c6eb0d19 0x19da42fc2d305ba)) (q (w 0x218633886778dd6 0x114a431c60508ed 0x6d409048658bca 0x21a6222845090cf) (w 0x252164c2c90129 0xc820b2c29d02ca 0x21ae2fa829d85ce 0x21b61c886070c51))))) (q (q (q (q (w 0x96a185c2e70615 0xde430d42318462 0x21c60ff831490df 0x252439c51b0a6d) (w 0x114243ac393072a 0x143429848778bca 0x21ee263861c90f3 0x482327c64f0d65)) (q (w 0x110c228487d8356 0x22061c187b290ff 0x220e26e86050c55 0x2216177836d06a9) (w 0x14e2443c6ab07f5 0xe0c19148898a3e 0x6ac3d6488b8bf6 0x173430e488d8352))) (q (q (w 0xb40538058911f 0xfaa016c25b067e 0x13a2053c3ef013a 0x1902448c16d0962) (w 0x1aa41fd48938dd6 0xb3404a463f8c7e 0x177c314489585c2 0x169c11c8550912f)) (q (w 0x226e16580949133 0x142a44ec3790749 0x11ca44fc639036a 0x153a450c4d70892) (w 0x14ea451c5a10a42 0x1152452c20f07ae 0x1ba433448a7888a 0x19a600380df0c7a)))) (q (q (q (w 0x22a6112856704a5 0x22ae2b0822504a1 0x20ba414c5ff1051 0x124c08c48ad85d2) (w 0x5a409748af809e 0xa840e982709163 0x8841bf83209167 0x22de0388284916b)) (q (w 0x19261fd86490d5d 0x79c12b46af8d86 0x22e61e9853c8d87 0x50245dc5730a71) (w 0x17c43fc48bd825e 0x2306027811c917f 0x32445848c3830e 0x23160c283a69163))) (q (q (w 0x1e82463c6ad07f5 0x15c429c48c98bea 0x233610983149197 0x4ba467c18d0755) (w 0xadc1d548d182da 0x2356287854491a7 0x230a32fc65f0101 0xb1404a48c3891e)) (q (w 0xf742a448d785aa 0x3b4300832291b3 0xc2e0f6830a91b7 0x237607480e51031) (w 0x204a46fc2e7060d 0x1562470c5150a2e 0xdb41d348e38bca 0x239e21583f091cb)))))) (q (q (q (q (q (w 0xc92474c5db089d 0x36418448eb85ce 0x1ace35983fa91db 0x115422b84430939) (w 0x180c2d3854e91df 0x1956373865491e3 0x1a7a479c0ed0231 0x173c231469f8dce)) (q (w 0x1ba431e800691eb 0x10ec261846291ef 0x146c28e85b091f3 0x23f628d88f091f7) (w 0x154247fc5cd0611 0x18b22d7c2370b5e 0x252316c62f0bae 0xb22317c3970732))) (q (q (w 0x79446f42c985b6 0x1bc42b786fc85b7 0x21d426f862c9203 0x194632887509207) (w 0x19442b785630eb9 0x24162f086268ca3 0x241e0f981e50eb5 0x18b4484c36b1051)) (q (w 0x10943cb87550fc2 0xe3404a490b884e 0x38c232490d871e 0x22fe2f788be921f) (w 0x24461b585970c35 0x1632489c6d90b29 0xb141e0491584d6 0x208a162c875012a)))) (q (q (q (w 0x5dc1e0491785ce 0x17cc2fa87989233 0x247617388289237 0x1dca48fc1d90509) (w 0x17bc464492183da 0x169c44b88f09193 0x249623085489247 0x11ea331c6e10cc5)) (q (w 0x18a223ac4750bb6 0x2141cf447b8b5a 0x82429f4927810e 0x1974374867c9253) (w 0x65e04081970cfb 0x202495c5dd08f9 0x169c2e0467d8cfa 0x1334428492d8c6a))) (q (q (w 0x22c4090492f899e 0xb8421a85c49263 0x1c3c0f687249267 0x24de2d18628926b) (w 0x24e62f285e10b19 0xcca49dc0fb08e9 0xec01e870b0c0e 0xfec3278690927b)) (q (w 0x1aac37586dc8c9f 0x19e2348c3fb0b3a 0x190e09280070c86 0x1464326869b0da9) (w 0x4941ac464d800e 0xb6416380948d57 0x14242dc862c858f 0x1b5c2ca493f89be))))) (q (q (q (q (w 0x1aa61fd86a90dd2 0x7dc31e86e90d01 0x177c2a8463d800e 0x1b5e28f81d68d03) (w 0x5020b2c0af02c9 0x250e17489419096 0x1b424a2c26b04fd 0xfec28c86ad0dce)) (q (w 0x251e11282528d5b 0x1a4a4c5050fb1 0x176429e46418c82 0x253607683249297) (w 0xbb417581eb0c89 0x1c4498670929f 0x198e33180809127 0x151a4a8c4dd0a0d))) (q (q (w 0x10844a449538a1e 0xec4244949884a 0x224621288909093 0xf9a02ec03900b9) (w 0x109c2d843e7878a 0xf961e283e48b63 0x13aa273c42509cd 0xf2429344eb884a)) (q (w 0xf661e183d88a4f 0x90a274c42509d1 0xf41204243807a 0x20b6150882c8483) (w 0x40a083c03b020d 0xec08441038076 0x41601d81048213 0x17a21bc421086d)))) (q (q (q (w 0xe402c405f8072 0x16e01c805a80b3 0x10ba47dc42711f5 0x1074269442f8832) (w 0x134620e84d089a7 0x167226ac41d09a9 0x1064216459d883e 0x167e20f859e885b)) (q (w 0x222a402c5691009 0x180c2d7488b85de 0x1a4620f86908b5f 0x1a400c6011001) (w 0x192c00346478c8e 0x192e3308080800f 0x20232ec65d0101 0x1ac41fd40818cca))) (q (q (w 0x198635e844087f7 0x1102332c6b90881 0x1aec22046b18d7e 0x1ae636a85188883) (w 0x146235dc6d10a31 0x1ba432e45198da6 0x199637486648cbb 0x19aa32cc6eb0cb1)) (q (w 0x1bac320466b8dd6 0x1af637588868c83 0x19b2352c6e70d49 0x1b9c339466d8dce) (w 0x1a0e37386828ce7 0x1102344c6e70d11 0x1b9c35d44418dce 0x191e37086468d77))))))) (q (q (q (q (q (q (w 0x202003c6cd000d 0x1b341fd40818d9a 0x19ee34d867a87f7 0x1a2a342c69b0d09) (w 0xf2400d468b8d36 0xf0e1e1801a8793 0x6a1e3c3c70035 0x101c00d43c5878a)) (q (w 0x1a6e3db801a880f 0x6a35fc7b90035 0x1d9c00d46cd8f6a 0x1b4e3a7801a8da3) (w 0x6a36ac7c30035 0x1cd400d46e18f7e 0x1ba63e0801a8dcf 0x6a375c7bb0035))) (q (q (w 0x1e8c00d47358efa 0x1d9e3c8801a8e9f 0x6a38cc7190035 0x5c206401b8f7a) (w 0x3e007840c802f 0x103200cc0190819 0x106c1ef440d8df6 0xf8620d83e087bf)) (q (w 0x1afa1f1c41b07c5 0x108c1f346bf8e02 0xf9621183e487cf 0xf1237dc03d1059) (w 0x1bfc34d43c5807e 0x1036380840c8d37 0x1b42366c6fd0d99 0x1bc436946d18de6)))) (q (q (q (w 0x1b5638586d48da7 0x1b9a370c7070dc1 0x1c2437446e78dde 0x1bae38186ea8dd3) (w 0x1d3a377c6f50e69 0x1bdc3b347018df2 0x1c6637687188e6b 0x1ca00dc7050035)) (q (w 0xf0c22a47058066 0x154c2ec85568e9f 0x155e17383228aa7 0x1d9e39581ed0e81) (w 0x17523bec5e908a9 0x104c22a47918a26 0xbac17686448f47 0x1ede28e85ea8f6b))) (q (q (w 0x11d423b860907cd 0x1eee246871a8f73 0x124c3e547bd8922 0x1c823dfc7bd0e46) (w 0x1c6a3e0c4870926 0x1f423e0c7c11082 0x20b639487c38926 0x21063c984930e29)) (q (w 0x2524443c4830fa9 0x120c3f6494988fe 0x122c39149558fe6 0x1c623fdc7fb0fce) (w 0x1fca4abc01b0922 0x1c524acc7290922 0x1baa4adc79b0922 0x1f624aec7190916))))) (q (q (q (q (w 0x1f624afc7c7091a 0x18e41e04887910e 0x1a6c40c496185ae 0x16b4290858c92c7) (w 0x27c33386ce92cb 0xe940a884a109a2 0x17224b3c61d074e 0x142a4b4c4350c66)) (q (w 0x20624b5c4350c66 0x1784228496d8fae 0x5a4064810892df 0x1fbc2b587588213) (w 0xbbc12f835292e3 0x25d62fd832092e7 0x25de20d883307c5 0x25e610e81db04a5))) (q (q (w 0x237411082b104a9 0x25f610e88dc92f7 0x25ca4bfc6790249 0x1b2c268497386fe) (w 0x25f6110897c9303 0x260e00c80170dcd 0x1b424c2c2b70749 0x9924c3c0170032)) (q (w 0x1614003c0070d1e 0x5c00787009313 0x3c377498b8032 0x261a4c6c019002e) (w 0x10c1294987801e 0x98428b81cc931f 0x238e471847c839b 0x264602481910239)))) (q (q (q (w 0x264e26284cb10a1 0x15224cac21b04a5 0x17fc11285610a1e 0x192c35283e0932f) (w 0x21ee2fc887a87c3 0x1e624ccc3cb0a61 0x5c39a499b90f6 0x26763cb8019001e)) (q (w 0x267e0c981850e7d 0x21ea4c6c7831319 0x18fc35a49a186e6 0xdf4325442d885a) (w 0x79418649a386f6 0x24860f28920934b 0x262a4c1c00f1305 0x38c199498b8f52))) (q (q (w 0xdcc46249a78436 0x26ae1c3861c9353 0x3c00c80170da5 0x26be1b9861c935b) (w 0x26b24d8c5970aa1 0x132c4d549ad8eaa 0x107c20e86189367 0x26de33e819a936b)) (q (w 0x26e60a781510c39 0x3da4d5c15b1355 0x63c1d448939126 0x26ac08b49bb857a) (w 0x1b1c26849ab9372 0xad41b783a4937b 0x27061b883a6937f 0x190434349c382fa)))))) (q (q (q (q (q (w 0x10c0158256938b 0x106420e84f4938f 0xf1c1e485ea9393 0xc5417c834e9397) (w 0x273e28b8548939b 0x26124e8c04f04a5 0x84c3f749d386e6 0x8c12a49d58ee2)) (q (w 0x56408b49d784a2 0x276e3da88c693b3 0x27761c583890cbd 0x1de24efc36b0c51) (w 0x64c1d549e18bea 0x1240c1811c93c7 0x279e15c825693cb 0xc8a4f4c2b7108d))) (q (q (w 0x269c12a49eb8702 0x27b61178254934f 0x27be12b81c304a9 0x27c602181ef04ad) (w 0x192a4f9c51f0a79 0x25f419149f5831e 0x87412849f78642 0x24fc44a49f983b6)) (q (w 0x10c361493f8782 0x27ee4fc86450d87 0x21424fec4490bd5 0x84c3b149ff8ed6) (w 0x280e17e87349403 0xd52502c04f07e1 0xd743964a0782a6 0x1abc25f4a0986be)))) (q (q (q (w 0x282e02783ee8d5f 0x28360bf80e90235 0x283e3f786330fed 0x284639f83630ee1) (w 0x284e15e818f0755 0xb0a50ac09f0239 0xe0c1ad4a178d32 0x286e1c1861a9433)) (q (w 0x20a250ec5ef135d 0x3dc08d4a1f85de 0x1a6416189ee9443 0x288e32f80810c82) (w 0x197c512c1dd0c81 0x34c06d8a24944f 0x284c41083070cbe 0x289617489bf1386))) (q (q (w 0x1542514c2ef1431 0x28ae3058523047a 0xe92516c68d0cbd 0x278a517c2b506f6) (w 0xc7412a4a31856e 0x231c28986449467 0x168c30786268a27 0x28de2e78548946b)) (q (w 0x27ae17780e913d5 0x1a4245ac2ef1169 0x52c1aa4a39851e 0xa5c14782508297) (w 0x1e4617a87909477 0x28f634686dd0b39 0x52e1b8814b074d 0x20d251fc067028d))))) (q (q (q (q (w 0x146c41242d585aa 0x20d63eb8850904b 0x192a520c075028d 0x1752521c38106fe) (w 0xd8c18a4a458b06 0x292610b86d0948f 0x292e39783610ec1 0x1604092867b0d65)) (q (w 0x304526c35306aa 0x131c30c4a4f86aa 0xd841e04a518bf2 0x17ec30e4a5385ae) (w 0x89412a4a5586f2 0x165c4ef832094af 0x277e2ff82250a8e 0x126c52cc4dd107d))) (q (q (w 0x10cc2e24a5b8c0a 0xbcc320443385b2 0x39c40c4a5d85e2 0xc041e14a5f81d6) (w 0x10f44094a6185fe 0x35c08e4a638876 0x13642834a658086 0x29a60ea824094cf)) (q (w 0x1142535c4310a15 0x29be24d8a6d8bd2 0x1514111883307bd 0x1a9446348338a8e) (w 0x7ac5134a7187be 0xb9c1bc8322944f 0x226e16f889a94e7 0x29d632086a307bd)))) (q (q (q (w 0x191c0ac867501e9 0xe9a53bc3250642 0x29ee1bb8a798302 0x1ee253ec04f07e5) (w 0x155253fc0e30982 0x8944a64a818a36 0xea60c983a89507 0x1512542c80d0d41)) (q (w 0xa7c2d84a8787ba 0x119214fc5c90b7e 0x3b424288db0ba6 0x2a2629085ea890b) (w 0x118c545c5cf0a89 0x2a3e0718474951b 0x1ed2548c443089d 0x130427a4a93879a))) (q (q (w 0x18cc44b8558952b 0xc5244bc6030b4e 0xa43344a9783b2 0x2a6e33980f29533) (w 0x3ca54ec3dd07e1 0x1b41424a9f8172 0x253c1844207840e 0xf2c22a494f861a)) (q (w 0xdec1be88509543 0x2a962c788c69547 0xc22553c2a90c59 0x192c32087b501a6) (w 0x36c3da4aa98cbe 0x2ab618683071557 0x2142557c0d90619 0xeaa261c4c90986)))))))) (q (q (q (q (q (q (q (w 0x2142558c2bd032a 0xeac53d8375032a 0x91c1834ab3874a 0x12e44634ab58642) (w 0x2ae62be8812956f 0x2ad61738ab50749 0x237432f8a5d0649 0x9540f781df057a)) (q (w 0x2aee1bb837504a6 0x119a519ca330235 0x297432f4abd8ba6 0x119c2e98324957f) (w 0x17fc076848907ba 0x2b0e21b85c89583 0x2062562c2490231 0x134a563c221043a))) (q (q (w 0xf742344ac98d8e 0x1acc2c882c09597 0x199c32e86930972 0xc1a349c37506ee) (w 0xb4c2e04acd8386 0x22542db8902959f 0x137c04a490385c2 0x2b462e2862d086a)) (q (w 0x118a569c129096d 0x26427a4ad5946e 0x5cc314409d813a 0x2b5e2d386030c4e) (w 0x2b662c884b91565 0x2b6e26e86330c4d 0xf4247ec57111f9 0x143429e4add804a)))) (q (q (q (w 0x2b860cf809495bf 0x154245bc2d3116d 0x2b82571c5a10a42 0x15c44124ae1835a) (w 0x2b960f982c0904b 0x2b92573c1e30c89 0x17442984ae583da 0x3541844ae9860e)) (q (w 0x2bb62e8882295d7 0xfcc1f6848707c5 0xa3c145854687db 0x2bc6344864a95df) (w 0xf3a579c17109cd 0x21b257ac8f70d3a 0x12ec5524af78b46 0x35406e82eb0c8a))) (q (q (w 0x2132552c30d060e 0x2be607d860d092e 0xc92289c5110a25 0xd741a74ac5958a) (w 0xb5c1424afb862a 0x7943a54afd939a 0x20a446d872695ff 0x1814482847c9603)) (q (w 0x24162118425084e 0x27f6308860513f9 0x2c0e15182a703ad 0x2c16027848f0239) (w 0x155239dc73b1305 0x146c10781fd078a 0x2c1e17f83c49307 0x2c2626c86110c55))))) (q (q (q (q (w 0x2c2e06d80450239 0x2062082c1690209 0xe8c1a981c50512 0x10943134b0d832a) (w 0xbf43804b0f884e 0x2c4e28685d49623 0x2c561c985ab0c51 0xdec58bc59b0c35)) (q (w 0x3240824b198bee 0x41651b84668193 0x115251bc44708a9 0xf5c4528b1b8bca) (w 0x7ec10583c6963b 0x1cc41b08762963f 0x2c8e1e688129643 0x2ada592c42b07e5))) (q (q (w 0x143c46c4b278b1e 0x10ac27a455f8abe 0x112c07f847c91b3 0xf9601f83e49653) (w 0x1bba540c5731501 0x29c2377c2ff0602 0x2a02538c4c7098a 0x14e2595c2390c16)) (q (w 0x2a2c2334b2d8bb2 0x2cbe2ed84509517 0x1f9400c80170da9 0xf340fa85309663) (w 0x13402388189667 0x2b061128ac0966b 0x19a250fc36d143d 0x10c55f4b378042)))) (q (q (q (w 0x3c5984abf8092 0x6543254b318fca 0x2ce61d283ab06de 0xf9a4a2c2011289) (w 0x104c38243e7807e 0x261e3b689868e0b 0x292a4b2c60f12c9 0x18345944a4b9412)) (q (w 0x2cee24d8b2e9653 0x291a16ac36105a9 0x146c4654b3d85fa 0x2b6e3028ada9197) (w 0x73258ac6351629 0xba447641cd85ea 0x248e301892291db 0x21424c1c5731305))) (q (q (w 0x1f8c42847398e72 0x240e2dd8902967f 0x2a2a538c41d14e1 0x10744c94a8b8bfa) (w 0x24be20e892e9327 0x1ffa242c6010909 0x107426147ff8c02 0x2d0624788e68987)) (q (w 0x2b4249fc639127d 0xfc2a94ad18c66 0x12c5a04b43807a 0x2d162f285369683) (w 0x23724d8c21b1361 0xbc40f782bd056a 0x20a419388a904aa 0x2d1e11285ff009e)))))) (q (q (q (q (q (w 0xc92539c5fb14e5 0x2d2617385ff044a 0x17fc0278abb168d 0x223c4144abb844a) (w 0x66633e8198968f 0x19f60f581dd0c89 0xc341838aab164d 0x2d2e25c88509557)) (q (w 0x164c3b14b4d8b1e 0x198c33a80f6969f 0x47405c80f696a3 0x1940a34b538236) (w 0x10dc2e24b55835a 0x24de307893696af 0x156c1e58a7d0f25 0x13c3c94a7d8852))) (q (q (w 0x2d6e04086e296b3 0x6445aec0490235 0x187414c861896bf 0x1644500879c96c3) (w 0xbec5014a018b1e 0x18d42d1862c9407 0x2d963be831496c7 0x1d2c5b288ad0ef1)) (q (w 0x1d8c1e082dd16cb 0xd64130864496cf 0xc2406984b9118e 0xd1c3bc871505d2) (w 0x18e43cd8b650682 0x5ac4ce857b16ce 0x48c3b187950252 0xcc018801d0282)))) (q (q (q (w 0x102c0974b65828e 0x11525b3c00b0282 0x5045b3899d0966 0x1d45b281470066) (w 0x33422a4b65828e 0xf743c940cd825e 0x29445b085910d22 0x1e6426384b908c6)) (q (w 0x10e422b844308fe 0x1e843cd88c908aa 0xc525b3c6350c72 0x1de43ce8b698406) (w 0x11542f488ad0b26 0xf0416e874b0ec6 0x49c0b5873516ce 0xffc0a08763019a))) (q (q (w 0x51c5b2806f0826 0x2d962d185c4819b 0xf04260836b0c39 0x2d9e1708639103a) (w 0xba41ac8279060d 0xe1412f835696d7 0x26cc2c884b910a2 0x25c3b187951192)) (q (w 0x18540a08123019a 0x23245b3425f8f36 0x97e30a80cd04be 0x1e725b3cb6b0ec5) (w 0x280c18a8203169e 0x1cd40918b670ef2 0x3340a08b550256 0x2d3c5b2899c969f))))) (q (q (q (q (w 0x2ac12f87a10c6a 0x334170814700d2 0x994250864e819b 0xd5c447858f05ea) (w 0x84c523425f86aa 0x97c501879d0c9f 0x1e84143814700da 0x5ac51f82c5012a)) (q (w 0x1bdc3cb87950766 0x97a162c0cd04e6 0xd5c30d879d0526 0x1b45018a470426) (w 0x18d40a387a11192 0x334139879514a6 0x97c162814084bf 0xa442e822e84bf))) (q (q (w 0x2dc07082530006 0x19b434489910092 0x2adc428856b0e6a 0x280435481d903fe) (w 0x12e40368a03148e 0x1d2c1c38385028e 0xd043d0871512b6 0x294c3cd86350686)) (q (w 0x1e5412f836b12c2 0x33418182730262 0x9fa12fc1410246 0xd64183825d03b2) (w 0x97c3bc82e905ae 0x3360a08123019a 0x23ba12fc5a90f3d 0x1c542e285c114fa)))) (q (q (q (w 0x15dc3ce42c592b6 0xd5e1818593069a 0x7844adc645156d 0x29f61eb877c9403) (w 0x164c18a879d1406 0x280c0368afc969f 0x2d3c3b181a915f6 0x2d5a57ec0cd0682)) (q (w 0xd3445b827f054a 0x67c44a81ad15c2 0x6c40d487970dee 0x22de57e80cd077a) (w 0x16442ea8441118d 0x36c06988e114a2 0x23243cf83090972 0x165c2d585a90f42))) (q (q (w 0x1c543ca83570b82 0x1d8c3bc879b05d2 0x22545708afd116e 0x6a43cb86f7033e) (w 0xd5e06683bd0362 0x23bc29a83d31585 0x22dc2c9879c916f 0x67c44a83bd06ae)) (q (w 0x6c437b8797035a 0xb1245bc0cd0352 0x11541e5885d04be 0x1d2c3ce8735088e) (w 0xd04108821303fe 0x76440b425f83b2 0xd5c12f8779058b 0x2b840cf8895077a))))))) (q (q (q (q (q (q (w 0x6a40d886f70f2e 0x33645b8763019a 0x97e3208687045d 0x4821abc09b0239) (w 0x3743da43bd80b6 0x25d61c18974916f 0x5040a280a900e9 0x239e02688e68153)) (q (w 0x291a4cdc99b0f35 0xb9c46d4ac383fe 0x22e610088b895fb 0x2d3e2e885cb0641) (w 0xc7e19385cd063d 0xc9e3fa81ed0f15 0x25d25aac2c70505 0x179423e497585de))) (q (q (w 0x238e30488e296cb 0x2d9e17980e50649 0x2c3a5b6c36b0749 0x207c38f4b6f8c0e) (w 0xaec4284b718fb2 0x1f9447e87e096e7 0x2dd621185ef0be2 0x291a5bbc0b90649)) (q (w 0x183441f4b79840a 0x18b25bec7d516f7 0x7b41294b7f8722 0x2e0e15b889c9703) (w 0x18c2443c93b110d 0x8944ba493b8736 0x1e5c177890a970b 0x242c4ba87e49217)))) (q (q (q (w 0x15625c3c7e1044a 0x2e2619085df0436 0x1afe10884470d7d 0x24142ef83310ab1) (w 0x1e5c3ea862d16de 0x17d42f987e50fc2 0x109c2f685ef0be2 0x221a198c423084a)) (q (w 0x221e211842508fe 0x95c0f283350f05 0x1db415787c7009e 0xcf438f855b05ae) (w 0x108421386390b8a 0x11fc2458b7c920b 0x1db25b7c423084a 0xabc16b825703ca))) (q (q (w 0x164425c89da96fb 0x2d824edc417105e 0x17bc4ed8a2309e2 0x2df42e286350fca) (w 0xcd43c180d301b6 0x22bc5af811b02fe 0x11f407187c7009e 0x108421284270886)) (q (w 0x2dbc3d48423082e 0x1c7c48287d90c1a 0x288e2ad87a9067a 0x1094213863516fd) (w 0x15f433e8ab696fb 0x208406982e9060e 0x131c19a87830c32 0x1f542f98b7d0fca))))) (q (q (q (q (w 0x1c7c48287d91446 0x24163d48417067a 0x38c3ea88e30fc1 0x222c43d88290436) (w 0x1094213838312ea 0x2e22471c2ef0846 0x242c3018b0f06d6 0x238c3f286350c5a)) (q (w 0x108c212842705de 0x238e3cb85f5048a 0x10943048497107d 0x238c3d4490b8846) (w 0x15c45c348e3920a 0x288e31c8797048a 0x1db451185930fb9 0xbbc1904a2385ae))) (q (q (w 0x18e451185c4961f 0x109c48288e30fb2 0x204a471c7a90842 0xc1c2ea81e3017e) (w 0x2ccc593858f0f6a 0x12e428785f1082e 0x24141a08782920b 0xc22511c7550f52)) (q (w 0x2df620b8b270f6a 0x288c1a087831666 0x1f6428787550f52 0x1f843e385c50c72) (w 0x15dc2ba82dd0fba 0x109c3d488e30eaa 0x2d32471c55b0842 0xeac51781950302)))) (q (q (q (w 0x1db41698755082e 0x291a511c2af0b26 0x233c3cb873b05f2 0x15c41718809113a) (w 0xff451187dd0aee 0x100c0498089080a 0xc7a404c2af0742 0x20242e24a23844a)) (q (w 0x108421386150c76 0x202627688e30742 0x10942138b6d0c59 0x1db22ddc2af0b76) (w 0x12f439d859316f2 0x100c20283fd05f2 0x13d41ee84d496f3 0x167c0ca80a30a8a))) (q (q (w 0x2bbc36386dd0cce 0x12e455986b30d7a 0x143c20b858f14f6 0x257c2f88b790f2e) (w 0x15d43ee87e10f8e 0x257e276855b0aee 0x115429a803507b1 0x176c2f0893a96f3)) (q (w 0x10941fe842716f2 0x1f941d080930122 0x199a49dc8e31012 0xbec1384b7f832a) (w 0x1db41b18a4704fe 0xe940c682b70e76 0xff449d836d074e 0x1d542018093080a)))))) (q (q (q (q (q (w 0x20243f285bb12be 0x1c7a2ddc8e30f2e 0x291c19c876d1462 0xff425e873b16f2) (w 0x178417c8403080a 0xdac19c8b709277 0x16ec303893b0c62 0x20243f2895f0eaa)) (q (w 0x238c212842709da 0x18b41578b6c8b77 0x109421386330b8a 0xdcc1d248098842) (w 0x259c2be892e9277 0x257e20b861d0c36 0x15c43e38a870fc1 0x15fc2be858f0fba))) (q (q (w 0x1afc5bc4b6d8ab6 0x1afe1fe8a471586 0x15f45b684d10c31 0x1afc39d84bb10a2) (w 0x257c1be86670d9e 0x24ec15b82bd0eda 0x105c201840507fa 0x20243f28a2f05f2)) (q (w 0x18cc3f246bf8fb2 0x1d52198c5ef0662 0x1f6419886bf066e 0x214235fc5bb11c6) (w 0xa3c25089b9013e 0x187430d83a70afa 0x20243f28379113a 0x18cc31646cf882e)))) (q (q (q (w 0x109c1b583790fca 0x1b3c3cb493b884a 0x16ec3ec83310d7e 0x7b455545bb91c6) (w 0x242c3aa871f0d7f 0x1f843ea87dd0aea 0x105c2f885f316ea 0x257e3da83069217)) (q (w 0x2c9c0f68aed1666 0x105c2b887dd0f8e 0xd425b8c55b0fb2 0x1f54112879715f2) (w 0x15fc2be8b6d0a8e 0x105c2bc85290d52 0x242c1d0855b0846 0x1f8412287830fb2))) (q (q (w 0x1e0c3ec84b916e2 0x2df2485c8e30b76 0x1f1c2878b33120a 0x15dc2ba87dd0fc2) (w 0x1e0c3ec890b0eaa 0x2416139855b0b76 0x15fc5b686650ba9 0x34c25f86af0d82)) (q (w 0x204a332c41701b2 0x1abc35480d503c6 0x1c7c57c87d516da 0x108c20b83050cca) (w 0x18641be84d08ccb 0x231c2be8b6d0c36 0xc1c3da86c909a3 0x26ba332c4170cca))))) (q (q (q (q (w 0x13b413986650942 0x20243f286cf0f2e 0x1b2420b84d08ccb 0x1996332882089a3) (w 0x108c212849516f5 0x474011830c8d83 0x1c7c5b7890b81b6 0x2d6a5b8c1770356)) (q (w 0xf74585859d031e 0x126c231871f0f8e 0x1f545b885051292 0x2d8430c837d0d82) (w 0x12ec250873b0c3a 0x10941fe83f90946 0x105c20184050842 0x15dc3aa49498662))) (q (q (w 0x2dc60fa81eb0fba 0x3743578b6d0fa9 0xc34556871f15f2 0x19944a484d116e2) (w 0x202436787e50f2e 0x105c48284ed0662 0x238c2dd87830846 0x95c1be8b3489a3)) (q (w 0xadc17582ed074a 0x1f1c51781e5105e 0x1f943ee85770eaa 0x156c20b88090b26) (w 0x276c02382568ccb 0x1d543e381e5056e 0x156c2c987dd0aee 0x13443b686650fb2)))) (q (q (q (w 0x134647185bb0f06 0x16ee02986550c95 0x1cea332c22304a9 0x5dc0c681230282) (w 0x1ea43b683ab16d6 0x10141fe82dd05a6 0x1b3e3ec82af0806 0x276c1df801d1481)) (q (w 0x2241fe876d05c6 0x19f2044c7550126 0x2ce440b812f016e 0xeac0bb81810282) (w 0x1cec04482d70f52 0x24420283fd097a 0x1f6415784170806 0x3ec5b240898eaa))) (q (q (w 0x17cc3f087d50a9e 0x109421385ed0be2 0x1b3c04440918846 0x22419c87828113) (w 0x2a7c05f84648113 0x1f54339867d09e2 0x60457c8b39060e 0xb4c1d583090eaa)) (q (w 0xce43c1836505d2 0x24404483b70f52 0x108c20b8317110e 0x2263ec810b055e) (w 0x1ea2048c36d0749 0x1ea41b682d71022 0x16fc044879705ae 0x134421084270b86))))))))) (q (q (q (q (q (q (q (q (w 0xabc20b8ad88127 0x21ea171c76d0fb2 0xeec3d443b78706 0x1e5c04982e30777) (w 0x13442df85c30112 0x1412044c4270842 0x108421283ab02ee 0x18e424d87a9055e)) (q (w 0x13442df85c30112 0x1672044c4270842 0x1f1c30c846307ba 0xfe425184a10faa) (w 0x1b9427684bf0d82 0x24e3cb86670d8a 0x2dbc3cb893b0749 0x22741bd809285c7))) (q (q (w 0x6140c7817d074a 0x1ea43f282e30756 0x105c31c83310c66 0x13442df85c3055e) (w 0x22438f84270842 0xeec15789e28127 0x170c04987d90e3e 0x109c21084d10b7e)) (q (w 0x38c23440898112 0xb8e0e982408127 0x8ba198c447078d 0x22dc186422f95e2) (w 0xefe56383248777 0x20621fec06d0289 0xf7423144038386 0x34c06d880c880b)))) (q (q (q (w 0x108635283de882f 0xe9a211c0ed1515 0x224c08d442586e6 0x49443080f6884f) (w 0x34c40644d18182 0x12be25785ea8d83 0x115a367c3cb08ad 0x224403471f87aa)) (q (w 0x25604480948eab 0x22523b6c0891055 0x22416347838112 0x1e5e0448874858f) (w 0x592317c0890c5d 0x22448641658112 0x6604480188f53 0x5a3e3c08911ad))) (q (q (w 0x22400740178112 0x1f56044893e801f 0x2b823ecc0891135 0x22456847dd8112) (w 0x1f9604489028fc3 0x2d52164c0890591 0x146c29c40898112 0x82429c48078412)) (q (w 0x128426a48098bbe 0x241c49087469023 0x46c071884c9033 0x21862d385509057) (w 0x12da120c1cf0481 0xa3455448758256 0x22561b583a6910f 0x25244dc1590235))))) (q (q (q (q (w 0xfc23c48b78b56 0x56455448d78076 0xe9c15a88e383ba 0x2c2c1d583071426) (w 0x64c3e8804f0236 0x42c2e687f312b2 0x240e2f787b30fc6 0x2416221849508a1)) (q (w 0x17bc48185f30fda 0x1d0a481c5ef0ebe 0xf9447e490d81b2 0x24ee1eb84549243) (w 0x1e4c17f83010d9a 0x5644bb83ee927f 0x11541d3811b0796 0x13c1d582bd056a))) (q (q (w 0x25262f985f10ade 0x5c366c0190d99 0x183c22a83d707a6 0x252449f85eb13fa) (w 0x64c24885f50bda 0x248628d89210886 0x1f3c3f584431291 0x17cc2f881931242)) (q (w 0x76446549218922 0x24843d8893f860e 0x24862f889030b9a 0x26fc18381dd12d9) (w 0x36c069814b1426 0x173449087ad0612 0x2526071811a9243 0x1afe3e687c50d7d)))) (q (q (q (w 0xc1c08d89c911c5 0xeac15e82b5074e 0x23fc06d86bf009e 0x1afe2e684910326) (w 0x1afc471c8230fdd 0x1eba35fc9210b9a 0x173449086bf1046 0x24862e6893e8d7f)) (q (w 0x2c9a49fc5f10eba 0x34c4accaab15ce 0x1d6c4edc30901b6 0x1afc3a98759127e) (w 0x23f43f546bf8b9a 0x208c3f4493f87ca 0x17c42e6893f1483 0x1afc48189050be6))) (q (q (w 0x18bc21a850295a3 0x235c31985a70c5a 0x1d742f68443092a 0x13742fa874b0be2) (w 0x240c2f98ad10eae 0xf4c29f46bf8d7e 0x15444368a689207 0x146c2d385710bd6)) (q (w 0x17aa534cb150c6a 0x208c3fb4ad18a3e 0x2b6449088be95b3 0x1cb256cc5ef0b9a) (w 0x16b44364ae181b2 0x6400786e895e3 0x169c4364b35802e 0x110c5344b558c6a)))))) (q (q (q (q (q (w 0x17c435f85ed127e 0x294c3ba4a698be6 0x5c00c83c296cb 0x2db61eb83d3081a) (w 0x18ac2d184e111de 0x1fac1c8863510da 0x42c2f68a690f3e 0x17d42f985f10d7e)) (q (w 0x2d543cd486d95b2 0x2dbe5aa891a94d3 0x2c825b8cb550d7d 0x2dd63ce80cd0b26) (w 0x2b642fa86bf16e2 0xc1a5bec13110da 0xc0c2e68b7d064e 0x1cc2193c86d0be2))) (q (q (w 0x29a42fa84bd16e2 0xc9c56c85f50d7e 0x29a625e874290db 0xc9c4368b718fe2) (w 0x178422a43278be2 0x183c3088b6d10db 0x2e1e56c832716fb 0x2e262b7856b0f99)) (q (w 0xb5c5c5c4290b89 0x13c1e5877307e6 0x21b445686350b4e 0x208a5c6cb890f9a) (w 0x12445c688238b9a 0xc9c2e688e30d7e 0x1fd2193cb8715b2 0x17c45c383271046)))) (q (q (q (w 0x5c00c86ea864f 0xf5c22948e3801e 0xc0417f86d515b3 0x17b422184950bd6) (w 0x1fb445f851b1192 0x2e1e19385ef0be6 0x1fb45c6c49512dd 0xc9c5c385ef0be6)) (q (w 0x220c5b787ea970f 0x2e1c2f985f10c6e 0x2525c7c6bf064e 0x1bdc26e876d103a) (w 0xe441ca83931236 0xc9c5c38637171e 0x24fa5c7c5f50d7e 0x17cc5c3893f8be2))) (q (q (w 0x12545b68a909723 0x12545b684529727 0x183c2f083271722 0x2e1e5c38b8f0c22) (w 0x7b42e5899908ad 0x17cc3f684950ad6 0xc9c2f787f70bde 0x183c5784999970e)) (q (w 0x1f9411f87e095e3 0x169c4918897127a 0x1fac1f28b6f0bc6 0x17c431b85ef1236) (w 0x2e3444147e18be6 0xc9c4cc86370fc2 0x20743cb47e18d7e 0x246c37b84dd0eda))))) (q (q (q (q (w 0x1f841c883930bea 0x1afc19389990c6e 0x21b420785c4864f 0x139449e89ad0f06) (w 0x2bc431685e30c22 0x1d7431a85a716aa 0xe442f987570be2 0x1d7c35f85f50e96)) (q (w 0x2c1a193c5ef064e 0xa9413746bf8602 0x20241e2898303ae 0x17ac2a8858701fe) (w 0x2a042b988a50d7e 0x146c46483270472 0x1fb422185ed117e 0xcca3b6c5ef0be6))) (q (q (w 0x1afc3b687e1912a 0x2a043d98193114a 0xc9c46482390ae6 0x17bc45f851b0bda) (w 0x1f8c2e689da8d7f 0x1fcc2f786bf0fee 0xcec19346bf8bde 0x1afe46486bf0edb)) (q (w 0x14ea3f2c4e11651 0x21b6308880996da 0x154a441c58106b1 0x22562ba85a707ca) (w 0x1afc193891b0472 0x114423787e09307 0x11be22185ed0326 0x14bc12d804107dd)))) (q (q (q (w 0x1dc4169830703b2 0x1f2c3f785690b26 0x179c28d83db08de 0x8e42a885530f7e) (w 0x260c08585cd0bda 0x1afc2d383270aea 0x1f86136896488df 0x2db4235861110e9)) (q (w 0x1cd43f08a3708a2 0x2c742d78551046a 0x110c28d88fd100e 0x25643ce85a70aea) (w 0x1cc447f80db01a6 0x11bc3cd8795097a 0x1afc19385ed1306 0x183c3db446f8bea))) (q (q (w 0x138422a8b6d0b5f 0x110c2f683011652 0x27f42c58b6c8fc3 0x7f40eb853b0bd6) (w 0x1ba411982ff0a3e 0x1fd42bb8b1d0fc2 0x23fc06d80d312b2 0x1f7c3f5844307ce)) (q (w 0x17b4237879f0fe2 0x17cc2f886bf064e 0x146c43042338bea 0x162e11c846f8ae6) (w 0x163c06981e312b5 0x15a45998309060e 0x1e3c3d2858b0f5e 0x8cc3d387ad0f62))))))) (q (q (q (q (q (q (w 0x17342f685f10bea 0x8ce35f83270b96 0x2dd42b982dd1259 0xc9c25e876d0e62) (w 0x162e2fa82330d7e 0x17d42c5833b0f35 0x1faa2c5c233064e 0x1e7a2e5c5f10be6)) (q (w 0x162c2f885f50676 0x1342119c3270466 0x14842ac44d182a6 0x21fc3f6458b8b5a) (w 0x1fb411984950be6 0x2b6a35fc5ef0be6 0x169c2a946818d02 0x241444a46e98aea))) (q (q (w 0x1afc19382390466 0x1a062ba8680864f 0x1a0235fc9051235 0x1afc11946818b4e) (w 0xf9c41f4327864e 0x172c26e85ed092a 0x8ce1938233117e 0x2c32193c57d1471)) (q (w 0x130431646bf8302 0x1f861b585970edb 0x155243ac7b716d9 0x18445b648bf847a) (w 0x16fc05985c091ff 0x5c00c86e08167 0x2ec3344959801e 0x259600b871892b7)))) (q (q (q (w 0x189a4c1c2370129 0x2b3a4ccc61109c2 0x10a41f94acf8aea 0x2bc6138828295b7) (w 0x8561eb82150a79 0x2c1e30884e10c61 0x11ea272c4e50129 0x208c3fb447b8c1e)) (q (w 0xcfc3af85ef1242 0x17bc11987291192 0x24d42e683069047 0x208c2f9893e961b) (w 0x2dbe21483ea927f 0x17cc2e6893f1481 0x62520c87f127f 0xfba5bac60f0c22))) (q (q (w 0xf2c0534b8787c6 0x9141198b0c971b 0x24fc5208921092e 0x3c00c89649243) (w 0x259624b887e927f 0x332520c0cd0e61 0x1afa586c7311642 0x139431546bf8176)) (q (w 0x8e444a882289cb 0x22562f989210eae 0x248411989650e1d 0xfbc05380509243) (w 0x2486490889480a3 0x11be41185ed08dd 0x11c631884710665 0x9c40ec802d0501))))) (q (q (q (q (w 0x1c441cb82df060e 0x179c2c984710c5e 0x2d0c51585510bbe 0x169c2ba8ae30aa6) (w 0x17342f6846f0e4a 0x8e444a88230466 0xb6490833f1242 0x246c11989650e29)) (q (w 0x2be2016c5f5005a 0x8cc39385cb07ce 0x17c42fa802d0f3e 0x8ce29188be805b) (w 0x2ca2237ca07149d 0x112c07f80cf1122 0x2d84348861888e3 0x208e4d087848b97))) (q (q (w 0x109444ac4f10c39 0x232c3fb48bf86e6 0x1d7c40b81d903da 0x125c4114921917e) (w 0x234a411c9210f1a 0xeec1834921831a 0x281e2be86908777 0x12f43954a4f8972)) (q (w 0x2d0e25e872e9643 0xc221f0c41b07c1 0x30e54f80f30186 0x66253cc37d14f1) (w 0x10940a583a5013e 0x42c09882e906e6 0x1fcc3ac8a2f0fae 0x2bae1768aea953f)))) (q (q (q (w 0x192a1ddc67d0775 0x268a5c7c17b0312 0xeac1d38b91857a 0x2bac1dd8b8f971e) (w 0x28bc54fca9f0e7e 0x1e1c3f987d70eb2 0x146c2ac48239046 0x9540f6821b0f5e)) (q (w 0x2e5604f804d04ae 0x2e565ca85970c31 0x2e544dc8b61032d 0x65e2b784c70f4e) (w 0xc1c0f581dd0cd1 0x2e562e9843d0612 0x30c33a8b610cc5 0x2e5c0ac887a972f))) (q (q (w 0x13d42158b9508ca 0x1eac3d284c7032e 0x42c098849707ca 0x11fc3d3860b062e) (w 0x1eb43d9874d0ef6 0x62c46c41979046 0xeec5b0864a8317 0x12f439948d995d6)) (q (w 0x208c3d68197172f 0xdbc5168264832f 0x17541aa83590a22 0x65e19f81968a23) (w 0x1eba411c4c50d21 0x206c3734a2d8b26 0xadc0c6872c9037 0x1d125ccc3a5074e)))))) (q (q (q (q (q (w 0x6243334b9b897a 0x164446986b302f6 0x85c3804b9d8976 0xce40cb4b9f8406) (w 0x2e8615d83aa832f 0x1cba5d1c3dd0d21 0x1dba5d2c7611242 0x2362490c73d1242)) (q (w 0x1cb43b4876b0316 0xbb459b418b898e 0x233c186825705d6 0x62c15b81e5105e) (w 0x2e641be8921174a 0xe9c1dd8b908317 0x1cf40c68aeb119e 0x1cda46cc7850fa6))) (q (q (w 0x27c1d2492187ba 0x26fc0a5819906e6 0x66259bc2e9084a 0x19440c54b918132) (w 0x3ca0c5c47f0216 0x2e6633180f38cea 0x2e962638b950809 0x7b415e809d04ad)) (q (w 0x18642cc86a910a2 0x2ea614c854a974f 0x198c15a8223074a 0x239c26480c30cea) (w 0x1f441ee846308ce 0x1fe43f68565172a 0x42c24b88bf0fc6 0x11fc0988197062e)))) (q (q (q (w 0x2adc33980c29757 0xf742cc8469175b 0x1d5c3a884c714a2 0x1d743a98a79092e) (w 0xc5c0858bab0ebe 0x268a5d5c19708fe 0x239c234843d1536 0xdf43bf83dd08c6)) (q (w 0x125c3c284c710f6 0x1e343c587490aca 0xc5c0858bab0f02 0x1d0a54dc19708fe) (w 0x29e425e84b9174e 0x29425d3c4c7145e 0x62c1398ba7083e 0x11fc328849711b2))) (q (q (w 0x2a6c5a18b9b1642 0xaf40cc418b832e 0x2a7a46cc3a5074e 0x1fc43eb87591632) (w 0x65c0c587870fe6 0x1eac5d287a48317 0x1eb43d884bd092e 0x62c3bd87b30e9a)) (q (w 0x62e0cb847f0216 0xe9a0cbc2c70509 0xce40c54a9b89e2 0x2a7e47388508317) (w 0x11a4473843d1731 0xc5c08589b308c6 0x166c26383dd0f4e 0x2c863d2856514a2))))) (q (q (q (q (w 0x1d3a238c30108e1 0xf741f7474f878e 0x109435f83a49687 0x9c174837306aa) (w 0x1afe1748309060e 0x8aa0c5c33f0315 0x6625ccc6410d0e 0xe9c1d2809f0566)) (q (w 0x2e9e2c987ee974b 0x119a5d5c1c30a91 0x167a5d7c43d0172 0xaf43254bb18dba) (w 0x2ed605184f49767 0x2ede30683e71099 0x2eda5dcc1ed102d 0x2eda5ddc0fb0a82))) (q (q (w 0x120c5904bb781f6 0x15040c58bb70f56 0x2e3a590c8bf0e9a 0x2bac1dd4b8f945e) (w 0x20d25c7cb8f0777 0x13342678599057a 0x2c6430e861b074a 0x1d645dd87e706e6)) (q (w 0x2c860c58b210f5a 0x11925ddcaed0a61 0x29e45ca857d175a 0x9740eb4bad8c32) (w 0x29843808359047a 0x1ebc1eb80b70176 0x7b443b84570cd2 0xc1c01381d903ba)))) (q (q (q (w 0x1dec17484bd1042 0x1ec43a6818b0216 0xce445f86f91642 0x42c5c78b36917f) (w 0x1eb43c387590fae 0x22fe19f8339117e 0x8ca4e0c1811381 0x289a590c60b0ae2)) (q (w 0xa1c04a4a27937e 0x19d40ce81a70cc6 0x132407180c30242 0x4c45ca846308ce) (w 0x1f8c385818b0216 0x30e45f83170fe6 0x192c264815908d1 0xeac1d383bb056a))) (q (q (w 0x239c0618745031a 0x123457c87ed07ba 0x15943f187d107ce 0x22fc3d987f30ff2) (w 0xbac1768a988187 0x115a0c6c307061a 0xf741f783cb0316 0x30c02087d10aca)) (q (w 0x1fe45db89550fda 0x30e45f875f0316 0x115c22883d70661 0x19a20cec70b1642) (w 0x2ccc0d3c2eb05da 0xcc65768307061a 0x15bc0ce87f703da 0x4c408587d107ca)))))))) (q (q (q (q (q (q (q (w 0x2bd20cec18b117e 0x255617582ed0052 0x62e0c5887f0339 0x1d120cec4bd0fe5) (w 0x1d7c061819d0316 0x30e45f878d117e 0x30a0c5c5911695 0x70c33440c38672)) (q (w 0x22fe21c8450833b 0x275a061c33f0185 0x297454cc663057a 0x132c07a86710cea) (w 0xbcc447841f0b36 0x8944148a231006 0x2c865cf831495eb 0x1b4a39ac2170e69))) (q (q (w 0x154a5cac2170406 0x2ed25cfc5970436 0x2a643204bb5813e 0x166c07a86710cea) (w 0x200c17882f302b6 0x8944148b471446 0x7642984a9986f2 0x288c5a78924976f)) (q (w 0x24961128565168e 0x144a5dec4c714a9 0xcc1ec4bbf8942 0x1de42638bac9783) (w 0x11fc08587950f32 0x125c55a8784975b 0x125c5d68bbd06f2 0x1cd61018734975b)))) (q (q (q (w 0x125c5e1c9a10f31 0x22d45588b4c978b 0x20943f48a550996 0x2bd43f589850ede) (w 0x42c3e987c90ade 0x2f145de8379092e 0x1d5a57ac131175a 0x30c57a874b177a)) (q (w 0xedc3d54af5892e 0x30c57a878f175b 0x22d446c4af5892e 0xde430e88d9899e) (w 0x1e6c3ac87ad0fce 0x4c424b8af50fae 0x2dfa57ac0c30216 0x2ef439e4b7f8302))) (q (q (w 0x2bd424b84bd0e62 0x8942af4bbd8186 0x2bd45de8b96978b 0x2e5e52a879a95eb) (w 0x133430d83270749 0x1f9c1bc8925172e 0x2bd43cd87590f5a 0xc5257ac0c3092e)) (q (w 0x21403a4b978422 0x254e1128952977b 0x152c41d83db151d 0x2ad2547c2250aca) (w 0x2a6c52a4ab586f2 0x2bd443f4a5586f2 0x29fe53f861c9537 0x30c54d8a551785))))) (q (q (q (q (w 0x2f0e20980749537 0x2f1e222857b16d9 0x1e3c57a887f1759 0x2b5254dc0c31536) (w 0x1206240856707ba 0x2a6222fc45f0649 0x2a661bc8565124a 0x1d640618ab50f35)) (q (w 0x1f9a55aca9b0f5a 0x42c3eb887f11b2 0x28e246cc3790c3a 0x236425d83a50b1e) (w 0x1dc441287ef0c36 0x1d6454c87f106f2 0xde44c2810b0fae 0x1eb455a87870eb2))) (q (q (w 0x30c57a8a9b0f36 0x1ed40f0830691b3 0x2a6e1048b2c9533 0x266a46ac55d11a9) (w 0x30c4b28a5506e6 0x295624b8bac9337 0xedc52a887f0f55 0x266e061899b0f1e)) (q (w 0x27c147857d1069 0x13341bc889d074e 0xde430e861b099e 0x1eb44b287e70f36) (w 0x2eca147c0c31336 0x100a44ec3ab0776 0xe9c14e809f0516 0xad459f429d874a)))) (q (q (q (w 0x155c05c829c8807 0x2dcc559429d804e 0xa724cdca7b0b22 0xc2453d88df06da) (w 0x1e8417387f30fc6 0x295614787b30186 0x2acc55ac2b31335 0x2bd6558840295ab)) (q (w 0x2eb62c882b71565 0xbec3be83d70da9 0x1ddc10988cd167a 0x1f8c1a2875f175a) (w 0x1ddc55a8090975b 0x2ad63f18bad06c6 0x2acc57a83450ebd 0x2ad43fb8a7b0b1e))) (q (q (w 0x1e3425e84b90e8a 0x30c3d087e314aa 0x30e14787f30f66 0x1872147c2bd0805) (w 0x147429c4403898a 0x86c020825a94ab 0x7b40f286a89567 0x1ed422085d4956b)) (q (w 0x27604e811a95eb 0x151a5b9c59116e5 0xa942d84bad852a 0x2f2615281d09767) (w 0x2f2e027856f04ad 0x186a444c2031111 0x197a4d8c9751362 0x27ac5264bcd831e)))))) (q (q (q (q (q (w 0x2dce1598b72979f 0x1d1c10881ff0da5 0x7ec10586d097a3 0x2e52105cbd1040a) (w 0x14544284b95841a 0x3f409380ce97a3 0x2f560a6829c97a7 0x8b25ebc04f04a9)) (q (w 0x27b25ecc3530396 0x5f44fa49ed93de 0x2f6e0a8819893eb 0x1b325eec2af0b81) (w 0x1192366c017001e 0x5f45e64bdf94be 0x20545ea88de979b 0xc8a539ca73074e))) (q (q (w 0x6241d54bd594ba 0xec080809497c3 0x2f8e17683088203 0xb8a501c2f91405) (w 0x104c5e042a18542 0x2b0e17d8ac285c7 0x162a119c60b0465 0x180c23d458b8c06)) (q (w 0x2666302899888f7 0x155a583c605160d 0x18e44994557805a 0x22e628f88b89267) (w 0xff2066c35f0199 0x15c440343fd86c6 0x157e2fe855e900f 0x23aa5e0c30117a5)))) (q (q (q (w 0x181434048eb805a 0x2f163008bc48d03 0x12024a9c56112a5 0x17e449244818bfa) (w 0x15b62b68aba8bf3 0x2efa492c5ff12a5 0x17fc5474953883a 0xe9404f8bda951f)) (q (w 0x223c1914abb874e 0x25d2447c15702a6 0x272a5dfc2ef17b2 0x186a5e9c00f0032) (w 0x1a2c3724bd98bf6 0xa5c2c28bbf0b3a 0xbbc4ba83530c36 0x158c2ae87cc8d17))) (q (q (w 0x2efe25088508dcb 0x2f6e22b844516d9 0x3ca5f2c5d3060d 0x78440940f38c8e) (w 0x2fa601a83c297cf 0x15c446585370466 0xaf45f04beb8a36 0x2fb61eb845697c3)) (q (w 0x3b45ec8b9f063d 0x2fbe21d8462973f 0x2af446d4bf18942 0x29fe53f888a957b) (w 0x163c25d82ed1025 0x2fce0f181f50612 0x2ab433e80d3129d 0x26c62fd89b0929f))))) (q (q (q (q (w 0x2e4a55ec0ed1579 0x228622188a10f6e 0x2e4e092867b0d61 0x2fd62be85150a89) (w 0x10ba5fbc94f13e9 0x197632e8bf98d6a 0x1aca4d3c9a70231 0x16443574bfb8b22)) (q (w 0x193e17c864e97fb 0xc9a5ffc4b917f5 0x212425b43278942 0xbbc46d484988fa) (w 0x300e01981469803 0x301639583630e8d 0x2372603c205069d 0xc841918229044e))) (q (q (w 0x2eee0f68bba9813 0x26d435e89bd0b95 0x440048718937b 0x2a6654c86449817) (w 0x240368211032d 0xbd41308352832f 0x3036289853084c3 0xc521abc3570755)) (q (w 0x64c4e44c0f842e 0x18a426f88b69823 0x1d6a45bc6330c56 0x30563a38c138b26) (w 0x276260bc7d310a1 0x87c0e649d9829e 0x5c5e941cd83b6 0x4344d34bd3881a)))) (q (q (q (w 0x301c18a49a78226 0x30661b6879a980f 0x1bc260dc4a506b1 0x77c3204c1d866e) (w 0x192c4a7880a983f 0x18063008abc9843 0x112622484e11091 0x2126303862f116d)) (q (w 0x138c56948b792d6 0x744033809492d7 0x2b9e0fa8ae695a7 0x119c23484a709a5) (w 0x237c0f88aa8894f 0x296624a8a589847 0x308e46f81e11845 0x309618480d31531))) (q (q (w 0x3092613caad156d 0x13845b64c258f6a 0x21b62ef886c9853 0x14da374c2390dd1) (w 0xf6422a4c2b96da 0x30be5b6853c985b 0x2542618c0d91029 0x1b2426a4951892a)) (q (w 0x3dc5da86730942 0xb4410341118222 0x141a103c161037e 0x207a168c13f11a2) (w 0x64c1d582bb0d26 0x62e4e1818a9867 0x2dac47684a50d5d 0x34c5004c358b22))))))) (q (q (q (q (q (q (w 0x28064ec8c2701b6 0x309e61280db1041 0x207c2c88a010c96 0x64c1d582bb0566) (w 0x260c3404a018922 0x140c0b183e7086a 0x181446b8a5912a2 0x125426e844310c6)) (q (w 0x218e15983a48d03 0x1284232495186ea 0x260e3338bfb0876 0x15dc52a8b6d0a7d) (w 0x2fec3ce849f041a 0xacc4e186670b26 0x23943ca83ab0576 0xbbc1b68826986f))) (q (q (w 0x2fc41ee879e904f 0x164c3ce86af11fa 0x122c1f287930b22 0x61441387950f32) (w 0x30de48d84ed186e 0x26c1ba83771015 0x30e608d83ab074e 0x30ee177836d11b5)) (q (w 0x1a0461b87630ede 0xe9c1bb8c22986f 0x1e141d582bb0566 0x10742344c3d8fa6) (w 0xddc4c1c9830836 0xeac15d82b3074e 0x246c61e80ed0916 0x1e144a88c22987b)))) (q (q (q (w 0x25444c14c238fa6 0x63c61180ed0916 0x308e48d8c3d02fa 0x308c3ca8c350ef1) (w 0x63c61c4c2389da 0xdd41bb81c31552 0x36c57e832511be 0xb9c076848b0612)) (q (w 0x1dac3b187610ede 0x1a0448d8c371846 0x308e05f85d49237 0x30d63b8836d103d) (w 0x2e8261bc91b104e 0x1e540c54ba1831e 0x1e6c4f182b30576 0x246c61b87630317))) (q (q (w 0x107c5ad859e9237 0x209c3198c3496b7 0x18cc0c548279236 0x62e48d88270ec6) (w 0x95a413c14f1135 0x158c2a4489b83da 0x202a61ac5f307ba 0x52c1d2828904ee)) (q (w 0x1114097427786a6 0xce424e4c37888e 0xf6429985ea9873 0x51a299c3ff0c22) (w 0x184425b4c3d8626 0x310624e8450987f 0xf0a544c60f1511 0x1d925e0c08b1782))))) (q (q (q (q (w 0x8441d38c43945a 0x31161b58177066a 0x1be2623c33911dd 0xcd46238755074e) (w 0x1d561cb836b02ee 0x540b28af10431 0x10040a2812f0022 0x1d5417183d907fe)) (q (w 0xe5c1898337188a 0x111461f40158732 0x1fa42c9876e82cb 0x28c439047558be6) (w 0x2efa578c7e70ede 0x38c23384650836 0x53c10d82950666 0xe9404c825106d6))) (q (q (w 0xadc46981e904ae 0x26fc4ff4bbf8ad6 0x1dc44e18a130972 0x28c43f749ff8e22) (w 0x27fc5df8c458e4a 0x16443b94af195e2 0x30545788bbf8b1e 0x291c3aacc430eaa)) (q (w 0x1fec19b833505f2 0xbe43aa4af18672 0x181c19c87fb066e 0x22c0df88bc8eab) (w 0x2b0c5cb89cb0106 0x111457883130eaa 0xbe421c85e1088e 0x1d5619c8607066a)))) (q (q (q (w 0x18443078017025d 0xce43aa8c4095e3 0x21c0578ad28eab 0x86400a81bf127a) (w 0xbe430a8313187a 0x2be19c8337066a 0x6fe38889e30ee1 0x9440df81e91889)) (q (w 0x2f2a0dfcc151712 0x1d3438b87a503d2 0x6fc61ec7650f5e 0x8fc2bc85c2837f) (w 0xabc05a80950552 0xccc09d821b037e 0x24f43a780ff10b6 0x174171833505f2))) (q (q (w 0x103c5e08339066e 0x8fe221845507b2 0x3116388881f0ee1 0x2614387881f0eb1) (w 0xabc05a4c45988a 0x30f4317885b0276 0xcbc62286f90e02 0xc54523823f06d6)) (q (w 0x2f04200840f015e 0xbe430a83d900ba 0xce419b8607066a 0x1d54221845505c6) (w 0x27f42d38526815f 0x4fc458840b160e 0xeac10d81770666 0xdac30382b7037e)))))) (q (q (q (q (q (w 0x4ee6098c43188a 0x8fe3a38bbf13fd 0xd45238c430276 0xcdc19a82f9015e) (w 0x110c22a82e30672 0x22c409f40358eaa 0xeac10d81770666 0x31141b582b7037e)) (q (w 0x8fc6098c43047e 0x2b0c1ec83ff1886 0x11541718035001a 0xcd417c87550886) (w 0xd619c83370c0e 0x63c4d385f31305 0xdc42c987250fd2 0xeac4df83a506d6))) (q (q (w 0x1f0460a8b89056e 0xce419b860705f2 0xcd401a8a2d120a 0x14c41e68768815f) (w 0x144452f85d103de 0x1284252879108ca 0x26fc4e18a130876 0x122c2b5858f0d5e)) (q (w 0x1dac3b987470be6 0x2bc3b787110eca 0xce419b83350262 0x2be01a890509da) (w 0x24f409780150281 0x111c22289cb0116 0x181c17c86150bc2 0x25455383328277)))) (q (q (q (w 0x5428084f90022 0x51c064812f035e 0x14cc1718bc1028a 0xbe409d845508a2) (w 0x84448283390c0e 0x2bc5618a4706c6 0xf1a00ac03505f2 0x17c01b40358406)) (q (w 0x2be61b813d010a 0x4fc01b81af00bd 0xdc0328848806f 0x178419c8337015e) (w 0xf5c10b82f9181e 0x272c1eb8457093a 0xbe42f08443088e 0x30e201bc3390c0e))) (q (q (w 0x216c61f80ff09b2 0xf5c1e18b6d0256 0xdc22a84510b5e 0x261201bc60705f2) (w 0x24f437c86d106d6 0xdc0088009183a 0x5432782f90c2a 0x26143ae4037866a)) (q (w 0x2d0a02fc7750f62 0x1eac3d28065809e 0x2be3e089850e2e 0x207c0bb88b70eb1) (w 0x2bc3a6870f074e 0x1d1c0328768815f 0x17c057876f0e22 0x11341f2858b0f82))))) (q (q (q (q (w 0x22244f9855b0796 0x9bc30787b70886 0xdac1cb832d03ae 0xce419b860705f2) (w 0x147c00983350c9e 0x17e00a80370406 0x11542d788ff0bd5 0x1942228c2e80cb)) (q (w 0xcca057c2f90c0e 0x18a40e9863315e6 0x181c2d189390c62 0x110c22280af0bc2) (w 0x147c101805f00ca 0x181c17c8015006e 0x30dc0188bbc802b 0x28fa01bc141028e))) (q (q (w 0x85c01a405f86c6 0x2be1b68984806b 0x32610585930e0d 0x1d3209dc5a70ab1) (w 0x4f63d7876503d2 0x23c20dfc6030275 0x9140c541d38aea 0x8fe24d845083d3)) (q (w 0xcbe5f084bb1545 0x38405f80bd0ba9 0x2f608b811b0042 0x144630385751131) (w 0x18a42f180930665 0x15dc2e440938c0e 0x14ce2c88ab68a4f 0x15d4318c60310c1)))) (q (q (q (w 0xd4c149861a8eab 0x14ac611476b870a 0x12f40fa81e30cd2 0xb417488171042) (w 0xff40b081468f6f 0x5861b1819700da 0x8440a382071399 0x14f20cbc06d07fa)) (q (w 0x55c30e42079636 0x51a0abc38706aa 0x2fd4354438786be 0x21861bc8a7287fb) (w 0x187430d83270749 0x22c61b988998bde 0x11a2438c2fb10e1 0x3b43008a8b0fc2))) (q (q (w 0x229e1e588a68fc3 0xefa47fc56717ad 0xf921dfc2ef13d6 0x64408d446b88d6) (w 0x130456549398096 0x269e1c18a7e9307 0x113a4e5c0271551 0x3c00b83c3078e)) (q (w 0x1e12206c40d0032 0x2622227c02d0be6 0xd4c30d80b90386 0x9c1c1888b12ea) (w 0x2ec00349ff8ed6 0xd5430d8585038a 0x1e3b5802706a6 0xc94190815901e9)))))))))) (q (q (w 0x17545998a6281eb 0x112c07c8478945b 0x234625888d088f3 0x28fe0ed81e71025) (w 0x175245dc51b1175 0x1abc2958a738946 0x2a9e174802d0b1e 0x2fc2565c8cb0f5d)) (q (w 0x1eac354848707ba 0x25bc2ea88a10afe 0x2cec24d8a6f017e 0x4c43d388210cd2) (w 0x1c5c17487af005a 0x2b2c3d887a507ce 0x7640f281eb03ba 0x450cbb9102e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,38387748483616539391860757),(7,128657491853445),(10,140200014946461),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(22,974901),(26,8449559144797226287238),(27,63778364103025061482725533),(40,5354813653491273922465216791248900),(42,193140408490553001469529890820),(44,83572548509828),(45,92368641532036),(46,92369178402948),(47,815246651048566929),(50,9408947489009454170290),(64,1824000733125787664),(68,6936754987919419211910),(72,4362526768),(73,348491517697090588978451510142279854252102),(74,95668115996806),(78,29319919509874975954878481),(83,3837319124235667931153),(84,7527118353371980054660),(87,35737819258921),(89,140753462165649),(94,5598237234079061828474479898206230),(97,1144037463540572278),(100,8412530539863617888296),(102,869294795788623926),(121,16321753078515690612342788),(122,688330328327437770552456183826),(128,968374536876777616),(129,819742003801809042),(130,292185285143085369019565654038),(131,963870386419859607),(132,117659959255191),(136,171518431562022815939234445861636234428433),(157,9408947490108965699750),(158,8412580083309285474341),(165,4362485791),(171,69826907619359),(176,99517413433477),(178,140202632503450),(197,77075736389987489166983193),(198,310777513762848792),(203,554655172975982883720832155781),(204,237708063293524588113074257936),(206,11788391926418074075545604),(211,1955584570788981940228),(223,1148544913740710054),(230,56627869065251),(232,8633922999994717413516),(233,1148544913740710057),(244,9408659227293394673689),(259,15369535652),(261,815242252061605928),(266,125909249400965),(279,252563344060155608334577418256),(280,70124191579785292424700040),(281,1044962120432017571),(287,15101214873),(288,819750800968704165),(289,1035927981531652258),(303,30829600855720030204215300),(304,4161118243),(315,2877984843562685366288),(327,628911625031406143798063210526),(334,2393517471524357842078643035291669),(335,9445877008703074123984),(336,100067035119783),(354,1351733),(355,97318390186118),(356,869292046204256390),(360,633893310235221305267772866700),(362,869289846845448337),(365,30240126902313),(369,15302434957),(389,454893802491289620),(399,34088551759894),(403,61029741223985),(407,38387305833824612012859421),(408,257522056241767714649928859672),(427,3246919708542524096529),(451,869294244623523980),(468,436884902143983641),(475,69825498636343),(477,218256615219229),(478,65288193085858804929790084),(479,2393517468501268394665941770829828),(481,887298196832829572),(482,109412279795844),(483,950348591616016516),(484,1022406185653944452),(492,125358017388676),(495,179226167279687),(496,3763460089245669244944),(497,179227241136199),(498,1753287),(499,1884359),(502,98531291680770756681695240),(509,222658218901582),(510,292185285143139413864898674732),(513,572022030372397118),(514,35667112131297494145056841),(515,986377388634980484),(516,1058434982672908420),(518,128657491951820),(523,1842001386934575125),(528,218258830065735),(529,272378244514519284621179805721),(530,8523358240),(531,14623252374567789938612873615120596996),(534,3911115112128344293392),(535,184724396580880),(537,1153052360249286801),(539,123159329734800),(544,1787978535861379090),(548,631424986976054345316255056024),(551,14362771575),(559,35666521785938191541747750),(565,14967054535),(567,3320765248126870323223),(568,9371954913971772252307),(570,999917878962077846),(572,9076770979995400216723),(573,1153061708111863998),(576,31133418946813199529615398),(578,3579091736497542848537),(595,7099155357834838414069126079430678),(599,9076816020391130185906),(609,3911146645022921048080),(616,3320801272524366372887),(617,12913288357932669026334),(618,12913288357382577635358),(626,5192928283521803664847668568522886),(627,1008928926708973726),(628,1144037465621479582),(629,1144036915530088606),(648,1148544913740587177),(649,3726688208735696994308),(652,14905446649199623692322),(659,1153047412648313001),(665,217709812498477),(681,1071984270166769830),(683,34088551882774),(687,463926292795432998),(694,255046176347754480025188245529),(709,1148547113099509926),(718,1648378493627318318),(719,1648386740300103726),(727,9408947492308190380210),(728,1144045712696983726),(733,193140408490507962174721302532),(741,4686004477759217975386),(764,4685936913316762279977),(768,3247018808627530489881),(790,1153061708313116862),(791,1148522920622030982),(792,1148545463832297638),(798,30224768984008544149979140),(799,213862125879374),(800,216056316706820),(801,27202085455049552476389380),(802,218255339962372),(803,220454363217924),(804,220459195646030),(805,1783468336479453200),(806,32040297805993100722716676),(807,1031424932129906845),(808,15436415081),(810,3252489),(812,3219725),(814,3542139696606091657232),(815,1765453937969971216),(816,1801489334743490578),(817,1805986334616305680),(818,3837386664484639416328),(819,1842015131635269648),(820,1254504710997364850692),(821,3219733),(822,3252501),(825,3252503),(827,3219739),(829,3350811),(830,1787958191875989522),(832,1153061707440644265),(833,3252517),(834,3350821),(836,3252519),(837,4686004475557510045736),(838,3219755),(840,499957839600238638),(841,240183944073206745197961347088),(845,89070240825423),(847,3252549),(850,3252551),(852,477436542123098156),(853,85232590921967697662279698),(854,32040297805993104481304610),(855,477434343099842588),(856,1837518131762454546),(857,224307486343246),(860,15053020601789300105250),(861,14647192232167689969698),(862,216061149134926),(863,572010484225024053),(864,15089675361768039424004),(865,3837138964855463813125),(870,128657491853384),(871,1769541),(872,774708206148550700),(873,756693807639068712),(874,1144003375592931454),(875,8449410519962276364451),(880,1026909785281298532),(882,15301681255),(883,729668911339962396),(884,1148544911861538985),(885,963859390498111574),(887,824257699868868660),(893,126456052408487),(896,864780198695960640),(898,108312365498509),(908,729666712316706840),(911,14497194117),(922,8449428540408032542774),(924,47152018080063421482762256),(925,1053962173263609884),(935,89070240841860),(938,1148544913740472486),(947,8412471988114417819676),(949,69826907619375),(950,1153061708312854623),(958,1605811),(961,106114751643782),(968,64877964705827),(971,1148524020670529670),(977,14094540941),(980,869299743725060230),(986,218256615301124),(987,55531847196696),(988,8191327264458147020934),(989,83569393999896),(990,10201342041),(991,15033630809),(992,14362542169),(993,139646433173529),(995,869292046472691846),(1002,77077322904564973490667654),(1004,97318121750662),(1006,869290396399935622),(1008,42540468171751524251965301497614753817),(1010,9408825884121054503059),(1021,123159664853081),(1022,15034138713),(1023,3468384250457521315862),(1024,3579064714899979952159),(1025,4058752127206357917737),(1026,100616521982053),(1027,127008962355369),(1028,8634121187518869880996),(1029,23575861470594267242283024),(1030,224852409729028),(1031,9445804950009054306449),(1032,1576329145188270110),(1033,3911115110476123619332),(1034,3691421716),(1035,434212),(1036,1026915284315185189),(1037,48967251736141598829322302),(1038,1153045214564450449),(1039,53330676531225),(1040,434196),(1041,38387490427386481922007086),(1042,127008962420909),(1043,396351403905458184),(1044,463904850171019305),(1045,609131789255657998027789115400),(1046,139648178307161),(1047,29140413947945),(1048,11073396786),(1049,160631556181250641397687526341465732268048),(1050,67703757040557905546559504),(1051,70125409069397757016703121),(1052,64874877337622),(1053,4058752127205888016406),(1054,1769619),(1055,1108007568621101254),(1056,100065759404086),(1057,35667370430758769427669033),(1058,122604070289518),(1059,35737349365785),(1060,9408965501206054174854),(1061,10402381874),(1062,1108004270018969750),(1063,14497235013),(1064,3911115110476929024016),(1065,69826907979831),(1066,99516070494248),(1067,1153052362061389993),(1068,8412440461270913384512),(1069,97866870866067),(1070,56631627382820),(1071,97318120980524),(1072,4686004462363571839029),(1073,35738289037357),(1074,15235481796),(1075,8302007716801951219848),(1076,1794264),(1077,34088551882790),(1078,9408970009756772901028),(1079,572022031244599351),(1080,103366241132707),(1081,127558852845764),(1082,75566940555442764048277682),(1083,1859800),(1084,1022374296796299300),(1085,69825498636350),(1086,8302007697010741919880),(1087,1769687),(1088,1144019862763855927),(1089,7181058074),(1090,4362526746),(1091,1582183945549855294934464673742852),(1092,127558718234787),(1093,8523276310),(1094,725165861937872960),(1095,4686004453566807531547),(1096,139653010940059),(1097,25993897523213369436422148),(1098,572022030372159521),(1099,9408879932814141145254),(1100,69825834000446),(1101,3837377660034230853640),(1102,193138293128650120546559967261),(1103,1013428677374386329),(1104,68009161610147524971405336),(1105,1108014716520554694),(1106,1044961022799323269),(1107,1794117),(1108,3800358072196287201288),(1109,3800484172986323378212),(1110,3557138473),(1111,328785314464317460),(1112,8523661377),(1113,15704875175),(1114,64874877411369),(1115,77078245385898140359721094),(1116,125907840114851),(1117,127008962322596),(1118,8043627180838844866706),(1119,1769555),(1120,3246955742287815188500),(1121,3578997135614385790996),(1122,35738288889881),(1123,217710416576590),(1124,17047142519),(1125,15504023716),(1126,1031427680909017261),(1127,53330676416541),(1128,14966546578),(1129,35737148137504),(1130,531485236082286662),(1131,1108004270019068039),(1132,76775054551657472173531254),(1133,391847256133091353),(1134,193135270555792614949463916548),(1135,3691421732),(1136,3800475185030535200772),(1137,1053962173935091798),(1138,4362526752),(1139,31435650374687562276347921),(1140,16577659076),(1141,30240126844950),(1142,3557007385),(1143,15033991320),(1144,1148545463832297670),(1145,3247018800378709966856),(1146,4353877509441516658758),(1147,213857293451268),(1148,4353868500592994476102),(1149,1144045712361414830),(1150,140203236565190),(1151,3800358068347996520473),(1152,11275395177),(1153,127558718431396),(1154,1843415),(1155,1026913077574344741),(1156,860244157367992361),(1157,396345906414428165),(1158,8486204891526913531925),(1159,5571448186699267104850),(1160,131404458352758),(1161,217710416658476),(1162,9224444022773874270371),(1163,55529028624425),(1164,9445602264933595480097),(1165,633902375850504688237518585881),(1166,463904850171043881),(1167,846773498579877925),(1168,702618172557680668),(1169,9445881511203122495678),(1170,495452590638030889),(1171,139650796011665),(1172,1044961020786090153),(1173,8191322758108935512214),(1174,1148545463832027312),(1175,4685950428515368550416),(1176,8043753281628209881224),(1177,130856984780945),(1178,8412471985915394564120),(1179,1153061708850094270),(1180,3579064707200713932817),(1181,15369650309),(1182,855784546460819582),(1183,1053962173263577112),(1184,846764701412474930),(1185,846764701412474933),(1186,8671001142324062691491),(1187,3837386668332527419400),(1188,680091924392255496),(1189,135805055565988),(1190,4353823444802960932889),(1191,218256615219225),(1192,35737819275309),(1193,454917994565484548),(1194,324297109879021589),(1195,8264871011734195830873),(1196,1053967671761666148),(1197,1254504712646833643524),(1198,7895936130260004798553),(1199,218256615178244),(1200,8301904132363603255456),(1201,3286111874179291240596150509764612),(1202,1761433),(1203,314472436832327435990535225390),(1204,1148545463429234833),(1205,9408965497909331353757),(1206,554626153516774707917492453380),(1207,2056408),(1208,1026943871617933408),(1209,3691372589),(1210,8523276326),(1211,3763523139640452431888),(1212,3837170490052855488520),(1213,141570425727713258927646348601890483273732),(1214,193135270371347692210505252868),(1215,14610226646838981910546),(1216,14757827656764711682078),(1217,67401968339036117913903126),(1218,35738289020969),(1219,1053962173263740972),(1220,33549388792942766262992900),(1221,1053962173263904832),(1222,1053962173263806516),(1223,3837107435809445978117),(1224,3579064689608527872017),(1225,4685950429615417049104),(1226,752158315127275528),(1227,463926291654434857),(1228,1153061708313092311),(1229,29319771890904533960081453),(1230,1053962173263822902),(1231,1008892082800304153),(1232,69825498636353),(1233,14610393306415957008400),(1234,29140078370836),(1235,65289927304971268091985975),(1236,69823350677529),(1237,4686004467858848030740),(1238,1053962173263708200),(1239,69826907979841),(1240,74357498236005662736236599),(1241,69826908004383),(1242,8523792463),(1243,237708063957665923211175624720),(1244,69826907480095),(1245,292768063391211537),(1246,314472437201334384956046753822),(1247,4362461225),(1248,6510092319),(1249,4362330137),(1250,162180246945796),(1251,3837233542096906035205),(1252,53332220174368),(1253,1582159184633006681145596606324752),(1254,7084396500551491420312),(1255,4353900032386247475235),(1256,3837251552646923583513),(1257,69823350808617),(1258,8264956587270854148140),(1259,468400752277372933),(1260,396351403905458196),(1261,3726679194937695027225),(1262,14462819353826146312208),(1263,42540468498610611526863061594822557737),(1264,100067638698036),(1265,53330676416537),(1266,3246811620502199762961),(1267,3837125451857222836232),(1268,292758717542408217),(1269,64874877280281),(1270,727940178934492593807220350984),(1271,468400752277348360),(1272,3837377657284981891077),(1273,125907236061347),(1274,14610172622886114959385),(1275,2393517470617405200426043208499204),(1276,3837170491702391414819),(1277,982955825293259964260374749202),(1278,1148542164492017842),(1279,38387748452091342000267285),(1280,3579019666808272953369),(1281,99517815881782),(1282,31435318297265438485454873),(1283,61029741183022),(1284,869298644078395420),(1285,31435318265738591692202009),(1286,3579064697305511960584),(1287,1157550457016320096),(1288,8264992624863697272860),(1289,35736879570961),(1290,3246847647099859902472),(1291,14905257468874591666192),(1292,571987392601604122),(1293,69826908110903),(1294,8523595841),(1295,56629211357225),(1296,5638727773255976118991888419274760),(1297,463904850170945558),(1298,351316508619907097),(1299,193138293128627600349265543184),(1300,69822679695386),(1301,1071984270166646947),(1302,160630891567247797179630826405533975986210),(1303,69823350825001),(1304,436884901003075609),(1305,2109588495269298967992738181750792),(1306,1153061708850094302),(1307,1605779),(1308,499957839600238641),(1309,499956736397221924),(1310,1346637318593495086),(1311,32039854985026453547294738),(1312,869298094389772316),(1313,1783468337620508688),(1314,531485786106380338),(1315,815249400700108957),(1316,69217681669002059599462444),(1317,869298635421351964),(1318,27203708912655321822101522),(1319,61029741240366),(1320,69826371133527),(1321,9445602264932588716189),(1322,129208187396260),(1323,3837386668332997222408),(1324,1148553160010948806),(1325,1148541614467629209),(1326,216057726263300),(1327,215425142586392244015402713092),(1328,887309743919513732),(1329,3911101602428973498372),(1330,3246811622151735681029),(1331,9445881507354026639520),(1332,126454307012705),(1333,1153045214162165920),(1334,1769651),(1336,4685950429615417262151),(1337,64877763452978),(1338,3173164278886158188548),(1339,2393537275542229060697059556999172),(1340,69825498456095),(1341,53330676473887),(1342,15369396357),(1343,534855084482324628209549164599),(1344,9076838541686392299686),(1345,35667112099754152328241177),(1346,178672921362436),(1347,35667370430758769427931209),(1348,9408947492308324597938),(1349,33249297426088779860983830),(1350,292187098568775836954656432198),(1351,67103352950386161659338793),(1352,14497276100),(1353,14647169698224553762867),(1354,1004356049123803168),(1355,103366241173541),(1356,1787958192144269316),(1357,1112516666678681769),(1358,31435871735624144043712520),(1359,144297005506039699775348035013817909190686),(1360,1720389),(1361,38387305887874954501283856),(1362,454906446874968093),(1363,3726674691338067550236),(1364,193134666092882810383789850628),(1365,3726679194937694912537),(1366,218256615178265),(1367,29139474292761),(1368,53330676359185),(1369,8560081976655387877385),(1370,3911115110477398876197),(1371,217710416633934),(1372,4095582551213219135492),(1373,237713202408993703785947955224),(1374,35666558697440188184322073),(1375,193135270740314107678650736649),(1376,3800421132487614603289),(1377,99517413482653),(1378,2393542227302386215730607370190868),(1379,193135270371347694958948777988),(1380,14462814860124271362078),(1382,29140413898787),(1383,1153052361994117289),(1384,9224480048271284650147),(1385,579412764393117491623286251654),(1386,32040113293504824562081837),(1387,1153061709118496927),(1388,125908578615429),(1389,7711207445555250233352),(1390,178127595151369),(1391,125907236061283),(1392,6346382552037966684181),(1393,1108014716520554662),(1394,91882088771732427979923472),(1395,1787984580960362514),(1396,468429891147571236),(1397,3557007379),(1398,55531981414441),(1399,4353900032388126613551),(1400,1148555907380265115),(1402,982960058120237779526650839044),(1403,9445881521098995540151),(1404,118210789040281),(1405,55012803315556163010199704),(1406,391847256133115929),(1407,6715371477258046119973),(1408,69518842829886841382387753),(1409,8338788606713825362083),(1410,3578997135614587117588),(1412,9445881518899301408958),(1413,3246955748884884955141),(1414,869294787264872476),(1415,64875347238950),(1416,7084364974254185283648),(1417,124802489270322),(1418,1148555360443310255),(1419,572022030774812719),(1420,69825901109295),(1421,1859780),(1422,127558718136453),(1423,7785341243557791547526),(1424,69218087569438072414289984),(1425,262473817026211141840735059986),(1426,31435650374687562141933576),(1427,217710081089614),(1428,999917328065290387),(1429,1040457421293019305),(1430,135805257162916),(1431,2023640),(1432,1144042962843959422),(1433,3837377684774920298501),(1434,1053968771273293926),(1435,314465787076142179538849464344),(1436,14610258198427135770654),(1438,815246651317002387),(1439,76771438602466569012625424),(1440,3837359656632313913361),(1441,31435871735624143573909512),(1442,127558718480580),(1443,4685936917165052977193),(1444,463901001746030614),(1445,3911146635674320617488),(1446,3726679194937225101328),(1447,54429986775078),(1448,212949262803023434589264822288),(1449,688321261383786147337877004296),(1450,1148555359436677303),(1451,9445804945609598566544),(1452,819684821747048457),(1453,4649079464410648657936),(1454,3246811622151467221009),(1455,3579064689608527888401),(1456,69826907979823),(1457,1148547112495489214),(1458,633894820470041526278451675180),(1459,531454995149824019),(1460,1031427680909017251),(1461,3557138458),(1462,128658230165701),(1463,7711207445555250249796),(1464,126458870857830),(1465,3320765249776070795294),(1466,140204578537635),(1467,4353679326865300561939),(1468,128107199168677),(1469,999917878962077879),(1470,17114816741),(1471,15089873544343584096289),(1472,3837377660033761067016),(1473,571992890495311913),(1474,69825901027369),(1475,807168341448910074680627986440),(1476,15301681193),(1477,140753461706833),(1478,7268485587786221010961),(1479,4685824311230846017565),(1480,237708063293524588113074257929),(1481,27204004155125098099204114),(1482,1031423831544315944),(1483,846776247694762117),(1484,16322195845417702990692356),(1485,139648446742625),(1486,2877984834766256807965),(1487,574474000999981850562608422937),(1488,35737148006417),(1489,33551602609421386141720622),(1490,237708063994631475549702422552),(1491,125359358738477),(1492,35667149065308140994945062),(1493,35667149065323534627414051),(1494,35667370430758769427734575),(1495,4353827965996116385811),(1496,1765480330611736622),(1497,1144045712696983723),(1498,436900846807425041),(1499,743151119899574340),(1500,6778429481),(1501,468429891147571241),(1504,63475874371180876157657220),(1505,887303694256808068),(1506,3800484190580187258921),(1507,125908242964587),(1508,72241951644974087838982284),(1509,328789163828871193),(1510,14462598670296438546457),(1511,2393547186014309604951135560605714),(1512,31133492715770146243985424),(1513,9224480051020600803506),(1514,14499672300780288917508),(1516,69826370846775),(1517,128658230149331),(1518,140753462165553),(1519,160628897400700898990259289275616456736772),(1520,35736879603729),(1521,3556933651),(1522,5570469924),(1523,262470492037372738455480713220),(1524,887299847174111366),(1525,8523427195232413958278),(1526,15369699461),(1527,4353854989794112364614),(1528,531474789715075142),(1529,3726593612799805726740),(1531,23576451797930922918289433),(1532,213311698903056),(1533,224306412503085),(1534,432395047485677596),(1535,224306882265133),(1536,47832917008409),(1537,887312491423703173),(1538,6973684503756694421532),(1539,58035376137028565107843224),(1540,2393579372455331024838282736435204),(1541,89070643503128),(1542,257522056869069617990144770052),(1544,436897547668693017),(1545,125355600224296),(1547,64681442464497535822315536),(1548,1008906378532102207),(1549,6107316266),(1551,14499595728040543535108),(1552,193134666203617325718492618768),(1553,531478635455094803),(1554,1787958192144326660),(1555,218256615251993),(1556,9408893445813724438725),(1557,1053969871523299546),(1558,125358420099204),(1559,1053968222054465700),(1560,30240126771225),(1561,29319329110494471545749529),(1562,463924643527991334),(1563,14161264795),(1565,47833118335001),(1568,123159665328280),(1569,125357211877440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eaa537c0d317c5 0x13c1f783dd120a 0x1ec43d286510926 0x76410388cb0796) (w 0x1ebc4508245102e 0xbac18348a19772 0x12343d24acb83ba 0x2c1e2bf85d495e7)) (q (w 0x29bc40688130d62 0x110c22884970e2e 0x2cee01687a708b2 0x12744098bc708a1) (w 0x1ab25dec10b14de 0x2ebc2ea83dd0afe 0x1eac5de8669017e 0x12e410387a51676))) (q (q (w 0x20840ec81eb03ba 0xb43d3881705d2 0x2ee409887af0f5a 0x22843d68af31142) (w 0x228624b84508d5b 0x2a7a59dc6031511 0x132428a8b4f0532 0x120461a88f90a96)) (q (w 0x15bc2f9822507ba 0x51c1b1813c953f 0x146c3d782e30a62 0x17ac1e5811f0a1a) (w 0x4f6301861108aa 0x47c0a383631885 0x2d3e22a83d30826 0x16b42c582a10b19)))) (q (q (q (w 0xa864c5860f0a42 0xc3c08f8c030e01 0x4f422a82fd05f6 0x2a7c3d88b4f0542) (w 0x11443d283e50ade 0x17cc06180150f1e 0x9143d388a10f56 0x2bcc356877b09da)) (q (w 0x1bc0e78218827b 0x2c840a381bf00e2 0x14f4621406f862a 0x47c037831306c6) (w 0x111c2f485e5089a 0x541f284450542 0x110c3d585f30186 0x2b0c621406f89da))) (q (q (w 0x1c7c22b870107a6 0x2a7c3d882a100de 0x9143d387a507ca 0x543c78447088a) (w 0x1ab43bd84ed0186 0x110c3d585f315e6 0x2e5c380406f827a 0x111c2f483631586)) (q (w 0x12e45d18462827b 0x1ecc263861916c2 0x10e42c8834f002a 0x1e9422187ab0be6) (w 0x1bc57986ad0ef6 0x543d941cf848a 0x209c3c7861d0433 0x8945a842a1941a))))) (q (q (q (q (w 0x17bc10c444d92ee 0x86650682a10f1e 0x17d43d980150f1d 0x2d843d942a18bde) (w 0x1e9c3c78b51002a 0x228451f88a89143 0x47408d82190172 0xf8c27984ef0856)) (q (w 0xf2c22c83ef07e6 0x1a942288455093a 0x13c2c885330972 0x13b43d387a50ade) (w 0xa84037871715e6 0x73e0e786ad0ef6 0x239c1b589930c39 0x86c14583db0666))) (q (q (w 0x94c30680ff08e2 0x11440278bcb093a 0x543d9858f0f4a 0x1c042b582fd069e) (w 0x76410982110f5e 0xd8c561813d139a 0x1c5c15081cf0eca 0x1dec1228af300de)) (q (w 0x1f82037c4ed0d5a 0x4f62f8856307ba 0x73e17d81fb0629 0x29bc5938ae71555) (w 0x8665738aac83f7 0x10342bc85a30b81 0x5dc1578a6b14ce 0x1fe41d383a50c66)))) (q (q (q (w 0xa86122849b1132 0x11c63fa8bb90f15 0xdb4177823f1601 0x543a7879f088e) (w 0x1fac45887f902c2 0x1c243a189051586 0xdc4150872682c3 0x1f7c4df88511386)) (q (w 0x2f8425d87f50b1e 0x1fc20b0c47102c2 0x1dd20b0c161097a 0x1fd40b0823f8b26) (w 0x53c14a8b9082c3 0xa861d2825104ae 0x2eea238c97912f5 0x1fd42b585e11542))) (q (q (w 0x29c22d86188d5b 0x1aa432586b10afa 0x2fc251867d101a 0x7740f581e5005a) (w 0x15fc35d89128fc3 0x55c3b587e10baa 0x1943e7847f0ff2 0x1f7c174882108a2)) (q (w 0x14a42eb85e10bc6 0x14f41e581dd03ca 0x177c356802d03b2 0x175e1228651102e) (w 0x15dc2ef88310a71 0x1ab617485d70eba 0x1aee308860f1669 0x9923f0c06d028d)))))) (q (q (q (q (q (w 0xd6c30d8585147a 0x17ec1778975043a 0xb5404a48a18706 0x237c14e830891cf) (w 0x25ee17789138296 0x30425281331499 0xc8c1aa814b074e 0x4ce1b682ef0bea)) (q (w 0xc9c30d4a3d8fbe 0x29ec14e43278c3a 0x29a2526c02d06da 0x1ec445887f9002a) (w 0x1ec445887f89543 0x2c245b684549557 0x6141d3836b0c66 0x16bc228849b0e4e))) (q (q (w 0x168c5b645af8c0e 0xdac31986290a7a 0xce43938185074e 0x17842228447006a) (w 0xbe438485af0bca 0x1d0c3038aa10fe2 0x16be3d88aab002a 0x16bc0b083370eb9)) (q (w 0x2aac3d880150e86 0x8fc3fa4161866a 0x18a211fc1ff0406 0xa2c4bb45af8c0a) (w 0x2aae0c18b5c9543 0x186c25d85850d21 0x17d44ba822106a6 0x124c3e74af385de)))) (q (q (q (w 0x3002580c3430e4e 0x6c43ea4b2186d6 0x1fac590870906be 0x1e7c1a18727120a) (w 0x1b2c2534b2182c2 0x1d0a1f0c66307c2 0x3b43ae8aab1642 0x1c9c58089050fd6)) (q (w 0x5843cf83410686 0x34406b83be894f 0x13c08d8119136e 0xdfc1c084a707c2) (w 0x1d741d087df1802 0x2c0427685f50682 0x1c9c48287eb01da 0x1fe40b0879f0686))) (q (q (w 0x24143f580ed1116 0x5843cf83430e4e 0x742253cb7107c3 0xb5c52982830546) (w 0x129c1af840100e2 0x11541e985788547 0x23ba331c3410886 0x1fac331829f081e)) (q (w 0xd0c1f087f1098e 0x13d2331c7f90802 0x16f621485bd1232 0x1e7c2fa866310a5) (w 0x23ba331c7f902c2 0xf842c987f507a6 0x13042de49058686 0x16f631685c10b8a))))) (q (q (q (q (w 0x74414183b1054a 0x1dd403882d70546 0x129c1af8663120a 0xf843f884910802) (w 0x9b2151c3430e4e 0x67c5298315047e 0x1774273858d011e 0x2d8c31485af0bb2)) (q (w 0x168c35d835f07c2 0xfc2047c2a3166a 0x25dc46e87cf0086 0x25c10e855b0852) (w 0xc8c19085c10b8a 0xdac1d7879711b6 0x1c2459a85a3011e 0x27ac17782a30fbe))) (q (q (w 0xf843f88491116a 0xd043ae83430e4e 0x23e0b0879f0bea 0x2b4c3338bff0ee9) (w 0x1e5c1ca8393012e 0x8fe3ef8709075e 0xf043ee85ab0b79 0x4a4271816484db)) (q (w 0x102c11f826d0f06 0x27ac1af8709011e 0xf843f88491116a 0xd043ae83430e4e) (w 0x23e0b0879f0bea 0xf042e281ad086d 0x1e0c425817482cb 0x59638481650772)))) (q (q (q (w 0x5941d7892716ad 0x186c07184c10b2e 0x1fe41c1888b0c3a 0xa8c2fa83e1011e) (w 0x5843cf82ef06be 0x23e1f087f114d2 0x16142ea8b9306b5 0x39426288230b06)) (q (w 0x222c43d88530c36 0x27ac45a84bd0706 0x23c31a87f905de 0x1d742fa83e10fe2) (w 0x1e7c1a183410e4e 0xbf442d408f82c2 0x58451e879e82cb 0x1f3a047c08f0f62))) (q (q (w 0x8c4434161891a 0xe9c1d581590136 0xc340c98117023a 0x19e211fc30905d6) (w 0x2fc09280df0cda 0x15fc2c085d506b2 0x1edc25c827b0d52 0x4c4085802d0fbe)) (q (w 0x205c01382e914d2 0xa8e047878b1042 0xa8a1adc3a706e2 0x1462151c35b0302) (w 0x2fc3db85d50afe 0x20433680df000a 0x6040ca836f1672 0x9c15183ab074a))))))) (q (q (q (q (q (q (w 0x1f7c1748821102e 0x42c047878b005a 0x1aa2151ca690262 0x11742ea857f12a6) (w 0x2ed404d811b0222 0x270c50084b91842 0xeac06d828d05d2 0x64c537823f074e)) (q (w 0x1f7c0b082a30e4e 0x28f4047878b005a 0x1e2c3ef86be8223 0x289a088c111011e) (w 0xd8413641619562 0x1d72151c63505ae 0x9b43ba82dd115a 0x23c3c587090546))) (q (q (w 0x2f3a136c1110f62 0xdac1c8879f05d2 0x1ec401687df04da 0x1e2c53787430222) (w 0x2c2c612426d811e 0x15f435488c70f9e 0x1f7c30e861b09e2 0x12e4047878b005a)) (q (w 0xebe613853286b7 0xd321dcc02d15e9 0xafc23e82450c1a 0x12c49c80a501c6) (w 0x196c34b864b00c6 0xf9c3e78b0b0772 0x132c27787eb0886 0x186452882870982)))) (q (q (q (w 0x15f42bf81770fba 0xebc3ba86a914a6 0x9b43fc835b06d6 0x29bc01687df0e12) (w 0x124425c808f0f16 0x1ec425e87430e4e 0xebc3ba426d8222 0x23c3c587df06c2)) (q (w 0xd6e1748358857f 0x2c2c1dc8679024a 0x294426584f10f9e 0x15f42bf85810c32) (w 0x18d43fc83af0d52 0x29bc01687df04da 0x1e2c15f84910972 0x12f43a18727011e))) (q (q (w 0x1ec2136c1110f62 0xee608882bf868e 0x21ec5288299149d 0xf844b287ea87c3) (w 0x1e5c52943e18ff2 0xc1c3ba81d905aa 0x1c2431a82e9115a 0x1d741f0808f0f16)) (q (w 0x1ec413681a90772 0x9b625e87430222 0x446088833b0f61 0x1f7c1dc89db0e4d) (w 0x23c3c582e704da 0x1392088c1110f3e 0x1d721dcc6050f2e 0x1e2c13681111772))))) (q (q (q (q (w 0x2b9c4634111811e 0xdc41b78b4a84db 0x129e04c83f087c3 0x138e42481af116d) (w 0x25a2272c8ed0e85 0x22c43fc884905be 0x1fc438486ad0aee 0xb7e047878b0222)) (q (w 0x1e7c0f2833b0eb9 0x20544b5890c8a67 0x181c2d5879f012a 0x1364584862d103a) (w 0x1fc438484450c22 0x23c3c587270222 0x14242188b348b7b 0x4443f8863916c6))) (q (q (w 0xf5412c805c8bb3 0xc3202ec415016a 0x1dd406c88150a66 0x174034806b0e86) (w 0x17242e285ab012a 0x1e2c39387090862 0x4443f88639011e 0x176c27b845080bb)) (q (w 0x2cd42d186290b8a 0x176426f805d0d76 0x1f541da86390b7a 0x17608887f10e12) (w 0x1c9c02e81b109c9 0x4443f8808f0f16 0x1a0446d87ea80bb 0xe44174879f069a)))) (q (q (q (w 0x1e2c393805d06d6 0x4443f88639011e 0x1a615585b080bb 0x1ae17488db0f3d) (w 0x1c9c047878b071a 0x24cc04a40b586d6 0x5cc275840b00d2 0x17408887f10e12)) (q (w 0x1aa034c7eb016a 0x1fac034881d0f52 0x18e4047878b0e12 0xdac39381110fe2) (w 0xd34122868a80d3 0x142c21a87a90f3e 0x1c241b58069092a 0x1fe4047878b005a))) (q (q (w 0x4443f8863900ba 0x1e2c016885280d3 0x1b3c1f9406b811e 0xcec3ae8651009e) (w 0x10a4260806b0f3e 0x1fe424a850b0a0e 0x18e43e7849300ba 0x1ae39381110fe2)) (q (w 0x1b7c3a18c2716c9 0x15f42e5859d0976 0x1c9c0168b610c32 0x1fc431c808f0f16) (w 0x2d602e87f90222 0x3643a18bfd16c9 0x10a41f88461115e 0x2d426084cd0a12)))))) (q (q (q (q (q (w 0x1f7c3ae8651009e 0x1743fc808f0f16 0x1fc431c87cf0926 0x1fac03487270222) (w 0x3b4445406980d6 0x1a419d879f016b 0x1fe4393806b0fd6 0x23b4393405d80ba)) (q (w 0x6c43a1808f0f16 0x17608887f100ba 0x1a61748aa7060d 0x23c3c581110fbe) (w 0xb7c3fa406b8262 0x1ec41a5835100d6 0xd42035c08f00ba 0x1743d8834b05be))) (q (q (w 0x2fcc186405d811e 0x1d0c02e87f501b2 0x1e2c39387df00d6 0xcfc3cf405d811e) (w 0x1fe2035c05d147a 0x1c243a18b3709c6 0x42c08887f10fbe 0x1ac3ae85d700ba)) (q (w 0x28f43cf808f0f16 0x96409b889c84b3 0x1f7c4df88210296 0x1e2c035875d05d2) (w 0x4443f8849b011e 0x126c3f8406b80ba 0xafa12cc05d0222 0x243a155c05d00d6)))) (q (q (q (w 0x1fac21c8121090e 0x2fb44b2845100b6 0x115c1e58bbb0fea 0x13043e7889f086a) (w 0x18e432882590a0e 0x1fc403587b1036a 0xaac3ae805d0222 0x176047878b005a)) (q (w 0x296400a881b0035 0xdac19a8701073a 0xec0088a030666 0xfc01e80130012) (w 0x1ae37b808d0116 0x278c1b78bb51841 0xebc174814b103e 0x9c413f408f8dfe))) (q (q (w 0xd8435482d70af6 0x1b4425c808f0df2 0x76437383af03f6 0x6c18384c1097a) (w 0x11fc24a8c0b08fa 0x444268af90886 0x1bfc00980090076 0xba437b808d007e)) (q (w 0x1b9a035c06b0dea 0x6ac0a589bf113a 0xec008812102ee 0xe437f80130012) (w 0x1bc2047c49b05d2 0x1bd40478111867e 0x2c1a047c6f70672 0x5844df8851017e))))) (q (q (q (q (w 0xc2401686ff1562 0x12e408882e90296 0x44047801b102e 0xce437a80130012) (w 0x1bfc512408f8dee 0x23842be85448223 0xf742b18bf10d5e 0x1c1c595805d0dfa)) (q (w 0xfc37f84ed154e 0x58647685f30dee 0xdac49e85e91881 0x58400d86bf103e) (w 0x29bc40b86f101b6 0x1bfc17481110612 0x44004895d0dee 0x44638180131816))) (q (q (w 0xe7400a88c50dcd 0x1bd4501833306d6 0xe840478c0b0222 0x4c004803b0022) (w 0x1bdc046808b007a 0xcd437b408d80d6 0x3644a086e6811f 0xeb419e8c0b0612)) (q (w 0x44199836b0762 0xf400980090076 0x23c37a82e90dee 0x2582088c08d0df2) (w 0x1b441b0849d0362 0x36437388ad08a2 0xca43788c0b0612 0x24008833b067a)))) (q (q (q (w 0x17a417486f70026 0x23c37a806b0222 0x1a035c08d0df2 0xd4c1d2881704ea) (w 0x2362f783730612 0x24008833d12b9 0x1bdc035860d0026 0x1bf41ee80a6811f)) (q (w 0x77422a89630796 0x55c3b58a6f01b6 0xba42b28309060e 0xcf437a86f11816) (w 0x2400883350676 0x1742f685db0026 0x1c2c30687030c16 0x23c37b806b0c0e))) (q (q (w 0x236174808c811f 0x44004808f0e02 0x1ac303870b0026 0x26ec49741118dee) (w 0xce419b8c0b0de2 0x18742cc81110dea 0x1742f68b190c36 0xdcc30687030c16)) (q (w 0x4c00880090e02 0x1ac303808f0e16 0xec433406b8dee 0x1bf2047c47f0072) (w 0x1b5452d8703090e 0x1bd4047870110c2 0x1bfc00980090022 0x23e03585f5007e)))))))) (q (q (q (q (q (q (q (w 0x5dc088c8e500d5 0x23c09083430e02 0x4c01c803b08fe 0x1c2a047c0090022) (w 0x1814260816190a6 0x2574426825988ea 0x2401d8011011e 0x1ac2fa803f0026)) (q (w 0x2594381408f88fe 0x23c00d89570906 0x23e00980090022 0x1bfc0d48a4d0e01) (w 0x4c00480110036 0xc1c01c803b0242 0x9c603586f505ce 0x9c413ac4bd0dcd))) (q (q (w 0x4c00480110036 0x1ac37a82e70612 0xaae46986f284e3 0x1c1c42e813b0e11) (w 0xf418a81d9119a 0x176c1558363007e 0x115c22883cb0bd2 0x30c0de86f110ee)) (q (w 0x4841a181770e02 0xec0088271068a 0x20c01c80130012 0x4ee03585f50116) (w 0x45c27888bf08c9 0x6f603585f501da 0x1ac426860502c1 0xfc01d84750982)))) (q (q (q (w 0x1b5431a862a82c3 0x441b6888b0df2 0xdac03580130012 0x1c0c076808b09ce) (w 0x4ec60585f502c2 0x9c6434801300d6 0x191c33784bd01c1 0xbcc278811b0042)) (q (w 0x236c2428afd05e2 0x6c381806b01da 0xaae00980090022 0x25bc1558b2f04e1) (w 0x6c0b08703037a 0x4ec60580090022 0x1ac2fa808f0026 0x5861ee805c8277))) (q (q (w 0x24008835f04e9 0x22440a041bd8026 0x2760c8809c84e3 0x9d609d84590939) (w 0x18d40df85df0b5d 0x182423e82710b4e 0xd0437882250e12 0xfc01e803b037a)) (q (w 0x64c37c817700d6 0x4c00d81870dce 0x1c0c22180090022 0x34c566896284e3) (w 0x5fc0c8811901b6 0xdac14a82710dea 0x17d4191832504ea 0x4400d8c0b00d6))))) (q (q (q (q (w 0xaae04780130012 0x1bd415581151029 0xc8c192836b04e2 0x302c13a806b0bea) (w 0x43440a42718026 0x1ac0098c0b04e2 0xe1c20988ee84e3 0x22c00888bc8557)) (q (w 0x1be40c386e7037a 0x24008801b0326 0xafe0bb80131816 0xb8c258892b1199) (w 0xe1c477814100ea 0x110c15582bf05bf 0x1b9c13886f5037a 0x5dc0c981870df2))) (q (q (w 0x6c041803f0076 0x4c60580090022 0xb7a138c2750e06 0x20c01f80090076) (w 0x247a155c3ff0886 0x11c412986d105ae 0x28341f9842b158e 0x13c53280d10236)) (q (w 0xd0437889011186 0x6c37f88ef0796 0x1b9c37e806b1816 0x2403980110026) (w 0x1c0c13882ab0106 0x23c0de83ff04ea 0x4c00480110036 0x22a455082528557)))) (q (q (q (w 0x290a15fc04f1796 0x9c07089f70cda 0xfbc072842b057e 0x2c1408d8a0d07e6) (w 0xd043788901009e 0x6ec09888ef0796 0x22c04186ff0556 0x302c00480110036)) (q (w 0x1ac2fa808f0026 0xc0c13a86fd04e2 0xb7e5ca87068557 0xca6008856f0ad2) (w 0x4415581110e01 0xaae13880130012 0x3221c6c04f128d 0x182402e838d172a))) (q (q (w 0xca40ec806b0022 0xe3442e82de8193 0xca40ec806b0022 0x156443c870685bf) (w 0xb7c38485a711fa 0x11f427488ef0796 0xec0ec83290192 0x110c045803f007a)) (q (w 0x302c13a87030dfa 0x179c18a40c98026 0x11f427485a70ab2 0xfc01e803b0c12) (w 0x277a16fc4430116 0x1bc44f588b517a2 0x12e418a83410bc6 0x13a427a842b0c6a)))))) (q (q (q (q (q (w 0x1bfc01d847d0982 0x6c035808b007e 0x110c00980090022 0xc52045c2df00ba) (w 0x1742b1808b0bba 0x6c0de80c905be 0x4c60580090022 0x9c403585f5011e)) (q (w 0xaac13a87030dfa 0x1c0413881108117 0x22c00980110012 0x22c41886f48117) (w 0x151c11386468193 0x1742ea85630cc2 0x1aa4465857f0afa 0x1bfc25c81fb0e0e))) (q (q (w 0xebc03585f514de 0x24008801b0dfe 0x23c04586f51616 0x4c60582750dfa) (w 0x1ac17780c904e2 0x32625e801a8117 0x4ca088c3430115 0x2400887010dfe)) (q (w 0x44603581110026 0x156c1f8857502c1 0x1a4c12d842b0136 0xf401c86ff055e) (w 0x8b20b0c24500d6 0x2e45d7832507ba 0x19ac34480df000a 0x233c0ca865f0c96)))) (q (q (q (w 0x9c1ba81610756 0xc24183829d03b2 0x1bf408586ff048a 0x1c0c380880105ce) (w 0x17d409d808b092e 0x23c03581110dea 0x4c00480110036 0x245c47e870681bf)) (q (w 0x2a7c384806b007e 0x6c37f80df0de2 0x4ec24b87030dfa 0x2404781110dea) (w 0x17d406180130022 0x32206fc08b00d6 0x32600980090022 0x119426388fd0da9))) (q (q (w 0x1c1c33480bf0172 0x2a7c48b81dd0e12 0x9c06483470de2 0xfc37f8309060e) (w 0x4c00480110036 0x125c38186fd0216 0x1bd4173813b0116 0x1ac2fa808f0222)) (q (w 0x26c129408b81be 0x96446b40c984a2 0xfc01d8443092a 0x37e045806b0bea) (w 0xd046058a830de1 0x17d403580130686 0x44606f870300d6 0xfc01e88970e11))))) (q (q (q (q (w 0xd0c60588db06d6 0x1ac17780130116 0x1b5408880df0e06 0x2400882ef1116) (w 0x302c06f870301da 0x44603580130686 0x1be209dc1370235 0x30ec38141118222)) (q (w 0x37e035811101be 0x126c090817711c9 0xec08880df0dda 0x37e045806b0072) (w 0x5dc0da88e50e01 0x23b4376849b0242 0x4c004803b0022 0x37c37a808b0072))) (q (q (w 0xec43e411180d6 0xd8403a40398072 0x299c46882d10282 0x6c431b850714d6) (w 0x30ec44586f90daa 0x1c0c01c8c0b01da 0x1b9c035808310fe 0x2400880130222)) (q (w 0x146c61740398116 0x162c30187071612 0x205c38481d9154e 0xdac36a8637027a) (w 0x30ec57e888b0df2 0x302c37e870301da 0xf437f849b092a 0x1bd404584ed007e)))) (q (q (q (w 0x444035808f01be 0xe400480110026 0x4616e85268013 0xf9a009c57100b9) (w 0x15042d840398a82 0xf628d805c8077 0x17201fc52100b9 0x153c02e406b8b4e)) (q (w 0x22e2aa805c8107 0x172047c55100b9 0x156402e40df8aa6 0x5862a082428223) (w 0x1720dec5410df5 0x15042bc41fb8c16 0x90e2b9805c844f 0x17212cc57500b9))) (q (q (w 0x180c02e42718c12 0x8e611c805c84eb 0x17214ec52300b9 0x16b402e42ab8b42) (w 0xb7e2d4805c85a3 0x17211ec23d00b9 0x8dc02e4235846a 0xca6478805c846f)) (q (w 0x1721cec5410ca1 0x24b402e43b59456 0xf9e47e805c87ab 0x172209cad700b9) (w 0x2b8c02e44159196 0x1216491805c88e3 0x17214fc541053d 0x2a0402e44e3904a))))))) (q (q (q (q (q (q (w 0x8ce119805c89cb 0x172273cb5500b9 0x21cc02e451b8b16 0x11ee23d805c8a43) (w 0x172291c80700b9 0x2cac02e4533959e 0x15465f5805c8a9f 0x1722a9cb9f00b9)) (q (w 0x26c402e45559146 0x15c6374805c8ab3 0x1722b9c63100b9 0x1d5402e45759512) (w 0x1446288805c8af3 0x1720dfc1bf00b9 0x22ec02e458b9676 0x1760e9805c8b3b))) (q (q (w 0x18b20e9c5411765 0x187a2a0c5ab0726 0x1bac23e85970982 0x236c10d80e30222) (w 0xf144ba888b1052 0xe0c17783c70792 0x1db404945a18012 0x7ec11c808a8127)) (q (w 0x243a745a784b2 0x16b6520878e8b53 0x270c4e5836f10c5 0xba418381e10612) (w 0x2dac2528bfa8b5f 0x16be5d085ae8b63 0x2522dec3df139d 0x243c140958012)))) (q (q (q (w 0xb1e00482c68baf 0x18ba2ecc0090f2d 0x243d446038012 0x182e00487b88c13) (w 0x10221e3c009078d 0x2420344098012 0xf2600483c8880f 0x1f1a1e1c0090785)) (q (w 0x243ec461f8012 0x18c60048a608c5f 0x2c7a323c0090fb9 0x2416446518012) (w 0x22600480888593 0x29fa2a8c0090aa1 0x245f4465b8012 0x19be00489a68cc7))) (q (q (w 0x239a01ac0090069 0x2415146798012 0x2600483b88547 0xee622182710bd5) (w 0x2e04146809b0b75 0xc9448e81591156 0x16ee11282e7005a 0xa82345c0e70231)) (q (w 0x194a150c3ab03ca 0x18602980610cb2 0x40c0b781630781 0x1f5c55481988207) (w 0x5be0bd83a682c7 0x364460419986e2 0x8b407289c48cb3 0x2372349c9751116))))) (q (q (q (q (w 0x1ab608e81190306 0x37a35dc5a50129 0x86c2a186bf84b2 0x2f6418f83db0b2e) (w 0x3b42fa8379157a 0x1ba603586268d9f 0x6a375c99f11a5 0x1ff2376c2fb05fa)) (q (w 0x18a2378c7bf12ca 0x15ca379c27500d6 0xf222b9c013007a 0x27f45b646f58a3e) (w 0x1be614c859e8def 0x2ec25281f117cd 0x2dac41088170b22 0x1e1a37dc7710fae))) (q (q (w 0x1bfe37d86fd8672 0x1e6c381c9750fe5 0x1bec1a187868e0f 0x1bfc048879a8e13) (w 0x1c243d68771056e 0xd0c3d646ff8eb2 0xa6e14d82408e13 0x15cc01e83d50a72)) (q (w 0x1c9e17785d48e17 0x1bec3c383450dfd 0x1d0e00a87f28dff 0x17d43a7c3350f35) (w 0x1e1a3aac6fb0f0e 0x1db637d875d8682 0x11cc316803900d5 0xa7411a85788eeb)))) (q (q (q (w 0x94c13d88fe853b 0x15943b887cb009e 0x1d6411286ff0e46 0x1bec3c3874f0eda) (w 0x1fcc41383268af3 0xa2c15c85730cba 0x94c5e583f30436 0x1efc1e5856f009e)) (q (w 0x105429081d90f96 0x1db43ac85790026 0x1f5c2c987ef0eaa 0x15e637f87230ee2) (w 0x27ec12a80490c95 0x1d561bc88988e9f 0x1d640c5c3370315 0x1bfc39185790f5a))) (q (q (w 0x1db612286fb0f0e 0x10dc043803b0165 0x18ec29f829f07a6 0x8342bb8a550eda) (w 0x2e9c37d87870af2 0x30644c2429f8ee2 0x1eb43b8829f0eb2 0x274c3f9476d8af2)) (q (w 0x1d64375876d002a 0x1bec3c38771053e 0x1bfc39185790f5a 0x274c3a18c18853f) (w 0x1e1c3b886eb130a 0x1c8c2bc87ad0df6 0x22c43f946eb8dfe 0x62c14f85790f5a)))))) (q (q (q (q (q (w 0x15e43d686eb0eb2 0x1bec3c386ff0e46 0xa7e3df81168317 0x23122bcc1330f35) (w 0x1bae19b873f1832 0x47214fc10b053d 0x564405809b0f7e 0x9cc1d583a7051a)) (q (w 0xa7c08582450316 0x1bac3c380d90fae 0x12da14fc99f0e7e 0x4ac24e885b08da) (w 0x179c28f83c308a2 0x2c745b685df0bca 0x15dc52a853f0a72 0x42c236c18b0412))) (q (q (w 0x65c37646eb853e 0x65e0c58363148e 0x1bee09887d700d1 0x65c3c386eb0fde) (w 0x65e1d0810b053e 0x65c10280690f0d 0xa7c09886eb0fde 0x1e1a0cbc18b0fae)) (q (w 0x3064587429f902e 0xcdc3cd46eb8f36 0x1bfe01685f50f0e 0x1e1c3cd8c1912f5) (w 0x1f5c37f8345067e 0x244a0cbc1970e46 0x2d0a37fc2e7005a 0x1f2c2b187e70ffa)))) (q (q (q (w 0x65c1a387ac8e87 0x1bec23687ee8edb 0x65c3d6875d0eda 0x9fc15285c088db) (w 0xab237dc2090aee 0xc841a9821b04ba 0xd043d642ad85de 0xd1c391475d832e)) (q (w 0x1e1c174830901b2 0x1cfc0cb87ad0eba 0x104421b419788da 0x2658a80088823) (w 0x22a055c0ab0821 0x2e143ac441187b6 0x7b4552446d832e 0x1db60cc88348ebb))) (q (q (w 0x1d642c784bb17c2 0xeac15a8771832e 0x1d6400a873f133e 0x7bc5ef4783832e) (w 0x1fec42e81c7125e 0x110c1e585d50fce 0x284c22884570872 0x1c8c28787d70b1e)) (q (w 0x17c40cb87591632 0x65c5dc8758838f 0x23fc2cb8bdc8f17 0x1fbc3cd8225124a) (w 0x1e5e3e581970eb2 0xf2c1be865d07e5 0x127422c88ef12ce 0x284c3f98b19038e))))) (q (q (q (q (w 0x1e5c19a87ad0f06 0x1f5c39187bf009e 0x1f2c3ac87ef0ac2 0x71e0cb82270be2) (w 0x1e6c11286eb0e11 0x65c3ac81c70672 0xfa44cb41c78be2 0x2ee43c343e99152)) (q (w 0x65c3ac81c70ac3 0xb143c341c78fde 0x165c0758a8a8e13 0xa2c05185c50cba) (w 0x15945e58253055e 0x1e0e214804f07ba 0x1e0c0ec88650a79 0x13c1f883ef0796))) (q (q (w 0x1ff43eb8723093a 0x1d642b287cb07ba 0x1e0e0e38459032e 0x23dc1768baf0611) (w 0x30d4342821f03f2 0xf44286869d0d42 0xfbc1e5802b0a7a 0x1ff40c5852904e6)) (q (w 0x1d642b287cb07ba 0x17f40e38459032e 0x18b430186ea83f3 0xb5c16c87ad0186) (w 0x13041f584290b8a 0x165c29e84050796 0x30d42a5850d0b9e 0x1f2c1ee87fd0316)))) (q (q (q (w 0x11640cb87590aca 0xb663c185fd038e 0x65c3ac824903f1 0xe6404941f985b2) (w 0xb5c16385b70186 0x56c32e40938316 0x151454585cf080a 0x1712061c5fd07ba)) (q (w 0x30c2cb85bf0126 0xf743fe87d70852 0x11642fe85650f96 0x1e6c111821b0f06) (w 0x30e0cb8759044a 0xccc3f983ad11b1 0x119c26080e30c4e 0x1f2c1ee87fd080a))) (q (q (w 0x86c3c185fd08b2 0x65c3ac82250f36 0x174c18386fc8493 0x171405582850492) (w 0x177c2f385450b2e 0x14f44a580930a1a 0xf743fe818b0a7e 0x71c22c85650f96)) (q (w 0x1e6c10d87830bfa 0x65c3ac82d9044a 0x29c061409383f2 0xb6404983cb07d6) (w 0x15943e583dd0ffa 0x24e22c81970eb2 0x24c0ec89d5053d 0x71c294818b04e6))))))))) (q (q (q (q (q (q (q (q (w 0x216c448860a8127 0x11e407c85dd0c0a 0x2db2055c4970886 0x27cc4cc8b75122a) (w 0x30a2061c8b90402 0x1814061883f0b46 0x1c0c28f820113e6 0x1e6c56c80ab0036)) (q (w 0x71c0c58af9092e 0xe404987e70886 0x165c1578b8a8157 0x1efc2a588ff07e2) (w 0x1d640558723009e 0x2ae2f887cb032e 0x1f9a061c6190fe5 0x7e604980f990fe))) (q (q (w 0x74c01d82a90dad 0x17ac00d85c50b0e 0x18c407f842900ca 0xf2c1eb879b07e6) (w 0x14342e8853d064a 0x76447f82af0886 0x17c423f80e304a6 0x1c8c02781c70aca)) (q (w 0x1f2c0cb8759092e 0x92604987e703f2 0xa7e1f983cb11dd 0x165c16cc5c50852) (w 0x23fc15782490a8e 0x13c2b285f108fe 0x7e43e584970e46 0x65c3ac80930fce)))) (q (q (q (w 0x1c8c02782d88493 0xb663e581970eb2 0xf5c31880650185 0x20ec286879b0a7a) (w 0xabc16c85970a8e 0x11fc12981d911fe 0x125c391804f0be2 0x11f426081f90f96)) (q (w 0x159405583db0492 0x110c0cb8759038e 0x2fe2055c0930fce 0x2e401380c391ee) (w 0xcd44cf87ac8493 0x62c3768afb148e 0x1e1a1d6c723032e 0x92408e83ad0612))) (q (q (w 0xf2c1eb83f30146 0x14342e885170a7a 0x11fc12981d911fe 0x1c8c02781c70aca) (w 0x1f9c0fc87cb092e 0x9260cb87590126 0x9242a3859705b1 0x11fc47f82af0156)) (q (w 0x125c39185650be2 0x24c3f381f90f96 0x1c1a055c1970eb2 0x1f9c05586050c1a) (w 0x53432540ab8126 0xeec4f2811d0232 0x5345a841f981b2 0x30a124c11d0232))))) (q (q (q (q (w 0x29bc3eb824901b6 0x28458584268187 0x1c8c53780c300ee 0x1f2c1e583f3092e) (w 0x1f9c24b88ef0fce 0x88c10f822501f2 0x65c3ac85650156 0x267c08d40c38126)) (q (w 0x2be4426872301c6 0x24c3f3860d0072 0x1e6c19a87ad0c9e 0x65c3ac80ab044a) (w 0x71c0c580c30f0e 0x2e4413896c81f3 0x46c08e8a65074e 0x3e424b8723133e))) (q (q (w 0xcd439f87ad17c2 0x62c06187870c9e 0x1e6c10f82230fce 0x71c04980ab044a) (w 0x1c8a061c1970eb2 0x1f2c01c804f15f2 0x1e6c04987e70186 0x65c3ac80ab044a)) (q (w 0xe457c87be8187 0x8943cd80c301f3 0x1d6404987e70156 0x18d43f94093832e) (w 0x1bac23680ab8f5a 0x1e6c11280930be2 0x2172061c1970eb2 0xf5c29e41c787d2)))) (q (q (q (w 0x62c10985e70dda 0x209c1d382c28493 0x46c449807b00ee 0x1a5c4fa82c285b3) (w 0xad40cd43ad813e 0xb6404f83ad00f6 0x34c33e867f0d2e 0x66e0ee81eb01b2)) (q (w 0x4740a68a6f1125 0x7ac0ee819b115e 0x11640c582730fae 0x94c47f80f9062e) (w 0x2be4391804f0aca 0x1d643e580390186 0x2e45a8419b832e 0xe9c08d811d104e))) (q (q (w 0x1cfc4cf8be1056a 0xbe419a8a470f5a 0x94c0ec819b0f0e 0x15940c587d711fe) (w 0x13c07c831708b2 0xe40618af90e46 0x66e3e581970eb2 0xccc19a86210c75)) (q (w 0x110c08d80e308fa 0x13c04980f90c1a 0x1d6401c8af90e46 0x66c10d87cb032e) (w 0x267a16cc0c305f2 0x1eb431d83e9802a 0x1c8c04982d9066a 0xb6601c80c315f2)))))) (q (q (q (q (q (w 0x26e44db80a1053d 0x17c41d086350fe6 0xb643c381f90aca 0x13c07c819b0446) (w 0xe40618af90e46 0x65c3ac80930f96 0x2fdc3d641f98fae 0x2be439187d703f2)) (q (w 0x66c11180390186 0xb643c381970eb2 0x1fcc31a835083f3 0x224c26088270c3a) (w 0x47407180b908fa 0x1e1c0fc8b0b0236 0x13c0cd821f05b2 0x183457c80f90e46))) (q (q (w 0x1f2c01c80c3062e 0x1d642f884590886 0x2f92061c093032e 0x209c0ae8465049a) (w 0xaf42458c2101d6 0x12ec55c40f9856a 0xbb401085470cd2 0xc1c18685d105d6)) (q (w 0x15942f8824d0496 0x30d41e58ade8337 0x7b43f787cb0e86 0x66c40b81d9048e) (w 0x1eb41d583a701f2 0x17c40c582730fae 0x30c3f381970eb2 0x14f41e5874281f3)))) (q (q (q (w 0x220c55a419b8186 0x7e617484bb026a 0x2aa41e580490e85 0x1e6c19e872311de) (w 0x2e1417481570ed6 0x1fcc40b81eb03ba 0x1d642f887d70c6a 0x55e0618093032e)) (q (w 0x19a40cd843d1625 0x1fbc0b1818f0132 0x7640f581dd03f2 0x20845dc814b137e) (w 0x17c43eb82e9102e 0x30c3f381970eb2 0x3e60ab87ad01f2 0xa642cd83a50155))) (q (q (w 0x17c41118aef0a8e 0x24c0cb87590aca 0x1f2c1ee83fc8157 0x15942f882730fae) (w 0x30c3f381970eb2 0x2e143cd41578316 0x1eb431a83350fe6 0x24c0cb87590ee2)) (q (w 0x143c05580f90f0e 0x28da049c4bb02ae 0x84442e801b0796 0x24c39f8ac303b2) (w 0x2ae07c87870316 0x1e6c112845f132d 0xc5417282f90baa 0x1d642f8850f0156))))) (q (q (q (q (w 0x284406187e7032e 0x1e1c049818b04e6 0x92446640ab81f2 0x24c50880ab0fde) (w 0x62c13980f90f0e 0x105427187088127 0x1562055c18b0126 0x103c5bc40c38706)) (q (w 0x51461b82850b8a 0xb7c2e088ef05c6 0x24c4468647033e 0xd8416b83a10156) (w 0xd840a340f98316 0x23ba07cc18b01f2 0x3e605580f905c6 0x1fbc0cb89170eb1))) (q (q (w 0xcf43c3879b0156 0x3e607c81578686 0x76415f80a31795 0x5dc08d828501da) (w 0x1d6402789710316 0x1c8c05589eb032e 0x25c2ec41638bea 0x2bcc46d87f312ee)) (q (w 0xfcc0b183c106d6 0xbbc45a89eb07de 0xd7419a879b0bea 0x25c404988ed0f0e) (w 0x1cfc0c582d70156 0x65c3ac8723009e 0x2ac47783cb05c6 0x55c37880f90f96)))) (q (q (q (w 0x2f844df876c81f3 0x163c0cb87590976 0x15820abc0ab0fde 0x62c13981571422) (w 0x2ac3f781970eb2 0x58e19c857882af 0x1e2c3f7419b8fae 0x66c3c341f98156)) (q (w 0x66e07c87ad03f2 0x22641d383e90fe5 0x127407f833306d6 0x6c10d844708a2) (w 0xc4410881fb04a6 0x21c44e6834f03b2 0x1d6402780930316 0x2ac4b8872302ae))) (q (q (w 0xd443d687cb032e 0x65c07c819b0037 0xc1c4aa830c81f3 0x65c00d415795d2) (w 0xcc200dc0f90c6a 0x1e1a0cdc1ed0eba 0x6c085819b02c6 0x1f5c31a87ad0f96)) (q (w 0x2ac4b887ef0eb2 0x158200dc0f9032e 0x18ec3f787590686 0x65c055801b01f2) (w 0x7413885a08157 0x12a432187e702ca 0x236c07180e50246 0x214c450821d15e6))))))) (q (q (q (q (q (q (w 0x22d44ba83831116 0x1d6413982ef13d6 0x65c3f985ef0126 0xd7443880ab0e46) (w 0x7e43c383350f36 0x62c07c801b0c76 0x24e13686a88037 0x2ae25c8a7916e5)) (q (w 0x153408d846109a9 0x167c03b809b176a 0x1a6437181c30582 0x23846138aad0d96) (w 0x2adc32483fb1026 0xeac40f828d0972 0x272411f80db14de 0x1de0c98491005a))) (q (q (w 0x151207cc9c9156d 0x10120b1c41b083e 0x124c5024165890e 0x65e2488c108317) (w 0xb40b185630f89 0x7e601689b48337 0x5943e9860514b1 0x107401680390f8a)) (q (w 0x66c0fc87e30b9e 0xf2c2218454848f 0x59424687d307d6 0x91c00d87c50ac6) (w 0x1064016819b0b9e 0x58a0cdc41d0836 0xf420b1c4630b9e 0x15bc0c54247950a)))) (q (q (q (w 0x9264da87e28317 0xdac26e86330ee9 0x38c07d87950aae 0x110c13884dd0c16) (w 0x6c124819b0fa6 0x1c7423f848d090e 0xb420c841b0316 0xa7e24b845684db)) (q (w 0x1f4c231843908a9 0x1074016829f853e 0x9b41f583cb0836 0x10642b7818b0e3a) (w 0xb741ea426d8836 0x1c72160c19b04b2 0xb043d38197053e 0x1d4c3f1841b005a))) (q (q (w 0x65e246841d04da 0x123420d841907d5 0x10520cbc1970796 0x14443ca82e71062) (w 0x65c2b487db007a 0x1f8c13687530336 0x1a020cbc02d136a 0x104c04a429f8c66)) (q (w 0xca406f85df046e 0x18cc407829f07ca 0x9640fc87e300d6 0x6c13687530336) (w 0xb741e04197832e 0x5c007869a8337 0x6c400d41f98032 0x8de31b801a8363))))) (q (q (q (q (w 0x6a136c49b0035 0x6bc00d429f8c72 0x6ae0d5801a835f 0x6a160c6330035) (w 0x137400d42d98862 0xcc626c801a8653 0x6a1f4c4db0035 0x13f400d441389be)) (q (w 0x109e27d801a883f 0x6a218c4350035 0x13dc00d443589fe 0x11b624c801a88bf) (w 0x6a24cc5010035 0x13e400d4495892a 0x6d60da801a8937 0x6a26ac4d70035))) (q (q (w 0x68c00d41a5834a 0x6860d0801a8347 0x6a0dbc1b70035 0x142c00d41b38366) (w 0x1366281801a89af 0x6a26dc5070035 0x141400d44dd8a12 0x137e27684e88037)) (q (w 0x127221bc4ed086d 0x13b40dd449d89da 0x13a6276863a8377 0x1502276c5771251) (w 0x17ec42944f78c6a 0x13ee2fd8a1a89f3 0x101227ec48f1271 0x17ec44744058bfa)))) (q (q (q (w 0xffe1ff8c2a89ff 0x5921c6c5670719 0x106c22645018bfa 0x4f6244813c889b) (w 0x196a281c0130e15 0x17fc60445058bf6 0x14262fd89fe8a0f 0x2542eb82df0b8d)) (q (w 0x15061948c168a17 0x17f420e841b02c5 0x18141948a3482c7 0x136c05884d88a9b) (w 0x17cc1f382488163 0x15642b181628ab3 0x15862b481628ab3 0x13c3ca85710ea5))) (q (q (w 0x26d41f880ed0fc6 0x1f6c2b4856108d2 0x1f141f285f30ab2 0x125413687d30e3a) (w 0x107420d841908fe 0xfac21c884e8ab3 0x107420d841908c6 0xb6426c4579890e)) (q (w 0x16862f789b48b0f 0x158c3e9848702c5 0x7e451a82750c0a 0x161c2d087e310d2) (w 0x13b20fcc7c50ab2 0x1f8c198891b16da 0x1e9c38e85f5136a 0xcdc1a083450f2a)))))) (q (q (q (q (q (w 0x83452a824503f2 0x15662bb81970f02 0x17bc2f985410fc5 0xfd403f807d00f2) (w 0x10640c5454187ee 0x58c1f345b78836 0xca43e983e5090e 0x15bc2a089b50fc6)) (q (w 0x1f140fc85590ea6 0x15042bc87c482c7 0x1e522acc7d303f2 0x26d407687e30ae2) (w 0x15842db875308d2 0x9b4235871d0f8a 0x106c3e9855908fe 0x15040b187db083a))) (q (q (w 0xca4124455983f2 0x7e60fc85410ab2 0x1f6c0fc85690f89 0xf437b416382c6) (w 0x1f8a0fcc4430b16 0x58e0b185a10582 0x92617e82fb0d35 0x7e42a0c3e507cd)) (q (w 0x9241f587c50ac6 0x1f1424689b50fc6 0x106c20c83cb07ae 0x118c3e9424982c6) (w 0x106c22a84390886 0x2a4460b441d883a 0x1f403c847f0906 0x58c1fb83f500fe)))) (q (q (q (w 0x1f12124c249083a 0x65e1248781032e 0xfaa124c56b1775 0x12342b4841d0796) (w 0x10640cb87db0f8a 0x1ce20cbc1630836 0x1f8c3ca8015097a 0xb42f785f50f02)) (q (w 0x1fc03e8079032e 0x1e60b183f707ea 0x1f625984b50bd5 0x152203fc4ad095d) (w 0x3ca0b1c5d10636 0x165c27d40f382a6 0x65e16c84d682a7 0x237202ac07900a9))) (q (q (w 0x1e4470431b80f2 0xfde03c881287eb 0x231a20cc0790c95 0x1e44be441b80f2) (w 0x20603c8080883b 0x199a231c0790cbd 0x1e435944ad80f2 0x12ce03c86bc895f)) (q (w 0x18fa2acc0790c91 0x1e41fd456180f2 0x15c603c86ae87f7 0x21422bcc0790d51) (w 0x1e44ee458b80f2 0x16de03c89a28b43 0x26da2e3c07913ed 0x1e452145ff80f2))))) (q (q (q (q (w 0x18ce03c88328c43 0x298a31bc07914bd 0x1e4237463980f2 0x18ee03c8aa888df) (w 0x2ada31fc079158d 0x1e4552464980f2 0x196e03c8b228c97 0x2d3232fc079164d)) (q (w 0x1e42b6466780f2 0x19fe03c8abe8adb 0x144a340c07916fd 0x1e45c7451380f2) (w 0x1a6e03c8b9c8d0b 0x227234ec0791749 0x1e45a846a980f2 0x1ace03c899a8d5f))) (q (q (w 0x2b5235ec0791569 0x1e440546eb80f2 0x1bc603c8b728ddb 0x27d237bc0791575) (w 0x1e45e646fd80f2 0x1c1e03c8aa28e07 0x3032283c0790a0d 0x1e432e470980f2)) (q (w 0x1c2e03c8bfc8cbb 0x30ca38ec07917f5 0x1e451f472380f2 0xcbe03c832e8e7f) (w 0x10b213bc07904ed 0x1e41df442d80f2 0xff603c83fc877f 0x8ba3a1c0791459)))) (q (q (q (w 0x1e454f422f80f2 0x8fe03c823e8ea7 0x16ba1f0c07907c1 0x1e41d745af80f2) (w 0x16c603c85b0875f 0x3082099c0790265 0x1e45ff475980f2 0x16ee03c85ba8edb)) (q (w 0x1ab2150c0790541 0x1e43a746ad80f2 0x1a603c80688e9f 0xeb237fc0790dfd) (w 0x1e43ae43ad80f2 0x24e03c80928ebb 0x106203cc0790155 0x88c26140ab8c8a))) (q (q (w 0x1dc634f841a8987 0xe0c1aa4775879e 0x1e8c0a2478185de 0x9d437447838152) (w 0x6dc17083c08dd3 0x1e2e15585be8f0f 0x17ae17c81fb0bd5 0x142a3caca551011)) (q (w 0x142e14f81b7034a 0x17a3cbc4ad0ed9 0x15f42bc405f835a 0xfdc28c8c228f37) (w 0x2fc184451987f6 0x2b9c29582ed0baa 0x2ec321479f805a 0x16041ad835302aa)))))))) (q (q (q (q (q (q (w 0x1af601381dd0d7a 0x18aa268c45d09a1 0x9da3d1c6050652 0x1e9e04883a7013e) (w 0x17123d4c1b109b9 0x6c41e047ad8862 0x1ee604384368f63 0x79c15882b90635)) (q (w 0x13c1c688ff12f2 0x6dc04a47bf844a 0xb1c2e247c5834a 0x1f2e2f7861c8f8f) (w 0x8942b280ed1075 0x1f4e5e482828f9f 0x20a4218806b0b89 0x11ca3eac36b0bb2))) (q (q (w 0x10a454a47d78652 0x1f6e15b8bca8fb3 0x27ea283c0970a0d 0x264415c8b5f0172) (w 0x1ba23eec58b0836 0xaa447d47df8662 0xc523f1c5390b82 0x103c2df47e786be)) (q (w 0xdbc2c545bf8a6e 0x1fbe0d780948fd7 0x2a1a3f8c36d0dfd 0x9c32247f38ac6) (w 0x29bc14481c50dfa 0xe941d388171042 0x19fa144c2e906a6 0x19fe18f832506ee)))) (q (q (q (w 0xae01580290619 0xc823fac26d08a1 0x12f413647f986da 0x1ff62598bb08ff7) (w 0x9da400c29716b5 0xbbc1b683a7031e 0xd1412287b30e52 0x83452a48078f42)) (q (w 0xcdc1a088069013 0x202e0058c2c900f 0x203e1ee8baf0cd1 0x204e2bf857d0fe5) (w 0x163c25d8aeb0125 0x206e2c9864b8c96 0x2b6240ec1ef131d 0x8743204825892e))) (q (q (w 0x29745ea832101ca 0x19c433580e09063 0x18fa335c0b901ee 0x1074068811b02f2) (w 0x16f220ec21d0d5a 0x3a420c831b0d4a 0xa7c42b45bd81da 0x2ba454986488c7f)) (q (w 0x1cc2356c58f060e 0x2602066c779019a 0x20d60ad88338ab2 0x1bfa424c2bd14ad) (w 0x131c5da484f86f2 0x174c18c846490a3 0x79c4bc86408633 0x14e2429c24d0586))))) (q (q (q (q (w 0xd043874857807a 0x1cca430c8550e2e 0x1274228406f80de 0x3bc23248638872) (w 0x904596443d887a 0x219e01e80df0106 0x222c27c84cd08dd 0xfda439c38305de)) (q (w 0x17fc08d487985e2 0x2f2c02782b10572 0x220e28584dc90fb 0x66a443ca9710f9) (w 0x1df43f3419b853e 0x1372018c0310066 0x234401b87e785b2 0x11543be8447062a))) (q (q (w 0x2f0c0d88141053e 0xde0d883870062 0x30dc17e88cd1015 0x2b0c038816b0b52) (w 0x504018803714a6 0xc614f81b1070e 0x106201bc21b11d5 0xf1a1c3c2bb0566)) (q (w 0x68c04a43c7888e 0x7c41fb41a38366 0x81a0d9c30d0b22 0x1f5a446c20f07ae) (w 0x1f5e24a84430c0a 0x163c356879f0c91 0x17c408246ad8ad2 0x4144008a8a911f)))) (q (q (q (w 0x200621884d6820b 0x1e40b80071041 0x18f2448c80d0b61 0x225e61a855f0a2e) (w 0x69c183419d833a 0x22761368456834f 0x2dba44fc4b31591 0x2ac42c548a18796)) (q (w 0x26fc0cc858a9147 0x22a62c784bb17c2 0x12da455c49510fd 0x10c42e4416982d2) (w 0x22ee24a884c916f 0x3b422048bd81fe 0x9b426d40c5818a 0xfda45fc1ab0883))) (q (q (w 0x3ac5644047808e 0x2fc423384050966 0x2172461c48907ba 0x1bca463c4570796) (w 0x80c52448cb8582 0x235e19c876091a3 0x265246cc3dd1515 0x38c4e6833303b2)) (q (w 0x13c462811b06d6 0xbe419b87470ade 0x61430387690926 0x1d943b080150e5a) (w 0x541b388d70e22 0x15c246ec7610eee 0x186c40f84a10afa 0x17bc1b989a90c3a)))))) (q (q (q (q (w 0x1d9446b871111ba 0x1e6c2b1854691af 0x18f42ce81c30a2e 0x1d1c35684b90ee6) (w 0x1e0a46ec02d03b2 0x1b441ad84470246 0x18f444681c1038a 0x1d1c46e80690ee6)) (q (w 0x36439680d301b6 0x1da440b82e90612 0xd9646b830306ca 0x1da4356864b00d1) (w 0xcfc388464b91ae 0x2b321b2c74706ca 0x1e0e5378b9905d6 0x1a1c446c2970455))) (q (q (w 0x237632085450a92 0xf7c2a2888d0a91 0x29bc32086a30d0e 0xb442e81f503c6) (w 0x143c2ae84930916 0x223624a8a908a93 0xeb231dca130c75 0xe9c1d2894f056a)) (q (w 0x284c4a78418875b 0x1d941d6837106de 0xd6a1d6c36511ae 0x15e42c08309026a) (w 0x1402470c2e90976 0x1054334843f0942 0x7640f581dd0d7a 0xba43b48309060e)))) (q (q (w 0x238438889650ede 0xd9432583ad0ee6 0xcf424e436591ae 0xcc4270844508a2) (w 0xe4431a86110c56 0x24a1d6c60706ca 0x175405f88170946 0xba401683090b1e)) (w 0x46bc50f0c97 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,4686004453566673469484),(4,77380661420849020255346832),(7,128657491853445),(8,1153047412648452265),(9,15638241382),(10,140200014946461),(11,128657491853459),(12,128657491853475),(13,999917878492004448),(21,4630945797),(22,974901),(24,7121289988698172162144),(26,1031440325292630162),(27,91812912341014),(28,1630311),(29,1144045712696524903),(30,15369789542),(31,15772442726),(35,32039854962506255917269001),(40,5354813653491273922465216791248900),(42,21762362033678585266511876),(44,83572548509828),(45,92368641532036),(46,1148542163082354790),(47,869294245495939217),(48,21761697878826640902004740),(50,9408947489009454170290),(52,55531780087836),(53,17114718310),(55,864744459064385564),(59,311992930234601781033416589337),(60,572010483352477741),(62,1108009767845380251),(63,1108009768114151602),(64,222654191878160),(65,9076870068534930620518),(68,846771849111257228),(69,9076843043636752203878),(70,8523358261),(71,9076870068534930358374),(72,4362526768),(73,3911115096732899516434),(74,11678236816),(78,3579091737044815364113),(83,3837319124235667931153),(84,7527118353371980054660),(85,1697253593662491852804),(87,35737819258921),(88,1153043564894232672),(89,140753462165649),(90,69824827285529),(94,5598237234079061828474479898206230),(97,9076843043631986950199),(98,14647120164125271072791),(100,468396903785332753),(102,869294787264938012),(111,1071984267951915110),(121,16321753065004891730231300),(122,688330328327437770552456183826),(124,1783483733065269280),(128,968374536876777616),(129,633883637721706630220229042322),(130,171521921191283753743001431220664599232528),(131,963870386419859607),(132,117659959255191),(136,9076870065234516426854),(153,532535),(157,3246757575107446743048),(158,77380660758732454326886425),(165,4362485791),(169,16040058935),(171,468429891416006692),(176,819750800901554279),(177,35667149065308140458106903),(178,4353895523839958990921),(180,9224371956382669463703),(183,35738288906269),(197,360328107062009881),(198,310777513762848792),(203,1153040265621274720),(204,4362330141),(205,7121298999746523037792),(206,140210792006605659787680602897740887900164),(208,88521357631584),(209,95668317397088),(210,106113677910112),(211,1955517016794571382788),(213,88521223381088),(215,88521223315552),(216,106113677893728),(217,3320652648789263417362),(218,106113677860960),(219,106113677795424),(221,5940563246247708852321),(222,100067035111527),(223,1148542163082330214),(227,3800484182882397790244),(230,56627869065251),(231,103366241099939),(232,8633922999994717413516),(233,1144045712696500327),(244,9408659227293394673689),(252,9408870920117261058150),(253,16577388646),(259,15369535652),(261,815242252061605928),(266,125909249400965),(268,1787984580960264210),(275,128108406833255),(279,30829600855720030204313616),(280,70124191579785292424700040),(281,1044943977483362406),(282,92919941062758),(283,141304358510688),(284,100616656707686),(286,100616522457190),(287,3579064702804546494484),(288,819750800968704165),(289,128108473950310),(291,450397898170056708),(292,55529901039657),(300,15637749862),(303,30829600855720030204215300),(304,4161118243),(310,14563876960),(312,16577650790),(314,17114783846),(315,292768063995314192),(324,35738289086489),(327,628911625031406143798063210526),(333,819752450236145829),(334,140199075274854),(335,17248559200),(336,2109608302914316656910355944144920),(337,77076142299424109267525720),(341,16040943718),(342,71938096822548195128623159),(351,17281708413190526589696146536373886992),(352,17249067104),(354,1351733),(355,11879686302),(356,106114751733918),(360,140203773485158),(362,869289846845448337),(364,14027432032),(365,30240126902313),(367,16040452198),(369,15302434957),(389,454893802491289620),(396,35666780062882018242256947),(397,16624427273292065200537604),(399,34088551759894),(403,572022030707703857),(404,140202699579488),(407,4685950412021083480093),(408,140202699612256),(427,3246919708542524096529),(429,3557113882),(434,105565398597676),(451,1783461189855322142),(454,3800358072196287201305),(462,11275149415),(468,436884902143983641),(470,1148538313785049132),(471,53329871085593),(474,1071984266945257574),(475,69825498636343),(476,1126024166086426726),(477,218256615219229),(478,65288193085858804929790084),(479,292170473514115062158049017860),(481,108312768168068),(482,109412279795844),(483,14161297540),(484,124805442584708),(490,1148545461281751142),(492,125358017388676),(495,179226167279687),(496,477434891177811984),(497,179227241136199),(498,1753287),(499,140203102093414),(500,122610244640864),(502,98531291680770756681695240),(506,463925193484681220),(507,477431040806371332),(509,27179958362),(510,35667149065324635481489452),(511,1053969871523299533),(513,572022030372397118),(514,3800452665933491224649),(515,120407396073604),(516,129203489095812),(518,128657491951820),(520,9076843043634604195911),(521,140202699120736),(522,15369273446),(523,1842001386934575125),(524,217706389553168),(525,26575978586),(526,14622623600065151986697885885172613124),(527,141301808504928),(528,218258830065735),(529,272378244514519284621179805721),(530,8523358240),(531,122609573568608),(534,477431043960930320),(535,184724396580880),(536,14026940512),(537,1153052360249286801),(538,119311038685280),(539,114912656490593),(542,4353854988144777551891),(544,1153043561136201824),(548,631424986976054345316255056024),(550,1744463027303781914697658664108048),(551,14362771575),(559,122610110832736),(561,215507366297616),(565,14967054535),(566,119311441272928),(567,405358054679478295),(568,1108014716520022118),(570,999917878962077846),(572,9076770979995400216723),(573,1153061708111528038),(576,31133418946813199529615398),(578,9445881511200907837542),(586,14564384864),(588,141301808111712),(589,122610110439520),(590,119311374155873),(595,31435318297265438485389329),(598,224853215133712),(599,27381284954),(601,26374651994),(609,262474421747451935075623821328),(616,28715309003609168383533079),(617,12913288357932669026334),(618,122610245099616),(619,1153040265822601312),(620,1153043564894748768),(621,1153043564894355552),(622,1153043564357484640),(623,1144036915529629793),(625,125906229502054),(626,9076829517442761146470),(627,1148555356886458470),(628,141304291393633),(629,1144036915530088606),(630,125907236135081),(635,140202632290479),(636,8523595831),(637,8523726903),(638,436889297707253777),(639,571991241227755547),(640,463922444504809545),(641,9408870908021626437734),(642,7969961829219655204919),(643,43827361269562908573114372),(644,4685720720192475275285),(645,8560226105037402456160),(648,1148542162075721830),(649,454917994229940228),(652,2393586807350523764983296667328516),(653,1148547110884655206),(656,127558718357606),(657,125905692598374),(659,1153047412648313001),(665,1153052358101770342),(672,140203102224486),(676,255046176753560325601213349913),(678,1153061708111732832),(679,1031433178601300070),(680,1031433178601111654),(681,574464024742419781414476505113),(682,1108014716520284262),(683,34088551882774),(684,26911522906),(687,463926292795432998),(688,26106216538),(694,31133566426178101195382809),(696,58280559460380),(697,140203101831270),(698,9408947492306915049574),(700,58280827895852),(707,1153043564894724192),(709,477431041611776016),(718,125905424121958),(719,1648386740300103726),(720,1765480877145907216),(723,1017922379719188582),(724,10872832132),(726,846776789799190556),(727,35737685041177),(728,27380850733),(731,1783495275789672464),(733,17282053283478733099583598636000542724),(734,160630559239894627827267003932194306654212),(735,9445804950009323208909),(739,292172589650920822259486687236),(741,4686004477759217975386),(747,12953460894),(748,140200686117008),(757,9224389965831564861542),(764,4685936913316762279977),(767,29016581061176261829951504),(768,3247018808627530489881),(769,140200551833744),(772,106115691372688),(773,999917878962176150),(783,106114751766686),(784,217707530608656),(790,1153061708313116862),(791,11879653534),(792,108314177724548),(793,19608344260406572436241149817239355408),(795,26295833830209098598187012),(796,477429394827395076),(797,160948225071494450633163087876),(798,30224768984008544149979140),(799,1071984267616395360),(800,216056316706820),(801,27202085455049552476389380),(802,218255339962372),(803,106114550341789),(804,26575978593),(805,55531914305580),(806,32040297805993100722716676),(807,1031424932129906845),(808,950359038520238226),(810,3252489),(812,26599061494869925824798745),(813,32040260867454665727688722),(814,432390097535746064),(815,26575937633),(816,1801489334743490578),(817,108312969625746),(818,3837386664484639416328),(819,454916891765620752),(820,1254504710997364850692),(821,212942009174246711825828847620),(822,3252501),(823,7969961829219655663671),(825,3252503),(827,3219739),(828,7121226933905812340893),(829,3350811),(830,1787958191875989522),(831,2393485282060431514285922089877513),(832,1842025578270933025),(833,3252517),(834,571992890361061405),(836,3252519),(837,3247018783885699997704),(838,3219755),(840,499957839600238638),(841,314467599616235798551756742660),(845,292759267566755869),(846,29016618026728600356749336),(847,3252549),(850,3252551),(852,19647000130797662296588317),(853,85232590921967697662279698),(854,55531847360565),(855,25993897577256564964868112),(856,1837518131762454546),(857,3579073710003935625261),(860,15053020601789300105250),(861,131407411396752),(862,27202786521403493483511829),(863,1071965574308085862),(864,15089675361768039424004),(865,3837138964855463813125),(870,128657491853384),(871,51081801748077405184385049),(872,774708206148550700),(873,756693807639068712),(874,1144003375592931454),(875,8449410519962276364451),(880,1026909785281298532),(882,15301681255),(883,729668911339962396),(884,1153061709118423142),(885,3911146642272665657389),(886,1807988108998335512592),(887,824257699868868660),(888,405359703879950366),(889,1153061709118160998),(890,125909316288644),(891,29017724844893168734535704),(892,1648386740300103743),(893,77379701910895524870201513),(894,1783461189653897241),(895,35738289102901),(896,864780198695960640),(897,1765446791144415257),(898,108312365498509),(899,4685950425765113225232),(900,31435797957644600146542596),(901,52782598299676),(908,729666712316706840),(910,27381153837),(911,14497194117),(913,3578961114515022086169),(915,64877763379255),(922,8449428540408032542774),(924,47152018080063421482762256),(925,1053962173263609884),(927,3911115092334651678738),(929,19608263130767553366654150863835512866),(935,17281079596588255268336518619606491154),(937,31133418919791601765507113),(938,69825834000439),(940,16020075098002834229239824),(942,55528894308381),(947,8412471988114417819676),(949,69826907619375),(950,27381211181),(952,21811249242),(954,477431043356925956),(958,1605811),(960,8523276314),(961,16322454126856882780053508),(963,9445602264933595226208),(965,1153050712794071142),(968,64877964705827),(970,1044961022799724708),(971,436874455642521616),(973,61029606965292),(975,218259836543013),(977,9445881521097653338208),(979,292768064330940456),(980,9445732879218729263200),(982,1153052358302900320),(984,77378373754336014173970528),(986,218256615301124),(987,55531847196696),(988,114912656744545),(989,83569393999896),(990,10201342041),(991,257522660704686531363129729047),(992,14362542169),(993,139646433173529),(994,106114550341728),(995,1153052360450613406),(997,8523595838),(999,4058747614810167648281),(1001,8818597612911875956876),(1002,5192928266292581417799024277602345),(1003,140202162569312),(1004,1004417622379003936),(1005,2693517393479137001497),(1006,144297005506039699774499363175493099831321),(1007,9445881521097921052768),(1008,846771848440160389),(1009,77380624446286731077279908),(1010,9408825884121054503059),(1011,1153043564156158048),(1013,3911115103331244294160),(1015,783714856452989024),(1016,4362526773),(1017,4353927053985891147849),(1018,14094114912),(1020,531460493849018406),(1021,14563876893),(1022,567514583058300974),(1023,3468384250457521315862),(1024,1153040262601252960),(1025,4058752127206357917737),(1026,100616521982053),(1027,139650124816510),(1028,1058473471150301353),(1029,125358420099219),(1030,224852409729028),(1031,19608202243920428991566139816511971332),(1032,1576329145188270110),(1033,531483586814730313),(1034,3691421716),(1035,434212),(1036,1026915284315185189),(1037,6778429469),(1038,3837377653436489867269),(1039,53330676531225),(1040,434196),(1041,38387490427386481922007086),(1042,1031442526261944453),(1043,396351403905458184),(1044,463904850171019305),(1045,609131789255657998027789115400),(1046,139648178307161),(1047,29140413947945),(1048,118781315487992128087465988),(1049,3911142141423495331870),(1050,3911142141423495331863),(1051,70125409069397757016703121),(1052,64874877337622),(1053,4058752127205888016406),(1054,1769619),(1055,1108007568621101254),(1056,100065759404086),(1057,35667370430758769427669033),(1058,122604070289518),(1059,35737349365785),(1060,31435871632023757810442248),(1061,10402381874),(1062,1108004270018969750),(1063,69823350890549),(1064,4685909892270431543313),(1065,534974393573084163096935488125231522005008),(1066,99516070494248),(1067,127558718095462),(1068,8412440461270913384512),(1069,97866870866067),(1070,56631627382820),(1071,97318120980524),(1072,99510097608728),(1073,117657945514067),(1074,15235481796),(1075,589329584846879257896546533478),(1076,1794264),(1077,34088551882790),(1078,9408970009756772901028),(1079,572022031244599351),(1080,103366241132707),(1081,69824827285532),(1082,75566940555442764048277682),(1083,1859800),(1084,3911115097832880750596),(1085,69825498636350),(1086,130683051886368375038066526579502046453782),(1087,1769687),(1088,1144019862763855927),(1089,77379812744499947851530336),(1090,4362526746),(1091,17174662698375574078978014454873734626089145409558),(1092,127558718234787),(1093,8523276310),(1094,14430011488),(1095,31435871735624143372337174),(1096,238715521544110084),(1097,25993897523213369436422148),(1098,572022030372159521),(1099,2089303612807477411444746507927556),(1100,69825834000446),(1101,3837377660034230853640),(1102,13154590816),(1103,4649056940918242492446),(1104,7711626289117695385670),(1105,32040113293497676461318174),(1106,1044961022799323269),(1107,1794117),(1108,55529699614749),(1109,1761376),(1110,3557138473),(1111,328785314464317460),(1112,8523661377),(1113,15704875175),(1114,64874877411369),(1115,1153049059768016992),(1116,125907840114851),(1117,1108003719121911904),(1118,9076766467048917327968),(1119,1153043560934875232),(1120,3246955742287815188500),(1121,2555875795949716504622485639602201),(1122,35738288889881),(1123,118754168840228),(1124,17047142519),(1125,1148555356684468320),(1126,1031427680909017261),(1127,53330676416541),(1128,8449424031860602847276),(1129,35737148137504),(1130,531485236082286662),(1131,56631627259948),(1132,33249297426088779861008406),(1133,391847256133091353),(1134,19608222563471558257211526388998356996),(1135,3691421732),(1137,1053962173935091798),(1140,16577659076),(1141,30240126844950),(1142,3557007385),(1145,3247018800378709966856),(1146,4353877509441516658758),(1148,4353868500592994476102),(1151,3800358068347996520473),(1153,127558718431396),(1155,1026913077574344741),(1156,860244157367992361),(1157,396345906414428165),(1159,5571448186699267104850),(1160,131404458352758),(1163,55529028624425),(1166,463904850171043881),(1168,702618172557680668),(1170,495452590638030889),(1171,139650796011665),(1175,4685950428515368550416),(1176,8043753281628209881224),(1178,8412471985915394564120),(1179,1153061708850094270),(1181,15369650309),(1183,1053962173263577112),(1185,846764701412474933),(1186,8671001142324062691491),(1188,680091924392255496),(1189,135805055565988),(1190,4353823444802960932889),(1191,218256615219225),(1192,35737819275309),(1196,1053967671761666148),(1197,1254504712646833643524),(1199,218256615178244),(1202,1761433),(1207,2056408),(1209,3691372589),(1210,8523276326),(1215,14610226646838981910546),(1217,67401968339036117913903126),(1218,35738289020969),(1219,1053962173263740972),(1220,33549388792942766262992900),(1221,1053962173263904832),(1222,1053962173263806516),(1224,3579064689608527872017),(1225,4685950429615417049104),(1227,463926291654434857),(1230,1053962173263822902),(1232,69825498636353),(1234,29140078370836),(1236,69823350677529),(1237,4686004467858848030740),(1238,1053962173263708200),(1239,69826907979841),(1241,69826908004383),(1246,314472437201334384956046753822),(1247,4362461225),(1248,6510092319),(1249,4362330137),(1251,3837233542096906035205),(1254,7084396500551491420312),(1256,3837251552646923583513),(1257,69823350808617),(1259,468400752277372933),(1260,396351403905458196),(1264,100067638698036),(1265,53330676416537),(1266,3246811620502199762961),(1267,3837125451857222836232),(1268,292758717542408217),(1269,64874877280281),(1270,727940178934492593807220350984),(1271,468400752277348360),(1272,3837377657284981891077),(1273,125907236061347),(1276,3837170491702391414819),(1277,982955825293259964260374749202),(1278,1148542164492017842),(1279,38387748452091342000267285),(1281,99517815881782),(1283,61029741183022),(1284,869298644078395420),(1285,31435318265738591692202009),(1286,3579064697305511960584),(1287,1157550457016320096),(1289,35736879570961),(1290,3246847647099859902472),(1291,14905257468874591666192),(1292,571987392601604122),(1294,8523595841),(1295,56629211357225),(1296,5638727773255976118991888419274760),(1297,463904850170945558),(1300,69822679695386),(1303,69823350825001),(1304,436884901003075609),(1305,2109588495269298967992738181750792),(1306,1153061708850094302),(1308,499957839600238641),(1309,499956736397221924),(1314,531485786106380338),(1315,815249400700108957),(1317,869298635421351964),(1320,69826371133527),(1321,9445602264932588716189),(1322,129208187396260),(1326,216057726263300),(1330,3246811622151735681029),(1334,1769651),(1335,3556974611),(1336,4685950429615417262151),(1337,64877763452978),(1338,3173164278886158188548),(1339,2393537275542229060697059556999172),(1340,69825498456095),(1341,53330676473887),(1342,15369396357),(1347,35667370430758769427931209),(1349,33249297426088779860983830),(1350,292187098568775836954656432198),(1351,67103352950386161659338793),(1356,1787958192144269316),(1357,1112516666678681769),(1358,31435871735624144043712520),(1365,3246811620502199779345),(1367,29139474292761),(1368,53330676359185),(1369,8560081976655387877385),(1376,3800421132487614603289),(1377,99517413482653),(1378,2393542227302386215730607370190868),(1381,3557105699),(1384,9224480048271284650147),(1388,125908578615429),(1389,7711207445555250233352),(1390,178127595151369),(1392,6346382552037966684181),(1394,91882088771732427979923472),(1395,1787984580960362514),(1396,468429891147571236),(1397,3557007379),(1398,55531981414441),(1399,4353900032388126613551),(1400,1148555907380265115),(1403,9445881521098995540151),(1404,118210789040281),(1405,55012803315556163010199704),(1406,391847256133115929),(1407,6715371477258046119973),(1409,8338788606713825362083),(1410,3578997135614587117588),(1413,3246955748884884955141),(1414,869294787264872476),(1416,7084364974254185283648),(1419,572022030774812719),(1420,69825901109295),(1421,1859780),(1422,127558718136453),(1426,31435650374687562141933576),(1428,999917328065290387),(1430,135805257162916),(1431,2023640),(1432,1144042962843959422),(1433,3837377684774920298501),(1438,815246651317002387),(1439,76771438602466569012625424),(1440,3837359656632313913361),(1442,127558718480580),(1443,4685936917165052977193),(1444,463901001746030614),(1449,688321261383786147337877004296),(1452,819684821747048457),(1453,4649079464410648657936),(1455,3579064689608527888401),(1456,69826907979823),(1459,531454995149824019),(1460,1031427680909017251),(1461,3557138458),(1462,128658230165701),(1467,4353679326865300561939),(1468,128107199168677),(1469,999917878962077879),(1470,17114816741),(1473,571992890495311913),(1474,69825901027369),(1475,807168341448910074680627986440),(1476,15301681193),(1478,7268485587786221010961),(1483,846776247694762117),(1485,139648446742625),(1492,35667149065308140994945062),(1493,35667149065323534627414051),(1494,35667370430758769427734575),(1495,4353827965996116385811),(1498,436900846807425041),(1499,743151119899574340),(1500,6778429481),(1504,63475874371180876157657220),(1506,3800484190580187258921),(1509,328789163828871193),(1513,9224480051020600803506),(1517,128658230149331),(1518,140753462165553),(1520,35736879603729),(1526,15369699461),(1527,4353854989794112364614),(1528,531474789715075142),(1536,47832917008409),(1538,6973684503756694421532),(1539,58035376137028565107843224),(1545,125355600224296),(1549,6107316266),(1551,14499595728040543535108),(1555,218256615251993),(1560,30240126771225),(1562,463924643527991334),(1563,14161264795),(1565,47833118335001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238631a860f15ed 0x14443a38aed0c95 0xd9446b84e70bbe 0x205c0ec820689cf) (w 0x139c3b98b6d040f 0x1712273c36511c2 0x188c20985118bae 0x1f1426e46238c6a)) (q (w 0x13de31a84f70c97 0x4ba1d6c3ad09cd 0xbfc56844e7833e 0xbfc49d86d091af) (w 0x1da2470c5e90602 0xb1420a48e58ade 0x15e42668bee91cf 0x23be24383dd1026))) (q (q (w 0x13f406d80d30155 0x11cc0718495115e 0x88c0ae84c10666 0x186c30c821b043e) (w 0xb42bf857d0a8e 0x1b62055c60d0886 0x1c440558595129e 0xe4477876f15f2)) (q (w 0x14a4472802d0ed2 0x2ae3a388e111ce 0x1ddc0558819102d 0x2ae1b2833b075a) (w 0x1a239c4930cb1 0x1ddc32cc2e9005a 0x2ae1d680ab06d6 0xd921d6c43109b9)))) (q (q (q (w 0x2ae0558761066a 0x210a1b2c56f13a1 0x2dda36cc5f50aca 0x9c129484385e6) (w 0x142440b48e18042 0x1d8c3b082e70a13 0x10f43b748e58156 0x22fc4b286690982)) (q (w 0x2ac3b185f50216 0x181445d443d8262 0x22fe61a876e9177 0x217c12c83d50695) (w 0x19a440c810b03d2 0x86c0e180b90ae6 0x1d8c181886b0aae 0x172477c0270156))) (q (q (w 0x25bc032881908d6 0x18b42ef85e30bc2 0x1ac477836b0de6 0x1c4202ec2c104ea) (w 0x1254136876f027a 0x203a40cc0ab0ec6 0x25bc3d1876f027a 0x2ac3b185f51032)) (q (w 0x7243d188be901f 0x2064407896f0386 0x4f43b7480f804e 0x2e445d8669117f) (w 0x21ac2ab81c301c6 0x1da401c880f06d6 0x2ac3b182c100ba 0x67202ec0270262))))) (q (q (q (q (w 0x4f41ee8753175e 0x9c05587630bea 0x29544368628901f 0x1d1c2bb836b0b2e) (w 0x7743b9886b0a8e 0x17d40f181c30392 0x21b60ec80ab0ec6 0x192428a857d0a8d)) (q (w 0xc1c01388430c8a 0x23be2b182e70bea 0x9c06986ad0c79 0x34c4b2871081a7) (w 0x181443688ef044a 0x4c42b1880f0ede 0x1d8c173830700ba 0x1dca069c7690156))) (q (q (w 0x1da42b9880f8d5a 0x1784032880e90db 0xdac37985df0bc6 0x9d4436821b10d6) (w 0xb9c183805d01a6 0x1963b480ab0ec6 0x18b4242832907c9 0x34e160806b04b2)) (q (w 0x1216221847f08a1 0x15e2407c4870ede 0x1dbc2fa84bb1026 0x2ac3b1852912ca) (w 0xf4c2aa898690d7 0x114422b88690bb6 0x21ac00984bd04da 0x10f2435c96507ca)))) (q (q (q (w 0xa7c36880270382 0x1d945f6883d060e 0xedc184884f04da 0x10f6055876305ce) (w 0x2ebc01387530339 0xf7446f881500ba 0x1cb421e877707ce 0x42c40785f510d6)) (q (w 0x1d8c4b283e50ede 0x2e143a3405d8156 0x23443ca83450026 0x9b441e887710d2) (w 0x6760558763076e 0x1d8c2fa88f907f9 0xf742b185290156 0x21ae2608500887b))) (q (q (w 0x176c1e98987146a 0x114422b88690872 0xf9c21e826d0582 0x1743b0819d0eee) (w 0x25941f2876f101e 0xd0c099876480bb 0x67605587630ec2 0x15a42c7852b0e85)) (q (w 0x674173830703c6 0x25943b7805d0ee6 0x17605587630bea 0x32c36881d50ae5) (w 0x12dc224803903f2 0x17424e84e10c0a 0x184422283d70156 0x1d9411b862a8197)))))) (q (q (q (q (q (w 0x1d8c46d8c3b06d6 0x184419882ef0156 0x1c4443484950ede 0x676055876300ba) (w 0x206411b81e90ec9 0x67413a8ac10e8e 0x21a406584950ede 0x2ac3b1805d0e22)) (q (w 0x2ac46d87628197 0xf400980c2833b 0x13043b7847d0072 0x222c27c819d01c6) (w 0x17438882ef0706 0x32c3bb80ab0ec6 0xd043b2419d888a 0x4cc3b0874703ab))) (q (q (w 0x1d8c1c18659170a 0x154a0fcc7770156 0x4c3b783e50706 0x1ddc0ce81f904e2) (w 0x1743888b6d0196 0x14f2065c0ab0ec6 0x11542f28447006a 0x81c3b0419d8196)) (q (w 0x24a065c0cb033a 0x29bc183852b14e6 0x17d406587730b1e 0x1d84173805d0e22) (w 0x1d1a0cec0ab0ec6 0x7a43bb41f98682 0x13c3a381d50d9e 0x1d8c02e8711101e)))) (q (q (q (w 0x22ac3b7819d0156 0x2ac0998762887b 0x17fc06b841c8d9f 0xbbc4f588b5064a) (w 0x1d1c20ec11b0232 0x17d421e86cf03aa 0x2ac3b1876f01da 0x1c440ce88ab101e)) (q (w 0x292c01841d580ba 0x75404b81830e5a 0x10f408d86cf0eca 0xc0c455876f01da) (w 0x174388880f033a 0x20e20c1c0ab0ec6 0x4f443b81bf0436 0xf9424e87770c6a))) (q (q (w 0x17d422c83b701da 0x2ac3b1805d0e22 0x46c02781f8833b 0x118c40e8c1e837f) (w 0xfbc592844d057e 0x3941a08747009e 0x5dc3238287037e 0x11541e582e3028e)) (q (w 0x27ac25e872d1496 0x17d43b98569101e 0x2ac3b1805d0e22 0x6743b784430606) (w 0xfba065c1830196 0xbc4322865b008a 0x1a945b3832107c6 0x186c20d82970b36))))) (q (q (q (q (w 0xedc4c98389098a 0x60e24685690bea 0x472097c00b025d 0x961e78029004a) (w 0x3a427f84cb02bd 0x57e1d186fe8053 0x1bca0dfc2c10a99 0x29cc20d41d5917e)) (q (w 0x163c183879f0a56 0xc0c472881483f3 0x1c42143c0ab0ec6 0x18d402e806515c2) (w 0xa1c3bb86cf0eca 0x1d8c3b4880f102a 0x3242de40658156 0x297414c81df064a))) (q (q (w 0xf7c35188310c82 0x894492899716ce 0x1da2143c56b0bea 0x16942e2438980ba) (w 0x32c36787650bae 0x1d9414f81a50f8a 0xa7c26b87690d9e 0x1943b086cf0eca)) (q (w 0x146c1c18776834b 0x86c06580ab0ec6 0x11a418c83dd064a 0x2ac3b185f50ffe) (w 0x130440786cf0eca 0x11ac3b780ed0ede 0x1c443b481a5092a 0x1d8c03287610712)))) (q (q (q (w 0x222c3bb41a58156 0x1d94055876309ee 0x1d8c07681a50d9e 0x1c4424a876f0156) (w 0xa7c0d284d90712 0x7520d2c6cf0eca 0x1d8c0df860f0bb2 0x1d9414f87690156)) (q (w 0x4ec45741bf8d9e 0x1d8c05a877683ab 0x22ac3b740ab8156 0x1da402e87110156) (w 0x1da402e8711037e 0x1d9406581a50862 0x1da403287610d9e 0x51c00584e680bb))) (q (q (w 0x115417183d9028a 0x14a40ce876f0886 0x1004205857b0af2 0x12f43968a090196) (w 0x1d8436787650972 0x2e02e876900ca 0xa202ec46f1115 0x1272014c17f0716)) (q (w 0x12c2d040658886 0x111c32883148157 0x235a065c4550efa 0x19422b419d8c1a) (w 0x554321406588aa 0xfe4131835b06a6 0x7c4321415585d2 0x26cc18380c10952))))))) (q (q (q (q (q (q (w 0x222c1aa82610c3a 0x13720d2c2e7005a 0xbf420441bf8982 0x112443a8b6d05f6) (w 0x98622a860512ca 0x19ba131c1a10fdd 0xa541154319892a 0xe2614c8bac8457)) (q (w 0xf3e0c0819508c5 0x1862204c4a109e9 0x2914259440b898a 0xcfc57c8756887b) (w 0x113624a87208893 0x12a63ab8af90e1d 0x162a262c495107d 0x1014234843b01d6))) (q (q (w 0x3c420c443b87ba 0x1dc41e840f18c8a 0xc66221831889cf 0x2a210c4210831) (w 0x145426142d785ae 0x13fe2c7858a8987 0xd4a28dc4930efd 0x1aca1a9c2ef0706)) (q (w 0x169625c854d92a2 0x17fe3c485690efd 0x1f5a321c1330ef5 0x28425346478072) (w 0x12b425d871c894f 0x19461d282bb0d3a 0x19be1b9881f1155 0x1eaa34ecb590e95)))) (q (q (q (w 0x82400546b387ba 0x9f400f80608413 0x186010830c803f 0x2ac40f2841912be) (w 0x9f615b83ab0302 0x794128856f003d 0xe9446782950522 0x9f415b89e31562)) (q (w 0x15bc2b987cc803f 0x3c00b83c484fb 0x80400542918032 0x9c41f280de8403) (w 0x175a238c4710556 0x142c2e484dd07d2 0x156c061450b853e 0xf42b5827d0fa2))) (q (q (w 0x30e112856f0436 0x15bc06182710f91 0x2b741f540c3844a 0x12e402e427187e2) (w 0x21fa02ec38305de 0x15dc54d427d88da 0x1b3e19f877887e3 0x1d5a368c5f111a9)) (q (w 0x1fa43c28799122e 0x152c26185448e23 0x17bc1b9861a8987 0x1d0e25085708e5b) (w 0x9da3a3c1330e29 0x15f439647618576 0x12ec0bd81890b16 0xdec44c472d884a))))) (q (q (q (q (w 0x1bdc30e437b9632 0xdec39683730bde 0x1db434083aa8def 0x186203cc37b00f2) (w 0x65427887070afa 0x6562f783a50756 0x10942f783a31129 0x65637b84b9032a)) (q (w 0xca2109c2130015 0x1ca42f98721097a 0x11342c346f78bde 0x24fc37b84bd0582) (w 0xbe42f8857513fa 0x17cc39084430bda 0xb438980150e1a 0x1c322bac5ef0e52))) (q (q (w 0x17bc3948015097a 0x1ba22f6c02d0e26 0x177c2f682c10652 0x17bc39485f10aea) (w 0x2a2bac5f30e42 0x4c2df44338866 0xbbc1b687a68b7f 0x1ba60ca87168bdb)) (q (w 0x186c201876b0d21 0x1ca44228a8e8def 0x17d43e086470e5b 0x2da23b1c7bb08fe) (w 0x2dc38c876585f6 0x19c422a80f507ae 0x12f438684b306be 0x1c9422c84430972)))) (q (q (q (w 0x17441128515124a 0x1c6a07ac5f50db2 0x1d8c07a87210ea6 0x19c64218a7681eb) (w 0x1c8422687d70e59 0xf6c07a871b07ba 0x8942b285f50a96 0x3d4099871681eb)) (q (w 0x1c66421866881eb 0x145c334472d91c2 0xc2405c86d911c2 0xb9c11285651692) (w 0x1da607a87130ec7 0x20bc25d85150af1 0x14a438982e70db2 0x1c9207ac76901ea))) (q (q (w 0xc6a07ac0f5124a 0x4344708a33051a 0x275c53a410f821e 0x18643fb476991fe) (w 0x15e425c84a10fae 0xae4210476b8a2a 0x1da4146876b0f7e 0x3b407483db0fd2)) (q (w 0x200c41d854b0a2e 0x17d45b386d9124a 0x108607a82250aca 0x91a3b5c081142d) (w 0x28c46083f311c2 0x2302123c04f013e 0x91c087876b0746 0x3a411285650f7e)))))) (q (q (q (q (q (w 0x238450a410f851a 0x1a9c32084ad0086 0x3a408783df0d46 0x15941128769051a) (w 0x130430c882c821f 0x1f04221860b1176 0x145c1ed810f08fe 0x1b642a5880301c6)) (q (w 0x15942fa8b671076 0x3d42108529044a 0x1084294810e848f 0x2d9c36c85171006) (w 0x1f3c12384910a96 0x159441d80f50bea 0xe442640f5844a 0x228a087c4970c0a))) (q (q (w 0x5641ba82478972 0x1b6428a82251076 0x1e143a9877e8843 0x12f4037834312ca) (w 0x248439e46a781ea 0x210c33e86488ed3 0x17d43538815060e 0x1b6428a85d1044a)) (q (w 0x1dbe146876a8d4f 0x13d23b8c2510192 0x108435347739022 0x200a210c5651006) (w 0x145432446a78aca 0x123424183df0d4a 0x1594112854b0db2 0x16ea210c4210bea)))) (q (q (q (w 0x152a2ddc1ed11c2 0x1e143bf877787ba 0x1d8c09b86a88f4f 0x3d4085830906ea) (w 0x1a9e353837705ce 0x85431080970779 0x3bc28687710cfa 0x247436c80e302b2)) (q (w 0x9cc136824511d6 0x1e940da89250f9a 0x159411287770d4e 0xef607a84210bea) (w 0xef61de82db0015 0xc1c40a81eb0ce1 0x1b6428b862185ce 0x3d408582250bea))) (q (q (w 0xd0c07a43bd877a 0x3d409987aa81eb 0x1e9a338c3bd0f0a 0x8942b285f501ea) (w 0x4cc3d240f5877a 0x17d42b282250eee 0xc1a07ac0f50ce2 0xef6173862103ba)) (q (w 0x2202310c32909b5 0x22ac07a467186da 0x3b439e46a78842 0xd843d846a98e1a) (w 0xca4209861f0d52 0x11da36cc2370c5a 0x110c24a86050652 0x1ff23b1c7ab08ef))))) (q (q (q (q (w 0x1c4a3b8c4bb0afa 0x6c445683c106be 0x175c36c870d0016 0x1c5c11b862d0826) (w 0x1d3c15c8b5a8eef 0x1d8c36c800b0b22 0x1dc43bb8b6701da 0x25d445a8a1f0b2e)) (q (w 0x38c414838106d6 0x1d8e11282ef064a 0x1f4452987bf0015 0x1dde2b281b1053e) (w 0x19c43bb87710e89 0x1a9c2b287630e52 0x8941928975116a 0x17d4177882906d6))) (q (q (w 0x7ac0ee87188ec7 0x1e3438cc821102e 0x19c43b887778686 0x1e9e0858975116a) (w 0x484056802f00b5 0xbe13684d708ae 0xba02dc237036a 0x16c39981ab0582)) (q (w 0xbbc19280e3048a 0x1d8c3d38771005f 0x25d445a8a1f0d4e 0xbbc2fa82251052) (w 0x16a23b1c4bd00b7 0x1e9e3f08ac3167a 0x1ec60248bb51465 0x1d8c50f863500dd)))) (q (q (q (w 0x161435547bb80b6 0x118c5ad867707f2 0xfe61c082ef0f62 0x954129869910a5) (w 0x644089808108c6 0x18b426083f90103 0x165c5b384910f76 0x25d445a8a1f0d4e)) (q (w 0x20a41c0836b064a 0x1594112805b05de 0x18a233bc7630bea 0xc542ee85e30c6a) (w 0x1a6638c871306be 0x287c38b870d03b2 0x17d4353859706d6 0x89412982ef1052))) (q (q (w 0x1aae3b186770aca 0x26c256876d0ed5 0xbbc414838100b6 0x1aac50f85f5116a) (w 0x165c34c870c8d57 0x1aac12881d90bea 0x287c35386770e2e 0x894177882906d6)) (q (w 0x202128c7630aca 0x10f2040c2250aca 0x102436486c7018a 0xfe427780ed0ee6) (w 0x1ca45b384910102 0x287c353876304a2 0xe041928975116a 0x89402d82ef1052)))))))) (q (q (q (q (q (q (q (w 0x1dda040c5f50aca 0x89402d8975097a 0x19c4040810b0bea 0x1ba128c2ef1052) (w 0xe063b1805b143e 0x43a1fcc7190f09 0x894177832501c6 0x42c112834307f2)) (q (w 0x10262fa848307f3 0xfe221ec7190efd 0x8941a1843d0ea6 0xe04204810b0bea) (w 0x16c04082510ec6 0x20628d871280b7 0x9463c7833f0e99 0xc2a1c0c48d0f25))) (q (q (w 0x692185c2250b76 0x125431041a58706 0x7840f886c087f3 0x102618388210b62) (w 0xc240f084170e39 0x105e17383070972 0x6ca204c2e90811 0xc7444341b385d6)) (q (w 0x9ec12a438b8716 0x279a13dc04f06ca 0xd74005443d8092 0xd8e1b1800a86bb) (w 0x2a1b0c3610015 0xb4c0054205840a 0x846108800a85a7 0xda20ffc1ff0015)))) (q (q (q (w 0x9cc1b3436984e6 0xa16142800a86cf 0x2a13fc27f0015 0xa0c005407180e2) (w 0xa06140800a8507 0x9ba0e8c1d10015 0x9cc03a426f84e6 0xb3e167800a80eb)) (q (w 0x2a036c06d0015 0x99c005426b84d6 0x9a6134800a84cf 0x2a033c0670015) (w 0x187c00542c7858e 0xb5616a800a8b77 0x2a30fca530015 0x22e40054621948e))) (q (q (w 0x19de4a2800a8ce3 0x2a34ccac30015 0x22400546ab919a 0x148e291800a8113) (w 0x2a360cb970015 0x13b4005464f8c9e 0x1c66603800a89db 0x7a23b1c8710015)) (q (w 0x9cc05441e984e6 0x9ce151800a8153 0x2a151c6790015 0x138c00545338a66) (w 0x19e637d800a89c7 0x2a37dcafb0015 0x854005405f80be 0x1dde3e9800a842b))))) (q (q (q (q (w 0x2a3d8c7c70015 0x1b6400543f187e2 0x2e3d3800a8db3 0xf1a3d3c1ff0cc5) (w 0xf1c22847bb8422 0x1e4c61d87c88f7f 0x5c00785a88f8f 0x1d8c3dd8314802f)) (q (w 0xf1a3e7c3630f77 0x11520ffc21103fe 0x29523e9c77d0f76 0x9ac2c647e18aee) (w 0x6400b426b8a4a 0x1be41158546802f 0x2bbc04f8ae48033 0x6404fc3a5074e))) (q (q (w 0x190434b86df0d0e 0x157401682ed0f6a 0x7b40f181f50a1e 0x1574287809e83eb) (w 0x2fc330409f805a 0xd6e2c0835a8457 0x95a292c567150d 0xcfc3cc401f803e)) (q (w 0x1986340876c8acf 0x2aba340c12b027d 0x12b438e468783ca 0x6b449383c08edb) (w 0x86432f47b585c2 0x1af4410421994de 0x12e43f7c2e9102e 0x1ffe06c80688ffb)))) (q (q (q (w 0x200e0d88361028d 0x4744ec804b0dd9 0x1ffc407c28d1182 0x1f0c1d583a70b26) (w 0xdac4a148118fa2 0x1d140d883610c3e 0x1ecc14f859311da 0x19e41a648119022)) (q (w 0x19c0b58609012a 0xd8430f88030282 0x42c0d882d7053e 0x23b43a2416b8606) (w 0x20443fb816b0cf3 0xaf43c188969007 0x270c0ec8759082a 0xa3453788171876))) (q (q (w 0x2c2c45587ed074e 0x1f0c40187b30756 0x1e0e40887f70fa2 0x1aec31f48038b5e) (w 0x13ac5b684dd0862 0x8c235dc577053e 0x10c40fe809500b2 0x12c409587a90daa)) (q (w 0xa7c61b84550d76 0x15dc58e81b105ba 0x7f43ca42319156 0x4a409386d50a3e) (w 0x4a62bb8b1d0462 0x1d2118c2d90b91 0x2c74094813f116e 0x42c06c87450362)))))) (q (q (q (q (q (w 0x1d7c16e85770462 0xba4184829f115a 0x1fdc3c188030f66 0x1af440b41299022) (w 0x2a6432446bd85d2 0x12f43f747838b22 0x1fbe09487a98972 0x3e62c88a9901f1)) (q (w 0xf4c3f18837086d 0x3e427682090a4e 0xabc3fb80db0aee 0xeac10c823f09d2) (w 0x29bc3f7875f0742 0x170a07cc7c30252 0xb5413f843703a6 0xd8429183d30fc2))) (q (q (w 0x15dc16e84ed0412 0x163c3fb878303a7 0x12e43c188170126 0x29bc07c87b31216) (w 0x1fbc3af84bd0e8a 0x1f4207cc7c30252 0x3b4094c11b009e 0x1d7c45587ed0916)) (q (w 0xb5607c878d100e 0x143445987770221 0x1c404483e503f6 0xb1c42e85310802) (w 0x2f042b583cb1016 0x1fdc3e981d90f4e 0x188434c87cf0d82 0x1ecc469864f06c6)))) (q (q (q (w 0xb543d0833505f2 0x1e34403875f1156 0x1fcc3e8408981f2 0x163c2bf87f709c6) (w 0x270c2568771095e 0xad450984bb0be6 0x20aa298c8070ebe 0x138c3e88039009e)) (q (w 0x3e43c688070ebe 0x270c59f4621892a 0x183431087f70b1e 0x284c25d85310fda) (w 0x2243a283ab056a 0x3e43c688070ebe 0x4cc085882d0f42 0xcd43d040898f66))) (q (q (w 0x1e3404482d50a63 0x3b4298408981f2 0x13c08d88ab0fda 0x1ecc08587d1105a) (w 0x201c3af808911a6 0x45a044c0f90f1a 0x1f4216ac0e701a2 0x188620a81d91796)) (q (w 0x92c5b388790649 0x2cfc0748a0d0086 0x124415c82b10972 0x23244f584ac8c9f) (w 0xc9234cc4af0f42 0x1dcc1fb80ed05e2 0x2f2c127842d0086 0x1ec1108b670e7e))))) (q (q (q (q (w 0x1244403875f0d32 0x156436587a11192 0x27ec061824e80f7 0x2d7c07680e50e7e) (w 0x124420d807b0092 0x23243d085910c9e 0x1d7c46987b3066a 0x164c3fb84b9100e)) (q (w 0x1ee04480f90f1a 0x15ac14382251039 0x93e25c80888187 0x10b43b9815b09e9) (w 0x1b2c4c88b05022e 0x21745c3415b8ab2 0x12f40708027079a 0x1f44027811b0172))) (q (q (w 0x106c33686a502b6 0x15ac0448491049e 0x3e43c688070ebe 0xa3c4f8870882b7) (w 0xcd418a87b303b2 0x39c07587a105f2 0x39e403875f01da 0x2d7c08d804f0859)) (q (w 0xd8c3e983cb01ce 0x1d7c27a84bd0e8a 0x4a43af40e7900e 0x278a075c78d100e) (w 0x4a6403875f051e 0x1e8409483350f65 0x56c07384c901da 0x1ec12780eb0ad6)))) (q (q (q (w 0x201c3af80890922 0x1aaa073c0f90f1a 0x179c35540eb85fa 0x1d8c36a4129842a) (w 0x3e43c680eb0252 0x39c2bc412980f6 0x2e6a073c07b049e 0x3e43c6812906c6)) (q (w 0x1fda03dc07b0112 0x1ee073807b0b1e 0x4c31082ab17b9 0x39e050842e8113) (w 0x3e64038c310f19 0x4a60fe823504b5 0x115409f81270d75 0xf1c2288681092a))) (q (q (w 0x16403a81290daa 0x2c7414f82dd0462 0xdc27240758aee 0x139201bc85b0bba) (w 0x7f411a86d70bba 0x3b413780370daa 0x13ac3f681070962 0x13743c5849508d6)) (q (w 0x21c042843109ae 0x1ec0bb810b00ea 0x15dc58e829f062e 0x1e3407c874502d6) (w 0x134c2344037900e 0x127c3f6882707ba 0x2cc436488ab0aae 0x1f8454c8115021a))))))) (q (q (q (q (q (q (w 0x7640f8881514de 0x1d140b5803711be 0x15dc3c6823101f2 0x1f4403d880705ba) (w 0xa7c2fa810b105a 0x135c1e58ada806f 0x107203ac495111a 0x11541e583f30142)) (q (w 0x2241ff8b31088a 0x3b45608013007a 0x13c2b780750fda 0xe8414f80370ebe) (w 0x20b43e8807b02ee 0x1eca01bc5f50216 0x41201bc0370266 0xf7440983ef0226))) (q (q (w 0x1fb41f2854f0ac6 0xb40be818f0fa2 0x42c41688070f1a 0x2861e588ab0113) (w 0x1ec0508b1b0a75 0x28601b87a10aee 0x125422a83cb0111 0x2840fe83c708a2)) (q (w 0xdc3d08577163a 0xadc033408980f6 0x86c04a868104aa 0x1b541e38bc116da) (w 0x8cc2aa808b05be 0x4c01e81fb0106 0x15bc45587ed07ba 0xfbc1ed83d70fa2)))) (q (q (q (w 0x2863e8856f0796 0x236207cc20113e5 0xa541178b5b0c6e 0x26142c882550d86) (w 0x13c0e080f9056e 0x7643ed40f98ade 0x3e436a853d042a 0x1fb422a85e5088e)) (q (w 0x1d7c02780a1111a 0x5f40c287450112 0x1f4403d8177031e 0xdc3d0810b105a) (w 0x21f40a884648113 0x20bc0f2810d0ba6 0xcd43c6816b1042 0x17cc01b87a10262))) (q (q (w 0x13c2b780750fda 0x20b404487b3053e 0x1ec0bb87d10216 0x3e6068868a8143) (w 0x2243d980370a61 0x414476878c820b 0x1d7a050c0a10e8a 0x2243d980a10676)) (q (w 0x19e201bc0370f42 0x2082044c59306c2 0x1ec1b58323021a 0xcec3d082e7005a) (w 0x66a050c8070f1a 0x1ec0bb80a10112 0x201c3c680370fee 0x1ecc0c280688113))))) (q (q (q (q (w 0x1ec403878d0112 0x1e9a044c0370fee 0x1f4c0ff80711016 0x164c1b1800b028e) (w 0x6143a280690f1a 0xc2005c7f702ee 0xd7c14f83350f6a 0x1ec01b800b0f66)) (q (w 0x28629887b28063 0x28407681370231 0x20b402780750fda 0x42c01887450fa2) (w 0xa7c3fb856b02ee 0x2243af800b0f66 0x1e32005c07b006e 0x2243af800b1772))) (q (q (w 0x1e82005c0370fee 0x2cfc19a88c9116a 0x1ea43c684b90b1e 0x5fc0c881930f66) (w 0x1e32018c00b00f6 0xc43af88070432 0x10240e940318016 0x64c3d988070f1a)) (q (w 0x1ec00581870e8a 0x1e5a01bc0310fee 0x1e840c8817f12e6 0x1d7c3d4878d066a) (w 0x2c0c987b3006e 0x16c271408980f6 0xcd43d080890143 0xdc3af87a90f1a)))) (q (q (q (w 0x64c3d980310fee 0x1e6a005c07b0016 0xde29480318972 0x108203dc4bd00dd) (w 0x19fa01bc415006e 0x32402180898b7a 0x8941c68a3b04a6 0x3262fa84210aca)) (q (w 0x9041e987b90b85 0x15cc00985210536 0xdc0ec80c900d6 0x2c18b824500f6) (w 0x32600983d4806f 0x2c01b82d700b6 0x41611385c0806f 0xdac51981770c3d))) (q (q (w 0x25c2ec8272821b 0xbbc24885f50b8e 0x4641b582728233 0x1f340f784bd0e6e) (w 0x2ed43b741198922 0x43650683a1021a 0x10cc1e081670375 0x4343b3873b1496)) (q (w 0x11ec30884c1097a 0x42c1b586f30c5a 0x1ac16b8635048a 0x178c37d834c821b) (w 0x18d418b810b0de6 0x171a094c24503b2 0x12f43a081ef05de 0x17641c980970546)))))) (q (q (q (q (q (w 0x13c0868129072a 0x12442fa81d90232 0x22d43b5410d9712 0x12f439b8bcb13d6) (w 0x1daa08cc5f5012e 0x27ac45a8129976a 0x130425e87371796 0x17d408c85d90c5a)) (q (w 0x1ac31a83a10922 0xec403381468233 0x4641b082730bb2 0x1244005805b021a) (w 0x160c61a4037806e 0x247436f83bd0df2 0x17c433e86a7044a 0x46615a8664821b))) (q (q (w 0x1cec20982d90f61 0x1bcc23d862d0c22 0x1cc20a8c2c100d6 0x91c0a8415b8bda) (w 0x1d144df836b06e2 0x12e439c41679162 0x10c43d8416b9382 0xb041cc860302ff)) (q (w 0xe9415e816b02a2 0x1ac3a0858f02ce 0x4cc39889bf09c6 0x1d120b3c8b10e8a) (w 0x1c3439881e90eaa 0x1cda0b5c345066e 0xc5438681d91796 0xdb439882f90672)))) (q (q (q (w 0x1cac15b8367130a 0x1cca0b5c73302d6 0x56a0b3c16b02ce 0x1ccc0b3872b066e) (w 0xa74427874482b7 0x1c341b9828882cf 0x1cc414e8745067e 0x1ccc0ad872f02ce)) (q (w 0x5ae266870a82cf 0x205c3a081d90829 0x1cbc0b3872b1772 0x454334416782b6) (w 0x234c12b802105da 0x860f289a5105e 0x1cbc12284150ecd 0x210a08ac1d902b6))) (q (q (w 0x61e3448ae7045a 0xcfc386821900d1 0x56c39784150e82 0x66e08a872b03b2) (w 0x78c0a881870cbd 0x1d143a0836b06ea 0xb43aa85230dfe 0x1ccc40a81150e56)) (q (w 0x66c398815b0e5e 0x4560ad872f102e 0x22420a8c8170e5d 0x90c45286e7016e) (w 0x1d0401e81e50e56 0x5440f081f103e6 0x56c397811502ce 0x865658020822b))))) (q (q (q (q (w 0xacc1c38c270ca1 0x56e19f870c82a3 0xe8c398815102fa 0x1ccc15b872b02be) (w 0xaec25685b082a3 0xe9c1d583710566 0x309c20c415f8e66 0x7f4434879482cf)) (q (w 0x2fb441e86e70a3e 0x9b439581878aee 0x544399870d0542 0xdbc37e419b82be) (w 0x5441d2819b184e 0x1cda0a8c73302be 0x4540a8815f8ac6 0x57e0af811482a3))) (q (q (w 0x9da03bca3100ed 0x248405382e907c2 0x1cac0c384970e7a 0x1e403b870d02be) (w 0x5442c88737091a 0x81c1e58733022a 0x1dc15b802080ef 0x1cda010c15f0e66)) (q (w 0x17c403bc73d02ca 0x1c2c25084a31156 0x2fc42b840a7822a 0x57e490848702a3) (w 0x1cac19c8a310e19 0x1cbc39980a7066e 0x91439141658042 0x12414c8088830f)))) (q (q (q (w 0xea43618a33009e 0x159415b86a7044a 0x64c24881870e56 0x1ccc05381150be2) (w 0x2d6a024c1650e62 0x29ec1bc83750b22 0xadc3538ab1074a 0x1cc439980a7022a)) (q (w 0xd14395408982ca 0x1cbc024870d0112 0x9142f640218042 0x1ccc19b87310093) (w 0x1cbc3f887328113 0x1f9439e40a78112 0x1d1431e81c3186a 0x208440b808d004e))) (q (q (w 0x143428f83c9016e 0xe429c8b6d07ae 0x15dc3f084ed0e6e 0x9143998529022a) (w 0x22439780210412 0x1cb2044c0a70e62 0xc6a053c815044a 0x7740f5872d1426)) (q (w 0x89437f8b4906ea 0x15942f8881511be 0x3ee07d810e82cb 0x7744df89c30c75) (w 0x119a087c81703d6 0x17c439b8921090e 0x3ec05c80bf0e7a 0x1d14087870d0cd2))))))))) (q (q (q (q (q (q (q (q (w 0x205c04681dd03d6 0x4540b287311042 0x2fe39980890e56 0x64c40986af0235) (w 0x12fc39c80b7009e 0xf5c24f83c90e6e 0x21dc22a8b6d08fe 0x17c42f2851d0a3e)) (q (w 0x270c50984ad0d8a 0x1cc44df83390e1a 0x224395873300b6 0x3ee05f872f022a) (w 0x1cf45b689fd0e89 0x24842bd857d0c32 0xfbc2ca865d09de 0x1cdc027849307e6))) (q (q (w 0x1b6c07d853d0796 0x270c50989bf095a 0x1cc417c83390e1a 0x2fc397821300b6) (w 0x17c4044872b0aca 0x843998529022a 0x152437e83568043 0x16dc1bd852f03da)) (q (w 0xbb45738697013e 0xc34184858f03ea 0x843a08733102a 0x1cc43b3815b022a) (w 0x2260108815061a 0x140422b84950e79 0xc1442e81570796 0x17c425084a30baa)))) (q (q (q (w 0x1d0408a850f0aba 0x15c2044c0890042 0x22401087410b1e 0x1e7c0ab40898e5e) (w 0x4542ae86ad013f 0x22401087410cbe 0x221439840898e5e 0x47405c8337024a)) (q (w 0x91c376872b0136 0x278c05e838902b2 0x17c42488193103e 0xc0c08a850f0aba) (w 0x12bc33d865f0cda 0x1d0439980890b1e 0x4cc39840bd8042 0x1c3404487330672))) (q (q (w 0x243a05ec4b9017a 0x2fe39e83330916 0xb042f883f900ed 0x1c343eb80be80ef) (w 0x151c0d183db0436 0x17142cb85ab0da2 0xabc49b873b05b2 0x5dc1d383ab06d6)) (q (w 0x1d14160860700ee 0x1284251849f135e 0x4cc39882f90ae2 0x1ccc04480bd0b1e) (w 0x454287855d0be2 0x1d0203bc0210e82 0x1dc01080898b26 0x1c341a3872a8043))))) (q (q (q (q (w 0x18d41f3813d0ea6 0x1de01088730e8a 0x2f626188f50a49 0x18b414b84c10901) (w 0x1cac05e85970b3e 0x9c4214842b0022 0x18d41f385631242 0x14a401087450722)) (q (w 0x2f622c83e50e6e 0x172c202833d10c5 0x1dc39880bd098e 0x106c1fd869f0dc6) (w 0x1cdc2c884b90042 0x256a03bc45907ca 0x208420481f103c2 0x98205ec81716d6))) (q (q (w 0x1cbc22a83d7066a 0xb840648039017a 0x18d430284430012 0x1dc39e8b7d0042) (w 0xebc4b2870c8013 0xcdc02e8730817b 0xf8c2a18618817f 0x9ec1f983ef09de)) (q (w 0x2fc395856f009e 0x259438684550796 0x243a280bd0e5e 0x1dc39e84430e6e) (w 0x12e42c8841b0d4a 0x2424687368013 0xd6c34186488013 0x9c00280bb03ee)))) (q (q (q (w 0x8ac2be855880ef 0x17540e188970a8e 0x9c03b83f50c7a 0x208440b82e90972) (w 0xd0439740778ac6 0x84395852300ee 0x1de39b80090a52 0x1cbc19a80a10e61)) (q (w 0x2401080770ffa 0x110c5be85ea8013 0x1d1401e873d0e62 0x17c42f985f50e5e) (w 0x150203bc02d0bde 0x28603b80091156 0x7641c583271795 0x9ec19a83150e62))) (q (q (w 0x1c342b7849309c6 0xd041a187370e56 0x1dc00480210742 0x2f62f180a10e8a) (w 0x2f405fc8e70e5d 0xbf453e86e6817b 0xcd439840c985f6 0xee439e887301f7)) (q (w 0x8405e80bf0192 0x2860508745007a 0x2fc05083130829 0x1cf4409815e8143) (w 0x1dc00487371156 0x164c16b40098142 0x1cbc3b3881680ef 0x84004833b066a)))))) (q (q (q (q (q (w 0x22600480888143 0x1cc401086350fa9 0x1b6419240bd8142 0x3d41128597005e) (w 0x22405e87a31196 0x8431a83a105de 0xbe05087310bea 0x1cec16c862309ed)) (q (w 0x8401786110c1e 0x84004874100ee 0x1b443238768805f 0x1d04316859700d6) (w 0x1de01086350012 0x122c234892101a5 0x1304194873d0d52 0x17d41a3870d00ee))) (q (q (w 0xbc39580a10e62 0x11dc35440778042 0xbbc19180e3068e 0xbc395807706d6) (w 0x8405087310bea 0xd0401b872a805f 0x8439783430e1a 0x1d0401785930c2a)) (q (w 0x1e7c32f40778012 0x243a08089902e 0x1dc07d402f805e 0xbe017872f0042) (w 0x1de2f782e903f1 0x9fc398825d06a5 0x164c16b8a4b066a 0x1d1403b872f0042)))) (q (q (q (w 0x2860048741005e 0x2e141c182ef0ded 0x81419a872b0e62 0x842c785930142) (w 0x1d1403b872f0bde 0x2860048741005e 0x128419a84f90e61 0x1cbc010858f0ae2)) (q (w 0x284004874100ee 0x1d22004c02f0e8a 0x861d0834710aa 0x1e82017c00b0e51) (w 0x28601783390266 0x2f600583430e51 0x1eca05fc1b10011 0x1982050c0a1017a))) (q (q (w 0x273205ec8d312a2 0x326004821306c6 0x1054228883d0069 0x66420c40d384da) (w 0x2843c68be10776 0xcf43d940f5937e 0x1e84005872901ea 0x3d61ee81508017)) (q (w 0x2f6c24385510af6 0x114441e87ed07ca 0x1e34016826d1156 0x1e343fe87d10142) (w 0x63457440fb8142 0x1fdc08ac1ed0ad6 0x42c050878d01f6 0x8ec13386d681f7))))) (q (q (q (q (w 0x2c07d87a082b3 0xcfc017400b805e 0x2e005875f0f42 0x2a07dc81b00d1) (w 0x56e1a387b30266 0x4320afc2a904b5 0x15bc20a80a715d6 0x7740ec810b005a)) (q (w 0x245c3fb82e7060e 0x1e340ad875f0016 0x2e01787d10142 0x1e4a017c3610011) (w 0x22050c751122e 0x143c2d340a78356 0xedc3ab410d8a1a 0x5963ef800a82b7))) (q (q (w 0xe9c462817b0ca1 0x17b43a5418792a2 0xdb43b08090831b 0x66e3a5809185de) (w 0xd7c3a68c05002a 0xce43a541ab8012 0x19bc048870f0363 0x1d3460281ab0016)) (q (w 0x1f2a0d5c00906be 0x2c4d0837302d6 0x3014048874b002a 0x1d5c004835f0e9a) (w 0x17b40d8416b8356 0x122c0d8c70f0357 0x6ec45587568377 0x5aa0ddc16b097a)))) (q (q (q (w 0x74e45581c3897a 0x232c3a8855f0eb5 0x11542f285e10a7a 0x86c45982810e0a) (w 0x46c07183330626 0xabc37680970136 0x4c41b38185108e 0x181c49b82f90742)) (q (w 0xb041b5836d0e96 0xdbc0dd81d30eae 0x2c0e1816b06e2 0xce4387409786e6) (w 0x25e1b6874b012e 0x5ac04b88c50361 0x6ee1be86f0812f 0xddc1d584bb0de1))) (q (q (w 0xcd43a64187830e 0x15ca0eec09703a7 0x222c10d800b027a 0xbbc2f98c13064a) (w 0x1d2c09ec75701da 0x12543a8829f03ba 0x5ac3fd870f0386 0x77604b874d06ba)) (q (w 0x1f5c09e83350e95 0xd740b58039097a 0x5ae3a880970e9a 0x7741f3887f07c9) (w 0x18d41ae816b1826 0x25c43080970e9a 0x17bc18c813c82d7 0xcd4430874b0ea2))))))) (q (q (q (q (q (q (w 0xa7c0b5800b06ba 0x25e04b874d0386 0x12f41a780150011 0x49c57840158742) (w 0xf5c36980a904c2 0x4f4221845507a6 0x1d9428187510072 0x25c31a85930eb6)) (q (w 0x2a625e80090e96 0x1244139805f0bb1 0x543a684bd0012 0x1d3419a80a90e1e) (w 0x1b4a00ac70f002a 0xc543b282fd14fa 0x1e40e9405f812e 0x2a625e805d0e96))) (q (q (w 0x2a02fc05f0426 0xfec34740a98152 0x28640e5858504ca 0xa5c22580cf0246) (w 0x25d43ab80e30806 0xbbc445838309f6 0x207a09ec5ef076e 0x1d2c19a874d06e6)) (q (w 0xc44054820b027a 0xbe418a40a98016 0x25c18a413d812e 0x12b4358879082d7) (w 0xe42b48b410d26 0x222c07285ef0ea2 0x130414b847d07b6 0x13e44ba80e30806)))) (q (q (q (w 0x74445838309f6 0x17a417e82fb0da6 0xa43ab816b0bba 0x2a409e874b076e) (w 0x2c2f7805f0eb6 0x1d3200ac70f002a 0xb44f0405f80de 0x4f632187788153)) (q (w 0xc1a0b5c5a50f39 0x1e720e1c2e915fe 0xb7a0e9c7e9016a 0x7762e485c5044e) (w 0x16320f1c2df0b81 0x145c5d541e984d2 0x7d61c1850483e7 0x7de08584850f81))) (q (q (w 0x20820ffc5f50631 0x1e4c105c2e70a12 0x8be25e805e845b 0x3f403ec07d019d) (w 0xd340fd86310aa2 0x136c136849507ca 0x142c218809507d2 0xaac3e28b6d088a)) (q (w 0x14841eb803d05be 0x110c03e40fd853e 0x51c004407d81fe 0x8ce581839a828f) (w 0x48211ac5e30629 0x11143fa41098212 0x114453687ba8243 0x93e2f487ba8477))))) (q (q (q (q (w 0x1e2212ec29f0f0d 0x168430d426185b6 0x9c625982b91472 0x2665ad809904a9) (w 0x15c2139c3290015 0x9de2c7852b14e6 0xa1e17487ff0611 0x59c3ac42198432)) (q (w 0xa26160800a82cf 0x2c1408d80b90d5d 0x13c43a140b9809e 0x26fc4e08246851f) (w 0x69c18642478b1e 0x7e0f2801e834f 0xa820f2c28f08c9 0x10a43d8429b856e))) (q (q (w 0xa8620083fe853b 0x37606e80d507ed 0x17bc51d83850c35 0xb0648388de8547) (w 0x934011809b00a9 0xc3408e880f13b2 0x7dc1d588c5051a 0x1562d7818501b2)) (q (w 0xd642ea84d10235 0x7140e4809b176a 0x205c1b6863d02ce 0x1544e082e9021e) (w 0xeac40f828d0972 0x8fc06d8a6f0326 0x59e01682190922 0x12fc092867b0d89)))) (q (q (q (w 0x18f40e28359094a 0x2084087881701b6 0x59c53782e91386 0x1562d780550432) (w 0x22087c3310015 0xa4c4c4412584c6 0x716026884882cf 0x8520e4c02d0779)) (q (w 0xb4c29342198a3a 0x9362bb8808847f 0x3ca0acc20102b1 0x124c46040c18182) (w 0x58e2e6816281e7 0x2142131c4471015 0x80429c42938906 0xc4601e85be860b))) (q (q (w 0x1fe2189c5fd0a49 0x17f43f9431b85de 0xca62f98812864f 0x1862198c29f1105) (w 0xc0403e434f8bde 0xa6e02a829a80fb 0xafa13cc27904c9 0x17bc0fc42bf8ade)) (q (w 0xd4e2fe88c283f3 0x2a05cc48f0171 0x181400543578c0e 0xd86307800a86b7) (w 0x2a1b6c6110015 0x18d4005427584ea 0xdde312800a86eb 0x2a035c06b0015)))))) (q (q (q (q (q (w 0x16ac005437b8b46 0xe1e1c8800a86fb 0x2a1c5c4e10015 0xe5c005438d8732) (w 0xe4e1c9800a8723 0x2a1cac3950015 0x8dc00542d185a2 0xe5e209800a846f)) (q (w 0x2a1ccc62d0015 0x18ac00543a38c52 0x2e313800a8753 0x137a01dc6150075) (w 0x185430943bd8c2a 0xe7e30a839e8793 0x221eac61509d1 0x4e4004412b8256))) (q (q (w 0x49e09380088273 0x22038c0710011 0x6a4004435f86be 0x6b60d680088353) (w 0x22036c06d0011 0x67c004406780ce 0x6be0d78008833f 0x220d0c1a10011)) (q (w 0x504004436386c6 0x5160a280088283 0x2209fc13f0011 0x4c409640098286) (w 0x1ce0988072825b 0x6e20a1c13106d1 0x4c41b341b98262 0x165c19387aa8263)))) (q (q (q (w 0xda6113806a86cf 0xc9a1f0c37d0129 0xf9e2cb806b0a1e 0x117c2e283690b91) (w 0xfa60d784dc86d3 0x2c088827307c9 0xe6201fc03f05a2 0x122447942d18b2e)) (q (w 0xf7424483ee87f3 0x10062f087f487ff 0x804204c83d0e01 0x16441368215082a) (w 0xf41dd84bb0836 0x1eba209c75d0f5e 0x42c20988e7022a 0xa2c12f411580f6))) (q (q (w 0xbb444d83651666 0x13c48b8acb0ba2 0x15ac08a8717060e 0x55c47387af03da) (w 0x239c3d7856b03da 0x97e0338146822b 0x182a004c0670011 0xa2e221849504e6)) (q (w 0x78a176c297140d 0x5c40b441e3859a 0x1c3c456871282d3 0x2d9c45a874e82e3) (w 0xa461488082859b 0x9d42ef836d06c2 0x2141cf825c8827 0xe1c1d44085810e))))) (q (q (q (q (w 0xd5c005425d86ae 0xdb41b08958873f 0xe7e144839e8843 0x104c0b282750521) (w 0xe4c04a41658512 0x1a9c38a4291872a 0x10be1ad83a8885b 0x10ce139835b0989)) (q (w 0x1116139835b0015 0x112e1b683610d99 0x117e3ce80af0f5d 0x51a08ac1150e99) (w 0xd8c11d446785c6 0xb8c24c814688d7 0x115a23bc45508a2 0x2ccc0ab447b88ce))) (q (q (w 0x7b45768685034e 0xdd41d1415780aa 0x1543c241a780d6 0x212c09f447d8f56) (w 0x5dc53e877d05c6 0x120617288c5074e 0x2174144806b0745 0x1df43c483cb04ee)) (q (w 0x178c2ee82e514fa 0x17a42288495089e 0x1ac289832684ef 0xa2410a83a30f12) (w 0x211c16a87710de2 0x1e1413b81850976 0x17742f384950efe 0xdbc1b5801d0bc6)))) (q (q (q (w 0x114424083731386 0x762f480550a36 0x17fc2c5804b1649 0x1e241e5858f0efe) (w 0x7425c8a7d0efa 0x120428d836f1386 0x1bbc3bc401d80aa 0x7602a801d0266)) (q (w 0x164c22f80910f39 0x16a453e82f90742 0x9de00e82fb05fa 0xb8c4e682d30509) (w 0x198c08585a914fa 0xbf417d83a10efa 0x74187801d04ee 0x9de099879c803b))) (q (q (w 0xea2187c37b0745 0x7cc129436f84e6 0x3dc32283dd043e 0x165c368806a81ef) (w 0x9cc219839907b6 0x104c0d341f38512 0x69e13a806b0522 0x94e1c383570745)) (q (w 0x136a240c4870efd 0x1dec0da8485853e 0x24bc253826d074e 0x18742cc859b0982) (w 0x158c1ee887b0c36 0x120624085f10efe 0x1c4c30480b50ef1 0x125413684310f0a)))))))) (q (q (q (q (q (q (w 0x187426084db09ba 0xe8a247c5ef06d6 0x1ac13a83110826 0x1dfc2ad85ff0ac6) (w 0x1c4c07684688623 0x228447444938ef2 0x124c0da826d09ae 0xe8c129827507ba)) (q (w 0x1e14243844f0982 0x1712227c39904e6 0x113c1b0898d05b2 0xe641cb85d7021e) (w 0x108c389444f8efe 0x121c1ee877904da 0x43c3c2825d09b6 0xe44c6843306da))) (q (q (w 0xdf4035837b0f8a 0x11840ea44238b2e 0x1d243c2818b009e 0xcec23f84950e26) (w 0x13043bc84db067a 0x108c2f7861909f6 0x1dfc2148597053e 0x158c291874883ab)) (q (w 0x1dfc0ea85ff0ade 0xdb4217878483ab 0x2544c68327072e 0x69c1be837b0a1e) (w 0x108e2cb829f0522 0xba217c5ef1221 0x10bc1e0859303aa 0x10c414f87890846)))) (q (q (q (w 0x1c2a211c77f0b6a 0xf040a186190942 0x752217c5ef053e 0x211426e41d585b2) (w 0xbc0ea85ef053e 0xa7c1e08597085e 0x162c05189c683ab 0x13c0c583ff09ce)) (q (w 0xa543bc833b0e92 0x152c30d80ed0a2a 0x133454586d10a8a 0x158c1ee834f099e) (w 0x1de214ac77f0bde 0x108c07e854f09f6 0x1f1426e85b90b6a 0xf94389829505be))) (q (q (w 0x165c14f847f04da 0x1f1426d40fd8f0a 0xa52211c29f05be 0x12140da87130102) (w 0x1e142cb80fd0846 0x3f62cb85ef108a 0xd6409a80f30f99 0x160416a864505ea)) (q (w 0x12ec20c858b14ca 0x231415a82bd06e2 0x6143ad848b108e 0x108c45587e88847) (w 0x108e19c8725097a 0x6bc04a82c703b9 0x5140a3812703bb 0x98c171840f08ee))))) (q (q (q (q (w 0x8442d4824f0fa6 0xd8c3b182f9062a 0x270c05c41278846 0x11645e582b5057a) (w 0xc5c3ad87cd093a 0xc540ec87250326 0x49c211836305f2 0xd8c12784510672)) (q (w 0x9da05cc2770846 0x2e605c8127866e 0x2e43ad833908bd 0x162a0a2c3450742) (w 0xa341b885910576 0x64c40f84b90756 0x44c1a989ec8423 0x1a2423287cd1712))) (q (q (w 0xa3c2b886fd0946 0xeac2c889d3137e 0x22ac3f485f30916 0xadc0a287251462) (w 0x2e4093875b015e 0x12ec0dd88c4815f 0x234c3ad4113908e 0x51439281850172)) (q (w 0xdac1d440af815e 0x2be09380ae8173 0xc8a093c1ad0129 0xbbc25e84b908de) (w 0x192a0a2c5f506d6 0x1304168426385b2 0xdac2348a8b056b 0x74e0ff81d285a3)))) (q (q (q (w 0x1ac2e04353862e 0x10be2fa894c8847 0x11da232c29f0f5d 0x14070446f849e) (w 0x119c3e940038006 0x165c353806a800b 0xf0421385c481c3 0x894074831e88cf)) (q (w 0x12443ee40e98b42 0x8845b389fa863f 0x17d420d831f0562 0x17d425c859113d6) (w 0x89428c8ac48443 0x76c0f382cd01ca 0x106c21e82b913f6 0x22d44f582ef0b16))) (q (q (w 0x44445583e483b7 0x222c28680e104ea 0x17d421f80e50e4e 0xd043ad82250436) (w 0x2bc3d783350f3a 0x79c3268a7283cf 0x1b0c4fc82cd044a 0xd043ad822105de)) (q (w 0xcd43ce85f513d6 0xd520f3c0af0f5e 0x10742ea831d0956 0x874112824b0d72) (w 0x22d44f584ad05de 0x1fa41398398843b 0xbbc4ba842f01c2 0x79c15c821c8497)))))) (q (q (q (q (w 0xd043ad822103b6 0x1ebc19a879d0bea 0x88414f824b015e 0xcd43ce83410eb6) (w 0x7dc2c880af0f5e 0xd7424a823a83b7 0xefa0f3c0af0f5e 0x1fa407682d51556)) (q (w 0x2fc0fb8a6503ce 0x1d6c14f83c102ee 0xcd43ce85f50682 0x1ebc0ed82d706ba) (w 0x76415f41e7815e 0xb8c59283ef050a 0x87602784910796 0xd7410e835d0fa5))) (q (q (w 0xb5c3e68029076e 0xd043ad81db006e 0x1ebc19a879d03ce 0x5143ce41db815e) (w 0x76c05787af066a 0x1fa413983ac828b 0x1e7414882ef11b6 0xec41d9836b066a)) (q (w 0x51405787af03b6 0x76c0a281d283b7 0x2bc3d783350f3a 0x5145c4875a828b) (w 0x51605787af0682 0x1ebc0a283430e49 0x43c12e40af815e 0xa444258008828b)))) (q (q (q (w 0x2bc3c482e9005e 0xb5c1e0400986d6 0x76e136847a83a7 0x1c9457e83190fd1) (w 0x2bc3c4802d03b6 0x2fc004836b005e 0x97c30441e78f5e 0xbc0f3879d043b)) (q (w 0x2fc0e987af017e 0x4cc0f3c7af005e 0x2b4498813e8443 0x43c1c8809500ce) (w 0x1e740468173014e 0x9b426d84d70442 0x79c02a8725014e 0xc3a056c0af0f12))) (q (w 0x234087895906ae 0x103c05682210f3a 0x115c26d84d712de 0x15439280a704da) (w 0x2b6057878903ce 0x17388ca 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1243022086805618709),(2,8412562073858041282588),(3,4686004453566673469484),(4,564558995632306692585052012572),(5,9445859000902036996222),(7,128657491853445),(8,1153047412648452265),(9,15638241382),(10,815243901732134952),(11,15705260236),(12,4081436564332337578954449468059242113125384226),(13,999917878492004448),(14,12013019161),(15,31435650271093774254186537),(16,106113140162600),(18,11953886516118047424537),(20,572010482681241625),(21,4630945797),(22,974901),(23,106115556016156),(24,61029607022636),(26,1031440325292630162),(27,58335319812791835864408089),(28,1630311),(29,1076488965479981159),(30,15369789542),(31,633900867054697136517223858272),(35,32039854962506255917269001),(36,11341930551),(40,5354813653491273922465216791248900),(42,4362510361),(44,83572548509828),(45,6912663593),(46,69825498374172),(47,864783493941952540),(48,29139474128901),(50,13154582625),(51,79724055724060),(52,55531780087836),(53,16040050790),(54,77524495597596),(55,864744459064385564),(56,112709404557340),(57,918813498284212253),(58,633890285780345517797259419656),(59,8523653173),(60,69825498456109),(61,105559626350633),(62,9076816018191838273683),(63,1108009768114151602),(64,98966247776308),(65,9076870068534930620518),(66,7121289989247122530400),(68,6778789941),(69,9076843043636752203878),(70,8523358261),(71,9076870068534930358374),(72,35737819258920),(73,3911115096732899516434),(74,11678236816),(75,103915996905512),(76,20937592543553152504557237182979645470),(78,3579091737044815364113),(79,1787986233449316405),(80,819747497936748597),(83,88520954478620),(84,12215287927),(85,118479416124025792452829193),(86,9445759841436355100700),(87,15302303844),(88,1153043564894232672),(89,140753462165649),(90,69824827285529),(92,9445859000900962467903),(94,436884901674197033),(95,106113677393948),(96,1992401497192979947524),(97,31133566484728744641896473),(98,14647120164125271072791),(100,69218087537905726451449884),(101,107764757471401),(102,869294787264938012),(105,1031423830738649184),(110,3911115096732228362261),(111,1071984267951915110),(112,131400095686697),(115,184724396580897),(116,970583377994787899702952271888),(117,1031427680908763180),(120,215418191262929458797800980484),(121,328785314934104084),(122,292185889606031205682068922396),(123,36266609340486183654442706781542286865915007008772),(124,3247018786085058797576),(125,6778781749),(126,591800023836902029828777836596),(128,968374536876777616),(129,633883637721706630220229042322),(130,9445804947806742708327),(131,963870386419859607),(132,65289890285396626637004936),(134,891813342875525219),(135,122610244370528),(136,9076870065234516426854),(137,571992889824092185),(138,864783494277496885),(140,3837386673830488252424),(144,14698094688),(146,95668316930076),(147,869290396399943708),(148,240188780625039931406190739486),(149,120406926319644),(150,119857371897885),(151,119857371897989),(152,105565800210461),(153,532535),(156,88521089064988),(157,3246757575107446743048),(158,105565331554356),(159,87971266134044),(160,103364831690780),(161,103915928789021),(162,77380476813767555505176672),(163,103364831576092),(165,4362485791),(168,35667222820769135657009180),(169,16040058935),(170,32340721232243820444401668),(171,4685941424613172355113),(172,8449433042359063699500),(173,7895963138110584709160),(175,72241877803954047448023176),(176,819750800901554279),(177,3837386676579804274711),(178,589330189420595642534363709536),(179,4095375366388906606596),(180,1126020317460029591),(181,8412535007725828448301),(183,35738288906269),(184,810740302104338456),(185,8412165710355146047516),(191,9445804909321754771500),(193,2576128493481046685961366307807248),(195,3542067626367602917405),(197,360328107062009881),(198,100066832949288),(202,8523358232),(203,1153040265621274720),(204,4362330141),(205,819747495520608296),(206,9224403479381037998243),(207,106113677910044),(208,88521357131804),(209,95668317397088),(210,4685909874126207950876),(211,8560208090637752320102),(212,106113677860892),(213,815243901798981672),(214,106113677795356),(215,88520417607708),(216,815243895893196824),(217,3320652652088536498194),(218,106113677860960),(219,106113677795424),(220,7084274890716094791709),(221,4685878354427045617709),(222,100067035111527),(223,1153035864554340447),(225,819747494782476333),(226,31435871668058053327265809),(227,3800484182882397790244),(228,3173087707797358166040),(230,56627869065251),(231,103366241099939),(232,8633922999994717143084),(233,9445602264933595349036),(234,4847973797558531440392429227474996),(237,8412562062312699854876),(238,5192861422063083213071741691985948),(241,1153049060909113446),(242,292185889052588347771976908822),(244,9224444022773874286636),(249,968378381945839712),(250,972895731105914935),(251,729113),(252,69825766793266),(253,16577388646),(255,118206023598135),(256,125905155678252),(258,99517145063468),(259,15369535541),(260,125905424130092),(261,69822679785516),(264,53330676391961),(265,125906229436460),(266,125909249073196),(268,129207985283116),(270,58337718299419360725663772),(275,128108406833255),(277,1801489334743490581),(278,819724956002066476),(279,105564391350336),(280,1153049061714428000),(281,559606933243809375611562254494),(282,138001327235236),(283,141300197212256),(284,100616656707686),(285,118759873749036),(286,100616522457190),(287,1153047412648255532),(288,819750800968704165),(289,128108473950310),(291,55531847295017),(292,55529901039657),(294,129207985676457),(295,116011094679596),(296,864775245390069800),(297,9445858996500970266750),(300,15637749862),(302,9445858987704877244542),(303,846764700607021084),(304,8412526000523754971177),(305,9445732877569461960800),(307,96218744381484),(308,129204361715756),(309,1126030764498247724),(310,14563876960),(311,128654538793005),(312,2576158205553331254519093306695721),(313,122609975935072),(314,16576921702),(315,125356540198977),(316,10994736874783047458850),(317,3837251554846148182041),(318,14429659232),(319,846773498378747948),(320,792727003912568876),(321,846773498378551340),(322,846773497975898156),(323,55531780087833),(324,17248010336),(325,118207567347808),(327,58280491884572),(328,106115691053182),(329,572010484828872721),(330,3914950750306368649100621550878745),(333,31435613377605626633723932),(334,1153052357094416428),(335,17248559200),(336,127558718603469),(337,572014330435149860),(341,16040943718),(342,71938096822548195128623159),(346,1153025966668111967),(352,1026913077708628013),(354,1351733),(355,11879563308),(356,106114751733918),(359,106114751733804),(360,42537851740912653186480612302198923286),(361,11879653420),(362,3247018787734594723859),(363,12953460780),(364,14027432032),(365,30240126902313),(367,16040452198),(369,15302434957),(374,61029741183015),(386,1044961022799274028),(389,257522661737780766182893494296),(392,9445588748632993898548),(393,4058747620859629346857),(397,64875548565542),(403,495452590436966473),(404,58830785011785),(407,4685950412021083480093),(408,8560289163680670335072),(423,8523726942),(425,8412287309746255880217),(427,16577388670),(429,16577650814),(430,106115557138476),(431,106115557138460),(432,16846250110),(433,103915995889692),(434,328785315336847385),(435,72241213793185400758018112),(436,633894217114057969373207838816),(438,16846119038),(439,77380476935376840541847648),(442,17248559230),(443,131406606360702),(445,16040943742),(446,16040452222),(448,100062068416566),(451,106115691372670),(452,4353900032388126728239),(453,122610245099646),(454,105015642677374),(457,106115691307134),(458,106115691176062),(459,122606217838688),(460,1153052361390276734),(462,11275149415),(463,9224444015624162623584),(465,9445859000902036734078),(468,9445859000900962992254),(470,1153043561136136288),(471,53329871085593),(474,1071984266945257574),(475,69825498636343),(476,1126024166086426726),(477,218256615219229),(478,1004422574275289185),(481,108312768168068),(482,109412279795844),(483,14161297540),(484,138004414546047),(487,1765464384605634593),(490,141300130111585),(492,125358017388676),(495,179226167279687),(496,131402243899518),(497,179227241136199),(498,1753287),(499,1076429586952806473),(500,9445732879215507537948),(502,98531291680770756681695240),(504,135805055344684),(506,463925193484681220),(507,477431040806371332),(508,3210062261836507676680),(509,27179958362),(510,35667149065324635481489452),(511,31435871731112847029248008),(512,16845578336),(513,572022030372397118),(514,3800452665933491224649),(515,120407396073604),(516,972883083501011008),(517,572022031244861531),(518,128657491951820),(520,9076843043634604195911),(521,9261337509270549151846),(522,15369273446),(523,436879403981840409),(524,217706389553168),(525,26575978586),(526,19608060267046251442359124962444443656),(527,141301808504928),(528,1130528864486801508),(529,1153049059767861350),(530,8523358240),(531,122609573568608),(534,6715299450453689180184),(535,391843407506751513),(536,14026940512),(537,118210788573280),(538,119311038685280),(539,114912656490593),(541,19608263128289557298964183238320529424),(544,1153043561136201824),(546,9445858996502446194784),(548,891813341801660456),(549,138002400526408),(550,977364688466264088),(551,5192886176331208839412424760885300),(559,8412580088802280054825),(561,215507366297616),(563,633897239428498927253011693664),(565,118759402864668),(566,119311441272928),(567,77681896472313778221187100),(568,129208186880102),(569,2693463348083981262873),(570,999917878962077846),(572,9076770979995400216723),(573,1026939474914050076),(574,963875885453852697),(576,54407307158358651348434996),(583,633883637832378078665460416564),(585,3691844252222281754401416835285044),(586,14564384864),(589,122610110439520),(590,119311374155873),(596,7305734904285539663896),(598,224853215133712),(601,26374651994),(610,1108007568553853024),(618,122610245099616),(619,1153040265822601312),(620,1153043564894748768),(621,1153043564894355552),(622,1153043564357484640),(625,125906228920364),(627,477436542123024388),(630,125907236102188),(636,8523595831),(637,8523726903),(638,436889297707253777),(639,454913043474923536),(640,463922444504809545),(643,43827361269562908573114372),(645,8560275652881788223584),(648,1153052360450777246),(649,454917994229940228),(656,127558718357606),(657,125905423613996),(665,1153052357832785964),(678,436898646240714797),(681,574464024742419781414476505113),(682,1108014716520284262),(684,26911522906),(687,463926292795432998),(688,26106216538),(691,963863239258193974),(694,31133566426178101195382809),(696,58280559460380),(698,100615515463704),(700,58280827895852),(707,1153043564894724192),(709,477431041611776016),(718,125905424121958),(720,1765480877145907216),(722,53330676473901),(723,1017922379719188582),(724,10872832132),(726,846776789799190556),(733,106114751643692),(741,4686004477759217975386),(747,12953460894),(758,4362526760),(764,4685936913316762279977),(768,3247018808627530489881),(772,106115691372688),(791,11879653534),(792,108314177724548),(793,19608344260406572436241149817239355408),(795,26295833830209098598187012),(796,477429394827395076),(799,1071984267616395360),(800,216056316706820),(801,105565196312628),(802,218255339962372),(804,26575978593),(810,3252489),(812,69823149547564),(813,32040260867454665727688722),(814,432390097535746064),(815,26575937633),(817,108312969625746),(819,454916891765620752),(820,1254504710997364850692),(821,212942009174246711825828847620),(822,3252501),(824,125907840032812),(825,3252503),(827,8671001142324062609452),(834,571992890361061405),(835,238715522013962265),(836,3252519),(838,3219755),(840,499957839600238638),(845,292759267566755869),(846,819747494782246921),(847,3252549),(850,3252551),(851,60480052191273),(853,1031427680909017132),(854,55531847360565),(857,7896071211305891586112),(862,405353106273173525),(863,1071965574308085862),(865,3837138964855463813125),(870,128657491853384),(871,810740851927334964),(872,60480052568134),(873,756693807639068712),(880,1026909785281298532),(882,15301681255),(884,105563317854232),(885,3911146642272665657389),(886,1807988108998335512592),(890,125909316288644),(892,1648386740300103743),(893,55012803315553413962596396),(894,1783461189653897241),(897,1765446791144415257),(899,4685950425765113225232),(901,52782598299676),(904,8412679167999451922518),(908,58035376137028565107671084),(910,27381153837),(911,14497194117),(913,3578961114515022086169),(922,8449428540408032542774),(931,100065759207448),(938,69825834000439),(942,55528894308381),(950,405349258250928144),(952,69276682010653),(953,866596112242148767599620784158),(954,477431043356925956),(955,8818597612911875686444),(960,8523276314),(961,436878303933120516),(968,64877964705827),(970,1044961022799724708),(973,61029606965292),(979,887308643468460076),(980,6509994025),(982,1153052358302900320),(984,1153052360450490412),(987,55531847196696),(990,10201342041),(991,14496841860),(992,14362542169),(994,106114550341728),(995,963870380647784473),(997,8523595838),(1001,107764757471276),(1004,1004417622379003936),(1008,129207985578148),(1011,1153043564156158048),(1013,3911115103331244294160),(1016,4362526773),(1018,14094114912),(1022,53329871052828),(1024,1153040262601252960),(1026,100616521982053),(1030,224852409729028),(1034,3691421716),(1035,434212),(1037,6778429469),(1040,434196),(1041,38387490427386481922007086),(1042,1031442526261944453),(1043,396351403905458184),(1044,463904850171019305),(1047,29140413947945),(1049,3911142141423495331870),(1050,3911142141423495331863),(1054,1769619),(1056,100065759404086),(1058,122604070289518),(1059,35737349365785),(1063,69823350890549),(1066,99516070494248),(1067,127558718095462),(1068,8412440461270913384512),(1069,97866870866067),(1070,56631627382820),(1071,97318120980524),(1072,99510097608728),(1074,15235481796),(1075,589329584846879257896546533478),(1076,1794264),(1077,1004359347591594057),(1079,572022031244599351),(1083,1859800),(1092,127558718234787),(1093,8523276310),(1095,31435871735624143372337174),(1097,25993897523213369436422148),(1102,13154590816),(1103,4649056940918242492446),(1106,1044961022799323269),(1107,1794117),(1108,55529699614749),(1109,1761376),(1110,3557138473),(1111,328785314464317460),(1112,8523661377),(1114,64874877411369),(1118,9076766467048917327968),(1122,35738288889881),(1123,118754168840228),(1129,35737148137504),(1133,391847256133091353),(1134,19608222563471558257211526388998356996),(1135,3691421732),(1137,1053962173935091798),(1142,3557007385),(1148,4353868500592994476102),(1153,127558718431396),(1156,860244157367992361),(1163,55529028624425),(1175,4685950428515368550416),(1178,8412471985915394564120),(1183,1053962173263577112),(1188,680091924392255496),(1189,135805055565988),(1192,35737819275309),(1196,1053967671761666148),(1202,1761433),(1207,2056408),(1210,8523276326),(1215,14610226646838981910546),(1217,67401968339036117913903126),(1218,35738289020969),(1221,1053962173263904832),(1222,1053962173263806516),(1225,4685950429615417049104),(1227,463926291654434857),(1230,1053962173263822902),(1234,29140078370836),(1236,69823350677529),(1237,4686004467858848030740),(1238,1053962173263708200),(1239,69826907979841),(1246,314472437201334384956046753822),(1247,4362461225),(1249,4362330137),(1254,7084396500551491420312),(1257,69823350808617),(1259,468400752277372933),(1260,396351403905458196),(1265,53330676416537),(1266,3246811620502199762961),(1268,292758717542408217),(1269,64874877280281),(1271,468400752277348360),(1272,3837377657284981891077),(1273,125907236061347),(1276,3837170491702391414819),(1277,982955825293259964260374749202),(1279,38387748452091342000267285),(1281,99517815881782),(1285,31435318265738591692202009),(1287,1157550457016320096),(1289,35736879570961),(1294,8523595841),(1296,5638727773255976118991888419274760),(1297,463904850170945558),(1300,69822679695386),(1303,69823350825001),(1304,436884901003075609),(1314,531485786106380338),(1317,869298635421351964),(1320,69826371133527),(1322,129208187396260),(1330,3246811622151735681029),(1334,1769651),(1335,3556974611),(1336,4685950429615417262151),(1340,69825498456095),(1342,15369396357),(1349,33249297426088779860983830),(1350,292187098568775836954656432198),(1356,1787958192144269316),(1358,31435871735624144043712520),(1365,3246811620502199779345),(1367,29139474292761),(1368,53330676359185),(1369,8560081976655387877385),(1381,3557105699),(1388,125908578615429),(1397,3557007379),(1399,4353900032388126613551),(1404,118210789040281),(1414,869294787264872476),(1416,7084364974254185283648),(1419,572022030774812719),(1420,69825901109295),(1428,999917328065290387),(1430,135805257162916),(1431,2023640),(1440,3837359656632313913361),(1442,127558718480580),(1443,4685936917165052977193),(1449,688321261383786147337877004296),(1456,69826907979823),(1459,531454995149824019),(1461,3557138458),(1462,128658230165701),(1468,128107199168677),(1469,999917878962077879),(1473,571992890495311913),(1474,69825901027369),(1478,7268485587786221010961),(1492,35667149065308140994945062),(1495,4353827965996116385811),(1498,436900846807425041),(1499,743151119899574340),(1500,6778429481),(1506,3800484190580187258921),(1509,328789163828871193),(1513,9224480051020600803506),(1517,128658230149331),(1520,35736879603729),(1526,15369699461),(1528,531474789715075142),(1536,47832917008409),(1549,6107316266),(1560,30240126771225),(1562,463924643527991334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5cc0468a0f0159 0x1eba056c0af0f12 0x1ebc01781d30012 0x1774083885a8013) (w 0xe6437083a30716 0x99c210895904a6 0x1c40368269054a 0x764142827f0272)) (q (w 0x1e24174802f060e 0x16ec14881a9015e 0x240d6819f012a 0x263d783750f5e) (w 0x1e7419d86bd0eb5 0xc1c18484b913fe 0x2bc3c4802d05d2 0x2600487af015a))) (q (q (w 0x9dc19f87fd0eb5 0x2402a8725015a 0x2942004c0af0f12 0xa441d1402d8062) (w 0x1c605782608063 0x2403883470eb5 0x4fc02b810880e3 0x136c17183d904e6)) (q (w 0x117c3ad8a0f032e 0x24053826d08ae 0x1ebc0b5879d00e2 0x15e3ce800900e2) (w 0x1e22038c2370845 0x1c2056c0af0582 0x1c2084c55b0dca 0x2a2a09cc2dd04b2)))) (q (q (q (w 0x3b446d83dd0df2 0x5ac21987e882d7 0x55409c86df0072 0x7c40f08a6f1532) (w 0x1f340fb810911be 0xb9c00480ad05ba 0x1e2439280550f5e 0x15c3928417015e)) (q (w 0x1e7405787890012 0x1e24160879c80af 0x213c3d740ad815e 0xd1c084c0af0f12) (w 0x15c3ce8009015a 0x5cc1a9872482e7 0x1e220b9c0570f3a 0x15c0b980af034a))) (q (q (w 0x1d6a02bc0090f3a 0x240578789115a 0x15419f87248013 0x1e24004833b0f5e) (w 0x1062004c057015e 0xeec174814b137e 0x2bc3c4800917c2 0xeac09b89a480af)) (q (w 0x15c3d7414b856e 0x108401840578eb6 0x8dc26b81970862 0xc408282748063) (w 0x216413680e105ae 0x1d6c02b82370742 0x30c4392882f0f3a 0x2bc3c482e70012))))) (q (q (q (q (w 0x1e22018c79d0eb6 0x1c9400480af11da 0x15c018833d020b 0x1c9202bc0490063) (w 0x2bc3c480d9068e 0x20543d780310012 0x15e02b80af0f12 0x1e720b9c39709b9)) (q (w 0x4d45b5405780ae 0xcfc08241a59042 0x1e22018c0570062 0x2bc018879d0416) (w 0x416618872480af 0x4241a380ad00ad 0x1e24082879d0062 0x15e3ce8009015e))) (q (q (w 0x15a056c36b0cb1 0x1d6c34287af067a 0x2bc3c480090062 0x41647687248063) (w 0x2bc3c480090062 0xc419f81048063 0x15c05787890012 0x4fa004c009097a)) (q (w 0xf641cb810f025e 0xa240cb84db05c6 0xc61368457014e 0xfe13a8361007d) (w 0x15e21a81a103b9 0x6840d783e10f61 0xd8c11d8005086a 0x164c01883510512)))) (q (q (q (w 0x7b446340af8012 0x1c5a082c26d0ef6 0x7b408a8105155e 0x20a401f41058ef6) (w 0xbbc153871f001e 0x1e9c119839b0f7e 0x20f443b8a6d0242 0xe8c1b5800b072e)) (q (w 0x25bc44e878f01c2 0x242c9826d165e 0x2405781050672 0x13c20e400f8512) (w 0x1e94076848b0be6 0x122c3c780ed1556 0xcb41d141058e2e 0x10e4280806b0222))) (q (q (w 0xd5c4b7845110ee 0x118408d41098f4a 0x10a40bb818b0223 0x42426084d909b6) (w 0x4263d2804f0916 0x4561cb82c706d1 0x4be1cc838d0f61 0xdb41b082d9002d)) (q (w 0x4541f3839f025e 0x4143d283e50212 0x2400787170f56 0xdec2224105815e) (w 0x2c40dc410986c2 0x5c1b6816909b6 0x110c24a85870212 0x412058c2730516)))))) (q (q (q (q (q (w 0x3c05780b10b26 0x1de2007c2890012 0x26fc2c541058eba 0x2bc45480088213) (w 0xd8400b400f801e 0x12ec27f401786da 0x1d2208ac3a706e2 0x4cc3a5881b0672)) (q (w 0x24007874d015e 0xf2c4028bb6825f 0xccc3e983150a26 0x46c08e80e301ae) (w 0xdc437682d50136 0x231414684bb06d6 0x2c43ab848b108e 0x1c641ab81850012))) (q (q (w 0x7402a8749012e 0x1d34057812f0e1e 0x242c98289001e 0x2be0358532801f) (w 0x1afa071c5f504a1 0xdac10d83991306 0x1dec0348008825f 0x1a6004877b1036)) (q (w 0x177424d80b911b5 0x1c5c3d5878f05ca 0xc54002846f046a 0xd8c1368495066e) (w 0x3c034820508d6 0x3c12288548173 0x236c097842e827f 0x17cc24580ed05de)))) (q (q (q (w 0x1e941f287ab07ce 0xa2405883370f1e 0x1a4004813f0e2e 0x242c980b9001e) (w 0x2e62c9800880d3 0xc2097c3630e31 0x3a018c0091036 0x3a09fc0690092)) (q (w 0xc43674169868a 0xc60078169027e 0x2407d83370e25 0xc409f8715001e) (w 0x3ee19b812e8063 0x5a621980f50f09 0x2bc3bf85f10072 0x3ec040858f0512))) (q (q (w 0x1540858009001e 0x164c0348031003a 0xc9c2d341a18012 0x4341d185df0ee2) (w 0xd5c3bf83e507ce 0xa3414480b10f0a 0x1de446283ab06d6 0x4360c280550216)) (q (w 0x12c0518a9d015d 0x1e643c98569022a 0x7dc1d588c5051a 0xa240588337030a) (w 0x6842c9810b021a 0x1a40188009001e 0x1f141e0400f827e 0xfe4244813a8063))))) (q (q (q (q (w 0x3840bf406981da 0x28e11b83950522 0x245c11b80e1089d 0x24007856b0146) (w 0x8dc40082908147 0x2cbc1d1410d836a 0x26b41b0811586f6 0x3c11b8197021e)) (q (w 0x6d4136810d09b6 0x3c11b80a30e1e 0xe540bf82908147 0x4ee16b82370782) (w 0x1f141c984670731 0x8dc07082d70276 0x28c1ae83430e1e 0x9b408640a3801e))) (q (q (w 0x28e05c80a28277 0x4fe1d083870b59 0x5fe5dc833d0ef1 0x68600780090686) (w 0x6be05f802f0781 0x3c19a8bb90e25 0x28c0d087150012 0x1d2c19e870e8343)) (q (w 0x28e051800f0342 0x68621883770f61 0xa440db843109ba 0x6e60078237072a) (w 0x74e1e0835d0699 0x1f14213837d0f61 0xe5c2dd81d303bb 0x74a0f3c10b046e)))) (q (q (q (w 0xe641be87c505ae 0x3c11b81b903ce 0xe1c22741b98216 0xf9c3bf41e7846e) (w 0x15ac5dc878503ce 0x6e4004833504e6 0x98a0f3c00f0146 0x245dc898d06fa)) (q (w 0xdb41c38399066a 0x8dc0dc825d06c2 0x6e605181e7001e 0xe5c11b81a10521) (w 0xe5c11b81dc8343 0xcd4476874883bb 0x6bc0ee81e783a6 0xb5c08582370342))) (q (q (w 0x6dc1d641a1801e 0x6de00782370522 0x6bc1be87c503cd 0xb5c0d081b70732) (w 0x42c00782370372 0x28e00485930146 0xe5416482370f59 0x3c05183770522)) (q (w 0xf743bf41a1836e 0x1f020dbc7850926 0x4e40dcc0390866 0xf9c38d41dd868e) (w 0xf9c3c241e78e42 0x240f388ed0efe 0x25421887b103cf 0x3c1a38341046e))))))) (q (q (q (q (q (q (w 0xc742344221872e 0x1c6c15683dd0abe 0x6da119c7210e2a 0x8841be823311da) (w 0xd1c11b81af0982 0x17c400482dd0682 0xe6209cc00f0272 0xd1c1a0813903ce)) (q (w 0x3c16e8237035e 0x3c00481dd03e6 0x2405181a10b26 0x3e051800f0676) (w 0xdba051c2cf035d 0x12f4007413986b6 0x6de40d877a8343 0x68600781a100bd))) (q (q (w 0x68400782470011 0xb8c08f814683bb 0xd8c127823b08aa 0x240448748823f) (w 0x1c3c0d5800f03ba 0x1d220a3c1a103ba 0x7743a68055002a 0x51e00781470216)) (q (w 0xc520d0c0890ef5 0xa120e7c1cf1622 0x8141b181cf00da 0x68442f84bd00db) (w 0x6860a3800f0012 0x1d1a0eec1330d9d 0x15d438a41e7866e 0xd1435681dc83e7)))) (q (q (q (w 0x8860f38712840b 0x197a102c2050d5a 0xd140ee8233813e 0x8cc11041dd840a) (w 0x205a0eec20503ba 0x17b436742058a5a 0x1c6c1228345040a 0x3c00481dd0ad2)) (q (w 0x1faa0eec1a1028e 0xe9c2c784b91386 0xf6c0c985691682 0x1ac11c80df0efe) (w 0x47206fc05504b2 0x1b7404d80190006 0x19b434484b30b16 0x12e432f89c315de))) (q (q (w 0x17c44f183a70b1e 0x1de406f850f0aba 0x12f424880fb0092 0x42c0a382450012) (w 0x3c0c9801d00aa 0x4f2001c1a103ba 0xcfc3c94019867e 0x242c980028093)) (q (w 0x37e1e580648007 0x49a0a3c5a50091 0xcd42d64127833e 0x7761d0835f0343) (w 0x8161b585070521 0x8419e86ad0141 0x3c0018009068e 0x2843db87128143))))) (q (q (q (q (w 0x1702050c00f0012 0x71c185422186fa 0xa420e3c1ed0ad6 0xdd416b83c104be) (w 0xc0d480b9005e 0x205a0f6c00f097a 0x9140f68713126a 0x22400440a18142)) (q (w 0x116c1ef4089801e 0x118c368809d09fa 0xc9419182290df2 0x1b7428785d5018a) (w 0x163c35284b3015e 0xbbc4f584b90cbe 0x1d2419d80a90ef2 0x2761ba810b0102))) (q (q (w 0xe64260829d09e9 0x67c0d6809506fa 0xdc09f83c102ee 0x2041ba82d7013a) (w 0x2e4001802f0216 0x3c04480a10012 0x2182044c00f097a 0x224001809d8742)) (q (w 0x103c5bc82848143 0x17042e287d305c6 0xb5c0ee80e1049e 0x284001835d06ea) (w 0x7ca050c0b90112 0x12f405040a98bea 0xd0400a40a1801e 0x224050810b015f)))) (q (q (q (w 0xda09fc00f0006 0x3c09f80030172 0xd741d081a10142 0x12f400180b90112) (w 0x10ac0524003801e 0x1e12007c1910096 0x100c348403795f2 0x12e1c188b509f6)) (q (w 0x2262fd85a10c39 0x28605a81ff0f55 0x7e2052c4c1069d 0xc004813f85ce) (w 0x68603b8008833f 0x7fc00141ad8006 0x7b405a878483db 0x185c30041ed8006))) (q (q (w 0x7b43bc41f388d2 0xd04389833b0682 0xaac29941ed835a 0x8ce14f848e83f3) (w 0x1dea0f6c34703d9 0xa1c0044235884a 0x24ba11cc0030dd2 0x63c58c89af0b1e)) (q (w 0x17bc23e82350ef6 0x8e419b80090006 0x63e45580030dd2 0x8e4123c8b10ef5) (w 0xc0f6818f066e 0x92e1b9877a831f 0x1e3a11cc2390279 0x94e4d480a18142)))))) (q (q (q (q (q (w 0x243bd813f0f1d 0xc9c07681f2827f 0x1e943d5878f07ba 0xa0f9c1f70bde) (w 0x4fc00142598142 0x3ee12980fa827f 0x63c11c8259003a 0xc0f686e90172)) (q (w 0x8e603b877a831f 0x76a12cc33f031d 0x215409f41db814e 0x4fe12c818f03da) (w 0x7b600187550d9d 0x1b3c3c283790901 0x7b212cc003035a 0xd1413e8259035a))) (q (q (w 0x1d2209fc18f027e 0x4fc004833500ee 0x7fc3a5418f8006 0x7b609f8003031e) (w 0x7b412cc0b50ead 0x1c3c001818f0e96 0x2e411d418f827e 0x1543a4809703db)) (q (w 0xa3c1d3425f827e 0xc1b98a1d1352 0x170420f85c284c3 0x17bc423815084c7) (w 0x97c13182af04cf 0xf7419385970b32 0x1d5c0fb850f044e 0xc0c7874d1156)))) (q (q (q (w 0x4fc38787510012 0xc0c7874d1162 0xbc0ed418f827e 0x1d2440d81db8172) (w 0x2409f874d0686 0x236001808d031e 0x2343a480970475 0x4fc05c818f04da)) (q (w 0x914181834c811b 0x8740d74097811a 0xb5c05f802f053e 0x2343ae80970172) (w 0x2fc00240978012 0x3c209fc0b906ba 0x7fc38840ef81de 0x25c1228779016a))) (q (q (w 0x1a42078c08d0006 0x2e1445a84fb0b1e 0x2400185ef0976 0x1254229418f811a) (w 0xfcc23083cb0f32 0x130426e84290316 0x5dc0e9836b0c3a 0x17bc12280f3115e)) (q (w 0x234004856b0006 0x87614f80b905ae 0x163c2e581370221 0xf2c1f783ff0976) (w 0x17bc45587d30f32 0x7dc004856b0006 0x234122869d0f26 0x93c10e80b906ba))))) (q (q (q (q (w 0xd740c787930d3a 0x91405c81f701e2 0x11340f640f1811a 0x1c6c0468009178a) (w 0x25d417684fa8223 0xd7408884bb026f 0x1c4c00187150172 0xfca078c0f1012e)) (q (w 0x162c21482a30a5e 0x7542c784bb0b8a 0x234004856b0006 0x8cc14f80b905ae) (w 0x22bc4f28177029a 0x234027800301e6 0xd640e583648223 0xfdc09a81df05ea))) (q (q (w 0x34406b84bb0b1e 0x240fb877f0222 0x3c419a8713011a 0x123c1e040f1812e) (w 0x2fc09f82d7053e 0x3c405c80031496 0x130427c4097812e 0x9b40da800309b6)) (q (w 0xd0c082829f012e 0x3c60468009012e 0x234004831702fd 0x3c607880970686) (w 0x25e07881db012d 0x2e1445a869109f5 0x17bc004858f0f1e 0x39c53240f18006)))) (q (q (q (w 0xfcc3c883f7020b 0x1eac1e5843901f2 0x15ac455845708a2 0x1e9425986b7009e) (w 0x12ec2c786e903ee 0x242f7808d012e 0xc37489a90006 0xe1458b4111812e)) (q (w 0x26ac2c541358bde 0x35c1fb413f93ca 0x22a4078414d81a2 0x3c600483390976) (w 0xc2c5832f02dd 0x163c5178be10976 0xc00480f1036e 0x3c604680970222))) (q (q (w 0x196c31c84cd0a01 0xffc2cc821f079a 0xc28783270abe 0x44602780090ad6) (w 0x7bc06b82a3027d 0xc2f780090ad6 0xb0c22e8aaa81af 0x77c4f787910546)) (q (w 0x172c34a80d707ee 0x4442c784bb0966 0x1eac3d2804f01f2 0x15ac23f84950172) (w 0x9b437485ef0012 0x23404b800301e2 0x163c25d870681af 0xc00488c51426)))))))) (q (q (q (q (q (q (q (w 0x3c413686e901ae 0x35e001808d012e 0xd8c002846f00ad 0x91406b80b908d6) (w 0xc0048239011a 0x163c1304005812e 0x1404b80030dd2 0xa3c3e540058012)) (q (w 0x9242c7824b046a 0x9b422b811f0796 0xc00480d7000a 0x1604b808d0172) (w 0x12a02bc5970f61 0x48c51484fb0b0a 0x17bc05c802f0282 0x16b400280030352))) (q (q (w 0x12e05c802f0742 0x23638a84b9026d 0x12e00280030096 0x6a4017849708f5) (w 0x1ab43e440978172 0x141db8009012e 0x25943c240978006 0xc1db809701af)) (q (w 0xe842d6809d000a 0x25e05c804b005e 0x27404b81ad0e25 0x1dc389404b8096) (w 0xc004833500ef 0x12e0258097867a 0xe8400481c70b59 0x332078c0b9005e)))) (q (q (q (w 0x12e02580f100b6 0x35a078c0b91619 0x27407883b7033e 0x35e00180050096) (w 0x35c025809d00ed 0x12e04b80030012 0xbc1d0819f0b59 0xa5c41140778172)) (q (w 0x1427d897509f2 0x3144bf40978006 0x161452280e51452 0xbbc27d888b012e) (w 0xc00280290bde 0x9e013811c8053 0xc0c884f10111 0x8ac08b4089800a))) (q (q (w 0x12e40144097818a 0x46a014c04b000a 0x940b1885d0046 0x141db849107be) (w 0x8e004855d0006 0xf34022802710b9 0xbc417986450046 0x1a9404480970baa)) (q (w 0x156420d84b30d3e 0xc1db84910bde 0x1425c80090a1e 0x962c780088047) (w 0x33402580290046 0xcec3a4402780ee 0xc0d08027066a 0x1ab404f841a8053))))) (q (q (q (q (w 0x1425c80090b1e 0x40218a20808b 0xf8c0c5877e8003 0xc00284c709de) (w 0x17bc20d86a50b96 0x163c00284b90006 0x19ac08d40778012 0x43bf804f01e6)) (q (w 0x131c24885590cea 0x13c400180050996 0x4a2000c317000a 0x2e402189f1104e) (w 0x24002856b0922 0xd6406385d48087 0x77c1fb826505ee 0xc2f780b910ba))) (q (q (w 0xfec34780090a1e 0x3a044c0050972 0x13c413858b176a 0x10c03180890eea) (w 0x195c000861d16c2 0x1dc25c80250ac2 0x124400185ef0742 0x2e419a804b000a)) (q (w 0x2401380291772 0x32c17187768003 0xb4c299877f06c6 0x1d32007c0b903f2) (w 0x40078025831a 0x1540cf878e801f 0x60c383878e804f 0x106c35283e31682)))) (q (q (q (w 0x186c528834f0816 0x17bc05c85330b2e 0x242b48003000a 0x163c013800f004a) (w 0x1d22007c0010012 0x96000874d0356 0x165c3bd886f0ef1 0x2e40128533068a)) (q (w 0xc00283d50bde 0x237c3c940298002 0x11400485690a5a 0xf5400786e90052) (w 0x3e0008003000a 0x1bc014c8b10005 0x3e0028001001e 0x17c3bd885f00d9))) (q (q (w 0x10e00080050172 0x7409780230ef1 0x2e408580270086 0x24000858f001e) (w 0x12cc1e783a68047 0x1de41bc84031632 0x17bc0128043068a 0x242c7800f000a)) (q (w 0xc00080230dd2 0x24007855d008a 0xedc2b680c28047 0x42c00e812f0ef2) (w 0xc00281570172 0x9600080090aba 0x2d1c4c981c514e1 0x140048379132e)))))) (q (q (q (q (q (w 0x1de2013c0031632 0x943748027023e 0x163c011806f02ae 0x400280030172) (w 0x6004800f0aba 0x2d4a007c0290085 0x199c339809b0526 0x12e420d89e314f2)) (q (w 0xc24881930b1e 0x65458c8009000a 0x10c0018001062e 0x12000c1ad001e) (w 0x14a4000c001097a 0x148c27187488007 0x3f431f40058002 0xd0412c40098e92))) (q (q (w 0xa8402e88ab0012 0x3e000803d0026 0x1ac1ba80b3034d 0x4c15080cd001e) (w 0x154a007c001007a 0x1d2c3a880690156 0x5244de8009041a 0x10c424a809507ca)) (q (w 0x13043e2833109b6 0x12cc2e5841503c6 0x12f414f84bb0b22 0xf400982a10bde) (w 0x1c2002c001000a 0x140d382e1097a 0xf400982a1001e 0xe2c3ca40058002)))) (q (q (q (w 0x2c043824107ca 0x69c209808f0106 0xa8413a806b06ea 0x26000803d0026) (w 0x42c005c2450699 0x8e4558784801f 0x22012c4e30001 0x9141d085ad00ba)) (q (w 0x48c3c0402786be 0xa61af80bf0282 0x9141d085ad0012 0x219a013c02706be) (w 0x4c14f81e302a6 0x412288ab07ca 0x10a41f64043897a 0x1484351850b0796))) (q (q (w 0x12ec23884b3133a 0x15bc13d821b0b22 0x1a7400984e30542 0x91401e80430f26) (w 0x9140048001097a 0x16002800f004e 0xc52007c0c90001 0x229410681cf003a)) (q (w 0x9e000803d0486 0x10e3a687550e95 0x10c022c20d0b39 0x28c403740438002) (w 0x12c4e980a08097 0x18c25e825280c7 0x1409e80250086 0xd8c013800e8087))))) (q (q (q (q (w 0x11400040638216 0x1d34391874a808b 0x1ac0414045808a 0x413a803d0486) (w 0x1a40cd874c80d3 0x18c02288ab07ca 0x1ac2aa8164808b 0x9d401e80130542)) (q (w 0x12c45583e50002 0x9a022c063008a 0x6140c340278262 0x12f4013874d0e96) (w 0x1ac52a8164804f 0x401e80130542 0x594144803e8097 0x86c00982a100d6))) (q (q (w 0x1e9402581d906ca 0x27a400084bd007a 0x10c0228025004e 0x2952002c005027a) (w 0xf92013c0010026 0xa8420980830772 0x9d401e801300d6 0x125c0fa403f8002)) (q (w 0x10e1db87850886 0x1161b683611319 0x26341f280130aa9 0x21a44b285db07a6) (w 0x413687f508ae 0x22025c7790086 0x1de4321804b068e 0x11a025c0050e26)))) (q (q (q (w 0x198c4fc8257016e 0x14dc444827103b2 0x401e801310ae 0x15bc01485910976) (w 0x23438d83410e1e 0x941a187150152 0x22014c04b000a 0x2602580290682)) (q (w 0x1ac047821b0635 0x1c5405482750026 0x401e86e90e2e 0x4271804a8053) (w 0x18e03c874c808f 0x18c1a28b83045d 0x1e43c74063868a 0x34c000406380c6))) (q (q (w 0x24014804700c6 0xf12023c04b000a 0xbf417d83e5104a 0x1ac01f80830bd2) (w 0x413a803d0026 0x12c0048029008e 0x86c2084005800a 0x15bc1e5836507de)) (q (w 0x1dfc29081d9009e 0x204389803d082a 0x1d240fd80010026 0xdb40a240098676) (w 0xcf40044029846e 0x5b41de4009800a 0xf9419583b8808f 0x1ac0228083011e))))))) (q (q (q (q (q (q (w 0x7ec01e80130542 0x1400482470002 0x12e10680008013 0x2031c5770001) (w 0x147c00040698a3a 0x1b629f800080d7 0x2037c53d0001 0xf5c00040718a72)) (q (w 0x22629a800080ef 0xf42046c3d30001 0x80c000408f8006 0x26e10b8000812f) (w 0x204ec20f0001 0x14ec000409f83fa 0x2a64a580008143 0x2055c0030af1))) (q (q (w 0x2d1400040b9965a 0x31633880008187 0x2063c6770001 0x2b6400040c996da) (w 0x33639a80008197 0x2069c8890001 0x2fb400040d797b6 0x3c652a800081cb)) (q (w 0x207ec4ed0001 0x8fc000411193e6 0x47600183fc822f 0x201ac0350001) (w 0x4c000411f882a 0xf601e80008027 0x2091ca7d0001 0x1e540004129849a)))) (q (q (q (w 0x4de001879a825f 0x139a09fc2070001 0x80400041418006 0x5261828000828b) (w 0x20a9c9030001 0xfc40004157842a 0x5b6109800082cb 0x20b7c6ab0001)) (q (w 0x564000417f8412 0x3ae075800082b3 0x20c1c7e10001 0x67400040118022) (w 0x65610c8000831f 0x2001c0030059 0xcd400440018dea 0x26c050402d800a))) (q (q (w 0xcdc00a40a180ee 0x12f4518805e8337 0x66e374819b048a 0x67619b88b10e99) (w 0xd9430d83730f49 0x22c041821b0b2e 0x47c24a81d907ca 0x7ec1e3819d08a2)) (q (w 0xf400980a10bde 0x20e012819b0dd2 0x75c01382df04dd 0xf404b823d076a) (w 0x4e012801305f2 0x4e00983390105 0xfa012c0c900dd 0x2401682f90026))))) (q (q (q (q (w 0xb1408f4005800a 0xe2c25b4005800a 0x21a4203849d0256 0x1c3a004c3c706da) (w 0x15bc505401385b6 0xb603e8406804f 0x33a01ec07700c9 0xb407f8b29008e)) (q (w 0x136a016c3010886 0xe0c003403f821e 0x1de2003c2e90e96 0x56c3a540438086) (w 0x1f625e802e808f 0x1d22041c0c308a9 0x22e002877900b6 0x11542f28157078d))) (q (q (w 0x179c0348bd28143 0xebc0b840c38bbe 0x175c1108094823f 0x2bac0d9830882af) (w 0x66e476872082b7 0x19c0de805904b5 0x5fc142807704fe 0x1416e802f01fa)) (q (w 0x12f402e8778833b 0x2dc01e8000833f 0x784184866900e2 0xebc18381d903e2) (w 0x67c031819d05d2 0x7c43c140b7897a 0xc245b583070176 0x2de1a380b68177)))) (q (q (q (w 0x16b410583af0025 0x47c01740138742 0x2dc25e808b0026 0xbc10585ac8027) (w 0x2594023419f8742 0x10c174819f105e 0x4e25e8013016e 0x12c406740478676)) (q (w 0xb407f8b290186 0x1942d4808d0c62 0x18342218039007a 0x1ac0a4402d800a) (w 0x2540808174816f 0x19c25a807f0c12 0x56414283c9024e 0xbfc0a2818f018e))) (q (q (w 0x1834016806b80d6 0x10ea03fc02f0886 0x29442638b410b32 0x4d403f878507ba) (w 0x17dc3bf80810e26 0x1fe25e82d7000a 0xfcc2a184ef069d 0x37c002804f004e)) (q (w 0x1d241ce807f04f6 0x143bf87130102 0x110c16b806a80ff 0xb603e802d0c1a) (w 0x31406388690819 0x1f416b803d0f7e 0x12f4009802d093a 0xb4023811e805b)))))) (q (q (q (q (q (w 0xcf4023801300fe 0x173c18940138026 0x672016c005080a 0x12023c34d00c6) (w 0x12f4023406b80b6 0x17143ec839880fb 0xf040bb812706fa 0x1ef4017837505ae)) (q (w 0x12f4009807d070e 0xdfc114832080fb 0x5ac3b981910b16 0x4436386dd0852) (w 0x27ac25c85910966 0x1dfc2b1871305de 0x22c00285f106ea 0x1f43de80130ef2))) (q (q (w 0x2ee17480ba80ff 0x252203fc07f00fa 0x18c41f9833309e6 0x86c032803d0796) (w 0xcec3a4804f04f6 0x1ef43bf87130ac6 0x1fc1ab838700fa 0x47a01ec0050026)) (q (w 0x1fc03e803d0676 0x1961a3808a807b 0x16240598089027d 0x19c142828303a2) (w 0xb5c1e082910726 0x2ec01781a906ea 0x4c01e84bd00ca 0x672009c03d067a)))) (q (q (q (w 0x18c1a380a30c12 0xf614f81170862 0x4ba032c4c10989 0x4c0114067813e) (w 0xa7c05681ae8047 0x1e4a03ec2d70026 0x1d4406c88150676 0x34039407f8e36)) (q (w 0x6f415481610502 0xfcc020825b0676 0x8c41e584290862 0x3f408b817f0b82) (w 0x1416b829f00c6 0x12540528b7a801b 0x30c425d874b026e 0x1fc2b1800d0e1e))) (q (q (w 0x1403e80130072 0x1d5c2b1800c8083 0x1f400980410f92 0x24fa020c0050046) (w 0x8c4262818309aa 0x1c3c031816502fe 0xe402081f70f82 0x1416b8013053e)) (q (w 0xd1c25480068083 0x1408585f10072 0x20ca003c0230082 0xd3c30d84a102ba) (w 0x17c42c885c10b2e 0x4c4554023800a 0x18c16e80228083 0x4c14f80410eae))))) (q (q (q (q (w 0x3401e4007800e 0x143bf87490ac6 0x1640af803a801b 0x10c400280770306) (w 0x3f408b817f0b82 0xb5c009829f00c6 0xca425d80aa8047 0x3403e80230ea2)) (q (w 0x4c00384590f82 0x1744184400d800a 0x1c543c980d9064e 0x23b438d4023800a) (w 0x124c30b8294807b 0x1c4c3bc83dd0c02 0x11643e085f10efe 0x3742b84041800a))) (q (q (w 0x164446f881503c2 0x164011857080b3 0x17042cb8619099a 0xa7c2f880410b22) (w 0x18c16e833b000a 0x3640ad40238026 0x1644020cbf10ae2 0x1d243a8870f07ba)) (q (w 0x1f042f880130046 0x14006800708b2 0x17c45f8811c801b 0x1d441ee8487073a) (w 0x1d2a011c005068e 0xf745f88059067a 0x17c41a38751090e 0x3400280210046)))) (q (q (q (w 0x1872003c013000e 0x18342f8803900ca 0x1312011c005001b 0x17c425d8137108a) (w 0x8c1b581af000a 0xe416b808b0c1a 0x4c14f8007048a 0x343bc4059800a)) (q (w 0x1d2006c005044a 0x224a032c0050aca 0x2994079811b01a2 0x209c0328177017e) (w 0x9ec112821f001a 0x1c4c027829f00b2 0x4c3bf87850102 0x3600280070aca))) (q (q (w 0x279409b85d10c65 0x36425d830913b2 0x8b4011836b035e 0x1c6c3e4829f05ae) (w 0x1c2b285f10026 0x10b2011c005001a 0x12ec0bb8473026e 0x19641b581af03a6)) (q (w 0x14122829f05ae 0x8c00680070026 0x164105884080b3 0x10c402b4059801a) (w 0xdac1c786090c36 0x5dc0324057853e 0x19602780d901e6 0x113430c84c116f5))))))))) (q (q (q (q (q (q (q (q (w 0x12ec0cd8065026e 0xa7c16b8057035e 0x8c00285f10072 0x16400680070026) (w 0x8c45587c08047 0x1c00688ad0026 0x17142cb8294801b 0x8e002829f05ae)) (q (w 0x8c02ccbf10e15 0x1c4c009818b0852 0x1c2f8877f07ba 0x1400684590f82) (w 0x299435b80e680cb 0x3e42c883f70966 0x9ec10f8bf100ca 0x13c0c584290046))) (q (q (w 0x4c3bf871307ba 0x1f0400385650be2 0x8e002800d08b2 0xa7c16b8057035d) (w 0x17c4009834d00af 0x1960028007048a 0x133c2308aab0831 0x186438d83890776)) (q (w 0x4dc194857f0c36 0x19425d80ab023a 0x1f0400385650be2 0x14011800d08b2) (w 0x360038023115a 0x8e122833d0115 0x6bc17489090b59 0xe8414f82d700ae)))) (q (q (q (w 0x17c40118005005e 0x35c228402f800a 0x12ec055857b04da 0x13412a402f805e) (w 0x1411285a10572 0xbc4568022809b 0x1e00680070026 0x4e4148843107d1)) (q (w 0x36022823704e6 0x8e00280390865 0x124c545836b0569 0x1e141ee80ed0c02) (w 0x158c19d87790046 0x1dfc3a480810e26 0x4c00382370be2 0x177c038402f800a))) (q (q (w 0xa440ab83970752 0x45c0b2817f0862 0x1d2a022c23700c6 0x1c3c01780471862) (w 0x11e0098007008a 0x11c1c388ed035d 0x8dc16b80450e1e 0x1160178013000e)) (q (w 0x43c023c0b90751 0x7c410281830d9a 0x8c422588df03b2 0x1417382dd046e) (w 0xa44218801080af 0x1c6c02b87928023 0x11a02bc013000e 0x60c471810f06da))))) (q (q (q (q (w 0x5ac33440478046 0x2ebc54c86df02aa 0x158c2f8804707ba 0x1f040f081f10612) (w 0x8c418381d90046 0x1411b806305ba 0x1960aa8150808f 0x1e6438a83dd14de)) (q (w 0x17c401187c1008e 0xba418381e103e2 0x8dc0084047800a 0x1d60dc80048023) (w 0x142008c011008d 0x60c329893f114e 0x1c8406a83dd0c82 0x20540ec81f103c2))) (q (q (w 0x142b188df1862 0xbac0f888dc808f 0xf74184830d0ba2 0x1c543cc8a6f01b2) (w 0x142f88563008e 0xe402b80110866 0x8c4022802f00ea 0x4c003823700c6)) (q (w 0x4619d800505ba 0x205c06d81e100c9 0x1d5c1ee8a6f1042 0x1c3c03a85f10046) (w 0x1c3c47680050ea2 0x1c01780450022 0x2e00580118026 0xdf401687c5037d)))) (q (q (q (w 0x10a42e280238b2e 0x10cc3c283dd0316 0x1dfc11b803905ae 0x1f9c006402f800a) (w 0x3605f823704e6 0x13742cb84c10059 0x2fc3bf8237089e 0x62c214800d0f0a)) (q (w 0x1594006878507ba 0x1dfc009800700ea 0xc2006c0050e26 0x8dc1cc837d0286) (w 0x165c2e24031870e 0x8dc01884c1005a 0x1a8404740318efe 0xabc36189ef101a))) (q (q (w 0xffc0c584290062 0x10cc3c283dd01f2 0x1c4c027802f001a 0x442b280390efe) (w 0x4c005838700ea 0x6ba006c005000e 0xe1c11b88ad05ae 0x1c00580130022)) (q (w 0xca4049402f801a 0xc3421984bb0336 0xc600280d914de 0x9741bd85df0049) (w 0xd62012c3870732 0xb423481670182 0x3541ee80250982 0x20840cd81d903d6)))))) (q (q (q (q (q (w 0xc421982e9102e 0xc5c11b8039007a 0x1d456585f10052 0x1a1c0b84025800a) (w 0x340178025048a 0x4c00380110016 0x3612280208017 0xdac2e7886b0731)) (q (w 0x223c0b18321186a 0x158c2f883dd090e 0x4341cc4011800a 0x443c2827308da) (w 0x343a4822501c2 0x143bc877f046e 0x9ac41e86d2801b 0x26b41bd8361032a))) (q (q (w 0x8dc136803f032e 0x7a2010c347036a 0x9622586cd00d2 0xa6034836103d1) (w 0x254012801111c6 0xe5c3d8843105b2 0x165c1cc810f04e6 0x9600282250d4e)) (q (w 0xb644ce80290129 0x171408783970862 0x121c01640298732 0x110426082730f32) (w 0x1e4c16b80290b2e 0x6d411b8021004a 0x2e3407740218276 0x130411480a908d2)))) (q (q (q (w 0xe8c0ec81f103c2 0xd8446f83990022 0x26b41ee848706f6 0x9b40cb803f0eae) (w 0x8dc2f880390866 0xe7416d8751036a 0xd1c010813b000a 0xd1c01081c3001a)) (q (w 0x4c0058007001a 0x12003c00b067a 0x2bc003400b951a 0x461a18006801b) (w 0x1ac2d64013801a 0x86003835f0742 0x1d5a009c4bd0026 0x1a012c0b503fe))) (q (q (w 0x9438740298682 0x1d2a012c0130052 0x4400380250682 0x2d1c2fc8834804b) (w 0x92017c04d1446 0x179c0b740218042 0xb64039803300de 0x21416b85c5050a)) (q (w 0x1c0b6835d053e 0x9435385970026 0x3a42564031800a 0x1c6c5b389fb0572) (w 0xbc00282250bee 0x12ec38e841b0966 0x1a9c2cd85990062 0x8401285650026))))) (q (q (q (q (w 0x125423a402f800a 0x18643cc81030982 0x47409b83dd01d6 0xe41ae82d70976) (w 0x942b285f7000e 0xbc14f87930042 0x12b2009c0050026 0x53407989e502f2)) (q (w 0x12ec111821f0e3a 0x1c54009827b0b22 0x8401788410f26 0x4400280250aca) (w 0x1c1a087508027 0x300407682d08043 0x142b185f107ba 0x942198756804b))) (q (q (w 0x1d401080290e1e 0x4c01c8375001a 0x36002805b000a 0x8600680290e95) (w 0xa600384bd03b9 0x15840a086b50209 0xe8a017c5910976 0x8c3c940318152)) (q (w 0xe4219879906ea 0x1ba011c0050026 0x1442018c0310bbe 0xce0098375072a) (w 0x41c1e38a03019d 0x25c04d80cd025a 0xe64018810f072e 0xf2c21480230066)))) (q (q (q (w 0x1e641ee83ff0316 0xdd40ee80290866 0x158c00980070072 0x1e4c4208715009e) (w 0x440028021001a 0x1e92003c007066a 0x36003877f00aa 0xea008c0070695)) (q (w 0x60c2e08437010e 0x3f40bf82d3011a 0x4e0028063022e 0x8600383af0ef5) (w 0x1c117402380f2 0x1540c982348053 0xf5401180130052 0x30d2011c0070dd2))) (q (q (w 0x22f423e83ff1566 0x1dc03883c30a1a 0x5fc16980b70796 0x158c01c80fd02ca) (w 0x1c0028063001a 0x11f41ee80408063 0xc43bd85911156 0x140fb85f7001a)) (q (w 0x24bc21d4033800e 0x11f41ee82670576 0xcc58c85911156 0x17dc00680110062) (w 0x14374802303ee 0xbc3854011800e 0x1c00883508047 0xcdc02e878e8023))))))) (q (q (q (q (q (q (w 0x4411784bd000e 0x1e4009402f800e 0x3a019c00707aa 0xbc25e803300f2) (w 0x7ca017c0070022 0x1c428683371156 0x18c00280070096 0x1c01780110dd2)) (q (w 0x22ac19487aa8067 0x4400784bb0156 0x1c019802f0f4a 0x2fc4011403b800a) (w 0x1eac1ee83ff0316 0x1d34027803b1156 0x17dc3d285630066 0x14374802f03ee))) (q (q (w 0xcdc07d4023800e 0x8c00e802f0022 0xeaa019c0070dd2 0x15c40c288c50376) (w 0x164403680c9093e 0x8c374802f0066 0x4409480630096 0x26a40074033800e)) (q (w 0x8c37480330022 0x3d43ab4011800e 0x274c01dc0050ea2 0x7dc2c885f71156) (w 0x44c00380050dd2 0x1ba401780330022 0x12da008c0070046 0x4004812b021e)))) (q (q (q (w 0x1dc06485df0bca 0x3f407880b700e2 0x8e008806302fe 0x11f41ff83cb027d) (w 0xe40068433009e 0x3c02f85650ef6 0x1c5c00880230e9a 0x1702011c005000e)) (q (w 0x12f4144843306ce 0x1c401c87a50a1a 0x5fc03180230022 0xbe003800505a6) (w 0x23b43bd40298052 0x282019c0070e2e 0xf2c019816d0222 0x1e943d583dd004e))) (q (q (w 0xa414480b103ee 0x1d3401187170022 0x8e0028007005e 0x2603b80090191) (w 0xa600880d300da 0x1c5c01081290096 0x8c02f8063000e 0x5ca010c4bd000e)) (q (w 0x1724165862f024a 0x20c1e583eb0852 0x1eac1ee85630512 0x143d280390866) (w 0x1c5c0fb8063000e 0x1dea017c0070022 0xce003874d115a 0x1794223803500dd))))) (q (q (q (q (w 0x9c1e5803308aa 0x1eac1ee802f0e9a 0x7dc3d280390866 0x4438b80230042) (w 0x2732017c007000a 0x1152019c0070262 0xcc04b809b078e 0x1d3401383cb066e)) (q (w 0xbc476877b066e 0x1eac1ee80250f1e 0xe40fb87a50866 0x1c5c00880210512) (w 0x8600280070046 0x8e1bd8361073d 0x3f407880b70011 0xd44008806302fe))) (q (q (w 0xc41a54009800e 0x270c32e4025800e 0x13c0c581191426 0x8402a80250e92) (w 0x10cc23e83dd0ac6 0x2400680110072 0x542006c007000a 0x141ee85f10652)) (q (w 0x10cc006871b0e42 0x44004803900ea 0x3625e8009800a 0x1e14012c3dd0239) (w 0xa24188877f0162 0x12ec00685f10022 0x2402a88c506d6 0x9e00380050042)))) (q (q (q (w 0x1c841ee84bb0239 0x1c6c0588563005f 0x342f880110512 0x1c00280270012) (w 0x2410880208013 0x2405d8712801b 0x5a43bf400d801a 0x4404085910072)) (q (w 0x14004800d0be2 0x1c841ee8058804f 0xe403a871b0866 0x84008802700aa) (w 0x1400680090be2 0x165c260800a804f 0x5c1d183a907ba 0x8c41b585630f0a))) (q (q (w 0xa24462877f0162 0xabc1ab874900c6 0x211c040813d11a6 0x17c40088055030a) (w 0x9c0108009001a 0x1c4a005c007000a 0x24013800b034a 0x5bc00e81e68013)) (q (w 0x240108363001e 0x4a4014400b800e 0x54004804b00c6 0x840c9800b11a6) (w 0x79c010400d8012 0x604084400f8012 0x1c3c4698ab10042 0x8425c8591001e)))))) (q (q (q (q (q (w 0x3625e800d0016 0x82007c0910f25 0x3d43cc40158122 0x5200bc0050be2) (w 0xcdc0078017048a 0x1d42c888ab048a 0x24005800d0022 0x17c401d400f8042)) (q (w 0x18dc0f24015800a 0x1f244df81cd0c72 0x17c450988d30b22 0x306c38e4017800a) (w 0x191434682f704f2 0x27bc37e8703095a 0x5c0278bcb0232 0x234c3618a1302fa))) (q (q (w 0x3c1ce8015056e 0x4403a88ab0b22 0x14010800b001a 0x5619480aa801f) (w 0xcdc3e381330f32 0x2425d80390866 0x84007800d0022 0x87c2a34017800a)) (q (w 0x1dc420c864507ea 0x299415e819905aa 0x12ec00887510f92 0x17c41d588c5051a) (w 0x141ce8021030a 0x12ec00a8756804f 0xc5c07b4015800a 0x106406886fb0ce6)))) (q (q (q (w 0xaf4079811b104e 0x9c00a8a65009e 0x23141468017073a 0x61400e85f10756) (w 0x1d40b68021001e 0x3400480390866 0x1db200ac0050022 0xacc15d84bb1386)) (q (w 0x3c00a81850756 0x10cc017400f8042 0x1c6c2b180110072 0x3c00685f10016) (w 0x17c402c400b800a 0xe4219872107ba 0x34005871b0022 0x162a00ac005001e))) (q (q (w 0x61c4a8817b0312 0x2200bc4bb0b22 0xa640164009866e 0x26140bd869b113e) (w 0x1c54004870f11a6 0x1c8400a84bb002e 0x164401c871b0866 0x3c00680110016)) (q (w 0x3403a80050042 0x2e08580098022 0xedc006c33f0f1d 0x243a689650f56) (w 0x11243a5400f800e 0xe43a4884f0006 0x1e400280090026 0xe00383d5001e))))) (q (q (q (q (w 0x1e944b286b30239 0x3c40a9898b093e 0x1c002817f00c6 0x143d285630012) (w 0x764097400f800e 0x11e443488df0002 0x110c24b82510196 0x1c004803906b6)) (q (w 0x2ebc3c14011800a 0x3446f881503e2 0x38c00887ab07ba 0x1c004874d0f4a) (w 0x38c031800f000a 0x1c001877b0e9a 0xd84135400d8012 0x114c1e180c906f6))) (q (q (w 0x125c065847910d2 0x2401c835b0886 0x1fc43cc400f800a 0x1401c84490f0a) (w 0x17b402440118012 0x472009c0090ea2 0x4c2b183dd11f2 0x1400785f10022)) (q (w 0xf0a008c00d0006 0x21a4229800100ce 0x110c24b80cb08f2 0x14004803906b6) (w 0x4e0a380088003 0x56004854d0acd 0xfbc02881f100c1 0xac04740178016)))) (q (q (q (w 0x5e34f8655002e 0x158c00a83dd0c92 0x6403180010026 0x2400285910972) (w 0xf742544001800e 0x1bac324874b002e 0x43a4839d0ea2 0x1401c84b90b22)) (q (w 0x3400880030016 0x120c4b287c88003 0x60008009091a 0x1dfa001c00700f5) (w 0x10c007400d8f52 0x2401c878515f2 0x3e00087fd000a 0xf742b285f10239))) (q (q (w 0x3c1ee88f9000a 0x14000800d0be2 0xdc09e400d897a 0x7a007c0070012) (w 0x88c5d44011856e 0x1dfc007858b07ba 0x12e42c881810022 0xe446989851562)) (q (w 0x17c42b2824500be 0x3425e8007000a 0x8940e4400d8002 0x1f243bf8af90702) (w 0x2c24684830072 0x340008009000a 0x3600588608003 0x3419c83450319)))))))) (q (q (q (q (q (w 0xd14004400d8012 0x360068000801f 0x48c50140038006 0x141b1816f00b6) (w 0xf744b287988023 0x275c2a580530672 0x162c08c82230532 0x195400580050012)) (q (w 0x2ac44c28649017a 0x234c0c084b90b22 0x15942f88011056e 0x3400184bd000a) (w 0x32443240018002 0x4841368183025e 0x1022001c0090002 0x9b43a6809f013a))) (q (q (w 0x3600380090002 0x34001c0630005 0xd22006c0070e9a 0x341228011862e) (w 0x3740ad4013800e 0x6c26680a7023a 0x140421484c10046 0x32421c83eb0af6)) (q (w 0x9b422b84510796 0x121c00081210be2 0x56004800507ba 0x1e3c57c87ab1596) (w 0x159401c87a50026 0x24003877b001a 0x2743df400d800a 0x41368003013e)))) (q (q (q (w 0x1c00840038012 0x540e085a88023 0x24000826d107a 0x24000826d01ca) (w 0x1d44008874b0952 0xe40018749073a 0x562001c0050016 0xd240bb81a311a6)) (q (w 0x13041f584290036 0x1e14280848707ba 0x1594122800d0efe 0x16a453688ab0006) (w 0x115c1e5883d01ca 0x413684510872 0x4600280070012 0x135a009c0070691))) (q (q (w 0x9ac0d185b30b6a 0x413681590292 0x52c14d40158012 0x4c00a80050aca) (w 0x21dc2d480c90022 0x3944b7845714da 0x484006826d107a 0x240008003048a)) (q (w 0x1401287988007 0x3c0d8874c801b 0x2e003800b0006 0xc19c805b0f1d) (w 0x2c0048007000a 0x186c25d8136800f 0x17c4000826d08d6 0xdcc00280090006))))) (q (q (w 0x2c00389d3000e 0x1ac0068792801f 0x2c2b285f10976 0x10cc136846b0672) (w 0x3c00080030072 0x262006c009000a 0x53c353822512a2 0x1415b8565074a)) (q (w 0x65c08a899c800b 0x1004090826d0512 0x241b581770002 0xe942c880050672) (w 0x2c15b800311a6 0x1c007800d0012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h28 h29 h30 h33 h56 h58 h60 h62 h64 h74 h92 h93 h100 h106 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z897,(R u101 Z1892 101),(R u57 Z3015 57)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1125 u118 118),Z2228,Z3488⟩,⟨Z538,(R u121 Z1277 121),Z2480,Z3920⟩,⟨Z768,(R u29 Z1565 29),(R u54 (R u37 Z2710 37) 54),Z4023⟩⟩,⟨⟨(R u1 Z37 1),Z922,(R u101 (R u71 Z1988 71) 101),Z3247⟩,⟨(R u7 Z343 7),(R u71 Z1167 71),(R u46 (R u37 Z2278 37) 46),Z3641⟩,⟨(R Z594 u74 74),(R (R Z1363 u28 28) u155 155),(R u121 Z2525 121),Z3952⟩,⟨Z788,Z1606,(R u120 Z2833 120),Z4049⟩⟩,⟨⟨Z141,Z964,(R (R Z2086 u33 33) u42 42),Z3319⟩,⟨(R u1 Z398 1),(R Z1205 u56 56),Z2382,Z3742⟩,⟨(R (R Z701 u74 74) u110 110),(R u92 Z1431 92),Z2594,Z3974⟩,⟨Z811,Z1656,(R u120 (R Z2907 u118 118) 120),Z4094⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R u29 Z1028 29),Z2188,Z3385⟩,⟨(R Z465 u42 42),(R u120 Z1228 120),Z2420,Z3823⟩,⟨(R u71 Z733 71),Z1540,Z2651,Z3999⟩,⟨Z869,(R (R Z1788 u3 3) u33 33),(R u121 Z2940 121),Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z903,(R u101 Z1899 101),(R u121 Z3039 121)⟩,⟨(R u71 Z322 71),(R u7 Z1132 7),Z2232,Z3501⟩,⟨Z545,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2485 u110 110),Z3930⟩,⟨Z772,Z1571,(R u101 Z2742 101),Z4028⟩⟩,⟨⟨(R u1 Z44 1),Z935,Z2011,Z3259⟩,⟨(R u71 Z362 71),(R u71 Z1174 71),(R u37 Z2291 37),Z3661⟩,⟨Z629,(R u92 Z1368 92),Z2541,Z3959⟩,⟨Z796,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2839 120),Z4069⟩⟩,⟨⟨Z158,Z973,(R u121 Z2102 121),Z3324⟩,⟨(R u65 Z424 65),Z1213,Z2389,Z3753⟩,⟨Z705,(R (R u92 Z1442 92) u124 124),(R Z2618 u179 179),Z3981⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1704 65) 101),(R u120 (R Z2911 u118 118) 120),(R Z4106 u100 100)⟩⟩,⟨⟨Z288,Z1053,(R Z2195 u171 171),Z3412⟩,⟨Z499,(R u57 (R u29 Z1242 29) 57),Z2432,Z3866⟩,⟨(R u71 Z742 71),(R (R Z1551 u93 93) u126 126),(R u60 Z2661 60),(R Z4005 u100 100)⟩,⟨Z877,Z1822,(R u121 Z2944 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z907,(R u101 Z1935 101),(R u121 Z3143 121)⟩,⟨(R u71 Z331 71),(R u7 Z1143 7),(R u60 Z2242 60),Z3525⟩,⟨Z550,(R u92 Z1316 92),(R u57 Z2493 57),Z3941⟩,⟨Z776,Z1586,(R u62 (R u54 Z2762 54) 62),Z4037⟩⟩,⟨⟨(R u65 Z67 65),Z944,(R u120 Z2051 120),Z3263⟩,⟨(R u71 Z369 71),Z1183,(R u101 Z2317 101),Z3668⟩,⟨Z652,Z1384,(R (R Z2565 u58 58) u178 178),Z3963⟩,⟨Z800,(R u92 Z1638 92),Z2858,Z4074⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z992 u28 28) u148 148),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3351⟩,⟨Z441,Z1220,Z2404,Z3769⟩,⟨(R u7 Z714 7),(R (R u92 Z1446 92) u124 124),Z2642,(R Z3987 u100 100)⟩,⟨(R u65 Z843 65),(R (R (R Z1737 u33 33) u38 38) u42 42),(R u57 Z2927 57),(R Z4113 u100 100)⟩⟩,⟨⟨Z293,(R (R Z1075 u69 69) u93 93),Z2214,Z3424⟩,⟨Z512,(R u57 Z1250 57),(R u46 Z2439 46),Z3900⟩,⟨(R u71 Z749 71),(R u29 Z1556 29),(R u120 Z2674 120),Z4010⟩,⟨Z881,(R Z1843 u164 164),(R u60 (R u57 Z3001 57) 60),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z913,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨(R u7 Z339 7),(R u7 Z1149 7),Z2256,Z3550⟩,⟨(R (R Z570 u28 28) u140 140),Z1353,(R Z2511 u33 33),Z3947⟩,⟨Z780,Z1598,Z2817,Z4042⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z952,Z2064,(R u120 Z3310 120)⟩,⟨(R u1 Z389 1),Z1194,(R u62 (R u46 Z2332 46) 62),Z3697⟩,⟨Z680,(R u92 Z1423 92),(R (R Z2589 u118 118) u122 122),Z3969⟩,⟨Z805,(R u92 Z1649 92),(R u120 Z2895 120),Z4084⟩⟩,⟨⟨(R Z189 u100 100),(R u92 Z1016 92),Z2170,Z3373⟩,⟨Z452,(R u120 Z1224 120),Z2411,Z3813⟩,⟨(R u7 Z722 7),(R (R (R (R u29 Z1472 29) u30 30) u61 61) u157 157),Z2646,Z3992⟩,⟨Z864,(R Z1761 u100 100),(R u121 Z2936 121),Z4119⟩⟩,⟨⟨(R u7 Z306 7),(R u54 Z1083 54),Z2220,Z3445⟩,⟨Z523,(R u121 Z1265 121),Z2468,Z3910⟩,⟨Z759,Z1560,(R (R Z2697 u100 100) u124 124),Z4017⟩,⟨Z889,(R u37 Z1885 37),(R u57 Z3011 57),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z899,(R u101 Z1895 101),(R u121 Z3036 121)⟩,⟨(R u71 Z319 71),(R Z1126 u118 118),(R u60 Z2229 60),Z3491⟩,⟨Z540,Z1288,(R Z2482 u110 110),Z3924⟩,⟨Z769,(R u29 Z1566 29),(R u37 Z2712 37),Z4024⟩⟩,⟨⟨(R u1 Z38 1),Z924,(R u101 (R u71 Z1997 71) 101),Z3251⟩,⟨(R u7 Z344 7),(R u71 Z1169 71),(R u46 (R u37 Z2281 37) 46),Z3644⟩,⟨Z599,(R (R Z1364 u28 28) u155 155),(R u121 Z2529 121),Z3953⟩,⟨Z791,Z1614,(R u120 Z2834 120),Z4066⟩⟩,⟨⟨Z155,Z969,(R u121 (R u106 Z2093 106) 121),Z3321⟩,⟨(R u1 Z401 1),(R Z1206 u56 56),Z2383,Z3746⟩,⟨(R Z702 u110 110),(R u92 Z1432 92),Z2613,Z3975⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2908 u118 118) 120),Z4102⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u29 Z1032 29),(R Z2191 u171 171),Z3386⟩,⟨Z493,Z1229,Z2424,Z3824⟩,⟨(R u71 Z736 71),Z1543,(R u60 Z2655 60),Z4000⟩,⟨Z873,(R (R Z1791 u3 3) u33 33),(R u121 Z2941 121),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z904,(R u101 Z1901 101),(R u121 Z3040 121)⟩,⟨(R u71 Z327 71),(R u7 Z1135 7),(R u60 Z2233 60),Z3506⟩,⟨Z546,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2487 u110 110),Z3938⟩,⟨Z773,Z1572,(R u101 Z2746 101),Z4029⟩⟩,⟨⟨(R u1 Z45 1),(R Z938 u3 3),Z2029,Z3260⟩,⟨(R u71 Z364 71),(R u71 Z1175 71),(R u37 Z2294 37),Z3663⟩,⟨Z632,(R u92 Z1369 92),(R u54 Z2548 54),Z3960⟩,⟨Z797,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2841 120),Z4071⟩⟩,⟨⟨Z159,Z976,(R u121 Z2106 121),Z3325⟩,⟨(R u65 Z430 65),(R u120 Z1215 120),Z2392,Z3754⟩,⟨(R u7 Z707 7),(R (R u92 Z1443 92) u124 124),(R Z2619 u179 179),Z3982⟩,⟨(R u1 Z823 1),Z1712,(R u57 Z2920 57),(R Z4107 u100 100)⟩⟩,⟨⟨Z289,Z1056,Z2201,Z3413⟩,⟨Z500,(R u57 Z1244 57),Z2434,Z3868⟩,⟨(R u71 Z745 71),Z1553,(R u60 Z2662 60),Z4006⟩,⟨Z878,(R Z1839 u164 164),(R (R u121 Z2945 121) u122 122),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z908,(R u101 Z1938 101),(R (R Z3155 u93 93) u126 126)⟩,⟨(R u71 Z332 71),(R u7 Z1145 7),(R u60 Z2243 60),Z3545⟩,⟨Z551,(R u92 Z1325 92),(R u57 Z2497 57),Z3942⟩,⟨Z777,Z1588,(R u62 (R u54 Z2771 54) 62),(R Z4038 u100 100)⟩⟩,⟨⟨(R u65 Z68 65),Z945,(R u120 Z2053 120),(R u120 Z3298 120)⟩,⟨(R u71 Z370 71),Z1184,(R u101 Z2320 101),Z3670⟩,⟨(R u46 Z656 46),Z1393,Z2577,Z3965⟩,⟨Z802,(R u92 Z1639 92),(R u120 Z2890 120),Z4078⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z994 u28 28) u148 148),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3352⟩,⟨Z443,(R u120 Z1221 120),Z2406,Z3773⟩,⟨(R u7 Z716 7),(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),Z2643,Z3988⟩,⟨(R u65 Z849 65),(R u106 Z1755 106),(R u57 Z2928 57),Z4116⟩⟩,⟨⟨(R Z295 u69 69),Z1076,Z2217,Z3425⟩,⟨(R Z514 u3 3),(R u57 Z1251 57),(R u46 Z2450 46),Z3902⟩,⟨(R u71 Z751 71),(R u29 Z1557 29),Z2677,Z4011⟩,⟨Z882,(R Z1844 u164 164),(R u60 (R u57 Z3002 57) 60),Z4152⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z917,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨(R u7 Z340 7),(R u71 Z1161 71),(R u106 Z2262 106),Z3613⟩,⟨(R (R Z571 u28 28) u140 140),Z1355,(R u121 Z2516 121),(R Z3948 u100 100)⟩,⟨Z782,(R Z1600 u93 93),Z2824,Z4043⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z954,(R u57 Z2076 57),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u1 Z392 1),Z1196,(R u62 (R u46 Z2339 46) 62),Z3701⟩,⟨Z681,(R u92 Z1425 92),(R Z2591 u122 122),Z3970⟩,⟨Z806,(R u92 Z1650 92),(R u120 Z2903 120),Z4088⟩⟩,⟨⟨(R Z190 u100 100),Z1019,Z2181,Z3375⟩,⟨Z454,Z1225,Z2412,Z3817⟩,⟨(R u7 Z723 7),(R (R (R u29 Z1473 29) u61 61) u157 157),Z2647,Z3993⟩,⟨Z865,Z1765,(R u121 Z2937 121),Z4120⟩⟩,⟨⟨(R u7 Z314 7),(R u54 Z1089 54),Z2221,Z3449⟩,⟨Z529,(R u121 Z1270 121),Z2470,Z3914⟩,⟨Z761,Z1562,Z2700,Z4019⟩,⟨Z892,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u57 Z3012 57),Z892⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z901,(R u101 Z1896 101),(R u121 Z3037 121)⟩,⟨(R u71 Z320 71),(R Z1128 u118 118),Z2230,Z3496⟩,⟨Z541,Z1296,(R Z2483 u110 110),Z3926⟩,⟨Z770,(R u29 Z1568 29),(R u37 Z2716 37),Z4026⟩⟩,⟨⟨(R u1 Z39 1),Z926,(R u101 (R u71 Z1999 71) 101),Z3257⟩,⟨(R Z360 u136 136),(R u71 Z1171 71),(R u46 (R u37 Z2285 37) 46),Z3645⟩,⟨(R Z621 u5 5),(R (R Z1365 u28 28) u155 155),(R u121 Z2532 121),Z3954⟩,⟨Z794,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2836 120),(R Z4067 u100 100)⟩⟩,⟨⟨Z156,Z970,(R u121 (R u106 Z2096 106) 121),Z3322⟩,⟨(R u1 Z402 1),Z1210,Z2385,Z3749⟩,⟨(R (R Z703 u74 74) u110 110),(R u92 Z1434 92),(R Z2615 u179 179),Z3979⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2909 u118 118) 120),(R Z4103 u100 100)⟩⟩,⟨⟨Z284,(R Z1046 u5 5),(R Z2193 u171 171),Z3388⟩,⟨Z496,Z1235,Z2427,Z3825⟩,⟨(R u71 Z739 71),(R (R Z1548 u93 93) u126 126),(R u60 Z2656 60),Z4002⟩,⟨Z875,(R Z1813 u100 100),(R u121 Z2942 121),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z905,(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121)⟩,⟨(R u71 Z328 71),(R u7 Z1137 7),(R u60 Z2240 60),Z3519⟩,⟨Z547,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2488,Z3939⟩,⟨Z774,Z1584,(R Z2748 u118 118),Z4033⟩⟩,⟨⟨(R u65 Z62 65),(R Z940 u3 3),(R (R Z2034 u38 38) u56 56),Z3261⟩,⟨(R u71 Z367 71),Z1177,(R u101 Z2313 101),Z3665⟩,⟨(R (R Z649 u69 69) u93 93),(R u92 Z1372 92),(R u54 Z2554 54),Z3961⟩,⟨Z798,(R u92 Z1633 92),Z2843,Z4072⟩⟩,⟨⟨Z160,Z982,(R u106 Z2145 106),Z3327⟩,⟨(R u65 Z431 65),(R u120 Z1217 120),Z2394,Z3756⟩,⟨(R u7 Z710 7),(R (R u92 Z1444 92) u124 124),(R Z2620 u179 179),Z3984⟩,⟨(R Z833 u145 145),Z1728,(R u57 Z2922 57),(R Z4108 u100 100)⟩⟩,⟨⟨Z290,(R (R Z1070 u69 69) u93 93),Z2203,Z3415⟩,⟨Z503,(R u57 Z1245 57),Z2435,Z3896⟩,⟨(R u71 Z746 71),(R u29 Z1554 29),Z2663,Z4007⟩,⟨Z879,(R Z1841 u164 164),Z2999,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z909,(R (R Z1957 u110 110) u118 118),Z3211⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1146 7),(R u106 Z2250 106),Z3546⟩,⟨Z557,(R (R Z1339 u74 74) u122 122),(R u57 Z2499 57),Z3943⟩,⟨Z778,Z1589,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4039⟩⟩,⟨⟨(R u65 Z71 65),Z947,(R u120 Z2057 120),(R u120 Z3299 120)⟩,⟨Z386,Z1187,(R u101 Z2322 101),Z3689⟩,⟨(R u46 Z659 46),(R u92 Z1421 92),Z2583,Z3967⟩,⟨Z803,(R u92 Z1643 92),(R u120 Z2891 120),(R Z4080 u100 100)⟩⟩,⟨⟨(R Z164 u3 3),(R (R Z995 u28 28) u148 148),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3353⟩,⟨Z446,Z1222,Z2408,Z3774⟩,⟨(R u7 Z719 7),(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),Z2644,Z3989⟩,⟨(R u65 Z851 65),(R u106 Z1756 106),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4117⟩⟩,⟨⟨(R Z296 u69 69),Z1077,Z2218,Z3427⟩,⟨(R Z515 u3 3),(R u57 (R u29 Z1253 29) 57),(R (R Z2460 u64 64) u176 176),Z3904⟩,⟨Z754,Z1558,(R u120 Z2680 120),Z4012⟩,⟨Z884,(R u37 Z1879 37),(R u60 (R u57 Z3003 57) 60),Z4153⟩⟩⟩,⟨⟨⟨Z35,Z919,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨(R u7 Z341 7),(R u71 Z1163 71),(R (R Z2274 u100 100) u124 124),Z3632⟩,⟨(R (R Z572 u28 28) u140 140),Z1358,(R u121 Z2519 121),Z3949⟩,⟨Z785,(R Z1603 u93 93),(R Z2829 u56 56),Z4044⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z958,(R u57 Z2080 57),Z3317⟩,⟨(R u1 Z395 1),Z1199,(R u62 (R u46 Z2345 46) 62),Z3703⟩,⟨Z686,(R u92 Z1426 92),(R (R Z2592 u118 118) u122 122),Z3972⟩,⟨Z808,(R u92 Z1651 92),(R u120 Z2904 120),Z4090⟩⟩,⟨⟨(R Z191 u100 100),Z1023,Z2183,Z3382⟩,⟨Z457,(R u120 Z1226 120),Z2414,Z3820⟩,⟨(R u7 Z725 7),Z1537,(R u60 Z2649 60),Z3994⟩,⟨Z866,Z1773,(R u121 Z2938 121),Z4121⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1097 u30 30) u150 150),Z2222,Z3469⟩,⟨Z531,(R u121 Z1271 121),Z2478,(R Z3916 u100 100)⟩,⟨Z764,Z1563,(R u54 (R u37 Z2703 37) 54),Z4021⟩,⟨Z894,(R u101 Z1889 101),(R u57 Z3013 57),Z894⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z902,(R u101 Z1898 101),(R u121 Z3038 121)⟩,⟨(R u71 Z321 71),Z1129,(R u60 Z2231 60),Z3500⟩,⟨Z544,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2484 u110 110),Z3928⟩,⟨Z771,(R u29 Z1569 29),(R u101 Z2740 101),Z4027⟩⟩,⟨⟨(R u1 Z43 1),Z932,(R u101 (R u71 Z2000 71) 101),Z3258⟩,⟨(R u71 Z361 71),(R u71 Z1172 71),(R u37 Z2287 37),Z3651⟩,⟨Z626,(R (R Z1366 u28 28) u155 155),Z2537,Z3955⟩,⟨Z795,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2837 120),Z4068⟩⟩,⟨⟨Z157,Z971,(R u121 (R u106 Z2100 106) 121),Z3323⟩,⟨(R u1 Z405 1),(R u120 Z1212 120),Z2388,Z3752⟩,⟨(R (R Z704 u74 74) u110 110),(R u92 Z1437 92),(R Z2616 u179 179),Z3980⟩,⟨(R u1 Z819 1),(R u101 (R u65 Z1703 65) 101),(R u120 Z2910 120),(R Z4104 u100 100)⟩⟩,⟨⟨Z287,Z1050,(R Z2194 u171 171),Z3390⟩,⟨Z497,(R u57 Z1239 57),Z2430,Z3854⟩,⟨(R u71 Z740 71),(R (R Z1550 u93 93) u126 126),Z2657,Z4004⟩,⟨Z876,(R Z1814 u100 100),(R u121 Z2943 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z906,(R u101 Z1932 101),(R u121 Z3142 121)⟩,⟨(R u71 Z330 71),(R u7 Z1139 7),Z2241,Z3524⟩,⟨Z548,(R u92 Z1315 92),(R u57 Z2490 57),Z3940⟩,⟨Z775,Z1585,(R u62 (R u54 Z2758 54) 62),Z4035⟩⟩,⟨⟨(R u65 Z65 65),(R Z943 u3 3),(R (R Z2035 u38 38) u56 56),Z3262⟩,⟨(R u71 Z368 71),Z1182,(R u101 Z2316 101),Z3666⟩,⟨(R (R Z651 u69 69) u93 93),(R u92 Z1373 92),(R u54 Z2560 54),Z3962⟩,⟨Z799,(R u92 Z1637 92),Z2850,Z4073⟩⟩,⟨⟨Z161,(R (R Z991 u28 28) u148 148),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3328⟩,⟨(R Z436 u74 74),Z1219,Z2401,Z3757⟩,⟨(R u7 Z713 7),(R (R u92 Z1445 92) u124 124),Z2641,Z3986⟩,⟨(R u65 Z840 65),(R (R (R Z1734 u33 33) u38 38) u42 42),(R u57 Z2926 57),(R Z4109 u100 100)⟩⟩,⟨⟨Z291,(R (R Z1073 u69 69) u93 93),Z2205,Z3417⟩,⟨Z509,(R u57 (R u29 Z1248 29) 57),(R u46 Z2437 46),Z3898⟩,⟨(R u71 Z748 71),(R u29 Z1555 29),(R u60 Z2667 60),Z4009⟩,⟨Z880,(R Z1842 u164 164),(R u60 (R u57 Z3000 57) 60),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z910,Z1958,Z3231⟩,⟨Z334,(R u7 Z1148 7),(R u106 Z2253 106),Z3547⟩,⟨(R (R Z569 u28 28) u140 140),Z1341,(R u57 Z2503 57),Z3945⟩,⟨Z779,Z1597,Z2806,Z4040⟩⟩,⟨⟨(R Z87 u74 74),Z950,(R Z2059 u100 100),Z3300⟩,⟨Z387,Z1193,(R Z2325 u110 110),Z3690⟩,⟨(R u46 Z665 46),(R u92 Z1422 92),(R (R Z2588 u118 118) u122 122),(R Z3968 u100 100)⟩,⟨Z804,Z1647,(R u120 Z2892 120),Z4083⟩⟩,⟨⟨Z181,(R (R Z996 u28 28) u148 148),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3372⟩,⟨Z451,(R u120 Z1223 120),Z2409,Z3810⟩,⟨(R u7 Z720 7),(R (R (R (R u29 Z1471 29) u30 30) u61 61) u157 157),Z2645,Z3991⟩,⟨Z859,(R u106 Z1758 106),(R u121 Z2935 121),Z4118⟩⟩,⟨⟨(R u7 Z304 7),(R u54 Z1080 54),Z2219,Z3443⟩,⟨(R Z519 u3 3),(R u57 (R u29 Z1254 29) 57),Z2466,Z3906⟩,⟨Z758,Z1559,(R u120 Z2686 120),Z4016⟩,⟨Z887,(R u37 Z1880 37),(R u57 Z3010 57),Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z921,(R u37 (R u7 Z1974 7) 37),(R (R Z3237 u61 61) u191 191)⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),Z2276,Z3635⟩,⟨(R u92 Z591 92),(R (R Z1362 u28 28) u155 155),(R u121 Z2523 121),Z3950⟩,⟨Z787,(R Z1605 u93 93),(R Z2830 u56 56),Z4045⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z961,(R u57 Z2083 57),Z3318⟩,⟨(R u1 Z396 1),(R Z1204 u56 56),(R u46 (R (R Z2351 u38 38) u42 42) 46),Z3706⟩,⟨(R (R Z700 u74 74) u110 110),(R u92 Z1428 92),(R (R Z2593 u118 118) u122 122),Z3973⟩,⟨Z809,Z1652,(R u120 (R Z2906 u118 118) 120),Z4092⟩⟩,⟨⟨(R Z192 u100 100),(R u29 Z1025 29),Z2185,Z3384⟩,⟨(R Z462 u42 42),(R u120 Z1227 120),Z2418,Z3821⟩,⟨(R Z728 u143 143),Z1538,Z2650,Z3998⟩,⟨Z868,(R (R Z1787 u3 3) u33 33),(R u121 Z2939 121),Z4122⟩⟩,⟨⟨(R u7 Z316 7),(R Z1124 u118 118),Z2223,Z3471⟩,⟨Z535,(R u121 Z1276 121),Z2479,Z3919⟩,⟨Z765,(R u29 Z1564 29),(R u54 (R u37 Z2706 37) 54),(R Z4022 u100 100)⟩,⟨Z895,(R u101 Z1891 101),(R u57 Z3014 57),Z895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
