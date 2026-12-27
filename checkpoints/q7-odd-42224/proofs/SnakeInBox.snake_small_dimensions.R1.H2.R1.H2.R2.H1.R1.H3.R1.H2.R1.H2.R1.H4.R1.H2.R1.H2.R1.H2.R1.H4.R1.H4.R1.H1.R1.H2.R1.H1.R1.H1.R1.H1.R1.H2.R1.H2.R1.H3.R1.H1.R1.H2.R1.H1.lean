import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362001475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 136354006220952) (lf 3244303)) (node (lf 1140957193) (lf 11363464596172608782372) (lf 6913024035) (lf 3293515)) (node (lf 972865490711134344) (lf 106115691405487) (lf 139104127639725) (lf 3473791)) (node (lf 123708011454609) (lf 1679437) (lf 8389615707) (lf 138548935098396))) (node (node (node (lf 11074084997) (lf 1835215) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907596) (lf 1810525) (lf 3326235)) (node (lf 10134659219) (lf 93696104730989123407855654) (lf 130307766132901) (lf 3277149)) (node (lf 1286173) (lf 9371810785588483047582) (lf 69826438291503) (lf 1572999)) (node (lf 6778298403) (lf 8707854109071898083468) (lf 2072701) (lf 100067638165556))) (node (node (node (lf 1677795333) (lf 139652339056726) (lf 1677795333) (lf 1677795333)) (lf 16040583343) (lf 1135030266232520908) (lf 3522861)) (node (lf 810731505810817156) (lf 94905178124557991190806554) (lf 1071984270166999206) (lf 3457383)) (node (lf 2080595991) (lf 1613893) (lf 1657395038999150640) (lf 16912539772)) (node (lf 810742502000967812) (lf 712787) (lf 70927023726687) (lf 13087719478))) (node (node (lf 112711552966797) (lf 3557187619) (lf 9371950412022486253726) (lf 3473723)) (node (lf 118209782161559) (lf 68723570860061) (lf 1941613) (lf 3539315)) (node (lf 8191210140627843104918) (lf 180325276237832) (lf 1859795) (lf 16644243480)) (node (lf 1333096279248781348) (lf 12618104422856248672326) (lf 3195139) (lf 125356808634426)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 59926403964965) (lf 6376087579) (lf 3522835)) (node (lf 5436088337) (lf 1387141674337476644) (lf 15369789603) (lf 3391829)) (node (lf 32437539397651) (lf 106115691372703) (lf 139104127393965) (lf 10201653272)) (node (lf 87650737709102135901454371) (lf 7315628109) (lf 8523833403) (lf 102266124582956))) (node (node (node (lf 13221666949) (lf 15436734566) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 8389369933) (lf 3359011)) (node (lf 12013723795) (lf 105015642841255) (lf 1044961022799544484) (lf 3342687)) (node (lf 121506840682651) (lf 12953567392) (lf 1076488969238724782) (lf 1695879)) (node (lf 3557072901) (lf 778319) (lf 14020102025499227553884) (lf 13087703092))) (node (node (node (lf 204809) (lf 16913268860) (lf 204809) (lf 204809)) (lf 3288719405) (lf 69825364451415) (lf 3424565)) (node (lf 30238247673875) (lf 138001260044443) (lf 15638249700) (lf 3391851)) (node (lf 6375596055) (lf 6778626117) (lf 974931) (lf 98966247473176)) (node (lf 6912532515) (lf 5839151123) (lf 115457138711704186634616894) (lf 125356540198966))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 123709890961569) (lf 3211591)) (node (lf 7895918115861830975622) (lf 68723570745373) (lf 68726792478821) (lf 3219847)) (node (lf 1297054836638056464) (lf 876623) (lf 8523800679) (lf 98966515908636)) (node (lf 1333096279248764936) (lf 119311441748119) (lf 3326211) (lf 139650460008506)))) (node (node (node (node (lf 1597587) (lf 2031683) (lf 1597587) (lf 1597587)) (lf 97318390292621) (lf 16846135515) (lf 3375385)) (node (lf 11879456905) (lf 99517749035156) (lf 1876069) (lf 3539285)) (node (lf 102815008792731) (lf 105015911309487) (lf 1135037413527748780) (lf 11543830572)) (node (lf 15235063971) (lf 15906513101) (lf 16980599019) (lf 13892943916))) (node (node (node (lf 188423) (lf 16913129596) (lf 188423) (lf 188423)) (lf 11879702695) (lf 12839492372788972978204) (lf 3424553)) (node (lf 99516071190675) (lf 104465886920854) (lf 13208400242012121219110) (lf 3391845)) (node (lf 8117288054694580748428) (lf 565315) (lf 8657952849) (lf 1835143)) (node (lf 55528894341157) (lf 1827023) (lf 14020102025498287898684) (lf 125356405981236))) (node (node (node (lf 24740957888517) (lf 138553766936676) (lf 24740957888517) (lf 24740957888517)) (lf 3288702993) (lf 123710025195735) (lf 3359031)) (node (lf 47832447000599) (lf 1126004372998013082) (lf 7181459499) (lf 3408241)) (node (lf 12819112095) (lf 6912925767) (lf 1007667) (lf 10201096216)) (node (lf 56628540137507) (lf 981902380672499858) (lf 140204578824415) (lf 139650191573046))) (node (node (lf 1695889) (lf 12148170915) (lf 1013431976714698912) (lf 3408201)) (node (lf 1261038684137005078) (lf 69823216705591) (lf 7315693613) (lf 3441021)) (node (lf 123708011454623) (lf 1794253) (lf 7986798647) (lf 10469531676)) (node (lf 58827831877675) (lf 972895731106496662) (lf 3482023) (lf 14362869846)))) (node (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (lf 130304007577765) (lf 14967070875) (lf 3490073)) (node (lf 7674638256168252833928) (lf 31339772698647) (lf 1603336999258325028) (lf 3473751)) (node (lf 120409073868947) (lf 140200551866527) (lf 7449960495) (lf 12214919222)) (node (lf 8338730055520019054755) (lf 13758931085) (lf 17114816731) (lf 126455380754476))) (node (node (node (lf 1237127) (lf 125358687682646) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 139103322218701) (lf 3309867)) (node (lf 99516071190661) (lf 3825655833) (lf 131407277777063) (lf 3539301)) (node (lf 1302559) (lf 1614019) (lf 8657707057) (lf 15436144742)) (node (lf 99517413499013) (lf 663569) (lf 16980590812) (lf 139650057355316))) (node (node (node (lf 95118293082253) (lf 139653412798566) (lf 95118293082253) (lf 95118293082253)) (lf 97318457409680) (lf 140202833862815) (lf 3506487)) (node (lf 84023517546408279781031942) (lf 33539064504349) (lf 15906726059) (lf 3539313)) (node (lf 14966579355) (lf 4765294601) (lf 13651140118577370775602) (lf 117657945423896)) (node (lf 127005875364007) (lf 186923151409220) (lf 140204511707326) (lf 12482895930))) (node (node (lf 1695903) (lf 12282388627) (lf 6913040483) (lf 3539273)) (node (lf 119307280507029) (lf 69823216672799) (lf 68726792429613) (lf 3359103)) (node (lf 123708011454621) (lf 1794243) (lf 2040024) (lf 15033663516)) (node (lf 102816082665643) (lf 123709622509721) (lf 3178765) (lf 2031808))))) (node (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 1053944579064422562) (lf 136354476007576) (lf 3260687)) (node (lf 5435957261) (lf 1387141674337476658) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 972865490711117960) (lf 106115691405471) (lf 139104127590605) (lf 3506559)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 8389615675) (lf 139648446742556))) (node (node (node (lf 11074117765) (lf 15301640271) (lf 11074117765) (lf 11074117765)) (lf 1062944631225090188) (lf 8389369947) (lf 3522845)) (node (lf 10403094675) (lf 93696104730989123407855638) (lf 128108474179749) (lf 3211615)) (node (lf 10478164998020239958042) (lf 9371806279240076607646) (lf 140203773485287) (lf 1597575)) (node (lf 3557138469) (lf 1695823) (lf 68727731888189) (lf 102266661453876))) (node (node (node (lf 73733) (lf 15302656100) (lf 73733) (lf 73733)) (lf 8781505959783715651750) (lf 1008927827197264028) (lf 3522863)) (node (lf 810733705035423876) (lf 105015911211163) (lf 1044962122311188646) (lf 3506535)) (node (lf 4228112411) (lf 630853) (lf 1657395038864932912) (lf 17046757502)) (node (lf 1026915284114751620) (lf 745555) (lf 69826438225983) (lf 13893025846))) (node (node (lf 647185) (lf 3557187603) (lf 123710025212121) (lf 3277119)) (node (lf 100615985488019) (lf 33538661785629) (lf 7315742821) (lf 3252619)) (node (lf 1318945) (lf 180325276221448) (lf 1859763) (lf 138548666662936)) (node (lf 1333091880531165192) (lf 12618104422856248672278) (lf 3227907) (lf 126456320278586)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 104576584825608357357961242) (lf 3211543)) (node (lf 10805715085) (lf 99517816152213) (lf 15772475619) (lf 3424597)) (node (lf 50031738724379) (lf 140200686117047) (lf 1135037413930598572) (lf 10469212167)) (node (lf 11208532131) (lf 100344827939109294114897932) (lf 8255266875) (lf 12886310956))) (node (node (node (lf 13221798021) (lf 2031695) (lf 13221798021) (lf 13221798021)) (lf 3154468903) (lf 6241755165) (lf 3211559)) (node (lf 14161207443) (lf 104465887019174) (lf 1062975421309026468) (lf 3514795)) (node (lf 86322065875085) (lf 106115624206496) (lf 1144045712696787118) (lf 14362001415)) (node (lf 6778429477) (lf 909391) (lf 14020102025499227553852) (lf 13893009460))) (node (node (node (lf 79174032212100) (lf 17047486590) (lf 79174032212100) (lf 79174032212100)) (lf 401455) (lf 69825364418591) (lf 3473717)) (node (lf 47830433718291) (lf 855786745484361882) (lf 16644907238) (lf 3441003)) (node (lf 6375858207) (lf 6778560517) (lf 974899) (lf 100065759117336)) (node (lf 3691372583) (lf 14698602707) (lf 115457138711704186097745982) (lf 126456051843126))) (node (node (lf 1187975) (lf 3959840787) (lf 1013431976714764496) (lf 3227975)) (node (lf 7896026205551422750854) (lf 1564735) (lf 59930565189677) (lf 3375485)) (node (lf 106113677910173) (lf 876635) (lf 8523800663) (lf 100066027552796)) (node (lf 1400875) (lf 122610110881943) (lf 3350935) (lf 1572931)))) (node (node (node (node (lf 1597603) (lf 2031811) (lf 1597603) (lf 1597603)) (lf 130304007577771) (lf 14832853147) (lf 3408153)) (node (lf 14026940553) (lf 99517749035156) (lf 59930162274341) (lf 3359063)) (node (lf 102814874558611) (lf 105015911309471) (lf 1957999) (lf 12080021511)) (node (lf 11476983971) (lf 14027432077) (lf 16980599003) (lf 117659287601196))) (node (node (node (lf 319495) (lf 17046683727) (lf 319495) (lf 319495)) (lf 12819243183) (lf 139103322218715) (lf 3457321)) (node (lf 99516339626131) (lf 855784546461073558) (lf 13208400238163494748198) (lf 3424613)) (node (lf 990879889489084564) (lf 581699) (lf 8657936465) (lf 15301640199)) (node (lf 99517413499043) (lf 1958095) (lf 139105067180253) (lf 126455917625396))) (node (node (node (lf 42334217805837) (lf 139653278580836) (lf 42334217805837) (lf 42334217805837)) (lf 401425) (lf 140202833862875) (lf 3408183)) (node (lf 30238650327059) (lf 1126002723126591642) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 811091) (lf 13087473688)) (node (lf 56628540203047) (lf 186923151409220) (lf 140204578824383) (lf 12886425658))) (node (node (lf 1302663) (lf 12148170899) (lf 1013431976446263456) (lf 3424585)) (node (lf 1261038683667218440) (lf 69823216705583) (lf 8389501005) (lf 3473789)) (node (lf 106113677893785) (lf 1925325) (lf 7986667575) (lf 13087506460)) (node (lf 32438747488291) (lf 999917878962077846) (lf 3490053) (lf 1835200)))) (node (node (node (node (lf 4630618117) (lf 14362001487) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 14698569883) (lf 3522841)) (node (lf 1204243) (lf 34638307581975) (lf 1603340847750348836) (lf 3490135)) (node (lf 981871590655615122) (lf 140200551833775) (lf 8523735143) (lf 12482723847)) (node (lf 1351717) (lf 15906611405) (lf 17114816699) (lf 16644407340))) (node (node (node (lf 1368199) (lf 126458199326806) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 123709890863261) (lf 3375405)) (node (lf 99516339626117) (lf 3825639449) (lf 128108608413863) (lf 3359079)) (node (lf 2214846487) (lf 1630403) (lf 1657395038999380048) (lf 2031623)) (node (lf 125906229502117) (lf 123709085556881) (lf 139105000063196) (lf 102266795671606))) (node (node (node (lf 112710479126669) (lf 16913465468) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 140202699579551) (lf 3522871)) (node (lf 100615582834835) (lf 68723570860085) (lf 16846282987) (lf 3359091)) (node (lf 12819095703) (lf 5436399625) (lf 2056419) (lf 15033630744)) (node (lf 819750800901554310) (lf 22817767492) (lf 140204511576254) (lf 13893058618))) (node (node (lf 1695919) (lf 12550824099) (lf 7181475939) (lf 3195211)) (node (lf 119307817394327) (lf 11732412989545260630046) (lf 59930162339885) (lf 3383707)) (node (lf 106113677861009) (lf 1925315) (lf 2056315) (lf 125354795368476)) (node (lf 102815948431523) (lf 136903762043033) (lf 3244301) (lf 16913006716))))) (node (node (node (node (node (lf 1204357) (lf 1835075) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 1794139) (lf 3326223)) (node (lf 2214731785) (lf 1387139475112869924) (lf 15504023779) (lf 3440973)) (node (lf 1269787) (lf 140200686117051) (lf 139104127590573) (lf 3539327)) (node (lf 2617548835) (lf 6241755205) (lf 8523833451) (lf 98967589650476))) (node (node (node (lf 13221601413) (lf 15302516836) (lf 13221601413) (lf 13221601413)) (lf 1062946280693858444) (lf 6241869853) (lf 3178785)) (node (lf 14161191059) (lf 93696104703966975552176150) (lf 1062977070778040516) (lf 3277151)) (node (lf 88521223397525) (lf 106115624206496) (lf 140203773452463) (lf 1695751)) (node (lf 3020201989) (lf 663631) (lf 70926889361469) (lf 12886376500))) (node (node (node (lf 1677860873) (lf 15436873830) (lf 1677860873) (lf 1677860873)) (lf 1450033) (lf 1135028616763637916) (lf 3375413)) (node (lf 1237015) (lf 138001528610971) (lf 1071983720075411622) (lf 3539303)) (node (lf 6375596059) (lf 827461) (lf 1007735) (lf 85772107743256)) (node (lf 1368103) (lf 679955) (lf 115457138711704186634747998) (lf 117659958689846))) (node (node (lf 647199) (lf 3959873587) (lf 123710025212065) (lf 3350935)) (node (lf 118209782210711) (lf 68723570810925) (lf 8389501035) (lf 3449251)) (node (lf 18144022470681) (lf 647245) (lf 1728691) (lf 139648178307096)) (node (lf 1333096278577676296) (lf 12618104419007622332438) (lf 3252619) (lf 16644522042)))) (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 90673421238059478307602444) (lf 14967087323) (lf 3277079)) (node (lf 11879456909) (lf 12148162724) (lf 15504007331) (lf 3473749)) (node (lf 50031738707987) (lf 140200686117039) (lf 1067481769849749676) (lf 10470088732)) (node (lf 11476967587) (lf 14027432133) (lf 8255135803) (lf 11543273516))) (node (node (node (lf 1105927) (lf 2031823) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 8389369885) (lf 3375401)) (node (lf 14161240211) (lf 104465887019158) (lf 1892455) (lf 3342691)) (node (lf 121506572230805) (lf 106115624206496) (lf 8657952877) (lf 14362402902)) (node (lf 6778298373) (lf 1712335) (lf 14020102025499227422780) (lf 117659824472116))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 3288702993) (lf 12913148743045081579550) (lf 3506485)) (node (lf 30238650343447) (lf 1126004372998078634) (lf 16644907236) (lf 3285391)) (node (lf 10805829787) (lf 112163408068740) (lf 1007715) (lf 102264782405656)) (node (lf 6912598055) (lf 14430134419) (lf 115457138711701987074490430) (lf 16644489270))) (node (node (lf 1302673) (lf 12282405043) (lf 8302034753247350751392) (lf 3342663)) (node (lf 1253401) (lf 34638576148527) (lf 8389501029) (lf 3391869)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 8523800631) (lf 102265050841116)) (node (lf 32438747504683) (lf 999917878962176198) (lf 3391749) (lf 1597632)))) (node (node (node (node (lf 873787397950718084) (lf 16912449603) (lf 873787397950718084) (lf 873787397950718084)) (lf 130303739125925) (lf 14967070931) (lf 3424537)) (node (lf 11879587985) (lf 12148048020) (lf 1603340847750594628) (lf 3408215)) (node (lf 120409073885339) (lf 140200551866551) (lf 7449960551) (lf 12080701492)) (node (lf 12013854883) (lf 14832738501) (lf 16980598971) (lf 15033794604))) (node (node (node (lf 581639) (lf 17047347326) (lf 581639) (lf 581639)) (lf 16040468655) (lf 123709890977949) (lf 3506473)) (node (lf 86321931657349) (lf 3825655861) (lf 13208400242012120989734) (lf 3457381)) (node (lf 990879889489084556) (lf 680003) (lf 8657936433) (lf 15301927012)) (node (lf 125905692565667) (lf 1712209) (lf 139105000063196) (lf 16644472884))) (node (node (node (lf 9887797112474236461060) (lf 16644882534) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751783085) (lf 140202833862871) (lf 3424567)) (node (lf 47832446984211) (lf 9224227823600260169882) (lf 16040960235) (lf 3457393)) (node (lf 10671579287) (lf 963883583311200390) (lf 811059) (lf 10201194520)) (node (lf 88859811120685952352403462) (lf 22817767506) (lf 140204578693311) (lf 12482797626))) (node (node (lf 1433735) (lf 12550856883) (lf 1013430876934635680) (lf 3457353)) (node (lf 10330428900450345598984) (lf 69823216705567) (lf 8389500973) (lf 3506557)) (node (lf 123705863938201) (lf 1794255) (lf 16712007896) (lf 13892812828)) (node (lf 58827831861283) (lf 999917328870719638) (lf 3514795) (lf 15302393956)))) (node (node (node (node (lf 9592613182895642705925) (lf 14362992726) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 792728653582860428) (lf 16846119067) (lf 3162395)) (node (lf 1812127763) (lf 65424633159703) (lf 130307766132963) (lf 3539287)) (node (lf 981886983818403986) (lf 140200551833759) (lf 7449927727) (lf 12483354682)) (node (lf 3020202019) (lf 14832738445) (lf 16846250171) (lf 138550008840236))) (node (node (node (lf 1630343) (lf 16644751446) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 139103322218653) (lf 3440941)) (node (lf 702645114753925252) (lf 94905178124558541550665770) (lf 131407143297191) (lf 3408231)) (node (lf 4228128799) (lf 1728707) (lf 1657395038999380016) (lf 2031751)) (node (lf 125905692565637) (lf 114912791199888) (lf 16980476124) (lf 12886392886))) (node (node (node (lf 95118293049477) (lf 17047683198) (lf 95118293049477) (lf 95118293049477)) (lf 3691421747) (lf 8265145767599913156766) (lf 3359035)) (node (lf 100615985504407) (lf 33539064438813) (lf 16040943787) (lf 3391859)) (node (lf 14966579351) (lf 180325276237892) (lf 2056403) (lf 125354526933016)) (node (lf 1035923583015338118) (lf 1761367) (lf 140203706269886) (lf 117660227125306))) (node (node (lf 927837191354318982) (lf 12550824083) (lf 6778806307) (lf 3244363)) (node (lf 720660063086346376) (lf 11732696719070832476190) (lf 139104127639781) (lf 3408255)) (node (lf 123705863905425) (lf 1925339) (lf 8523849851) (lf 126454307012636)) (node (lf 129205167038635) (lf 136904298930329) (lf 3162383) (lf 17047224446))))) (node (node (node (node (node (lf 1335429) (lf 1835203) (lf 1335429) (lf 1335429)) (lf 59926672416811) (lf 6376104027) (lf 3490067)) (node (lf 3288604689) (lf 1387141674136125476) (lf 15772459235) (lf 3375445)) (node (lf 32437673631771) (lf 106115691372719) (lf 130307497500845) (lf 10200743943)) (node (lf 2886000675) (lf 5167947789) (lf 8523833435) (lf 100067101294636))) (node (node (node (lf 11074183301) (lf 15435874383) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 68725718605853) (lf 3326241)) (node (lf 10403111059) (lf 93696104730989123407757334) (lf 1062977070778040484) (lf 3318163)) (node (lf 88521223397517) (lf 12953567408) (lf 1144045712696983758) (lf 1105999)) (node (lf 6778363941) (lf 647239) (lf 68726792364093) (lf 12080144436))) (node (node (node (lf 139273) (lf 2031840) (lf 139273) (lf 139273)) (lf 3288719405) (lf 1826911) (lf 3391797)) (node (lf 17044108140563) (lf 102816351084699) (lf 136904835916005) (lf 3359083)) (node (lf 4228112407) (lf 565253) (lf 974947) (lf 94568200896536)) (node (lf 3691307043) (lf 6107619411) (lf 115457138711704186634747966) (lf 15033876534))) (node (node (lf 647215) (lf 3691405331) (lf 123710025179297) (lf 3547567)) (node (lf 6715326495144419672198) (lf 68723570810909) (lf 7315742765) (lf 3187075)) (node (lf 18143888220177) (lf 745551) (lf 137454121795762) (lf 94568469331996)) (node (lf 1333096279248781320) (lf 12618104422856248573974) (lf 3285391) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 97318390292645) (lf 14832853203) (lf 3326231)) (node (lf 14026940557) (lf 12148162708) (lf 15772442787) (lf 3490133)) (node (lf 10404368998033204142098) (lf 140200686117023) (lf 1135037413930401964) (lf 11543085063)) (node (lf 12013838499) (lf 14832771277) (lf 17114833147) (lf 13087637548))) (node (node (node (lf 73735) (lf 16912449615) (lf 73735) (lf 73735)) (lf 91277957943850287122169894) (lf 68725718491165) (lf 3408169)) (node (lf 86321931657363) (lf 100617260679318) (lf 13208400242012121219142) (lf 3375461)) (node (lf 720662262378037388) (lf 12953452704) (lf 7449976913) (lf 1835015)) (node (lf 29140078338053) (lf 1695943) (lf 14020088513050138345532) (lf 15033860148))) (node (node (node (lf 24740957921293) (lf 16644866148) (lf 24740957921293) (lf 24740957921293)) (lf 401453) (lf 12913288357382577569822) (lf 3522869)) (node (lf 47830836387863) (lf 1126004372998078618) (lf 7315742763) (lf 3375473)) (node (lf 10805829783) (lf 1630279) (lf 1007699) (lf 12886147096)) (node (lf 6912663591) (lf 14698569875) (lf 115457101795695841518534718) (lf 138550679928886))) (node (node (lf 1433745) (lf 12550840499) (lf 1013431976714764448) (lf 3375433)) (node (lf 1261025489527685128) (lf 34638576148511) (lf 7315693645) (lf 3416479)) (node (lf 123705863954585) (lf 1695949) (lf 7986798679) (lf 12886179868)) (node (lf 32438613270563) (lf 999917878962176150) (lf 3449251) (lf 1695936)))) (node (node (node (node (lf 1089541) (lf 16913031292) (lf 1089541) (lf 1089541)) (lf 130303739125901) (lf 16846151899) (lf 3473689)) (node (lf 14027202705) (lf 1499191) (lf 1603340847750594596) (lf 3424599)) (node (lf 102815008776339) (lf 140200551866543) (lf 8523735147) (lf 12214255623)) (node (lf 15235080355) (lf 15906480325) (lf 17114816747) (lf 125355869110316))) (node (node (node (lf 1122439) (lf 15034138710) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 139103053766813) (lf 3522857)) (node (lf 99516339658901) (lf 31339772813337) (lf 131407277777095) (lf 3506533)) (node (lf 990879889489035404) (lf 811075) (lf 7315529777) (lf 15435874311)) (node (lf 125906229436579) (lf 663629) (lf 16980590828) (lf 138550545711156))) (node (node (node (lf 95117487743109) (lf 138553901154406) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 123710025162911) (lf 3473719)) (node (lf 47832447049751) (lf 33539064504365) (lf 15906726115) (lf 3482023)) (node (lf 12819095707) (lf 1035941177349128326) (lf 679987) (lf 13892780056)) (node (lf 127005875298467) (lf 22817685572) (lf 140204511707358) (lf 13087752250))) (node (node (lf 1433759) (lf 12282388643) (lf 1859683) (lf 3490121)) (node (lf 1261038684137005064) (lf 69823216672815) (lf 68726792429645) (lf 3539325)) (node (lf 106113677893777) (lf 1925327) (lf 2040040) (lf 117658213859356)) (node (lf 10994736874783114616866) (lf 136904298930391) (lf 3547567) (lf 15436611686)))) (node (node (node (node (lf 10000343173) (lf 1835087) (lf 10000343173) (lf 10000343173)) (lf 1062946280693907620) (lf 9224371956933029675162) (lf 3244315)) (node (lf 10109185075051814371347) (lf 93694038668630720082395158) (lf 128108474425509) (lf 3359067)) (node (lf 981886983952621714) (lf 9371810785588751483038) (lf 8523735087) (lf 1572871)) (node (lf 3557072931) (lf 15906480269) (lf 16846119099) (lf 139649520484396))) (node (node (node (lf 1677795333) (lf 138552827412566) (lf 1677795333) (lf 1677795333)) (lf 16040452263) (lf 139103053652125) (lf 3457325)) (node (lf 810733705035423890) (lf 94905178124558541550665754) (lf 1071984270166999238) (lf 3424615)) (node (lf 6375612447) (lf 1859779) (lf 1657385143260282928) (lf 16912449543)) (node (lf 125906229436549) (lf 1728595) (lf 2089087) (lf 12214362166))) (node (node (node (lf 112710479093893) (lf 139654889193596) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 9371954918371161129118) (lf 3391803)) (node (lf 118208171548823) (lf 68723570860077) (lf 9224444023324234498218) (lf 3506547)) (node (lf 14966841503) (lf 180324605132808) (lf 2056371) (lf 126454038577176)) (node (lf 2617548809) (lf 52232641372183) (lf 8658083965) (lf 15033909306))) (node (node (lf 1187857) (lf 1482805) (lf 7181492323) (lf 3260747)) (node (lf 972865490711134356) (lf 106115691405495) (lf 130307900350637) (lf 3441023)) (node (lf 123708011454617) (lf 1053962173398220994) (lf 8389615723) (lf 16644276252)) (node (lf 129205167022243) (lf 123159866687640) (lf 3211535) (lf 1695939))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcaa222c1210889274e14289d18c6607824e7c3c107a9103e207840d07d9273606283e29397031415849c986120c1c03e49c784ba225218ec31b063a01f237ac547092d1a3e34786f50b6127162a483d493870f041f249c1890a12fa4dfc54b0a9226c2324c6490505249638e807c8c93192449285ac937b137410049bb84be0b6c14349b9819203ca4dbc35d07c21a4c33749b587ee0fba4d9c6bb0c5926c614189af913a0f52341c68306d926b61378292928b11e44a28965092d26ae07b8647050526a612e82a4934f0b6c47949a58ac2131230dc5510aaa16bc30d849693470f041a283d711d212524d0c347133a12cc25781d1133f1454436499d88fe1204436499b8a9e0f524ccc0cd019221ea4cbc1ab132b0974142499385b622224c8c1c5055d25361a2894c931f0a144c6c55707a92396144863391ca18ca4c5c5af1313245c1ea498787ee15e24c2c5ab130722f42a1498181a215cc151497f84ae095403e48f18c36125235ac5a90c3723c435a46158dca18522fbc5f70c3517fe2ff806892fb0d444bdc479095d25e6175832c92ef028c08f497584b20caa0acc159023d17c62f8863292e7062c46148818abe003c0508881055e08f4156497187220e3c2de490585d60ca246dc55f051918c63728630915f06ec14948a9873212aa430c58f10ba163c482885310c2206441a87430b26157c2ae8577098e0d5c2bc87fd11520a3414788db07fe22bc0dd80a107ea117c036807702be096419348db8abe236a482c58f120a217233ec67d06d9228e31986d70c2d1a26451868892df126c4b2c6b10c5d253623c8494920b21842c78819106a157c2bc828d033624144a6884a920b0d14270849b0d6a17c4346896490c3163c3dc8861120a0aec3b249058b1e217448283fd109524162c7857910b921be07083f090c3163c3dc8819106a241443784e10a06142443088530f3e192c0d885f10d6a25b61a2849a92a7029c4a9496b88f213c424b49698932259e2a983d692cb212c1fb884112c70d1446e486f8b1e20d440c8591109621bc2de496187f615e24afc34107b5257602480f692b70ff42bc48618b2a163c3f4825f103220d448285910a061424430885311261e7a4acc05b0269255e122832490c320d440c82d905ae1e0c3cf88610a1216f233fc1a503d1179e1b685e70cfd25560e582ed0541254e0aa811e8c331aac30c45ef8c92192c2f785f10de21ad42d7854d092d254616b825f1129253e07082ae915325344548593086616e24a6c5bd0b6e1644437494b8ae2073c15049038b06177c178856d120616aa4a4c1ab0935251e0188033054925160e781e09287144c28d877d098e13024a0c2cd0596167c0aa811a927f073c0f246938df61a4a49ec27505fe0b3a49dc2e5050124e605184130235198e30186cd0cc524de0a98935812a01f2499c0dd00f9227e44f865c8df31be437d86449263025411a807c925f11e424b492d8dd21782495c57d0b5524a612f82db050e249e44585aa924b1b94378492387820f8a490c2830b9b155c1eb45cb8b9a15142e5491f8b120af248ec54b0aa2172248dc877050124663da81ab109d05d60b981750fe5245e378868b8dca1a2a48ac56d05e20a8a489c5510b590c4e488807d02220c4c167491183f2244233dc67b06d9244618882cc921f1eec16b878686330c5c18c807c921b11542ed490b83f60b4a484c51b0a8123ae18088ea920f0c5415649058b22164c1bf49038b9222dc3754901865223fe186830f00f923f617f82ac91f722741eb48f9890a129247bc1b305190b562cd82d491eb15f427c85aa91e7160c2d648e3841a238c2d548f18dae1bca477c17f07fa0402476c30b0bb123ae181807c91d31ad436b868c8deb1aac37a48e78466054403e48e58be2192a311c5f70c45238e379863f8dae18fa470c6d10d631bbc35848df860a0b3a46ec3c107ad236e146828f016222ba46cc2e7085a16ba46bc6490dca18f246ac27301620a3a469c5050b6d2346137828c8d671b9435947d78fae1c7400a48a989fa22a22bac4c70ae9233e25583950b792336139828e9197220c31648c982b2046a463c2f10b91194632886fb0c212316034836d0bfe1ba433d48c385560abc0ad80e89183163c2db48bf898e15da45ec6ed0da122ee29e85c5117322dc36746bf8dca1afa32dc5f70cb522de37d86f8916b1afc37286fe916709b415648b18a3614f2457c1b7037e0052456c4470b8922ae37f86558dca195234bc6ff0dca1a5a454c50306fd229e0e784b08c9f17dc32748a581e6191e32388a38dde184a450c30b0bb5227e37d86ea913b17d4326489b885a16b236dc6db0ab122662b884b10aaa0a9244bc4210b5119b602c82248c0b19b42f5c0690bd6181244ac1a30501224e0d88280912305c40c0807c911f06ac140488d84be16bc141888b90d61bc22fac5f50d1d222612f82828ddb1bbc37648878ae211e40d381cf092e12c4442c6af0d771bec35d48838df61942440c01503ba21fe05082ae90fb001400781c290f7000403485e10dd217fa2f2c0010bc717942f14879892e21de32588758dae1ad2439c25d050521c6377868890df10cc21c837e90db00041b685e30dc619f2435c5ef0c9121a62c185aa90cf1bbc323486585860882431c7e1068a0f4a1bdc37b0029218621b843f06fd) (q (ReplayFast.packedGroup 6 0x164c4128a330026004434d4a4b849e07a2523c3c507a9195632a8a2d85e2287232aca470caa0a5c40b4a138026004400486c08cab291c50e87f304ca16242b6878b0572093c32a89810fe20fdc23a846f14260ed422385431172172232ac78b049e15b432b86550cea1bfc2e4844708e20ed451685bc9493004c00880090d8d291e5218a458f5616f42dc8a330a0214242c9801300221b02521c5bd0b72157c372832f04320a32372c5b90b2616f428485010fde28cc00986e4948315b40e5851f054222ac2e34a3f852e1d3c40b8a298eae28a251ec0bb01661b2a512c7db144928ee278896c944b28cc5124a39868e0d8a514ca33145128de13980b3051d28d6223834f07e528ce2dc85bd0b22164c2848008946304dc09a80b3023d28be00880130cf528b62708542945716e42de85910b26142450c48df85e215b413282b9122a237c1504a298b7216f42c885930a12289e00980110da928962dc85bd0b22164c2848a15802600443eb469f8026004434f45e980a20d1c02181a50bd1237e0e58a1488070ae42008403009211c446f81e90c6e1c12403c2f10ada0b7413288830cba22dc40382bf0b920b440858a238d4a113250dca1b143f1f4c40b87e69437099415c8a1b0ff6012442483f7107e15cc0688a1101e6217c30888830d26260415286dd05d6073c22385dd065a215c2388525012e096250dca1f143528860248a10943f0ae402480d11422287643085b89437286c1fb88170fe5286e40b87f09433004c00886ca942f07b443d4a15838e2662443c4f1110d284e27085bc942303cc3288914941f0d1c1ed4a0d8cb21a041f24a0b809203ca4f6c24f0a8526864cc81cb048e079a496c1c7033a0792302c3a70c0a0cca494c1a712d5237e223845510ba15b42c485c89103135429548198952129c1cbc3970699205e2dc8329065e163c1198323102701b412c480f834e07a2405c56d0541201e13281cb03da0a842a282bc9007055405380ea8fff148c24584de8fdb0bfc192897f01ba282a30fc1fb0c3e004a3e0c27d13da00423d4c25d0dde0a0c3c7c8670ca50b5613a831505a90de613e827b06f11dce08a859f1279098613082630bc91b9e2cf86e7059d1d4e13a83150e53166c16647238b36237a388c25504ae1c36475807d02220b2a37dc27b05a51bbe12e82a28dd3097415046e782320de2372c0110d8d1b8e2b889a08dc3002c44046df8b0624a236ec5731259005639880148daf1d0436b46d58e121b52365c73d0d951b2638c86c88d8f1c8436346c18e2a1b02355c72d0d551a9e39c86a68d3f1c3434f469b8e6a1a6a342c7430d0919ee388867a8ccb00a41a6437f8e520dfa19dc03d06750d561d7835486af0ebc1ab43538e521992199c3a706660d4a1bfc72306fd004e009837e801300241bf401180220dfa00ac80700291b5e40b80148dab1d4c00a46cb90260052364c7c100291b1e3f680148d831ea400a46ab90060052353c80f00291a7e3b980148d37202c00a46859032005233dc78f002919963ff801486f30de400a433b8676005219ec33d00290ce619c8014867f0cfc00a40018cca0002313c6650c4d188633286208c1f1994307436d8d4e0db2335c6e30cd5199e374867a8bc31ba42f040698dce01a230ec6e70c3908be333822e813f199c04f46378cce18da320c6670c8119ce37286728c0f1bbc30345fd8dde17f22f4c6ef0bd1197e377865e8be71aac2f9401d8d560072340c6ab0d3519de35586768ceb1b5c36a46438dae1b02314c6d70ce9180637d860088171bec20541898df606222acc6df0ab1182637085588c0f1b742ac44d38d96134a300c6c709a517f636484d288171a7c205438b8d0a0e2a1b6c68106d908be321822e831318a40c4409f8c12027a2f9c607013d01a62fe80688bdb1804034401d8be600722f4c5ed003900062f4800093430d0c4d04881802222024ccc03113310c4e13a8312933b0cdc4ce4a0b84ea0ab2488c27512212456132891483ab00cc0ea444d87521132227c3a9089d0d4e01a835281b300c406c4931876624c249bc3b1126d282613888f6869b0ce41a6404b806e012a1dec3ad077903a601c80e881d700e407540e78072039a0eec03b03b914a61d9852883b700ec0ed445f8762117a1e8c33d07a1149e1d985268a570ecc29544618762118222ec3b108b90d5619d835486af0cec1ab49bd847626f249cc12d1271281e28d8a0588f212c2501c99b0b592806185832c93ff1154237492d878203441f142d185a201a2305c001125a182a324c42d0c91180e13182610352179217dc60305f517862f0800093fb0d141af49fb8de216aa32ec6fb0cb9239e04a88e693f312240cc46db8aaa125a356c6fb0db5120e00084830bd2199435649f783f60b3230fc59d0599178e08780010bc6187a161c2c3043927d607282ac93e7157c2ed4411882210342ed498d931a0a0a1cec39b073a08824f8c9890b5924963ed892493df09d44f6c59d03fa0b324f5c1ab0eb927a617382db0ed9279e18285dc93cb112c22488c493c701a42fe86e70c4901be037806d06451926173864893c30ec41d6847293bf073c4eec51b09691b362be85ac8cc7092c12982fd85fa180e331806885a31b3430142cb85a2157c16549db83561e5a220c39b0881276612e894a93af15f42e449d5860a) (ReplayFast.packedGroup 6 0x2ac617c82f70bfd0986130867c955f068424b4aad816602ec3eb4a278eae16442c98a26955702cc05d86d48a3317842f285ff0a3219f2554c7950376210a553c26d051d2a9619e833f0acd1a86333838587aa0e141eb44318bce1a842184aa38786042c2128a9d08152a861758a14953f0cd419883d6953b0f0c20383d48c170f041e2860b01b104fe09e813f0b91278e4f1816895370eac1d485c495330cd419b86ac952f16241798a958a3e171a549c5130981243e3808643095d1c260dc82948807100c384890f10b5295e0d58a1a921f1f3c3f3890f0ff61d8c4bb8a5710be2a461858328951725940f14a578b1215e45458851117e215c28d8569009221241fb883f07820d4452b4a8b8b1209b44e5884907ee20fc0248345078215ac1eb86870d221a3445b86370c5221d40f1836312da071429782ab05d6171a528c8710d62286a4e5c19b13d5243e3e787e70f6e1fec3b182bb12f2193432586190be2243c42f830b065a091402481e7139603ca487c9790c8a22dc5288245065a0bac52c8857117e243a528c9790c9617c4327882f0e7e21245288851117e15e442b83f7107e012453e4a51857606ac4a1497985761d04418895111621e72487c90f10a1254e4bc8a14921f097c15d890e8e13100c38487e512a61d845458a50951f111c546c51b0ad21712528c7b504be0aec4d2879b14a2068c5414a8b849e28aa4acc51709c614f24a9c5b90b2220b42c98a190f9a09b42de89a50a061fe4147828d004e070c4a9800f0179254e136873d105a28f40c582ab055e27244a989589177146c45d4a87876a0e82526c8b90a79205e120852a8e13100c384881693b7126435c86b70c9e17d42e6828492ef091419740c783460aec144864b0c7e1934027820d0416014c02880c6921f06ac543828491630cbc194830912fd1c2638482bb149a22c44ed890f0c9a192c2fa887512ee093c50d879692ef1c2415d8a4d1162276c541890e92d71e1c3e4896b0f95243e1448285121e097c2de85b90fa61e242c8859305c61434194876d073e0c2409b8977026922c652685770576131c4588245049e1e2c3c487870f32097c528832d0c8a0bac18588b7151522c62bb84c7057622c40d1878b0f121e1c3cc825f00922944322864d0c9622dc30c85f101e6079c06281c505620bac1858a8b94b21e7a458c577098e0aec54587e3128618c436988b095170aec12f8a8314a122c62de85b909c222c44304a8985122a0e32585f11285031e12f81ef03da07c433e86830bca17ac1e28109018e17ca524c7ef1491293615d8a8314992a1e326864b0bea21d450d4a4d8b7a1b942dc8a250a0214242ad857b0b1e164c430825f149a29b41bf81ab050a0cbc1948645048a095412b82eb116e274c29589c9142a07141d78a85898a20a2541c5050b791a7e004869e93b7068c4ed4a81806200bc0794a7f8346250a4e5c1c5139529ee358867094871a3443a8498902f100c40b8a430f4a29142bc85b9065e0ca42c7859304660964184809714f6118423883fe94f70fdc3d74a43902e290c53d4a578ce6295c2a0467386a215bc36786d30d2619cc1f08a2d06c129f628d83510ade0f0433c869d0d8a0d841af83e107ca12bc1db83470892032c4ce4a7b8aee09b42de85b913d60a3c2c885930942009c28681c3073e003c0c580bd055e254c09a48178f421ef4521881694f3140c27e8a138f56284a53bc1a7092d29d613681e7038a0abc539c0c501e529c615582af02b629be05080e894db1f0c009800900221b22535c6930c2129a6157823d03160772470c8e10a79299e05986c694cb02ac2b34a63849e1e2a530c23d03b9297e41c81a70f25297624284c7094d296e0ee800f000e02f252cc589142927ae136828c920b12fc261823f0a551c263a6874b0e122884482875d13d6097c514874705ae13c4529c96d0d72193c14349058eb21d3c51487470af222fc127875f07fe0d44529856f0782162428d890514af0ed4238844714ab171434bc69707c1294e3b28861061616d42ec832d09fa293e11a8528920b162428d85410d9e22dc4828a1492e70d1424c47098e961c243a4826d0aee2884521828f0b7a0a3401384a10386003c4b94a2d888e0ed42384a218af20fdc3ad4a158ad2146c2e3440388061d8c50a885a943f19cc3694a1b868a25a250ac7fb142a217c2bc874110620a5c197832911fe095c50d4a158fce21242bc82b907ee20fc0688a2088070a5c2018a25143d19560048a14880719545168402947f164c2dc44038ec226943cd824f108e20b42dc85bd0b22164c50c85030722213c23a81a7080528660048a18934b20b44d24a2b905a1e6c4d2ca331455251e15c8943809207a2403c9a507e9195651f8655145a201a0c4c1ef09020622403c8071439013e126804f0419237e1fb89fe900f293c2c4856d04ca0ae45288645116e17241d4844711061ba40e28915019a03144c085c7128e192c43a863f0be219742de85b909c2156c2ae8a5305ae068c12782bf11be0834082804d026a250c02788069287250c3bd4a538f2626d43ca4a5192a20a143c881ab0b7a16e43cb85910b26140c517c009145d293e2c4856d057209942de84e10a0214242828a4d03560a14322864b110622dc2f888750b920ea446fc2b909360cc41a588df008a094c0f44a4d8b72))) (q (ReplayFast.packedGroup 6 0x1952589c271036e0a32585c3e314d603c253ac6810d85299e4558a1493ef1f6c53385930b2227dc32a84390b79299e2dc85b7086627da52dc049114707a445180f4945b16442db4a1b836a06f41bd49f78fb613f4281865493bb1eec2c187ce931310b44c4889a93b7299c3c5499f847a25e611f85d892ef09ec4fb492184fa044c16748fd93022c2c36e487f90ce21c44904815804e02f229bc26d0555124e424812101da124c42884c710ae14dc30c86770bea1a043fd88150f6e261c41f856f06a2270c06280d10f9e09b458988b3055e0c1c52d481580920aec4ae8163163a17a62b783c106a2273c1b083e1084228b229bc49310a2012426388571092193429b82bb0ff617a44ae80f302c603144c3883f01a21f3c4bc87e70e7f09d447e45e9905e205439f8b1d0c2621c430886930bee15bc1e08351139e23741c289c3084a0d1c065899d164d14de3fd87b70d86124c42884c710ae21244c3883f0ade0d442f486110d26270c06280d10a6e1f3a2f4c83f0c6a1b0c4bb849310a2131c42b883f06a20f042b78049109220bc40a873f05721f3c1368adf0f3a14dc06280ef07ca058c34a86990bd218a41b083b50ade0f0406283e50d2a21c407689cf070a1084212847102ba03a404d899d133d14de13688b3055e0c2c0e289dd10bd124e42480ed0e8220bc40a873f00920d1447d87b713b618d435b84930d221a342fb862906c61fec4c3883f12ee0ae43e7826d139625b429b81e3038a2a9c43f88c292ef01244ae80f302c625dc0688a750f9d124e1a283db07ae286c2128553035a124a4edc5f511ba2c7247dc2bb0356276c2aa855311f60a12596c4ad0991124e24a81a109252c764c3883e93b706ac4ed499f896612bc0e4899e94d329a44594b1384da2bfc45982af03160c1c0ee4b0f961e053c0734ae98c86195a054c0a901d52ad62a885c69267272415582ad03b224ca4c2c4eb15d1237e13682ae8ce7033c065887a80031d343ec87d50e361f4c02488df0fd215f433984e109ea13b427984e50f121f8426387e30a3615a43ef88b90f460aec4c387dd078229f41a88a550896112433386830002092c12985fe91732b7c0dd82950ac609cc13884ab00521f5a339c57d009226143f084c70fc6146c2b487df0ce61f741fb846f08ea111c1da88b88ce715a428d83c106a219cc52a8a2d0a7526162be83450fbe2bd44c386d30dfe1f742b58ab491bf1d343e980490fb21f5438d87df11be1f741e08b330fc2131c3f1856f0ce62cbc3c484f5049e261429e85510af615342c085130a3a2c9c476865b0c6e1eec15c8b1c930b1f7c46f87dd0782012433983510ade2c4c3d182bb165a25dc4c24b2d8fb61c741728b2c9627237c3ee87db0e3a2b9c3c4824f16260ba42a1876d076a0cbc194847111fe0c3c229808d14612cce024834507822a443dd8b31857203443444b2f8e3a1f6c57348b98b8a22e429d4b2d95ce1e22595c92b117b22f429e49858fbe1f643ea871b0b7e237c3ee83c10ade0d444c284f309ca2c442118b298b5a245c4e74b118782199c34186a300021a744e183e1019e113a000c0490c6e17dc4a1818501e606a40658000930b2c444c24b2786a2012433c869d0d8a0d7c1b089c3096612bc1a383430772032c06781c90a312c9658c84f9164721d437985aa964316ac45e853a963f13b40d585ab11160a0258ec0490ae2073c49f892d054a079c0d2824d13312c6e16d8af71116269a58cc4f914ed2c5e26184bf047e076a344c3d70d1203ca58ac4950aa60f4a310c2bf013a133e15e82bf099e043c3108682962713d45868b118b560ed437584710d26111c1f04b0f87ea039c0ad8328961b13d41278984941b15c41e0835101a228341524b0b8d021962584c28f052a09cc13881bb037e19ea583c845130e20ea370c26d098e27ac55381bf093e02f43708566960b1e4c4c3879496071d9c51b867a95d71df405d8aea96031dac05d86c895df2bbc2d44aff84da0a4257ec2b90f792bee13982710d95048e08381650245299e13689eb051e009c0d98a6695f3095c1974af78576222257ac68b0d66259e4b38494956b0ca419782eb048a2ad2579c26505e2252c4558a5895e30bbc17685ec879f0f3c139856695df1bc434583da95db1bc434583d295af207c56b4aeb8efa02cc353466d84ae19b2574c47b14ed2b9e194832f04ae23fa44dc58305c2226a572c13b01e52b8e23d849492ab09944aa4ac184ca03345604ae18aa612ca23ec67d08fa179254ac66715622a5446244c1891a075c2604adf83760a324b4c6b110e20d2c0d68968858309941604add85b61e9256dc2f10b8d0b0617882c095b30f0c1e94ad78e5e20144624ad58a2e171a569c30b05590a6e14d82be95a3050415f4acf8ef202cc05d8014959b10a427985a8959709b4553828d037e06ec0db867b01661d9a564c2730d912b1e1d283ab0a752abe23e8aae92bf13842d3895f09552b165408a9f118919fe41188090e66231201fcac50bca00fc33f4ac5833a071c0f04ac388aa11c20c2c1e9030a079a0eac1d503cd2b0617782a2957f09b418582aa892713bc27184930d0600041e283d6957b20c4009800900221b5a513c5930b221d5c0048a26957703144c84ab9808a059c07b4ab78b22164c5094ab58a8628b42e446e58dca1e2a559c45308e1) (q (ReplayFast.packedGroup 6 0x13b42be8a04940f15a450340e384f2038a502c5a90ad22812071c9c901c601f25c9c3b30762175a5c8c1530bb5281628d86eb0d762812071c0e3055905560aa80e8971f010407b4b8d88a616642ed4b8b84ee075c1574b87809604025c2c0ff003e04025c1c2bb0e9d2e0615a87bc9407193443585f50de2280a5bfc42d139d2df613b833a96df212c2ef88488eeb0b9c3fd469f8eea1a7a49ac82d09fa140c50c414d829a24d25b6c5950b3e2af259fc239047a066258bc505118122a61cf88a893d3252c4c0875e914b266c2d4447d88f611f2431c51b09611f9e06e82b08fcb109c58b47d98a4a0c342ec47d582ee05ac03e474d82e60cba38ec30b06520c9c4f48930882310342088b3f0bad1c6e00087e48cf3252c0e785550961185e2a785ae87c7034412e88a5050500063a680010f760ae45b787e316fa2db42bb84c70fc201241f187d50cf2185c38e871b0a722e0238ec0d10c5a18d4441861917051c6e30b813910c61f9c5b787e30aee0f8c2ef87e90fa61f7c3a68049098e1f8400087bb05721f6c38e81e9034e1e24573897f030223fc193461790c61f9c5b787e30aee0f8c2ef87e90fa61f7c3a68049098e1f845b68b7d00021eec15c87db0e3a1c6c3ec8b7f0c22185c44185f113020bac33181e9034e1e24573832702e225fa5bfc74d16da012400087bb01a20ae407947d58e9a2db402480010f76034415c87d487c71d345b6804900021eec06882b907c61f562fb80f287c72dbc3f1857716fe0ee41db88630fce131c3f0874d16da00043dd80d10e361f543ec869d0d721bdc3828b87170a13b42b9849515c615342a985a907c6101c3338a9517131a8c2274b878d721a743e987df10c61f9c5b787e30aee131c3f084ed0e9a2db400087bb01a215cc3ed871d02722e1424d8495034e154c3c483e312fe112c193832f0fd20c344484b8596de1f8c2bb84c7068a1f825c1c0f5027a26025bfcb6f0fc615dc26387e10e9a2db402480010f7603445bf862917030d141b14b7f8572185c079487b8396071c43d41df83be03ca5becb6d00021eec2ab8b6f0fc61d3415c80d1117e1f840248b7b868a1a225b6c7dd16da15e25bcc5df0b892dbe2bc80010f761d3415c81cf16de2ba62b880d106a22ddc1f285570aa60a9457484b296ef15c434e86990cb6190c152855509652dd622a83ed07e615741e680e702b6176a274c5f70e09068627481a110d92dc62b880d106a2270a526ca4d0b8d232e0f388cb054d2d6e50a851b149929ee24a8a7b06b92c5e2c085ac917321c41e9474d91721d32261c4c7090a130c58b8007031620625abc3470686267245ac51b11692ab61a289b6917315e41fe87de8faf1bb434a476d8c861a32000c76d0fc222e400087a30af227ac0cd834512da23a45b8476d80021e8c2bb8b5b036e06ec0df849f0fae1e243e980010f4609b45ab8aad0ed92d5e43187e705d22d5c45c80010f4609b443187e70bbe1f7c3f4898706161f7445983c1085a02ac4c5857b0acd2d6e0008b5a96af22e443187e7085a16c4378868b0fbe273c4c387dc9173000445c87a2962313b45a449e9829e054c4f945e982ee05ac4e48b56800315e45b688630fce1f6c38e87df000227a417287d302f22dda000c5790fbe0ff43a68b750fc20aec02487dd0782218c3f388bf0fc62c4400083b70bd20e12588c3c10b02108c4c589cf16e614cc2f4c68d0c522d7a000c8630fce15e45ba87e10fba1f7c1fe874d00921f643ea87d3117e1f8c2f483510ade0aec33386a30002273c5b98b330d0e177c2278693019e270a000c8630fce15e45ba87e10fba1f7c1fe874d00921f643ea871b0fa622fc3f185e906a215bc2bb82bb084210b43b681790002177c3f48b11048a28022f4c3510ade0f04272857f0a2a11fc4c584af085a1af4361876d10e219dc34081790bd1260e4c185b096ef22c43c44b758af21f7c1fe88fb0e992dce5b986f70de2193c345898c96e7244c2d682830a9e26ba5b8c8dd16df1f745b6c3f70fbd23ee1a288fa96d7177c4954b69835607825b3c3c7089215ac28d835114a92d96272857f0b552d8e28f851711892d8614486038c060a0a45cc8630fce138427a84ed0f1222e43f04a1f808e0ee45af8a1f0a8122d650a88b509692d7e1a8836092f715a428d897a92fb15ac28d897c96bb15844374b5b93d61e8a4f9c9f305592d66548830b02d62d5e4bf832696ab28542a684ae8c2b185407b4b4786a212d2556caad051d297652e85f9968e1292034c0690bf201525a8c58516a12d4e1e083e096a3161c4624b4f816e0a3a5a6c3e11697154c2574b49835624ba5a3c02b06992d161a884ae968713c429e4b4181a20ae445181e902c618b4317832911061ac417584970aaa260259fc30d0a51030e5968576817f02fc00280c290c7218c3ef4b3b854a19440794b3387820f544fb83e0963b0f041ea86870d2628961a883e093ef21c434a4863967628943c489f70fc2261c3ee8b1d034e25b435b85b90bea10844314b1d89c22c72512c7db144a10e42198b330b6d2cf6340864c96771f6c2c985910caa10e42de89f70fc213845128789130e1f741a281a712da1adc2fa88dc9673093c4a14b3791d20f4a59ac1a315112cce2808654965f1ae431b8942964f1ab432248638782218a58ec7db0b6e16f42c985910872) (ReplayFast.packedGroup 6 0x123e0cd821d0e221fd40d587a486230034003806f0c3e0bac3a681fb06320c8418887a503321fdc26f875317d6123a26fcbe714610c46006800700de07ec30f8711054f23ac0bb832e853f22dc44189d90fa215f42ef8a1484330a9c2a5829e83332c04006800700de07ec18c8321033206ac3fa419996020034003806f03f60c6419087f503320914188821c83330034003806f03f60c641908b010fea1d3427682191702123413d8311033207144b28b688623062c5808880843307ec006831104f612340eb81990432001c037831906422c0426f87f4862307ec580800d000e01bc18c832103f609ec24681d7033206cc11083110fe92fc60eb82aa97df0ad43e64b01960200340fd8711065d2c06006800700de07ec3888319043a06cc190817902e62a4e4218a930f5d191e32380f092df16845b74881833606440d984df062213845f887a4862307ec13d875317a61e94580894f05560d5418888810989137e006800700de07ec18c874d04421c4426f8bee8deb15ac3d644df83f61d4c0cd819103660c8411082450b4209ec26f8b2b098a0d544a7834512dd137e3a98be709da16744f784df05d6144c3fe853d0afa1b4452686b10de92fbe5f781fb0e9a066c006831904421c442768bf18f7a25b435c864f0c092fbe0d981fb001a0c6411087110f492fae5c087a497cf177c3fe474d801a001c03781fb06320c845f38ab310a22fac10e81b30f6e2fbc3a688fb0ec52fbe006800700de2f9c55987fa97db142c5a44beb800e003403781fb17ce2acc38887fa97d315542a382a097cf00340fd831904421c4458887fa96c722743024b3f8b3a166c2954b2b846a14aa588c5950b6d2c0647d874e952723ec3ad4319801a001c03780610632187a518c7fd0afa285437e86b1172a1fd237dc7f7091f1e943fa87bd14622c42190c1b5044613fc549431983f60034003806f04f6018402c801311d60c6424786fb0b3a055c1898321167e090410d84de9567142428080129527141c0094a3184ba2a4c4a54a1d89da126a4b7c74f0f4a1fec3fa8b8309da25bc4a1497587f60d524b5c58f122716dc1cd85b890170bc4405490b90ce1bb4489828291c309bc14742c58a0a164c2dd406f822a167c1bc890a80b7048438c87c3146e2f9c4ba828f160206340c8806f11c21f1c4b5859d0b3e2d8c53682c5059604d402d88ea858b0b14194496b8f8e0b4c08a856707a2261c3e64729860a1ca2470c7d5024a1ffe18082ca80df01bc0bc87c68a17146c470406f824228dc5f3819b12ea0a3c05d8b2b0f0e2c0458987c90f7613c40c6832f065208cc12c806d012e023403785bf0f8e28743e789dd0a160b7c518842116c616bc3ff86f10d6625aa518cab31461287621e8a1c92eb048451b8be704de0a2c56481b900461f1c0bc8137025e10d408f807700da055c4ba4be7852a0a341388b0097cb07fc37d4bb184be2ec25f1c4f9034e238a564c27115912e9627c8b67868a2eca452c8710dda22925b1c435087629b24c7c871131d1bee2ce86fa9697160c4dd888b0b5d2cae05981b30d912ca60fc821c8c1b167c08a82ce85a30b4430680d8953710b45944a958352067c2f2496592ca25b2549c65b0d71287e0e28a928dc715b43714a0584a6287a208c5990821182e15b87a88a23177c5024335866a182a08cc00b0231142e28583730a211b8e54d8a94818f0b8c063433186621b8a01fc2b9007d14661d5851895c315cc570461585761852208c37d082121ee1d58b62806700cc43d46798ae219e2339c0310ce522ee2b488ba93cb0ea44f24aa38bbe2caa2c6c58d154529562b58a54955715bc5a540e38016038a2c3c58716cd182e018860a8c3f09ec30f49978bbe2e921f1c2b707c5181615a8996831309a40c441198b3e046201ac0350c0928be05b8aaa8fff165c3ff47918f2228ba32ac7db0ca928664168a1896db16745b64357807a0d5a5f0c137026601740898684847320d4004823897bf064c0ee4bdd9302182632d860897b718dc0f049af935e0a1a45cc8b90ce12dde0fe82d295d314042db4ae1854a2ddc32b83e50c862b82373c2b9039e2ba21d0c043127d08e641a801300221a12015c057000a00ac010820f042a0b3c04c83a10252046a100c30105a606341004119823209f4007800506fa1b9c11c82d297b30d445a5c6930d762d2c1f24bd784f21b2a5eac34507ad2f4e17f827505552f4615d87b4979f0bfc1944bcd8b222f2e27e85b694bb13242bb415585fe16540aa48c3975a230a482c485097e24141b984d514b90d5601e835493eb27244fa807c912f1bb444b415584ea24f40aa82ac979310fc2de4bc78f6a0adc3e64bc585760ae43d04bc38f620ad43e44bc183e218025dfc2af02b60aaa5d0c77b01762e825dec59b062a1762269c51503e2134a5ddc3c1085a262a5d1c37317452ee61e88566976f00ec1584bb584f203a25d9c5af0de21a2c3598b1497630b940d88286975f13842db4bad807200ec1574bab85c21dba16ac15505a92ea657083e4974f2e9c3db82d70f392e9e16d82df0f0905560538154974b15f42768b5a97470df4221468f885a1a3c1ea4ba18d3602cc3bd4b9f884216e25cec7d50649090e19282430fa92e6e1788a58847308e41004b998f5e0adc3e34b9785fe0c9a4e6c44713992e56276892e940b)))) (q (q (ReplayFast.packedGroup 6 0x15bc3be48e78f9215cc41c48b1908a15bc41b48918ae22242454c7cb0ae620ea448c56f0f8921e641b85730f8d01c613e801480df01c4037483580e22aca418c07117390536038814c81c701c4071482d80e227d22f4c0710bd120a60388b588fab01c43ea482580e22b9a410c0711265207603888b0801301c4004401180e2004240ac07114651f0603887c08fdf01c44bf471180e21c42386c0710e19004e03880128fdb01c43f647db80e227223e1c07111cd0c76038831c8f5701c447f479f80e222423b9c07112011d5e03888ea80fb01c403e475390f20a02392c71b15ba1fea34fc79f0cd30b9442f465988061f221cec061043a0e74313c027026d16c63e78573107d149e3fd82e50f15137e43a8494885f0b6c58f43b38b22164c50c43138ad615a41898b07062622fc1d944038a8e152c0d584ed07bf21e414243b391f615ac1d78313130e210a1d8c8fb10a10ebe47d8838875b23ec42643a38c9617c459c43898a8e0e221bbc02511520d32189c8470626216c1d183770f350e8e15d854b03460a1412781a305762a0a1c4c4f114ed0dde4d28439086628642c88ae886a70aec0d18a8312a10c4e2b687cd0ff20d4c16d82e705ca1c6c3bf879b05fe1dcc4f78a190626211c038806100de05e421d8137026a028c08886cb000625fa189c56d0f9a211c03882ff13de1dcc50c806100de05e421d8137026a028c3658003004e007c10e822505920e4404c831286a7177c1a9437591f6213a1a9c5690a960aec141886b0de21b34211892b07121514324864d0cee18642b5804912ba03cc09d881110562d9434186670c4e19a40b4833301120d82190c85b10920fdc41f4319907214143c9426786a20344555420189e616c2038c07110590666279842f0b6103be27a85aa80f70804167407994ce123a038c7ef03321d5c4108987103a01c43e180d100f6012437380f31052184c18c887112c62092038c26710420c8441a80790f56261c038881c80f70dd43ab82b90fde1f0c29380790f5620844c3881d06ea1d5c3f782b90f8601c61e0804906ee0c64412834500e2058c077407184da01ec03883ad076211c41978421048a09641e989eb06a61a44553819b014218dc4c881e281df0d142b588dd0d0e1a4434688b70bee18a443a80ef06c60d7c06283df11661cfc17587db13d616240cd85c90a6625b21bbc26d0aee261c40e8725074601ec0388829099229f456f85f704b20cbc0b1826d00f603bc06282af162607721bac82109be1fba1b7c34509da0f4c153c9170b5101e63f780790576099a03cc7ef00f2099e3ab819989be208203cc57900f21f0c41083f7103a1b9c47d88290632209203cc079103a261c410407981da0664175807b00f20f74133827704f203a41d782b084cf03b41ee807b00f20ab41d982aa8433064c0ed41998af206641fb88208333208440e82670fde137c3ab875303321f0c4c080d10cb218643f784df14161d5a0ccc7ef09be1d4c3ab881d04320dd41bb83ad07620dbc1e088150fb60a9c41881990d3e0b644d88049084226ac0b18402854f0dd41bb83ad07620dbc4c482a7163520561ba837706de0bfc0aa88310afa192434f817906511d4e3ab807b00f2096c12f825d0e361f0c5e982ff055a0ece074800f075f077418c88fb1049099e10c87ef0bbe20c441084df04ce097c12e871b0f86261c0aa426786de0dd41bb87ef0432177c41883b1075a20840cc869f09be1d5c13387c3130e055440e87db07820b6402489b11356108440a42678fde086441084df0eae15b413386530cb2219c30c8605104a0c641d7882907ee073c506881c875f1fbc1d883ad1042137c3ab847302c62572133c7531302207210cc7ef07620ecc41a85dd06422e4c17587c30aba0ebc15a825d1042099c32982a1043215cc06289b51039099e41a8b930b1e20c43f782670fb60b6c19087c3056a219c4394319898e0c6226fc3fd09bd0f9e06283e691ef068c1444881837626b240ac16308e1202e0e78218875f156c1d783b3038a073c542480784ca202a3a9c3af07620ecc4a582a1054620a40e280c5100d1d3654a81e886a706cc0dc83528c3f27ac40a8aa68a4f20d4190c3b107660c8226fc17f13c1123e15a89d886430c2c2ee4319875e0ecc4e04311856a271a153c4210d3e05e4238426787620ecc4f3424384ce0324152419982f210f4238406f80de066458087a504f623da037c2a700de06cc4f5406f8e9a07ec1538753001a0c6418883730a4e090c5f3848f048a001c037832109bd142e285892e89bf1fd43fb87fd128a1e92247c1fb06320a9c24782eb04f608740c582aa891f0c640fd82a70ea60c441b9874d001a001c03783210a4e090c24781b30c3e0872247c48f09bd187e12287f50fee265c3fe424385fe090a26fc4df0fed0a9e1888373001a07ec13d861f0e221ca429382a7048707ec18c800d0e2208740c582428df7073c4e9461f84f623dc006800700de07ec18c8321091e0034003806f03f60c64190874d0c3e088427087f50fee1ef437d892f08f2073c2b882eb0d5e25dc35d859b0962146c3fe461f97d60034003806f03f60c64190874d048a187c44089770b362f9c3fa87f70ffa25162768bec91030bac37dcbeb0df5187e3d887b30f4213b44a2431184f623dc18c81fb001a001c03783210622) (q (ReplayFast.packedGroup 6 0xf144d84a21839e201a1a5cab5054106b60d6834a941b06dc0df86ca93ff06dc0df86a693eb15f4566887a93c316dc2dc84e108422cdc4a449d9837e00524dac4a10b6d137e346854d09bd26b62828b1086970d2c24c498d868a1e5a4b2c1b1051112c635d88b709621534546494580120d3246fc47f13c91d4e2a8854d0ea50f9e34983e711bd243620d83d090df11e458c454b84ea152a189c565062621ba482c0b51209237e45b88de920b02bc00a48df8d261aec1f0854f0aa617244b284b2912b298446f43d7885a0f5a37ac86710e2263232cc275059a0aac310c23717bd152e2a582b303260b322a5c2b3059a08dc0ee45458372005222dc06d02a203f4025c0210095107e05880b90d950fbe263890487af15f4324855713e10c765688620853b003c4a2415d81361bd43dc40ff805212a206fc0090026278204dc15d121a0c743b0809b083e21542b4857110ba1f3418580e1055a0ac42af89b48137057418e8761121a026c0bf884681370f5c18e815d0ec2283418e829d10b6243404d885d01be0c1438d82db0e7a0c3c1eb80ff0fde1e6c0d184f508b62d2a07fc32f1219037e1eb831d02ba1d84506831d013621741eb890d053a216c07f832d02ba1d8439e85450a9627641f780df0fde1e6c27a8bef112a21ac37885af08b710844ff884687df0cb40808b850122012a1ebc31d01362174486883d0ae62a443e640ff86561cf416d82e50e361e6c2cd87ef08b6176a04dc31d02ba1d842b5883d141a0c7414e885b121a05743b0856d0f9a15ac41e8a0b0e360b6c0708a210e76204441585490a8a152c32c8b8501fe0bac38e82af03ae1b2c04d83cd015e0fbc3bf8447085a177c44d86eb0dee1bc432e88b70c9e1a2c15f85cb13760f640858517152a0d0c33e429d863a26b4427829d0f9a0d142a48b6307ad26b614e89f5063a163c5f789ac853b0c74486829d13eb057418e8761121a21742b6856b0f9a20f407089f514431cf40bd87db01f619624fac90d063a05743b0885d0ad615b43e6883d13ea28361fc884693eb038439e865902021f6c048832e93b30c2c070865881f705ec0b680fb00fa076415848ed8e3a2fc436548b18b36248243cc1bd0955196639e82ad05621c740ec8b85080705ec0b6807c863b2434201895b121a100c18e857907f622c222ec17315210c7620189610cb2100c2bb857907fa21e41fe830b063a23b425c82b100720f7a18ec55f0b320c74155806d097211742ee440382ba28840ae865913b215e420183fe8cb3057432c857907ee0fec3ad465982ba19642bc83fd13e9282e070873e93eb212c2b5883693cf141c27f8a1893c3004436a49d98e9615cc3ac49bf80120044009869a921b24343fc49738a92151c59b8494921b1fcc0ae895b0e9d0c765d6831d05560ab40ec80dd00f922f645e85aa91f3151c4b946598eca15ac3ac429d8e7a19620aec15d053a09fc5e8472584fe1c9232cc58f07bd17560628a348b6313f4255441f907a15bc42a4375822a271a189c27916f90a761ba8659137e16c4189815d0a92152c39e841f0b36165c2cc871b14320b6c14e85d5061a1eac3cf83bb11f211c214ec3130cb226fc2d8841f0b361c6c4c9864d0c3205742ae829d10aa15bc41e84551219271611f82aa921b0d5c02485d194e60fd214ec3130cb226fc2d8841f0b361c6c4c9864b0be2193430c82db0b2e05742cc8a190abe156c2a4854b0ba20a7447cc42113610a7639e84550bba14943cf8ac307220e3447c804909561f34079819b053a07922e8c3130cb226fc2d8841f0b361c6c4c9864d0bea165c0ae859914321cf4076883d0ae6273c3e689e108421dfc0bc84010ab611bc23a84590ba20eec1aa89d90989107e0ae873d0a8a152c48682eb06160c1418687ab0f9a1c6c3cf85710ae60b6c4c98855107a191432684550cba17d42eb82bf0a46041420f84211389107e22a8ac3077628641e5841e921b057439e80ed121a2e342ed85d9107a11642b7885513c21f64291877f0f3e01f450c843b0776100423a49e18a92152c4e449d983b201f2189c31306eb05741ba48f987760e441c6807d11f2039425c82b293a7002400880130d550c4e0ae885b02ba0c4c42e858f1359031e12780c6939310b417389b0938f0044004801300292706008801300121a9a4dfc15d108d26b64d685b91182234c49a879b086e0b8c3bf49978912159a483c275120d25160eb88c2915300d41af471d84ee2f5a32cc15d0ff116c60ae831310b90f7e38e88ec82bb0c4c2bc815d128a0f7c4c387f3108a15c441687c687bf15e4189815d128a22c447f84031151057645f82bb02ba261c1d7c8fb1085057618988bf134a15e4076815d07fe0ebc2b983df080619642d8440386162a4423385db0bba157c4cb43df8ff6100c3fa415d81da15dc45f831310c226940ae85b709c20f7a4dac277133e07724d6cb9f137d20b61858a91064e02544d6855f175a0aac118882c935b0c2c47685db0e3a0fac5db45e98bd220720aec7f511ce0c2c47685db09720ac4155815d1769269647d8852932f2eb438e43df8a8e152c0d583de928b212c42c83f712892646425843d0f0503d60a380f492ff03144b2c1c505d60ac24a2c56f108124ce2b887c6925f062c0ed492b884224062c785b89153224445448ff8fe215bc3fb48eb8eee) (ReplayFast.packedGroup 6 0x2df43f140ff852a0a342b180fe912b23a451d4399912a2152181c5930b22270203dc26f11c223441818939073201ea3cfc75f10aa1e7c44ac49114b91e7e3cf884c846b296c42682350ebe1e7e46a8894846b2154194816301f21f2c39c8845160e1e7c2b980d107820c9c12282350572012458588a3088e066c2ee88d110b228443f14a5b94b61e64194873915d61e7c4224aeb84aa0c9a52dc32902c603e43e581a715d61d7c15c8855160e0c9c068824514b52bae194817f108927fe426877d181a28dc4ff489593fe2c4c60740f981f22152264c26d001e036c44a82ac81f309b4146828f004e15e407c84c9024202f40508a68899315dc136828f15d62c4c26440f984da0a3414780f914d1303e14a80b90d4d303614a828d04e22baa44fc2bf113e16aa605c7ff026930262cf859d138126862af8b4e892b24b44d0441989da1252152c19d034a21b20acc41902b1077e068825d01361a1c34888830c9e17dc15281df05092e1e04d825f0b121ab246bc1a3049e0a1c46b820c8d2f0cbc193817b0ead13ee27d85cf0aa61a5a50bc589057e247c0838109142d243e5c28b8689f7243c2e7438789f608341c3849a980f14740e684b4980b011c601c25303cd2b6e2c48ada9803068c0f04bff86a22b82529c4ed14a52bbe2168aee96e3160c3564a6984da29a258cc5011631290e5218962967b2cf45b848f191e216a24e8c253049623122e4c1a304ba0ad40e789d11275051617a82bf028a17225cec51517392ff612f81b105ae0a025fdc1fd0e2208823ffc7d503f21ffa53fc78b14c629fa268c26d09a229c259bc345166e28ea0ffc1ff05992fe62e3814b0b8908b617982bd045a171a41ac5bd0b72164c41a46db850e1acc36d4bf792b61fca5a8c37106fa1432474c8e912c5226635d88830a36073c44c45cb84ba1922114c5c50b9608a45a84bf58b2a164c08f4bf38fea069c3c54bf1837e06dc19e4bed8ff61e2c16f87d2954b09b45d68aa4831f062c0c782aa8dd30524374413d804e008c09740f5827a03d2533c3b70772299a5a6c69d0d8a2d324d3c9a717d3222c4c94bd7817602cc3424b0381762c0a20bc41708c12c9e337835e958706140f381cd0ce522e614685b7033622e24e6c26d11660abc18d81dd001e001c0c580bd15fd267e1ab83f4923b1e5442187bb836225b2351c25d04be1eea0cbc59b04ea065a350c583164d065e2ed89cd032d0fae2cd831507d513465eb81dc854715cc151444f862a0aaa151c5830782034413282a311fa2b0c32983a9066e197c43882bd057e10240a284d1089e1a84351441584be26c20cbc5db032e0aca11dc4dd047614a21bfc37f1239065e4cf81dd001e065c2b3841507a12ee60cb800f17712f861e183d4923b004448e4189833a07240c44bb790362eda323c87301a2191a5bac3f716e92f6e43781a717b61ae24f3c9e70f350fae45985db07d615e2464c41911912ede400872b11892c7e58f87c6840310a410045ad8b0216b2134c26903de247a23ec59300210e662ce8bb683432b6423e849903421252012c399004917e62fc84a6964f097c593899295b3108c56c4bdf8016000c36a41d185420a8c0e981d113312f760c58a7097b309b451b88c297af09b45388077047a29bc4594bb789b20b4a5cfc7770ed61b9c3be49f188460f0c4f84b9d88fe12ba50fc56d143d0f1e20383c707c12c5628d84ae8c1311e4304894a852302e40df8290921b13dc24a40ad815a243248ec00900262a9207fc0ff10311876276861c869722dc441851f03960d2a0a0c8b7110605140a0891d0545142e1a484ef162900ae1b8802a805f093c2854019805e0062269c4e709a52a161378ade94cf2a14533402b80da00aa4fac5df13e92b0e2b98bdc916b15a445a4a4185ee290253ac56f14e912c62b484b0810315a45614019810200621ebc2e707ad11f619b847c88b7056c22d4b938ade2f625b1c06f17c1134e2c584d28f53026c3d44b1f84da2c7a14ec27705392d2e16d8b4a8c17026c30546ef8ade2d8a162c43705891ba604d86ee846f026c3744219846e0862564c26d1591039601c80e500f902c605c80b10dad259e25388190a0e13fc004462590e622744b1461d868a259a087c10f0c3a18925bec59516f92e362818790970314245364b7d936a23425bbc0bb0d552da65f484b283ab06140ea4a778f0202cc53b4a338092079a43fca330b3a0042130cb73085221fc1a386ed16ca0982591c3b713c91f5e3eb83e4943b0d142768b2314392d8e1e08a248b5b108c2d64b5989ea2d5628d8aa294eb0d444e18a750969142e0d384f10a15287e44188b7100e287c2e34b1f93d622cc55382ab004e02840c5801494ef29dc3c04025804a0d3251eca3d0efd0b463cd8b1f0efd00c601882d0963f01bc51e4a7781761b5a535c9c314d603ca2feca0914ed07d60fa85fc803300640344b198a122922580c5950b712b9e317894284c3219c485828308460982518c5090b75263e433898e84c7098c5184ad1837e0a52561c51b0d7622dc5aa4ab591aa00522d8c4870b612ace0a9845e950b0eac1d485ca94ef1de4539cacf146e15162a28294917313844b64157859a055c16944b18a3612c21aec34511720d72533c87b16a2171a0abc1570235298605c8708946b0d542614a3384fa044c5bb80109463))) (q (ReplayFast.packedGroup 6 0x205612f82d703460a1c32686770c8a1aec349809b0e5e2014164875b12c2137c41b83510dde2e7460389e5008e0ee45af447d906a20542de85b9002a142423e42c985760b2239ec2bb0eb50b260d1824f15060b220d9c6b30da61adc2fa8acf11ba12340c581b3098a2c14289873c90630a541468271159d20a64c387ae8a431624179852109f5209e34986bb1751053e17f8b97012b0ca4118814f012a01f2412c8210d2e05b43e14157801e07ec037815684531f5409a4003800608a2092c0030249208600189ec8bd3000c2f4481d8006231a406c00318151ffe0018bfa8fef000c5f847ef80061ffa34bc0030d2d100e001840287bf000c1ef40fb800603ea3f6c00310610536001814c8fc7000c41447d580061f523edc00314351f6600188248c67000c31947cb800620721bcc00306f11f0e00187ee8673000c19c433f80060cfa1bdc00306f50cf6001833c8e23000c388470d80061c323d9c0030fd91eae00187da8f33000c3e1477d80061eaa3b9c00312611d7e00189368eaf000c3b9474380061d5a03ec00300f91d0616e8a1686270c4c0708b8489530ad44394495890a131c25442c985c623da163cab900921254079402b80060e3c1cd805d022204a43f7839d044a21940fc82c9058e00ac03e473d849e14f239cc2e710e51946001858905e2099419e833f0676220c45b8807122a252c4c081c5018a131435583f50a26111c2e74551885a0b9c00682870c9a21ac2fa86f1005b266c2d7400d8aa2155c4c5400b8aa623c2001c00d0006002c016801480eb0ae4197832702c60bac4ae8651054100f649f898f0c5d00b639e802d001a000c005807507ee0ff435586d501a20f0401e804905722dec34d44ad849e1722114c4ad04511cde2568a4e899312b4264423b895a08ea39ac4ad14d1134625684d08e6312b44cf472d895a2732393c4ad173d02fe50f80be8cb312b432c454b895a152a390ca35017d0fbe1f780be8987130c05f4719971602fa14ec29d017d1c5625688fe8e0b12b447546f591da02fa07dc0fb017d188625686208cf71f6405f4411895a1042319c821017d130626080be8aeb15d405f41d983b202fa25ec4bd017d12ee25d80be83af075c05f44b9897202fa292c525017d148e29180be891b123405f44b7896e02fa263c4c7017d077625681dc8a5312b429444c5898a02fa25fc4bf017d122e24580be890b121405f4357895a0d5a265c4ad0995137e45f80be807b1cf40168297007a1b9c26187388727137c1e940758af21cf2039c26f0e4501ae2118be080770b64439403987260ef201bc049127d00b6006800b0006005438c802d0abe2eb2016c00d00ea01ac01b803900761c8439e807311de1c544c38bdf0e5a0aec006800b000616fc01e8727005a23ec024873507de02fc53e864f12a2234c33d403b801a000c00586850e3200ec01c872106160ac203ac7190e821c8403a803b00720ac418585df0e8501d603587410e4201cc38a82db0136160c38c803d007600dc006803900ea158c15882eb06161d0c39e873111de2f7c31985c70a26131452c80be8c671c143278af680eb2eb438c40738e32000c5648bac80d71c6403a807300d600ec00680030072002c492827505660bfc36343ad973a27921ccc2b905450c0e0518158817f02fc42a423582b6243a05fc0bf12b6211205fc0bf10a903be2c180ee832f0b9c21686f481f30b9427a8b6a817f08d442b875f108a03e43d98739032e0b9c16d82e50fee1df43f1879902f218cc05f843b086a27045fd84ff075902fe09b80bf1815065e3af804906ae03e43d9823510ae248404d8827101a1cdc0cb87cb06060974439885913561914326864b10d615f42ef88b70c3217c43788acd0b5a04fc0798b65019227443a6867c832f03e43d9875f0fee012411a88571242211404d8827101a1cdc4c3883b032e10b421184290efa0e6442c857d0bbe098430986fd12ba03cc09f80c501961cfc3f18889152e193443589e30bea1bc412988dd16ca0d1c1614399908a05e45484197908a261c41d83c1046a215c49080f90f66026c5b986f5082a177c34a87e310b20bfc0cb43038ebe211407c87b30f962dd41f1883a846b1fdc3af80f90f66211449088fb109a08d41cc87cb130e055441d87e307820c0c20a4399908a03e43d9875f11f6213411a804906ae248452d883b07ee21cc326861901e603141f883bf0bea03e43d988fb109a0f54181c421073108d642282350605296e3af80f90f6624840ef83e3139e108418148a18b1e22824ffc08506c127c617f827505991a9e4c78ae68c6701bc39c86a6858719f44368a95030a18cc474422997a61cfc17f82750fda188406d8173128104ae43d82290a7902fe05f81250146044409580c10fde009c161832a824b04943ff49ed865e0ca412b8756860703e43d985b9160216f418187e30a120b5c3cc49e98b0227c21ccc3990b7124863af80f905761eca474c25f05b60a02353c05900ba01843ab86a718122482463c7d50ffe07e4093822081f303e43fb48a389ea27b21a5c2f706951e7e2c488c681df0b7c077472984de1ca21ccc5bd0a060c0a11ac43908660c0c5e589c082cb03340b280f081f30e644ff884d0f3e03b411a82eb01f21f2c15c8855160e15dc068804901e61844309888310e227a45bf826510ae) (q (ReplayFast.packedGroup 6 0x92412886bb07ce0edc1d6445f908e00f43ca82e50622093c3258875018e00f42e484de84d3122419f41b38aea25d41f7414d8e221f0c1088111101903de16d8868817319342fa81b280eb17bc143402380ea1d6c011828d052a02e407b402380ea1d6c46a803d0336008c07b8015169e2c4c504877910861e5421682e909f20d1424d86b70d6617d4378861707b1008e03a875b007a02e40df81b900460a3c421879504de13e4000858305be0d145d28af5084210b43788779029a04da0d9c961139e20da0c6c57d09ea093c28d85df1499053601e85af085a05d43bc4075829a210c26f814d10861fcc01e881f162609a43e38933039e117c425818d0366000403a8779106228dc4ec40758092099415c842d05c201d459d8245019a079c316862f0c6a220c43886ed0c3225541ed8be10b5e2ae41a184e51589117e13487c7057205344218b13007a177c579871b04de23441478aa9159e0ffe27a824f05d22d52134c14d10862c4c55389eb0e6a009c0508014829b053401e826907fe1e5422f8779085a11f44f587c7039e144223ec03d029a09a42be83ff0f2a117c3bc842d0b7e066c4b784ed0d6a2e5222fca09024229ca1ffc14d007a09a42df85a110de1acc37883ff16de23d2221c2b914410ffe2df803d0afa0ffc2d2802e87ff00f443786b30de213e42d08b6f0b5109a601e87f3109606cc0a6872f100a207c0c6800104d20bac18587c712660ae4132860912960f1432988710d6225a41a2894d09ee0682134c03d163e0c9c19482b9039e09145ed879504aa1d7c2ed85dd0b2e1cda0c6c8d1060a1ca42cd818c836715ec2c1871b11a20c14394818d864e17640c6820f137905363f9803d036615ec2be858310961c6c33d826f060a1c8c193814d065106ce3f9803d09da110c418819b01da15e41ff8345009225b435c86b70c6e19dc1af8363069e117c50e81b3051e09bc07b82690001117e01e85a116de14e441681e905721f1a221c03d085a0d141ed868d10ea10b45d982e10e36126c0cd88d0854f10b41538b7e87bf10b45d24269807a0b7c384879481ef09c41398014807b1fcc423803d0f5e11f421080f711aa09a44b08843106e0d141e083d30d1a21d41ef8229834e28ea07bc8470af2211c424803d0f5e1d6c1ff857708fa10841148779100a207c2a2845f051a23444f5855f0aca09cc00087c70b6e244c05e84e10886005c20680f71086137c1ab8b0f0e6103de15c8049068a0f6c4b986870d221a3444185f710ea255455780f688bf1d6c4238849007a1ebc1ff85770a8a0124114847d0842066c013828b017a0284052845f10860d141ed86870d1a22dc314887506c60d7c47c849912da22e4297834f0a9a14cc43088ad07e9117e2bb84df09421cc4460840d1566117c0afc15f0651151623e8229174600f43d78849051e0a542af827104e616dc4898015094206e4286447d845200f43d78847109216e42de855f0b2215dc147828d08fa12842a2802710fa02f22a2c849007a1ebc42385bd0b72157c14685770942210c2c8847d0f2a066c4b08895106d0f46146887d0c3d08a601e87af108e21240908a37106217f40cd879507a216e42de855f0b2616442bb89a109c20a3c4e384a10eb62b3c1cf8843031615143e38b1f177e0c1c5fa82288a8b093c208c2b907d32cbc4b643d187a21f1c424843f086e271c423803d0f5e16442db84fd1086138409085fd0f2a093c2108831033615e41a2896d0d721adc31b85f507a60f0441b83fb128e1d6a1e8c849087e10dc4e38847007a1ebc2c885b709ae04844188a370af22a9c1368567159e0f441f487350e310f7e3ca8a0907bd09a601e87af11aa2c4c00a826915a10f7e1348544852309b41484269807a1ebc05c8ab4807b00f4423416784d21d0207bc0f701e6059c4cc428184be0b6414043af8e860b3a1d1c2e312c90b1e1278c0080e309ec03840c790861e54278891c806b0ee401a403d90921fcc01e884b10c20b1c4b0883707820e8c063884309be2304480896b09fa10444e340c78f2a24ac06343a3962e210c1a289e0858f212401e886110961d6c39e82c707461e5458b83ae8747068c1d18994858f1fcc1ef87c6807b1fcc01e82c70d5b0ebc3ad42c790860b1c4b088370b72164423e8795082706c444a42c7908610840638795104a000412f8961106e0f041a283d30d22193c0d589e10b2616444e3843f0ef20b1616c8286818f258441b83c103622cda01ec7f3106a108401e871b0b2a2c444d6891309fa1e544e3843708261de449e82e30f8e0974063875b12c220dc1e081a3135d031e3e382e304fe201440f8b9910e6193432586190bea17c450782c6807b20d416286ad0eb620d401e84050b2610dc2db88d30ef213840638794807b00f42db891309fa271a01ec7f3058a097c41a84210ab616442d989c7070210fc1ca82bb00921de425284ab13562054263819b02c61e5401e87cb0f8d0b1616b82d90f2a1de428288d317920b142c889c68d5b258441b83c109be162412f842101361cbc40f883b07aa0a1c343819b03461ab43ca84770a0a234c25585930b220e544e3483b8782162412f809b0c8a193434986ad0bea1bbc1e98a4708922d5a41ac8350b710a6614c84b4818f1cbc402881f018d20d658080010b2616444e3847d0702140c5e487950ef2) (ReplayFast.packedGroup 6 0x16f21aec82b10360d741d4c0730ea90d761ae856f0045057e1d485b9082e054c0af43a98586084c0af8460810f0ea41d383a5010d0d7641584571066163c1b4836706ca019c0328063120210842db84e106ba137c33f435d868a0e9c1d2835d0aa629ea22bc457105615e41d483a7074a04f440d83c1068a15ac4db445786d2018c033836506ce019433f84df105504ae563812a82cf0b740b344558ada19420e8c57103a1077e15b81de88a715bc29044518b06227a220c2bb14fd08b62c4822c828b16240a2434b8ada0d2a21ec56f169910ee04d86a0828315b40a0418d8ad2063221cc56f144910d627887ba88670adc323442f8ad22c521fec56d15b50fe62b6879e87ef0adc439400388e6000a1f7c46d00050f86238800287b311bc00143bb88d6000a1d5c475000505f60be800283030604001416f82de000a0b8c17100050dd62288002860310d400142c38866000a14dc469000505fe0bf800284c3119c001421b87f2000a10ac3bb0005084e2328002841f115c00141b388b2000a0c2c4530005060e22a800282f710ec00141798872000a0b6c43d000504fe2318002827b0fdc00140fb82f2000a063c07700da1c3205fc313129d02e625c82aa8117192c33a853e810f0f0455640738af201c61fe800280470ea41d383a500920d8433786930d760f842a98022807b0b94493402b85c6224a011c3a7075612ba00ac2f1017d000e3f980c7010e1f7c011884b0b360c144bb8003002a01c439181170f860c9a001c02b010e1f7c011884b060a166c0028003059623242ed400389ee00f401587790f5e0b9c03980870fbe031c0fc842d0046212c182800313aa058c201875b0172060c04580fb033606f4144884309da17ba07dc02b0ef200f41738073018e10b4001822509c2012400689aa8173166c5c84073810e1f7c06381f90046212c182859b00e61d7c2ed4073810e1f7c41080c68057021c3ef80231096166c063830512ee22c400a805d005602e407181f901f619b403e811100e61c8c09787af0ac6241401484ab0d5903ee04387df018e008c425859b060a25dc458801500ba00ac07181f904261fb2071c711043902e60b587d50f862ca2015c0870fbe008c425859b018e0c144bb88b1002a06e40de802b01f605d4549402b818e009c09f805d103a04dc09e802b01c5008e04387df018e1fcc01180b90ef104fe10787108047211c01187af01361fcc01e85df0afa021c3ef8003085a192417385cb0aaa155c366890b0f8e1bdc37886bd17a6193c34581c505120f640cd81ab0682210c431849481f7031c04387df00de00f42d0821504360b2c0898115002a110431340b9904205ac3ea87c306020c9a043c847007a000c01187af17d2201440f803d00461ebc16d85a1010e2dbc2d68583159a2d94397884b0136097c001867d02f6191432e88b7028a274454b8ad70c9619d4217884301721d6c0d983b9121102e6043884b007a16845b785830006207c402872f0092211c01187af0136097c16d8649163609844d588890852108c309862f0dfa04fc322886b01e62a5c32e86f1018a278c07b8253180a0c740b681c505d60ac43e3408789ee1ebc01e82db000602e43ad88890c8a220c04d87f3018e0b0c3bc87e30f8e2b044aa864d0c32160c40f88050e5e03ec211895d13c6021c0b6c8890c8a220c04d8ac10c9617c432686190cba097c4a181a9009203cc0c281e70192178c14d40fb89ee1ebc01e82db000602e43ad888910d61bc432685f501f6160c40f88050e5e05b42d742c389ee1ebc01e82db000602e43ad888910d61bc432685f501f6160c40f88050e5e10b446c816d89e6139429a8049141e2f8413182c2817300f442384f70f5e000c0b6842d0172264a07dc4f70f5e097c01e85830006192407d816d0eb505ee16d860311d105b63bc80c70fe605d457c87790fe605d43ab40fb807a000c27b87af04be160c324877905b6026c063881f100a1cbc58d88890fe610a421186450c9a192c43588830c3217c43788b650cfa1f8c3e3895515822b5c4e88045128603cc0648a9481c7031c09787ff06e9000e01e884700461ebc15d875b01c605d43bc82e7085a000c42181ab09da01d630d80748007211c01187af056a1f1c3f982bb0eb6038c0bd87ab000603ec2ba4003908e008c3d782b50f8e0aec3ad80e302ea1de401e842d05ce1fcc04d80c70b42000c3ef858312c220dc1e08a9b07aa2dbc34386930931038e3f9832f108e008c3d782b50f8e1fcc15d875b018e00f43e1825704aa05b406e830901c61ecc15882ad0fbe157c0ca858305b600540ee8b8512ea0fbc2bb84b90bb10fbe01187af007a16845b783ef108606ac50e44198d1a153443a84188a2313b45b540c7818e1ebc27bc023108d11f6376887105d210b4016403f807e079c02285ec88bf0774155445d84ca2dc21fdc231125d09260bd8632818f211c23e845f0f8e00f43ca82e50136201439780c7108611742df85df09ee25d41fd83ef049220da27bc03d09ea0b942ba824f16a91176425803d0f2a13d423e845f0f8e1fcc0d1855108ba1de224cc35106161bbc4e18447018a27ca227c275089d031e3ca81b1092200f417280c7068a1adc2fa85cd14a511f63ca81a3007a1d6c17283e7857609461278a8884930d4427a857d16d6146c5aa86eb1642))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c36c88830c6e090c01145ed82fe0ca22f5c27f17a21d822f3cbc70ec100562c480148a870ee42a141ff8b3a09ec0ff4407802616da1fcc3f9080e045a2f1c4850a1e12aa2e6c7f70525172e2a983c5034324340d0444d8b8a171c17c844c8b87066c4af45b3802616e204ac095064d167e0cc82e70fca13ee5b08b6508c513de468871a88db073c27b4387802626d44f5415f8f3611b426f815f0f3613ec09e8793070e1e742cf804901da1e5c4c688fb0f0a16e42e1816d0f0e0f4613683d082bf1e6c27d813d0b961e2c1c3879d0b3e03b42af858f002616442c985b30f2e1e4447d83910f0a0a3c146815f004e21f41f080fb0179172e1c3879d0b960e1c2db879c88db0e1c3ce846d0b6e0e1c3ce846d0b9716442c984170f2111b63cd84fb027a1e4c1a883870f3a1384236886100261e5c4a6888512f511b6270879b09f604f43c9846d0f2e11e44d1446d870e1e7423682c30b7111b627e8b8c870f13ec3cd878b0b3e03b409e87930b96137c1a8804908da1b9c3c385cd0f0a2b2c09083868b9b15bc1e085a10f1a1c3c13f82bb14d6031406780cb0e7e1e245d3825f0876264c4d8847f0c9610a4211850508c617c43a645cb8f2e13b43cd898d027a1e4c2cf80ed009223ec3c285c30f0e15dc596829d0b962dfc3468875139625b22e5c7850ece2c0c55345c387822cc22ddc3dd0dce1c8228ac57f0a2a22f21e3c351078e0f9421c846b019e2e222cfc74700e61e6a2abc30b0bb617742af8597138a14a227dc5790f3511b62bb879a80370b7c28886eb0dee1bc432086b300350b5616a890680c7213c21089350b750106236806306590076028834700820072236c18106590ff61a8851b09f50e761a88081164d02860508aa68023140c27e801086f324a40d38a8a86e70e1454e830988d62e22162c3090fcd06a612f82c482fb210452c87dc82df05f40b7807c829b111c1ec4129890a129a078c1f103da11ba042c0f1010a03ca092c46d1445045e1328ac105e20fe41fe8981089a145c23686a481c71e8402dc05b0ed5031e2d082db05ce1a7c3f4801f0f0502660d4899480df2c4c51b8bd715a21a12010c27d075e045c03e401f80de007c1b9837d03fa21fc063868500ba038c01380210132049409485570ec904a6037801f06e60df443f868503fa017407181b90f721ffc27f89a4824b04a43f7409980de007c1b9837d10fe1a140fe805d01c6009c2e5401f8b8605342e68125003e08e42cf8115101a016402e8379075d007e0378061026a044c0888685004e0e7400f822503f20e4404c807c8b9b170c2e5c0fb16c5170e0bd8301047113de04d89a8884f0114601440b827a0fb2040c51b0d762aac040897f09690eee22383b507750e261858231047e280413085dc870f131c4f58aa716261b840df84d1079a02f20e8c07f03a1020e1ec838f0005006e45b865d05be15f42ef84f1034e093c5868b2517c60e244c28aaf070e126c55185550aa6020c54b801b028a21ec03484f70b96109c2e1840a8b97042408584b886ef12141bb84aa8b9305c40c087c30efa0c9a2bac171030201f22abc0fd0206086c19482ff01d5151e0e78049006e28cc49681a5048e09341d94545856209dc0ee44a58b062232219c821064e06043a143e3827a0d520a7cbd3029e1cfa1eac2c302f229221b3c26d0acd0bb62808b80850f026c12f82830c8a220c560898108660f8c1768085810a11ca09dc3510abe1aec5c98abb0969004e143813b037e0d9c00985930b22157c14785790b7a105c008816d00e202f21d4c2b915e504ee00985bd0ab604ec25283950bf104ee2a28367002616f4143819b10c2131c09d828582f20ea209dc5950002097c21082bb050a1914326864b110618642fa85f1144201244ae80f303ca0f54507813b03920cd22a2c0130b7a05e455b452f80e61d22290c575027a1c8201fcbf70e9d008e011803e82cf008c0b345058046274227bc0230e810a9601182a48863008c21844cf80462b0a0d0c023034112e6011886c83a3008c0e84031804600c200cc02300310bee01182fa8067008c0194069804601a218ec023063912be01184ce85fb008c17e4499804619ca23ac02315e111ce01189e288e3008c558446f804623121b6c02306d911b601185e688d7008c333446980461a0a233c0230bd5119601185fe88c7008c33e4459804617b220ec0230cc5106e011899c8663008c19843b3804626621d3c2af055a0c1c1b243678026105c1d943658316077219cc1810f55004e2c88593050e12842818011002629e42bb8a0c80270a1c2c985910a060024009850504fe0702143c5930b22165438d836504be0d9c1d385030a0a0ce43c881a3049e0a1c1d4c073144d0a1e15d8a83050d0e9e2c985910ab612ac2de839512890e961278ae681b70ab406d86f486d318a433043678766156c2c98935119d0d962c985910ab6236c53c88cf14250ce62c985910b2a156c00880130012195419c82d7095614143c8435d80ee204a043c0b301761e2c50486c680cf2bcc3de4065883610742b34023804620aa031c17100f9008e1b4836706ca019c03280630af2008c4118087027a2eda043c35d105e0e9c1d28087068a151c2768a7a804715dc2638457103615bc01184df010e208a011c02307510d761ae882b08af04f42bc441782f2) (q (ReplayFast.packedGroup 6 0x16e4333877b0f92214421681168ccf0d1452142478a16091a2ddc7fd0af2115c03888410a161d9433385bb048f09b430184d1048e29c22ddc04907821f442dd82b901a22dec42946678a160a3c14a827303721a1220cc7fd0bbe1ef409e87f1083216ec3fa46578dca0f541cec5910cad00d61a2803484132bf401f42058ad20e720afc20902bd0106102804086330c640af4663840a2d422f1c2050bc517262e4815e803f007c0af42ed85da057a330ca3102bd10ce219815e86bb08141ae465f904a057a32cca6102bd055e0ab815e87a308141e8407b840a01ea32bcae902bd1956410815e8ca3081443e4441840a1102323c20517d918ce1028bf28c4f259c0af461f950a057a293c2050a4d186e440815e8c2f22bc0af460f92ee057a08cc205023118263ed815e8bff2b7c0af45e9840a298a2e0c7c102bd167e3e1815e8ab31ecc0af454793de057a287c91102bd016602c815e80af015c0af4217842e057a108c21102bd095612a815e83fb07f40af450d840a143a27fc4ff02bd1426102850c80bb01740af41fb83f6057a0e1c2050385070610281c084b3081412c42238446057a110c22102bd0186030815e8a0f141c0af43c98a12057a10fc21f02bd0896112815e837306e40af41bd837a057a12bc25702bd09361a886930d761bbc2e084b4848f07642ba41a585fe196207ac1cf009200dc2a38a33125a0694405824d048e179407a8458877b0904294426b88ee156204fc26b02120f2404f869d07c90e3e00183d9071e0ef2117c22f02bd07e60fc815e8b0b052c374421d843a057a234c58515a9031e06387fc889f183c23442098f860caa103c2df0b0609940e7894b0ca6195c32f86ed0be20af42d78209040e0782203c7d316022f341ea407786ae0fca020c077061e0d740204319918216e41618b1885ab20fc41c8319080d08fe376859e8327113c5de82d5047e064c0ee45e197ba13422e5c24f1685163e3d58326850b0a143b04555830a228221ac18311410f4e21a887717f90a16142858f0eb90a1614283d31452057a1e9c2850af204f43ac85b90abe104c3a4828d03362252142c579068a04f43ac83c10842155414283d315d21a340af88750451163e2d98bcd0aab0b0c0bc80de8a73138427a84ab037706ec0af450b9412057a0e4c1c903c5140616189be89a7238438d449b81a203ca229c4df0fe911261618179143100f627a803d127506d60da815e887b2c4c46a841f07fb283414a43ad857215e41aa8049075a156c2af8591051a066c2c781e514a218ba0f2c1e503d2071412284c5102e0c9a1d6c4910b72244c2db8421068a0b0c14d83db13a60cbc3488501048a18dc52f81e88733093c5ac43838bd2057a117c01311a505f62498576822f000417081170bbe0e64420411780020b842c1826511361bac37888830cba22dc54c868b0d660afc4e7810b108205f415c84df022e142c41c41f585d21a3a0f6c47f09a5022604489fe82bb02e43da412b84ca0bc448f410d8902072443140b9821a137c05c87b90f4a1e9c38987b100e6126c3a4857d0bbe13b40248579027a1eb40ae8419054e0d142fe84210852108c3b486950ce21b4437e80fb06c60ed41dc83e1088e248c067812a821b02e43dc810d0f6215e409e87ad12fa17f435e410d81721ee40f688290f5a112c0398749021a1edc2ef858706a215f428d85690f4a1e9c38980490dce0eb450287a1018a0e7439f85ff06820d0c1a387a3116a12d435e86bf03e907b608687b701721ee42ef857d151a1c0c34086ef0b950436039874901721ee428d85690f4a1e9c3898579027a1eb41a883c100921b9c3d081550f4616240f68439087a0ff4229869905ea18a43218b5f06be12d42178b9d07060ee41a381c90bfe155423784650bc2043404f41ed80e61d242bc813d0f5a1b9c3d080b90f721e940aa87a300920d4428d85690f4e1c4c224844b075a17fc25a86c50d7a1b0c321867716be0d7c1c183b906820d1c35f81f50e0207b20fac0730e92032c389841b018a02e43dc85890a361e9c17582f3055a11bc0fa856304f209dc26984e10d8221e40af41ed8196106c2c4851b14b214cc29c81f5044e08bc2ba81ed0c071f2c0af41f588de07d424c45ff818a1e9c0e281c9039a0abc158827904ee1eac360807f002e12621d6c04906a2146c2b48aab138629d43378699039a2d7c1af864307060ee41d645cf8b120bc451088ab0b9d172e41487ac8aaf05b4580400b868a15f42ef84ed00160dba297c34510e21ac44b485cb07a502e605c852e89871f640af40b98af21e9426187a10172137c2ab8261152102e63d284c30f420c2c09e87ad0f6217f4338804913fa0d442ff85dd0bb615dc2af80b88bff1e9426187a1027a1eb43d88261036628043e1815f034e2252261c297178a130a2fec87112c5151614b85ba898704f43d686e7027a1eb414b83e309861ec41a280d107820124344453b8a8a2b4a24dc7b70af204f43d683c1068a14ec21082c302f20f4c55b8a130d1a2ebc57488750936069c0af453b8af204f43d683c10f6e2f543468875045229140af4035809227f401a8362877715f437886d30dfe16a429d85c508420eea2f7c6ff0de215b417885df13ae16a4223842107b110661e0834507a610641b740238a36073c2b884f5049e063429e82f705f2) (ReplayFast.packedGroup 6 0x1ff403b8a5710a501de44180fb10ba007c14b806f0f72148414f81cf08da0bac16380c501a2057c420820f027a01da053c06f0f72217400f8297014e214c0eb80c7085a0fdc326864b10d614842fa85f10de2073c5198a030a6a00b20ebc85f03ae08ba053c0a70c9a192c43a85f500de295c3dc40a780de1ee4302801f8fa2029c42e801f00de1ee41a9885f018e2f9c1c18023085a15e41c4814f0fd10e2603787b900e204f43b2884105760f0420a4353803e21843fe8579075a180a00fc3530eca0e2401187fd01f6007c4c88329065e0bfc3d5808d012e04dc09a83b386060f8200fc24f00de1ee415d81a310be19a4541801e8713075c1c3c76506a701cc42e430784be160c01e423f8dda0432053c85d0ffa029c01187d100de1ee411f885f018e01cc3b282bb0706093c59a42f7952a23a211fc86102da16e2053c0a70fa1075e03782c90f71029e03787b903ae217c053885300eb06ac27682e7085a01d2053c1d710be21743fe812100de1ee42bc84df014e000412f85830c9201bc3dc82bb00e21d9211cc2e710ce08fa0ebc1d70026244c2dc8bcd058608e20ebc85310ba1ff403787b90356075c47d876483af25840eb80ce851703ec011428182f21982037c85d00de01cc3b2406f90ba0a0442987fd08ae15dc26f884107f20e1c037885e8503217403381a708ae075e44a884080df019c27a8577029e01cc22b800110820c642c18bbb00462a9c0378bd917ae2cb40eb42098e3606ac140419385c223ca011c0230efd029e13a82ff17a61cfc31082cb014e25020aac271132d046623386a8821b16b410084fa81eb05fc2ac40a5890a004c4f58aa706ce02943fb40cf8c06100c1838255064d010602482b9137203d2011c0730e8a008c3c0876f08ae01042bb8b2d041208bc1c38155049e02e41a980008083137c3bd876f008202e4033824f034e13c422b80730eee1d141e8804916821daa020c4df0219008e08c877b09be033c05c80670046177c3b7878308ae01042bc807304121cb455f830b01d20e2413c4023819e02e4033802300e615e409e82090eee1c141e0835103261cb400080c50fae03ba011c0cf0172019c27a824f0ee21c2c3c185690a361dbc29e84570d9e1ddc03987450046038c1a88080805f177c0174119819e02e403381a7049e1dc438580730e8a012408c81e3101e07143b782b901c6053c55f800100361e0a08cc0cf0172019c31786b10451033e067810d8ef601cc47d8744819f01cc3b7874509be033c2bc80490576026c09e87770e4e0d44535830b018a0a2a067c74509be1e0c2ef85790092146c15d809b0ee21c2c09e87770e4e0d44502808114d60814308862d019e0d1c4ae84cf0133092c23940119622046400840238a3615b42be81cf057214f45ad80230d9e1b6417b80670d76226432786370172043404c842707650a262be88ac8493156413a8248803f0a244c981a3003e1fa220cc42d05ce0f6c44e83f687f70bc438d43f98dce1f421f5cb3d07ed0a1e15b8286875b0a6c2dc436f93ee1b7218cc2db05be019c05c4235960201ec588406d80da08d20c9c3eb03250bb65dc81dc85172b4c158828b0abe25e2145c30b0a7509e6007827908bd09362dc8913179a0b0c5244247848a22dc550832683cb1f3c0f2876284131c9c3a241e58dce20fa08bc3b90931021e1a280490c5e18d443886b10a5e25a430c8ad9155e2b8c21489b90971019e0f285790a1604f4043819b037606e43fa80670fe21fec36384ed12da28dc35b876f0bea2dfa033c06703ca16fc4308318810f019c0f2828d0abe0c6414682950af201c40f2808704e602f4014826f0e36158c09e850b0aee045c2c18bab041213b429c87f484131fc45dd876e83cb019c2e484c2822f1d8c2498a7680cf15e403883e30b76082408b845700ce12442bb81e5048e09343ac883f165a0eb20f2c50b052a0a3c470819b0372158c139871b06f61b5435582b90dce012422a862d03c9091e2dd857d00e2142c22b80670bbe13b4126834515de1ddc51b8b76841315e422b807104121f14126828f052a06e45644209822e115c1238aa6822f019c3fe86570ff615f408b87bd0af2276c09e876f09b61fc208bc0670ffa195c3fd8297041215b45f387eb007e2fdc2bc813d08321fc4214824d0bfa134c32986fd07f1019e08b87fd0fea137c0dd86570ff62f9c30f871b00ce2fdc2bc813d049a1fc2033caff0412019a08bc50b022e0a3c584829504e606e434d411788ae16ec145883900e6045c2bc428b8b76115c26f81bb0c3e27ac38d857900e2093414542d58bbe2bca145c75905aa1f142ef83a8849b16ec1e0824d0cae021c3fd876f17ce15f4216898906de1c6c30f87f4849b16ec08bc50b0ad604f41238117050a1d8c3a58a2f0e8a10b44e786870d161bc4005875d09be187c0e7824d11361c6a08bc13d048e09fc02481170ac6157c137828b0aee1c6c2c4823d01c62b2401483fb0f92136c24985b90b6e0b0c17644db8bbe13b415343fb845e12ac3e784e10bbe0a9a08bc28d033617fc08b86e70f9211e43334117851a009c0cd85ff0092142c2b583e3022e1954197871b07f608f43e486c90cce029423b8567098a136c595423d857203445084117851a066c2ff83e3027a03ec14d857504aa10cc19382eb047a090426284770ab6))) (q (ReplayFast.packedGroup 6 0x2243f8813d05120fcc3928099030502261a886ef173a301c04489e506110bb6039874f0092003c3d28b830c2603cc062895d0dfa19c434a86bd0ff6070c1ab809b0fd61c7c58d8b730fa60a243f882af06a22d7c3778b9d180e02245914289827a05241f9851b05110b3e43888a50b86263a157c72505ba09d418a80ac8503092c30888b717f1092e0248ae512b90816125825305f611cc50a84e912b902661eb857d0a36026c063823f13d22dcc45b86130c5e1b4421485c50b8e25740a581c904a602620e4ca33090615040e683b908dd02b605685668387062c22940ad815a0b3a0c7c48b09d6007c262818306a9062e01f800f11f61e920a4c183062a045e16e851481870d4446e876d085d00a622b87f0801f003c01f8067022e00a413689eb01861fd40a4848d031e062c5df804904520d1435b86770bea0d7c5ea834f077e13141b3824109a62cfc18f4149804e070a061c00f09bd00a600784530052066c01f8afd00ce13c42f483e88053019c0148633007e2bf403385e9018500a608b800f098e04a424a8029072d045e14a803f154e2bf4033819b0bd2233414782710d8e06fc061c7f509e20fa2055caa713d609b42f0404d803e0ef428a400f8186072401f8bf7009a004c102845701561fc42a2800f0f7901360e480c3007e2fdc026845701561fc42a287bd16261342026c0670ff613d406181c906ae00fc2ae857b05ba129426186471492052408b85af036e108402641b78306102a026c19b0702072401f804900ce17a406187eb0fe21c541e08351025e18ec3378577041a0d8425084a3009a2a1a055c03f08ae1fc42a287bd04da2bfc2bb81bf036e127c5528567079e02ac45982af06360a02102c0130b66244c5e682ed149107262bc8373027a1fc40e485df0aee1fec1268b2c801f13440078007017907261a8803f0092019c2f485690a361fac38f8587040a02041a0834506860d1c31686cf0fea14f427084f509ce1fec00985b5080e0f540b685b1013e066c0e484b886e700fc02480670bd2146c1ab87bd15fa073c373837914661fc43fa862d11061aec45b8899088619e422a80c50fa60bac2a6813d04de0fc41f9855d079a111c10782cf086e2a3449c85df0b661fea0a4c0670de21a2c37586bb0d260e642bc813d0fe21c541e0835108720f945ce814906e5045e08b85e90b4204840ae844113d62bf2097c3510d261aec5ce83c6822f1684076862d0c5e18d434986bb0dda19dc5b580490242057426f812f0a46144c0af801f0af60b742d587d30a6206241b18347022d057e22381830dde1fc208bc62f0dda2dac31686bb02ba03b43f584df06ae04bc02485230a26147408b87f1027a060c1f6855d003d045e31a86770c5a2d7c08b815e8a47115c3f88715168d110602480ed1286079c0cd84df025f07140e787bd04da2efc1578aff0af204f4537412181da11045c185270346239205ec1210179046e090811a823b048408e4023825e008a09ac135004504c6098802282db05b4011417b82f6008a180c301004505ae0b5802280b30164011405d80ba008a096c12d004502d605a8022817702ec011417782ee008a0b9c173004502be0578022816702cc01140b7816e008a030c0610045017e02f8022887f10fc0114115822a008a088c1110045049e09380228227044c011431f8b7e0c7a191c5bf064514862df852a88c316fc230401f8bae007a28ac5db003d14062ec801e89f7177400f41b38366007a275c523003d0c5e18b801e861f0c3c00f430d861a007a18dc31b003d136e292801e860b0c1400f430b8616007a269c5d3003d0c5618a801e8987166400f44a58b2e007a16ec59b003d03c616e80f0810f0ae404343bb8bbe0eea24cc5830bdd0f1e2b783c6814f0ad40534373953e0dca09dc56f027502062b58080810b2a04042444d8ada1132241c4e50a290f7e17483de807b177c01e424d802609320afc56f02bd0cde19b848288db15a42e7409f8196027a1bcc24f06f1119e16d84a4832b06545dc445f856e1ce21c3c58b070d05462b78b4480db054403644558ae2229a21bc5650b9910d62b489de806f0ae401b414185f2050220fc2b508d9055e13d815685a3019c168408f80ce0e2201cc08f007102a607580a914c90fe63e683f902b908fe433823e880707f41654185830a007a04ac26d0a6e025415640638ff2068c38d81a90c9a17d400f840310c210d42aa883d112a018c4e7440383461c6c42d842d09ea2d2a1fcc25d17de068c12786fa8307060c00f43d182ba1f345e38872875b183401143898a16107c32c8afb051d04de09b8022870f13ac5e0438380921d821a9cafb141a0d4a01dc8070f1e00ea1b6c8d111aa28321a9c9f90d9504ce0998022807b15f40d1803c86230b7c38d40f1841a082c02980f085db10dc01142c385ca0c420fbcb7f0f89043615e82bf03ee042c08642a9858628fa14fc1ef03e212e2140c2a905d9075e161817913a505d61e0800d1361057e1a8882682b7193c0d4410d86da18e2015c22907a61ae438d864f0056155c01140fb82ea008a063c6450dd6043203bc39d050214042dc406f90060b4c165815b0151007e00f806f0f720ad403b8386814f1bdc327887280ef029c03b885f10c226442dc4077803e01bc3dc80c707ee192c43a85f10c9a17d432280a70046) (q (ReplayFast.packedGroup 6 0x192c2f8864d0bea186421680fb1012273c41c89610eba01241258a0f13722ae401680330a6a079a07dc06f10a201ec3d8806d1786033e173842d16e5033645b824512a501b6036807b0f62213c15d829c80db01b403d87b103461fd414580cf019a01b403d87b100de21442ef8307179e1f82067c84f0fea01b403d87b10346032412787e112a2192c2f8807312861d72066c07b0f6203f43ae806d019a1f2415b825d00de2144172828310d61bc403d87b100de03e442840cd80f62f0c3e480fd109e1d7403d87b100de214403682e504ba0a0c43586f10c9a17d43fa828b0e6613d4016842101921f841438839027a03ea064c28b060a0ca2061c32f06520c3c2cf40718222030a036c84f05361fd43f080d10516180c3e4806f10a201ec3d882db0b06097c404873305d6033c2ef806d0eba0adc14383f70c16269c41c864510d603240668423085204f432e84af093101b6038832f00da167a067c28b061e033a14dc7f504f70a2c32a41df860a1454195814f8366167a037c06f0fe900a613d8028825f045406581350e86085c16540538856014c1a18385076e1a2c1c5409f86a2026c04f825f07820a0c4d886450c9a1094215812f170e17d420d834711b901de182850080df01ec3d880fd0eba0aec03b81a300de094207ec073109d033e2cf832e80df01ec3d8806f05762f0c3ae80cf029e052a037c84f00f61ec403789610eba01dc0a581a3049e2c0421086a680df0a6c03d87b1107201dc0a5866305c62c042ca8421087e26fc26c89f100de1f2407e875d025b077c4e740fd82e61a5c194823304b2024407e80b5015e04b45f2837a80ef0a6c1ce83c9137e164c03b42d382da16f214dca2d0536105c4df429d80e61d7214dc5930b6d09860c2815e846b165411a41f58c060ce4068404b8122012a03dc07b109d0646137828c82f30c2c04a41598c0605ac0bb859f0b1d0346193832904aa15d203dc06708ae01cc2bb8b2d00f62a9c4f5829d004e194434d407b8fea01ec428806700e61d742bc845710721f2415c80d10bbe0564193832906ba09843b984fa81a31fd4039875d0f920ae422b883900f6214403384f5078203440ac81f505160ca20acc2eb060a1f8416f82a281a31fd4039875d08ae20e43e480d10572239c03d885100ce13d41278579009215dc59683e30afa0a9c0c5828b06ba0ca41758233149a232c1918513038a234447084c503222e8203dc7f500ce0aa4039807b0b722c042de855f0b220a3c4df8391073e048414580b307c2056409a407b8af21fd41548179137e16442db84d5059e01cc0b6806705360ca4197807b06ba08cc033832304da0482167c01f027e15e2146c2dd062e0a32166c1830a2904a624281290a1a13ac25284bf04220d52157c30b06590a360fc82cc8513016402e87430c1e1b5c13e8113075d093608981328423060c00f420581ae0c220e9c6530d7a2da20e4c3050a29070e43886ed0059062e145832e82eb0c3c186807c81d7040c07e821b01d5057e185851482a3130c2528a18829b0c4442d414b8e360b5c0ae4121851a0a3c3288027017903ee0c183d88197016409a40c3826a0844165400f801e1fe204cc1ab12362522044c57d0a362a3450a814b0a0a072201fc1d308e500a60fd8157022a0b4a007c00f0f4a00a40398b82805300a42ad818b0fea003c3d2803f00e61d3c0908577093a16da01fc03f001e1e9404487fb01321c943ba800f01322b7402487a503860d5c014856108ee026c3f5871f01f6032c28d857d01861fc409e83f107da031422380f309d21712061c51b050201241a886e7018605445028a6b040a0d1c14440cb8092003c3d281c306ae00a42b0855b013606dc3f883510dce29ac06587bc81f7003c3d281c306ae062c3fa8029090e15842ad809b0bbe16940db804d0fe2111c58e40998092003c3d281c306ae00a42b0855b08ee026c04c85df036e1fc41e083510dce10ec53587bd0fa6032e06283150a95026600787a503161fd401484870ab6070c3f5871f0132031c026869302bd00a60c587f5049a00a2044c18b045e1fd2014c00f01122fac3de87fb0052032c376800f0f4a09740e1809b0fd61c7c1e0835101f6146c2be85df1482281452a8acd11be181a07dc00f0f4a09741e089c903861b9c3a780fb039e0d4457080d701aa032c438886701361fac38f814d02be1a7434c865b0c6e190c2478c05180e116417b82fc829b01c41ec8421139d032e0e181cf06ae003c3d2809b0ca61af434a86fd091e107c17580c501961fc41a886ef086a12d422381498a2613ea065c13d07e6111c0c1851b0afa2de2044c7fb03860d5c00787a500e61d3c5c180490112177c06586bd0d2a184c338815f01e603140a4813d07e505263fd85df01361fac3f882af07820d445af8b9d0a660edc1e38174819701cc00787a51706219c4c987d304ea0b7418a8149015902260c587f500e61d3c024800f0f4a2e0c14b87fb0386026c3f5871f0112219c4388197047e264c0358725059e168c2d38421085205343f882af06a2237428d8a6b068e281414080cb0836081421782899366133a0a6c049052e026c09e81490a360a041dd82050c2a22ec0b1814c811301cc3a78049001e1e945c187fb03860d5c04d87eb0e3e1af434a86130ce21bf44ae80f30496031417684290846) (ReplayFast.packedGroup 6 0x1c6c0ae800f02fe00b410486450c96220c32e88750076180c3e6403b80160054047815d04be2044016803305e200ec04c4015801e002c068827b002901c6145806f032100560058033001e034400a815900ce02e4095802d0e361a8c18c802f111d01be038859e802b00543e6800f001607d200ac00f01a20a2c0058655002900d609b813300c201740898115143202fc36540158e360994019812b0afa177c5208af3005a15b439d88110ec2003c068828b099a03b41a283dd002a00d4560865310e21ac430e40158066177c579802d04ca15b42be866f0ce219dc00a806f04d5053e0b68a2a81a3002c007814f086603443cc8654829f1c6c09582e100661624016814f025613b4016412b81fa002c16b80eb82ba019c42d839d089228aa01dc02d09de138c12f82d90066162400582f1007604ac11580ea827306e405d8292805701840154121817604da086cab915020d2c0b2846e81d7061c08640bf8b3a055a04ac2530a8500be445851080572db4144401b80fa07e4165400b805a00cc007801b034e00ac2be85df08ae06b4145818b06520d741198259011a025c50e800b05be108438d813507c20454230402b805a093c0d3801b012a00bc0ae845700e603f402482290d7218dc0f181c500561f3c1368a711186194457f402b803600bc0ae802d04521adc2fa807308ae0254015812112c609b43e2402f803600bc0e440958036093c01681a709e201cc176402f803600ac16480ea8057003c145816d05a62c042dc85910a1225c40e8401b8e762044019800f005a13c4015857d0bbe02540ae802f034e093c114801b099a287435786b70d661c6c17488b70cee1bc4369828b159a16a445185cb12b2108421183b50772144c43d846308d604e433580bf032a1f345e982ff098207641928a3d00fa023409b41958ada11c44eb40bf806600b4223844b07de20f4199821b070627f204ac1b105ca2872015c00f10b602fc266802b02ba084c3e689eb154e02543288027032a13043654213849e00b401981a7001e13c414b81e708221d820f3c1e7046a17b2015c02d04521ae432781a710b6003c47d80fd00560e8c20981a917de056e41e8a0b0e3500ae007817f00561f345e78329065e1eac04b808d058900ae01682b504ba00aa05fc85b005a0d144088033001e13c428d8479129a1abc35b86b30d7617d43698a0712fa071441e824f110e14fc3e683b717a61c6c1c380bf04da253c5ea83db02420f0c21840bf805a13c44a686b90c6e093c01984790d5e1aec21786b30da6146c29f835b101e221c3e6897d107a281c0e2800f02ba056c2f5828b043602fa0cac033032a09042c8852083cf05fc2f6832f06ba08cc191415b849e00b40d384f102ba0b8c0f3863d041607ac00783f902b61c6c2ca89f083cf21ac36d41d1873e0b120d5c3c103cd056e01681b11692056c35c4127824e0b2a080c0af0043095c2cf825502220084080802281330b640d5809b056a08dc4aa81c70132125c3a9834908f60432026c40d009905be17581d102e901de16e807682a70c9c197817702e904fe16e830500ee1454194832702a61dca057c0b5015e1b2a080c05d0d9502a605b8aa681230aac5da82b08067003c0198861042605d40c0832f04ae065410885b71226142426b82b701220914187830b060a0bac016871b0f9a20f413280a9057205bc14240a990c208442dc801f0152111c09f88fd02020a12109c861065209f427d82130b710b160b68137076604d215bc03310c216e40ca82ce825b20f40ae812d0f99076e164815c80c7018c0ae41958b6e244c26a8508819706540ed405980b2032c156c303026d09f6194832702e21dca08dc2cb04fa046a14ec0dd058a077413bc27705590646145832a831f1294275850082c305fc08bc30b0651021e0d981608097099408682ef08dd00ce025802d0066216c216818f009600cc42d8087001e00b408b871b09da160c170814f885a2d9a08bc305032215d4195814f022d00ce025802d0066019c0398577035a124c07e403382ba00cc0e4c073076203f2019c04b02ba00cc0ae804b001e021c14e81c90f9d0a7601688fb0096003c3b1865f0e360b6415a802d12c2189441f41c986160342071c2dd0391021e0ae80750059012e007804b010e09fc0bc80e2810f0a740ae82b7010e216a15bc15d056e0b5e47d802c856f057414e808701d701cc07e4087801e00b4064871b04521ae43278bb080970a74007802d052e0adc16b804b0ec20ae4016885b09f2069c39d88110092021c525404b851602dc14a818b0652194422d804b01d50b5e039845705ad0bb620880fc85af093c27881a7082222543ac42b782ba0a74007802d056a03241e9871a853b003c061c28b018506860ac87ce81db20f4076840100920d142fe86950ce21b741b1844703410a6e2528528850f05643a5428380ce023c3b041e795da16ba0d6c42d031f0ba41ef854f031d05be27881a704521acc3698895107a060c10d82110a2a144c120853f02de06861da8002831f13e41a28393174903f6142876281f712940c7407b85ba00a2037c6b110e2154c1e281ad034101b63438b33088e057c27d8513027500b6036807b0f6201bc428802d0067068c27a8550805b00b40fa87f4805b213c03d87b10f9201b4037885105ce2f0c439886b0de2)))) (q (q (ReplayFast.packedGroup 6 0xe42d8019003e090438d8583002a10b4003808f09ea05340bf81c906e20df426183cf0a1a069c0018099107a0d040d5401f800e006442d87cd03921d8415c8033003e011401c8047088a0e6c1ca82130132066c0dd824f08fa2b9a023c7cd000e011421682b9039200f41f0815105ba0e441c6871b0426026417081c303360e940dd4045888e060c41e836f16fd00e60c0857502ea136c27d401f8066001c00c87cd0ec20ae442d81c906e20df42618185079e007c28a81a709b60bac182830f02ea1c6c07382e1054620f41e583f502aa12dc101833b0252015c2cf821c8067001c00c80430066001c0e0828b008a060c20083ab00720ab409a40458392001c021828b07c200f401c8151026a04dc1c8838d0146069c04c40438516130c0c283010a2a0f840ba809703150066003885b0f9a0574022817f003210b41738043095219342fa89cf107a060c10d83d901061112021c85b02ba0064173842d0136001c3e688110e76101426181850a2a0c140ba871b00fe160c15a84a908ce269c322864b0a6a13d427284f3110619742f889550232012a019c17b02a2286427580fb031e084418680ca803301943e6815d04ba001c408873b056a00cc27a82e50346093c161864d0c9617c431f82c7023207a410681c50396010c02380fb14320e0400c80550bf617941e280d30be6050c3d4403d800e007c28a803d07c10196022817f02ba001c3e684c3030a0c0400f83e10a260ed406184f5049e022c161405d830a0c041ec40458f9a057412e88110e761d842f38045085a0b9c22f80cf032e10644e4826310d618bc1a183470a9e0f0c37885af0a6a139408c84b8808b05743b085e7000e04fc38d82db1112192c2f88245006500f62758175042a2862019c0c3000f001c011c0130552053c2db40078f9a15b4408873b10b600f40038241011e1c6c0a6826505e2005421685df09ea093c07784511546260c37581070216147c45b8a66802b02dc0224007807a216c3e681c90ec20ae408680070bbe008c0dd822b002a026421683410229008e42d85df0e360bc4132814d09ea0504481840908a1005601e87f90516001c3b08049021a1c6c42d857d0f9a07240dd822b03aa0264111834103d6086400a817b0cca286401184dd020a00cc26240158516005402e4007821a1f343b082b9007a216c3fc88110e7610140a08065000e138404a40658f9a1d8415c810d080a0504024871b007a1fe4145800701fe28440628065047a20f2032c30100ba28f413880bb033e07241ba83cb00ca0fd409a84bb042e08da02ec235026e017457d40ff837603fa0a0c85b0bbe1c6c17882650afa204439d814d09ea093c0778b0d08a22a8c37583b70772050428b88b70dc5001e0dd8006821b1d8401e885b0afa1f34408873b0392043421685df022a0d0410980950b52245c5f0411580920ae41ed86870d221a341a585f70c52092c24d8ab9115104363b087f9007a1f3415c885b0afa0a2c2ef88d1022a093c27a819b034e250c0c388970c5d02562ef842d057215f42b685a9054e2bbc45286eb0686184c36886fd06960254086403d90b615f43e688110e76057412e82b5007a1c6c16d82f10bbe031c32489a7110619744c9842302d9059601a8165015e07ec0da821e807b1fe40ae87cd056a09742be85df0c920a2c01e8654810b0314042416d88522454435831d13f5040e009891281630b8c4394093802605b42dc40038306086c1c7808300060f64049844502060df433281f8804b23540ab80b1004907060e482dd04de0c1416680ac833f09cc0598234830f02cc12641778aea04aa0b5c28b07b2016614581b300b2167c0ba81908233071c0cf81e0805315741e68029067902562be836b09ca145c2348095089a0be408c416584ae1d0c03741338602006a097c34d0382061a08ac2d102c9009614a81270dad006e08a812f02ee05ac3a1801a800f072404c837d06e200941a682250446001c12a820281a3004c06840db8e3a036a076c0ed02662af2095c2dd03bd0346068812b06fd0086010821e848b068c59c402f805e1952005c269001504a6094800a84830db4005423786a6002a052c0a500150046008800a807700ec19b415582aa002a0dec1bd001508d630b800a8467182400541bb8376002a117c22f001508ae4f3800a845310f400542218c3e002a0dac1b50015084e29c800a841317fc00541f98bc6002a0facbcd0015004e009800a83ab0ddc00541d18522002a0e4c485001503fe07f800a837f137c00541b98fee002a0d8c5f9001506b6313800a834f283400541959032002a0c3c5b10015059630d800a82af2c4c005414f926a002a099c4ff001504ae27e800a824f06fc00540ed8a0e002a068c503001502fe253800a813312ac005407d8912002a03ac4c304c1011600588d507f900ee248800a80670d3c160836906bd00be0b581770b3e1d0c03e81f9024e0882016c62b08ca011412981d4802b142c51e400b801e002c00a802f006600b407e806703ea2f12016c033001600bc03380b9001e005401682b5057601d4143403380e600be0178761002a003c00582b903ea1f32017c015001e002c0bf808f02ba180c5f74015802a01cc0058015001e197c0058033002a023c38d891902ba00b401d885b05b600bc474403b8016053c0058015011e) (q (ReplayFast.packedGroup 6 0x158411581b08037000c003815d10221cec1ab876100360c2c15d8049003a0b24117885b05ce00f438d89930c9a186404f80551079007615d8093003e216c12281a305ca239200dc0030ec2001c0ae88110f9a179c12e801b0046216c009822f01620b8c322864d07d6220c41e82cd02de06bc00e402380061d8400d815d0f9a09742f3800710221cec1ab82e7083210b40cb89c9068e04b413186530d7a184c1e1816f06620d6402a401b800605743e6825d0bce1d84003809b10221cec1ab80930192216c38d82db07ee0fac322864d107a220c30c8183158200fc16684fb0aba129429483f5044e0212003c15d000e006c0178023005a216a017c22f01ea216c38d82db0006177c2be84cb0a36204439d802f107a0d441e08a55140a02042c3844b0dd62d94100846f05e6073445a402f800605fc1ab821b01c20c4c0188b5d074e065200dc003000e05741fc80030a36006c3e6809b10221cec117885b0afa0b9c2ef8bef047201e435e86fd05f210d42e28351014e014200dc00302fe024c42d857d0a36177c00d80f905ca13d437580cd1545006e049801b10b5001e0ae8761000e216c11780278592024a003c00302ba1d8401382bb10221cec2ef802d019e001c38d82db1326269c11f89e910d610a431786d10dfa1bc45b28088805b000c1728398804f009c011885a804f179c3e6876102ba20442ef8057004e00b438d802f026608aa02bc0030bbe146c22f805704ce1912016c15d01f20b9437b864f07a1009e013802c80af000c2be845f05ce19144358883116e1bc4546858500a100fe00182eb02ea05bc150807f007e2e3a00fc01f000501560c182cd0aba1742028c7e516ca0664092404f80060d4414c8b92802f2fbc1858016809b011c0a74017800605cc00b404b888e038a023c00306fa0132022c003039e1aec44c84b10baa10d201ec17705ba143a01dc4e1017d00e6110871a806b02ac001402185160c1403d82dd0202064200dc0030bbe15f414587cd17de00cc03c871b05d6006c0bd8301143208ac2e0859d03fe07f411980af0041006e0b2801b045500ce16a8002805b2e6c001400785fe001a013c6f91325007e185819104aa167c0d9815f053613ea00bc32504aa0a742cf400d833e158c03e8139067d000e0df8002800b09cc059828e8007000c00280a50ff2216c001800504da204439d80150412005c38d800d061601d429b818f038a076450c857507020abc12c807f003e1d840e880da803f160c174842d09ea16bc378868b0dee18dc31186eb049e01240918a0f1316291c2c681e3053e154c0ce82a50a321802006c85b0afa005c38d8005000609b4104801505d210b4408873b09ea093c2ef8b6b0d1e2bbc452800d161a22f44f486eb0a920d0c37e83b910f619740a24017800a2344093800500060bfc39f80a10de900564f58aa70166069a002c7f9002a0014001809303b61d840ae82e3049e068c00988110e76007c38d806304be06a4322864b0cba18fc00b85b509c2053c46b804f080a01440b382f501e1005e0ae8003002a068c002809303b61d8400f871b035219342fa810302fe108422489cf004e20f200ac22f000b1fe442d815d002a0b9400181a3005a001421681610afa13d42ef8b4b1536056a002c15d10b6005400181a3000a0bfc185871b09ea177c36f400582ba216c00a802d02fe000c17281a30136204439d80db000a005c01880b5107a00cc03a82af0192063c1ae8a19023e05ec02f81308067093c27a857d0bbe2dac4718b0d15461bac1db83b90a3e145c34988b700d227944eb8147124500b617281a30ec217ac12840158ff2216c0ae809b0006204439d801504921c6c12f858305b600b4216803305d61eac185807f0bbe064c37586f70cba22dc327822d028a0afc4dd845902122a52019c00304921c6c2c1817f01b60014018883d1536177c19680750b3e0474019403181c2086c5c2402d82b2000a00cc2db0b06097c04d80c70cba22dc4c98145057e171c4eb886b08121bc44fa401590b605740018811052e1d842f58049002a0c2c03a818f14320e0400c82e7085a065c131861304962574079816302561c6c20a846707860f04272844f01b1006600180750616063c50c817b003100560018761009205742f5885b052e15f400a82eb05fe1eac38d807f04be0b6c44489ab0c8a193432e86190bea0af415f824b01e601ac04e802d085a27245bf8a0f006207cc19a402d821e05a200ac15d0bd6216c00a85df07ad005642d876102ba000c2f5809b10221cec14b80070e36097c16d88890c8a1934325886b0cba22dc30c85f50be21bc4125806b0bbe2c6c11680f708521394235802c800f0a2c0038547045628640bd8061026a01bc00a803480670374043402781c2086c38c8b85025d007e00981c904ea282c17f80ac80330a2c001830b032204ac12a825702d60164200815f09f603942af855d056612f41fa4015844a009c08980c0800f09d417f83ac8007008c3fc885b0f9a1cec0e48019003e0904047817f002a1c6c0a684f5049e10b42c185af0dd61bdc37886f30c821a2c33a8003000e00cc222839b072a020c04c821b0336291c41e820d04160f042b9805103de07c401d845c800f001c2c184f5085a16bc378868b0306273c41e4033800e00f41f08151076a085429f81750291) (ReplayFast.packedGroup 5 0x115c14b875910020aec1648049085a065c01e82630c26000412580f3082a119c06c83c309ca13cc227401b8006001c03980190172006c00e80fd03ca0b24117401d8006001c00b80730036006405c809b00460d4401387510e0e1d2c00e82b5039e00a4000802b0c8a192c43388830d7617c40e9841f0966301406a848108ea179454a83a080570ad439c40298006006400b8305025601dc071817702e208ec0c2811b0519009e001800701720064039801b002e008c15d82c900921b9c0138001132619342fa81f6804f001c05c801905ce005c095817702c60a3412d89aa8047000c04d875910021cac3e282bb08be073c322864b110617c4247841f048600dc5198427028e2a5423a841c8037000c0038073002e0d5c09e8183036e0fcc2ae83cd059a0c3c07340198006001c00c8093003601cc013802303c9009e001800700e6006c1458019002e0c2c157835d012208c413c81dd01d209da011c0b905ca068c00e83e70e95006e22b80068033030c00bc00700e6001c05c8019002e00b407e40178006006428d80070172006c0138003000e02e415d8245034618b43178867004615e4190801702760692011c2bb132a1f3a00dc0030032001c05c857d0bbe0b9427a80f916aa091c3754019800e02e400c801b01fa15f42ef82e71536008622b87588037001c00c822f02fa001c05c82bb0bbe001c05c80cf0033000c00380b902b2006407e874b0afa177c15a807915e60bac000819100e2167c0bd83010222100c06f40198006001c0ac822f0a3602e404d8357057600640d081e504ba073c09e8049167603141f983f1088e083c1ba846d0b3e03b4000802b005206f411240198006001c05c81590576146c04d857d0bbe008400d87170f7e1f1413d8281078228142c380010876006458d847f05e610a4237401b800e02e415d80330035008600185df0afa001c05c815905160aec09e80210e2e1efc13d800106322c6c0638421116e2a3c1ec40218006001c09e85df0afa02e40e78079008a0bac31689571465006e13d8000802f02e4000814b1111001e003801b02fe045c00b401f80060f041a884f5085a11f4029898b16661a542bf8581040a270a00bc0030036057400383f90006005c3e6825d02fe026c1ab822f10b60b9c216801f107a0f044e789c90d0e1a2c35d804f0de2197c38d8583113614b44c5401f8306086c1ec8083081e111200bc7cd0126216c00b801d895a000a00bc0030126216c3e6825d02fe026c4088021002e132c38d81cf05b6007441e835107822ffc06b84a908761054322847f084610a4349830916a5007600183570306086c1f6805d0106))) (q (ReplayFast.packedGroup 4 0x242b8800106ae1d8426581cf05720124373883d0306038c216871b04ca160c1708b3b018a0fd42b083bf079a06e401d898a800b0024000828b000e019c22b800502a604fc0ab83290e360bac0ba8319011a003436a812701760a52006c00305720a8c10386ab08420482003c003039e002414585a10ae21d8439d881105720124373883d0306038c38d8583099600340a6800709ea093c37685af1466108421184290c5a18d431883e11106062433b81ed076a090c51c84b8801b00040dd800d008606b2008c00910b6004c2db804d0b71002600c80090022002400081e7011d004601280008013006400487cf002607d448982a914d900260018019000209fc0e780fd01d60ae41278a330c5a220c221871b04de006c04981030552004414781f5001202f200dc00310b6115c0f240198006000400c8073071209043e683fb03190066001800100321f3402d83ff00cd006600185df0a36000400c819b037613d4127853d0d9e1b6435d8637086a00dc1a880210ec1006600185df0002006414183a9007100660018001031a0bc427b401780e608a2003c0030ca6184c31780408003001c05c801900e615dc00080fd059208bc24940018006001c00b801b003202e4185809b00020d44216806d139d000600380b900320b9c00b801b00e6) (q (ReplayFast.packedGroup 3 0xc000800504da001c03981d102fe002418582af0556132411884cb00160d940ca400980060014000800704da08241ff8008800f000400281790002001400384570069001e000800504da082400682e9000d003600280150001002600280a90001001e0018001000a09b41cc8208800b000400b80030012000400287cd00b6019c00387cf09ea0ba422b88910f8a0d445dd842d13ba012c59940078012004c2dc81f51226011c53640058006001407e80110036115c37380130b7207d40eb4005800600242b88001000a001c033845705d213d4127800d0ea2007c3ac400d8006073c15c847d0c5e28ca003c003000a) (ReplayFast.packedGroup 1 0x1e000400b8005000200d4001845710b60004002826d002616dc15480d08007))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h10 h20 h32 h36 h42 h44 h48 h56 h58 h60 h84 h92 h94 h100 h122 h123 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u52 := (R u56 (R u36 (R u20 Z2666 20) 36) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4087,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1072 u69 69),(R (R Z2273 u100 100) u106 106),Z3385⟩,⟨(R u7 Z335 7),(R Z1310 u58 58),(R u57 Z2503 57),Z3668⟩,⟨(R Z597 u92 92),Z1581,Z2788,Z3884⟩,⟨Z804,Z1905,(R u57 Z3111 57),Z3978⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4119 u48 48),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1126 u94 94),Z2329,Z3449⟩,⟨(R u65 Z415 65),Z1363,Z2580,Z3746⟩,⟨Z652,Z1604,Z2824,(R Z3910 u32 32)⟩,⟨(R u20 Z868 20),Z1957,Z3158,Z4017⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4146,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u71 Z1175 71),(R Z2376 u106 106),Z3534⟩,⟨(R Z490 u106 106),Z1473,(R Z2642 u123 123),Z3789⟩,⟨(R u7 Z716 7),Z1712,(R u56 (R Z2884 u52 52) 56),Z3936⟩,⟨(R Z911 u84 84),(R u57 (R u42 Z2067 42) 57),Z3219,Z4037⟩⟩,⟨⟨Z293,(R u57 Z1244 57),Z2434,Z3594⟩,⟨Z529,Z1510,Z2753,Z3841⟩,⟨Z754,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2942 121),(R Z3957 u60 60)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z2191 u44 44),Z3319,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4091,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1083,(R u37 Z2291 37),Z3410⟩,⟨(R u7 Z343 7),(R (R Z1314 u10 10) u58 58),(R u121 Z2523 121),Z3708⟩,⟨Z605,Z1585,Z2799,Z3896⟩,⟨Z833,(R u37 Z1913 37),(R u57 Z3118 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4123,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),(R u42 Z2346 42),Z3477⟩,⟨(R u65 Z427 65),Z1378,(R Z2591 u122 122),Z3757⟩,⟨Z682,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2855 u120 120),Z3920⟩,⟨(R u20 Z878 20),(R u37 (R u7 Z1973 7) 37),(R Z3179 u58 58),Z4021⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R Z4151 u48 48),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u56 Z1186 56),Z2394,Z3566⟩,⟨Z496,Z1493,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3803⟩,⟨(R u7 Z723 7),(R u42 Z1729 42),(R u57 Z2921 57),Z3942⟩,⟨(R u20 Z921 20),(R u57 Z2080 57),Z3234,Z4044⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1253 57),Z2474,Z3644⟩,⟨Z541,Z1520,Z2758,Z3868⟩,⟨(R (R Z782 u32 32) u48 48),(R u37 Z1880 37),(R u57 Z3010 57),Z3962⟩,⟨(R (R u20 Z996 20) u52 52),Z2200,Z3327,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4097 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1105,(R u101 Z2310 101),Z3432⟩,⟨(R u71 Z366 71),(R (R Z1338 u92 92) u122 122),Z2541,Z3715⟩,⟨Z628,Z1590,(R Z2805 u120 120),Z3902⟩,⟨(R u65 Z847 65),(R u101 Z1934 101),(R u121 Z3136 121),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4129,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),(R Z2353 u48 48),Z3510⟩,⟨Z469,(R (R Z1392 u92 92) u123 123),(R Z2616 u52 52),Z3776⟩,⟨Z700,(R u37 (R u1 Z1666 1) 37),(R u56 Z2867 56),(R Z3926 u48 48)⟩,⟨Z882,(R u101 (R u71 Z1999 71) 101),(R Z3184 u58 58),Z4028⟩⟩,⟨⟨⟨Z264,Z4156,Z264,Z264⟩,(R u56 Z1198 56),Z2409,Z3572⟩,⟨Z503,(R Z1497 u94 94),(R u37 Z2719 37),Z3827⟩,⟨(R u71 Z739 71),(R u36 Z1773 36),(R u57 Z2925 57),Z3946⟩,⟨Z932,(R Z2112 u106 106),Z3251,Z4049⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1270 121),(R Z2485 u128 128),Z3653⟩,⟨(R (R Z569 u10 10) u44 44),Z1566,(R u56 Z2766 56),Z3876⟩,⟨Z794,(R u101 Z1891 101),(R u57 Z3014 57),Z3966⟩,⟨Z1032,(R Z2220 u123 123),Z3335,(R Z4071 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1115,(R u101 Z2317 101),Z3437⟩,⟨Z386,Z1349,(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨Z644,Z1595,(R u56 Z2810 56),Z3906⟩,⟨Z859,(R u101 Z1938 101),(R u121 Z3143 121),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4141,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),Z2369,Z3524⟩,⟨Z480,(R u20 Z1402 20),Z2627,Z3783⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),(R u56 Z2879 56),Z3930⟩,⟨Z907,(R u56 (R u36 Z2030 36) 56),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4033⟩⟩,⟨⟨⟨Z287,Z4161,Z287,Z287⟩,(R (R Z1231 u84 84) u120 120),Z2418,Z3578⟩,⟨Z519,Z1506,(R u101 Z2736 101),Z3832⟩,⟨(R u71 Z746 71),(R u36 Z1822 36),(R (R u57 Z2929 57) u58 58),Z3952⟩,⟨Z961,(R (R u42 (R Z2142 u10 10) 42) u58 58),(R (R Z3259 u123 123) u128 128),Z4054⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1277 121),(R u57 Z2490 57),Z3660⟩,⟨Z576,Z1572,Z2771,Z3880⟩,⟨Z800,(R u101 Z1898 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z3973 u48 48)⟩,⟨Z1051,Z2256,Z3372,(R (R Z4076 u32 32) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1075 u69 69),(R (R Z2275 u100 100) u106 106),Z3386⟩,⟨(R u7 Z338 7),(R (R Z1311 u10 10) u58 58),Z2511,Z3670⟩,⟨(R Z598 u92 92),Z1582,Z2796,Z3885⟩,⟨Z806,(R u37 Z1906 37),(R u57 Z3112 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1127 u94 94),(R u42 Z2335 42),Z3458⟩,⟨(R u65 Z418 65),Z1364,Z2583,Z3752⟩,⟨(R Z675 u10 10),Z1605,Z2843,Z3914⟩,⟨(R u20 Z875 20),Z1958,Z3168,Z4018⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),(R Z4147 u48 48),(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z1177,(R Z2377 u106 106),Z3543⟩,⟨(R Z492 u106 106),Z1487,(R Z2644 u123 123),Z3791⟩,⟨(R u7 Z719 7),(R u42 (R u36 Z1723 36) 42),(R u56 (R Z2885 u52 52) 56),Z3938⟩,⟨(R Z913 u84 84),(R u57 (R u42 Z2070 42) 57),Z3231,Z4040⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1245 57),Z2462,Z3610⟩,⟨Z531,Z1517,(R u56 Z2754 56),Z3854⟩,⟨Z758,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2943 121),Z3958⟩,⟨(R (R u20 Z993 20) u52 52),(R Z2193 u44 44),Z3321,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2299,Z3424⟩,⟨(R u71 Z362 71),Z1322,(R u121 Z2525 121),Z3710⟩,⟨Z609,Z1586,(R Z2801 u120 120),Z3897⟩,⟨(R u65 Z840 65),Z1931,(R u57 Z3123 57),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4126 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1141 7),(R u42 Z2347 42),Z3500⟩,⟨(R u65 Z428 65),(R (R Z1389 u92 92) u123 123),(R Z2592 u122 122),Z3763⟩,⟨Z683,(R (R Z1656 u94 94) u128 128),(R Z2856 u120 120),Z3923⟩,⟨(R u20 Z879 20),(R u37 (R u7 Z1974 7) 37),(R Z3180 u58 58),Z4024⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4152 u48 48),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u56 (R u20 Z1189 20) 56),Z2401,Z3568⟩,⟨Z497,(R Z1494 u94 94),(R (R (R Z2698 u84 84) u100 100) u120 120),Z3805⟩,⟨(R u7 Z725 7),(R u42 Z1732 42),(R u57 Z2922 57),Z3943⟩,⟨(R u20 Z922 20),(R u121 Z2102 121),Z3235,Z4045⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1254 57),(R Z2482 u128 128),Z3645⟩,⟨Z545,Z1553,Z2760,Z3873⟩,⟨Z787,(R u37 Z1885 37),(R u57 Z3011 57),Z3963⟩,⟨Z1023,Z2203,Z3328,(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4098 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1106,(R u101 Z2311 101),Z3433⟩,⟨(R u71 Z367 71),(R (R Z1339 u94 94) u122 122),Z2560,Z3716⟩,⟨Z631,Z1591,Z2806,Z3903⟩,⟨(R u65 Z849 65),(R u101 Z1935 101),(R u121 Z3137 121),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4130,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),Z2358,Z3512⟩,⟨Z472,(R Z1393 u123 123),(R Z2618 u52 52),Z3778⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1672 1) 37),(R u56 Z2873 56),Z3927⟩,⟨Z895,(R u101 (R u71 Z2000 71) 101),Z3192,Z4029⟩⟩,⟨⟨⟨Z267,Z4157,Z267,Z267⟩,(R u56 (R u20 Z1201 20) 56),Z2411,Z3574⟩,⟨Z505,(R Z1498 u94 94),Z2722,Z3828⟩,⟨(R u71 Z740 71),Z1791,(R u57 Z2926 57),Z3947⟩,⟨Z935,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3252,(R Z4050 u32 32)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1271 121),(R Z2486 u128 128),Z3654⟩,⟨(R (R Z570 u10 10) u44 44),Z1568,(R u56 Z2767 56),Z3877⟩,⟨Z796,(R u101 Z1892 101),(R u57 Z3015 57),Z3967⟩,⟨Z1034,(R Z2221 u123 123),Z3336,(R (R Z4072 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1121,(R u101 Z2320 101),Z3439⟩,⟨Z387,Z1358,(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨(R Z647 u69 69),Z1597,(R u56 Z2811 56),Z3907⟩,⟨Z864,(R u101 Z1939 101),(R u121 Z3144 121),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4142,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),Z2370,Z3527⟩,⟨Z483,(R u20 Z1408 20),Z2630,Z3784⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1698 65) 101),(R u56 (R Z2880 u52 52) 56),(R Z3933 u60 60)⟩,⟨Z908,Z2052,(R (R Z3209 u94 94) u122 122),Z4034⟩⟩,⟨⟨⟨Z288,(R Z4165 u60 60),Z288,Z288⟩,Z1235,Z2427,Z3579⟩,⟨Z522,Z1507,(R u101 Z2740 101),Z3833⟩,⟨(R u71 Z748 71),(R u36 Z1825 36),(R u121 Z2939 121),(R Z3953 u48 48)⟩,⟨(R Z964 u84 84),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),(R (R Z3260 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1279 121),(R u57 Z2493 57),Z3663⟩,⟨Z579,(R Z1574 u32 32),Z2772,Z3881⟩,⟨Z801,(R u101 Z1899 101),Z3105,Z3974⟩,⟨Z1054,Z2259,Z3375,(R Z4077 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4089 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2276,Z3390⟩,⟨(R u7 Z339 7),(R (R Z1312 u10 10) u58 58),(R u121 Z2516 121),Z3674⟩,⟨Z599,Z1583,Z2797,Z3886⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R u57 Z3116 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4121,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1128 u94 94),(R u42 Z2336 42),Z3469⟩,⟨(R u65 Z422 65),Z1365,(R Z2588 u122 122),Z3754⟩,⟨Z679,(R (R Z1653 u92 92) u94 94),Z2850,Z3918⟩,⟨(R u20 Z876 20),(R u37 (R u7 Z1962 7) 37),Z3174,(R Z4019 u32 32)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4148 u48 48),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1182,(R Z2380 u106 106),Z3563⟩,⟨Z493,Z1489,(R Z2646 u123 123),Z3792⟩,⟨(R u7 Z720 7),(R u42 (R u36 Z1726 36) 42),(R u57 Z2919 57),Z3939⟩,⟨Z917,(R u57 (R u42 Z2074 42) 57),Z3232,Z4042⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1248 57),Z2465,Z3613⟩,⟨Z538,Z1518,(R u56 Z2755 56),Z3861⟩,⟨Z759,(R u37 Z1873 37),(R u121 Z2944 121),Z3959⟩,⟨(R (R u20 Z994 20) u52 52),(R Z2194 u44 44),Z3322,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1102,(R u101 Z2304 101),Z3427⟩,⟨(R u71 Z363 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u121 Z2529 121),Z3712⟩,⟨Z618,Z1588,(R Z2802 u120 120),Z3898⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R u57 Z3124 57),Z4003⟩⟩,⟨⟨⟨Z88,(R Z4127 u60 60),Z88,Z88⟩,(R u7 Z1145 7),(R u42 Z2348 42),Z3508⟩,⟨(R u65 Z431 65),(R (R Z1390 u92 92) u123 123),Z2594,Z3774⟩,⟨Z685,(R (R Z1657 u92 92) u128 128),(R u56 Z2861 56),Z3924⟩,⟨(R u20 Z880 20),(R u101 (R u71 Z1988 71) 101),(R Z3181 u58 58),Z4026⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R u20 Z1194 20),(R Z2404 u48 48),Z3569⟩,⟨Z499,(R Z1495 u94 94),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3823⟩,⟨(R u71 Z733 71),(R (R Z1760 u100 100) u106 106),(R u57 Z2923 57),Z3944⟩,⟨(R u20 Z924 20),(R u121 Z2106 121),Z3236,(R Z4047 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1265 121),Z2483,Z3651⟩,⟨Z546,Z1564,(R u56 Z2764 56),Z3874⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),Z3964⟩,⟨Z1025,(R Z2217 u123 123),Z3330,(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4099,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1109,(R u101 Z2313 101),Z3434⟩,⟨(R u71 Z368 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨Z635,Z1592,(R u56 Z2807 56),Z3904⟩,⟨(R u65 Z851 65),(R u101 Z1936 101),(R u121 Z3138 121),(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4131,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),Z2359,Z3514⟩,⟨Z477,(R u20 Z1396 20),(R Z2619 u52 52),Z3780⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1677 1) 37),(R u56 Z2874 56),Z3928⟩,⟨Z897,Z2011,(R (R Z3205 u122 122) u128 128),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4159 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1210,Z2414,Z3575⟩,⟨Z509,Z1499,(R u101 Z2729 101),Z3829⟩,⟨(R u71 Z742 71),(R Z1813 u100 100),(R u57 Z2927 57),Z3949⟩,⟨Z943,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3253,Z4051⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1274 121),(R Z2487 u128 128),Z3656⟩,⟨(R Z571 u44 44),Z1569,(R u56 Z2768 56),Z3878⟩,⟨Z797,(R u101 Z1895 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3970⟩,⟨Z1041,(R Z2222 u123 123),Z3337,(R Z4073 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4117,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1123 u94 94),(R u101 Z2322 101),Z3441⟩,⟨(R u1 Z398 1),Z1361,Z2568,Z3724⟩,⟨(R Z650 u69 69),Z1598,(R u56 Z2813 56),Z3908⟩,⟨(R u20 Z865 20),(R u101 Z1940 101),(R u121 Z3149 121),Z4015⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4144 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2371,Z3530⟩,⟨(R Z488 u106 106),Z1469,Z2639,Z3786⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R u56 (R Z2881 u52 52) 56),(R Z3934 u60 60)⟩,⟨Z909,(R (R Z2060 u100 100) u120 120),(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4035 u32 32)⟩⟩,⟨⟨⟨Z290,(R Z4166 u60 60),Z290,Z290⟩,(R u57 Z1239 57),Z2430,Z3589⟩,⟨Z525,Z1508,(R u101 Z2742 101),Z3835⟩,⟨(R u71 Z749 71),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),Z3954⟩,⟨(R Z966 u84 84),Z2170,(R (R Z3262 u123 123) u128 128),Z4057⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1280 121),(R u57 Z2497 57),Z3665⟩,⟨(R Z593 u92 92),(R Z1577 u32 32),Z2784,Z3882⟩,⟨Z802,(R u101 Z1901 101),(R u57 Z3106 57),Z3975⟩,⟨Z1058,Z2268,Z3382,(R Z4078 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4090 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1080,(R u37 Z2278 37),Z3408⟩,⟨(R u7 Z342 7),(R (R Z1313 u10 10) u58 58),(R u121 Z2519 121),Z3707⟩,⟨Z602,Z1584,Z2798,Z3895⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),(R u57 Z3117 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4122,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2339,Z3475⟩,⟨(R u65 Z424 65),Z1366,(R Z2589 u122 122),Z3756⟩,⟨Z680,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2853 u120 120),Z3919⟩,⟨(R u20 Z877 20),(R u37 (R u7 Z1971 7) 37),Z3178,Z4020⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R (R Z4150 u48 48) u60 60),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u20 Z1183 20),Z2382,Z3564⟩,⟨Z494,Z1490,Z2675,Z3801⟩,⟨(R u7 Z722 7),(R u42 (R u36 Z1727 36) 42),(R u57 Z2920 57),Z3941⟩,⟨(R u20 Z919 20),(R u57 Z2076 57),Z3233,(R Z4043 u48 48)⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1251 57),Z2468,Z3620⟩,⟨Z540,Z1519,(R u56 Z2757 56),Z3866⟩,⟨Z769,(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3961⟩,⟨(R (R u20 Z995 20) u52 52),(R Z2195 u44 44),Z3324,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1103,(R u101 Z2307 101),Z3430⟩,⟨(R u71 Z364 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2532 121),Z3713⟩,⟨(R Z621 u5 5),Z1589,(R Z2803 u120 120),Z3901⟩,⟨(R u65 Z845 65),(R u101 Z1933 101),(R u121 Z3132 121),Z4004⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4128,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1151,Z2349,Z3509⟩,⟨Z467,(R (R Z1391 u92 92) u123 123),(R Z2615 u52 52),Z3775⟩,⟨(R Z699 u94 94),(R (R (R Z1658 u92 92) u94 94) u128 128),(R u56 Z2862 56),(R Z3925 u48 48)⟩,⟨Z881,(R u101 (R u71 Z1997 71) 101),(R Z3183 u58 58),(R Z4027 u48 48)⟩⟩,⟨⟨⟨Z261,(R Z4155 u60 60),Z261,Z261⟩,(R u56 (R u20 Z1195 20) 56),(R Z2406 u48 48),Z3570⟩,⟨Z500,(R Z1496 u94 94),(R u37 Z2710 37),Z3826⟩,⟨(R u71 Z736 71),Z1765,(R u57 Z2924 57),(R Z3945 u32 32)⟩,⟨(R u20 Z926 20),(R u121 Z2109 121),Z3237,Z4048⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1268 121),(R Z2484 u128 128),Z3652⟩,⟨(R (R Z568 u10 10) u44 44),Z1565,(R u56 Z2765 56),Z3875⟩,⟨Z791,(R u101 Z1889 101),(R u57 Z3013 57),(R Z3965 u32 32)⟩,⟨Z1028,(R Z2219 u123 123),Z3333,(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4100,Z35,Z35⟩,Z1112,(R u101 Z2316 101),Z3436⟩,⟨(R u71 Z370 71),Z1341,(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨Z637,Z1594,(R u56 Z2808 56),Z3905⟩,⟨(R u65 Z853 65),(R u101 Z1937 101),(R u121 Z3142 121),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4140 u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2365,Z3515⟩,⟨Z478,Z1397,Z2626,Z3782⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1678 1) 37),(R u56 Z2875 56),Z3929⟩,⟨Z899,(R u56 (R u36 Z2023 36) 56),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4032⟩⟩,⟨⟨⟨Z285,Z4160,Z285,Z285⟩,Z1222,Z2415,Z3577⟩,⟨Z512,Z1505,(R u101 Z2732 101),Z3830⟩,⟨(R u71 Z745 71),(R Z1814 u100 100),(R u57 Z2928 57),Z3950⟩,⟨Z958,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),(R (R Z3258 u123 123) u128 128),Z4052⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1276 121),Z2488,Z3658⟩,⟨(R (R Z572 u10 10) u44 44),Z1571,Z2770,Z3879⟩,⟨Z798,(R u101 Z1896 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3972⟩,⟨(R Z1046 u5 5),Z2255,Z3339,(R Z4074 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z4118 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1124 u94 94),Z2325,Z3445⟩,⟨(R Z410 u10 10),Z1362,Z2571,Z3733⟩,⟨(R Z651 u69 69),Z1603,(R u56 Z2815 56),(R Z3909 u32 32)⟩,⟨(R u20 Z866 20),(R u101 Z1941 101),(R u121 Z3150 121),Z4016⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4145,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u71 Z1174 71),Z2375,Z3531⟩,⟨(R Z489 u106 106),Z1470,(R Z2641 u123 123),Z3787⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),(R u56 (R Z2882 u52 52) 56),Z3935⟩,⟨Z910,Z2064,Z3211,Z4036⟩⟩,⟨⟨⟨Z291,Z4167,Z291,Z291⟩,(R u57 Z1242 57),Z2432,Z3591⟩,⟨Z526,Z1509,Z2748,Z3840⟩,⟨(R u71 Z751 71),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2941 121),Z3955⟩,⟨(R u20 Z973 20),Z2188,(R u56 Z3266 56),(R Z4058 u48 48)⟩⟩,⟨⟨Z334,Z1288,(R u57 Z2499 57),Z3666⟩,⟨(R Z595 u92 92),Z1580,Z2786,Z3883⟩,⟨Z803,(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57),(R Z3977 u60 60)⟩,⟨Z1067,(R (R Z2271 u100 100) u106 106),Z3384,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
