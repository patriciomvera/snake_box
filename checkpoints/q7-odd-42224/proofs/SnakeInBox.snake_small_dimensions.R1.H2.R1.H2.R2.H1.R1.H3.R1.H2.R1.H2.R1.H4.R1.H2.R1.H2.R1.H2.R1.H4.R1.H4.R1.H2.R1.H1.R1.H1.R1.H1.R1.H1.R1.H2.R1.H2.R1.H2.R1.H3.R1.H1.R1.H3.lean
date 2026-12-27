import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (lf 2885984291) (lf 141300197744829) (lf 7449927727)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 8560118005452542083208) (lf 13758931085) (lf 2072701)) (node (node (lf 117108525670533) (lf 704579) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 14832853147) (lf 3211543)) (node (lf 10478164982626875818004) (lf 9224227824150620029098) (lf 129757943185604) (lf 3424585))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 2483134469) (lf 2483134469)) (lf 3020201989) (lf 1728707) (lf 1007715)) (node (node (lf 927837191354318982) (lf 138549740404776) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944578930204834) (lf 6107603027) (lf 2089087)) (node (node (lf 84023517546408279781031942) (lf 17046683727) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 20669939748) (lf 8389369885) (lf 3440927)) (node (lf 8117414157133615890572) (lf 1135012671898730668) (lf 1071984270166999238) (lf 3359063))) (node (node (node (lf 73735) (lf 704519) (lf 73735) (lf 73735)) (lf 30239724199971) (lf 4765294601) (lf 8523800631)) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1062952877763625100) (lf 121510599237843) (lf 1148555359906676926)) (node (lf 119307280507029) (lf 7010591510958326464662) (lf 6376087639) (lf 3178801)) (node (lf 12819095707) (lf 69823216705591) (lf 7315742819) (lf 3539297))) (node (node (node (lf 84122371432581) (lf 10201194520) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707362447494) (lf 1925327) (lf 8389615707)) (node (node (lf 5704425491) (lf 126456320278586) (lf 5704425491) (lf 5704425491)) (lf 1071961176664260774) (lf 52232641372183) (lf 3482023)) (node (lf 50031738724379) (lf 864792845495894168) (lf 6913024035) (lf 3522875)) (node (lf 4362346521) (lf 140200686117039) (lf 68726792478765) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 869299194305118368) (lf 110621361574202983892762670)) (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 32438747504683) (lf 8707854109071898083468) (lf 1711436586065690716)) (node (node (lf 954848892909928580) (lf 16912449603) (lf 954848892909928580) (lf 954848892909928580)) (lf 417811) (lf 9224371956933029675162) (lf 3408153)) (node (lf 88521223397517) (lf 9224227823600260169882) (lf 129757942939812) (lf 3195211))) (node (node (node (lf 9463472261) (lf 12482723847) (lf 9463472261) (lf 9463472261)) (lf 11611185315) (lf 5167947781) (lf 811059)) (node (node (lf 139273) (lf 105564659515436) (lf 139273) (lf 139273)) (lf 3020201997) (lf 102157552558725185994768402) (lf 14093884496544902398014)) (node (node (lf 711652314142883974) (lf 138552693194836) (lf 711652314142883974) (lf 711652314142883974)) (lf 20669825044) (lf 139103053766869) (lf 3195173)) (node (lf 4228128799) (lf 1564735) (lf 1071983720075411622) (lf 3490135))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 88859811084653856798556166) (lf 1477237857080344584) (lf 17248887001)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (lf 909359) (lf 121510330785941) (lf 17249050817)) (node (lf 119307817394325) (lf 855785096552431766) (lf 8523603999) (lf 3473717)) (node (lf 14966841503) (lf 69823216672799) (lf 7181459499) (lf 3424615))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (lf 22542605918217) (lf 1053962173398220994) (lf 8523833403)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 385065) (lf 12618104422856248573974) (lf 3227913)) (node (lf 87421711769747) (lf 11585104751532957909018) (lf 1925347) (lf 3350935)) (node (lf 106113677910173) (lf 140200551866551) (lf 16980484331) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 15235080355) (lf 1153027620231119008) (lf 1144045712696983758)) (node (node (lf 1187975) (lf 105564391079976) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 909391) (lf 141304224653501)) (node (node (lf 47830433718291) (lf 14227767375) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 68725718605909) (lf 3522841)) (node (lf 121508719763613) (lf 103916399599773) (lf 61029808136231) (lf 3490125))) (node (node (node (lf 10000375941) (lf 1105987) (lf 10000375941) (lf 10000375941)) (lf 11611185285) (lf 117111747289221) (lf 2056403)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 103915460059277) (lf 981901281160872082) (lf 141304358887647)) (node (node (lf 13745439023113) (lf 17046683734) (lf 13745439023113) (lf 13745439023113)) (lf 11437512780695877238806) (lf 121510330736797) (lf 3309863)) (node (lf 4228112407) (lf 69823350956091) (lf 7047274537) (lf 3318163))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 647245) (lf 17181769944)) (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 119311307415701) (lf 3227907)) (node (lf 7969714099905612644488) (lf 12953526455) (lf 23623090268) (lf 3408183)) (node (lf 2214846489) (lf 96114251522628260181950494) (lf 15906726059) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 94568469331996) (lf 42334217805837) (lf 42334217805837)) (lf 92919941079177) (lf 5167947789) (lf 16980599019)) (node (node (lf 5704425477) (lf 12885606464) (lf 5704425477) (lf 5704425477)) (lf 4362444817) (lf 6376104027) (lf 3244303)) (node (lf 120409073885339) (lf 105016045559987) (lf 15772442787) (lf 3506497)) (node (lf 106113677893777) (lf 140200551833759) (lf 16980484269) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 10469212167) (lf 1089541) (lf 1089541)) (lf 2751766563) (lf 680003) (lf 202317522370664)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 129205167038635) (lf 1958095) (lf 1153060609606910140)) (node (node (lf 47832446984211) (lf 15435874383) (lf 47832446984211) (lf 47832446984211)) (lf 12550824099) (lf 8389369941) (lf 3326235)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 108203214782563847118569510) (lf 3424597))) (node (node (node (lf 13221666949) (lf 1105999) (lf 13221666949) (lf 13221666949)) (lf 56627600613411) (lf 1630279) (lf 1728691)) (node (node (lf 1812111379) (lf 138550008840236) (lf 1812111379) (lf 1812111379)) (lf 1062952877763674276) (lf 1531274456545771540) (lf 1153061709118554334)) (node (lf 1261025489527685140) (lf 101717107859607) (lf 1135028616763703452) (lf 3522857)) (node (lf 10805829783) (lf 69823350956079) (lf 15638257833) (lf 3440993))) (node (node (node (lf 1677860873) (lf 102264782405656) (lf 1677860873) (lf 1677860873)) (lf 127005875298467) (lf 1679555) (lf 140753059381432)) (node (node (lf 15944596496403) (lf 12482895930) (lf 15944596496403) (lf 15944596496403)) (lf 16040452267) (lf 972894631594852500) (lf 3326211)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 23623090208) (lf 3522871)) (node (lf 2214830105) (lf 140200686117051) (lf 9224444023324234498218) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 14832771277) (lf 17114816731)) (node (node (lf 117108525670547) (lf 647235) (lf 117108525670547) (lf 117108525670547)) (lf 532521) (lf 104576584825608357357961242) (lf 3358995)) (node (lf 1286173) (lf 138001528610971) (lf 15906660517) (lf 3342661)) (node (lf 864779649745617040) (lf 1581121) (lf 1957999) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644080675) (lf 141300197744801) (lf 8523735087)) (node (node (lf 112711552966797) (lf 10469687324) (lf 112711552966797) (lf 112711552966797)) (lf 1044936279962468488) (lf 15906611405) (lf 1711436586065690716)) (node (node (lf 702645114753925252) (lf 1597526) (lf 702645114753925252) (lf 702645114753925252)) (lf 450611) (lf 14967070931) (lf 3227927)) (node (lf 10478164980977407000588) (lf 9224227824150620029082) (lf 129757943185572) (lf 3457353))) (node (node (node (lf 2483200005) (lf 11543830572) (lf 2483200005) (lf 2483200005)) (lf 10773096719422698307588) (lf 1859779) (lf 1007699)) (node (node (lf 1187857) (lf 139649252048936) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 5704933395) (lf 69827243663455)) (node (node (lf 100615582834835) (lf 17047347326) (lf 100615582834835) (lf 100615582834835)) (lf 20669939732) (lf 68725718556749) (lf 3178785)) (node (lf 1302559) (lf 1135012671898730652) (lf 1071984270166999206) (lf 3408215))) (node (node (node (lf 188423) (lf 1106006) (lf 188423) (lf 188423)) (lf 56628540137507) (lf 7046995977) (lf 7986798679)) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (lf 385067) (lf 119311307530437) (lf 17249067261)) (node (lf 88520954929289) (lf 855785096552530086) (lf 8523604059) (lf 3375413)) (node (lf 14966579355) (lf 69823216705583) (lf 7315742763) (lf 3228003))) (node (node (node (lf 92918464454789) (lf 13892780056) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 1794243) (lf 8389615675)) (node (node (lf 1946361877) (lf 138550948364346) (lf 1946361877) (lf 1946361877)) (lf 4362461229) (lf 12618104422856248672326) (lf 3514795)) (node (lf 10404224882845128286226) (lf 1531963) (lf 7181459491) (lf 3277119)) (node (lf 4362346513) (lf 140200686117023) (lf 8389501005) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 12013838499) (lf 1153027620231151800) (lf 140203773485287)) (node (node (lf 385055) (lf 94569274638376) (lf 385055) (lf 385055)) (lf 32438613270563) (lf 1695823) (lf 208915598770268)) (node (node (lf 954848893111279748) (lf 16913031292) (lf 954848893111279748) (lf 954848893111279748)) (lf 3959873587) (lf 1810525) (lf 3424537)) (node (lf 121506840682651) (lf 106115557187757) (lf 1892455) (lf 3244363))) (node (node (node (lf 10000343173) (lf 12483354682) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 5704818693) (lf 679987)) (node (node (lf 270353) (lf 11543273516) (lf 270353) (lf 270353)) (lf 103915460059301) (lf 14698586323) (lf 14093884496544365527102)) (node (node (lf 819742003734659206) (lf 139652204838996) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499191) (lf 121510733455517) (lf 3227941)) (node (lf 2080595991) (lf 35738356244535) (lf 1908841) (lf 3539287))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 96218610196643) (lf 1477237857080344584) (lf 17248886969)) (node (node (lf 10403111059) (lf 12214517814) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 117112149942421) (lf 141304291885248)) (node (lf 119307280490633) (lf 855784546461073558) (lf 105785658223678075989245982) (lf 3506485)) (node (lf 1318945) (lf 96111964126363120197550110) (lf 109412288176133265261609002) (lf 3457383))) (node (node (node (lf 756683911430455428) (lf 138548666662936) (lf 756683911430455428) (lf 756683911430455428)) (lf 2751766537) (lf 1679437) (lf 8255266875)) (node (node (lf 5704458261) (lf 12885549120) (lf 5704458261) (lf 5704458261)) (lf 532527) (lf 14564368537) (lf 3178765)) (node (lf 102815008792731) (lf 11585104751532957843482) (lf 1859747) (lf 3375425)) (node (lf 106113677910169) (lf 140200551866543) (lf 15906726061) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 15235113123) (lf 1153027620096901280) (lf 1076488969238724782)) (node (node (lf 1302673) (lf 11274838056) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 1712335) (lf 141304224522429)) (node (node (lf 30238650343447) (lf 14228774996) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 51133398294557) (lf 3195163)) (node (lf 121508719730837) (lf 139100906021037) (lf 108203214782563847118798918) (lf 3227987))) (node (node (node (lf 11074117765) (lf 1597575) (lf 11074117765) (lf 11074117765)) (lf 774711505958748292) (lf 13758931077) (lf 2056371)) (node (node (lf 936836693155217544) (lf 116559775957036) (lf 936836693155217544) (lf 936836693155217544)) (lf 130303739125901) (lf 1744981) (lf 141304358887615)) (node (node (lf 18143619768329) (lf 138553901154406) (lf 18143619768329) (lf 18143619768329)) (lf 11437512784544503480342) (lf 139103053717661) (lf 3326247)) (node (lf 6375596055) (lf 35738356211759) (lf 860201) (lf 3342687))) (node (node (node (lf 1677795333) (lf 92369177608216) (lf 1677795333) (lf 1677795333)) (lf 127005338443943) (lf 745549) (lf 17181769912)) (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 7449600047) (lf 121510330671253) (lf 3252619)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 193520355475488) (lf 3424567)) (node (lf 4362346527) (lf 106115691405495) (lf 16846282987) (lf 3391851))) (node (node (node (lf 9887797121270329483268) (lf 100066027552796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104447402149) (lf 7315628109) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 126456722931776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 532525) (lf 6241869851) (lf 3260687)) (node (lf 120409073868947) (lf 103916399648923) (lf 15906709731) (lf 3522881)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 15906480301) (lf 3449251)))) (node (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 3020202019) (lf 811075) (lf 1007735)) (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 14027440332) (lf 1153060609606779068)) (node (node (lf 47832447049751) (lf 15436734566) (lf 47832447049751) (lf 47832447049751)) (lf 12550824083) (lf 6241820701) (lf 3391773)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 108203214782563297027211302) (lf 3473749))) (node (node (node (lf 13221798021) (lf 1695879) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 6912925767) (lf 137454121795762)) (node (node (lf 3422724115) (lf 139649520484396) (lf 3422724115) (lf 3422724115)) (lf 1062944631225090188) (lf 1531270608053633044) (lf 1153061709118554302)) (node (lf 1261021641035644936) (lf 105015642841255) (lf 1135028616763637916) (lf 3195179)) (node (lf 12819112095) (lf 69823350956063) (lf 1908905) (lf 3473761))) (node (node (node (lf 2751602697) (lf 105563317338136) (lf 2751602697) (lf 2751602697)) (lf 127005875364007) (lf 1794253) (lf 2056315)) (node (node (lf 1677893651) (lf 13893058618) (lf 1677893651) (lf 1677893651)) (lf 12819226791) (lf 990909030104334484) (lf 3350935)) (node (lf 1269787) (lf 12953526441) (lf 23623073824) (lf 3359035)) (node (lf 2214830097) (lf 106115691372719) (lf 1941613) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 828755251310133384) (lf 15906513101) (lf 17114816699)) (node (node (lf 86321931657349) (lf 1695811) (lf 86321931657349) (lf 86321931657349)) (lf 335889) (lf 14967087323) (lf 3522835)) (node (lf 18143888236565) (lf 102816351084699) (lf 15906709701) (lf 3342663)) (node (lf 864779649611399312) (lf 4362592289) (lf 7449960551) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 6644129827) (lf 141300197728441) (lf 69826438324327)) (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044936279962452104) (lf 14832738445) (lf 208915598884972)) (node (node (lf 954848893111279762) (lf 15435874371) (lf 954848893111279762) (lf 954848893111279762)) (lf 483379) (lf 14967070875) (lf 3277079)) (node (lf 10478164982626875768844) (lf 9224227824150619963546) (lf 127558517031076) (lf 3490121))) (node (node (node (lf 4630683653) (lf 12214255623) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 1613893) (lf 1007667)) (node (node (lf 2214731789) (lf 100067101294636) (lf 2214731789) (lf 2214731789)) (lf 1417261) (lf 6107619411) (lf 14093884496544902529118)) (node (node (lf 100615985504407) (lf 14227783764) (lf 100615985504407) (lf 100615985504407)) (lf 169328146415636) (lf 68725718556701) (lf 3277089)) (node (lf 2214846491) (lf 1135011022429847708) (lf 1044962122311188646) (lf 3424599))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 56628540203047) (lf 180326886850628) (lf 7986798647)) (node (node (lf 10403094675) (lf 12214460470) (lf 10403094675) (lf 10403094675)) (lf 385063) (lf 119311307530389) (lf 141304359002305)) (node (lf 119307817394327) (lf 855785096552530070) (lf 8523604055) (lf 3391797)) (node (lf 12819095703) (lf 69823216705567) (lf 7449960547) (lf 3359079))) (node (node (node (lf 92919001325701) (lf 116558433779736) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 1925315) (lf 8523833451)) (node (node (lf 46731190542357) (lf 139650460008506) (lf 46731190542357) (lf 46731190542357)) (lf 385069) (lf 12618104422856248672278) (lf 3547567)) (node (lf 10404368998033204142098) (lf 11584834533905444192282) (lf 13060772241828601151522) (lf 3309887)) (node (lf 87045020344130017658339344) (lf 105015911309487) (lf 8389500973) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 11476983971) (lf 9445602264933595545760) (lf 140203773485231)) (node (node (lf 647199) (lf 100066832859176) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 647239) (lf 141304224768237)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 6241869909) (lf 3473689)) (node (lf 121506572230805) (lf 106115557187741) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 11074084997) (lf 12885426183) (lf 11074084997) (lf 11074084997)) (lf 11611218085) (lf 11953868503918561476612) (lf 13651140118577370775602)) (node (node (lf 9731940489) (lf 13087637548) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 14295916691) (lf 14093884494345342271550)) (node (node (lf 1253401) (lf 15435874390) (lf 1253401) (lf 1253401)) (lf 11437512784544503578662) (lf 139103053766813) (lf 3309861)) (node (lf 4228112411) (lf 35738356244527) (lf 860263) (lf 3359067))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 100616656707747) (lf 180326886850568) (lf 17248755897)) (node (node (lf 12013723795) (lf 126456051843126) (lf 12013723795) (lf 12013723795)) (lf 7449468971) (lf 121510599237829) (lf 3162371)) (node (lf 119307817394313) (lf 106115288719529) (lf 122610177917086) (lf 3522869)) (node (lf 2214846493) (lf 96114251527134608856825886) (lf 16040960235) (lf 3506535))) (node (node (node (lf 24740957921293) (lf 139648178307096) (lf 24740957921293) (lf 24740957921293)) (lf 10920940888539839889416) (lf 6241755205) (lf 8255135803)) (node (node (lf 1946329093) (lf 13893107776) (lf 1946329093) (lf 1946329093)) (lf 4362444841) (lf 14564360344) (lf 3162383)) (node (lf 102814874558611) (lf 11585104749883086422042) (lf 15772475619) (lf 3408193)) (node (lf 88521223381137) (lf 140200551866527) (lf 139104127639725) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 8338730055520019054755) (lf 565315) (lf 1144045712696787118)) (node (node (lf 1433745) (lf 13087604776) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 1695943) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 704591) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 68725718605853) (lf 3244315)) (node (lf 121508719730829) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3375445))) (node (node (node (lf 13221601413) (lf 647175) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 14295801989) (lf 1859795)) (node (node (lf 1204243) (lf 11543429164) (lf 1204243) (lf 1204243)) (lf 130303739076749) (lf 51132995510293) (lf 140204578824415)) (node (node (lf 18143619751945) (lf 139653412798566) (lf 18143619751945) (lf 18143619751945)) (lf 105015777091763) (lf 139103053652125) (lf 3375401)) (node (lf 6375858207) (lf 35738356211743) (lf 1908967) (lf 3375457))) (node (node (node (lf 2751537157) (lf 94568200896536) (lf 2751537157) (lf 2751537157)) (lf 127005875314855) (lf 12175328519692063703106) (lf 17181638840)) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 990910679573217476) (lf 3260675)) (node (lf 7969822186296669536392) (lf 12416639145) (lf 193520355475488) (lf 3473719)) (node (lf 18143888220177) (lf 106115691405487) (lf 16040943787) (lf 3441003))) (node (node (node (lf 86321394720901) (lf 102265050841116) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335497) (lf 6241755149) (lf 16980598971)) (node (node (lf 86321931657363) (lf 138551351017536) (lf 86321931657363) (lf 86321931657363)) (lf 368657) (lf 6376087579) (lf 3293455)) (node (lf 981871590655615122) (lf 105015911276699) (lf 15638225093) (lf 3547567)) (node (lf 725166411895472272) (lf 9371810785588751483038) (lf 139104127393965) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 3020234789) (lf 1614019) (lf 974931)) (node (node (lf 1695903) (lf 11274993704) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 1728595) (lf 1139548160517701820)) (node (node (lf 84022336846697872777953286) (lf 16912449615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 837769598262853778) (lf 8389369933) (lf 3490077)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 131407277777063) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 14227767303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628003282983) (lf 98531217821735768159698950) (lf 8523800679)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 1062952877763674252) (lf 12544200348022960848916) (lf 1153061709118423230)) (node (lf 1261025489527685128) (lf 100617327796375) (lf 1135028616360984732) (lf 3309867)) (node (lf 14966595743) (lf 34638576148527) (lf 1925227) (lf 3490145))) (node (node (node (lf 2751668233) (lf 10201096216) (lf 2751668233) (lf 2751668233)) (lf 6715398561535624495238) (lf 1925325) (lf 8523849851)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 990910679573102740) (lf 3416479)) (node (lf 32437673631771) (lf 12953526425) (lf 1859683) (lf 3391803)) (node (lf 4362346525) (lf 106115691372703) (lf 8389501035) (lf 3408241))) (node (node (node (lf 112711552868493) (lf 10469629980) (lf 112711552868493) (lf 112711552868493)) (lf 1044936279962468516) (lf 14832738501) (lf 16846250171)) (node (node (lf 117108525703317) (lf 14227767363) (lf 117108525703317) (lf 117108525703317)) (lf 532497) (lf 14832853203) (lf 3178773)) (node (lf 51129505521685) (lf 138001260044443) (lf 15906709669) (lf 3375433)) (node (lf 1335331) (lf 175926223028256) (lf 8523735147) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 141300197728417) (lf 69826438291503)) (node (node (lf 253969) (lf 138548935098396) (lf 253969) (lf 253969)) (lf 1400875) (lf 15906480269) (lf 208915598884956)) (node (node (lf 954846693886673028) (lf 15436636262) (lf 954846693886673028) (lf 954846693886673028)) (lf 417827) (lf 14698569883) (lf 3375385)) (node (lf 88521223397525) (lf 9224218816401005428890) (lf 129757540286628) (lf 3539273))) (node (node (node (lf 4630814725) (lf 12214919222) (lf 4630814725) (lf 4630814725)) (lf 11342749859) (lf 5704884293) (lf 811091)) (node (node (lf 2214731785) (lf 102266124582956) (lf 2214731785) (lf 2214731785)) (lf 3020251173) (lf 5839151123) (lf 14093884496544902529086)) (node (node (lf 100615985488019) (lf 126458065109076) (lf 100615985488019) (lf 100615985488019)) (lf 169328146415636) (lf 68725718491165) (lf 3178789)) (node (lf 2214846487) (lf 1135012671898615964) (lf 1071984270166769830) (lf 3473751))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 88858040197222780681601030) (lf 180324605132808) (lf 7986667575)) (node (node (lf 12013707411) (lf 13893025846) (lf 12013707411) (lf 12013707411)) (lf 516143) (lf 121510330785989) (lf 17249067201)) (node (lf 119307280507017) (lf 828762948696850582) (lf 6376054815) (lf 3424565)) (node (lf 14966579351) (lf 69823216672815) (lf 7449960491) (lf 3408231))) (node (node (node (lf 92919001391241) (lf 10201251864) (lf 92919001391241) (lf 92919001391241)) (lf 2751782949) (lf 1925339) (lf 8523833435)) (node (node (lf 1677893637) (lf 12885450816) (lf 1677893637) (lf 1677893637)) (lf 4362461225) (lf 12618104419007622332438) (lf 3383707)) (node (lf 10404369013426501148690) (lf 11585104751532957909034) (lf 1892579) (lf 3326271)) (node (lf 88521357631641) (lf 105015911309471) (lf 7315497005) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 12013854883) (lf 1153027620231151776) (lf 140203773452463)) (node (node (lf 9961593105864873607174) (lf 102265856147496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 778319) (lf 139105067180221)) (node (node (lf 30238247673875) (lf 17047249022) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 8389369947) (lf 3490073)) (node (lf 121508719730843) (lf 139101174472891) (lf 65428391780423) (lf 3457357))) (node (node (node (lf 13221568645) (lf 12886007872) (lf 13221568645) (lf 13221568645)) (lf 11342749829) (lf 14295867589) (lf 2056419)) (node (node (lf 10805715085) (lf 11543371820) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 14698569875) (lf 141304358985967)) (node (node (lf 18143619768341) (lf 16912449622) (lf 18143619768341) (lf 18143619768341)) (lf 11437512784544503578646) (lf 139103053717709) (lf 3227943)) (node (lf 6375596059) (lf 35738356244511) (lf 7047274537) (lf 3277151))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 127004935774371) (lf 180326886834184) (lf 15638143161)) (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 4228243495) (lf 121510599237781) (lf 3195139)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 6376103969) (lf 3359031)) (node (lf 35736342749209) (lf 96114251527134608588390430) (lf 16846266603) (lf 3539303))) (node (node (node (lf 24740957888517) (lf 92369446043676) (lf 24740957888517) (lf 24740957888517)) (lf 101716168335525) (lf 7315497029) (lf 17114833147)) (node (node (lf 5704491029) (lf 116561118134336) (lf 5704491029) (lf 5704491029)) (lf 368681) (lf 1794139) (lf 3211535)) (node (lf 120407060603027) (lf 94905178124557991190806554) (lf 15504007331) (lf 3440961)) (node (lf 106113677893785) (lf 140200551833775) (lf 16980484301) (lf 3539315)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351717) (lf 581699) (lf 909421)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 129204227498147) (lf 1827023) (lf 1153060609606910172)) (node (node (lf 47832447000599) (lf 1695830) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 6241820749) (lf 3277083)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 108203214755541699262988326) (lf 3391829))) (node (node (node (lf 11074183301) (lf 1695751) (lf 11074183301) (lf 11074183301)) (lf 30239321546787) (lf 954875284410613892) (lf 1859763)) (node (node (lf 1543675923) (lf 126455380754476) (lf 1543675923) (lf 1543675923)) (lf 846771849111306380) (lf 1531274456545771588) (lf 140204578693311)) (node (node (lf 10330320810210796666888) (lf 139654889193596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107957927) (lf 1135028616763703500) (lf 3457321)) (node (lf 86441664369572614550798358) (lf 69823350956087) (lf 15638257833) (lf 3408225))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 1695949) (lf 15571026104)) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 990910679573217428) (lf 3293443)) (node (lf 7969822190145161576584) (lf 12416639129) (lf 193520355475488) (lf 3506487)) (node (lf 35736342732825) (lf 106115691405471) (lf 15772442795) (lf 3211631))) (node (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 128104447402121) (lf 12249124504285601103884) (lf 17114816747)) (node (node (lf 117108257235091) (lf 139650862661696) (lf 117108257235091) (lf 117108257235091)) (lf 4362412049) (lf 6107586587) (lf 3326223)) (node (lf 981886983952621714) (lf 105015911211163) (lf 15906660549) (lf 3227973)) (node (lf 864779649745649816) (lf 9371810785588483047582) (lf 1135037413930401964) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 2751766533) (lf 1630403) (lf 974899)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 5839167571) (lf 1153060608667254972)) (node (node (lf 84023517438318590189256710) (lf 16913129596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 169328146415636) (lf 6241755165) (lf 3522845)) (node (lf 8117414155484147122316) (lf 864795044787617948) (lf 131407143526567) (lf 3539285))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 56628540153895) (lf 113263053914246) (lf 8523800663)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (lf 8707709974640019669132) (lf 1531274456545656852) (lf 1153061708313116862)) (node (lf 1261025489527668744) (lf 105015642742935) (lf 1826911) (lf 3326251)) (node (lf 10671579287) (lf 34638576148511) (lf 7449976939) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8486285992611741450374) (lf 1794255) (lf 8389615723)) (node (node (lf 1946329107) (lf 12482953274) (lf 1946329107) (lf 1946329107)) (lf 16040583343) (lf 47834326425623) (lf 3449251)) (node (lf 32437539397651) (lf 12416524441) (lf 7181492323) (lf 3440955)) (node (lf 2214797329) (lf 140200686117047) (lf 7315742765) (lf 3441009))) (node (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 1044928033423917192) (lf 15906480325) (lf 16846119099)) (node (node (lf 117108257235077) (lf 14228676692) (lf 117108257235077) (lf 117108257235077)) (lf 11215908652483279650832) (lf 16846135515) (lf 3227925)) (node (lf 10477894764999764770828) (lf 7010609527555859234970) (lf 15637979301) (lf 3408201)) (node (lf 2617548835) (lf 106115691421857) (lf 8523735143) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x243c49186dd125619c44a9863101fa13ac26b47378cde248c338890f025a1cdc3478abd03b2222255ec93f06c11cde09681cb0cde248c338890f0dba24ac4a98a210cea19cc31889e5090e11fc26d81d9111203e40ce836102ee070420746e18dc21cda55dc25506852a9624085868f171e2c22a46dd954a1b7255cc54f02712ad61aa8344956303ac556c1e102712a3e0658a8e927f24fc1cd869e8dbb19bc4878923144219c455a8889127e1b7406b80eb10da2ac455688f695631b2454e4aad8cde18bc17c88a30b76160c11686e385e622ea36ec66f0dba1b2447b86e30e8b0be445146e38cde19d44728305155a0c843a586e30f3a18bc2dd8581084a2ac236ec66f121e19c44918ab5111224fc33a88e5060a2ab419087450dba1db434f839b073a23dc45d82ed114616ec329835506be234443683ab12e92ac655884ba956f0ea41a14ab58cde19d44728305155a2ace19080ef0e961b8c3ce851b09722ac624f8930955f07645544aad8cde243c4918a210c5e085c2c185870b7611f4451821d11762a9c555c2f911ed2aa602e813e954f0e64364869e954b19bc48789230bde2882551c35306892a862db8582953f03ac25d4a9d873607bc34f84870341050e0a1827a953717bc2c14a99849a0d0a54bc42f0b0d2a5611a85969527020c1604a9185aa08341514a8f837e05da546c7bf0e1d25664ac870a95170e4c14c82be95130c144bc4a658ace16dc5324a8794da08bc14085830b0a11fc0178436950b16cc2264a838c8a08fc1964a81808601141984a7d8c760e242558a7c94ff0e041bf867f14fb06fc0ba4a7b847e16c41364a718a5229c253cc0eb06511e8640487a094ef0c4c1e9838287a3023c1e887638de61f643b14a758b7608bc14046fd800603cc36687f50df929ce1188229002d29be3188a6e94e312ac26d4a6f89aa19c4339842f08d129b611784350b0929ae09280a094d3072c1fe4985930a1d6a533c4ab09a929961138582900f201c404874294c7256c3fc4a618ba618ea52fc5690b01297607f84d894b717fc2a286aa94b30c141904a57848a090c4ab4a558fee1b3a529c3830a0a1b02528c65d0d09293e182832712de1a120fdc7f30ffd07de0fb809303f5293624f84e48d5b03ac191862b09751aae356861b0d55292e33483669493187c31286a8948f1ffc3ccc7f30f31291632083c1065d290e3128686947728ec0508a4182d60f9c1c14a3b852628ea51fc35d13f128f62ff8618936f1b144db47898f12115251dc3e507011c76371871c94731b0c34d4a378f3a1b8c3a58328946b0fac1f680a094670a541c34a318cea19ec49b4a2f85360e021ebc3d507ad28b62a286a8941b0e0c1c381bb141928ae1ca869a94530fa41a24a2784a20f941a04a258cde1a6a511c63509ad2886338867308d1287e299839b0d350f8e1f083e30141287628c855a93931b2432947c593921f1250dc3d30689286612880a0942b13ac50a4a178d86194250ac0fd02a9284e11682849423260c1934a0f86360c6400b4a0d85ae0282505c227050128262b38580940f17c42c1471b8ffa1c6a502c47f08fa1a5a501c66f0d2d280633d838893ff198c34349fd849a0c541a349fb8e9a0c924fcc6c90ca927de1ef86ba93eb1b8c3a543d787ae02824f9c25113e30f6c1a449ef8f7e200a4f6c1bb014127ae12882828e3f1b9438f49e987b20e0a4f3c4ab09ad1b7e36f87b893cb1a6434f867112a5275631a856b13aa13624f1c49f0975278638087138fee1c4a4efc55b135726ac3cb49dd8be21a624edc9470ed91cee3fb873a91ff23fc00b49d98c6a13524ebc83f122602824eac0f7002d274e25680d491af235c415801693a316d432849cf8d4a27364d087b49397070c0ba49c990121f6a4e3c3c10d51271609c89c38e9e202438349c18bf626fe04784550dde1fdc3c449bd86860d1c0e28128937718d42618584937314cc34d49b78cde1a624dac5b50ca526ce3b887bd8f7e1ef24d8c57f09b126be2758656935b15543fdc7fb13571ff43db49a992ce1f724d3c9a10fb526364c688068f931fcc3e447598dca1d624d2c5bb0b05268e28d81dd0aa926864048806933f1f243f9880c933b19d431d49938c5e19c43398992933714cc34e4999901a1d4e3f9875293271a344c98468932f20344cac7f30f49264e2178580932312ac31d498f847e16524c6c8090ed51d36372874c931704ec4c4c7450ffa1c224c3c5db0d091fa631686870fd2261640487f8930725b43a5498181ee12b426b497f8fd218b24bec6450b2a18a4198477b80f20b0237bc77b0db7023c36d86f692f714842aa4979843a0c824bbc20d04c525d60f083fc92e70c143448971864625be4a687fe92db1b8c3ce496b860a0c8a4b4c3fd0eda259e3fe87fa92cb0d5c4b1c4eb0ca92586257863a92bf20243e2495d8ed6256e404874e92b31fcc3b7406f830a0604037815f02ba255e001808f0d9e1fdc37746d380061b4636986d092ab0c0c19147738dca1dca4a9c5290a5e11a24a8c7fd0f2d253e00184550da21fc43c5494d8dbe1d1a4a5c6630d0925260b88386928f1ff43a247418dda1fd43a0494587220ddc15e446588ca005a4a1c23f0b2a18a419649418c8e045c273493f8a5a14d4234493d848a18042ca493b8236151c1da84e50c560cba49cc51f0ab5) (ReplayFast.packedGroup 6 0x116622c8016883b107400b44238846005a36cc7690db11d9e3b487668e7f1da439f47338ed21cca38cc7690e31023e3d8808e80071ec400146d58fb21b522b2c7f10ac912a63f884a88e5f1fc4397472b8fe21caa381c7f10e051bfe3f886fe8eeb1fdc3c446cf8fee1b3a060c77501811ce63ba87388f1f1fcc3c747818fe61e02390c7fd0e411be63fe86f88ebb1ff43ae46f58f7e1bd23d4c7bf0f511e163df878488ef1f8c23b47938fc61f823c8c7e30f951e0e3f187828df7202437d44f9901213e2378c8090de118b63f7862c8f1f1fb431647218fd618b22e5c7d50b951bee3e885ca8df31f4c2e545658f86159227cc7ad09f112a63c984a888ef1e3c23b46f58f2211da0dbc721036d030637d80c08de31be4060408f8dea023a36bc6f1011d000e36b80028dab1b5400146d98db2000a56ac42715a9283e2318a0e8ec70be43b14a1986a6286257dc64315f52b260218ac8950f002c5434a3b862628ea49dc64712752b4620d8ad094a719fc52949d58846275254ec53515392d8e1898344927b191449e49ef87a627ba545c5ed1515289e1898a26948b0c2c52249eb869a27aa123c045048d0476021811c8493011412444a9883212a22b2c41b0ac9182624886088a97123c2a5442d882a10b202fc04100bd10f6023843c8243010c090411f8086047a24dc3e916c510de20e843680d701240354069809201a2249c493093504a602581288257012c095497785aa25da130c04d04c1097e026825e8c271264309425d809a0972131c04d04c512c621084b08c2312643084615893218522a6c4970a9910fe20f843e961b0b645864b67959a1a1a5b2c49f022e139252ac705070b0e140474701800629543804b0f8a4a2c3a5b1c67b0d811bce1848307043e1b4a1e5c6f307951b3e367800296c308fc1364b5f8c3217f417d89be8feb0da43b0c7750ec11d6e404875a8e4f067406281a08d9b000c11186cd0fea1c9a4bfc80912fd2d760b2836c96b708d41984b59852a0e025abc67d07012d5621284b696a70a5c10a46d182ca000c368871486ef0ddc15b4b518c661af25a7c4ff09f61af255ecabd06452d36241848505792d2e4b78328969318cc1a14b47801a012c00280490212053a1a0c74701420c4c025804d06811d1e46d8746968b0c4c1c88b4096870c4c5a0c67d05320e0259fc67d0b9a1aea59ec20f0c752cee0ba838296730f6435f472388722a12376c08f03ca1bb43fa8722966f08b42c44b0f81de2c3a59ac65d0d0d1ca63fb87288ec70ba417d83cd879a1bce3b1808e870b1f64379437f870a18cc1bf4b338bf2169a598c4830a6d2cbe1818a82941f1404596819700fe283a596c4ff0a020e0a595c8e50a8a237a594c079032d2c9e24f84b8964b126424a85a694330d141a1812514312bde57b80d483f719740fd4b2383de14e2590c3a9021a0d221eec3dd07b6028258fc499092e231c44c891b0d7e0ea45414b1d809a013c2d34b1b860625e258cc6bf0d7a126431985d30686095430943f187de0fc40504b1780ce02ca58ac49f11e12b8e3ff8ae293df0c4c1c683828f3b1e744f7868a96271a1c31184b69623127c273453d8ace168229cc53d08b614e2587c1fb06451d1e41580a083f71d1c0fd8686961b175414f4b0b845e160a584c305064d2c1e252854109c52c1632e86a8960701e40f681a096031fd436680028eef1fc43bb4aff84aa168c35983428dd31fc43744afd8ade18ea19ac633066a1aea57dc5ad08762be622284e30f4b1e843be46df8dbe1e9257bc19b032e13f4242853693e70d344f94ae7822e0c0c5734af59262191c4684af392be1fe2578c32315df260c25c4aed8ee60ff2575c66315d31484343478d81c62b8222ac78d08a92b9e1918989026d2b960758ae095c7176c3454ae1827e2b7e4c4832295bb0c0c1984adb8a66135a56cc34504ea0d2a4f6c347068a0b6c4f64a47959e291c3434ad78cfa29da56ac5ad08562b442cb859304862b4e2fd894e95a3157c2b0894e959f146425c4acd8c4612e2565c30306412b26089810f12ad2b1e18183248f2f1e5c22587fd0efd2b1611a8346958701742274ac1864a2af631584b894df1a2452384b8944309344de49e5822e191c19749938b7616123a0c43b0b2d0bfe17f8741011d254e0ec855a8e171c2c3f987b90ab51cde3f9870a8e231c3c33789230ce2243c36e892b12a6264c3248a6e8dcb1b94388470f8cde1c3c45185bb15791bbe377808e8e1f19bc36e892b121e248c510842f0cde243c49186dd1256279443687370ce2254c33a88e50c62136c02e870e957f251c3bf49f5931204fa387c0d7027e1c3c18289f506452af633789310ca6279443687370cea23941aa835b11a223dc3a7c30b0756045c323832f0dcf1d3c373876b07f9279633786dd1256279447b8a7386ba258a4f2c3f90cde248c338890f0dba24ac4a98a21109e19d4318862f0bde10bc4f284db0b0e03f407b8a73073d24fe1af89628e6f19bc36e892b127e21b439b8962927f19bc33886730cea243c4918a210dba24ac4a987370396248c48781d903c2222447b893f07361034243819d0382068406281768e6f19bc39b88a306be0d6c55e47378cde1cdc46883510cde1cdc4688357157b21b40f088f68e6f0994337832b0e6e21b455e888903ba0d7447b4abd8cde)) (q (ReplayFast.packedGroup 6 0x16d417788a9114e229445b830506a22eac208874307520f7c4d08bcb11752fc61778bec97df04341a54bed915222945f5c3510ca52eb64768bac97bb1c9c2f8869f154e2f725f4ca7917cf26245544be592d60ec45f04b8f80162e3a5f1c043008204ea5d1c3b1174625aa5f0c9db07f91c9e36482f9175e234c33487270d922ebc2da88f300ba17fc31e88f10a8a10ec38ec71d0d491c9e36482ef0e4e22a25efc4390bf21682393c6c90e4e2f761ce8bdc8e4f1b243938bdd96fa21da393c8ed0be21a7431786710ce616042c1803b04521f2c00980830e4d2f6e1dc83bb0dad2f6633483b114592f5e2e6861297ab231c00a800b00261f425e9c49f155a13945e8c7a10e0d2f3e3348a2c979b159c2da8582979719a40374bc98a3612fa5e3c5a10b4a0b7430a4bc589da19525e0c6a5132e138a5cbcbc105f22e5c42d4bc38a1a145c22a4bc18d922efe17c885a95731ef42ad4a2d8c7e28b2037c63d0bfe1a9a018c2f9006224a443588e300de2ae25dec43f0b492ae6471886b12520c2c55c892f0c8e045c198823f126613b44e847e1822e127c3a1874b0f422a344b687e0977708d41364bb581d60c943a486e100ba29ec07583250e961d2454687850dc22e7402e85b3155209b454281d1047610f255cc0eb0ea21d5c4a38a8d064a086410f8bb48fc31f8455c84b8976b2e7448e890900ba04ec1748ac880df23d43638937123a24244248bb50ea201bc4a38a88976b0f04334864106162a0c1968933046a01742b385b50b4616942fc84390d4e1c76542836f8f022032037c0eb06160f04334815d0c821d443ab895b0ea6251c3ae8951151a1c744068325173a1aa43538219043e15242a185fd00de0dbc2a78b8280630be401888d30d922ed45dcc2ef114d2e4e0058b92976f279446f4bb587322e521b7c08f070a1cf438b829102ca0dba5d9c5430a9226fa5cec05703be04fa38ec7b516f101be09f813900ae2b22018c2f900de00c41e08baf0e3a2e664778b8b97162e7238ec3c1175e1c3c34b869b07520c2c5d5874b0e921ef43c9871d07320e6c1778b988de3128c08786f0973322ec43886bd0a7e076428d85548e3b176c195836111ee1aec32985f90b561862018c71d00622e625cec2ef116500c61858bb3171622cc10e80310ea22794492431f81c62aba018c913128e1d7418f803101c622025c5c91307322e745c54bb397660c2c5d5874312b6279417788b496f307645bc4b9b80162e6a5d9c5f1154d2e6638e830b065623bc1b08bab0e86256c54189b511e51c763648b99175e1c744774b83894612e238ec30b0cd20574075864100ba2e0c08981170e3a2a0c40d88f3046a17c42da85670b06168c10b85f9064a201c3534bb1957e113a38ec05d105a1d543a9871d0f0620340ef8a850d4e17fc21e4baf8d921b0c47b4bad802a004c00587ca97331b2417788a88e3b1d543ab8783151a2e62145c5170ab50576320823b0c060cb4038c9990d4d01be5d6885a80db1d2c38e87430eb606040c2815d02c201b403886db00de1154145866b06cd2eb63648b97972e0bbc42a403187361a7c34d865b0ce219cc1b4815b0336067401884870026041a5cbc86307322e5a5cac8db17292eae075832297530c0c5d3c0eb174b0c8c5d1c94717431db44ba4b9f8f061c325cacb9d17292e5e5ce8b968b8f171c001873d05212e7634d869f0ce219cc2fa800a9737004c00a876893c305944f0811e97331ef402e85b31552113c25a855a972f1a6c34f86710ce617d400a80130fa52e5634d869f0ce219cc2fa8b93802a004c46b4b9188722e325c7c01500261ec25c6c05d15092e2e34d869f0ce219cc2fa87f7802a1fda5c2c23b17092e261d48b878a7e1af25c2c23715912e0e09d89c314892e0621584be96ff017409d4b7d81ca146c5bdc1d90e162aba37bc23f066110f624686f708792de628d855a96ef16d42b38b758b0a160c5b9c47f086d2dc6320832c96df182c2d04b6d912e224c4ab4b6b837e032c0954b69872201e415b4b658c62135a5a0c2eb0bba26fa596c3910ef52b56305856d0bb1293e1e9838b069e102251dc3590811283e14a8b570029280618d8b41002527be18d8b2d0a6205b4009867d070527a618188230646251c3a849778cfe1422487c5690c75242e18983e91401241e18d831908c50ace15982af0079240e0b8867f13dd23fe18383090da523a6241847f09b5202633f88090705230e18983e9115b19ec1c0489580c602ca43dc67b13d1217e18d89d2902f140433f8817107f0c641c3483b8c621362419c63909b5208e181832e90370c0c19648178cfe118c404831b070d20260b984628ffb244c14a829900161fde00987d88fe718e418c87f1883a136a3f7c64515a91fb61c88a0e8fd70e4451d47e38cc6293a3f0c64716c9005e42580168fa7205c3e947d1904e1f423e5c82f0f951f6641f88fe8f87210c3e147bf908e1efa3d8c81b0f611eb642787ac8f13207c3c4476990461da2234c83b08d1107e027841e8fab01344bb443f892a10fa21ec48d082e10f2234c83308d1005600a84688017002c2344013802611a200bc90b002d1f4e42f80168fa3230c00b47cb91d2005a3e1c903002d1efe48380168f6321ec00b47ad921e005a3c4c895002d1da6456801688c7118c00b441f883e005a210c421002d) (ReplayFast.packedGroup 6 0x26245574bb999ae042c1cc8bb8946f237c51f84eb11ba127c673888f19d60e6c1cc8875114e0874077851b146e12e2675cce7111e33ac2f88bb899db0f843094ceb947e13ac46e86c9197221d428d88df06ba26d447086430d3226dc32d86dd165633a62ff89ce99cf16ec66b4cdd8b261f343e487a9101a138c3118c72821716ec4474105820a001c0854cd983e2104a65cccd90d361a7c3398cb899b3236c296853519722e4c338869899af237c3648cd911c2194c1ad888f06ba21643288beb117a236c4158647022e335c46e843f00ba339406b8cdd01c621d41cd8cd30d3618c4339867111d22e4a672c3031386338e11a8cb699af0c0c07587e119ae0c9266cc6c917d622f41818cd913920d741ad8859111e08fc02e8ce311bd270e19889c30275338e322843b022e0cc43aa8ce18f06113266fc51b19b53376275853310b2038c43a4cdb893e12e466d84e299b333642d688e099b725443d14cd98d9226d41ad85b3111d335e10b821d179a17c445349e981d627a2667c97f0e8532ce669857d0bd2333c659869a99ab334c5ca85ed1965334e34c869f0ce232ca5e8c4e517a204e2668c5af047e17fc1988c8d0b29333e46d86730ce232e454b8b929967236c2948cb2999b19bc31d4ccb83b204e2664c62f0b01331e3d487cc998b1b0c35d4cc3933201ba660c6c30ca932fe2ad8cbd8f061eea65dc2290462119265cc8db0bd217bc5c94cb78ace169265ac63909ad32ce2978b9299632cac2aa4caf917a198c4674cad8f1e1ffa655c3b51953074c1fe4ca786620cb436a81b10e0a047a4c1c983064532960f08ae499470ff44ed8bfa99430b6c16e86ba99330b5464c4c9f993a005c5acc31916b1327618d816d0705326e60c87709933083414f4c9798ee156264ac3510ca9324e18183b7065d1ab64a389510d59286e1898a1a98f31b9463c4ad395a2165c2c9823915a5324628d81d901ca16ec450855b0f821b945544c8f847e2a0c2cc8c8d8f221d52645c0cd0255322631286a694d70d3c1ee8343068a096c5354c87894a129c4a74c85853a0852641c315062e1072640c1150222255a63fc58518fb18d426c4c7b8d4a269c30c4c79887601743c3844c98ef1cdc3dc4c7592f208743a486e114f51c8e2d9868518e21ffc2fc87810e461682639c63f0a8a1a92638c68518df26a430c4c6d8d0a25bc1904bdf8c7e1e844d084e317be1a92635c4bf17e6109c4df4c6997f6319e4b789fe84bb16942d082dd04b931961b480bf0b870d9c1b485c302ca1c6422a4b738b6a2dca631c7a90ead2dce2b385a50b42183c12e8009040e2f345b98584939f273c2a84797882e106420a8797153d31860ef8a1c98bf146424f863f0a8a2b3c272812f0aa931761e0830b179e26644f24c5b8d8e194a62cc35107be1b1c2064c5786160f04541899917950efe1df83bd0dad31563ff8799096d314e098833098a3128c25d4c4f834e06cc2aa4c4b875e312c1fe4c4d83a204f2625c1a506d130b61858113185931263138596988f18ac2518b5c80db1dd4610806d137d31161e086a698871c4c0b24c41909a24344df4c3f952610da61ec1d1022604f261dc3df068906ae0d583689873178c3414c379502209261ac4910c31304e5f18c13137d30ce4578821115626fa618c059027d2e161968b85065d30be2b58586985b0efc1974913923e00540058013002d1fde48987f6985719c43398bac958b04345624c2980ae075409f4c27821a0d12612c2ef18470be445441b798422b24377854903a206da610c3c9078e1bba0edc1db0ab5307e0ee83fc983b14342aa4c1b8086010409e4c198f7a156260bc421084618ea60ac48f0ab1302e28b85508a2712840b08513181613e2609c419082a12ea608c1cf075e0ff2607c8bb181b17c434e4c0b894213c425c4c09894214342a184f8980f127c2518c058e020482601c491091e1a925f8c419083625fa5c4c6690a922fc25bcc669078601b630186a6806300c444788a100da226c5c488528e4f2264393406d911e226c036888d18060c2c4298891180a03ac36e869b07360c8c437874b0f7a2de2602c3c10c82226c42980eb13d2045c44e4c0390a61b243618891114607845fc4c018bf2168a5fec78f10192fe60758be480db223c44d806d10a51c9e005801500261e22036c0eb00da1c9c4484ba387622f2a5c4c0eb0e4f1c9c075896b128e1db43a587bd03c22f941fe855911461b745c447278d862e8c451406d860a0d443648727111603ac449881d112e0b94209841107360ea41ef886f1146146c0ec855b00da1ed4193875b054e292a393c399082517161cd886e806300c439388cf11c624a42e28bf910d60d445fe893717ff0f7c2084bfd86a22fec3a189a108220ea45e589b512652fee1828baa8b8b171449b86c717f117162e28bf985f223d22e2c8e3060a21ac49488cf06a20bbc17482fb11722eac334830501d6247448488490e861d2c3a689a1151a1e144b685c500ba2df45548a85110e074421e839700de2fde1d484088b8b2fcc334849f0c7e2f3c2a284b90c5a1a941e283c30a2e17144df4bf58bfe18f43524bf38942143425c4bf1878a1aa25eec051027d2e6633885e90d391c9e3938bdd05f22e623fbc00b0fed2f7636482f911dd1c9e0188726972f0d442094727972e0be43938bdd17e2))) (q (q (ReplayFast.packedGroup 6 0x1dcc37283fd164204f21edc401111e237c2218859105610fc02e83db0c6e0c0418b85a518be2384321843b0e3a234c0f08ae101ae10d4419850b197e2a1238ec05f11c61b1c4728b2b0cba17fc38e43db8802223c221885900ba237c1a18347075204344ac88d30d8e0f6c472863f0b66296c47085a50b4e15b430a495983c20ff44ac813c98bf20ac69889bc91af017c47188e50cba32c43fdc7fb0d0d10061aa85bb11be110c42c805f11c620ac6a688d30d8e23945958d4b101620444a887a90f7a317c4bd88dd10ea15642a881cb0a16235c4de8343068e03e420080cb033535361aa85bb088621640f08d4d11af18dc18b8315150e235a6a6c343068e0ea408683fd0ede1cdc09e80510505270617589c099f7156467d87b50f721e843c084e9026211326a5c63f00be238c32e8b0518e60ea42fc85ff0686238431b85b90b4535262dd822d04f9351e2d68a3c92f707644bd4d458b72169a6a1c6b305be0fd263ccc790f6d35062dd822d050a1dec2c4802f00d134563a686f386461bcc1944bdf8ff61a2a391c3f90d95110e02f88e31a2a192427588df11ba146424f844311a61b1c4728b2b0cba18fc2a889cf0f6a17fc470856717bd110e02f88e31a2a13ac46e851911be20ac21f864906ae04b441488d511b2110c30d865f0cc21c8c3ff87b90d1615442ad85e30a8e078c5a04723893e146419588d511b21e644ca8acf096e109c3c587030e46238421d84e309ce151c08ec0b702391c8e2b385a504aa3442221c49f0a321a1c3fc87ff1002200c3d087810f321e4c3de8acf096e156c06b842503961c8c02884410886053c691810d0bf22c44321853d11c11c8e69f88e10ace16942c082550bb61c8c4474d3f8b5a10ec2264d3d8a322394595865d1a7734cc3434d398f7a154268ac3570cae34545e24d378d0634ce3fd85509a53237c02f88e31052235446c868518e21fe4400880305920be44d087930f7a234c36388e5165628b42ac8551035214742878b5e9a2b237c02f88e31a52197468a4d2b8dbe138a68ac8e50d8e234c1ab8d149a53190c1ab86570b56017c4718d290876234c69b8d2b11ba34d434387ff10061e043de84450ab610940ee8d3309b134ae28c849f1a5534de21d86430b560d5c02f88e3093a34ac28c8d3711b934ae34387f90ffe200c3d087810f7a139c226855b021a01446954d378a16017c471852110ea03f426e8425093a18e432185ab06ae236c4158d2908761114365877d0f42139c0868a15068a054c05883f09a6b142c29084d71a6703f443a4d31862a235a697c5670b4a161412a8217159622f2670c13d19c21c32696c5450a8e0f42695c1cb02ad34a6363836f11ca18f42ff810d11be2cac21d8c73132e13a2692ca51076e25a2690c5190d15347e363865486df237c321835100be238c2d588db105610ec1b781cb03d607cc0f780a110ea27c429082350ab61ed43db895f12ce165c310868686df237c21d864306a2017c47185ab06de13ac32488dd0a322b4c2268051029e035c66d853f16560f7c5a8cb5106892b4e02f88e311ba146424f843b0c8616ac41488d511b21df43bf87a112be25445888b07159e12dc2dd80b7084e0094569888e86df10ec1a8805f11c632540ab86c700a223942ff865d089a0dbc6394d19862a09641a54cc7998e13a268bc35107be1b1c2054cff886e17bc23e8cd38d3a18bc2c14a378ad616142c185ef086d27164e2882280bf28dc4698cd30d86017c47288df1656344431f835f06aa216445e81e1022e0edc2ac88230eb21f0266ac7570ea61ea44068cfe981710ec2cc4c09979a1ba666a858080bf017c51b88d30b5a16cc470888f09760bcc45344bb8be2346202fccd31a2e192451b88d30d86239441488d511b2348468f81d303c207740f1885909d6237c46e849f13560bac36b86ef0dd21c4c02f84bb0ee926ae28b8427181626ac25b44bb8c7e199c28685510f6a1e846048a4d017e058a02fc49f0cca17f4639880b1022203c4a887850f26348c17c844f0976006c02f4d0d8cca343268fc5590f6a256c4d08d1f0bf217fc4708d291a4a3442694c5670b45349e24f84e29a4b08d412a88bd0c820edc524832c9a3f15643dd87930f721e0417c82f3111e229c509805105f2223c68f844e9a470be44478d1f884a347a690ccd30d862caa68fc61905e6176c59b88a69a3b11142c98d1b92be1df268cc22d1799345e51b88d31a2b195c689c5bb1a230be44474d0f8bfe01bc35586651765343633389be94b723942ff88df1656296c21d8811101e1ea43c88d0b89c6342631385929a0f15b431d4d058a52135a681c6670d4934064f2862b09c92fa60758be899ff13943118a2c99fb1694103825c99ab00ec21b4cd399a6223c66a8cea99f715643da87c10f421d34271862b0645335651b88d305e6229c669888f06be21641aa88bd11be0c0c51b88d303c2045c67a88dd19aa0e7443a8cf981c633de56f813899eb0c0c07587e1175533ce1af8cea99e316e43294cef86aa33ae2dd865299af1b643bc4cd3946e32e617c88d29967276c1914b95972a229a63cc95109712f162da88e0977315142a84a378d92335c5dc8a3719a615cc6594a37946e1b2463c888f06b62f1263cc8dd177228dc42c88df19ae16ac36485b51972238443a80e503b231e45544ce78652) (ReplayFast.packedGroup 6 0x3404470882b01d610fc02e8ce49a5f09a409d4875864621d43434d23842e1612680c36f117a27d411f85b1191a237a674c36f060622f2646c645022e10ec57184e70c56189c1988c8d0b2d2b8e32287ab0f4e1d643c883310c52165a199c23f066601ba4e6c05f11c61974350836f117a27d408b8647165628b440988110eb21ea468049998d5227342aa433393320cca569c3030e9a1d646a840718c8216942d082350bf201c440d4acf81fa13724fac85915a6223c1af8d6300be238c6748cf30d8e234c1b788bd105620a446a88d90a3216ec46f843f0c8e127c4fa88e10ace169411a8acf084a12dc3ca879912b61ffc3dc881b1a621a2c2a88a1d0766178c0f18b50959f159c6978581129a2b8a4fac49f06de22f4323805f11c6146441488d511b216b421d89f5159e12dc0708d2b0fde1f1c4af89670fb61a2c30b8d229a5719845838d2b0d0d27d621d85ad093e191c4fa4ce986be358402f88e309d633a26b3c5670ad6098a6b2c5b90cad358e46e84eb1ac316ec32b4d5f83de03f40a94d5d8a321a1a6adc50f1ab319843434d578a3a35562f1868a9aa71a1c34284730a1e1e2a6a8c32d1a7b099c1904cb98cba1d443a98967101a1a1c2a78b0495a7216465c8ad29a6b254425b4ce99a7a237265cc35d19712b4e42c8ad311bd26a632e8683135228f2569cad311c20dbc132882b087e16d42b38b210b4a09742758009040e2dd2590c5b50cad2b4e65c843b06de22f4323805f11c62b4c59088dd1a9e2394595865d19d234d424e85ff178133a659088dd19d2353e363896299d30dbc45e864700be238c4728b2b0cba33a23d2c7a509d12c865698b209a53071c0954d1f80a20562590c49f087616c41b788bd0c8e017c4718519164212dc2138d290f4e138c68f8b2a95a713ac46e849f00be238c2d8836f117a191c21d851916422b3c06b84b7084e34a43d387bb09c6139c595810d18b62b4c5428a1d00a234b60e5814e9a5310ec2d8836f117a08fc323882911aa23643c187910b2e16642af8d289a57259c3d14d2988762a14300805b16a2344e695855096a3151c2a089be9643127c21d836f117a191c41488d511b227d63ca879b0f42257c3c184e7160e04643f7844491af27d4194487581ae142c26b43ff86520c8407388fe87b71bbc36b86cf11fe036c191436f86de234c590836f11a60f6c689865286df0dbc46e83db00be238c1a88a7310b20ffc5a888a7172e0e5c43a852103b22ffc46b43ff87fe229c5a8c3db17d616ec177888e8b3b27dc35f86790a990ffe0e5836f11ba0f6c1a88a7317d6017c4718d2907fe0e5c43a852111ae2d440fa80951a5a27dc35e854d08ce13ec6a7859d0691353e2558129062e030c4c8857509b534b631986770cf20d0c2a686bf0b3b16743094d2983960f6c1a8805f11c6236c4158aef10ea148446b8d1187be102a5a8c1b9037a2d42577c1f107ba102a38ec51915dd0dbe38e84b307b6017c47184ed06ae26d432988e10b76223c69e8cb906ae0f6c1b783df028a104267dc5e50d1532fe1aa8cf0996310ec2224aef81d62bbc40287ff0e9a1e6455e4aef81d6290c3438bab0c462bba38ec71d06a2234c590c3551a211c761ed86548887085c19443db996234b4221885916420f6c07588dc87b7237c1ed88d30d8e239402f88e30cba0d442218859105632fc447843f00ba16cc38e88e11a52176c2da8567179a195c2d08bc70b0200ec2e98c5f8986320c31d4bc5884a136a1edc3db0ee21ef43b6896700be238c62f850f088621640f08d2d11be20a446a88d905fa352c2a3855887b7110c42c81e107b6237c195882911b20be417e888f178a095447086430b5a10ec67d4c5f888621640f0805f11c634b446f832b1052235446c8c5f0d0e1a2c30d86230cc2353c3da87c10f421dcc17e8b41178a04542724d4f888621640f0855a98bf201440187730f7a0bf462f4d2d8886216402f88e30a3a178c6a788030f7a15442ad8b2b03c234b26a7c05f0d16238a696c6c711a532c602f88e30a1e237c2a086611a752c861ed8b21111e095447088df196210ec22188590656017c471882911aa236465f88d30d9607843508d2d0f0e2014698878b0eee16b42228d3f1a9b007c2164d318bba34c26a5c2eb168226fc698c65f0d092f165e283fc9a5b1dcc37283fd0272345617e82eb022a0f4265fc8df07b60954470864306aa110c42c805f11c61b1c4728b2b0cba17fc3528811101e1ef43c98d4712f6176c2f28875114e0e5c6a04cb191be190c221885900be238c24f8519159e1e543cf879913421dcc3dc8c6118be234c36388e5165619742ff86a498bf237c2218859065620a446c81e107fa15545e2c2eb1a592c8659088e50d8e32e2590c8df0a8a18fc02f88e30cba110c42c882911aa236459081df03a22f1452887f913421a9460cc6030bfa26fa5e2c05f11c6197441488d511b217743c589bf0c061a9468a88129643017c47188df1052235446c8b2114a217743c58bc50e961bca5e2c8df0a8a3062590c5451832200a52dc49f0803146452343db87b60d4446984011a2126b624f80eb159d25664d6868687b725641ed844309da195a4acc401111e237c221885912b2234c02e8bc50e3b1b1c472863f08761c724acc8df0b6a2384221885903c21004447805d087625643c38a8492b3)) (q (ReplayFast.packedGroup 6 0x18dc5308dad137930262b385a1178e11742e68c08887f159c276843f0b422f1c2e985cd0b0210d462f4dd1812a01a44f543e5862609441f283429b9f00bc1424dcd8a8a15626e5c38f062629dc6e4c1bf0689371e1cd85350d3d371612a8d44976f16b42ff8bb6944300445104dc3884a16126e0c1e30ab536fe1c8816d033d1b7e36f84e89b7b1514516862309c536ee32e86a48b9717ec14685ca9b730e744544db7896218ea663c6450876045c66385929b6b012c02683489b67220c1cb88b49b6301d40cb4daf8c361a120e4c6bb0d7207242a64bdf8a4207745ef4b1392a2259c5894da194da10d46d085690a6214ac0054dad809601341a34dab83b214845efcbdf0ab50fbe12883ef068536a621d85ad0f8e1f344b387850d0a34c46a98d3f088a178c3bb8d4c9b4f014469f4b8f84fa00b4141460f8b4e16943078b8e9b4b08b44544a21862a28826d1c06304560a1254cc3151531368653681010c6a136a6cfcc4909cd252614f89489b3b179452841bf819606fa6a1c2550b460d0c1a381c51a85366e18983d3068609446c146078c7a0ee430386a69b3308bc1424c7983ba146c63c4d978a3215143dc85509b2b1ee449c4bfd8cd22f641858bfc9b2701441424d9191e2363e17988b49b1b362c1798baf11e9362e45c86c3117536264778d8785e622ca6c2c8f305e622da6c1c38d0b2210226c0c315062e1f2a6bfc8ef0d9224a26bec2d7053d35ee36186529af3190461086ef0a921aa263ccc790aa935de32e85451a7231cc30b8d369a7334e44084d758932125c35c4d738832105425e42c383c60fec1b382010586255a0dfc1bf025135c60738053027d35be03581569ad3054c01581569ab3357444d4d2f8e9625344b687ff16cd2f865f08328977b0c5420f47e38bca1f8a58ec2550b722c741a183490c6e012c5de4ce981de038c4324b1d8b722c7412a82df171e33762d28cb3809e10fa5c7ccf104aa2e3a58ec2550b72351458e843e989b07742a28958978b07744acc65d0a422562574c65d15d1298618b834305be1acc1a380cf171e298430a4b8f8c6e15b41a186b30c2921fe43f8b8e97830c4c2b385b50b4a2f1c2d082590cfa17342ea863b179a16041c480d3007610825dbc43b0c7e151466e86210c4e2f025cfc6750cfe244a552c2d705b60852243c48715492cae54189e510d1284e11f8c8c93eb34bc19848dd959a1a0a46cc5ff0b29229e28a8d58911f05640dc815490570ecc36b482981be0c8a2c8c1f103d202822c6c4fb169e33b435c436f9892138a02fc8dd111e27d41b788bd10561634320805f06b6234c1db83030216208c4ad8828821704c40998bc480bf042c02f86491899017e415805111ba223c02f88e30b22179450988a68b23017c471858d0cba1a143fc805f11c6163432e86a113ea0dbc45e88df1656045c2c848298ed625d22c6c8e50b1a2e7c469410b8216194a2c6c36f117a0c0c46c88d51052017c471836f117a20ac05489f503c22edc2c68cb312e22d02659cba513e92f1665983fc976f1d444ad89670ed61cbe5a083fc8b1b20ac4fa81e101520dbc45e882911b22edc3fc880510061dcc3a687bd19560ff41d986db0dde1b5c397855b13ea20ac098801b11ba0dbc45e805f11c620a446a88d90a1e147422a865f11be191c198858d094e1b3c0ff83208b1b191c3d0897f128216342b18248976f27d4415805f11c602a41b788bd1052235446c8bb716830ed45a0850f0a3a352a2f0c65f0bc21a125a0c6870d1619845a04b9f91ba223c1ad810b18b51646320895b0f42268427284e918e618ac21c85f9066208d42c885a711c12ae655c88029317045c18180eb13162eaa085c8dd02152b9e5cf8d3e90572b9c67488d311ba223c41589cd8b76316a415c9f511be20ac21f836f117a045c3238bc511ba223c096805f11c620a446a88d911ca2cac4e682c71ade23842dc8d691ae213943158331046a09f414185a51a8a00b42b68615012a01a26b8c65d0f4626544b3880d14a2185c6394d6f8cba10ec27487ab0f4626543728967101a04f43438c7303be143c6b6c51d0c0a26fa674c8df13ea017c47181e1178a0dbc45e882911aa236408b813d0e121cdc4b3876f0f720ff41d982fd0ab233a42a08b4095cf27d446e888f06b6234c1b788bd060607845e2882911aa236446f8647022e2b9c09e80e70e0e1c244ad894713ca0cc419083b303fe0bf41ed4d6b876e35465828d01931a25d2674c6850d1634c4330851d137d339617e8b418bc62d025e2cbc511bd313646e8d61111d2f161b788bd06060dbc45e89f502262f143838c4c978b0dbc45e864713ea044c46e888f12b61e844f283b5079206d446988e506b61b1c67888e1087613a246ecd0111c216d41b788bd13ea237c08b86471a022384415882911aa236421f805d19ca039c06d88dd0a8e16cc5e287510eaa1d5c4a386e1151a04f40ef8ce304da086417483da99c708ec11b8956978b0dbc45e89f511be045c3238ce919c60cc246ec9f506de22f446f8647022e3404470882b1aa2237421f805d19ca035c6748ce306621d543ab87830f521ef4272849d0b661544227850b1789338e68088e1105610fc6714d698cba1d5c3a98a8d0f521ef4406813d09ca31cc0ef84a5183214742a84d638f4213a26a8c36f117a27d446f81170c8e) (ReplayFast.packedGroup 6 0x226424a84991a8a388a22fc499092e126c22f8db70022394c1fe82f311622c7c44c809f0a7a098c0f08d4906be218a6dbce39118d117e24c84970936394c179845f11612e4e0ff895688bf126424b849b118e0d8c22b8b93163e226422f809f1c720ff40f0886306be14f46b08d4909d6098c108820f1b6d394e463876b0eda256c4a389671596255472986451c91394e71c80231a6223ec41b848b1046206c05b81ff0da6354c3308d570f1539460ff83309c9f01fc0cf4e4d8bc6149c3454e4b8bca1a1259cc34f1671386e70d83289c7b37e447f80e10645330e6618b2e9aeb178c70a4b3983de102258fc917163e2ce449186c705f223b258fc917163e2ce65db8e48963f0be447689231672236c6ba866f123e38f446383030cb6125c24c86bf0752099447d8837091614f458f8751128e1d744b3895506420da434286871a62008c05c82190bc613cc4a74e49923614f62da853c8f1b07643c64e39892e115c24c8e389c8f08741944e458756307a721c1e30db5390615683869c1b08ac7064e218616388271fcdf91aa538f624b849907be1afa71dc0b7066114f624a84990a792b66028813d021a2b625b8c303076e2dc271cc3a907562e4c3604e3586aa09f259cc49709322ce266ec35b0d9233aa517ce2d11e101ee03d8cdd145e041e08389a58ad62692083c1071c47246c6c1cbb7122d041e6c185e9020d360e1ca867519b314d42f7869c84272edc45a4107856a0e5433a83190012004400a81710a5a0e1c711820d042638dc4c8835f020d28be03d86750632100c2b582270b76160c2f785e9002a264451b44038932125c49186c30d7101ee2b5891f056a22e403d82f311e90de63658cea80f7247c71a8cdd1266003c1c68d9b06b6233c3228cd90d8e24dc2ff85ad1b060ea41eb840300f60de451786a70fb618844af8595046a38de11385bb04f90de64078793147901ee0048011173e0de403d819d032e14c423c8b17020d360e1c68319001e360c125829b07020b8433e861099b30e3466c83d7081538d62ed89a5844e2692517c38d123e0c640078e35145e360a71ac3d9147a24da66ec5b90ade093c66e4e33836204e2560c9db12a928ce07585190d0620143ff874d0f322b024c4c98902710ad61c8800f001228cc14a82b51c55283e1a88dd28e0300446db411d81e20384380811c856b003c0048a330722020c15a8a0e9c6319d44dc4e2b845220fc15f4b598722003c0048a331c56283c5ac862f152f08a42f98a969c570a541c882b51c5608a415f4e2b801e0024519883e954b1974516483f8bd638aa16fc30313c90ad614a800f001228cc1c88319010601e400a83d7146a15c441f867d03821fac1fb8aa505be0ad42ec4e2f976e24ca716c8f7176e23ca715c5f30029389644e8e25113d38a6361866f1c4f1a64241869a80b7016c2264e25976e228a711c19b033e02bc0424e2187822dc22e2c8a10a36171270fc94712ce290c1914e1d8a5214bc5ea4e1b81da23fa70cc39d0be219cc34e4a33872205c433f89071465385e07584b881bb03745c14e1585f60ba45d948ad87b222b2709c3d506fd31a628c8c689c2310d44194e0f853a20fa706c07f05810b4e35482d30d49382e0ef8057027938264a8896711b9381e4a88ac0907f19f441f4e0585260ada701c67f16af05c41c145d18ba22d5a700c075034137fe296869a9bfb0e1438281209bf7149424f8a469bf3087c10c86d29bef0d3c1a24df59bb224ba6f9c3910705324e3208c92980308d46004df182e2067a6f7c51b01de127c578497782e225da6f6c6350b0136f638785290d2d01b6320806c9a830e5c6a04c478942311a670c05919c1163633c858c980f106460346f181ba1bc2404c00d101132162b88c84972719ec33b8679172535ce28c8d769a9715146994c3585fa352a036cc0300d92d7e61a8b5e98d735cc6354bb586062ed2571c64715c535061ad8d4098eb0c0c63a4c478c46311a5fec63f17f9338e31f8dbc8b1b119c2c64aef872e2bba60cc49118312d462478b5099a3011467149438c8a250a647c64119a132060218c808cdb191464745138cda144a5d9c48f176534263218d089b370d346cd4a37801228da68bc3971a2d327e1c88c9e990f10646434c078086301a620c921188100c6132803096db20745b64a0f8632283a4f6cdad13d928860078a2093d70d344f546f1861a1bc23f9c31b0fe5202633f88089acb0d546b24deb86aa2c72642c31919091dee1cb877a887b011c21e4d4f86ba353a56ac67715a92dbe2b68b6e973722c45cd4b9391b62e4a5cfc67d173d37a61c881a1033601fc0b687ac855f248c00582ae9bcf083412f47ef8e861d2c4af87850fde31226f2c065050934d669a877e99c3077c670488f911e04aa6f1c0b100d5378614c83869bbf045c6654c498b5a1112571c33115c61d54273879118911b9e373881a9bb308fc6ec4ddd92de1a2a6edc09300ce04ac0ab4dd98b6232326bec23504f912262d68c8c855f248c00a80130f5900b603b8007007600b415582af070602cc244818b02e920260b9831b0022001c23388091afa0e1a6ebc5ad087634263d0895f1a12139a6eac2551ba1374e1e98313068537462db8cb69b9719c462fc5e90d3127ae4f582511ba200b413e4a6187a619d46e549bd85460aea2d3c5a50b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x399e02e8ae09ccb078464dcc9b07f9397e3228e5e9cc72334323892c9caf395c4974e61916a190c45b4e5f8c86232a72bc64312650cd61fc84011ca6247c30f81e1066a0cac3238d831082245472b832301c636dc6c88e5d8cde0e744dc4e5b8a7e15625c3c8a10cde1ece5c38558866b1004729861f0f660c8c19080d701c60cd41aa88cf10e619bc4dc839d18370bcc4524335842e0fe42008e53025a0d8419a864f13b219bc60d853310fe17a472c8569121e161c18a8317086a1ec272cc635098e161a60dc4dd0af61a5a19ac3f9025a0d8410b84011ca60cd44ecc2f911410cd632889bb13b20cd4266887f0bd2162219ac66f0d2e136c2f484350aee333419a8c830132184a4ecccb30ace16142d284c3066e33323d9c1e10e9625343de876f07fa0be417987b306aa16ec46788a50ca219bc2f8822d0d2e13342c447b387520784450888b0cde17c435e86970a7e142c2ab44018f66394c36186c7080227641aa8c1b0e3a36964648647124931fe0f0876f0ffe1cbe17e872e9837247c30f88cf10922474494864703c2395c5d547b39ca61b1c3d989d906aa388a43ac5db0bca36945e647b398fe07844ec83550c96193448f861f12820c8c190887501ae085c17e82f305d6201440187730dca1ef41fe8c1b182a15642ad81b509e2142c36d84d709ba288c3d984ab095a38e421a85830a96027432387d09283078430e861b0e861d2c4a687a1151a1ef43b787ff05fa0ff434286871a620bac2f1850f183630542ac81b50db626fc3d98417118225042a54e578e9625343de876f19560bf417586db0f6615642ad84f10a9531fe72986c313b20d546c149d99ca61b1c36189d916ba100630e861b11ea10044774b5d85f2228438e889a93b3192c3268e530d8e1b0c30f8b5d112223d44ec8323064221d406b82170ffe1e0402e85b3089e109463f49d99ca61b1c36188f50c36192c326874b129a1e143ff86850d0e176c285805d0b66113c491842513b12d7672982f903c21b0c450881d1126225c363812d06c20cac325864d123e186c30f8e5506460c8443a80e701c6036c17e82eb0ff22014401875b0ee61ef41fe85590ab606d427883db0dde0f44100871316b939560f0881d1126225c30d874b129a1ef43b787ff07fa1a1434385e30a1e30d40da855890eb187c19082170c3621d434286350bb6160a729c91f1ca60d5457a4e53923e394c1a888d1123e191c498483f926a190c498409d813a20fa715c09d1c550ad604e82b496b302745ac4d9b813a366a6d0c09d1b412bbe04e8aee8b2302742c84a6b813a29aa005c09d0015004e04e801293df02744f74a01813a280200ac09d00290f7604e83dc87e302741f84a35813a28d21f1c09d07c5286604e8a18868302741a049ed813a27b2506c09d14191fae04e87ea87af02741eb40a1813a02824c3c7ff130d394e48f8e498e8a23da71cc8a50c8e22d2718c8bf0c8a23ca711c8bf0c8e23c270bc5ed055d37160cb81a10a0205da5a6c083056e2d3401b81a09b6f21cc32388829b07233c323892e9a4717cc6914431820210c426e4d23846210cc2c44cd5813a2d0c500800b182d1006075840099730e547184b2589aa00e426b491f91f618fc31e891f12592c7e12a85b90b4d247e48f83550b7204b412a85a78ca632cc2d3491f923e18fc44e4aed807200d40cf4abf8c3a385a54ac89f14d30d546b041fb83f60c824e0c7bd135307442ac49238c3e16042c18425042e113c55f8320923f0be448f863f11e1247e31f863d0d4204b447d8351125a10fe2b385b5164232cc21f8917809a169247dc6410c7e232a24cc0eb0c3a187c3c3877f0e9a254424c48ed8b6a302246dc6cb13a122c633a869c90ff14cc294852f10fd22661d883fc906f0c4c1a34499953e0c942128d22813b027472444978b720d7c4d744958a8a335204ec09d122d122e1aa8656813b2edc04e44038d920e3c34c409d813a247c491866f08051186212845f8876312222bc1ef14750fce06d80e70db1027e2d6851913510276724809f013a23b41ad85bb18b6360c491409f963e226204ece490d02118422b8b1f113216ec22f88db060a02744ff88050e9a0c8410b809f0b0617dc15285db12d6008c3fc875b0cc61dcc62583f3106e122c17e82eb0dde1c4c39482230002080c10087e906da13dc5ef8164813f117c46d8305013a27fc402874d064225ac01187f90eb6198c3b98c4b092a0fcc47d88370916125c24c855d0c5e1fa436080bd07520b0c1fe409d892a0fcc22f83f9013a027a1f9c643122d027e287851d08be236c33186850ff21d6c18288050ee6312c47d8837091616b417e89c118e1027658f88990b76236c33188fb0916027c04e84970932176c2f288b1045a160c2ae862f0d820fcc1aa8519122e09f421d85ad1b522a52463c43b09c514f61d48a68892b117c46d892307622e8c24a8aec88bf117c491853d076e231c1fc8681163e226448dc6cb19dd14f622f89230cba2c7c44c8cb915da01bc48d853d118e1904373823516492bb657688129973117c24a453d963e36dc44c44958a7a231c491865d163e226424a8cb9166a1fe44d0806f123636de12a8b258b6e2c9224ac65d163e226424a849914a21fe44d0806f1b8a246a65cc8fb106e122c0e988638a1e339229ec9230c8232e440d8235163e) (ReplayFast.packedGroup 6 0x109429f861e9d1336b41f88a18941709345054075845e01d401e461f8c3e0c8410b85850c5e18dc2b48dad07de184c36083f100ce0a12307c2550b720d54659860e9d0b32cc6e84c5598aa3a12743c90f14513a1673482f91ced39ee433864310d131562da8af518aa2244034885b06ae26bc477861d0c36159c4da86c3196623d42d085190b6617e43438c710ffe176c3cc8b55141135666d683f106860d1412d812501410b0e0e982c298ab2bd473d8e8506ae26bc6ac8567042e16142128bcd0bb6187430d82f91142226c342851918a9356630f8321129a1ffc30d82f91ab22282742c069181139ee03486c30ca60d5c604c2f910a52bd660488fb91f62bd273ac86d0c82215a543c5b7150d2f960ee8be4966708d421c8b329cdb2c0c3f54c099cda20fc2da843f887e302241fc83f0c7a18fc4964c099966302221fcb2109d610fa736c06906ae21b431f88669a231b146884e638a5a14d45ea4d9b869a366c0268dd2972f17a42c34b8f8c6e09542d28b8f172d397e33b890e9cab0fa4189834a9c7f09545cb8dd09b9f17bc5b94db784a202826d7c679145216126c9c19b033e06e405781f89b230e541c14bbd8a5e14a41574b97862e2ef25c3c42514112dce0058013002a1f0a58fc41d0b092bfe005823295df34c471f4a29886a10bc2348013002a1072512c013002a002c3df49bd8a5e17bc501491f8ad618ea3c6c42f0be61622218c5310861163e1898a28866b19ec189863a816310bc26d4069866a01a4058858f19d639a22c7c0b11cf2247c41f858f1cee0cd4034805d0f1a39bc688839705de39824a0cca104bd1e3630f878c9247184c233854c91d32bbc5cb46b18e1e26e22d3c69b0bda14b43fb458f866a01a46758e6d01630cd44da8069923e01a40588af50d8e388a058cb730c3e1c7403480b11192169c47e8911107a0cd463f894d0642085c5c385b90ace2ddc6e785848163247c19a85a700d22bd45b9861f1ac216ec4a08cb306460c8472f80d701c6085c7318db713762f342b38b6f1ba2368447485a10b0a0134127841d00261ac435784cd144901a62d38335124601a4363812d163e39da034c0b10b4e04b44918b730e3a0cd457f89270d8e16ec2c785db0bca2694459822d1caa160c2c480e30c6e15a444083ef050a00bc03480ad1379163e2d6861b1b5e31c43ff8d890b1e1e041168d9308992bfe2dc82550ace2bfc5438315062e1f62058c5a70b76248c36385a71cea190c058822d1b2102c673a8643025a0cd42d38b1f1442195c0f08b730c3626ec72a80d701c639bc6d087c3062e3a141fe8e7b07521c24142834512ce01a405880ad037e1a1c28581989ceb04b419a85a7163e2dcc30f8845120a24b473a8321042e0cd409685a7163e24b448288451442195c0f08b730c3626ec72a80e3110a36843df83171d0a0bf473d82eb0e121cdc4b387b90d0a34c42ac85e316a13a1630d876d0ee2259c3de86850d0e15642ed850b0a7e160c2c4862f0ad210bc51280129cf707841fe83a915b20a1273ac1e10e9625343de87ff0ab6156417e8d310a3a0bac5a84e5583c2187c6c98ae09247169c19a891f025a248a729c6810d952e462b3822d0b092dce48f8b7315ea1b0c6c14b73825a247c19a85a712461b0c58f8e56924724c43218b1f1269169e49186c70b4e2afe55f888d0c8e227255fc2f91c45248e2d3891f15e9169e5b986c7066a169c3248923164239da491c2f90b6a39a22d3cb730d8e2afc30d85a7112232cc02e85b31cee159c2d089230bf22d762ed8c708b4f0be409683350cae2dcc55f868116ba39a42d3804d1966187c2b38e550b420c8435782171376161431d843519052dce48f8335025a10fc41f4abf957e1b0c36389d911e92afe48f88a3126e171617c8bae893306fc1c1440192561b0c4944335825a100419a85c5093128960b785088b8b13b47384499866a1004729812d0c3a187c55f83610932226c0758af10a16146445085c5144912660968abf06c20fe473d85671cea193c7428499157e0cd47298b9116e53a1655f83351b493a0e493864312493a06179888a9cff17c46124e75957e04b41b083f90802274473d4b87919219144934abf86a22e1c448861f066a0d444778bab0e9625b454680eb0802394c0968aa9157e072c0ec850b0a3200c443b88f50cf628aa5c3c401066a394c17c889b0c3e2eac4a6876f0e961ef40f0871d07fa0ea45c34e73873a277219ac3351ce60d541ad8e229ce70cd47298e751ce6017473d8e731966193c30d85670b4217e473f85b318e2176c4914e7f9cf6193c65985670b4a2dbc7398e7f1b060974337820f040e26ec31d4e7f86a20cdc47a85b30cde248c4c885ef175939d673a83351cf539f62978bac9cf739dc1a88e799cbe398a73bc8f10c8623ca73ac40113a139ce448889d06a2191c44649bd965a26f2737c8830c86221219ace731966394c3278e6f06aa397c7318b6f123e078419a861f0ace37444a08a6d009a093c137832305e626ec5e6858501c638e42ed85f3099a10746db8daf0026200c33c816f0f7a396c2844e73880239bc738c5bb0ca139be7368e6f1966394c3278b6f07f204b41b083350c3e159c2d2833705f2395419082f3042e222c4dd8bcd0c7617cc33c87269cdf10044e88e6d85f239a2735c425158539a644f86431139)) (q (ReplayFast.packedGroup 6 0x3b065db88cc9d6702ac2ac4e4182da03540cb86311c813aae02d8b509bcf0a4c6f34c0f9176142c28c89370dba0e746074db792be26842ca862117e901d603a8db71d370d4c6b04e7d81fe1f2a56dc04902a920de07e8ada87eb012c0268097013236d441b83f49cf7084c45b4e1b801610da700c8811d623a826dbcdb700ea0d5c5908a2e900f0ec44038bce9b6f0d5c03a865705f216d47124c65976e249260ec5291cf9141e28384b08b530ea42d48a758bf21aaa513c16b1d6520a670d8309105128662908e1e941725ac4694807900e29624efc2f70dad09de1898eaa820f150c60e40759cf63b04083893500ea24c20a0c51b111101d61a988f709d624ac4ef888900ea050407d80f513fa1eb203ac43b09d624ac13b810d028e2c443d387830b76048c427835314161eb453a833f067a286403a84251891277e24f81dd01de146c4ef84b884ef0d4c4fe84eb109e3b2c51380650f5a0c5c1a3825104e209dc050816918c927b60ff8596820f3b041a98e7b020e05044fe89ed1b5b23cc66fcbb711e127b627589ed124e24b424f854518f2221407d80f50f7d27b65db80d71d6e3a0c441899983ba0f9e28d82838ab62af43db41079cf628bc1f384eb1d8239ec08382831d35041e1f38145024a048c025810d09d63b041a98e7b1332249c496849f1d86151427287a1132a1ed44068bd900be0f941ca80a10aa2041c2858e010f7d26661f38ec105072edc0a3812306a616ec1418a990f860d4c6cc4283867e0a0a1f3ce7b07ce28ba303c0ef19bd0f9e2758ec106a639ec1f38317068a0ea46db8607124e24b46d688848c0f2edc6db8353062e0d141d4888303ba26640a789ed0146181a4ccc353062e0d141a38251001a001c275806704e209dc05081c118c9181e1a98721042e2edc75b88411202220c4cc80ef0a36277c25f84b9084e18ac3118327100e181a6dbc353062e0d1c128800d000e13ac7658ecf0142053c0b4827104ee319606a863516e90f9e760835313fa13ac1f38db700ca319274dc927125a39b44424db78f861f6473687b098cb0f9c760835313fa13ac6db805f076231926dbcec106a60f9c4fe84eb06260d141d48c6598ca1f0c3ec87b11b5b15144cc4c65845e1c862dd828487cf3b041a989fd09d639ec1f3805f0cd20ec46328845120a2464493892d0f7e0c1424f8e9b0a8a2f6400c8ec71026202c28b850d0ec21c841b483670b92081405f894e98cb3b041f3805f06a627f42758c6500ca1f0c3ec8bd9087620443d48ea098cb3b04513c3531d96053c63281e71b6e16ec76443e786a63b2c1898a271d9a0f9c6d680a09d9f3b2c7674ce380461bf2582c9a10f422c14671892e9d9f079c0504ecd86262a8a671c43b19c51fc621087f09d97019c0f6814e9d1f079c7474d2d81ae34b26dbcdb51b6e0d22764c33b0505181e35386070c0a2eca351c6210d4616524ccc51b03ba26643118c789d8f23843df80650cd20ec40a781cb13313b0673d8ec1145d291e2928a469d8b03bc6f7862514b53b0e6b989329d8339ec75fc2f91c493a2e33a8e8a9d7b13ac4404ebb976e221255ec94712a22af275ccbb711053ade27589249d6b0c4c1c0834305ab0b546f34eb383ce065a757c535055d3aae7578eaa9d6310ec4424b29801a05b459480a09d5f0d2c10683809d5b14b40cd4eab86960e0416a825e9d53146c0778b269d4f0e743584e1b9bf2386a752c39318193a8e1dd8ca89d4315146934e9f8086011c58888409c37386c1904e7981fa39e274ec5350102068274dc545179e265c5264b1d86a62c7274cc92f125239b44434e97913a226c4378e6d8a8a39b274ac89d1ae6226a632c14518c93a4e3da85509d2303d407d80169d0703d407d87c29cf713ac65988ec9cf303d407d87d89ceb0c844a687ff1b3939be60f898d17b139b624f8c78948f03bc32e8b0f0c56291a734c39100bd395e219803c8177197428c8687100a1d343fc89a106420ca405d830701e21b3c36986ef17b615245824c6583da27b20d5c1ab18c9341e3388d068c3f15bc30f4e3f8bf231c2711c63704aa2a1c71f4c7981de31e26c1c39913b934461a78d1099ab002c00a8d8298b319dc33c801495eb11a466a4a5d886a29724a0c2550505248e33d8c9c8c3b10d430dc2310b0d183e02880d7029d10fe0f981eb014101a6307843f15ea248c72b8af5107e01a46a78e830a3239e41ae861d0c3633ac7348a4705de03bc7308e6f03de0e5c62c49239c462bd4034883f1cf20d743378923062a0f7c337835d19d62ffc0a289410691388e6ae806892470f7c6fb89f706861af409282dd124501a60348af51cf535761ae865495eb01a42da89b517d60d74736443f8c1e1b1c41f860f00d21b1c57a85b5087e23ea57ac35d06a239d255fc77f0889281e1168a068c1f183c73c860f1c462afc3078d5d15e9360e00987d29abb16e40348e6d06be26bc6d28d7b1b0618746ae85190ffe1e6425b842517220bcc71c4e8f83da028255fc60f157d3a362f48b9a8fdb1fb44bb4e8b87261a626aec61b1ab932de2da8cb6905737e44154e6d90ae191c4334cc58cde3312567c533159d315633c8a2894d319ec1c88e6c8c3f09642d2460f95ea3154677860f00d239ec1aa861d0c361b0c72b8a6909d6192474185190d0e20143ff88030e9a1e643de84b70aa2) (ReplayFast.packedGroup 6 0x8b44f04a81845624fe2dd835f1bc91a8e2b48b968ccf15a42f48b0a87ef12ac68242e38d9624fa043c08702a20b4627588da817f2edc4654087810e23bc03a88c9076e0fdc49488fd107a04b418186a3124a2a94409874d0eb22554190832d0cce324a043c3f715020fdc1718af7076e05440968ed5017e021c74c805f07220b4257bc07517f90b8e1fb82e315032ccc47a42e387ee01d40a888db05c6077476b83b71d2d0b8e0968d3917fa0b8c043c519076e0c0c6b98a81023e24544808b350ff22014401895b13421dcc3a687bd19262dc46e08cab12aa03c404342e3876e0d7c096892f017e1254168805f021a0ad47488ecb05c62bdc5db82850b723b0a57bce91029a019400b831b02da2bda171c2b5109608ac00b831b02da390406a863114190b4645c892f0a8a24744248909076e0b8c58285bb05a23b0a5fec8cf1ae6232a1fbc3f7132f24944abccb3176e3b3a120c7730e9a1d84120475f929a2b2a1fbc3f70e0b32cc47888ed1c590fde1fb83b71daa1c141fb812d19660edc1818a81017e017c1ca839310fa21e4441887105c61e844768e00817f0edc1818a81017d1c161fb83b71daa0fdc0a88075076e04b41818a810e0a017c05fc0bf0a8a127c24a8bd9132e2ff408c881308361dcc3a6876112d603c412040bf8cd20edc1818a81122a240405f87430ed61ed44b58a59113232ac07880e103c60b0c3af875d0ea6202c649808716e11c16659870505e6255c5db88ed1109255e659895714ab16ec2f8822d1dbe278667f858892af23b473d470591063b846c746658ad217a42c142f183fe092205fc66906060edc4ad875b1342324c1b48b890d5202fc27a89e085c71d0c3b589551956038417142418cd222641618a58823f038476d4087810e047c1208a548117038462840878db21b543678705023e022c0438c4f1af219945e142e38e86255456580f104360bc4171895698c70e5475648db86be35821fbc07507ed070612785a482a3318c0e088db02a228ba6dbc52110ed338e4b78954993703dc73e4acf863618ea1b7c5b108760dba0e0c15100ea070241bc7bd177107064788cb3170e38b20a8c07505f222341db815111420704351886e838301d417c888d076e054445081c1096604b40bc889d154a204c3a68759103a224c181832119262dc44aa866783fe046467145578ff21a1a218cb59072218e431884ab095a10841c084310532002a0a8c07505f20704631889d0a8a22341db881d1126225c0a8886f03ba307c373876b0eda1dc44ad89a1128e1ef46498a2d023219943338acb12aa07fc01186d30f16147e28f855682a3223418183b701fa2b3c299883700be19a45ec88130ee61d643b0889919260da40e5810d02b605440cd8199005e02b41ce8481010920de41b84ab0c6214cc56783950d3a11fc5cc872682eb0e040ba83868d4707742908ed08383070435188f511de2cce6b988f08d47070447788f10d4601d445f83c111a6224459988f300ea3a825c3c5b50ace33f45c1cbc70bd22f32599c5450cea08fc2d7899f0f2a3a4c754850b10ee0e54541cc0d1849267e2ff8db68d4707044cf8c6300ea1b2c44888bf0d46274447946a38d463b724cfc1c100ea2a0c44888bf1dba23cc2da85671d9210e44cf8755101e206c60086aa95071514478499f8b661e0c2228e7f170d125624a882285a3256c3d089a11665070603a82f9111a226c1db8ed500ea0be444d812d0382228428c865d111a0edc34387f9100a1ffc4ad89a10ee61d343cc8c9316e21a9c1fe8ea315960b440f181ff133d070617c81c10a8a22724d5cd350889070617c886f00ea223444d81c11506074c0f189ab113d2db635586a90cce30624d5c3b7103a224c44b89ab102620443de82f30aa2222c285875916da08d45b84b6d873a16d42b385f1173238642d185810e4e18542408ee293571aac35486030c4626ac6864a8385f201d444683b71935070617c81c0933f207444b86d70e06250c5b6811f01e22c9a4a1c0e1170507062c58e2482eb07040ba46a38d46250c3128a82928717fc2d7806f0d46267c4a1496186362582761cec312593b8e16c82bc8d471d4c40687550f2208fc2d786a300dd3b8615a8ee11dbe1f0a750ccb31d912cce40d8ea116661aaa770c675072a03d418d816d193a0e1c14c82930376065c0cd80830a5a004a4cbc48d0922245475089970d552a0654088409bc30c6c0b68de100253b7676e8b2e9dbf19d41ca8c0d0a5a14d403f82311516002a76ec5ff0ea620343554e3d8cba1464343880505ce1d3436b8e3d01753b6e2518af09d9b08fc7104c8999120cb274bc0ef15832b041fe4e4f81f6393a631c4eb18c601d474b8877196623c42a288ef0c0e10ec7664ed988fa10da74bcc6305f23a5a76bc8cf189a232a69cc8731d7a221c44183b71a713b5660f876d128e3b4e07789549c87074c7214ed192d22cd2631c4eb1966318c4768e249d9b3b244794c6380ea0be445f8cb3025a23c4477882d11d605e447688f31d9a318a764c5b51d913b3e47689269503010c24a8a8087ef232c6598bb711da23320ddc1bb07ed3ab60b88eac9d9b0f1c1e48545087616c475087a70f421e0c3da805b0dda1562631c43b165e318c7504d398a8a146469c8aa49d93159c12e85a50012081c5bb4ec19d82232a763c5f11d15))) (q (q (ReplayFast.packedGroup 6 0x77c63544198cea2e642f7894917590eee51688f081771a9c20c86a8804302ec010807510ca24a41dd86cb076e232417c8cef11350eee32e891111fa20f44ba8d510ed61db42a189a1128e259c3538a51166a16fc239878b07fe085c2ed865d00de2f3449343b99c3e1c2213fc23500a209fa05dc021097a0edc1dd83b901761b2c38e88cf05f233bc45040bb8d9601d4430885d102a21ac42b8cef10a60bf405d821f1c7912f601080750dee21ac251cd7310cd06ee4aa8af71595008601080750376128c02f8715097a220238ac39d1b0d128e1c98d8885ef0d541a2810d027106ee010807505ee22040dd84bd00bd06ee432867503760ea41db88c906260e0c17c889b06aa37220ddc88101c6307c3b6894705f2226c2518881183e1db44a3876b134237ac0dd83228947255446442f78042128c17b83a9076e0ec4464882b00bd0bde010807510ca078438a805f05ee226238ac71514aa128a38ac0210bad1be608b84948baf0be444d44a38042362217bc76b13422f3c49241bb8c4a01bc49340878942128c0b240579dbe1192010c075004207845fc805f0e2a015c1c9839507760edc0f080eb05ee1c243db82fd05e6021c5568c1517b621c438181ba85ef03ac55e851b020f0bcc43840578e2a0eec1db83a9004207845fc805f01d601d402b81070e121edc17e8087155a305417c8bdb021a1c0c0dd887310de0c4c55a41bb9cda146c17b41078cea03ac4a38951157a2eac53c81bb17e6142c28d851706021894314862b0d3a206443e8381153e176c143802711fe1be43c540578e2a0ee41dd83b7075200840f08bf900be19d40758c9d0bae1c243db82f3155a04fc083810d127a015a2ebc2f30bad015e4528313068a0d2c1c083551932222c2de8057051630ca2ebc715076e0ea401081e117f2017c2eb8825105620822ebc02103c22fe402f8715075219d464e807512a206ec1db80eb0e36022405185d7056a10c441587d1003201fc4f082171516398c5ea81711b22067431c81f9037a25da4f0c95117e6251c33a8379064a142c28b83010c4a18a447f869d07021e2c2ed82870df317f437c45d792a219d407588a5062636441c0817113c2078425c855b093a1f0431d86e50bae2ab464c8bee93c3142c34e85d113bf17bc5cd471b83c22fe402f83a90cea32741dc83bb076e1c6c49ec2b510563b7c3e8482b8cea10c415a8313168a36440b88af48e3707845fc805f0cea25440758681115e229436d831307020be4445807b06aa0f9414f85bd178631aa38ac02100ea1bde0f080eb07fa2e943b5876d0ede18943158303060e0c244d0894712a21cdc51686a9153e29e40dd8087155a15240138c048cbf16e412a8e348833152460c402180ea00841d8805f08320e544288ce9133110661db88570762017c189867507520e0c0ad853d168610644288ce903ba146c0c0871b0b831edc2ad44198cea10c40b88cd48043170403a8021073a0e4c42884bd10b100862e080750042216425e841910a112f66748be48833106410b84bd181109061828240897b17c42dd858319a615a429a852d19a910664038866804301d440a885d10c210644288ce903ba146c60f876b0eda268438d894712a2061419483230042189431583070612292435384bd0db2150c2fe847108a9106603a84190b8301d429ec2f310a911be2b48582886314d42fa869c883319d415a8c0d1dbe14d42968de10fa50de64a38e0685ef048408fc309023d0b8e47f83208377106420a88fd153e2172043c043107a2ac440a407580ea021c46888f713c20de417188a309d62484486884d060606ec40287730e9a2b4c65589550b820ea41d983ab01ae22ec47282f713be222217bc4eb109e10c45ac839109b2135c4f784350f5906ee4f0808706f224dc03a88f70a7a0bdc29081bb11110bde47b88d10d0e1a2c32f86610bb60b4445185e305ed059e38a816685ef2484486884d0f160bdc3b5876d12b6251c70f8acb042e11bc5e6893485ef32ac17b45c192f2236c451453d85a20bb445141bb810e22ec4f0893700ea234447b830306f213ac490890d02f203f437b850b0a3a143c4c084d70a7a1dac3b6895b0eb6251c5658217037623941d58663104606ac34241bb909e2d641c884311bd21eb40dd807f1c0914f607e84eb09ae12741818cab0a7a23941d586630d0a0b4445182f715a61704316453d909e2d64218853d1bd11bde49b86870d16188432f866111a223dc27589371242243442685e3166611543b5877112be1ef4365865113a216ac49a893d1c86156a237c3031bf202dc37b42f785ee2c2a1bcc075010e23444f0893712561464237876d06f111be181811f12422434426894712ce2c4c56586870d16109423782170cbe19842ed878b0b1237e42dd88a286f3021c47b807511a2278449b892b0606146408f8921121a21345b888050e9a2b2c41588a306be0de2415ccab05ee20aa5b8c93712561464490890d109a1a1c3458661166520ae4158ad2966732ac6724af78046208c05b8af696170b9c62049e1810e278427588db1c912a06655811b0a8e358c3b549e1810e01d44f0408b81c2260c04549e19256234447b8303126237bc444874505e622ec1ce8a8113c107062dc856f038124fe117893e95ef0ff440d80ab058a2e4a4efc74d1052277a4f0c5bb0be2) (ReplayFast.packedGroup 6 0x159c2d085f900d22e52302c3b10c092c2e5cb82f916152f062da85670b4233f412e85830b0a26ec18c8bc0978b19fc31d4bc18b9a18ec5cfc67f14512e5e659865d00d2245c5af86050b6a159c2d085f9172b34043534b5f960a2272302c069083219745828975125a2404420876b0eda26844a389670d4e2d7c3028d52922f32cc35083a9122e1a8475f4b938abe164a5bfc1c1178e1f4433e8b7e922f159c2da8916972316b42d9889e96ff12b4567450d8c8214325b8c76f050a1cdc5ee4b5f87fe2d666fc80db0de51bde0df86f68df301a437c4241876e09044ba4b578d421b2c65f8e2e9583075c0718ac0964b2c9426b4b3b8202068220cc65d180620440f08418808f011c020844c960b01a45824b3383ae038c5f04b298ab232f42264b2589aa2c9407c841c96171a8447d889d111a15146b54b058a8a35424edc4f1094a138a4e9c6a107f201a4010480790261d6440d47a38cea3a9229ec43501fe137225ec03b0839125652e84d5190613542ba863a87eb18c433e867f05a728a426a424193b62b2a051c3f90d42028c0ddc06900e9028e17c8853014621ac55a8869097614f2051c069097a2194433854519660be4429886110ba205435083f90d0219745e2885103760d541fa8a2115ea16ec6ea8da110d21f4c21d80b5095a0c5c0938a87048221641f2816d0142274c051810d09d21eac3d189950ee6259c4068ea3166a0b4c6b686a48483151403483b117b2201c58288130e860904011896a837701a4430885d102a215c1db8495154a046c40987730e9a1d640dd4917922e2f0257ac0f902021f4a576c5f90ace16d42d04ad3886a08ca257c4af158714c42958168956b2edc4334aad80d212f2283c16d0f7d034e06985068c07002c00a8c16847726844ad86030476322254bc395072621c2016c45b0059181e03486068b97177c2e54a8b8b662d7a016c09300592a063238a80866718f41994a878a1e34aa1b7c64306dd25061a689408dcf01a4373415d878e05724cfc63d133d2a0e1c88b2894ab190c6eb466b856a37a22e5c66b0b95271603489c490570e54415408b8612022a524c3b11cdd29061a98e889457159c54349e980d227a2093c317024d10c61ce84308beb190c2fa49ef862629020b4c39102d1278633a8d908b6f16dc5c849498ad62a5a411c0691045206e034881a880719d4201493d80ce09ea463c0e111630c24191489986be21a23f0c30317551c0e1ce869e8def0c4c1a18eb506fe19f46f38c988ccf19fc64e45fd973e2d5c48941699bc219f40094127824e05a406a441b80ce056220bc4170836164a2fac49f118d144628886868a2f119c33e8b3a8a1b256c4d08e2118021a9a257c16d1b2636fc06a80830c6212bc6f044bd87f21a84259802088331ef460a43e7808637f21ddc69b0cea2e52090c5bb0be22cda05dc22d129100c633f8171120e0e0a010c02111de00c403a885b00af1c7447a4031806202ec03a802100ae0eec448885b11de234c1e088bf17f61d0c4d081208777234c18288ef10b603ac1dd887703b2399a1ddc217043a22a42f88bcd11e616bc42d88ef01d612f4285871b0d46109425f879b0f062b0a02bc85b11de03ac02b887703b20f9a03dc51b03b203ac14140578cea0ea41ca8c9d00ae01ec4484057905e087425e88a90e360ad402b43798bea2eb206ec71510ed00c605d83a900ea0084477885b01ba146c43b8a790e862684018889100f6234c1e088bf02430d5446986690b7633bc09088f30bfe31cc47841218ace388c6a1403180ea008442d88ef01ba146c43b850b01761a04090803103962fa2090c39517320ea403a885b01d620b433a88b10bde2eb40b8838306020c4c19288bf0fc22ed206ec021017601d4477885b01d60de43db880b14f21d0c3a5875b12da04844488899075205e406e807b11a5037606e84bf097220b447388eb16f20f14215855b03be1bbc63587130d9e0a3c623407b872a01ea090c07510b603ac53c874b12da2c9c06e837910161c241d4882d11d62e7437b88770776234c1e08b79078a1b5c381812087770e541dd407b8b761a0433a8c9d00f61f2c333822f0e361062090c12116fd0eee33a8c9d097e10941dd871b15050eee41786a31976309205dc075004202ec42d88ef01d60eec285851b0a2e143443b84bd127a234c5fd87430e96268454685fc927b22441dd851b10ee142c10b86810cea0e5403d841988321a7225ec21d1b7224f21ddc0eb157a1edc40584bd0f3e1d345d58625077525262dd85f119a524f610b821d115217c45cc8e1915262eb220cc6750b7617a460685ef175a05c440487cb083218dc5768584883317a42f78bad02e219d4606838708320b5c6c846658b76199244cc95310ed1c6e29a852d175902ee01080bb11dd1c5633a8a2a8def2a3455740bb8176224403a885b01d629e43a587bd0e8626844b684bd0a3621dc28b850b17e62a342fe88d3072a22c437b8715117e33d447847158d0201ec1ca835506260f9420c46f780ea216c0758a790e961ef43a189a112da12f428d8877073a142c33a8c0c817701d442d80eb14f21d2c3de8743134225b425e851b10ee145c2858bf3151a20b44738b9d017619a446983951cfe22c22fec82d11ce19a435480bb0a9e30c225ec82d11d612e431186a90d4e152430185fd0ab6)) (q (ReplayFast.packedGroup 6 0x4342c7835513b10bde00c8ba88567198c48b428387d20d0a0a0c9690d09039629185111869006600c807d8a3603940eb82828033006405d888900fa127c38e89370dba0ea4096814105661a440758cf511a20bdc472830515e20bcc60742f7993a27bc189882b02520d2c1c085d119310ace00c80bb1112050403e849f0e3a24dc1d480eb070a1b7434d8e270a1614b457882af06020c142e888e4828301f424f80bb0e3a006449b86dd1242213403480eb19ea2c141c2869d0a162bc418282fd058e0f4203ec0bb0e3a0cd400c893701d60acc34886dd07520bdc03e8947157a2fec5d588e5060217440a08e0319b20aba17bc01905ed0ace00c80bb01d61c7449b86dd076a1a742858abd0e121edc03e8b5707661f843a5896d05650ed605d871d066a006449b80eb07f20e14444851b157a01f41d58d8d0726239219ac01901760cd4195871d126e1b74075807d128e2af45fd850b0a36239434d8395111101f60f080bb003224844268709058e01f21c2c39d0dc50cd605d801911a20bde07583b507661f843a5896d0f7a0ace0f080bb124221341c24019875202ec259812d00d203ac00c86dd0d861af429f82b3093e078425882f7066912c615980bb0752006436e86c30d7a14fc03480eb03c2127c19a82b301760ea400c86dd0d861af429f806901d62f4c08b849f198a167c2e684b10aa9167e05d86dd0d7a14fc03480eb17a6045c24f8699072a155663c88728963398c38a42f78d861af4662831305ee1c040df81c70726242c094801116190cd602f8bfb060a1d0c3a58ae10f4225b4271844113c50bde36186bd198a0c4c2c78e550e020d54108839309622c342cf83348567078417b805f17f61d2c3de8a8d075a0acc19580eb17c6305403e42f781760ea407580190dba0acc0f086c306261c0435e853f05e62a5c28d8abd0f6e1552159c2b300be0eb41d58bfb118a20943a58a8d03c201f2159c1e111961f843a587bd01760ea400c86dd0d861af429f89a30aaa142c34d82f3152d01f6075813f16ae0bdc5fd80a916fd00660f0871d003222541d588cf0c660aca00cc1e100fa1c745ca88cf062a0c5c00b831311c603ac1808bab0e962a343a1895f15c204e43f585fd021a0eb438e83a911420d541a4823504aa24cc45080510032242448e806905e622e417e822b050a32042d585610e811fae03e871d172a233c18988e3075a03ac1808bab0e962a345ab87bd12da247442480bb070b0bf41c245fd81d62f9a17bc0bb172d01f638e81e1172a233c07582b311c60b1c03e8ba3110e1c2428d8abc856703ac38e83a917f61d2c17c8a8d05ee228203ec71d119e212c1d4836317461c244a3895117560bcc31582f911722a7c4508391193e2d0c3f5842500c638341c083830bfa0acc0c3807c97471c7405d891d109203ac5ab8b9785fa0f425caccf50fc21d2c3de896d06060ed41d980bb0e3a247442480eb03c23294054838496ff07843a587bd12da03ac05d83848f5f0d542768cc089631af4258834a8e031aec34d8b4f1c4e1a642e685028a97175416c86128a0711a42a544b19942097c108c011042218ec28184b08c07084438044a1894212e22a5c0130c050e161c287af17e6152a44ac66f0cf6238a03ec07d1c1a11ec44a4b718b6a348a582c1b516090cd648580d306692d7e3ff8c3496af06a47194b338a22253a582c1a903622f424f0c91513c129d608b8988949312346938914939714144e549e1920221044df454b8a961562291c5231aa91446330851093a7300c32e891c931b36fc04181688dd31ba42c14917860a333c4b546f7856a1efa373c6d311fe086c19043b1801a00143e9432f865a0cbc12282431591090645b82b502d21efa05dc9d3122e0ec412080a314ea017c65980bb0dee232c4c681e10dce08d46e840bb8b7632cc1958dd5091626341798e7b0242133405d839d149227824c6c92d12ea26345d14a7594ea2c142dd8cb30d422ccc2b38a6d0df22dfa599cb050df23b02582cd8f024208b43d1842f0cca14a45b94a758b7632cc6ea848b14ea0bcc73d4a75824213343d149178762245c0514a5f899a297a169c6310ce219cc169491785f2078444e854519661a8471285590b6a159c2d087b5134229d247dc5e90fed1bde2a28e648887220c4398dd911090ede07188d68763090405183a907620edc02f88fb07f201a448b8443196616ec3508ec10ace29b45bf444387f201a448b8675025a0d5418986f715320f941a281e1160a278408681bf054a038c09c83890e120a7c4a384430cc9245e350802091f70ec402f83b7122e23ea582c67506aa0c4c6f58345037e0e0c1c98e7a93c3220c4398deb1d7523ee17c888c8def20ac18986750a660e544f0869d070206fc2e88c990695181605681988b7f0c4c37b834486ef0ddc0cb4241814609042df892f0c0a233c1db86f88c0b24bc1fc8b568b7f09044ec4419976e24ba120c0a313a618142df805f16660ec435088fb083209022dfcb330d4223ec20c8b5f0483078435088fb0cba2c144ba88cb120221043b5876d0606090469286e71342259c5d2802303fe1a9c06d86d30b7e354a5afccb30b761a841db88cb189a21cc6d08bb7119a159c5bf4b338d420fe448d4b0b83ae038c59983fd042e2dc2302c0a31616017c1d88b5f076232cc32e86050b6a) (q (ReplayFast.packedGroup 6 0x13d201ec4c31bd90076020889d007a0cac450881d1126225c3508107054a04b4031886f03ae00743e0817e803b075c3b9801d07f9049e3d587cf1a15018e1f483130cf60ad41c889ef168a248c701878902521c9c5b88276807b0104450881d1126225c031810707f204b444681e1113a045c19a82b301ae038c43782b507a21e2403f81e1046210d401e8051027a1c244b3859a8083018c083812d02160d540fb805f060a288402081e1024e221c0718cf7021a0d54425822d0b761e341158913039e0d141d48b0a839f18dc18b8a6d08c5049e42585bb024e03e40de404186aa017c0348107054a006433181e10082039c06d81cf01c637ac43c881910fa220c44284f51d6216b41d683af150e129411685bb13fe36a428e8ad11afa165a0e7c10700be0d540968a21039d07e61aa85b904aa2aec31b85a480830784331830500d225ac3f58ae10e861d2c4a6851d0a1e01045f887bd0ede1ffc60a8c111869073e1aa822d0b7609f402681cf024f0d5411685bb0f1a35840de822b04fa26ec18b812700260fbc54882510c7614ac05084db00f215dc15d41f782160d5408383f9025a0d8c33d831307d20f942c78abb040a06fc0fb81e112160e0c14c82b10c26126c29f81c70682153422d84930166325c56c410b820e0a94085805f070a07e44608825118a233c65788cb03c209fc27a80e30743039c06d83ad075e12944ff88630d0907e61d5855503c20eac19a8043022e240427a410b83f219ec0318107196611bc085887301c60e82237c5bb045a08ac2db85670b4a28a44c8804d086a241a085c1e10216038c07380db10f2206443e88831d62221454085ad191a0bf452b43a183c2042c43988cf0a422252085c30302161cdc49741f980c6041c1fc812d056a0e841e88391056a08b42dd878d045606f4048809708d207e4295817103350f461c8831b095d0ee62958df0874304041d0410b83c20c0c159895515c2010c08b894d0216245448086908743078406b80f90f860ecc3e8407389ea038c039427f83c201a41918743129a256c3b78c3707fa30441d588c1118a13dc467422b8bd611ba0e7c6630b76035c07c896b037a25344c389a4837b08b46d08423163d05fe290855a80c7018c00c889b06aa04b42768d6080c705fc06b80191252226c47e883d020e0a9409688c9124a369408b8ce901ce036c181888100c6017c33183ab05be1d443ab89470eba1ea4565836706d208040de81cf07421b420dec3ab09e9018e0f08391056a19ec00c8925022e0cd41d48c9d0fb208ac03f8e0500c6275c0b5837f033e065c14c850b037a1b0430985b904fe1f042ad406380fe08ac00c839112522cb403185db02e2067c2dd850b04fe2014345406380fe08ac596806316d211fc3fe417f803224a444d88fd107a244408382a5025a05fc1aa892503c206b402f858f040a04344408309827214841dc42058cf60c4c1f4858f072212620d6c20509e905fe00c8929003223244aa894d0ffe1dbc47e883d122207843974137856a05c442f8462803b038c0398d15003901ce4b583af0fd62534293851516bd0076071874d0dca1c7c1948323026e0bac17e8307061200741e88b01035a1bac0c0817f0a4e01ca252c30500d21fe4402875b0e9a0c8417e86ef07b61c4c101820112fe0db42528164856726244aa4205875a0ebc102428f8dde26fc14786ce840b0c14331806912d61fac3a1894d05fa1d6c3ff808f1a621a1439e8ce5094a13cc159836d040a0a42147c6631a6217742b1828f0df61fe227bc96b0fd6253428e850f16bd13d6182866307fa1dac3b6875b128e0d9c1b4896b14b2080405c80e70d990e8627b84f509c9041e1d0877103c21b0c08382f31172148407188958ab620ae70f87b68ee33a0467787708fd727fc4b7896a8ee31dc460d81d705e617f445a47718742041a3a0c0e306062b7c6ef4737822e33da380c22704f91b8e24185f68d231ffc2cd45fd822e12c61818cf8876b1aec1da86bc87df18bc6d743a189620e8474086c319dd0e86258801907f204b4179888b06aa22cc2dd8da114421da4256831707de397c25680f9024e0034050829f074214c42958b9a874312b426d8a2902de242c1d080ae8ba31e2c3308d528b3f23fc2e844b18032167c36182f31166229465c805f075622d40f084b08b3f167c60d45d18646036c373459f83c20bcc2cf8335022e22d22cfc2f3117222bc4558821111607842dd88b5022e09fc402859b85fa2d022aac1e1125e12c608b833484ff0c0c034874d0dca1d64565813d0662085c13f43b58a7e17e466343b394ea255219ac3fd12ba208a17bc09d0b0d02be0cf80af03350a2e08b89c480fb1104588406380c608ac01e401980fa02ec00c81e107fa1db414588a301d61c741768335157a24dc45d86750726142c606428b817601f40f0801907fa1dc43de828b0ede1cdc3b68951128e1dac4af890d1242213403480eb175629e446387e1156204fc5f983010c5218ac183801d11a2043454f894f06aa0d1c11a8255126a17ec220859a80fb01f417b86c301760bdc36e8019076607844ba83350ee20fa43de87b287670bdc00c83b3175221ca1d9c3b30a1603ac00c8abd17410ece00c8715174e0e16181830511790cd600c8ca300bd0bde00c871d03c20bdc46783fd19461dbc02f87371562) (ReplayFast.packedGroup 6 0x15f40a88dbd175a1a8c21288f1087607242fc85991a3631222bec5e90af61a545338bac8af315d42da8a2e8aeb285c2bc8891145e159c2ba8cb3042e2e0a2bcca17145e285c5908cb30ace37445e3826f0cc915d60dd885b00ba16cc47b8a2f0ace23c465980210b4a1ce45dd45638cd231122aac5f30bd62eb228ac43b15c513de318862f0cee19e45148bad1076135406484830b0d13d63618704899f040421a84dc899323dc36589b51b590de676388a8827b01640ef813c85a7309444842ab8bda0de20d9c6c312ca216c337882f19de224416982ab086a320c0d98a170aea15ec31d84c7140506ce36184d1099a130c0d98577140508262b389d1098618ea074c0e9170103761908329060a038c10480dd11a513160ec8958895f317445f44a58cfa2e7a24ccb13157d11be17d82e9137d116e4a8896716cd0ffe33d83810a961aea1e8c2b510a90f1615a808300f201fc1eb87f10fe6380c50041af878a0da40d786a8878717ec5c943a185320af21a0c3910b220a4c70943358b762cda155c2a105561a5c1048c1d0a661a8c43b839f042e08b40ec889100ba235a155c5e90bde17c45d6839f14e2032407c81010f9615ac2c285bb0b6a23c444888f300ba0aac3c38d3e85af18bc3188671185630742f784db0192161a169cec718490aae372874d184a17c415588ef05a60c7c43b42d38a661c0a155cbfb11a50a7614e8380841702ec495801910d9082607580e311de14cc43b4151984a36f447b8a030a5e2eb43378699105e0aac56a88f3197612b46de88f7140614bc5d685690192333418b88bf02a226c4328415189d6216c6ec88f08193032444880d7042e0b4c0a888f7066a082401b80f701fa13ac3e586510ad608a4105857d05ae0e9a0a8c0c91122035c10b82d30d4203240348150866b03241048069006e0cd407b80fd0f9608a41d386c302a22eba19ac0c91122035c10b82d390b60ca43a58a8d05a62abc43b42d78e221b0c66684c90d2d0b362758cc08193089c01b87cb01f20824064822d074d03261168209006e1f2c07c839f0b760b3433a80d7042e0ca43a680f710b6031c06482d70d2e2ebc01088f085af15e431d42cd899e1a4c328429f87860d9c16686a684ff17cc2f580128413082447a827f11220b4c14f887685a700dc07c87cb0452309214fc0d7042e0ca44a687ff0e962a3401b8521155e1a2c42d85e501ee0cd4454427f81ae085c194894d0ffe00dc116822711521f2c2f280f91b6e1a2a104c209006e035c10b827f06be0d54113885b117e1f2c07c887706521d2c546829e84ff0b4c13f82a18d361a6471385290bd22eb214fcddf11e10826104822d041200dc1a08877044e1f2c06480c501ee031c42d8ceb07a20a7c2dd8d6109a20e8214fc62f0ad20a8414f82d707050f4610b80d7006e082411387cb019203dc42d85bb19d6031c06288a9068221dc6b084d1099e0e843178579070e1a7446987e311e90e8631d85810bb61a346d588f48683082401b80f9044e1f2a104c20906820e8413fcbaf042e035c01b83290e9a09fc5cc8c0d0d3a08cc2f78579041626445d6427f8a6609fc43b43a18d361a64267857d0cb108261a08037042e23d41d087cb0ad608a4104820b115217941e880d716961a121e8c89101ae189432e8663064e23dc4698743118618ec4c8838112b622fc2628175075223c459080fd16550e8644880d7042e03dc07c885b19ce21da1a0c2d311ea196c06b8217169600dc34386850a42179443b88a901f20cd611487ca85a718bc338867314522eb429785ef05a61604324869e8577257c4ad85ff0b5e08fc4be42b18d4a1aac1638d0c8043151431f87c10f561e1c3508cb317722edc2ac850b11e6076443b834109ca045c09982bb117e0cd46b288910b66113c010842505610d06409862315da1a9215dc5450f8215640ec8877176e23cc0ef81d11772142c659863f0f0e20b4473810d022e04cc45f83410752159c15d43418d4207e468c88910b660084227842509b6040407c87ca866b2edc47985450f8215640ef81d11772142c31f88130f561a8441688e70c6a18e424e863109ca043408b8133117e0aec1d483450c9a193c2d08bc70bf217346dd869711e90aee40987870d562db42fc846d0b4216ac22742b18c7e204c3d584d509ba18d424e84ad020213943e5810d022e22fc12c85a91a3109fe35081bb10b6142c3e08952840b17846a941f781761b2445441d7911e05520e7c04b15b506ce26d8e5f18aa18ea0d6c4ab0a5619e428441078366208a039c59f04420ffa020c6a10032041c00e866f0d86010444d8ea710de075c039839300be038c18281ce80e71b0c3378e290d321a6c2f685290e4d010600e86c319de0102031c22d0cc9010600e810700821a843618ea700c607841c2805f0cde01cc0d680e3039f0c8c3a5894d0f7a1dbc4ba83a90f6506b60f0874f10e501ce46580731105018e361866f07263a2c714869b0bda07842948e1d10fe17f45b94041825a1ebc00c866f0d860104031805f11022324039c3ab1581018e00c866f0d86010444083931d1638a434d85ed0fee2d3c1d483e915822322020c39d0862169c34c401d820e0a94020889711262074450801d00be018c43781d700e5018e02088a1113a007402f8663103a224c44b8107054a05e40f081ad0742)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48c0f78a7e8e5f17b44668393125a35cc49a86c719dd17b618185190726030c39788850bda1dbe6b9892c8bdb0d7442389350d8e17b445b85e50d1620143a686f792f233ac44f45ed83de0e5c58183e387c610321c9c8f30dee23341c989330a321dc44228905123203944a68acb0ea603c428c80690bda201440187730f7a32ac57b83fb87f6156a2f6c2fd01ca253456587531a62148c5a085ed03fe206a072c76f0ffe32ac07247719a5e2552397c0ef1a5e3b4a1c9c6f7119a23cc03480750b3636141c9839d11c222141d58ed48def01a403a86f7126607d450185f11b091bde47985190dee2214077882b02fd1bde6c288f30a32047c0348075018624644828847108a1bdc53487f9100a200c470875b0e9a1ef418286630fd6296450e80f105851bde28c806900ea030c42386d10d1623842f28a69116d1b4628c89fe8c230e744cd4517885a0094013832682ff07740bf45078722141a145c43f028a27ca082c8b707323032058c63101621baa061c0c3124e0a2c4348105003223cc28b82e11265145e061892705161c744344187830e0d021ddc35111d10a2e061892701ae0a2c49985190a2d0a2e4968611113e0eec03486f700ea1b4414546f78c22227c2cd824b0da3030c49380d707aa0e6c1cc88e1110a22dc1828ea9043a2842308ccf30777030c49383bb00d207d4499851901ae145e1fa86250c462bc21faca5b12590f8607a80fb0ded0eee061892710d20c2600c88f30d921c7449941f58d921b0c03a40c3818624b20dfc6c90ee203160ec8ae107660c8c02e88cd0e96227c1a88a8d0f7a04e42ac810d0a7e15144f9893507be2c62061c0c311c2035c0df8869018a221408080f90f7e07d449987cf05c30e6c364828b8e5e1a6a0fac3050cc60c8c3a5894d0f0a1ffc3428e4b0bb622dc4d28229113e2e447358c2e818b21a40ec87cf018a24cc2908ab915d5031643481d902f201a436482e10ab21ed43e089a10dca031439b8aaf119a33bc44f40c585c215643dd87930d9221a449a87111406176c2f481f50d7603141d4828b119907d62fc86130c3207d41f08b9106b61042170c6c90a7e151449a871114061a8c35c85e919d906fe06188e101fa2214168889f037e092e17c88f2837f353c49a8545037e24cc3648a72837f14846998aea818b24d438886c513ed030e1dd88cd018a22dc1708933049621a406b82f311e60d4450d810d01860e3444281d90611030e1a88a1b0186283c1e9831307ea1efc0808a7f193206fc56b43f586a20f4c54c85be8777031445b82e11266179406b895505e60eec4a688f3110a1ffc08080f9071a294434287bf126a1b4418c86c707fd0b861258869018a22dc1ea88f305da1962125c0c5116e035c07e80f701fe221417088cd077624cc125889f07aa0bb447943d58cea0e3c364869a84970d7c12543bb99c61782125c7bf00d2211c1668075071e0eec12542e181fe03dc3df82ef113e0d4c18c8069049a0a0c50780748497211c18c8409087e07ac125829b0a2e184417043bb89d60f541eb843f1bb503163d787e3018a040c27587bf0632211c11482f70ad60fd431d4393854a0d8c1c9869107751f8e3d78885054a0d8c06b80ff10d21f8c499839307761fc636488f301761b0c49a47e383b2148449687cf0fa3387c1d98709119a04e41e9831306a2309a062c0f710d203143e7c8f30f670be432c40c58f5e221406180c506360a941b180d7071621ec49a87b312661b241dd47b395d220143a68955119a0f4c1a88b628f5f040407c86f68f3f0ad41cb8ac30a6214ac3df8a2500fe0e82283c2b503361a942834241822e09023b8ca7310d11db61c683d316711dae0328d988e030934380473d80f201fc04183d7078f1efc3498c9c857b16441a0829303120af2120cc3d060601a4705813b0662039c06d8cd0840b0c141b6407380e60812018c8b70722211c03f80790106090451a803084770f1c11d47378cd2271a0fac095013607d2397c69f0bde1baa381c6eb18be2892378c15f0de11bee25b855d1b851bae339867114491b46331865d11c20f6449a42f78956132c17b44f982c213e2355c353062a093449e8a408d530d4c09183171d962902353c369130a1a12352c07f16751a8e36386bc8d3b0e441a0819c8d2b19e433b8a248d2719fc33e8a248d231b242cd80748ccb014422746598176010449a41378a5605c41c88d93026d027604e8c2e85ef18d425682f708411336034830312aa13340978e508c7f085c0288280876f07641db443d887a08fc1f345fd81b622c22f6c8c716650bc62b38aa0814f045c075830300d21e543cf895b0f421d3437282df06622c44192813b02722d5c16780a7011e10ec39882f08bc3148467d45c78826102c0f983d68b532cbc53189fe8b4f35a46b7459f954a202c4b38ae88b3719bc51c40b7853e008c1e08a451c42292c35380b703fe171a2bec8a71c9a30d22bcc38506410aae15588a888d311a400a800b0026107421084d48aeb0fdc28144f7808224c2178c26905e1133601183da85431a8438288f1176e23cc659885b105e19243658567178e17a401e8a091a0e10d426684d119061fcc25788d2847b0c84194830501c6234c1ca88768367180411e859882a315d42da88f30b7622442d585790d4213dc36189bd054206cc45f8e31047e) (ReplayFast.packedGroup 6 0x21a4466819f125a2ee449a8d4f0495067e09c893311c20c14018889f0162142c4ff88050e9a25e445b89270a720be43b788f28273238418280c310d202c403481f5027223cc496819f119a25944938def037d067e061886900d207d4470813911e60d744968305033e249c6f7888503de0e6c209419f818621a4034813911e624b4058850b1a9e24d42a28737106e204209cc565006300c449980c310d201a40fa8cf2806304e401889268273030c1688868806300c447080b10a1627fc402874d14b2085c3ff87990cc60c1403485bb125a127c37d87e8806300c4058850b116e179434588030f7a030c434835f0aa216ec4968545126a316c6c240318d02030c43480b100d204e403a822d033e00c41688538806302c424182a5108e0e441f080311c0a289c74780a109262c5a0cfc1c9033e030c44c41c9818621a4058806505a23b6419a419f845a1c8209cc681018621a40cf822d07160d640588847058204e415c84850a760a4c3498501087e29dc51d87d5127a0f5a0cfc38b018621a41ac86810162211c2418693045a04e429d850114ee24fc6a487d5102d04e61c581ef08ae0f841478376818b031449a806903ea24b42a280b10a16258c49385510f6e254475485e9110a14b451240c5816216341fa85cd1449030e3e780c30162142c062819f12661b1c082c935166a200c3de80b10a162ee449640c5818a249c06180b10a161b243638933126a387c3f58b350e122384402874d12aa23341a883d31436043409c81d9110a14c41c68d9b0d263ad2062c309018500e631b89070072186a061c0c50162142c08289330186221407181d90f9e387c1ad87091552227a061c105126603143e7835b113e0bbc45b80c31259067e07180eb033d04163e780b1020a06fe442852d0a6a0e6c3814105818a1f3c1ad889f0162142c0ec855b18ee0c7a062c7cf125a041449981bf110a0764071812d0766233453088e1060a03120dfc105126602c4299852d0a6a249c3758a25003223cc1cd8c5e833f249c2998884820b1f3c058850b020a221407181d91129041638e8927125a02c42858905108a14c429580c3116e179434588050a0e1d3449a8c5b0d2a1bdc2d581c90c4a38fa061c71d124e02c42858069123224144238845072e0eec4668303022e030c3fc88051006256c3a686e50f7a0b7c1988321027a156c2a881b5059e1332061c50b13fe1a2c47085db0f3d02c60cf88f30162227c1ad810519d502c60cf88f3016224cc06188e1072621a4496810512322414423884500ba0bbc45b81bf0ea21c2418f8885072e0eec12088cc837f198c4a389670bfa2bbc52c419f87261ecc43440c3872621a43e7839310d202c4499892d0186221429080e303b21f42061c29d072621a405889330e3a249c061838d037e22dc2f2819f078a0a6c21a8481078d0a761c98869125a0ea41e983d9119a1be449a429b86320f1470184810d260a74512419f816224cc061839310d21c7449381bf116e17941c6892d120a211c422819f034205b40f8859107ae0f1421a87f30f7e0a6c45682e0878b0e4c43480b112661c7449380c3125a0414482884510660ffc170c9350a0e29420dfc38d108e06fa147c2b5108e1cf2082c0b11266041436389350cba0e4c4348905108a24b41e2889f051e0b84470805d060a1fac4b58ae10a3a143c3a181df03a2268460c8c72878b02c4499839310d204143638935125a151426288850cba241442283c50d0a141e32e87f9134231cc40187bd0a8a2ee42ac851d0a1e077c0e88c18878b176c2f28d41116d0a3e1c9886901b6039c0588933020a1b1c49a892d0a8a01a448c8905108a09941708b9111c20f142f185450cba0ba417d8d770c2e143c639828f138220421e2c65d0d0a31c469b87f910020b2428e850f13421e4c5c48a8a85c302c4499839310d20414363893501861c744968545098a22141c68927108e0bbc45b81bf8a0e0f1415e83b90bd617cc512410587261f3c43440b18fe20e4c4348575124e02c432c88f305c2221407183d511c20c140df892c81630e4c43487cf0aea249c1c9886900ba030c1708885076e087405881048aeb0e4c43480eb003223cc1ea88e117f61d2c5468575113e2abc17088848aeb006447984cf86b633aa1fac6c303910e4e06180690726249c27584dd16ca135c31c84ab07ea01d4267893303ea281434b81c90b9a15d2267c3f511e6133c1af856585f2227a267c3f511e6133c4668393124e030c27584dd084a260449680691232241442289af03ae16ac028844f0efa1e1c3bf895b0f421dcc3a6896712760bf4565895516822bda267c3f511e60e4c49384eb05f22a521fac393124e030c27584d7093a18e426e892d00d20d745398d4f135e07d449a893307ea15943fc8ae914a222142ed85e503de22dc2dd84cf0afe05643bd806a8acb15143d089a109ca2a9408683a91bed0fd6061835d00d20e4c49384eb09ae29cc0fa89331a9e24d432e89af0b56127426e84251302246448288cd03ae0c0c028802f0f7e07f4227877d0efe25fc4b38d310aca354a1c9c3f512660e4c03481f5125a030c2f6888507aa2384397c3051bdd17b654e839b0dd61a6a1fac72f113e17b4466839305de22dc3d788e10cc60fd407788850edf345c3b789348f5f0d745078a1b07a60c4c527838b05aa)) (q (ReplayFast.packedGroup 6 0x9440a189f2813302bc04c819a8f5f0d4c3cfc1230b1d106e14c85eb057d07ce0f9841a8edf07cc1f0428386260a0a3afc11716b60a023a3c4970e7b32cc2d245a7824a169a39bc5bb1bc91c86694814e82ab054c6f181548e070d2c4c881748df7099402046f781fe0242375c0d714e11a7604b838284eb08d413a8bf706591a560fa81cf061232cc1ab835f0b6e28dc12e469386b60ff22e3c059089916463d0895f1b3d05d60088295056a05d201cc0e319c62ba2002c00500710a2e002828a830f00140c342bd800a0af217bc00505ed12f6002869c826f001409b4341800a0d0224ac0051d1d11e600284bc88cb00142e341bd800a06f2231c005164911660028494887f00143f64423800a10fa210c0050b2110760028c8287e3001465d43e1800a0f821eec005182d0f5e002890686fb001420e41c9800a108a0dfc00508c506ae0028464831700142104149800a116209cc00507b9039600283f08143001451a4099800a283204bc00507ad024600289d480e70014050404f83ea0c242c2402d800a0e4423c848300fe05ac0c58b4d05822514149837d06f600b4050404d80863012025c649090901260718cca806302ec3d6801d85f20102007c65d00e5003629280ef001a0c9c3a5894d12da1ffc46e400d8c4a18ac5374005803a16ec007800d000a00c400e81bf009100fe5db87c280630074132800f000a00343e5803f03921f4a00ec01d000a003c00687c302721f2c025800f001a0014018404b8f5a353c02787d2803b0014007800d0f12007402582f90f95012e0078005001a1b1c024c7ad00631f0c5db8030803b0034002800f009a1f4c00e835d0091007600e8049801e003400281390f9500760078005001a024404c809713ae01343e9801d0092012c07287c3060606ac0a4814f03de37bc3d841498292104a072c693001e0034002804d01ca1f4a349c303003903960488099012e275c0078005001a03940f787b11bde1f0a072c0910132025c4eb800f001a0014024804b0f86127c0a780d715e22d1c28c839b002d01360068005001e1f0c007800d000a03943c44031809a00c22c5c58b0f5d152e2c5854a8cbf162c51742f185e200c2104c209006119662c58bd683f307e401845bf8b1616fa221c58b0885187e5e080308a1b1434018461b963a00c2309cdd5006112ee25d80308c17197c01841c1838200c22f6cb87006116e62c58eb484ef162c13b45b799fa00c22dacea10061169647680308b473b2401845a19ab200c22cfc58b1ced163643a80308aff162c7304575971e00c22b7c58b107d15b674280308acf16dc01845658c3e00c229cc9410061141e5158030892f125c01842d58b160b52279cdd1006113365bb8030898b37ac018407180e200c2242cbc7006111ce504803087ff351401843fd99e200c21faccbf00610f8e590803084bb097401843e194d600c21e3cbcd00610f165b7803087772bf401843b194ca00c21c9c9d10061096e12d803084a7094c018424f849e00c212cc25900610dde3058030869715bc018425584aa00c2184c5b500610b862dc8030853b162c3ea42618b16098212fc58b04bd0a6e2c5861284c7162c131428f8b4600c2140c5a50061092e2d08030848315b401841f58ace00c20e7c9b50061013e00e800f000a003402680311bb22edc40f81bf0f590136027804d196d039600e832b009e09946ec8ec9108d00fe1af800f001a00143e580bb0f5a00740268049106220e401f89af050235ec3ec821710961d7c07241c9801e001400680bb00821eb20dfc35b139906ae0248005009600340ab81cf03de04220cfc30301de2bc2082c18b06fd031602e8b60803b209c0078005001a0414062801d020a209c364835110862edc4da8846820b003c002800d0f9602ec0078005001a04143d6413985f2207a082c01d000a003c00687cb0d860be44138cef103d03163d683df06a236d200ec84b003a20bc4218827009a003c002804b001a04141a483df109e03146b987d8818b20bc413804b009a0d241ef884f0752031418280690cc601244188839001e0014006859f145a15143d888131016204450a876112ce1ea43de83b106d21a1434384f308e606ac27284a71352170a082c351104d00760078005001a02ec3d6810507620be400e410590960314413804d00960d5c1a483a90272041440241398132025c0488049001e0014025800d15d61b443d88a1513ad0416024804b0ee61d341fe8d2d12d503164138099012e0244026800f000a012c006874706263954427834b07a602ec3e540c38cc6392a05bc525157902c633783df0d8a1af2018c0c310d200c444f80b70162233417788b70f5e092a058c031113e092c18180b7018621a4058806906ba041433a81f50806120c0624105818621a41ae80b70162142c4998105129a1ffc3458b350bca24d445b8d4f0d8e0e2c5918412820b24cc018889f018621a4058850b12f20c8419188b7042e035c09c8d4f020904e605b838b018621a4058853916460a3c0cb850116620b0205bc031113e030c43480b10a1601a44828847108a23841828139126627fc33187eb0ff220144ad875b13421d344bc8321116e085c0cf80b7126a0be4479835d1a9e1b1c2c6853916462cc41cb877b07c5067e018889f11c204e449980b10a1627fc40187bd0186) (ReplayFast.packedGroup 6 0x278c614808b07cd0f5666e8711017619cc338862f175a16ec54d42ab8e2202ec1ea82aa887b02ec5d6410382f2040a1eac6710ce628a4246843d07a912363388673145218bc21e85810d1a133a21ec7110b760c2421e848d091f2edc44e448d8d9219c43398a290e2218bc246887f1d720e6c5db8dcf0d3d123602e831f076e1c3410b87930b0e176c6a3445188a219cc338862f0fee226c2f786c91b8e220402e82ef11662a9c23e8587042e0eda228c43d18ca1c4221ec7110d9229cc55a43d58ce619c431785810b0a17bc2f88359802a2bfa197c54517e90a7e03c809684df26cc72242698d92073a11dc645065d08de33186a680971b1c025420b891a10f20f9c669053d06be33481ae83cb1b1c3d940c58b6203120d9c6410475049e3218126815f0d64057417d8d861a520a1c5af0365042e340810a826f0d440a1408d86b207ca044c6410ac501d611682f0804302340108351122a02244308075112e0174462830311f2114441a848f091a01a408b84e90f561e9c37287590f0604ec198844701d6036c073823719ae10b2046c07502fa225a010c021061201a40448861011a175448e8075112e123c24881370efa1e044d087b91b76305449081e118b623aa09bc48d1719023601081ce81130084044808d123a0c24085408d81120084034808d07c5022603a889706ba05f203ac02105c201d448e810b06be0224430410b9af62724105408984ca0d6c47580bb0082248203ac2650d0201d41af835b06aa218447580bb0216248203ac02100d201d443083fd0d020b84247848d1966245404484e9021a045c4628255068e18dc14040898f4226543da880d182a274c0f089210d8e23aa03ac02105c201a409b402180d202240108075112e0d7c2dd8137811a195a03ac075124202242d8806903ca204c407874d0f2204da0f2c68113a501d603a817d85f223aa03ac021011201a46a78911091e123403a408d891e1234275891100eb245428c849f1a250086430807511d60074010407590c21234034808d112e16c402e844d0efa1e844af80750c4e13da046c5bb06b6316c48a8bb71241022648e817d1222022444b808d10c2006466e88ea811b24740be89110112225c1af85bb1af61754267820a811323e40468089106a123c248848d00d22454524849f0f561e9c3d0874d0f061e443da85b104de2be4226859900ea10ac11c82690c520c9407780e1096a1b54392855305f20792137c48f091a01742d8844d0efa1e844af84e30c4e01d20bec17d0f6a1e844af848f091a01a42d680750c4e09ba0bec91d0baa123c2a88c150a1614bc0be830500be1c541ea887d03ba23aa297c48f09221234034874d0b5a049c48a417d891e154460a85d50a16123c248806902fa21f4297839b143e1ac434f865b0bb616b463d417d82fa0c8a297c5d511d600840f08e5d10c233cc29788ae8bab1b2436180208a5f25e444b452992aa0c84011822289ef123c246826f89c6245209bc491091a01a403a85990c5234f203ac48d0922164a010c021017601a403a886d0a52038c444813704160c2427b82410d02078436582f30ca632cc45d824b050224c42ea85cd0e8a02ec1aa826f11a20ae43a78e688a53082c010806900ea02ec436890d109a248429488d112aa253463f4529804202ec09b830909ee32cc120828104aa1d1227bc13703ea0c24264ccb3090912be18083050c7619fc02f433782e237ca105c021017624dc09b806900ea02ec43681e10e2207d405d8931041621b419b84c9006212b4257863a89930c240fa84351966130612584850b9a11ca218c6110862385a257c0bb06360c5c02f874f11a10cde1848cb3038215942f64137826e00840348075066e0bcc05d89371b1602ec43681e104160bf417c82eb114616ec38885f1140e018c09086110aba1094514888909de14a43d1805f060a24c407185ad00d210ec67b8c491a3a04543c085fb1b2a310219bce53026d0b5e28e855a826f008405d806900ea082c43682a1126e0bcc45d82d70a42222417c8021017601a403a820b10da078445184f719de16ec1168da111a208ac3c683b30e9e0abc06b813700bd0b5e0f0890d109a24842ad87c10f6e0bf417c877312ce228c4ba8b4119de2342150c0bb0e1e0bcc45d85f11b7a1a5c29782af05f2018c451402180d201d442d88f705421b2c16b889119de22fc181865f19de22fc4788cb3022e0084279875916b50b5e15084c90d961c14034807504ca0bbc1b088a90cbe0c240fa8cb30496121414085d30bd60cdc104858085431c1415082ab8ce619c451482d6854323dc03480750e0a0aac02f84c110b623c4257815111e20a844dc8bb7073a0fd416944c190ee216c47b88f101c60c14191874b0f7a07646e642ab80d201d438288f710b60aac31c8319062622fc260887701c623c401086e51bbd13062998cb90542118a155c2ab11ee23c45db81f513390aae47b806900ea1c1442d849d095623c43e782ab0f7613040a847bb8f761a5a155c87701c6151403481d917a2045c45f82ab00422edc3a684c50fa3391c44847cf91ee1c1403480750f7632e23dfc2e104951eee150815088cb0e2c232450d878214321f3c13f0276069c1f347b383ea0c245f585b688430d744d742e38de637e407882e284a30e2c702842082871b1c5ff40af8846))) (q (q (ReplayFast.packedGroup 6 0xd643a887090f6e085c630829911460d6c6a485bb04ea0a1214cc35911a20c0c034890d109a087c4fa86b10226158a002c38b000a1dec04b8298800b00b41a082b50716085c00283a9012e0f4c03c88d1032e035c01b87ad01ea21b4563874312b60b7c4984005805a0e2c1bf82ad000900b60b8802d055d00161c582bd0812103c0cb833708fa0014157402d856a05b401687ac866f0ad40cb80370f5a192c6648c9c800b19fc002833686f314c429582ae85330ad454982c1057201fc14c87ad0cce0aba1acc51901d628cc3128a1115990a3e18481f5051d0cc60348adc864f14b475740278a320d7c49885bb00d21d1c2d6843b004e222475480ef0f2a1e6c6978a5b12be1e0c31286210b2e34fc19382350c7d009e1af81bb0e8e01a449884b303de009c34582d388761fe43ff87a10f021e645888d3f164e0434307402786be16ec2ed85e5117608b41cb83350ed630fa012c027004a0ca2155c0fb01ea1eb2153c315062e1eb2146ca3d134e2f2a0b0c15f02c21d12144c3af195108f61a4831504bd082e3318972813319fc0b8809883ab024c2d3411f8eee184206ec07d008302ec17c82f3008222ea03ec08b105a239c034811f0bde17a42f88bad00fa23bc0a88c1d09d61934327885b11e230944488355117e0c0c08b80dd0b5a32345db843b0486091447b8ce1034e1d5c3a589e507521af41da853f0c4e2bec4aa84250dd5069e21d87850f5234fc27384e900a6129c2a386d30bd903760a888f109d6216c08b830319663094448808b095622a403488e7105a07040fa84f314da264411a87cb01a20f5c19880b50a12017c3a887570a7e251c3ae8a8d0f5204f4272862301ba088410d86d3077e0a9c1b3413b8bf2092a03ec11f0be204ec478811f0be222a40d38069105a0bbc4488355117e1f84053898b022e1d0c4f187a100f9069e08f85f101d604ee42d835f05a5047e045811f112204ec47783e70d32069c0778490834f04ec1f3808b0d2e142c477811f1122069c3a5896d162a12e20d3ce4706f2282a09dc08b02a21934327813a823f022c2dd835506be22fc42d811f02a2193409dc69714be307208fc5bb11ce20b404588ef07ce03ac34b850b0fc21d2c4b684bf023e128421285810b1211cc2b482170e2a1c6c22083b710ed022e317865b0cea19c4339871105560f5410b84f70176017c045822d19ba16ec21e88ef11ce22a42c0810b060a0f9c212847d06aa0d7c34f8321117e216c1cf87430e960f044f480eb02f21d6c4b6811306ce0da454f84bf051a021c38c870481d310ec319895f14aa2b142cc408b8e2202ec155808b113623bc0748451061103a615584f70d021c4405d8d7f11de19c433987f70c5e160423e8b8a81171c4405d84f707aa085c155866f0ce619c431781d501d210f444883e702761604329842508fa06ec1b0869f10b608f4195848d0d5a1d2c174870912da022a09dc3d504621c4405d82290f9602d42d982ab07ce19d427b821706120a2434f839d10ee03bc25a8a0b10b61d2c3a4805d17d22a343c286e1027609b416282fb034e34fc105844c851319c405d871b10ee01ec25a885a81d3075427b87110ce619c43178aa701d21c9c23e82890b0103a60ea84f7154e0aac31780e90b0211f437440e98cea017c0ea84f7154e0f5410b87110ce619c432d86330b560c24074850b04663ae429a84f484670c1403480ef064e1d0c3a5895f134225b475484b910ce189c1ae85ff0b2a02240378235156e02fa074c67500be0c1428580eb064a1d0c3a5874912b62a344b686e11d9a0174554813b04da12e407481a70472301a0eac3d5046613dc31781d508f21604184871105120bbc1094289891e0c220eac2ab0e2202ec1f3867500be0c1403486710ce60f541ac846b09ee085c32d81fd0ba22244445881d1126371c43780ef064e1d0c3a5895b0eb62a344b6875906ba0d44429888d078230b4378851306ce0a2414687450d1e07546b84759891e073a2e8c3d5040e0aac38880bb07ce19d402f83050ce219cc1ac84f7042e196c31982ef1152371c43880ef064e1d0c3a5895b13422a3443880ef017622a42e88aaf10a917461ae81cf1d9a0d7405f8343075201ba010c0210ba1003e010800e814f0084053446f804211ba158c021056115f6010857c8e8b00844a7423b804208ea392c0211c850f2e01083ca8ddb008437642ff80420bfa38ac0210fdd0b0e01082c28e0b00845e146ef8042343a36dc0211aa50f6e01083da8daf008464345c38042170a1e6c02107990efe01083be836f00840db46b180422e12353c02118411a5601089be8d1f0084609468d80421dd222ac02108a9197e01086da8c830084377408f8042023a308c0210f1517b601086d68bab0084672456380421d8a2a9c02115a114be0108ac88467001c008823289ef0f5433986710bde004c00580150e220aac3fb8aad0f9617c434684cf04650f5638886730ce20f542f78013002a002c1be804f09eb2edc5b943d585561c4405d83e707aa19cc338862f0b0e1a7c23e8e1a87cf1b2427a43d587aa1c4405d82ab0d1e0f1c1f3845111dd0f9e34783c707aa1c44247862f0d1e161c33a805f0e2202ec1f3848c896b19bc0dd448d891a124643b839d184912361cd839905de21c21f3c425060a03bc4c180ef1791022e01080ef00ba) (ReplayFast.packedGroup 6 0x22ec0be88b90cba057405388b304ca093c45280b1116a084c6598c5d07c6187c02f40a7849e2294058817d117222ac41080eb014e2ed410c821f04ce14bc5ce8c7718c1099e02e830300d2099c4e1424f849e061e0c388a8849f07dc4598137049e0d4418481f507c632cc0258613049615942e683c715a611ca0fbc17d11721c7405840a7814e26b209bc187115204dc267888a826f02c40be88b9026e1c744594137816201741328187115205f445c81f7026e1d443aa89670f06252c542805f087222d421d81cf07260d4430f4137830e09c4058805d030e22a445a82131bb234fc45d88a50f0204dc1a887b90396396c19b428b847e0cc2138c06901620c240fa8bed196622d4181875e83ef09940c388a902fa22e42ed85e30bba185c0fb877d04e2073c18481f5078e0d4413dccb30b6d09c603480b11156208445a87a108762954583811508dd07de2d980b100ba2a142278425116a10ec0cfc30908e5061e058827b054d05f6058817d115209ec138417d8d02067c26781f70d02067c0be8871111622940c380b101c622ac02e831f0e0e1c344ad86e10f060a2c0fa85b3150a113c21c84250b6e1612145c05d060601a411f8b2f14f6270c1638219043e0bec2974187860602c4071806911562084184823f00ba0c7c4e187070e1a044c087895b0dc22cbc53d82fb058e061a0fbc88b0d02067c0be887101620d440e7805d063e1c343c18d3f116905f6045839b0d321a6c29685e913bd02c605881f7055622a4363873d049e22a2067c8010f26351a058c855019e222c61281f710aa0a2c19e88bb01622294067888b116a0d740be82ad0736166c71489b70a5a3a32156cc5b0b5622cc438851b087608fc41082ad0856109c15e87951d510cf642a80bb11520d7410981ce816307dc459885506ae033c445828b0162073a193c1dd0ab502c61ab88b50ca616ac2bf821311760c9c2fa853f0162308a193c43b115620843d387a10f061e443da8c4900b6050c1e1842716a20c9c45485510ab21c9438243279a220e6c303887085172154067888b05160d74612428b83ee22cc19383090b5622e428c8855019e222c41088b5042615fc24f843b1176344c29f854705160fe419b88a5047e0ab42158427057a1df43ca87b500b63aa42ad82e90dd90cee21d8519093210ac21382bd0aad0cde1ef86a30d7e18cc33b829b05ba0d0a145c28b10a90c9e3298855019e222c1ae8c22857b191c3d0895f0b222c1c2cb81190aa50ab62d8843b093e26aa0fbc85503ee0aac53988a88557215406782a785f2222a0fbc85503ee22ec6a7828b819e09c6612888a83ef02ec454824f06ba13ac1f1419f917207dc6c540cf8b76033c1af82711af6067a129c5db04a509c645c80cf0afe22d41af88ab104226bc67588b30a32127c21d824f11522a1c2d68d130a8e126421385d504a71a2c3fc82fd12be0bac1e18694849f1b1c0cfc2131175033e1af828b0e8e186c452830303ea0b841af8cb30496125c45988b5093e38e42b6824f04a608d40e788b90a321b1c35788a9033e0a9c4388771053e18ec24a80d70bb60f1c374822f04e20524067814e854f0c041af81cf0d8e22a40fa82e1092e22cc45a849f0c3638e4452856d049e094c11a88b90a32067c4388771092a035c14f85db078e1ba41178271029203340a7429f8a321a2c3fc880312b61ef41fd832c85170b846bd828b03ee22ea145c3fd0d260d7c454885504f702ec37d88ba84eb0f7c2ce427388ce0a6a123c5df0d2908ce2f785e9002506ae123873308a9055e1b2862506d500fe1a9803f049a38da01fc1ab11be00fc01388f102ae1f0c1688cf3124a1b0c49786d110061ef40bf88831d061aa20abc35302ad06ae01f87af06a60fa454c87c302af16ec3b5403f804e23c405d8930804f009c74d828b024600fc13a8137045e089c13d87c280cf06ac0df81490a7611a2013c35313e6108c033815700ce13ac0134067807e0d4c138806702720d22013c9f308460d4c0a789f3084604dc13a8027006f24945db892a804f00fc01b83531436017c4fe8233054e0d1c139810b004e24da119c275053e0a6428d856f01ae19a4119843b0a8a336a14fc2ab176e3a0a14cceb9111108ce28d803f006e085c13a812d0f8624c406385ad046500fe01f8cee84f72edc3d6403f9d360d4c01f813900ce09ea01fc353007e051c13dc649050900fe01f8aa284f313ec2a640af8c761b04255854c807f0d4c01f827b050a02bc19e833b082219240ab403f815e0c5c18a8065007e04dc3d6403f862e0c54032803f04eb182c1a9827500ce09e42ba83e084eb0b8429c418b895a062a128c39100fe0ee420d800b0be62a4a07ac67b072203d464e80a107d60fb40f68a82830f37e42f6416d90b221441e88af482d307d42c140838c921934085402d843e039c563402b8b760d6c11682b904fa0a741e34005856a001422e846702d21eb403f838b0bd60e82002c38b000a00b40c3802b055e19fc0b884bd00f201fc1eb869c80570ad4041819d02da05ac3d68037169a00ac160829308f602cc039402d800a0ad43358341031205b412882310f5900161c5802d0682001424182af09fa13ec13a843f053e065a13ac00509060abc48188d10bb600b41a0837912560c9c49b850b056a0e2c1b180d7055621b403483031c12)) (q (ReplayFast.packedGroup 6 0xede1dc83b687df08cc13d4209846621bc104835d078b0be443b420984120d441b0c877065f08cc17c886e809b1384026420988fe0cbc1b08cb30466168c18481f5196609742db83c50502013c1f7820f04110d8619782330d8e0d8223fc23308fe21ba197c23310de0cbc44480bb10ee0d4423f4403843214ba197c889017621dc1a88233196607da129c7c51a8d08ce129835b0b76316c1198cb305320a7e0fa83e3039e012c1da83c684a716ec43c881910ee02ec44486fb10a20d7c4d788831af622044438519093e0bcc034829f087616b424c8a871a261094213854704a60cd214fc877017622242dd86fb10a20d7c6bd8887135e220403482330c3615b41e38873046a176c181829e846708b411982f310ed08ce2dd835b0466042c443423386b616ec62d88890466017c3348305045a085c1144233844e08bc3d8822d017621dc11988870cba17942c88a5110e61fe426289a1065e220a119c403071e12f41194591860608b410b8e74827f1c2c09f448d891a0c4c3b7409d802a02722c5c32912d6087400288e48ab31c4c32044f791a2376445142398ab222820b9c4a50636217c0b98e86846f0c1403486630a321fa201fc03f119506fe0b880f507220ad427b81be83a7090c11c888c8283198c0a082371886074a2bfc0e3143115ee43588650a32127c3ce84b684eb1cbc02f41c78dca0c7a094c3370252071c13a4571860a01a43ad897f0b92081214bc571052e176227ac4b302fa13d2044cc730112232a22dc8bf1192006442b43278a32116c52d87b7064e220a2bbc86b024221422bac5bb0e6e2dd22b7c4390efa2a122acc8cf1bea21aa23fc44310a100c601887d2888b013c184822b14520fbc4c84099813215620afc47f0906135201cc15f00710a4e1498038881f111401c43af881e00e2152c3af007105f6152817c80830a940204005800a00e206ec2a501b903d607a80388acf187401c4559931a00e2128c2510071119623280388aaf1c0c01c417582ea00e2218c431007115561528d8880eb01d401c42f785ee00e229cc58b007114d635280388a270a943714335866a00e2286c555007109fe13f803886230c4401c45099c0a00e2282cac3007106f60de8038845708ac01c44fb9d8e00e225dc4bb007113de727803889eb3a9c01c44f18f1a00e2272ce7300710ad615a80388987348c01c44c1929200e225fce2b007112f61528808896b368c01c44a79a9200e21f8c3f1007112863bd803889230a94612448d949e00e2242c2a5161911ee581803880f301e401c407780ee00e214bc297007111ce15285f688d317ac01c407f80fe00e214ac29500710e761ce8038810b0a9404242bf857e00e222bc5f300710ae615c803885830b0401c43a5854a0e92228c5f1007108961128038846308c401c4397872e00e21c8c39100710e9e15283a6889b256c19843118ae22d4a0afc39708ad03663398dfe81830c440af80d9094e03043d584e6882b105401c42938116360a054c6190d1a1a543eb80a91a7e18220dac2930071041e0da8106856f0adc01c41878606061c10c8320830f0c0c1908955043e061a222c06b005e31f430e409d813a00e2053c967014d061e0c38ca683870e0c1c0854b14a6070c360428985fa0a2417585ec888304e420542bd981a00e2090c85b177e214c17980390a4207742ad8bdf10ce1ee42ed8781066a118403a40638b760af405d810b06be219443686c3088217c409080631b7a28a2220c2f300710af642d82bd11dd10fe2dd88a085930b2430c443d889a353422242298bca31b200ac2290071004e00a800b0026107a216c5e51bba2b2a215cc6714b1108e65986a10966169220dc6c7176e24da20ac08b13b908b61168038881f12ac2aa8e5887fb157c2e543fb8a8e0fb60d4855887d7147461c43e18cf6028436043d58ac208e446c43d19a8200e21dcc4c30c9207d421a804b049610742e9890e876f07d426043b58b9a092a0fbc30903ed0ebe2dd835b0ace08b4142802f09990e862ed85e5005700ac01c439f99e6073c1ab85b48733177408f438b847e0cea11ecd35189104a6363835107be0cdc35a81c70a9a119c14d8ca113e20d0c0668128838f0f7c04d81c7047a30ea1bcc6df0ab10dae21d87850b8e190c6468117048609140d3436583ea0c241254353871600e21a3c7bd039628721a0c54b071103960728342867b0fac1c042e185c21212186c3990071047e20a811f0859046e369811b0bd9078e0f1855a855b150c68141e389e215620e9c1d303c619020bec2ad11de0e6c3408d7f011605f466c86990a5a23ea156c039055a0e6c03e815101060bbc6758890857b13ac0a842ad855a14cc364817c855b14cc0be808302a10aae334850c854f14844a94271895a04aa133c5050387070c2a6424f98c603ec1eb42138ad60c6431d413b8bb615ec2bb813b0c31006e00d802304d9061e1868e3a82fb022c34d413796b22962058c315123d029e72688a7105234c43084039849e229409b817d117202c40c386c7014e22ec01c8870814f029c1ad81370c961b1c45d8213026e1b1c1278cb303ef07d412584850b6e17341e340a7814e222c0fb88b3026e1b1c45d824f114a02c42dd8da1196622d410986f918ba07d40e0824b090a0ea402f87690ba60e3464e40a7826e1b1c12788a50606) (ReplayFast.packedGroup 6 0x16ac08585b30b5a228c1af84bb06b621b402088f6800b0064495800509d621b44988cb301ba07dc49b8083009a045c0f0812903b212c20f0c04d09ea32e40f0874f11c907de0268117121a213409e89550bfa039c0fb413d822e0c0c3a1874b129a256c54687bd0ffe0cc44f2813d1a62356c6ab82cf07f61a520fbc309009a0c0c486884d0642085c0fb83310ea2259c6988d5700421b9c6fc88a303ea08ac17041f7846a07d414040dd809a0064495800509d621b4498811700d22434426843b06d6323467087570f9a200c3a58243048a0f0c06e8937150e25542fe80e70da60f6c3a286db020e14743118d1281bb13ac4368931009a0cac27b8083099e0a8447b4005809a0cac002886d01ba09940fb40dd857624dc45182b107f2001443680191256358406e82bd000a21b4158804d03c20ecc49842bd8e22035c07183f7086204a215dc8a305620fe434086cb1ce10ac647b82b111460d6c6b042b1800a0994436804d065607da002c8db1146006449582bb003224ac46d88a3056204a449b8aab01fa236c451804d060610841ae81ef1abe0c240ac810d00a20a2c63a8751000a251c4b388e50642252c10b85db0942103a158c01912560134486884d057a24dc053875105f223dc2108309165e0a2c17482fb03620f342f682b115d50af600c892b05770be447b8baf14e50ac6402874d1051032e1cb81288033032c28c801910da01343b880ef02520ac44518aab0196146400c886d009a1dc407781290562228c17784b3065601a4486884d000a16d4472823f0cc61b4419d81878ff220144ad874d030d0ac628c868100d20d7c67587470d9624c40f7843b05a6126434584250bb6179419a40cb803221b449b81bb009a0c0c49880cb1bde04a200cc01911ee0ac4094871d126e032e36e86c90736032a158c01911ee03ac026818111460ac42928d2f0fc10ac649b82058d920aea0c0c01911ee337438e893682fb022c15e416182fa04a2026c16103020134451891b11a106060b08937009a228c468802710da08143a5894d0f7a1ffc0c042af9b56178c1cc418183020a9c0944205809a2344451802710da058449b834d035204a46cd818111ca1ffc52c8781042e08142dd89311b4e0a12102c04d11a2182c45141a9854e15fc3db41818302058449b804d11a2228c0138d9b11ca252c2ed83d08303058449b804d11a2228c06185e111ca366c0944161809a228c468815386aa16ec085404d85f2013209bc39d011614cc15e40a592ce0a62026c8f7014a04a44688161126e054c43688d106a2029409482650e3a24ac158804d00be0e3406dc3d30b7d0136052812904ca23441a8871d12560ac406d85af121a2134182894b100a1ffc401874d0dca1e043de85fd0b16296409b80e704321b643bc805d05d201340c081d105ad036e2d7890d109a17942f185dd000a017c06d850f0c22017409b874b0f0a34fc4984181900a1ffc3a687810301036e182871d121a21344ff87eb100a1ffc07380db0e9a1e0452c82190db21de402e81818a2e113a0a9c12902c224dc47b835100d207bc177800500be054c49585190da21cf4169893082a70e5c0f7835101fa13ac0a98123024a371459c80790271058647b839b175e1c3c065c6991c4e03642f482ae814b234406580a5126e0be447b82ef06190296290838b05f217742f185e511a2032c486884d11ee0d4c02f83050cc627fc3fc880506c21d6c3a6871f1612087c10c8161040a0da40c08183059606a405283cf011e1d921c5c8d101961a2c402874d06c20be447b87eb1c8e0d4c02f43618ffe1e0446880cb01ae03bc071892b10da2594275835707c624c421d82f911ee101c68f8a8481970d8449b838b155605e4132890d109a0d440e780cb00be0c1433180a7161e1c244958965063e21b21c5c36102f209941db838b0e4623dc1a882b10196017c285893713fe1ffc3c088050e9a05e43f58a8901ae038c43684eb0292118449843b786c224dc4958ec512610e2e49b817904ca1c8c47b83510562032c02f852113fe1ffc3c087eb01ae038c436893109d6118426e40a7928e029a1b0c3610b8a022c34d8dcb17790d86045892b06c21a64713869b082a372c10e82af09fa0bb447b8351139215cc2578ab286c30be41f341f7926232cc27b81f6866f17946d54333858a0b1c40d40cb86260f4c6e98a1b05aa0dfc0658a7e809b17b47058eb3009a016a0a4c4d918fa12ac256853b013a115c2b38148865f176c15c422383fe1d12079c2fd0d290006111800101e50b8e2b3818a8533231c28885231a620b8c308423387b21032094c129110e08cc4378299065e21dc15dc2ef05250a6609488870d921b0c14c42b1839e0f8c1848cb3076e07da14cc889017621da0f2c5ff0cba01a418182bb0516323c19987f90ea6157c1e482fb07d6203470a82b082530794094829884130fac21e4129846621bc09486c7078904a61048129046621bc0f285af00d2206432a88831d7a10ec28c849f05de344c29f836108ca0cdc02f88730cc60e2a094c12906c10fbe10c821f05f60f6a094c1e507de1b1c4288209046621bc094844287df0a640f243b98bba35d20f2c209061207941b08cb3053d07961048309046621bc1dc89af19661cf40f283c4877321441b081f5061208241f183ef039e1b1c38e88811966)))) (q (q (q (ReplayFast.packedGroup 6 0x8b42dd822b0966248c3e984c319aa380c31b85831326176c212857b10cd02964a380a4826f13b4328406380c6048c09b80ef133104de00e80a3000a1b0c337812905e61392031c01d01460014361866f05e604dc228806309f604a434b805f0a160be40ee8cf312ca2234137855a8177062c31d4063803a12cc1fc80631811007605d801d00090606118825081330c6c04c417f80860114198882482c30eac196414f872204a20a0c5db02d1048e2eb814f00d202ec00288fd107a1bec11685bb10ca33cc200892502c204a40b5843b150e24fc5ba86350ad60bac0148e79016a03d4354805f070a232433183ab1502048c3ad81410bc6170a0b5c35f045a07d42ba4161845a2f7c0bf85db0f720bc419a878108c1053e1fc8554829b06d419e414b844a1aaa09ec0690cc60c145f8412b995a1a12091c6630ff21a1c4a5850f0ba9042e07180eb02c104160348663060a1e3a072c07d021502de32e809a815711a42b3409b843a08a2049c52d025102061898bc480cb14ac094403992ce34c42fe86871c3e1a2c52186210cc2039c2f183210446165a01ac56113d900ce2fe832901ce1b9a001c5e50d1620143a685fd0ffe1e043fc895b105a239c21682df022e2c6c10b821b04420cc44488003059e15a44c98731084a117c124400b86360c64005863700661f2c17c878906fa264c179822c806700bc0f7838d06ba1b1c119402986fa1f6473c84eb09b1002e07280b701f60c6c189802f0246052c363800b00ca00ca005c12301ca00bc0a586c701f60c6c189800b005200ce17988f5117e04f44484029812603ec1af812b1d95002e00580350c6603ec05b802f020a1b040a6814b0246039418d83130052192c1848d690536026c0954029806610cc2398028806718dc2c28581006600e2005c0350632039431980fb016e00bc08286c1090a05340a581230c92193400580290073144c0d08373033100a631b858108661ba2005c0b701f60c4c31c8633010200a4005814f12ee065401c40358c6603ec05b802f020a1b04091814d0c6e117423385cd015614dc039816b033200cc01a8586829b18e40c0414b81f602dc01781050246039431c86330c6e052c0a6818189d629720a6c02f0d7a1aec0a6802f0d7602040198035030211cc2c341818b9a161a0a6c02f01f606645a7853708ba120c23e814c80cb01941af8720829b067c14d809b0a99052e017863301f602dc08282670d79041605083710209048e01780b701f618cc1ca824f1d3a1b0c0058699167e0284082c3751b610396118807f072202dc07d819706f60afc0d08501090611a400540b7927e02da06cc0811cad02de05b839501ca18cc66c800b0a5a03640348690816f07bc18980e503da125407d8123117e23d4448802f014204f40da80b7020904f610e842d0a16146470888ee824700bc0f381ed092a028409180b705b209e41f0412381ca12541798105872201fc0da8231037e0afc22b800a81cb07b4082800503ce119c072854d07c10416350802e81cb1254306802e816f064408240ab8c1a0f8204cc5050131023609181548113190c169408380e6095c072406b8d6e084201bc35d08c900be01b802f040a06ea017c037005e12cc002873d0832146459a8d731002200c48088410f261ef46a383b90aa100de01b8005005e06ec1ae84b30e7a123c2dd8653004e02fc18184b3010601ac0448d730835022649785e5013d02160778951016e3aa4497406b804e02fc49f85bb0bfe0d7411684a716ea0a1431786350c6e15ac0a6814b028e0f7413180d505b6056c204835300be19a404483c10fea204a026c7430ff20a6201bc02f09661cf40178037000a18f428c865d017617fc04f8bb70bca178c2ee89cf120221042a4804d143a2cd43fc89a100de0b1c70a80ab05fd013632e87fa806f00dc51f8037005e12cc00280bb00fa0f9c32a4037800a00bc25984190e7900be01b84eb005e01341ae89f9006e13ac017804d06ba001420c83e2809b001405d815111e900e65b5838706fe07146454037932e0012017c005005e13ac4ab8eb6805f00bc01b8393000a258c1ae80bb19bd00de017800501763574477402f8d021b2c1ae83e3006e1a043658039000a013401c802f010a0232017c50b008200bc2908128805f0d7407e81ef1abe056426b89e7005e01ac04980ad04e206643b68a8e811b001432e808d0d0502161ae80050cba17940428687011b352c00240858a16148409480fd03de357c1cb8535196a279c5b2819b01ba05d4547404d86ba197444e83e3009a2fd4405880f12ce1e4c6a385e515d204a46d980fd03de056459a850b0a7a11ec035404d86ba0f8c2d785ff0cba01340428c6f0d05021629080410252109451e80fd03de1f7c0ac87810cc901364208901077100e6002865d004e125c2ff8039009a179459a87f91342022402f83530741013632e8683019e125a01cc02706ba142c2908041130204a407e81ef1abe02340eb812b16d601940e281990072120404240418a16148426e801981fa04a2002c0190b5a001200cc019125601040c0874710d900660208019126e00140268303121a21342d6849710da078410b8321027a24c20f0c0050b5616b40fa83c703c209962e681f79966092a0f0c0050b5a16ac0fa84c881bb062c2314041800a16cc4514019800a) (ReplayFast.packedGroup 6 0x224425981cf01c20ca41908a5901de0c0418188d3117e02bc04682ef0c76053c0698382801b003402b885a801b16ec07288f1093e053400685bb11ea146421d81590bb61624212823c82b3056447a414d845a085c2dd80e511ea17940ac814d10b50566006835f0a3234844788803068e02220a6c5bb01ca0d6447a400d8b76039447a858d0966015c42d835f11e200343b584cc801b23d428c882d042e08b40068d2110061ef450e855105ca0bd42a386ec80af16ec072805681530b24054414b82f214ea0a4c179074904a60ce8128828f0e74094414183d204a203cc079025104960c68128820304040944123832604a2090c1f1025104760f78128821314cc09440fd871a04a207dc39b025103e607c812881eb14c409440f382e204a2078c18f025103a60c4812881c31a8436540dd8d421852002c6c10009036635e800481ab1aec00240d18d7e0012060c377000902e61ec800481670f7c00240b18d660012057c3e9000902ae362800481471b1c00240a18cf2001204ac6770009023633d8004810b190c0744083860614a2020c0430239001e003804080ff12b40b94027804e14e203bc111018101ae18c855680cf0c2414f40638c7a0f52030c645131d00c633f8960805f0c640ba4029804e27aa00ec5690155005e166802e8017353c0174009824623ba000c0630062000409481dd001216ec1af89af002d002600480010252002c00e82f91139007629081dd0ab61ed43db82f912b61e844b3881d111a224c49d857c8017018c4ec40098002018c018802909d6002429e843501fe0bcc0a4400980620074051835700c6000400283f90012017c01484eb05a204a4020806700160c541a183a900c20a1c4ec83050cc62bac4c2836680c3018c000803106ae00a427582d10082019c18a800b0ad6085417980148017018c000803106ae00a427582d10082019c1f182d50015010607b808c805304a40ee80178246146c04285c08017018c1fc8001003a028c002803100120e8c2b5824d040e002c318865b0cee19e462c8487097e005c2758a2902be161a00bc129024603bc19382ed1141002e103824d003a028c002803100020d5c058800b067e005c275815505e60bda00bc357062a096412b8017067e081c126856b002201ac0848b750d7219240aa40178d660a6c4b184670c05002e00e80a300620d5c12c8257040e0c542b5806307f20004002800907460d14092800b015e196417982b88017084430182730d8100261ab867b06260fa4141858f0f3e00241ee856b0426083453e80d3071100261ab800b005202541418cb30012005c12f83a706ca121446140298b1e04943cf828307d20c4c33d85a100e60b5416e83891396126a00bc00906ae163c141809500c201dc12f830907c6130c0a284930165002e1ab879f07d20c4c33d85bb0c36290454c81c307ba0e9c25a4001800200c400e80a3000a002c25980fd05e603d415a8181031600a2005c00100c600c400e80a3000a0bcc005867b072203d415a814d07ba1254118807f01f6289c0cb81a100e605c403080d90a6d0006179805f0062018c00e80a3000a028400088cf13b2052c49f8e910d52005a000c05f00d2000409186d10ff21e8474f85190da2200c3de855b0ffe1e644a187f9027a1d6c33183050fd610ac07882c28003017c050817900620074051800509d6236c02087f9100a1dcc3a6800105f22072000c13d0eb6198c18280b90001010627588db01fa017c331868513fe176c28580411302279c29e8cb501ba2d945118a29002a111418882970c1a098424a835703aa05640bb86050105000601884eb11b612cc446800106ae1e1c40283e313fe16b4020889d084a32c2050c17900620be406886630142048c27588db103a00043c388050d0a27fc2ed850b008214f406e8425113a005422f83c68143146405086d10fd610ac02281ff0ff203c4070813d0d990346031803110922424450843f06be236c11689af125e048c24f816b127e10ec1758b751502157431a86370ad6072474880d10b1209fc0b780d5028e0a12068c43b0b5a01a4212843715f6347423585410bf603ca05ec94712ce0c84345821702810286181806902c2298c3684099873e13ac1c9408780d2061a018c2f3010e048c00e806310d60fe4090857701420d8c1c882b502da02640c080308173312c17e828905ce0c8c19086411bf2086439d80b9017a0db42b8829081430be400e806310d6017c3318305010e048c1fc80a3000a04842bb885d102a01a442985bb045a08ac2788cd509de028428e80010f0e20144a58d310bb6008403a89a5066a160c0de84250aba02d422f84a90c590006182801d0ee61d34144832306421bfc39580230001028611685bb045613c466a852b0956017c3f589ff01ae1ffc40184db0f021ef421288671966154422f853f098a07d422281c1035a034418e4087803a018c43583f90242217440a82f30a320be4050805f0da20c14331842b0fd61fe440280f101c21d6c3b986cd18960bf4100820306ce0db411b83ad0ab2021a050c01d07f2018c17982f910a608b443585190966028c002857710ba2054034839103220ea41f480a108b601e418182c10bb61a2c3fc880512b61d3419688c712aa2b2c0ff80f10d99064600e83f901460014031857705e60ad41c882f910a6)) (q (ReplayFast.packedGroup 6 0x11ac008800d0012000c42d88db1122009445f8357000e0bbc03e84dd09b212ac02b407d80220034004835711b6001c00b88f501ae032407f820b0f96024417b88d301020272029c01711ea196c331821311a50096008800310b6005c47a85e308da236c448802500a61a2a02bc3af07e22eb2029c23f0b5e005c47a8069105a1fe43ff895b12be0a2c59785970362158c08284df11e100962d7865d0bfe1a0c5798060800711c4236801711ea178c22988e7105a000c071820b004a2014726402581c61d3438f85fd004a0c8c0c1818511fe06940b3400388da005c47a85e31bba11b4212801711ea178c2358011001a002403f806500a62eb409180f10d1620ec26c88030c7212743de807d11e2053c0018551117e14fc2a2805680ff0044006800909ba135406b80c9020218d44c987d105ed014e2368425002e23d42f1846b002200340048065175a014c41d84d90c721274478807d015e197403f868a81630fc41d7407f86c620b43fc880312b61ef42a8855b0a7e151c0ef807f117e045c16f8331048a0f32057c01711ea178c03e846d00d20fac69b87f90a7e15144bf8303117e01fe05781350a960e0203ec01711ea01a44698663060a04aa029c00d0012035c07c8101024a25ac3e58e0f11a500ce07b8032805f053c14a802f01e60e1a019cdab10b5007e11a84888023003400480171966007c275885b11e2014c08b88bf00fa22442d988f50066198c18481f501ca02c412587cb0bf2004463884d10bb6067a019c017001a0024659801f09d6216c4788053022e22fc03e8891021a234c01985db01ca02c40cf87cb09a201fa019c00d001213ac42d88f100a6045c45f810d003e234c1898017196601f444885b30222045447a88e7105a04c417d8491079600cc30c85f902661f0440982a7154a053c057808d026a099c1c14133802e23d400680091966007c275885b11e2014c08b88bf00fa22442d9882d11ce043408a811111a604c417d80330c3217e42f68df900ba1ce41368235051d00ce3ed87e70fba26843a680a7006504c6006800909d6216c00b8cb3003e23c40298117117e01f4174889080670c4c2f683cb1bf22a9401980af011a053c5b183830c9a099c06c4053803e003400480531122039405887cb00221344083c0c9009d039600680091966007c18481f50502092c275885b11e215941078207117e187c02785831376234c21785cd0c7631740508bac8163007c0068009086a013c17782308023007c184800d001232cc0fa824b05020b7400b8011095a097418b863b0ba603740508a29175a067c058845680a732cc00f830903ea0a0411a824b0bf2039400b805300fa186445f844d0fb5039600f8cb3002e16cc448807d09e622fc11a80e50ea60cc2072c01f001a002465985b3112207040fa85ab14da1f2c0c58053002e23d43ff894b11a629440468ace8163067c26d85cd0a2501f61fa825503f2038405883fe80a7005c2c688f4806b0454083401f801a0024478843b0b5a167c00b88f509d6216c473882d01ca0454088801f00fa171c69f865f0bda014c09981310ef21b4c21e82d70f6a1f044af874d060e00d4192407d803e003400484eb10b623c408a807d065610ec2d6859f002e23d4473882d0efa1e043d0895f0fbe2c1c1e181430bf2164c30c85990ac2178c23781aa8287003400484eb10b6005c47a87810f720a9c2d6859f11e210ec3be895f07861e84583877f12ce1d6c00f8111022a01f41958bb711ce20b40a1869508aa01640ef87190e7e1d9c5948165079e14fc09a88d30cc6055c1b4830f01860a420a1c77f12ce355a09ac08d015e001200fc8f1087616b42cf801f023f18043be895f058a166200fc00d001223c421d85ad0b3e005c47a84eb10b6117c69f8b8d084a007c0998891026a1f6c3f287a112be1ef458383c305ae047a09ac2e5026a0b22072c00d001223c421d85ad0b3e13ac42d810701ca1804684877d0fb6117c5c682e50592109444881358bb60cd2083c1d10a8e0de2072c00d001213ac42d85ad11e210ec670859f002e23d4473882d0cbe1de407287850f521ef40d38d3f09ce13a43158623020e1f1c4b38208820f003400488f1087616b42cf801711ea13ac42d88e7105a0f0c01a8b5105ae0fac09a89fb10090396416865f0ef20034478843b0b5a167c00b88f511ce1f3440183c31aae10f45a887a480fb003400488f1176e10ec2d6859f002e23d4275885b11ce20b445f8dd9022e32341b58ce1048609143ab88030e96208c03e83cd0c82030c394808280fb208c08386df07f5005e00b8cdf0612039200bc14311220034004814d117e005c42d805d175e01f40e788f11a7e0bbc3c38415038e051a0a6c14311222ebc006800902a201f407284eb039e16ac4788a1310b5050e5d785bb00fa194a069c1090d35005e1ab801680af02bc1a08004801b003444882ef0966015c1f384fb082a234c0a3872f11e1015e47a800d1122015c473882d009a23c2052c43b0b5e1f1c069404d887616bc28c8499084e01a424f8d13009a02944af80d38efe0f0c0a18eaa80af015c10b804f084a0c240b485db01ca23d428c8d210ffe1e6458a84b680af015c4a687ff0e9625b418480e511ea146469086870bb6188c5aa819e80af015c53c832110b60c0c1ab88be80af0c2407281f5001a) (ReplayFast.packedGroup 6 0x5e12585cd0095004605980d8801b0cfc19c840a80130d2c59e400786260e3c1c1400580f204a2001c00d0012000c0028107000a000c008800d001213642558cb3000e062c0e0807c800f001c0068009000a004426c84ab09ba000c00b814b0906067a00ac309076a067a003c007001a0024002801109b212ac26e80f5175a005c47a8cb311e2142c63e80030bca1a2c40187bd05de2ee444880c10f7d001e002800d0012004426e84d9095603d400e8bac800b0014001801711ea0044006800903ea10d451484ab095e00544f3800701ae176c191894d0ffe29444a580a111a60f5c4c84015800a00340048a29000607d425584af086a0c24212801711ea142c27f806513220f5c05e88d30efe1f7421587eb042e038c1e3885b092e22442d9813b087209ac2244005800600340048241000a10d400a84c70c760c042858003002e23d400c80c10b9a07ec10b83c68033000c184824103ed0056001830904820994003c003061200440068009078e032426b818b19660ec42b285b6800b19f42e7809511a60c1400b88f5000600440068009078e085c06481fb0a162d92001c01711ea004400680090032000c0028b65012a142c59a88030f7a2ee447840038032004400680090006137426c8c7d09562eb424185810b76224417784c105c5000e00c800300d20044006800911ce20b42128a2913ce00942d6850b11e210ec22f877d0f02047c4af87b90786076c5a88550800b000c00b88f5001a0024473882d002a216c0028891005e001c4788dd9003e22fa003c0190022005c47a800d0012137426c850b19f6001a00fc43b00ba16bc2de8069084a10d420e801f121e1df43c3877f093a062c3d0895f0e9a1b9427181fd007217f42a789db1ae21d12017c02f100a1d340028891001a002410b83210602243c256849107e100be3ff8781002a001442d88910b5e15a4233805d092214342c3842511e2007e21d844a800b005442d856908ce0044473882d0b76122c45f8303003e1fe4402895b0e9a255419080e7042e08ac2c1821b0b9a0ccc17a83db0476068c1d483c90a9a001200fc00d0012005c47a85690b7600bc008848b117e29b400c868b1296142c46984d711e2062c113801f190900be2ed85e5045a160a00ac01111b616f400c8003002e23d40348011001a002447388910b5e00541ab88f108762a1c3088777087a1df43d082ef003a36040aa890f021a127427340159122124444888bf047e16bc09685bd08ce006400b88f500d20044006800911ce20b4286801d002a18e465a850b005e08ac01987cb052e014c2fc86870ff2021c4af8c0a806700340048011003232d428588bf112204b4001801711ea239c41680b5019a0c6c0aa88d311e2192c3318c570b5210ac3f589ff0752087c10c87f901b21d1436b86fd0a7e13e2017c00d0012004400c8cb50a16005c47a821707e210ac18d88d2802b00742b4802f002a02ea017c01d005e062c487402f86220a5c16e82608033035c00888e7105a16b400c85bb11b6122c42d88bf12aa23c41b5874a8033035c00680090032326c01980f902021f2a00cc891002e23d40068009005e12ac064800300d20044473882d0ad6014c00c84250b0e13542ed850b11e21a144b380a51a6d0066017800d001212ac2b584af112216bc06b8057003201fc06340579122216c02e8bb1064500be00680090192035c001801711ea239c416802f0b7a15a402b801901f2040442d87cb0102109426580530b5a02740488890813b005c47a80110b76269424585db117e338c342409180ba113c3c3877f0e9a259c37980208103264c03ec0910139015e0178569001a002406480d70022005c02b84350996134c03e822b010203dc3e580b1117e25544a687ff018f005c47a852100a61a1a058c96508b2038404a4081801a0024064807d045616ec06b803280fb15a40068009019201f408182ef018e22442dd85830b9e18ea03ec01111b6024202bc58713260244286402f801a002406480d700222eb45148057005e14342c383350dee00ce00b88f50a4222445bd885a805f015c0068009005e00cc07f885a8067005c19b88f4805f005c47a85e500ae0034004802f00661f2a017c00d001203242b5802e80af003400480c901f204043e5856b098200be4c98090804b01944f34003804a11ac008800d0012020400185bb00ae08b41158bad13ce019407188db10b5000e00b88f50bc600bc23a868b0ffe1e04001807c805f000c00b88f50bc600bc23b88010d1500be44885af0102009400b88f50bc611ac008800d0012142c29384dd09ae2d944f38cb5086a062c5d6850d005e0a5c46985f9015f198c63840818102024617788908103000c00b88f50bc6355c40288030e9a020428e86f4810300442dd848b117e0c0c1548320804b035c0408971002e23d42f180250d150206001801711ea18941f5807f8ffe1e0403ec45f11e1015e00b88f5002216ec24588bf060625c46ab4025802e147447a4003802e23d42298011001a0024212846d000615743148621004a035c06489930b0e224421482ef0a1a12ac26a84ff00ca0abc1f5885b0c76201407f874d1b02255445f4025802e23d42f1846b0022003400484dd09b212ac5d680070d1220143a68321042e08744c98890800f12b4058400388da109400b88f50bc6))) (q (q (ReplayFast.packedGroup 6 0x6a4018805900ba008c02d87970a32027c4e785dd1c2a010c02288250606270a02dc00900f2008c32e85ad11fa20f446481e50606057402d87070e6a1d0c5ce80c5005a100a011c0090cba16b42ff80eb11fa20f446481e50606057408980230abe1774129806080b3002432e85ff00d2223440e8893113603ac28c809f139e17742a485430d1a01645d9806d0d4e0914403405983be016409f403181962d74015400f80120fe40188063176e219c480884100e6251c4b3800f0832042c0a98329043a123a031c00900620d4402a85ff083219745db85ad00f2219c48088410352032c043848f00ba023402f8c710bba018c3a187f914b20864038406380120c1442089010bfe01a44af89a100c60ab45bc8b8913c211540ef83f315c1023606d8008810f032c1a885bb003e08b4510802904560a8c1978c7080e325ac6ad8d3107e61152018c009017e00c40438bb710ce24044208070810f00240188bb710ce24044208073128e259c0078419011603ec36480d2806300240188bb710ce06a420c80558d920a4a018c009019600c420c8bb700aa219a02dc009047e17fc4af805b0abe018203cc0090cba0fac2f180ce80b7002470a899e8077002406585bb06b608b401d84a708120a1414e80ad012d01560048bb7108224042d6865d0bfe02fc1818c710bb617742f1802b091e017411f8cc302ba07941e4802312aa2b843a181df1766267a011c10f00d2039c09780230f6a078c0604023801217fc4af89a100c60ab43a2401d81da021a00dc009087608fc18185ad00d214545438119003a1df43c3877f12be1d3439c89670b2e255400d8d570aa50076004823f060616b428a843b004634fc22f805b00aa109400e8078804700241de86010cd900760fe821900460072010cd571a6217f41908df9004101d600480b300e9015e08e834f00ad021e1108b0880eb02340434073801216b43bf87b70fba202c004863d0bfe0ab46a3804705ca179c2ef82f50dde1a545d983ec80e300242d685ff06060764071863d12aa0acc57087430e961d24089805913421ef43c982ad127228f4172824680d71794638403b845a027401d80e90a11019e0f584108093002405980e30a4215fc3f587090f6e017c024897b011a043429f8a1b04ee10140084041801216bc2ff865d00d2230405d88cb0a32365c2a2849f18e61e644ca87c9102212e452680630f7a313c02040658012197466183a900c9013e0058e9480970d6c204403b81fa00ea00ec4db106618d431884ab0316159c00e84570a050056133854b06fd00260008009002a337413483510b6900f6494833710c9005600a8309001207d4000835117d6195c659824b009611742e686e8802b000401e8309001207d404c835d0cae16d4659804b00ce117400a822f086d00f60008309001200f40518136807b00f4211800900d2000418481f5119224a443283030bca02dc73a8a511136085c3fc88050ffe0d6c027806716ea256c3a68781084a10e42838955088e08d4629403d8012000415285b4807704840a0809700e50026004800b000100c6084814702f9008e285842a802f198c182852115d6029c21587eb0ff21edc011821901be1d6c0ed855b0da605ec0e6836d06d20b2c2f64013827a2352004c0010026022c18481f519ba00ec3648651196616dc12e828113760022009c30903ea000401d801310d6005c05186510ca632cc34980b10b6616dc125861f0b0617e442c85db015d005e000803b0026215c181886b0cba00f42ed801710a6026c064845708d2017c66a867f006100f6000803b002621ac42b8303078e085c73a83c70612000401d81f5015609ea01dc30903ea0d445f58cb30cae028c033824b0096031c23385cd002a00f401d841d1d0d004e000830903ea004c051865119661a4c2db824b04ba0a042c18585137617341078a2901420eea009c30903ea004c03582650612000400b81f508e610bc13d804e802f0c240fa869306b632cc00b865680d7004c18481f5078e09ec1e3819f0076085c184800103ea1a4c1ad83b11966195c0c584790496012c23385d31d0e0c0418d8e7500be233c62e892e80270c2400081f500ea115c23480ab00d600c4252867f009e004c2db406b80be19a400080ab00ea0c240fa806b119e22841e0807080d70e1402f80010156176c034894b01921fe44028825118222343ad89a10e9a07cc0d783ef0af100c606680ab061207d41a9806b04ba107c0188012819b10d4118804e81930c240fa894b05561fe2055c22d06b632cc0334075861207d41e3807504f5000e05582928003000400140ad815a0ada063c1f50502092c12d85d301b9030617d869480e301c4155805d0add02f61e0828c803f0d3406583d3003d02ee464800b10ad009e013848c80f3046408d403980f204e200fc3e5143600e40dc801e80e701cc0da837e816b035c4b5816c81630d741ad8852813b050400f4033811a00ca04ac3fd0f920f0a048c30b077e08ea043c0fd0b71021605c80fd081500be046802e8103072c16b407f8a7e004406885f9010901f608b836b191a10ec3e68803048a2a1c01a83c319c2355c34a402581960d440124065823a015e065840880a7028c065811d06ba104a01cc34d081100ce05c80d4805f02e406c402588260484220401f824201ca00cc0b301a9) (ReplayFast.packedGroup 5 0x841a8807500be030c011800b023a007a011c00f000a008405184cf06a201d402f8663060a026c004800f000a008405184cf06a201d402f80c310061ef440087930ffe1e0403483050cc61fe45f880b30bca16b4429881d113a10ec01a8a87012a104404080a88043003c00280a3099e006c005835d023a021402f80c3003f0bbc004889d11361464044401b80d20bbc00ac0090b5a214c40e888d112601f444e400f80120014051802500a6000c26782390012001405180cb004a014c00a801300be0e14007885d102a215c433801b009a219200dc009047e205442e80690036035c05a87eb0e86251c28e87a112be02941b7400f8012017400788251182232c69f87870efe1d344b38020801f00246ec89011082003a009c009000a028c009400f80d2003c3a1894d12b61ffc6168d5b1aae34c4237400f80120c0c01683210bfa003c6fc87f912b60bec048401580120014051802500a6133c2d6806910a620744468893113a10ec08b8c8d06d600d4670824503a61d2c047872d0105004e05c8033002a00ba007c3210bfa356c6ab8d3104321d12002c009000a003c0058013176e249448080ef0a362af403940138012004c011808b0d9203ec5db869b1b96389c0498b728027002400285e5019e3672002c009001e01a402a801f004e017c18286690046001457485210ff2200440185ff0eb6268400987930f7a06bc1568c7303e6076c420865f00f2351c2ee84548047106400440058012007c007805702720ea4065811d004e017c334830500de204c405876112ce0da44ff815b0a16001200fc00900aa1064007801f0016002403485ff15d21fe44d08dbb0a92197463988050e9a257c4ad817f004616b4014841710520ba417d85ec8053291c44d4023807e3b4c492401f8012015420c801f001e0d7409680650081007e007804f019604741ae800b0b7608b451d893f04fa2dd416d8d66801f00242d6801f0046003c4358cdd05de214a007c01f001e00a403d82ef007a337444d4029801216b40118bb7125e022c36480fb0d36372c713809319ba0bbc3934023801217fc32e806a803f003c02a801f10d6128c432401f8012015420c8009001e008c1a88bb70352032c00f892518d2023402f401f81960d442dd801f045a00a4380822b013a0a8c0258039056d008e02a8023125203ac01581d90a362df4648813f114201441ad822d050900ae00480eb00aa233c1818909109216b45db80690056228402e8c57047e2ed44e1821f0432044c08786cf0daa1c5c0b1895515ca1d0c4a681df036606da015c009019600ac01d85db017a017a011c0090b5a17fc034865d00f2)) (q (ReplayFast.packedGroup 4 0x7a001c003000a004c0078017001221ac497805d15ce0c7a001c009000a028c00a8beb0b5602cc009800f099e01a4450881d1126227404580030876004400c853f04ce17e43038007024e226c02f874d0016214c0ec80e300ee0074584821b0db21de400d877d0f6a147c21e401b80121e844af8d0a802b0054177801b0016004c00780050146007e0018037125209d4497401b8012005400980050146133c11c801785de000a00ac00f000a028c267889d111a0c0c3a08853001637bc44d4013801e00140518521002a0d440598013002e0bbc01b805f15d6200c3de855b0396104200bc0090026002c00a800f000a028c267889d113610ec07786071bf614fc32d80108027002400280a3002a2fac2d580b306a2003c29080170036219c177801300be2bac33187f900fe34ea00dc0050146005400784cf0091005e0078521000a028c267885303b236ac2ad85e50f6e004c4b38aeb00bd0056004800f000a028c2678069002a002c2d6801b05de00dc02f838515d6198c3fc87ff17e21e04023801680372274762889a802b003c00280a3099e01a400a801b0026017c1c28aeb0cc61fe44028bf10dca0c7c40a801680270d4c009400f803e0084177800e8043001405184cf1142022c07d869b1b96389c0498726803f003c00280a3099e) (q (ReplayFast.packedGroup 1 0x22c5188b491bee052400640098012001400a80b306a2028c0018067192a004400c854d08ce0a6c16e8411028a0d22003c00f0006002c00280a30026) (ReplayFast.packedGroup 0 0x400780050146004c00a83510166000c00380090c66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h24 h26 h28 h30 h36 h44 h48 h50 h56 h58 h64 h90 h100 h107 h114 h122 h123 h124
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z817 1),Z1636,(R u56 Z2813 56)⟩,⟨⟨Z291,Z3971,Z291,Z291⟩,Z1020,(R u101 Z1938 101),Z3158⟩,⟨⟨Z484,(R Z4087 u107 107),Z484,Z484⟩,Z1235,(R u101 Z2311 101),Z3424⟩,⟨(R Z675 u30 30),Z1495,(R (R u114 Z2588 114) u122 122),Z3654⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3901,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z881 26),(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3997,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1074 u69 69),(R u57 Z2070 57),Z3211⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u48 Z2345 48),Z3463⟩,⟨Z704,(R Z1548 u90 90),(R Z2641 u123 123),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3923 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z928,(R u36 Z1822 36),(R u57 Z3012 57)⟩,⟨⟨Z410,Z4036,Z410,Z410⟩,(R Z1128 u88 88),Z2144,(R Z3263 u123 123)⟩,⟨Z576,Z1388,(R u48 Z2383 48),Z3545⟩,⟨(R u71 Z745 71),Z1566,(R u37 Z2706 37),Z3764⟩⟩,⟨⟨⟨Z178,Z3949,Z178,Z178⟩,Z968,(R u101 Z1896 101),(R u57 Z3111 57)⟩,⟨⟨(R u26 Z450 26),Z4060,(R u26 Z450 26),(R u26 Z450 26)⟩,(R Z1177 u88 88),Z2188,Z3335⟩,⟨Z609,(R Z1441 u90 90),(R u57 Z2503 57),Z3596⟩,⟨(R u48 Z777 48),Z1588,Z2762,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),(R Z1653 u88 88),Z2832⟩,⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1025,Z1957,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z491 u90 90),Z4099,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1245 26) 57),Z2325,Z3433⟩,⟨Z680,Z1499,(R (R u114 Z2593 114) u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3907,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z897 114),(R u36 Z1725 36),(R u57 Z2927 57)⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4002,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R u24 Z1088 24),Z2086,(R Z3234 u64 64)⟩,⟨⟨(R Z541 u107 107),Z4138,(R Z541 u107 107),(R Z541 u107 107)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2361,Z3489⟩,⟨(R u7 Z713 7),Z1553,(R Z2646 u123 123),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z940,(R (R u36 Z1841 36) u40 40),(R u124 Z3095 124)⟩,⟨⟨(R u65 Z422 65),Z4041,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u24 (R u7 Z1139 7) 24),Z2150,(R u124 Z3303 124)⟩,⟨Z585,(R Z1392 u123 123),(R u48 Z2392 48),Z3568⟩,⟨(R u71 Z751 71),Z1572,(R u37 Z2719 37),Z3787⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3955,(R Z189 u100 100),(R Z189 u100 100)⟩,Z973,(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57)⟩,⟨⟨Z455,Z4066,Z455,Z455⟩,(R u56 (R u24 Z1189 24) 56),(R Z2195 u44 44),Z3353⟩,⟨Z626,(R Z1470 u30 30),(R u121 (R u114 Z2519 114) 121),Z3613⟩,⟨Z787,Z1592,(R u114 Z2784 114),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z853 65),(R Z1657 u88 88),(R Z2853 u120 120)⟩,⟨⟨(R u71 Z319 71),Z3984,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z3199⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,(R u57 Z1254 57),Z2335,Z3439⟩,⟨Z694,Z1534,Z2613,Z3677⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3913,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u114 Z909 114),Z1756,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1110,(R Z2112 u107 107),Z3245⟩,⟨⟨Z548,(R Z4146 u107 107),Z548,Z548⟩,(R Z1365 u28 28),Z2373,Z3505⟩,⟨(R u7 Z722 7),Z1557,(R u36 Z2657 36),Z3756⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z948,(R u37 Z1873 37),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z430 65),Z4049,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1148 7),Z2158,Z3321⟩,⟨Z594,(R u124 Z1427 124),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3574⟩,⟨(R u48 Z765 48),Z1579,(R u101 Z2736 101),Z3801⟩⟩,⟨⟨⟨Z267,Z3961,Z267,Z267⟩,Z999,(R u37 Z1912 37),(R u121 Z3136 121)⟩,⟨⟨(R u26 Z460 26),(R Z4071 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,(R u24 Z1196 24),(R u37 Z2278 37),Z3385⟩,⟨Z635,Z1474,(R u121 Z2532 121),Z3618⟩,⟨Z798,Z1598,(R u114 Z2797 114),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3897,Z35,Z35⟩,(R u26 Z866 26),(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1058,(R u101 (R u71 Z2000 71) 101),(R Z3206 u122 122)⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,(R u121 Z1279 121),(R u48 Z2341 48),Z3449⟩,⟨Z700,Z1541,Z2619,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R u65 Z70 65),(R u65 Z70 65)⟩,Z921,Z1765,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z392 1),Z4015,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1124 u88 88),(R (R Z2140 u44 44) u58 58),(R Z3258 u123 123)⟩,⟨(R (R Z569 u28 28) u44 44),Z1375,(R Z2378 u112 112),Z3515⟩,⟨(R u71 Z736 71),Z1562,(R u124 Z2682 124),Z3760⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3944,(R u36 Z159 36),(R u36 Z159 36)⟩,Z958,(R u101 Z1890 101),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z441,Z4054,Z441,Z441⟩,(R u71 Z1171 71),(R Z2167 u122 122),Z3327⟩,⟨Z598,Z1437,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3579⟩,⟨(R u48 Z771 48),Z1583,Z2748,Z3823⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,Z1012,(R u101 Z1933 101),(R u121 Z3143 121)⟩,⟨⟨Z473,Z4081,Z473,Z473⟩,(R u56 (R u24 Z1200 24) 56),Z2299,Z3401⟩,⟨Z652,Z1489,(R u114 Z2574 114),Z3641⟩,⟨(R Z809 u112 112),Z1606,Z2806,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z821 1),Z1642,(R u56 Z2815 56)⟩,⟨⟨Z293,(R Z3972 u107 107),Z293,Z293⟩,(R Z1021 u88 88),(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z487 u90 90),(R Z4088 u107 107),(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2313 101),Z3425⟩,⟨(R Z677 u30 30),Z1496,(R (R u114 Z2589 114) u122 122),Z3656⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3902,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z887 u50 50),(R u101 (R u65 Z1704 65) 101),(R u57 Z2924 57)⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,(R Z1075 u69 69),(R u57 Z2074 57),Z3225⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2346,Z3469⟩,⟨Z705,(R Z1549 u90 90),(R Z2642 u123 123),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3924 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z932,(R u36 Z1834 36),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z415 65),Z4037,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u24 (R u7 Z1132 7) 24),Z2145,(R u124 Z3291 124)⟩,⟨Z577,(R Z1389 u123 123),(R u48 Z2385 48),Z3563⟩,⟨(R u71 Z746 71),Z1568,(R u37 Z2710 37),Z3769⟩⟩,⟨⟨⟨Z179,Z3950,Z179,Z179⟩,Z969,(R u101 Z1898 101),(R u57 Z3112 57)⟩,⟨⟨(R u26 Z452 26),Z4063,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u24 Z1184 24),(R Z2191 u44 44),Z3337⟩,⟨(R Z620 u5 5),Z1447,(R u57 Z2506 57),Z3610⟩,⟨(R u48 Z778 48),Z1589,(R u56 Z2767 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z845 65),(R Z1654 u88 88),Z2843⟩,⟨⟨(R u7 Z314 7),Z3980,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1028,Z1958,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z492 u90 90),Z4100,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1248 57),Z2329,Z3434⟩,⟨Z682,Z1528,Z2594,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3908,(R u65 Z63 65),(R u65 Z63 65)⟩,Z902,(R u36 Z1727 36),(R u57 Z2928 57)⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4003,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,Z1107,(R u121 Z2096 121),(R Z3235 u64 64)⟩,⟨⟨(R Z545 u107 107),Z4139,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1341,Z2362,Z3491⟩,⟨(R u7 Z716 7),Z1554,Z2647,Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z944,(R (R u36 Z1842 36) u44 44),(R u124 Z3096 124)⟩,⟨⟨(R u65 Z424 65),(R Z4042 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),Z2152,(R (R Z3314 u112 112) u120 120)⟩,⟨Z587,(R Z1393 u123 123),Z2408,Z3569⟩,⟨Z758,Z1574,Z2722,Z3789⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3958,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u24 Z982 24),Z1905,(R u57 Z3123 57)⟩,⟨⟨(R u26 Z456 26),Z4068,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u56 (R u24 Z1191 24) 56),(R u124 Z2265 124),Z3372⟩,⟨Z628,(R Z1471 u30 30),(R u121 (R u114 Z2523 114) 121),Z3614⟩,⟨Z790,Z1594,(R u114 Z2786 114),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z856 65),(R Z1658 u88 88),(R Z2855 u120 120)⟩,⟨⟨(R u71 Z320 71),Z3985,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u101 (R u71 Z1988 71) 101),Z3200⟩,⟨⟨Z499,Z4115,Z499,Z499⟩,(R u121 Z1274 121),Z2336,Z3443⟩,⟨Z697,Z1535,Z2615,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3914,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z911 u90 90),(R u114 Z1757 114),(R u121 Z2941 121)⟩,⟨⟨(R Z386 u88 88),Z4008,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1112,Z2117,Z3246⟩,⟨⟨Z551,Z4160,Z551,Z551⟩,(R Z1366 u28 28),Z2374,Z3506⟩,⟨(R u7 Z723 7),Z1558,(R u56 (R u36 Z2666 36) 56),Z3757⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3940,(R u36 Z156 36),(R u36 Z156 36)⟩,Z950,(R u37 Z1875 37),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨(R u65 Z431 65),Z4050,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1149 7),Z2161,Z3322⟩,⟨Z595,Z1428,(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3575⟩,⟨(R u48 Z768 48),Z1580,(R u101 Z2740 101),Z3803⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3963,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1000,(R u37 Z1913 37),(R u121 Z3137 121)⟩,⟨⟨Z462,Z4074,Z462,Z462⟩,(R u56 (R u24 Z1197 24) 56),(R u37 Z2285 37),Z3386⟩,⟨Z644,Z1479,(R u114 Z2568 114),Z3619⟩,⟨Z801,Z1600,(R u114 Z2798 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z869 26),(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z330 71),Z3990,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,(R (R (R Z2058 u100 100) u112 112) u120 120),(R Z3207 u122 122)⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,(R u121 Z1280 121),(R u48 Z2342 48),Z3452⟩,⟨Z701,Z1542,Z2620,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R u36 Z1773 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u1 Z395 1),Z4016,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1125 u88 88),(R (R Z2141 u44 44) u58 58),(R Z3259 u123 123)⟩,⟨(R (R Z570 u28 28) u44 44),Z1378,(R Z2379 u112 112),Z3519⟩,⟨(R u71 Z739 71),Z1563,(R u124 (R u114 Z2688 114) 124),Z3761⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3945,(R u36 Z160 36),(R u36 Z160 36)⟩,Z961,(R u101 Z1891 101),Z3105⟩,⟨⟨(R u26 Z443 26),Z4055,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u71 Z1172 71),(R Z2168 u122 122),Z3328⟩,⟨Z599,(R u124 Z1438 124),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3589⟩,⟨(R u48 Z773 48),Z1584,Z2753,Z3826⟩⟩,⟨⟨⟨Z288,Z3967,Z288,Z288⟩,(R Z1017 u88 88),(R u101 Z1934 101),(R u121 Z3144 121)⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,(R u56 (R u24 Z1201 24) 56),(R u101 Z2304 101),Z3410⟩,⟨Z653,Z1490,(R u114 Z2579 114),Z3651⟩,⟨(R Z810 u112 112),(R u24 Z1614 24),(R u56 Z2807 56),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z830 1),Z1645,Z2817⟩,⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1022 u88 88),(R u101 Z1940 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z489 u90 90),Z4093,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2317 101),Z3427⟩,⟨(R Z678 u30 30),Z1497,(R (R u114 Z2591 114) u122 122),Z3658⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3905,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1712,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z336 7),Z4000,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1076,(R u57 Z2076 57),(R Z3232 u64 64)⟩,⟨⟨Z525,(R Z4132 u107 107),Z525,Z525⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2348,Z3472⟩,⟨(R u7 Z707 7),(R Z1551 u90 90),(R Z2644 u123 123),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z935,(R (R (R u36 Z1839 36) u40 40) u44 44),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z418 65),Z4039,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u24 (R u7 Z1135 7) 24),Z2147,Z3294⟩,⟨Z579,(R Z1390 u123 123),(R u48 Z2388 48),Z3564⟩,⟨(R u71 Z748 71),Z1569,(R u37 Z2712 37),Z3784⟩⟩,⟨⟨⟨Z181,Z3951,Z181,Z181⟩,Z970,(R u101 Z1899 101),(R u57 Z3116 57)⟩,⟨⟨Z453,Z4064,Z453,Z453⟩,(R u56 (R u24 Z1186 24) 56),(R Z2193 u44 44),Z3339⟩,⟨(R Z621 u5 5),(R Z1468 u30 30),(R Z2511 u50 50),Z3611⟩,⟨Z779,Z1590,(R u56 Z2768 56),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z849 65),Z1655,Z2847⟩,⟨⟨(R u7 Z315 7),Z3982,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),Z3186⟩,⟨⟨Z493,Z4101,Z493,Z493⟩,(R u57 Z1251 57),(R u48 Z2330 48),Z3436⟩,⟨Z685,Z1529,Z2610,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3909,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z903 114),(R Z1737 u50 50),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z361 71),Z4004,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,(R u121 Z2100 121),(R Z3236 u64 64)⟩,⟨⟨Z546,(R Z4142 u107 107),Z546,Z546⟩,(R Z1363 u28 28),Z2365,Z3495⟩,⟨(R u7 Z719 7),Z1555,(R u56 (R u36 Z2653 36) 56),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z945,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u124 Z3097 124)⟩,⟨⟨(R u65 Z427 65),Z4045,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1145 7),Z2154,Z3317⟩,⟨Z590,Z1425,(R (R Z2430 u107 107) u112 112),Z3570⟩,⟨(R u48 Z762 48),Z1577,(R u101 Z2729 101),Z3791⟩⟩,⟨⟨⟨Z261,Z3959,Z261,Z261⟩,(R Z994 u28 28),(R u37 Z1910 37),(R u57 Z3124 57)⟩,⟨⟨(R u26 Z457 26),Z4069,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u24 Z1193 24),(R (R (R Z2271 u100 100) u107 107) u112 112),Z3382⟩,⟨Z631,(R Z1472 u30 30),(R u121 Z2525 121),Z3615⟩,⟨Z795,Z1595,Z2788,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,Z859,(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z321 71),Z3986,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 (R u71 Z1997 71) 101),Z3204⟩,⟨⟨Z500,(R Z4116 u107 107),Z500,Z500⟩,(R u121 Z1276 121),Z2339,Z3445⟩,⟨Z698,Z1536,Z2616,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3917,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,(R u114 Z1758 114),(R u121 Z2942 121)⟩,⟨⟨Z387,(R Z4009 u107 107),Z387,Z387⟩,Z1121,Z2135,Z3251⟩,⟨⟨Z557,Z4161,Z557,Z557⟩,Z1368,Z2375,Z3508⟩,⟨(R u7 Z725 7),Z1559,(R u124 (R u114 Z2675 114) 124),Z3758⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3941,(R u36 Z157 36),(R u36 Z157 36)⟩,Z952,(R u37 (R Z1888 u5 5) 37),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z436,Z4051,Z436,Z436⟩,(R u71 Z1167 71),(R Z2164 u122 122),Z3323⟩,⟨Z596,(R u124 Z1429 124),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3577⟩,⟨Z769,Z1581,(R u101 Z2742 101),Z3805⟩⟩,⟨⟨⟨Z284,Z3964,Z284,Z284⟩,Z1004,(R u37 Z1914 37),(R u121 Z3138 121)⟩,⟨⟨Z467,Z4077,Z467,Z467⟩,(R u56 (R u24 Z1198 24) 56),(R u37 Z2291 37),Z3388⟩,⟨(R Z647 u69 69),Z1485,(R u114 Z2570 114),Z3620⟩,⟨(R Z806 u112 112),Z1603,Z2799,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z875 26),(R u101 (R u65 Z1692 65) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z331 71),(R Z3991 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,Z2064,(R Z3209 u122 122)⟩,⟨⟨Z514,Z4128,Z514,Z514⟩,(R Z1282 u90 90),(R u48 Z2343 48),Z3456⟩,⟨Z702,Z1546,Z2627,Z3713⟩⟩,⟨⟨⟨Z87,Z3921,Z87,Z87⟩,Z924,Z1791,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z396 1),Z4034,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1126 u88 88),(R Z2142 u58 58),(R Z3260 u123 123)⟩,⟨(R (R Z571 u28 28) u44 44),Z1381,(R Z2381 u112 112),Z3524⟩,⟨(R u71 Z740 71),Z1564,Z2700,Z3762⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3946,(R u36 Z161 36),(R u36 Z161 36)⟩,Z964,(R u101 Z1892 101),(R u57 Z3106 57)⟩,⟨⟨Z444,Z4056,Z444,Z444⟩,(R u71 Z1174 71),(R Z2169 u122 122),Z3331⟩,⟨Z602,(R u124 Z1439 124),Z2488,Z3591⟩,⟨(R u48 Z774 48),Z1585,(R u56 Z2755 56),Z3827⟩⟩,⟨⟨⟨Z289,Z3969,Z289,Z289⟩,(R Z1018 u88 88),(R u101 Z1936 101),(R u121 Z3149 121)⟩,⟨⟨Z479,Z4085,Z479,Z479⟩,(R u56 (R u24 Z1202 24) 56),(R u101 Z2307 101),Z3412⟩,⟨Z665,Z1493,(R u114 Z2580 114),Z3652⟩,⟨Z811,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2808 56),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),Z1648,Z2824⟩,⟨⟨(R u7 Z304 7),Z3978,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1023,(R u101 Z1941 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z490 u90 90),Z4094,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2320 101),Z3432⟩,⟨Z679,Z1498,(R (R u114 Z2592 114) u122 122),Z3660⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3906,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z894 114),(R u36 Z1723 36),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z339 7),Z4001,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u24 Z1077 24),(R u57 Z2080 57),(R Z3233 u64 64)⟩,⟨⟨Z531,Z4135,Z531,Z531⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2349,Z3488⟩,⟨(R u7 Z710 7),(R Z1552 u90 90),(R Z2645 u123 123),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z938,(R (R (R u36 Z1840 36) u40 40) u44 44),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z421 65),Z4040,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u24 (R u7 Z1137 7) 24),Z2148,(R u124 Z3297 124)⟩,⟨Z581,(R Z1391 u123 123),(R u48 Z2389 48),Z3566⟩,⟨(R u71 Z749 71),Z1571,(R u37 Z2716 37),Z3786⟩⟩,⟨⟨⟨Z184,(R Z3952 u107 107),Z184,Z184⟩,(R u24 Z971 24),(R u101 Z1901 101),(R u57 Z3117 57)⟩,⟨⟨(R u26 Z454 26),Z4065,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u24 Z1187 24),(R Z2194 u44 44),Z3341⟩,⟨(R Z625 u5 5),(R Z1469 u30 30),(R u121 (R u114 Z2516 114) 121),Z3612⟩,⟨Z785,Z1591,(R u56 Z2769 56),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z851 65),(R Z1656 u88 88),Z2850⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3983,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1041,(R u37 (R u7 Z1973 7) 37),Z3193⟩,⟨⟨Z496,Z4102,Z496,Z496⟩,(R u57 Z1253 57),(R u48 Z2332 48),Z3437⟩,⟨Z688,Z1530,Z2611,Z3675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3910,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z906 114),(R u114 Z1755 114),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z362 71),Z4006,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u121 Z2109 121),Z3239⟩,⟨⟨Z547,(R Z4145 u107 107),Z547,Z547⟩,(R Z1364 u28 28),Z2372,Z3501⟩,⟨(R u7 Z720 7),Z1556,(R u56 Z2654 56),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z947,(R (R (R u36 Z1844 36) u40 40) u44 44),(R u124 Z3098 124)⟩,⟨⟨(R u65 Z428 65),Z4048,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1146 7),Z2156,Z3319⟩,⟨Z593,Z1426,(R u48 Z2439 48),Z3572⟩,⟨Z764,Z1578,(R u101 Z2734 101),Z3792⟩⟩,⟨⟨⟨Z264,Z3960,Z264,Z264⟩,Z998,(R u37 Z1911 37),(R u121 Z3132 121)⟩,⟨⟨(R u26 Z459 26),Z4070,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u56 (R u24 Z1195 24) 56),Z2276,Z3384⟩,⟨Z632,Z1473,(R u121 Z2529 121),Z3616⟩,⟨Z796,Z1597,(R u114 Z2796 114),Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z864,(R u37 (R u1 Z1672 1) 37),(R u56 (R u24 Z2863 24) 56)⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1056,(R u101 (R u71 Z1999 71) 101),(R Z3205 u122 122)⟩,⟨⟨Z503,(R Z4117 u107 107),Z503,Z503⟩,(R u121 Z1277 121),(R u48 Z2340 48),Z3446⟩,⟨Z699,Z1540,Z2618,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,Z919,(R Z1760 u100 100),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z389 1),Z4012,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1123 u88 88),(R (R Z2138 u44 44) u58 58),Z3253⟩,⟨⟨(R Z567 u28 28),Z4167,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1369,(R Z2376 u112 112),Z3512⟩,⟨Z728,Z1560,(R u114 Z2677 114),Z3759⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z954,(R u101 Z1889 101),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,(R u71 Z1169 71),(R Z2166 u122 122),Z3325⟩,⟨Z597,(R u124 Z1430 124),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3578⟩,⟨Z770,Z1582,(R u101 Z2745 101),Z3820⟩⟩,⟨⟨⟨Z285,Z3965,Z285,Z285⟩,Z1006,(R Z1931 u40 40),(R u121 Z3142 121)⟩,⟨⟨Z470,Z4078,Z470,Z470⟩,(R u24 Z1199 24),(R u37 Z2294 37),Z3390⟩,⟨(R Z651 u69 69),Z1487,(R u114 Z2573 114),Z3635⟩,⟨(R Z807 u112 112),Z1604,(R Z2803 u120 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z878 26),(R u101 (R u65 Z1698 65) 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z332 71),Z3994,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R u57 Z2067 57),(R Z3210 u122 122)⟩,⟨⟨Z515,Z4129,Z515,Z515⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u48 Z2344 48),Z3458⟩,⟨Z703,(R Z1547 u90 90),Z2633,Z3715⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z926,(R (R Z1813 u100 100) u107 107),(R u57 Z3011 57)⟩,⟨⟨(R u1 Z398 1),Z4035,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1127,(R (R Z2143 u44 44) u58 58),(R Z3262 u123 123)⟩,⟨(R (R Z572 u28 28) u44 44),Z1384,Z2382,Z3525⟩,⟨(R u71 Z742 71),Z1565,(R u37 Z2703 37),Z3763⟩⟩,⟨⟨⟨Z162,Z3947,Z162,Z162⟩,Z966,(R u101 Z1895 101),(R u57 Z3110 57)⟩,⟨⟨(R u26 Z446 26),(R Z4057 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1175 71),Z2185,Z3333⟩,⟨Z605,(R u124 Z1440 124),(R u57 Z2499 57),Z3593⟩,⟨(R u48 Z776 48),Z1586,(R u56 Z2757 56),Z3828⟩⟩,⟨⟨⟨Z290,Z3970,Z290,Z290⟩,(R Z1019 u88 88),(R u101 Z1937 101),(R u121 Z3150 121)⟩,⟨⟨Z481,Z4086,Z481,Z481⟩,(R u24 Z1203 24),(R u101 Z2310 101),Z3415⟩,⟨(R Z673 u30 30),Z1494,(R u114 Z2583 114),Z3653⟩,⟨(R u1 Z814 1),Z1635,(R u56 Z2811 56),Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
