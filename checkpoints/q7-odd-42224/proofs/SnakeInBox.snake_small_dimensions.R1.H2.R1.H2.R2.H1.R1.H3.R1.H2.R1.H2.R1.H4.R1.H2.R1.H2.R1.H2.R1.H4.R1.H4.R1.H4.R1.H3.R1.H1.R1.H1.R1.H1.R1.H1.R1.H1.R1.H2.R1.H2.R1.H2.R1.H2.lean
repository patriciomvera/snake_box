import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653412798566) (lf 57349) (lf 57349)) (lf 10846928735012479320070) (lf 1695943) (lf 3211535)) (node (lf 253969) (lf 1450033) (lf 1008925627771322520) (lf 3244399)) (node (lf 118209782210711) (lf 9076653868811560468630) (lf 6778560549) (lf 10469531676)) (node (lf 53328528793625) (lf 11953940559313576148996) (lf 140203773485287) (lf 16107700288))) (node (node (lf 1597603) (lf 15637733513) (lf 5704933395) (lf 3211553)) (node (lf 5436219409) (lf 16174686353) (lf 6107602973) (lf 12214919222)) (node (lf 118757524684936) (lf 4362592287) (lf 495453140528185382) (lf 13087637548)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 2023603) (lf 15435874371))) (node (node (lf 1105927) (lf 128654404575394) (lf 14497259730) (lf 3350935)) (node (lf 5570207763) (lf 12282388643) (lf 105785658228184424664121374) (lf 14362402902)) (node (lf 103914654638235) (lf 140200686117039) (lf 15638257893) (lf 12080242740)) (node (lf 2886000675) (lf 128107668906181) (lf 2089087) (lf 14228774996))) (node (node (lf 10268778629) (lf 3154468903) (lf 9076798002144061571222) (lf 3195219)) (node (lf 83417800140907063963435012) (lf 30239992635415) (lf 7181475939) (lf 10201096216)) (node (lf 6375858207) (lf 12953460897) (lf 15772442795) (lf 117659958689846)) (node (lf 12148056227) (lf 1925325) (lf 3162371) (lf 126458065109076)))) (node (node (node (lf 155655) (lf 15503515811) (lf 53331750363153) (lf 3326223)) (node (lf 1302673) (lf 11879702701) (lf 745499) (lf 3252619)) (node (lf 18143619768329) (lf 3355787290) (lf 127558718603460) (lf 13892812828)) (node (lf 35736342732817) (lf 125908377215173) (lf 9372022478413690945710) (lf 647235))) (node (node (lf 2483101701) (lf 96768164659336) (lf 14430150867) (lf 3227941)) (node (lf 14026940557) (lf 3691421747) (lf 794653) (lf 1597447)) (node (lf 1946378259) (lf 69823350956087) (lf 9076870068535266394278) (lf 116559775957036)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 1859795) (lf 17046683715))) (node (node (lf 581639) (lf 3020251173) (lf 1761367) (lf 3211591)) (node (lf 5570256915) (lf 3557179428) (lf 140202833862871) (lf 15301927012)) (node (lf 846764701413228684) (lf 1144019871287591070) (lf 132506789388489) (lf 123157382692916)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 8523595838) (lf 15034081376))) (node (node (lf 110511187435657) (lf 7449600047) (lf 123709622509781) (lf 3244381)) (node (lf 30238247673875) (lf 34088551759894) (lf 7181459491) (lf 13892780056)) (node (lf 12819112095) (lf 581699) (lf 876589) (lf 16107618358)) (node (lf 12148121765) (lf 1925315) (lf 3252619) (lf 125358687682646)))) (node (node (node (lf 1106053) (lf 100617059360931) (lf 132506252353737) (lf 3211543)) (node (lf 1433759) (lf 12953460909) (lf 14967070875) (lf 10201653272)) (node (lf 17593863946248) (lf 106115557073053) (lf 127558718357668) (lf 125354795368476)) (node (lf 53328528744465) (lf 125908377182341) (lf 1085498367650955440) (lf 14227767363))) (node (node (lf 4630814725) (lf 127555161342088) (lf 14430134419) (lf 3326247)) (node (lf 11879587985) (lf 450611) (lf 53332690034775) (lf 13422878792)) (node (lf 87421711769747) (lf 8523341879) (lf 9076870067985174806694) (lf 126455380754476)) (node (lf 123705863905425) (lf 468418346611163204) (lf 17114783975) (lf 116561655005256))) (node (node (lf 1630343) (lf 846773498580123812) (lf 51682885648454) (lf 3162443)) (node (lf 29139004465171) (lf 3557064724) (lf 9371954918371161129118) (lf 1966215)) (node (lf 2214846491) (lf 4362584112) (lf 1080992019110461640) (lf 139650057355316)) (node (lf 1351717) (lf 8560262142083443753096) (lf 9408965512754617893054) (lf 15436734566))) (node (node (lf 86321394720901) (lf 16040468655) (lf 119311441666201) (lf 3244383)) (node (lf 84022336846697872777953286) (lf 135802505322663) (lf 15369789603) (lf 125354526933016)) (node (lf 14966579355) (lf 1630403) (lf 69826438324327) (lf 109964048269376)) (node (lf 15369412773) (lf 14027432077) (lf 3326211) (lf 125359358771296)))) (node (node (node (lf 1204359) (lf 11879637157) (lf 8265082710607389065360) (lf 3244315)) (node (lf 3288473609) (lf 132504104607917) (lf 6510305365) (lf 11543830572)) (node (lf 119307280507017) (lf 103915929829532) (lf 61029808136231) (lf 98967589650476)) (node (lf 88521357631641) (lf 8412670172895966150788) (lf 6577340466) (lf 15033172035))) (node (node (lf 11074117765) (lf 10994736874783114616866) (lf 5704818709) (lf 3244337)) (node (lf 1204243) (lf 417811) (lf 69825498701855) (lf 1695879)) (node (lf 119857371898002) (lf 69823216672799) (lf 7047274569) (lf 105565196386356)) (node (lf 1335331) (lf 119310502125765) (lf 16577781943) (lf 126457259802696))) (node (node (lf 9739988966106397196292) (lf 3288719403) (lf 122610110881943) (lf 3293515)) (node (lf 46732801155093) (lf 103366241173668) (lf 15101272273) (lf 94568200896536)) (node (lf 2080595991) (lf 12953575613) (lf 876587) (lf 109963377180726)) (node (lf 55528894341157) (lf 1486246157188972610) (lf 16175079617) (lf 17047347326))) (node (node (lf 95118293049477) (lf 12819226791) (lf 123709622395033) (lf 3309923)) (node (lf 100615985504407) (lf 1107989974220161190) (lf 8634112179769926238370) (lf 94568469331996)) (node (lf 8191210140627843104918) (lf 55531042054213) (lf 132507192090855) (lf 117660629778496)) (node (lf 125906229436549) (lf 647239) (lf 3227913) (lf 126459138850916))))) (node (node (node (node (node (lf 155653) (lf 17047617662) (lf 155653) (lf 155653)) (lf 10847144907794593103878) (lf 1827023) (lf 3244303)) (node (lf 647185) (lf 35737416622125) (lf 1794139) (lf 3285391)) (node (lf 7895918115861830975622) (lf 4161159210) (lf 468429893160960036) (lf 13087506460)) (node (lf 53330676293663) (lf 11953940565910645915652) (lf 140203773452463) (lf 139650862661696))) (node (node (lf 873787397950718084) (lf 11879620745) (lf 6107619411) (lf 3244321)) (node (lf 9731940489) (lf 132504104607889) (lf 745501) (lf 12885426183)) (node (lf 972865490711134344) (lf 8523358271) (lf 495452590436827174) (lf 109962706092076)) (node (lf 88521223381137) (lf 127008023060679) (lf 2056419) (lf 15436636262))) (node (node (lf 73735) (lf 128654538793122) (lf 118761551708356) (lf 3178821)) (node (lf 1812127763) (lf 12282388627) (lf 105785658223678075989245982) (lf 15033171975)) (node (lf 103914386186381) (lf 140200686117023) (lf 132506789404873) (lf 13893009460)) (node (lf 11208532131) (lf 119310502109321) (lf 69826438225983) (lf 14362001487))) (node (node (lf 110511187370117) (lf 7449468971) (lf 9076770979996205891734) (lf 3227987)) (node (lf 83418980732527781374738436) (lf 34088551858214) (lf 6778806307) (lf 13087473688)) (node (lf 3468267126628559306774) (lf 869299194305052832) (lf 1126030764498763946) (lf 123157516910646)) (node (lf 15369281699) (lf 1794255) (lf 3187075) (lf 16107864148)))) (node (node (node (lf 286739) (lf 12282355879) (lf 1513262256791076880) (lf 3178773)) (node (lf 1433745) (lf 12953460911) (lf 6376087579) (lf 3187075)) (node (lf 18143619751945) (lf 34088216248346) (lf 127558718603428) (lf 116558702215196)) (node (lf 53328528777233) (lf 117111478853765) (lf 16175194289) (lf 1695811))) (node (node (lf 4630585349) (lf 127555161342116) (lf 14698586323) (lf 3211559)) (node (lf 10805715081) (lf 434227) (lf 696349) (lf 1105987)) (node (lf 6107144219) (lf 69823350956079) (lf 8781695141208057757862) (lf 117659287601196)) (node (lf 123705863938193) (lf 1646665) (lf 1859763) (lf 17047249022))) (node (node (lf 1122439) (lf 3288703013) (lf 52232641470535) (lf 3227975)) (node (lf 10403111059) (lf 3557179412) (lf 123710025162911) (lf 15435874311)) (node (lf 103364630364300) (lf 1144019320927797406) (lf 16175145189) (lf 125356405981236)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 69826371108926) (lf 15301640271))) (node (node (lf 13490069641) (lf 11879702699) (lf 119311441764553) (lf 3277149)) (node (lf 30238650343447) (lf 105015642841239) (lf 106993846205060452603936802) (lf 116558433779736)) (node (lf 14966595743) (lf 680003) (lf 827437) (lf 139650191573046)) (node (lf 11611185285) (lf 1925339) (lf 3260675) (lf 126458199326806)))) (node (node (node (lf 1204357) (lf 127005875298467) (lf 123709085524113) (lf 3227927)) (node (lf 927837191354318982) (lf 11879686289) (lf 14698569883) (lf 10469212167)) (node (lf 17593863929864) (lf 103915996946589) (lf 1892455) (lf 126454307012636)) (node (lf 53330676293657) (lf 7822338331541218279556) (lf 811091) (lf 14228676692))) (node (node (lf 9463472261) (lf 127555161325704) (lf 8043744303020015894674) (lf 3260715)) (node (lf 14027071633) (lf 3691405347) (lf 69825498701915) (lf 647175)) (node (lf 120407060603027) (lf 8523341871) (lf 1908841) (lf 16107536428)) (node (lf 123708011454617) (lf 468414498119122952) (lf 17114783959) (lf 117661166649416))) (node (node (lf 1122313) (lf 792728653582860428) (lf 51682885648406) (lf 3195211)) (node (lf 46732801122323) (lf 103366241173668) (lf 1843297) (lf 17046683655)) (node (lf 2214846487) (lf 4362584096) (lf 1925227) (lf 105565330604086)) (node (lf 29140078338083) (lf 876623) (lf 17114734817) (lf 1966159))) (node (node (lf 95117487743109) (lf 11745452199) (lf 123709622493385) (lf 3277151)) (node (lf 84023517546408279781031942) (lf 135802505322647) (lf 15772475619) (lf 126454038577176)) (node (lf 12819095703) (lf 1728707) (lf 69826438291503) (lf 12885549120)) (node (lf 15369281669) (lf 13758931085) (lf 3350935) (lf 126458870415456)))) (node (node (node (lf 1335431) (lf 11208532105) (lf 8855446076609906966672) (lf 3277083)) (node (lf 5435957257) (lf 132503030833297) (lf 794715) (lf 12080021511)) (node (lf 87971199107208) (lf 1564735) (lf 495453140528414790) (lf 100067101294636)) (node (lf 106113677910173) (lf 1630279) (lf 2056439) (lf 15033983072))) (node (node (lf 13221601413) (lf 96218878664867) (lf 46734747664404) (lf 3260721)) (node (lf 1543675923) (lf 12282405043) (lf 69825364451415) (lf 14227767303)) (node (lf 1286173) (lf 106115691372719) (lf 7047258185) (lf 12080144436)) (node (lf 2617548835) (lf 114912455614601) (lf 16577650871) (lf 16107765832))) (node (node (lf 9740205138888510980100) (lf 3288719399) (lf 122609976533143) (lf 3342667)) (node (lf 29139004465157) (lf 12617949348) (lf 1013431976446263456) (lf 98966247473176)) (node (lf 6375596059) (lf 12953575601) (lf 7449960547) (lf 12214460470)) (node (lf 55528894275589) (lf 1695949) (lf 17047617760) (lf 117661971955796))) (node (node (lf 112711552966797) (lf 16040452263) (lf 1008925627905638600) (lf 3244397)) (node (lf 118209782161559) (lf 1107989974220161174) (lf 1876069) (lf 98966515908636)) (node (lf 1318945) (lf 55530236715013) (lf 140203907735787) (lf 123158187999296)) (node (lf 1368103) (lf 778319) (lf 3293449) (lf 16107995236))))) (node (node (node (node (lf 286725) (lf 11745419427) (lf 1958095) (lf 3260687)) (node (lf 9961593105864873607174) (lf 35737416605713) (lf 778331) (lf 3309935)) (node (lf 1253401) (lf 4161159194) (lf 125909316706469) (lf 109961632350236)) (node (lf 35736342732825) (lf 117111747322053) (lf 8855513644349823500462) (lf 13422362691))) (node (node (lf 1089541) (lf 15637815461) (lf 5839151123) (lf 3277089)) (node (lf 10805715085) (lf 8855301943827497320592) (lf 794709) (lf 12886007872)) (node (lf 118757994471560) (lf 35738356211759) (lf 131407143297191) (lf 11543371820)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 2056403) (lf 1966147))) (node (node (lf 188423) (lf 1417261) (lf 14295908548) (lf 3227973)) (node (lf 3422740499) (lf 1482805) (lf 123710025195735) (lf 15033491552)) (node (lf 87971467575436) (lf 140200551833775) (lf 16175145191) (lf 116560312827956)) (node (lf 11476967587) (lf 128107668971721) (lf 8523726942) (lf 14362992726))) (node (node (lf 13490004101) (lf 4228243495) (lf 9076798002144061472918) (lf 3277139)) (node (lf 83418980840616371454885892) (lf 34088551858198) (lf 7181492323) (lf 109961363914776)) (node (lf 10805829787) (lf 1597507) (lf 876645) (lf 125356540198966)) (node (lf 99517413499043) (lf 1925327) (lf 3195139) (lf 139652204838996)))) (node (node (node (lf 548899) (lf 15503581351) (lf 123709085556937) (lf 3227925)) (node (lf 1302663) (lf 16174686383) (lf 14967070931) (lf 3219847)) (node (lf 17593863946260) (lf 106115557138605) (lf 1044961022799544484) (lf 117658213859356)) (node (lf 53330676293661) (lf 125907571875973) (lf 16175145169) (lf 1597519))) (node (node (lf 2483200005) (lf 1044931881714614408) (lf 14295916691) (lf 3227943)) (node (lf 11879456905) (lf 3557187619) (lf 1567305452923551772) (lf 1597575)) (node (lf 6107127827) (lf 69823350956063) (lf 9076843046387410583718) (lf 123156845821996)) (node (lf 123708011454621) (lf 40136939708425) (lf 1728691) (lf 13422420040))) (node (node (lf 1237127) (lf 103915460059301) (lf 52232641470487) (lf 3293511)) (node (lf 945853788618670227) (lf 29140413874196) (lf 140202699612375) (lf 15436144742)) (node (lf 103364831715468) (lf 1581121) (lf 15638241481) (lf 126455917625396)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 17114718399) (lf 15302516836))) (node (node (lf 13490135177) (lf 11879702695) (lf 119311441764505) (lf 3342685)) (node (lf 47830836387863) (lf 100617327796375) (lf 15504023779) (lf 117657945423896)) (node (lf 10671579287) (lf 811075) (lf 200118230614060) (lf 12885450816)) (node (lf 15369347237) (lf 1053962173398220994) (lf 3285391) (lf 16107880534)))) (node (node (node (lf 1335429) (lf 127005875364007) (lf 132505178546321) (lf 3326231)) (node (lf 1187857) (lf 16174686381) (lf 16846119067) (lf 10470088732)) (node (lf 88520954929289) (lf 105565801316524) (lf 57731273252903) (lf 16107405340)) (node (lf 53330676293649) (lf 8412634141899923931268) (lf 811059) (lf 14362001475))) (node (node (lf 11074084997) (lf 1400875) (lf 1744981) (lf 3309867)) (node (lf 14027202705) (lf 3691405331) (lf 69825498701911) (lf 1695751)) (node (lf 120407194820755) (lf 8523341855) (lf 7047274597) (lf 139649520484396)) (node (lf 8265006124671624773776) (lf 468418346611163144) (lf 17114783927) (lf 123158724870216))) (node (node (lf 40133852209157) (lf 846773498580074636) (lf 47834259308566) (lf 3244363)) (node (lf 29139004497941) (lf 12617949362) (lf 6510338081) (lf 17046757502)) (node (lf 4228128799) (lf 35738289045536) (lf 909419) (lf 12214362166)) (node (lf 55528894275619) (lf 876611) (lf 17114734785) (lf 1966287))) (node (node (lf 95118293082253) (lf 12819226795) (lf 123709622493337) (lf 3318163)) (node (lf 100615582834835) (lf 135801968320663) (lf 15504007331) (lf 16107372568)) (node (lf 14966579351) (lf 1859779) (lf 13503516619794991923246) (lf 13893107776)) (node (lf 99517413499013) (lf 1695823) (lf 3178761) (lf 16107962464)))) (node (node (node (lf 1335443) (lf 15637733541) (lf 1728595) (lf 3326235)) (node (lf 3288604689) (lf 12953460881) (lf 6510305309) (lf 12080701492)) (node (lf 972865490711134344) (lf 4362592311) (lf 495453140528414758) (lf 105564659515436)) (node (lf 123705863954589) (lf 56630687899719) (lf 2023651) (lf 15301640259))) (node (node (lf 13221798021) (lf 129204227498147) (lf 119311307530437) (lf 3309873)) (node (lf 1812111379) (lf 12148170915) (lf 69825364418591) (lf 14228185172)) (node (lf 18143888236565) (lf 106115691372703) (lf 132506789404901) (lf 13087703092)) (node (lf 2885984291) (lf 128107668906183) (lf 17114816747) (lf 139651399532616))) (node (node (lf 84122371432581) (lf 4228259887) (lf 9076798002144061571270) (lf 3342673)) (node (lf 46732801187861) (lf 1499191) (lf 1859683) (lf 100065759117336)) (node (lf 4228112407) (lf 12953575585) (lf 7449960491) (lf 13893025846)) (node (lf 10773348923200854310916) (lf 1679555) (lf 17047486656) (lf 123159530176596))) (node (node (lf 918820095555379332) (lf 16040583343) (lf 1008925627905638552) (lf 3309933)) (node (lf 100615985488019) (lf 1107986125593821334) (lf 6778806309) (lf 100066027552796)) (node (lf 35736342749213) (lf 55531042021381) (lf 140203907735783) (lf 125357211287616)) (node (lf 56628540137507) (lf 909391) (lf 3326217) (lf 139653278580836))))) (node (node (node (node (lf 548869) (lf 12282290339) (lf 1712209) (lf 3293455)) (node (lf 1187975) (lf 1369121227842879504) (lf 745555) (lf 3342703)) (node (lf 18143619768341) (lf 4161093658) (lf 128108474179749) (lf 10469629980)) (node (lf 53328528777241) (lf 125907840344261) (lf 9372026984762365821102) (lf 13423370312))) (node (node (lf 1409359877) (lf 15637717129) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 11879456909) (lf 1466419) (lf 6510256157) (lf 548871)) (node (lf 1269787) (lf 35738356211743) (lf 9076870068535266394310) (lf 13892943916)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 2056371) (lf 1966275))) (node (node (lf 319495) (lf 3288703019) (lf 14497259716) (lf 3342661)) (node (lf 5570224147) (lf 29140480991253) (lf 140202833862875) (lf 15301640199)) (node (lf 103364831715482) (lf 140200551833759) (lf 15638257865) (lf 117659824472116)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 8523726910) (lf 15033172047))) (node (node (lf 10268844169) (lf 7449468967) (lf 9076798001593970114710) (lf 3178845)) (node (lf 1237015) (lf 30239925518358) (lf 6913024035) (lf 10201194520)) (node (lf 10805829783) (lf 565315) (lf 7181475885) (lf 126456051843126)) (node (lf 125906229436579) (lf 1794243) (lf 3227907) (lf 123159664394326)))) (node (node (node (lf 9518817198302440767492) (lf 15503646887) (lf 132506252353741) (lf 3277077)) (node (lf 1433735) (lf 132504104607919) (lf 16846151899) (lf 10200743943)) (node (lf 13745371906056) (lf 106115557138589) (lf 125909249589412) (lf 123155772080156)) (node (lf 35736342700049) (lf 125908377247941) (lf 16175145137) (lf 1695939))) (node (node (lf 4630683653) (lf 127554490237064) (lf 14698602707) (lf 3309863)) (node (lf 14026940553) (lf 3557187603) (lf 1826911) (lf 13422362631)) (node (lf 10404368998033204142098) (lf 4228309023) (lf 9076870068535266164902) (lf 125355869110316)) (node (lf 106113677861009) (lf 44535120437257) (lf 1126035161941164210) (lf 13893173320))) (node (node (lf 1368199) (lf 95119232770189) (lf 52232641372183) (lf 3342663)) (node (lf 29138736029715) (lf 29140413874196) (lf 8265145767599913156766) (lf 1966087)) (node (lf 1302559) (lf 35738356162593) (lf 16175145161) (lf 16107601972)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 17114587327) (lf 15435874383))) (node (node (lf 7379382255801213173892) (lf 12819243183) (lf 123709622509721) (lf 3211615)) (node (lf 47832447000599) (lf 105015642742935) (lf 15772459235) (lf 123155503644696)) (node (lf 12819095707) (lf 1614019) (lf 1957999) (lf 13087801408)) (node (lf 12148056197) (lf 14027432133) (lf 3293443) (lf 139652339056726)))) (node (node (node (lf 1597573) (lf 8486322024707295297670) (lf 132506252353681) (lf 3195163)) (node (lf 2214731785) (lf 106114751766673) (lf 1126021967331868826) (lf 11543085063)) (node (lf 119307817394327) (lf 105565801250972) (lf 61029808365607) (lf 139648446742556)) (node (lf 87046200935750735069642768) (lf 8412670170696942895236) (lf 679987) (lf 14362894422))) (node (node (lf 13221568645) (lf 3020251171) (lf 5704933397) (lf 3178801)) (node (lf 7674638256168252833928) (lf 417827) (lf 53332690001951) (lf 1105999)) (node (lf 119857371906203) (lf 69823216672815) (lf 57731273498697) (lf 100067638165556)) (node (lf 8265006124671624741008) (lf 468418346611146760) (lf 16577781975) (lf 125357748158536))) (node (node (lf 40133852274697) (lf 1433647) (lf 51682885550102) (lf 3260747)) (node (lf 29138736029701) (lf 12148162724) (lf 53332622835744) (lf 85772107743256)) (node (lf 6375612447) (lf 4362469408) (lf 876643) (lf 13087719478)) (node (lf 29140078338053) (lf 876635) (lf 17114603713) (lf 17046683727))) (node (node (lf 112711552868493) (lf 16040452267) (lf 119311307448473) (lf 3342687)) (node (lf 118207768879251) (lf 855784546461073558) (lf 15772442787) (lf 139648178307096)) (node (lf 14966841503) (lf 1613893) (lf 13503584176538449985582) (lf 116561118134336)) (node (lf 125906229502117) (lf 663631) (lf 3211529) (lf 139653010145376)))) (node (node (node (lf 1597587) (lf 11879637129) (lf 5839167571) (lf 3178785)) (node (lf 5436088337) (lf 16174817457) (lf 745557) (lf 12214255623)) (node (lf 118757994471574) (lf 4362592303) (lf 468430992672604198) (lf 11543273516)) (node (lf 106113677910169) (lf 98530627489893313900199942) (lf 2023635) (lf 15302418532))) (node (node (lf 882795696314450053) (lf 128654538801323) (lf 118761551708356) (lf 3326257)) (node (lf 3422724115) (lf 12148170899) (lf 105784551419033653416149022) (lf 14362001415)) (node (lf 2214830101) (lf 140200686117047) (lf 128108608659657) (lf 109963242962996)) (node (lf 6644080675) (lf 119311039013061) (lf 17114816731) (lf 14227767375))) (node (node (lf 9731907717) (lf 7449485359) (lf 8191327264458147414166) (lf 3162451)) (node (lf 46732801122309) (lf 34638307680295) (lf 6913040483) (lf 105563317338136)) (node (lf 6375596055) (lf 12953559217) (lf 16846282987) (lf 116560447045686)) (node (lf 11611185315) (lf 1794253) (lf 16107962560) (lf 125358553464916))) (node (node (lf 918828891648401540) (lf 8781505959783715651750) (lf 1008925627905540248) (lf 3211631)) (node (lf 118209782145171) (lf 1107989974220062870) (lf 7047258149) (lf 105563585773596)) (node (lf 35736342749209) (lf 11953868501719538221060) (lf 132507192058031) (lf 126456722931776)) (node (lf 56628540203047) (lf 1712335) (lf 3162383) (lf 16108011622))))))
set_option maxRecDepth 524288 in
private def p2480439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb4275457787fa15da1c0c367070115d61fe857489870fec26144bf87f612fa260c3fb09810e0e1b3838286ff0d9c1bf405b8086016a02cc04300b10e8602483a0873f01241cf440b87ee102a079c04501e50e4e1b7839280df012c037441987fe106220dc3ff0835040e0268102906309cc4184585880a161210bc04f042d134620184d088670dcc219439586de0e521cbc36f072d161e202858689f30dd427c44cf8806133a1d4c37107510e961b883a48b1310142c443a786e20e9a465c403119520d64c484ab0d261c0438388348a4f16dc1d185268c0b181404248cf801e233c308499d89da142a2f2c5e5001d266e25287629333017c114498993120c441b1898906360c440a38997824e2656155830490f702c443d499389e2073a4c8c6df131f0364412498d81fe0bea4c5c0310bc3003c0ee85e10d16189a4c4c7730eda1a8c41ac49f05560b2c06f80d3086e20d2292c525060120d61558599059206fc2ab88108ca701a441a45e7825e003c2f386188c770f642ba86530d1a19fa312c63b0d0618924c3c061024526162dd810105f5260e07d845e9303019c08d497f897a12ec429461f8c3e02124bec54b045525ee2d084668c3f17fc345861e92f3074440a446583da14421a5c08b01120d2a22fc45f0b3e11924bbc0e7023d18163418604906b105441a497583d608ca1ccc36f073125ce02983ce91530bec17c80f9115125c607a811a92df082c17c496d863615bc2e3496b80da04924b4c33d0676024a43ac29d10e9259e1a283470125259607d812292c7107c1ce845492c3019c05b495f8a962576277850a92b70134025811a92b3107c22a49578ad61fea4aac4ed1291254e150895180d608c2258c423096211424a7c68b0bc2003a322c6890c89253603682309297039c22a45f98d1217e24a4c5b10afa149a4a3c46308ca10bc2684945888a111c214847e8cb7196c1ec494382f6241a49dc2b112752506154893f81b20b2a49ec2a905cd24ee18e89209273167c21f493781aa0b2a49ac409076905a617e82fb04f205a2499c56b0e6924c617b821b05ad24be15d82d6925b0b5c2d6844292570c3c16d492981b2044a493c3790875249627284e71021248e18982d2924303bc172491f873a147a428c20710a118063008084923b0ddc1d9491b81aa20920b8c1710271246607d8120922f06341ab49158a9e200a489c1f705b1244629e850a921f152c40146558caa0f62486c18506a5242e07d8462921303640c9810c91e3032c4784907863a0d4a482c31b05f1240e0f6850a9203076440b48ff81fe0bf247ec0d9087523ee06e882491f303ec17d48f782f60d5a47ac115045123ce10382f88caf19ac2f6c3d90bda195a0e5c2730396090a478c16d027123be1c6850c91db07cc28548eb85760bf2474c0fb05f9239e2a0822a91cb011402382e691c70364168460b801e038c2f0868b0c1523861c7843e91bf13b41c4853f0a1923760f983910a19236e2bc84f30a4d236607c809291af05ec1a948d5851a024a469c4ef0a112346031838b079919462be820f0a510a3e151828f0125178e2f1865107b1233e34685e4919b0ea42a383a4919705c424884d09193107c22948c78766026c1d848c581b2230e1658597087523060d281a70ef522fe19882e4917b0e2428448bb8b760bea45cc4f10a1522de32983d8916b0aec16a48b38b6a0bea458c429088122be25a85c8915b16a422043438a9e22aa1a0c3410686024a455c231038608ca454c20b0125229e01382d0914b0a540f682329147078c11741e583ca0b62450c09906ad227e0f4889d852a08ca44dc5b5068e0bea44cc20f045d225e1d185b708c5225621684428a4b14942e848938b3a142a448c3890a190816102822c911f081c16082fc911b219c119488b840e08a2444c4df0a6a140a443c023110b0dbc1b883cc91070aec1694881841621e643c833b10ff168417f487d840e0b0417b487b84de05a60b4809290f30cec17b48778516082c11848758516024a439c1e105a521c615e82d290df10ac220486d879e0f341f7839890d7184430bc68d0c2d21a62a7874e90cf219c14882950f01219e38e829f0e65219626f850290c707a439747938f26008a430c3890a12217e2d4843e90bb1af43e0809290b710b4066480d8f0e1ac4406463383e20b6a30dc61b0d0618ca423c8470f6d216623b812090af15340f8822e8a2f145c2e3485586621722429c08507b21804346865290a30be417e81730205213e1bb8442909b0ca41a8484b8852118a424c2bf05a9211e2a587ba908b13b42a08528908706141ab48418852117241fc42d088120f60fd822a9077021402d85ff0d1617d2304c07504a917ce04285f30c1120e639183110e0920de0e882c8906b01d405b483383b20b22418c1cb042d20be14a822a905b0a7c115482b8606091c1a8482983ee142a413c2a100ce08c2412c2ab0595208e0c98352904307c416b481f863a20760c683529037003c04285e50d1a18022f4c00f0bcf17a42f3481981ba0b2a40bc2ab0591205615482c890270aa416542cd85520b32408c00f07b2179c34486548be3003c2f985f0901f02740d5c085050e17fc3458636833b06ac0ce8092901b07840f7802290171514107823087d30fa4011480981de1152403c389087d20163fd85350ffd) (q (ReplayFast.packedGroup 6 0x1baa466c2c311fd21fe27681f303c60dc429647098e12233217bc87f05ed10be2df85b3085d21c60f3887089c70aa441944e189c2138a17fc29d051625a404980f905fd216607a8858950b03ec2dd846d1095291e16882c901a2036c15685e90946291a46cc5b911b12a0e4a7864306fd2a0607c812282cf04940b3812094ff18b42f74a7d84be096c28e4a7b841e16e417c4a7986f2230a53bc06d046529d606882ca94e70b242ca850294e307542f44a6f83b20a1a534c1a914d129b62bc84f30a4d29ae2bc84f30a5129a60cd8092920713b448149558a7a2552533c5690936294204dc09b012e135a532c9f508a124de154893694c701ac1e5463783760b22193c325064e17cc2ff86370936196c2b4828694c319540dd85e894bf064c1ab4a5d83aa0b2252dc39d08ad130633784c094b3165c22a4a5786260b6a52ac1a5023d294e24d865494a30d441ab8a17064a06544294a4f82f6046a526c2d10592292e06b8792949318042f785e50f26033c1654a478aca1952522c2bb1401290e195832d10a529061bb8444947f0e242884037806e00f41174a3d83d601e412a4a3b83f6148251cc0bb01e128de30980f0946b12bc4204883861a220a4a3c45f08c6251c2d68177130928ce20f845094630dec3c94a2f885210fa516c5930a3528ae27985ae94530e2c2214a27873a146a512c3810be2191a511c1d905a1214615e8850944307bc1f44a1985ae24b415f82bd1431287e276852c8f37039c257879a943b16b42204a1b88ee110a50cc39106dd285e1938a1583060d4a509c17b0249235615088d494230e7c3258654941f06ec28e48d992d20be417d821511b1283621184251021282e16082c306dd28261c4885f0a19281e2648840940b0ca42e44a03896a1712500c30f05a927fe18280c313fb0c0c1828559025e187432d49fb8df60c4438c49f983f219d22adc55b0b3127b619888ae8c131f1c4f64297852e1822210c42108750546190815106a50ae615c84210b3105460a8830493ef097c31d49d7856203ac4eb49f58b26147a271c65509c617a24f9c5b909ea084c294430b85620c2a4f8c3310b8d0c2e198830a8cfb15b41ec867c93df1b3c3d2885293db1b0c3cc885293d7063c1ab49e98e2a0c4c39949e78e1e0c4c39649e58ff61fc42e987fc8caf195c25648b3867e22ca4f1c30f061a1be24f0c1590609277e15f86bc939326cc4e488528e4b1c9434b871f10a527763e5879d0d8e214a217c42f0b5d276e0c785ee93b313c428749d7865e0b924eac5b505760cfc17d47578f821d5a4e9c3770a1d0cde19c83370c0127460ae810c939f26fc1588754808701140218110939b0dcc1ba85ae93970fdc1fd84d693930dac1b3843a938f05fc1908352938b12d407949c382aa055c2e449c187fa0fec2e249bf86d60db42cc49b9897226e24dec56f0a5126ee19185c893730cd42e449b7870e14fc2844757802e1d5a4dac323121926863ba89a0919b005c46649b3808a010c08749b1897203ca4d7c32b065a17ba4d6c323115d26ae0c981850e1d26a64578760934f0de428149a58932196a4d1c4df0a3d07260e485ae924b005c49249a18042007c00b86a88c3704bc30d823883cb0af40f2499f81ce22fa4c4c55d12ef003c31a8238924b007c0108674919b008400f86888eaf00843ab48b78c3204ba418c5a508811eae3cc87c70d86206a3d3c1fb12ee0b9a3d1c5c906a60d440ab8485097e02742f9867686cb0d94330881a8f3f0a441b1479b88be11842db83a68f2f13bc2d74793855a0abc2f4478f87e611123c6c05f016d1e1e2d684448edf0aa4172452f85520b8a295c52b0b3a14ba3abc01f0d291cf61b784448e4300ec03e40238da2008a381c6c50e791b8e34886e28d7b1a8439046a98d4a1c0a34cc69d0d511a5635e87928d1b1b04346468b8d9a1a2a344c6950d111a0e36486828cf31b5433c46758d3219d2332c6b10cc91ae620088cc87db1ae41f646618d6e1982320c0410c810dc6028837086cb1aac1b246ad809e20c21d4c40107510e9620083a4874f10041d346638d72198a1d0c3f907410e7e1fc839e87430da41d0439f86d20e7a1f6c6ad07d9008601083ec802f005c1f6401f803e0fb2011c7a700451cf63cd80228dc71b8c01147218eae008a381c76f00451aa639e80228d1b1e5c011468b8f46008a344c70300451a0e3cf80228cf31eac01146758e42008a332c7870045198e3c780228cc31e3401146418d52008a1f3c3e700450dc61b8802286cb0d94011437386e6008a1eec3dd00450dbe1b7802286eb0dd4011463f8c8218fa318c6410c611876320861c8c2b190430a45fd8c8217f21ecc67507b1021633a8084801f19d400745fb8cea17ea326c6750c9917ae34185ea884f1a24213462d8d1218b2314c6890c51184e34486128c1b1a24306464b8d12192a301c68d0c05197e34688b68bcb1a342f246598d1619622ffc68b0bfd13ae33c84ea884f198c21346598cbe109a303c665084d180e330842687b319641ec40858c0e02122ffc5ff010917be3018084801f17bc00745eb8bd6003a31dc3fd0c7522161b6892490db2214436483b808620ea4a9c54f12a5234623b88d0919b0dc446648bf856222fa452c54b1149215e03688568403011c10040f1808a03c2101c0470405109e1b5842689d7) (ReplayFast.packedGroup 6 0xf6c14f82950eea1c9c1ab82a302f6063409381470e1123e62dd88f88f9b0aac4dc8817104a0c8c182802d06a20d4c05e8a908cb30c8c1a944018faa1004393856b162910065898b190e861f543c586b508020fd43e684d3163a2c943ec875d0cb22c5c52e8b2305a2293406f86e90f822a1406d865716421f12591c1db16292c5e35a83f507c60f941ff840307b60f5c24384a3090a127c38485c915da17143e0832d16161f1458b84db08ea11cc22886e90f5e0e745458575031e2baa58bc17b034e1ba4588c0d7022600a41684b0b8802100c2348b0a8cb319644124a5d8ce21e2c1fa8b108cb309143ea878b0d6a0fd41f183e507fe100c1ed86590f82037406980d9093e1c2437481a709b611bc3e28b210caa19f43c98a5d0bd1196658e87d9164a1d7426982450cb212144dd46598faa1e2c35a83f50cb20b243c98671162319542aa8b210b8e171419684be8cb310d43ea878b0d6a10041fa82c70cb21ba454287c51642195c33e80d10ccf075440846598f160fd406a80cf095a195c3338557164219642cc47cd8a662c643a187d50f92152c2a2854f0f9a1f443d784df15aa2c4458b4b1996262c643e48b230eba2c963c586b507ea2c743ec8329109a17242e383530aaa097c24289c3013a214a591c2bb0faa152c3e6856b0e4e07a416b4b218a66155c2aa85650f9a152429e87af144e1f4258ec5d30fa92bf61408afc96332c4c58c8b1c963f06542f94507888a1104283803d07820e5258ec7d50a66152c2a2854f0f9a1f443d78b1d0eba137c3c586b507ea159450b849b14a2196c32f8a7d0cde19fc2f98577032a028428d84d7073a130a58ec3e307ca0f6c15d84a90e1215ac3938b1b83d2248a58cc4d316260d342e085dc962b152c3e64b138a661f543ba854b0a8a153c3e687d10f5e17643e484df0eea2c54589874315aa2c5e3c586b507ea2b043c982ca96272c4c186856b0e4d2c563ba83e307ca0f6c254870916221d0c1878b1390920b6c43981ef0cc52c4624d84df0f161ad41fa8ad5158215943c982c90b3207540608810961f07a416d4b0d86462072585c5bb10812c2605d82e6960f0a144294b0586460d42581c31d06a12c06154832905c520b62a581f110592bfe32f8283050a180257ec31b06a125fe2a2820f12fd2516158894495f71f7c06c86f095f3188c0cb4af7929e17d2467c8cf14712bd61548920935326a43b1407f828e052c052807e928b0cc417146bd81b61e4a147c3910f0d00ce01981ad0ec606943ae86a103360a3c534813b0baa1dac4a28737125607840f788490d79251636e875b0d3e1d5415582cb01ae033c24d89b9059207444a282510e3615a4577c1d30bd2294a4a2c1d105561a7c3aa823504e60c2409786190bd20754115854b0ec90d2e22289450a922b92019c147024e00cc1a5873705560a641b1831b06090d2e019814d00f22bba019c0330baa1daa019c5c100650a8e155830904920b22019c03305460d2c1b14af3895e0fc618d85c880671c6c0a6814700660fc457986a10eba0a3c049836304fa16442a5856b0ec900ce0a6807f15ea1d743508093051e0534019803906c609e41144af5828e2bce0b78af1853e0d8a577c2d513bf0af44ef4aed8b9209a42e24aeb810a1a12574c56515cf126c4294a4b85a20b245258ac084eb05cc17c81cf04ea0d2230fc61f032d26f60fd89bc95cb16a42844ae3917a2b861c4847710bd28461b48a1090a3006c4284adf809e0144295497f88021014295464187f625fa1b2c64106c928461fd8a109527006454949038a7a240a541c3671505214600e8850941b0dac50649ef8fa627ba0b4cab502d121fe2a0887e93330a4c4cc4aa78a9a2a9a54ec54d15392ac62da8ab0921716ec485491189da24424dbc4ed136d0a5e1888296919b16ec4664ac38b762b0a536c54314d927ee4f189fa924b1c9c492472187e61c8235cc0510d710ea602883a8874f01441d34add86a20d5c18f81950bdd2b4e3ec801715a52b6e1878ad095b307bc16b4ad7852a164256ac37b03b6140a569c7d90042007c33c4ad1909221cc54a8678945b28b422a4acf841e16e450f429d853a01aa493c0d9124d26660f58998942312d42598a10959b0b041618698943f150450f4acb90ee082c1458acb006a08aa1d2c05107492b2e045806f10ed2b264b48985012502b6056806f045d2b1e14e805f0465082627a82090a51268e29b89a28b17083c295858b04552b161ca8444958710c407f8466934f14dc26f89a68813102426b491f8a6e137c48f4ac18aca294a55fc1ef125d2af620483b682e70bf40b982f8957705dc2334433886616ba55cc42d156e16b416b4ab783c207bc1b94aab87222aaa55ac04d009e0bf2559c2bf05ad0a9611580ad05492ac6105834505f12abe115803504612ab6149805f12e923ce16088f295572374554c5a9088927d64fa8454954f01941c683ca954b083c17e4a8f81962a3a551c1c104012a861958a9f8ae6171a54ec065153707cc1194a9990922a543818873857a21ca54bc84905aa0af435e8a9583de0b6a31fc63f0cb52a4e1618969012603f417d406b80d608ca548c195069e0c0c0de825910352a3e0b68102877b14a41de8530951b11dc2234a8b81ae01540894a898582084c17e4a8785820dc2056c22b015a08ba47fc0dd01aa))) (q (ReplayFast.packedGroup 6 0x1a9459d4b958b76223c2e4831b12fe0bdc17d820b05861aa45c88b9380c22cea5c8c4a70dfd288651080fb161b26ec1fd84b5172528865108b0d08e211dc4d687da961b28842c389bb172212d425983fb161a1fac3a386bf0f661c3429c818d14ea0d4c18d85c305ee07ec28e85950596036c4424b91937612d41fd84af0b0e0e9c5c88b938e8e1afc3ca87cc972316ec23385ad04f12c362368b0d0e152e3e1f88b14971b05ec32c4b8b873a0eca39ec3730e792e2603381a302352cee08d8a9183322cea465c2c311952886510847116f62d8c4dd83fb096a1d1c19182ab15212e1e1cf8520970b26b43f54b838a9e172425a87ec962b25fc58a82f695770d2413782309443161c21a847b01f616ec1d38abb14412d760308a4f86462e02510c43508f603ec2dd82fb05fa081c18d8587074e232c5ae8a4f14412e0646b811a96bb10d423d80fb0b760e9c13c8abb8b5a119c25789ba84f303ec2dd8ab505f60bf45ae88cb040e09e408d806100ce0dcc55d809296ff07ec28f4b7d89aa0d4a5bdc36906d61e5425a84509523209432c881715220d425bcc71316ef0e743824b75808a012422b4b2d850a0d5a594c04b1659288634484a70d29161e2dc8b2905762ad410788eb05f205cc07d80f50232194c5ba853104fa161c49781e114412dd627a8ad906e92dce1ba8b6f84fa14c25afc1f50e052ca65af877b0f062ca45b6cb710ef12ca610785b901f6233454486a900222ca42a28780827b0aac1918659104a04f41824b5f96da1d24362890516de0e945af87f496df083c07d88cd16822a2418d8703149f0d4c0308a4e96db2db43a88b75135a1d1a5b6cb6d120a0e945b786d516e52dbe5868b6e96eb083c2dc80fb119a2a2434c8011165215143a74b7396be200a5b7c905041e16e40828b6d08f60e9421a8a1f135a2dba5b8c4b5041e16e445785c5063615bc17c85ab0a612dbe35f87950fd20aac1918817104a0c140ea8b39805a2ce2482c20f0b7201b42a388990462074414082c906a20a9c4824b6d841e16e407d88cd16820bf4544831b06a20d4c140817b1646046c2a2840980c2008a0c5c18b08112dae0be81890bdd29d61578a7496d30d4404e861e8c9b19343174b67865a28525b2ca3901e203141654a33896a28ca5b1c0450092256435f43ff87fe0b225b0c00101c52a262dc8a8896bf083c2dc85450a5a16ac17e81730232194a576caed0c761712548c0d301be2a425aec11713ff068c0b448cb886203fc06688cb158527864f089fe96b7083c15d84f503c209d259ac4f516692d6601a803d07952d5e036812096ab014c08d4b278766231c02c4b198b562c9c58c4b5381f611b45428987150d2d462de85bf004121e6057859080bb01740d1811c842b2cfc10a8878969f083c5948a1f150e0bf25a6c39108852d2e07c889a9693083c17f4b47841e0bfc1184b4588522d0e23684409683083c17b4b3f835e067c04940a7814e051259ec31b06a52cee0d18092967302f430546539036202a2c1c5830a610a6e14d81a30ca52cde2df8ad6966b084c2964b33956a1f443e448a3840e228a598c1f300e200fa597c05d02492cae0348b2a9523060c5484b2d80d2024a595c1a302492ca6030820f05ee0bf459187d502352c9e2a088ec964b018409049f78aaa27da35cc281045514c629886b90a511d0e2a2857d0a5516062c084f30a6105660ac8742964716ac107852d155e2a1a3cbc5bd0f2d2c8622083b908892c762a084ed11ba16bc58cc20f150e287a58bc5bd0af6174258ac20b01252c4e56b850c961713345614a8785862a1a56bc391071e0fb4564c01f00420dba549c38f0a2129a62a1894894cf0e2c2234a5d809a0144231497f809a013c17b496982ba04424b3c25d1491251e0fd88e786360bda43ac57d0a511d76214875c87b70f6c43a42ff87b60bfa46cc3db152523561ed8ac891530f6c4a3487b87b629a2435c3db11b1206e1ed88d4802f0f6c00b401f87b6007a010c3db00411f661ed89688fab0f6c43d47d187b6259a1a0c3db06811f261ed88a882d30f6c0b4409387b6024a0cec3db03391f1643f88e68f831504276887f11da02b23d7c0af016a08c23c5c48f0b5d1dd606785f08ebb11ac4034743818604bc43580f28e4f0e242234709834a1e7a374c0cf01ae17c235ec29110691ad61ce84508cc706ec40d440580f2052a201c1a506c5100625a88c887ff1af416843f5885a0dca1f2c0e708ad0f6e1ed86e9080a0ffc3ea84010b220f943e487090502297a1f2c3db0dd210141ff87d508021644140878b0d6a0fd42ec85d30eea1f641f2872708060d5c0c2818f02fe0d44426856906561d7442985f3093e19b434384d30f8212b4585847307ae121c24287c50f5e1714228839d0ae90f6e20283ff0faa10042c883db0bb2174c3ba87d90cc611d423784790f8a1ebc3e0840507fe1f542c88281052a1c9c3c586b507ea0d5c24f89c306a221342b4832b0eba214c04b809f12fe1f441ce85390769198e3ba828108070ffc201835702f6136a1edc40507fe1f54200859107b61d741f286630e130a7c3ba46638e4e1f24140878b0d6a0fd453343e58faa10041ff840515ad0f6e1ed835f0bba16d41f2829506290f9615d82d7057607bc0f082190cc60f8e07a82fc87b70f6c45a874287b71f2414083e307ca) (q (ReplayFast.packedGroup 6 0x3c15d82f1094216ec1d48ad90c4e153c1f84627972e0f34436885711460e34027836e89430bc413c800f17322cec1d484a107e31fd44d683f089432e6c15d854f0c4e21b40f7823285e309e40078b970576128417889ad0b760fc24d1c2bb14b512861d38279115212843f987dd0f6a1f9c1ce8b9d12b1128613c83a71152128400748d785762082313c81b054203e40b48a8089432e5c09080e715750fc615d8b9714b5003e13c8b0d001e2ea41f886c5024203e432987f487e3083c2dc86c500c2019c1f880f501f21c0c0498b6f11e50fc62dc8a8905fa0b0c381400f961a1d241f8870f0fe61dec36286c30f321f1c13c82dd001e1f7459d87e7075212843da8b5701ea03e45d087f4894329d416e8539073a251c4d184bb0942014c1d98031110a146c28f857114c112864a3839d0a7212840738a2d0b86284c1a944a19442235c091400f94ea037416582d1094216542cb82ad154210ec018894f0be2003c3c986270cb618bc5b5857104020d5c1a9851d135e14d414281dc87e32c343a4877b07e209e459d8b0d0fce1fcc57c877b00da2e340924af984f22c343bd87490fba2ebc25e841f02760b7408287b50a720e7422a80e71442048402983b506a62d9404f861315f12ebe4a388c90f6a039c5ab4b0d84f22c345d88bad975a12a437f4bad8efe1a9413c8b3b07521de425a8bad128e03d407c8771094a2ebc3bb4bb38242047c5c4806102d216b4505844297632ea45b64baf97421e025d6c4b5128e1dc403681230346066458a8bab863622ba5cfc20f0b72150443f889896df13d45b74b0d84f22e7c5868ba9841e16e407d88a9119a223c5928370974f1f7c2538710974301b42a7881b11a22e825d2c06d071215341e64ba3809604825d0c8ab110d2e7e13c8b3b16192e760738120973701b42a688a3079e0f341c68887141603d409180b302d12e66046808f12ff0d244bf4b9781ea04825cac7b7171f12d44a3c539073a0f944a348a981f622a25c2c2bb15c52cee2dd80fb11522b8c0908b3b074d2e0e1c48549078d2d66254870c9677018c5434ae38b7603ec465c121023e02ac0b445878a922b8a2b3c2ad1505028605084d6868716b4543890a84f309e41a187510b0e20043c188cb0fee0aec2b38477167312943f245678fde1fdc3eb87a90f7a14e41ce82d703d207c439a87fd09be12c448f851b04ce159c32f867f0aed0d0e13c87830fee161c46587ef10020d0c3f284770f7a233c40087e508ee1ef41ce853901ce03e408c84550b2e164c28f81fb106e1b5459d8228919f0e7425885390f521b4c16e810516721c5c0c68a7506a60c6c17b81fb0a3e16542c984e70596114422a80db096e233a59cc39d0fae1ea4369810502762ce402983b3102e20940188b5916d3109405d845496b3221430581bb0a3d0d0e13c87830fee161c46583a9086a129c23d871700da1e0c59c80f906860bd45ac4b5d83be08a4144829301252d6636a891504622cee40d880286871e0c0368b3901ea2cec33c88f306360d44401828106852cee36a8915100603e4036881b046208cc17782ed16b210543e44b399712046c0bd81991671232e23684710fca0e9c3fb84a70e2e16ec07d888f0daa232c5c4867900c22e4c08d809102f62ce659e8b1494cb082c11442f196720b5a13cc27914ca0bc259cc1e103de1c0a532c2bb05ae07a40f8872d147715ac3f842f184f21dec2c387f30e920bc407380fb01f204643f38a3b08ee1f7446484bd14ca23ec3874a658ef61b0c3e3810502760c8c32c8aa116d1293e1a98351013a0a0c30f4a3b8fce1d2436287b50a720e7422a85970b26147c3fa81fb10361eae41b822885e31fcc17887ab00da293a3d5c7e70d861e643e382dd0f6a11ec29c839d07e21c3c53a8947097612f44d18a2106a60d440bd81890236014c1d98031110a147c53e81bb0f55288618d85c314760bda4d1ca7505a20b2406d8595055a2a8428f88e78bca18ac10043f1886a1b0c3cc810502760c8c1558817060a209418181bd16710bc623883a70b76223c4658b5d0e0509e651082bb05e209e407a82d703c207bc354427985e2161c3bf8a2104f21de425a83f108ee1ddc25a8b9100da2e121f8c77905761dc41ce82d703e21df44d181fb11ce172213cc58708da11c43bb83a704f22e42178ca2105e2039c02680fb01ea0aec1f8847714c92aee15d8a6594b6100416b81e103de1a5252dc2d713ff07840f7868c87e30aec23d82d703c207bc39e42f19442296c036847707e227fc25a87db06462e0c1788a6493ff01b423b8b3a85e30aec5c4811b033227fc58a82f115752cee5c289ad16752e165c4811b03322e3a59dc7db14cb129c3864a5b94420fc415d858708f60b5c0e881e103de07c45c289bb096a1a343f4842d1483290444443f18576161c2dd8471156a0bec1d383f1095e119c5618ab705ad09e615d82789443161c5108a5b095e12d43bc85bb01f611b42388777074e119c2d682791721296e51085870efe299407380fb0ef22cec3bb847714b61dc259dc8c90ef1299651085870efe299437f8b3b0ef2129c3bb84770ee214e41ce894788a2164c2e489470a3d2cee2368b950eed299651085870efe2cec3bb846d08ee1de43b88539073a22bc18d82f703f6299259dca21086a2e543bc847b00da22bc18d82f70416) (ReplayFast.packedGroup 6 0x1d7c3d883a50b161f845508aa3123e0adc10048cf8ad61f7a2e5c5cb0f560d441a9818902fa233c0d547a397921f2c3ce86c70f452f2625583230702134c2b586258b8e0d441a9825f013a270c1438625032d2f1e00c80110dc50e062e0834d001e0e04375489f80da227a5e2c2bb11f12f0e216802293ef12144fb4bc189362efe2b4865a8cdf1554272851a8c0712fc301866e94b303bc52c4bbb83aa076c5dd4bbd814206aa5ddc2cb0aca128c15788108f371e6c45f4bb98c4e111a52cca5912412ede242842308a12276036854f11392ed63138252976715345044bb18722111a5d7c03d06dd2a8e181891f15422a8a5d6c1f905ad2eae29c85350f6d2dce02480470a3d2a9637086e70d1e1e8a2bac2b1128a0c0c2e382670aba2dcc2ba86878c621a1a180c5b9041e0c022b0c5b9154907362b081cd09f12ea647e82da96e70ac45b9894482b7056c2e44b7d86a60d4404e8b7c84f30fec13c4b478b722d1a5a7c5b9169d2cce2da8b3293632ad44d8427986da09e2292c5b50a4913861b684e0963b16e458e4b4f8a822d3a2c5c5450b152e4e0088b9296bb006c5ae4b498b722d22591c5a116452cc602f8b3081fb0b0c07e4ba188ee28a258cc5a1163110161898404952f0c3c54b4981835e26022c0c5b10b012cd62dc8b34973b0c34587462787e6189a4efc2bb13bd2e660338228971b034c493c2af0595040602681010125203e3d287d30d9e1e8e19185c70702134c407835104be1e8a407c49f0b92171c1a88353097a097c493880e933b15044ce48e98b7623a25c2c2b1124118060bf860096fb055c30f49db82fe276a5b9c30316e307041014b6f8a9e206c035820b045503f607e8131019901ae2a7881b00d6024a5b6c06702492dae15d846f15c52d96237898294af07a452b4b5f86d20db428d4b5b883e1ad259dc2bb05a70b4c528c84911fb07a40f081ef0ce90e06252834d0b82003c377843507021d24528832311fa1cb43cc86c30f8e2c3624f8351138e2c1e141892694a312942e0834d086a0e0454c87488c03063c30048fd862623f24dec945137a171a45cc1e7117128ce01d8392938b07bc0f08022936305cc40d822893230afc33a492984ee16221c0c00f070226443bb49278ad22c1a04dc09b022124263c984270b3123f6255870e875f07ec029822c875b17942fb805a8703003c1c086ef131e1f721c0c00f14a22bfc53083ad032624a4411893f12120ca44938380875b003c37387cc8703165c15682af11fa00ac2f2894f0c22190c1c083af075a135c51989b0924f165c15682af124e23f41be85e50bee184402d8081138a026a57fc36b06ce1e4447e86e094a3011435d89090d1d0fd650b8aff14a1003e1fa87f70f06003c3b58b0d0ea22c7e254849b0e2e1f5c3d486d315a20c4c39a8b0305062bda586c3f50f06003c3b582a90fee1f5c3d486d315f30b2c50b8815063a198a57bca170ad22c1c5284663805a1dbc05d8662935307e416d466386a20d4c297809d04b6198a1fac00f07ea1dec4d48b450fce1d8c19485c90b8e12f425d8329109a0d4c04e825f0aaa182228bc3290a2e1dbc22685c893530fd43bd800f13521d8a510c1f11442142a28bc2a90652166428b8b0093531f7419486c30f8e041425585c7109a0d4c04e825f1386187a48ac7f109c61cb21facaf707ea003c3a989ed122a22c43bc491588da27b43bc43f595ee003c5a28915064626a21f8c3f5107e0fc257bc00f094a1d7c48a8776957702f40974a89952a1a22530c7bf0f99108606984208b970ff41fd85ca94b707b44494a218b560b5a509c79303a60b22502c84916be0b6a3cdc79b0b9124561948b7d140924161c6851080b32bdc02c48cf84be171a454c183163d1eae022804705d1189e01d839484f3121427040a1813a028213ac72f06f21c8a007c00f04f2189c17887510f061fdc13a8717031a22a42dc820f06ae0a041a9831b168223cc17c80f50cf20a9c03087aa9153003c3c182790c4e09d43fb88a916760ea4036812502ce06d40598915079d22a640087bd074e2a143f782f10ea20e7421a88cf01ce115420e844084eb003c3c182790c4e0bc43a886d5115216e41078ba9176603d407c8905074a287c3fe856b0e6a284c0308679058213d40ef827494271b5432988029347076453948a982760bc43a887f7086a1b544008b3b0fde0ea445487bd00da2e5c0b38ba1100522a63d486d3020a14e41ce88cf01ce11542cb8593084a0b2c164851f005a06ec305486d8ad22b9a42bc2ad055e182a313c00f0fca003c25287f685e30aec1fa8b9707e1003e178877b001e09e43138b8516d9189e1788bad0ef512860f082d685e3003c15d827905e2012c030806707ea12842dc8b85041e1f24475817301ea024c5ad8b7287eb018402582d703c20fd422044a185e2019c00782bb04f212842cf862701ea033408f82d502ca05040da46278b7601b402988d70c4e0aec4d68a5a89430bc4033800f057609e425080f502d2047a250c27905e201b41d388a900a6003c46b84a10c4f1fcc3ee87b50fce1fc429a839d06f20eca250c0670096268c15d8bab0f910bc600782bb04f22e5c1f882f117320aec2dc820f02e6194c3fa82bb0b72083c5c282f9172e2dc44ff82290faa04921f8c12105ae2b6402681e1156e0dbc22142f184f2)))) (q (q (ReplayFast.packedGroup 6 0x16c40584b5d8aae1662493c0cf124d27765c689dc96a301b42a3822e966f0aac49f8b2d8556159432b84fd1657121c2cc491980da11b448c4b1b8ad2127c32a49058a9a24120b8c49102e12c5e1558598958f07cc56344638a8a2c8c53d40f7886203dc23149898b322b54506497784c600b418183050b8e15740de80bd12ed02ee131802d066222fc4a283030b8e02ec0dd898895930e2c1c28ac895ff2ecc2a68ba511ba078c1b8443f87da008400b801f06de0dcc21f4a49805a29224a5c5ad083a252c17e479b86621e6a552c05703220442446c1d103b2223251ec24510ce28f2515c32313ed288611f81ce93ef17242e389f706a123c625a845690eb2a94375466f8cde19f219ac33502b60c12309caa90a1d101603c84050c2605323cbc2ab094a205c41284a903b6075430584fd15fd19462da82f912a61f42131c3330606098c2e345838b6221d2283cae5088914162b48a52891f081c5ae443d8b6a151432843f1821a044401380e5018202fc2cc43c3888216b41f841b7809a2e8a0a1c20d0b05040e47e856b0d91029e15d85b5156a029c55c8444815707e451540a78b6a0aec55a82d7014e079c2828baf085a1e5a053c2bb05ae0b542da8ab5148a23c41c28103175e2ac40558ab901fa1104283809308d611dc1e18473077e029c1078219091e02dc0a1885b09f20bbc00f8b170bbd029e17e8231151e029a081c3850b6a0aec55a82d7003a28840e181b7068e1f4417e8429087a2cac08148f185760b5c01e8627072a0f7c1f780ab11e11e5e2228797166e16ba515c1e706e518062b285690e5d072634585350d0506de5a881c8833b023407e836e816316f451540ab948a16d415d88b51562180416b81411522067455c81ef03c21104222873d10b603f407f81b708fe02c405583c1070a08c4177820f091e177c27c8b17003d13e62df8496891f133c24783eb09f123c62da82bb028a23c417d82fd156a1f4410c821b016d2c36181815106a2096412381aa9443070c0e382f892d306c459f800e90db0e7429c851e82ab05544b4482b90561c6c510886c905720ac58685d30e652bae1fe8aeb0aed21b63b18a5f05060a143ad869f0eaa21b2587c18f16592c36396831d10452bfe060859890570ac418e882a864b0c94577c28306a12a8e0e087bf0d761e443948aa30ebe2bfc3ee899b161a1d124cdc19306ae0a1414188230ad2266c2f786178c2e035c412499b93a2266c06b80cf15dd2c360e082bb1042233a57fc1c115fd2a8e0e087290f221aec3df8aa30fba2bfe2e987e290db271c4364aa383260d5c1428327104527be4f7870c94e3169c2e8498d85862632338c1e9125d184e0b281b7052628f2079c0f30142184c2428671098528ce0de84890bcd28962a781ed147d281e56b85088e87083c3a149ef96f2115a4f3c1e30455274e47986748c2f1e4c30b499b949a294a30bc2cb019e162a24cc1bb0bc110e62348a0684c3076c538425f893210e4519405f80be07ac01f41c184c2097c502826104be185c38b81c1116a0c4c39a825f04c21ea43eb86d313362c320e0c26104be185c0e0876a84c3098430bc1850c2d262e409876891c721cc54a88c39092008a130c26111862c3c4c787489187098421a810513160eac2e9874f01b224fc15682af11c626cc4618aff00621404512498b8ba61d3c4e987bb13360d4c0c7817f06a2036449f8a79055a0abc46288e3136627bc4c549d386ce231230dc49f09be139433e461793360d4a130c61704c2186c4f487ab857620844ab461b961e0aec2e989e7161e15ac41087f08c2f22d4130460185762ad21e9c4f113a509864cd8823154607064cd82b10f560b9417189d7060a0c0c3008351093e03a413081c107a6186a300c2b113360b9417189d706a60d44074825b0c02185c1828489025d186e123861a961f266c41149ef893e15a414189ee954728843b149eb863a1d8a27cc4f90b5d266e12f899b13d628164c7875093d7263c4cd89eb094a1d224f5c98f13d527460aa89d093d7266c2e9874e93bb127c408499b84be266c18f8321063a1dac15d825f0f521f5c36984ab093e1c5c4f58b1b0e69266e18d899b063e0c844ee85b5093e12943e3879909561b0c4f5872d13ce23cc50249dd8ba627740c2818f0fa61b3c3d285f3093e2efc55149dd86ae174c4ee8b630956127c3e987a5160e2a8e39989e9161d27762e984ab00861f4c24f87a5160e27a415d88bb01fe2ea24cdc9dd063a266a510c5d30ed127ae2b48b0713d6214a4eec5d3063a1da24e4c19313951e8e2da88f28c7f1e8c089425f93820c8c1a88353013a05fc31f85c7093e155412f89c901b21a6c39d88528c7f0c8c1a9817f06a202744e0880f0b8e127c12f85550c7e15ac4ee854b144118fe0d582870d4e18fa519c4e10a0508de15b82370605284e032803e8f4702640d543f387e628ca312c92f0ed11886100851c87031884191838109a612ac3124621864627041c084d30956127c1a883530ad20a1414189c3032e187c31086a70cbd172e2c580df03ae0b422c5ca130bd10e1e1c38510827f04fc191838109a618943d188ce827f1e8c375832307021f7c3c886bb0f7e233c2c5874506a6291c09f8bba8b171ca43f1889f0b961d7c5b5858a913f153c44f458b8fc61e443df85650946196c31887db03d2) (q (ReplayFast.packedGroup 6 0x43e00d8bc700b60e043628155090207fc34e810f0216204a087c01b002200643818bc707020b94173815500b60994362848103fe1a740c08191021e035c067863706c907fe36080110032006c38181870d12064c352817b03931f842148051009a00640a382d502e225ea0aac01b00220064381805b0d821b1423587ce80b7006c008801907021c0c5e386c5089211fc23e80ef00b6114c0aa84d50221055600d801100321c0c1c08bc701de1b14224847f08fa016c22984b710120fb433c843507561aac02081c912422bd4174859505660ad40ff820302aa0b341b285eb0322183c25483f084070e84326820283ff0e04028804f03fe1b342a387f30a55072600d801100321c0c1c08bc701de1b14224847f08fa016c22984af077a0fb433c831b03921b342d887f30ba1072600d8381178e03bc362844908fe11f402d834b0d92072426f838105be16621a5c6c5089211fc23e838906961b420e4c2b105cd0556289838105ba013c00d8011003214cc0e485150da20e24173846505521a74416882b0d51016e1c0801b0022006438183ed0cf20eac077841d0b2e24841738155096e112c02d8191021a044401383ad010a07f41e081c9071211121e0c6b7008228b42aa8a0c875b0f04362405b84ca1adc02085ff0bea13540868111004e016a0aac3810b2e248407782e704ca10942c9841d0036004400c870307da19e41d584570b3614540fe809b02aa0d94166810f0222035c016802f07590b361c08027005200ac08682cd075b140c0c9869d0d921a943f0863282ab1aac02089d102aa009c1d6409b8322026a2cdc6c50d9a0f063f98adf078211121f6c38101de12d447884530b2e0b9c50185190ade1b342a38ade877b0e04077804f0b46166c3f583ed0daa280c25a88f10ade114c1de8597010a146417343ed8b4a16fc1f6838508891fae1c085bd0fd51fe618e83808fe715f436847eb93da1b523f0c01b0022006418784a90d111b1600d81b7178e1b143f086c1170a0e023f0c01b036e2f1c1c086c50d8203bc1c0801b0022006418e88bf0d4a19e42ea86d08d8b006c00880190e061b143e7c4a50d291b16028804d08be12bc1c0884b0b661a8642a86d487031a8404783810b6a02344bf86a1070216d436a804d009e0bdc18d86d10b761b0445785d90d890e063f586a50fc21a741c086a1009e013417b831b067e1b54360804b009a1fcc08d801b002200640d987ce8fe70aac355804100362f1c16580d501ae033c1818305066a28cc40b47eb809e1a8402688eb0d3a012c40b81d104522bf417b43818d42014400d801100321fac34a87f30d52070434883810cf2129436284c916c91fce3508051009e013417e82f70b5a0c6c19f84670daa12bc2e447eb8fc21a7415586a1011e014435586b70082006c008804d0032212c542842908d22f1c2338703059212bc25481d10d12060c389867509361fac35283110da219f414c8553048609423f5c6ab0d6e01040c182ab02a2208c52f831f17791f86350801113be2ad23e7c8af0e0515d65c685748f730aac53c80df059207544ee477f8596037c0698574810b1ffc3dc877f010a1fcc5b585d310011ee60428a948f4301b407d840311022cfa04bc09707691d9e1c1802f00620b3a3a6c321063e2b9a398c1e311151bce59f811711011b2e23b8ba48aeb162c58d44eb84c21952201c47112c9021604287fe85c711dc5d9408585c61d9c042877f0baa15d440042e385c61d3427587cf0f421b2c20186f30e27249c525463b911a0b22201c713010a1dfc14f84eb0baa200431d854f074e100c18d833b115e17243f584af0b7603ec561888f173118ee042877f053e1b3431d82310e621f6417789808e6302143bf829f080613aa31dc0850efe0a7c27586cd00ce1f64201c403062215ac398461980c22a6a282c20713cd13ae3f084eb010a1dfc3d085d5100214145a287ea8a0b22bc50182690936155431d44eb810a1dfc25487f90de60b8c3a6849b124e10d43e787a10d96175440081830cfa15542ab85590b8a280c25c84d50fd61d743dc8a8b12121864097827985560c220c1c6170a0903ce23b8a08810b0b8c3a687cf0f421b2c3e68af905c61d343e787a10d9602143798193124e259c1a9835701ae097415589c71336126c0d580a101320444079844d0b32155c13c867c810b1c4c09d810505c61d343e787a10d960aac4128817005a2e8c1ab83510306065418f8add010a183425280e3001603043cb85990aae13aa5d1cbbb03062e8a5ddc35306422e8e5d187e1894a1f825d1c2e30e9a209440b802d05561c4c09d81050f9e1e8436584350f2e126c125867d0aae15642cc8309018204bc071860d0c311c4e254871292cf0b2c15682d103260434089835306ae057404c802912cd2be6171874d05521f3c3d086cb15f11a2e2a488bc85c71a2c3bf8ba305c61d9a259c4b30c752ea6208847317051a2e3ff868b061e1c4c25485d90fe515d61988574952b1fcc2ec87fe8d1721244398a950d152e8e49781e903e21cc42b587f897332e4c3454b718582081c5cc8b3294ff03d41618b8916650b8e3e786cb04b70c741588b0306a60b8c181815104b6027453f8b7096f310d45aec1c10701277641282ab13ba10dc5ae4b6b8f4228aa525cac104c2292a450c8a102252d8e1308a4c8163) (ReplayFast.packedGroup 6 0x18540018959147203c406280c3059e09241844003897614e42b486550c8a2efc30a85fd097a0e7446d80f1000623c61c18b2691b70e7451684550ae6165c4788640912f1f1c3cc86c301ce03d407c80fb0fce225c2b587f111b61ed429c839d128e12ec516845512b215c42b985970caa190432288f18ece231a46dc54d07b6141454e8702912f03ec44b852d85aa01b42964897874a15ac2c087f08aeb190c2fb87630e5a15d446d80f5112e24043f8858111e215fa2dbc5b70a8a23c603683a491b715d42fb87630b6a083c17e85ab087a1fd244bc0fb120214ac3f845758c8617dc3b18575112e11c407d8b56912f15d42fb87630b6a190c3968051112e15ac3e087f0912f1f1c3cc86c308ee225a2bac6430bee1d8c39685750ef617543fa45758f6a14e42b587f1020a1f1c3cc86c3069a177c2a5881703a2075c2ba87dd100a1f9c4ae839d0a220ddc56b8b27090617f45df48978fba0aac3bf46b9841e0a7c4a986b108c5190e377872d0f8e1e6436186170ad2195424482a28bef1cb416e87f5122a225c2fb86ef0c860cc435c46438fee20ac2ea877a8bef236c3ee84fb05521e643618105168a1f9c02886cb0f6a14e41ce881503ae074c1658b690bca253c2fb86430ece2c9a46fc2690aed236e15487c70f321b0c3bf48d587121b2c44cca2f00a1225e3fa8915111720540e8845e885f10bc56b488789e20dd235cc72d0a5e07ec27187f1102a07443fa854b110e1dec35c8350910f14bc27187f103f60a7c4be487f83a20b8a43dc01b00b6160a435c2bd057e1c0a42ec2bb175914662368ae285d303bc1948a590b8e0ba41cd856f03f61464422c2e502a9206e23583a88a4f0b34107853f085a149a405c6b10d490cee23b8afe85ff081c47982ff06761ac44558743014602bc4b048059232012c542480188c6019c358435b86b60f6c3ffc0f905ed1fe604a80928b73083c2dc47f397261fae07c8092878303bc45f421384260f044b682f8841b083404947a180ae24d2008c0110f411bce00886f28fc300444b440ab802202aa3ecc01115911f560088a908ca30044328479b80221e6a3e8c011175d01ae008806a8f9300445b747c580222ae23e0c01117351cf6008873c8afb00442be474380222cfa2a2c0110a89085600882148a5b0044296452b802214aa17fc01105fd1c4e0088ab68dab004446a46d1802221ea366c01114150fc600883f08d93004440d46c580222862360c01113990dbe008836e86eb00441ba43e780220f9a35bc011110d0fa600883e886e700441b943dd80220f72358c0110fb11ab600887d48d5700443e8434180220d02352c0110f91024e008809287b700441ed46a1868603ec4c3469d873a2c9a331cb0f0cc51a461518489177d198e15582c903a60b2c4e38a49063e2bba329c75300671bf4019876888bb11ac22e464d8022070439e86948c67175401144158a9e1054531451385ca0b341078102839b144c49441438a260732042c143010917fe4ce8084816302c404245b996a20212231c463010910f621e80848b07160c04245b78e8602122d8c51313dd166e4de80848b13236c042430186020212104c209010915862b080848b0b29ec0424581959e02122bfcb9f010915f65a480848af321140424551963202122a3cb230109151632980848a872d040424215842a0212292c525010915062c080848a7f2c74042453d94d20212298cb35010914b65a380848a572d3c04245298a620212293c7c5010914563e080848a07287c04244f590fe0212279c903010913b62938084890329b4042447d94d6021222fc9110109112e44c8084884b255404243f190d602121f6c9b701090f064f98084877b252404243ad91be02121d4c8970109083610680848427084c04243a3874602121d3c57f01090e862bc8084870313d4042420f841e02121b2c5b101090d2e2db808485cb151404242df8a82021216ac54701090b362dc8084842f14fc04242038a8602120ffc5130d5907262898584836f144c10b41558a560212087c5290109040e2968084811f144c402408d8afa0212043c4f30109016e276808480a3144c1d4404f8a261622026c5130aa1012e28983a68083202c042401b8a7a021200cc817104a198c3b7815306a50046043808f011a004442e804100321a4423a81b680330e0400d801912761b0200dc04f0d490066043808f011a004442e804107020144026842908d2297422f85b3095e1a82008c01b0032004402786a903821a44020804b009a12ac34481a70235013e02085d90da1010600d801900221c0c2548381009e006c00880190d52250c4ad8040809f004400c801b0d1201040d2895a80830e04158801b178e004400c80410d2a040c49f869c8083043c027801b178e016c36086c508d61ac4081869d1516004400c87030d561adc02081830da20e0449384350d561adc020849b0e261b2433e89110aae155404285990a72181c28e81fd0bd5043e08188370d39040e081801b00320044354804f021d040e00d801100321c0c3f082db003207c4081410f8ff20d4a027c10f0d3a013c0bd801b178e004400c870303261a940c386890d8a120402d81c90d81013e087869d00362f1c00880190e06064c352804f009600640aa82290462153c4e2410f80362f1c087810710260e020aac29f0da1))) (q (ReplayFast.packedGroup 6 0x1f5c0bd808d077a160c21e82ab09da0ee40fd875b05ce1f0c07787a70dcd0e8624080b10f9614f4299853b0a6a1eb41c5842f0742148c254870714021104359877287430e2c2cf842d08560dcc3ec83a1041114f6240837701621f2c1fd83fd07f20fdc22785c507621f5c3d6808d040614f427683b90f86110420e8666875b0eb454686e6875b1f4c4e087d70a4627242ea8772816302c43a080830f5a01641d684c583a2205a058c0b109030fec1fc8445083a10a422887c281630fe41fb837707120e443d689c10fae10bc1d883890f5a14e43e980b1074a1092217c2bf057a1982058c4290162016c21743c7882211cc26283a309021f641e3472d8366047a387c3fb07f2115c4e080e701de1f5c4ea875a8ddf07c44ae444f8a6a137c2274217842e016c45e46c38746117235ec4c913051ace23b847313921b9a345c34d0d791a1602388e68ce70f7c503463d8a9e18f22efc08b0fc111962a584648bb711dc53344d389a6176a2eec4d30bb911ee269847a836b134c0da447f89a611fa26dc4d30bbd106626984188837134c20d44d189a61342267c4d3099d000e26d8002836306c400141a18342000a262c4c5000506ce0d9800288d311a4001446f88de000a23cc4790005105e20b800289b3136400144138826000a208c4110005132e2658002898f131c00144c98992000a207c40f0005103620680028ba7174c00141a7834e000a2ecc5d9000511d623a80028baf175c00141ad835a000a239c4730005040e1a583a3020515de0f685fe8107020c291c0030fa627042e987d6810727043e987d700b2020c29d87cb00b610f4445875a898720dc22f408381060ddc1fc83f70761020e3e983fb0fae12943df83f90baa1dcc4e486e701061f0c228841d0889020e2368a2e80b30fec1fc83f70a46164c02c800301061eb429c86b50f860ec41bb84a50f7e10a4222408380b2000c0418439894a1efa041c52309be1f2c26e868b0fa5016629184df0f961f4c02c808309850ed623b88d48107148c26f87cb0fa601642ca893f0aee1b9a02cc52313821f5c27385930b2a1e2404186b307f60fe41fb804b0f5a14e435a87c30b6610e43df82c9059624fc5c683b5005a0162333c3fb07f21142291c5230f9614d422745238fa60ff41fc844f0a4614e40fd87ad13821f5c2e987d70006199c37389c90ee617543eb46678a9601b431e8773129a0a0448b8707045e07440f181f3102a198453f875a8c7b0a7c4a6457788f223542e987d70aee17643b9457796ba1efa261c7bf07122ea42398898889f0fe41fe851a850f272c52940818326010c4e5896701ae249c1ab882304ba126c52985ed07b220444428617149a19cc31e868503760a1c2bb8081013202842918111089e130a31fc2ab102e26fc22c45f58f4a1b3c3e981828b370cc42cd44eb89362d9c583445989d619f206cc2930512024a068c743041623d4440400f90020102001c0d90e1e000c3fa800f0e92034415587f103da0b2c06a85f50ddd0346007874901b21c3c3e387990d86034213dc245061a2cea068c2ab0596159406d80d1102e128c333400f8006003c3bd830d15310366001800f0ef603645ce874881b309ec377882501b21f7431f84590fe118fe13d87f90ddd10160f6825104e608ac114854d00dd09ee001800f0ef60c444608a570e121d24155831b00060c440a38179824e0c12007c7f5080a1bbc31f834d00061f1c3cc86c3052a05e409d8a570e921a743da87210fe222942a5806100ce1444115872d001e09ec1c9472d87c201ec2f1427b8a960a5454985ff0a1610642d584f10b222ccc13d81b68e431ee459688168d3b153c53b4179880a1bbc31f80030bea1fc40bc82a705560b5c3a445f5852a22942a5895d00ce144411587210bc7072c12941798e1e12ac3ee84050dde128c31f80030f8e1e6436185650bc619542fa872d0e9205e444f87e70f6a24bc16b853b0ec621ac3c3825b004a0ddc34e472d8e1e1e6436182cb0592034413043e385860f8a31fc00303d2074440b8748880b000c3e387990c7e04ec39687f1080a07a43fb8748880b0d34082863f080a1d2439687f10ff304ec3e387990fef2cdc40b440580060c4c491840510d51cb631f81c10fba041422cc7f5000607b42a5895d144a14442858aab15ae168c2d485ab09e20dbc220813308fe216c22c84968c7f26ac387872d0e92035436187c7021a000c122835706a609740ae863e8e5b000c0f4892f0e1e27ac4864703814e20aa321c32913ed185615e84a08493152451f40038e5a28ec001874903e20b5c2d582490a1518262a688ee8bfb1f1422045f7856216622bac1af16d909262a587f482f312ac5a287dc82630ac419884ab117e127c4f040c5857622044c087430d6224c408d40038e5a28ec39685f70ec6190c2ba87f7001e225c00180c5033e01b408d40c58e5a17dc32185750ec61fdc007889711022604049400389f61d8c3fb800f112e092400180c50a55000e3b182c30f6a225c08287c70f321b0c044819f067a26141f887e7128e12bc0018179095604c4387424989f61d8c3fb800f112e14ac062833d112e1fd443e854b053e186438140c58ec61fdc00788970096031454287dd0556127c19a82630ad2182444087f8818b1ed43b181050f8e1e6436187e7073a251c25d84bd177e) (q (ReplayFast.packedGroup 6 0x1643f187a50d9e0b8c1db82ad055e102c3dd84a905a2239c29c84530dea182c5a2802f004e09a2229c40b0f76042c1db88e70a72126c15782ad0552165427d87a51046064c5458a5f0bea09743d386850a39102e02c87e30a9a0e2428343b785920b8e0e880590fc60b8c12587ba85c7074402c87e309f6042c3d2849b0bfe14e417186f5168a1fb441b839d0b5e13b432285f903ae23c2171c10b09361e9436785f50ec6249c06b87a70bc20fec507426997161fb2125c54d147d042e3b988f500b21f8c08585330a721eec2398860821701643f1877311ea0aac16488ef021606e427381bb11fe147c23984690f760e743f6410b85c61bd402c88f50ee6249c15582cb01ae0b2427d87a50d9e1ba42f085e90c9e191c32e870f04961d9c1ab8351031e1acc083810b090e1214205826904ca114c1db8b8691df07cc1c886128ee71dcc17186f50f4a23ba47fcbc3088123d63b982e30dea1e9447388ef8f121fea473c4c50bfd1dce171891b0de91496168856903ae1c1a171c0590fc6149417187bb08ea0d345d8883f106211045a2873d0fda09c42f7c5ef0ed11b2e0d881a1012517be367844c84e3167c1388207073a252a292c2e30f761e9436787fb0ad613a62f7872085c70b8c0d3889685c722f43b482e300b21f8c4ab837380da246436580510afd0b8e38a80590fc61e9436787330bde1fec0f682e2811f10b41b9405d8a66023c036844b10b207ac0ef802280b31e9436785cb101e200c45e87690b6a070437a84a500b21fb423784c901f611842d281c10dea22f43b480590fda03ec40788030b6a129423784c908c216b44c188ef0556206438a81a711ce008c08e805d00c61aac025852480b30aac3d286cf083e0b2c3b980d3093e1664274805891df0aac40c8715101e200c0e08a7f0de9239e3d286cf03721dca46dc61b0b311dce15582cb01be1dca32ac8170f7e074c2f488c10ca923560d8809291830a1414183fc917b1e9436787e09153039c3b7489983f624f2047c3b5011d225e23c896a91231c0419882b1117e215425d85828c1307cc304488b80da11dc092488586520062435c737152e1bf2207c565059229cc51885ae8153103c1c940a38152028c1e548638f521b4c429c56b0bdf17bc2b284a314ea1162293c8010ea10a962a6889084e30b34107853f07ca0b7c293855102e610b413886c901b213d4152483b869a177241bc5570aaa1f9a408c39d00a62472400c80103e220dc3fe4801925e200236ac5bb0d6225bc36a480190021e0c56d871709522042400c801107617f43f2480190021bdc3b5883b0fca214c234893b0fdd214e58f876a9077200437b81c10f062b6c255871690231764401415f873a137c1bc8b5b12b2247c28d88c702be099c2aa8aea87a3153c20883d088fb0b94107847c9017099c575480195a220043fe880b102212ac3f2483783d224ca417c441095211d2408c8010ffa1f1456888070952202e38b83131265201e23a84409003200c48787b9010607c40db8679057a0b5a0dbc1f1002a018430c885d045e0a340db47f981ea2e2407e80928feb1fd44054031806200bc16845cb8eb62e342e547f783ae162a3fac2c1058619e23f8c2ab06060d441a98817104a249c12c81bd0d6600b42f4457f8a5603d42bf47e78a72289a3f0c31d00311f7607c811a8fb30c7c29147d78d7611323e9c1a702491f360e887c88f970aec5a547c7903e1c2a3e1c1e9041e0b9441747bf864228523dcc05b03e20b7c28547b588220f3a226c2b1063a2c0c1a9809d0e81056622681588b9b17342c847ad84c213f4157859901820b2a1f2c2cd07c91e9e2aa84ec8f33095c049478f92ba2c4a22ec42b100d0f1e214834b0746117410183c68f170c3c424407f80fe1e3c0a546c3869610a4361463f96ba1d1202cc0590c7d13ae02c84ea88b3016422c401980b20062390c0590e411e2602c87f682630164098477f80b21dfa3bdc0591781096e02c825a8ee701644ee469180b21a420c1c0590305198e02c86628e9b01643a6476380b2259a3adc05916351d2602c89888cdf0164337474180b22c3230dc0590c35097e02c825e8e1f01645df470780b22042373c05914851ace02c89da8cfb01645be466780b22c1a0d5c05903550fd602c83f48cc3016457b465f80b2293a270c05909c1196e02c88a88caf01643e6461f80b2187a32ac05915b9181602c8ae88be7016456045ef80b2291a2f6c059134916be02c8a52864f0164193458380b227822bcc05913f914f602c89ae866f016419b452380b2214a276c0590cf9125602c865687b301641ec449380b217b2246c0590cbd120602c865a889f01642f9443980b21812217c0590ca90ff602c85ee87f7016444243f980b220ea1fbc581041e23341d243e5841e15e21dec54b0e9d0ee647f83b18e1624fc36b42e18b2a0b8428f43ad891a1e2a1d0c493092a16ba058c6d903821c72043c1f110c5020e0f88ab280b3148c21c83f907ee02c43e580590f5a14ec24083770761016604180b10f96148c1d087c3075a0e2c02c8741089e0e0433083b90dce2724387877280b30eb41c5852307421f0c04185ab07f60fe402c8381010e19843ec84a90e0e04cc1f2885a877311dc41f43a1810611ac45640838fa612041d0874100b2020c3d682030a460fec1fe85c51396) (ReplayFast.packedGroup 6 0xb0410381e313261414135829512ba08fa007c00f018a0044036803903c62eac007801100da0fc407380fb018a088c03386b10072071c0ef81e304360bcc049822705fe167c08c84410146071413f856f03a204e41ac89a70fd104e6516839d0811028e3ef856b0e5100e6062801104460fc408a80670d620d8c07d80f501ce086c1798093006a01b4007868d07d2199429c839d145a15bc13f824d0481004600880fb0815004600884a5007206cc09240398072114c051403980720bcc1ed8231002210d4062800f03c604e431e847b042904e606281e303be042a051c03905e60f6c1188011086a003c06280a303e607ac10a847b0a9e042e4ab873281471a3401c82f307b608c4008800f0146039c4ac839d0cca153c01140a38d1a0bdc18d833f0cf222bc2d04039802210d4062800f0416081c20580f501f203ec3e8809300a20edc0d78039004607bc3a7403988160bbc0088039058a031410c820b0e860d8c1a68835063100e60088435018a086420580fb05de081c07a87d1041603e4049800f00a206bc3a182f505da087401c85d708f6028c08583eb0b7e07242e881710289042e09c814480730314269847909b2042c33280390f1906be2ec841508f5004600881c3035e08942298694844b00440d788770e860314007803d0072102c13e80f901f60f6c04980510f1a136423d84150a5906be0e180c5001e20140d7822503e607ac20580e701f20f6c11881fb0a56067c20441c3818a070c1ad88aa85e70cf43ff422588a6089414f8022844b06bc11881fb08a6003c402868d0cca067c073840a835f003c402805108a621dc3a1847711a22a0435b83db1155004600782f30022153c028852d0b0a11dc42c81af079208942ba86b108360f7449c88f2844b003c008805108ee0f2442c8413081a1ac449c88f307d20f9c21f41af90b21534062821d044a14cc1bb87d1038a14a40d7833f0f4506be008800f018a074444581af0e861ac413f856f10ca1ff450187e88b0b0bcc2a787e28a5b176c3f142f3818a087400782f30a5a161431881f3009a102c2ea80fb0fca164c3ed4631818a08740078695038e078c474804d0fb617543f28593971e17622c2c00f058603d446688b30fb61f945c785d90fc514b6229852d0b0a164c31986788b27003c06281d103c6078402685d5102e1d422c2c52d08a6003c0258a8505e603142c2868d03be078c295458588a616142c985a18bb2008a2c9c0c5001e078c2ec804c8b0b2e3c007452d85e614a400780c503e601342ea81eb0a5a24cc3fe457d93ea202c516452d801e03140f981eb00962a145c7852b8fd215ac39545298366141e23a812485e703143d884530a0e19940f982f28a0f03140f182f288a703d420542f3818a08943db84530b3e102c22082f30de611d41b1856b095220e2229c00f009a17543de804b150a1ecc062821d07c6114c33288f306361ac42ba88af08e9114e062840f8f6e07ac121440b91021d0c08d43f1818a086c03386b105ed0f163a7854b0e95034603684790245031606280d1076f082c13e435f873a27d21acc06d00ce1b543d9427d8e8615d43f5811e81a303441ad822b11d208a403080670d621a9417b859d01ea03e4049827d0d1a073c11d872b0ad61fa42a587ec84fb0b7400780d111d20d6c1158533045201b4030806716661ac4352859d05ee039c07a80f90126031413e859f06b219940e7823b0e4615ac4234359801e2e3c2ec810b08821f8a13ec2570fde1ea43de8679073a06e40e7823b0e6a27d422b8201090a18c438740c58de603141ed835b01f2087c08d40c5818a1bcc1b186b100ce08a4177811a818b1bcc068835f018a01b423b847914ee0f1434e8229040e134c59988b312c203d413e8071004509f613e87e2818b03441ac88f9018a10d423d85d90f76042e47c84ab0fda003c1ce89590e2a039c44082fb10fa2e4c2cf87f900450316068835911f20d7c00786f3076e031407a80f9023208a411981fb0416081c10a804d012617542c6896107e201c40398b59021610263db82438ad61c8a085c91f171e1ff2062c3b701a20d6447c80c508f6176408540c588ea0d6406882fb0b3e22cc43e888111f20d7c00786f3018a046c03083f10ff20c642228395176a0f8412143f18d1a19945c78678876f0d641af80d1076e08cc03388930d490ede1ac86f3076e0bdc110811a876f152c1af80f502321cc43f182e391de1cf20cfc39d10da164c22a410b9166134c23a87e281a3042c0cf822901a20bb408d42158bb211e4026419f87b6067c3ee810b85860b04030806700da199400785a1021617542ec87f5171e1a3440287ce82170b0c1608408801f15f4007852d059a083c2be810b0fda08542c283f105fa0c6c19f806701ea200c11488af138a171c3a7856f055614a426e8599083e1f8c23a8574842b042c1d285810ff615f410782c30582008c030822903d615ac399410b841e23a407d88cd02160b0444082150fc6008c3508b9308de09f62538714821723a407d821516a504062c0857f07ca14ac2a88585074a019c13e8100815f02bc092405d86461fc202cc5e1102d009e36787a50216009c3fd82690f7601643f1856b0be61ccc45e86450ed20b8c1db84ff00ba293437a43b78f5a29ca171c03106fd09a629d8565081e1eb42d740278216))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb4172854f00e21cac121805f043a07ac1f1868c80bf0634121805f0e8e0aec52b8b330e1a019c039868d01ea06bc08d405f831a1704007877901b605040a1868d0e1a071403c805f0fe5090e0ef821480e306342da81cb0fda0b942a7807107c60934121868c849b06342da83e3042a091e0e889ff043d090e0e581c30fd21fb4172854f004a2afc3a3822183b2091a038c18d0b82003c3bc820b040e088410e892f0e8e036c0a0868d0e1a00fc03887f2848324bc3a3407380e6017a111ca7f0319072e0c685c1001e1de41118241166602240338243049a123c1498aad04661a340f481ca849b090c0c68b330e56098c1358013049909ae0c68b3301121fb436480670b6a1a3407a82fb023602cc2e64263831a2ccc03388ab05421fb2126c067011200943f686c9046607444ff8747048f070c3f487b3031a003c3bc87950d7e04140a08a230592269c42b4243831a2ccc04485b70fd9090616182c10d1a09043958171052a1fb2120c1c30fd2089e15d8747054e20ca111c7ed031a088c5998651082a0896028820e844701b40c685ab054e16b415d82c3058210f43a3868d00a22e841e684150fb611e416484a703a21c34119822f04da1fca0e1c18d038601b42a6857f114601443f68223082a2ccc2d582c30c121a32111c18d0b6a01b42bf80510f821534451838d0d9a0efc3468b3301ea0a842e682fa843f205c3a341c3831a16d40e1801d0582081c0f1814313621fb20e1c3a50b0206342e0800f0ef2070c34680830397036c3a341c3839606345998abf0e8e003c3bc81c30b5623b20e5c061074a1604045821f03961c343ea8125074a16040e5870d00e2022c3ea8abf0e8e003c3bc847b044613643c642238542009a10fcabf0e8e0e942c0818d001e1de41c88b3102821c3205aca9d016a2a9a0e5cabf0e8e063400781410ef1070e2a58026831b063400787790fde04140e187470f2a1afc0e3c2ab0646195c2e482630cf9070e0c6870d14ae235c295418d801e1de43f7810503861d1c15d88d7027e0bc416b847503d227fc0c6872b01ea216c0938323060e091c1aa41c3801e1de409e87ee836b129c3c886bb14c21f920a0c04b028212a423786bc82830aac2e080db059603743ed82c903a212a40a1847502ce11d40a080268287018403381430d19050636482150d1a018411481250416235209ac9f5145a115413386850b2e18da06dc0390146041405c82c3026a2ccc36987a90282209440b80db005a1c5c0da87ef02ca06ec2f0815f0c1506d616188e90862082c3fc40db8f521b4c07a82c30172003c16e80dd01b61f94402885b0fde05940fd81bb05ee1a140b7825706910596436891f09ce17820a0c2c3026a2ccc3d486d30172209440b802d03a617c4348413580ce03d409a85df023504d603380f5058616d40e182fa807304d40a08723001e1dc40b2873f01ea0b0c01c81b50f7a16d459982fb00ce070e18d8b80836b0b0c07a885b024e003c3b88323132900e60078771020a1ec40e387bd027e13ec3dd8847007222920b2c1e91565050609a82c3001e1dc4082814100ce2ccc3de81650e7e020c09f880505e21ecc4d6847482cb050448087b70f76211c01c4141826a0b0c0078771039604140a0813f0f7a2ccc3d880f5023629fc0d884a70e09050609a81cb0f6e03d4161800f10b6046c090816508ea240439f88490282070c0da41cb81ea0b0c007877103961ec442d811b02f605941a9831b05f62c542da85de8397003c3b880830e7e10d45ae87bd038f0aac16580dd14fe1c120e2c28914c9050e1608b32826b1eec05fc6af001e1dc40518105026a211c2a581c50e7e071c0a18665042a1ef405f81ca842b0b045b882a1166502fe0ec813f1446222421a802f017d050e0e3800f0ee2071439f8135108e152c35780a3020a00940a187bd027e10d40e580bf944620cc4d180bf0acd072e3c286af05560c8c0e4c81712ee20920a1c06112021c8c14a82290416028c0e481fb09be14743c286af020a08543d8814302421e5c23a41438ade1c8c2da80f905da0bbc049807304a6050c0e583ad099e174a0e5c5b50ba216f40e54215894a174a0e4c80501f61ec45c988fb0e09071e0e284c50e7d0716406892e83872e2408d8705035f12a40d84135826a1cfc15d81af00c2128433241af82722afc3324139840e07841174135826a019c1508233115619940f9840e826b003c3b88105026a04e407c81a10236047c030803908ea199409f82c116661ef209cc6c90126082c1158231155e00e433287b703be090a09ac1350f6e04e4480872302e2199410381df045505c6030897482730a544808722826b003c3b880110cca186414086c9051a245c07c8b930e09028e00785330a7214d43dd87710f6e004401c80a30cca186414086c901f223dc08d40a38a721eec29a87b70a6600e4007877101060b0c07a873f0272028c3de889b026904e629c85350f6e020c39f80f5058614cc3dd803910b6046c0b281358d92131411940398022003c3b8806100ce199404182c301ea1cfc59987bd0072086c17b831b0146265c42d403980ce0184008866505862ccc3de800f0ee2028c07a82c300ce216c01c82fb162a167409a878e8073019c01c816f04560316105809281472d743d8403981ea0b0c364821f02e605bc2cf80cc8023) (q (ReplayFast.packedGroup 6 0x2e5c07a847b0d96046a05fc7350b6a0074224843505761a5c1f585bd017e14e40af872f09de020c21940bf841e1502052c42d11f9028e23a872c8123031c0778426811703fc234884a810b0cf435883db12a101ae2a7806a80e70e042a08a2080e30ddc444403f8576232a00ac06700c201b400e85c10b6a2ccc355803707c616b436682f7014600e40738119073a110c4ac8014806f083c166801d08922ccc35585ab05ee02143f54015803a0b743c887e516661aac16082f70d2a039c412802516d204d2009c013020a005409f8751006e174c3a74015806e11d400a8067007e024c07c81a1023d00fe00a806100da00dc23a8013007e01c441f869880e3024406c820b0582077c11d81cf176a217a01fc719002615ac3a54015806e11d4009874b0242059c07a80150d32123c2b58718802b00dc23a812101ea005401f87d1088d00fe01b847502ce04940d88093041608a435684410b5a167c352403d891a1302009c03f002613ec01b874f078a00f407c81a1130e11d42e98140807f00fc27d80370e9e0f1400886990c7e11d441f406b80da11e43da403f806e1d442da803f040e1a6416180f511362ccc17d874f082e13ec3a783c50d92173201fc0370ea216d41f186990582223c5998067036203142838744806f00fc07a80f9006e0ef43a7803d8d92004430c8698806f0074038803d007e03e407a85b500d601cc04986ab1666082c47985ad0d3200dc222407380d6007401f80f9089201cc2db874e80e7019c3a5801d007a00fc07a844900a201cc39f891f03f608c4150874e80e7019c23b88d1079e1a6410387ae80d721a400e85330b8200fc07c80e70d36112439f874f0b6e0e7451684570ade12bc25b806b012a15542be406b8b6a1aac5388b32807b1d1401f8105018a04fc01e82ef017d00f601f801d01ce029407a88f30d321d3c039808b020a00fc3a2801d018a04fc3a8874b01f21a6c22485b700a214d40af873f082a00f403540bf8ea200fc00e80c50e9603e407a869b08920bac3a786510b6e02fc29b815e80e700fc3a280c501f201cc04940c581f203d4073801d08920344036854d0afe228c028869903e602d4062822e81a311241d2873f12c61602052c7450b6a10043a84073803a1d1420f8449020a04fc3a587510b6a2ac42d582a7010a017e26f8598807f01cc43e82f7041600fc37d805f0faa029201fc03f01a1029600e8449023e046c036847a807f0074039887d007e1a6416182fb0b6a01c201fc01d00e6150c17b81fb00c2046c09084770e7e03ec2da82fb0b4e03f458a80a5007e247c3a5403f872207cc01f40fd8b6a14e400e839d02d617442b7852081f7007424e85430d361cec3a885df096a280c58a818b0ae615c40a7852280bf1bec02f8b9301261a6421680fc81a3129c3a2407380e61aac254805e80e70074038c9ad0ea1007600e80fb0b76034423880710096083c44788cd00e60dc2038c01d024601dc16188cd041601c20a0c74516ba1d42091c077003a03ec2dd812308ce05dc068846d016e223c0a1869507ce0504268868917121aaa0a1c01d01f601ca0a0c4a7016d048e00e85ad086216ec07d888f0b4a1b04039c06100ee0c6c5c0807281a301dc068817b167a01ca068c077003a03ec091898700da019c1a188e90416083c0a18092816f01dc00e85bb01f611bc05b834311d2082c107814102d2024c068814382ee012c4c1414180ce06c409140b7803a11bc07d8b2480ef00742dd80fb11f216b403b846f068611844c384cb03622c5203bc01d01f60bdc10585bb131a2f1444780b7094e01dc34c8b930df501de03b801d01f6150c29a84df05ee07ec28e88f90b5a147c1cd890b08e200e405b83790aaa269c1b48b7315aa10840ea85f10bd902de00e88f90b5a01dc07d85430a6a137c17b81fb00e62f1440284fb0a3e0e6c4858471020a04fc10585bb131a223c34a87450fca2e4c0a0870a80ef01dc00e80fb0a86201417b820b11f216ac036840308e21f541a18609174d01de039801d01f6150c5e2880505ee082c2dd898d111e129434a874517261c2c0a081b480e700742dd80fb111e003c03986a9058623344c68ae30416083c238804b00e101ce00780730e721a8c2dd80fb004a018408d812108de11c423687710eee01dc0458091041605a458a82a704de08a411881d103e614cc3be8379059e108412f4077801e03ec030812108da1ddc2378b93172101ce2dd80fb111e003c15d856111d622ec1058ae308e2012c0388ad90d5101c607d84310ff20334561816f092204da02fcb890df500760c685b500be0074160820702861fb412389b080bf017c0c685b500e20f8c0a187d10fda08bc2c7822880e301c40e187e9044e017c039836f004a083c0388077016e2b643a340b7838608843f44077831a2ccc044805f00e61f4405b407380be070c0c68013058603d41118b331136019c03b83df026e01cc42d8397016f1f243f6407380be070c0c682c31666019c03b83ef0b6a03d417d821d043217343f6407180be070c0c685b50e5601c416183e31666019c149807700e607440f4821e80ef004c1ca8859073101ce1f080770bc501c602f87d106de1cac0c681430fda017c01d818d001e1de414a80410d3a01c43868141048101c614a8233038a1f543f9858d016d017e0c685b50396) (ReplayFast.packedGroup 6 0xc8c0e3cb0305620a143a0413d827a071a039c429085a023c1d284f500e507b600987368043152c52d401b86620ac424d801a802f008400b801f06e1073e0e086f0839720a400a41c983da00520e1c39d0ef1027e1a882850cbe113c251870e812f027c04b418188f211cc0c041b58d36113439c41b18652172442683531386121433341af8e9614ec39f41a18936065e1928660831b0ac4198830283170fdc107851483031d140bbc1c10db505ae14c801482c70dbc286415f90e621245444135885204d2076c39d0d6a115c21180ed0a45056e2348840829f0994100414180fe2c9c2fd862e826b11a43cd40a9882202a206ec2ab06620c12061c1e300e502ce3ed89ed0ebd021e15488bf060a08dc2e489b90592030c24581d70bcd01962228447085211fa00ac01500ca1ca2017c181067200ba00dc583117d00560438723002a1c640a0801b0e39021e3998087028204d2043c0150e32021c06e80b305a503760a0871d095227ea043c473002a1c640a0871d0952021a059c5ad145202ca043c6f913c6037200ac0150e6a050438e85d50e65005600a871b058a021c40941438aca0b243d684fd165610ba075c47308b900661a78018805f03ac0ad84b902c500ae1bf802f0056044a0a0c0150e361a5c2264139838204fa06ec71905b61c643c580dc823722a408d401b8e66006c09c872b08520b1425486f913f6111443982db0f161f4209cc0150e3627b42ea8734803703ec3958733002a1c6c00d86d902720ba44158734827304d439940fb885211a422040b3857a264200dc7330d2e005438d8b450e56006c39780b305520b240ea853b0aca13f43a440b3968a1cac00a871b0e3202cc07d87348167005438d86970baa113438e401b87562d141d2872b00361c6409c8735084a050423a883f01661b120a0c39d0a7213ec38f84b10cdd04e600a871b01f727b423a83c28037005438d83ab168a0e943958105086a1c7c34b801b02721cd4212839d102a204c5b4802d01f504e600a871b0e3e1a5c4f68885026b176438e401b968a0eac1d28135003612a423a8441088e21bc2cf838f0b12249209ac4fb168a1cac38f84a3024720dc27640fd811a174207dc60b03760592068c4370b31021e00a871b0e320aa438f86970176205a032c065086e021c38c80d3002a1c6c15482c9093e1c7c34b85990aae1162058c2b51611021e03280870e3a005438d871f0d2e0ac412d843711b5021e25586f913c62944495406581a21594397873301621b6400a871b00ca021c2a588b9036e020c33a406581a2159403240d181f610d4058849f0e3e13b427d813f01a21c7207dc4a50e6a174c39940b1820a03440584065802a1c6c3978065010f204c38c4065810e17fa00ac01500ca0346068873281bb23f438c40d1894a1762032c733002a019438c8a450df202fe25485d880cb02fc032873506360aac38f86970391021610782d50109019639980bf0e6a0054394834d10ce118c032872301a2164c39540d1802a16ec4c688f30bb21c7c34b826905c61cba032c015069a219c3998463001e1b642a785d901a21cac2dd898d11e619d440b8a9d00ca223439740d1940612d42b785550ae6164420384d7093606444e18724818f0b34107855105f102fe05f8732818b205c0e88612817f175400a407f8a36147c133820080bf249c34282ad0c6d01361648a73055a0abc0188a82802b1c74026871f0d2e0aac03f872916ba02c40e08735003a112420f80bf09f6017c39182750a7610ec21082c901ba09840af81d10df2188c1078037002a08a404a81a317120a0409280e706ae11ec4648157032d017e058801d009a0aac20f82c903a2017c2dc40bf80fe1ca4058801d08921c740268b5d0e6a16d439780bf00da15342bf88a300a21f0423c84a7102e1be40e88a7f045e19d410580b50fe502fe397807f0e5202c400e8449009a0aac38f86970e460e942c082c9104a2e3406f80be80ff0134155871f0d2e01fc36c801d0892031c39783730e460e942c082cb073a0b2401680c4818f013406880c70e45034638f869704d213a2063c04d00da11dc0b387330f9a205a062cb69017f12640b2407f809a0aac162871f0d2e0c5403f8723018a0b240e8824b017e1cba062c72308e60314393872e818b1c7c48d8788817f0b240ea82cb0dd2126c300848080ff205c15582cb01aa1be438f8697019e035c05f87210e5e178447781b9037a19d413c842d024e01fa05fc1d10e3e1a5c134849b0e5e17842ff81bb09ce1e9c29c851c809b1c7438f804d017e1b640628323136a17242e38823090a155424a40c5809a1ca438c8735014e0c5c45a40bf8e3a1c640268729116a02fc39a80a7062d02fe38c82bb05ae021c394871905761464395871f09f6180405f8323135a172425d8494817f20bc21682bb0e260b5a059c1e713f101ce27882a480e311dc178404d8e321c7421a80b1009a2d7439a87cb017e0d143558b2900e60bbc1038abf0cea2acc5cb88d702360744238872f0166083c10e805100e20f2a039c71d086a2d7439a85b501620f8c3e588fd00e502fe38e843516ba1cd42da80b105760bec07a8ad913a501ce3e48732809b1c6439180b1086a0aec38e801d08920e945bc873515622ccc56c8067018a2acc33a820702720854039804d132602fc11f40c591fa))) (q (ReplayFast.packedGroup 6 0x3ec084c17f031e1ef436987ef074a160429c839d106e0ecc084857c815b041412c87e505d60754400854b15561d4440a881303a2041c44c80ac84b320045024251857e09620eac52703aa12a425287170fca249c17a87831622126c3d486d305e2205c22c85650ffa09bc3d486d305e207362a5829f04ea072408c8263071e257c128822f083207342c842f590760752143c5690b160a1a178c5690b1616ba0eac1d5131e1f920eac2f303aa1ea4369866283ab0bc43fe81d50f7a1ea436985d90f060d5c54580fb0fde0d4c12e8927102e241c0e8845f00be0592178c2f105e717643c142f183aa1ef41ab835312021ea436982f1044b097408989d100ae06aa0eac4350f521b4c1d582eb0ffa153c1128449078e14d426f8927009a07440ea81db03b217940d68649073e20f428f422585d61ff423984110f520894178c0d50f110896409876b05a2044c0e881d900a606b41e7822504590bbe166847c85d711cc208854907122e0c075875d11a62b4c02883ec85d3249c5b185f2843b15bc10e42cf82660512152c01d0ec10a862ac82788183030430342998a6a137c14c429b83aa076c26f853516e60abc3c985e50c721a04315814f05330d441a98a7d013a29ba0a7c8df029e147211ec4f7047a158a0f2c7530ebe070436e407d80fa08c20e7c1e5039e0b6214bc64d0dc50a560478440839f07a40474021839e1df200ac021002905c60b88014838b071400a4293913a0052148c7c3002909161228aa281b3036400a427b84f60052145c57700290a26247801483cb079400a427d8ce2005213ac465002909be512801484db295c00a426b913e0052132c29b0029098e279801484bf2e7400a42599226005212ac9990029094e441801484a30a5c00a424f8f3e0052126c8350029091e452801480eb01d400a4243849e005211ec23d002901e603c801484830a4400a423184a6005203dc07b002908be1288014844f095400a41f5848a0c5a0f5c1eb0029077e0ef801483d307d400a41ad852a00520b0c1e900290466188801482170c4c00a40a7861a005201ec2ad0a49008e01e87150952029c011876902321d3c13d88d702150466053800f0dea00f448d87148047029c0b0874f11c60c3400a856b0ff607c408c861505ae0afc3c383910045058608c80a7007a1c5440980d50dea028c07385d7117e200a053c781004e1d3c05388e282331f8c01e84ab0e29029e3c080270e9e1b3c05381e9089a1892053c317007b04ec01e8781004e1d3c47189e902321eac3b4403d807a089c3a7403d814e134c0d6803d100604ec117801502c20c443b48147024e0372117c7a5047d05861a6801510ce0c441b1814d00ea1ac201ec03d131e1bd2053c1610f02009c053874e82c30584118830f0d9e1e9401e822f0de908fe2b482a309121252118c161007a1bd43d286cf11c608be3a7816d855605b20b0c34d02c20054433831106c60d0403a814c82c300f437a81610e9e009c3c086d1035a06a42fa8015062200f437a80270f020a2c3d286cf002a205c24d892708b228f42b284050ff505860b080a7807a1bd436781c10fc6029c2268768842b0aa4164849b0596074c374870e82db0b24412869103a6075c3ba4119804e1d3c01e86f503821f8c09d86cf062627a438182151005021e1988086807b00f43c0800f0ed206940b6822f0e9e08c400a83110e120c6c08d868b0232019c3f1834109a6028a118c03d0f02003c3b4822f0e9e0aa40b6810502761e9436782310efe262c3f1847708da20cc16487bb074a1fb43fd81d703a627b4305880301622da40fd839d06ca140a118c22f0e9e00f43c0800f0ed20aa40d2816d0f4a1b3c23a823e845f00f40b0c2270f0100f63d286cf004e1d3c52b8015007a08bc013874f14ae00540b081f112ad0586013892f0e9d00f6013874f02da11d43f1803d101e1da44018a7f138a24ba01ec16d08ea1f8c23787ed083e069c44b87bb004e1d3c52b8015020a04ec3d286cf101e0c9424f8569007a1ad412d403d8cfa058401e416d84621fec0b6874f010607c436282d70fc60af401184a500c21f4a0b6c0270f0206940b6811e847f1f8c3bf823b8d1600520b6c0270f02039c0b68311002a009c3c0800f0ed204ec3b788bf065e200c2eb87a51316126c34882a30c3a2aea0b6c0270f02003c3b480e7034a1dbc18d8363028e05b41ed42318476069c08f80e70462009c3c0800f0ed20aa411f8833002a1dbc18d8708847f009c3c083110ad60052118c23b034e0494033806109f61d3c2fe87e30d9e08c4187878102721134401876913be2cca11dc4a50fc608ec2fe874e847712943f1823b0ed2009c3c08a5501ce1dbc18d823f09c6005211fc3110e1108ee00782f1046f1e04013874e846321cc461422f83421da2113c30f11c5088e00e875284430da41b6851e843f1b5c077870c815724b40558442843b07ec0aa40c782fa1b7a042c085018d07de12c81aa832b07dc00a417d82fa1a3c370849b032a19641a784d50b9106561a88357032a135437385550b8908660c484eb0ef6196c1ab417d8d1e1b840c4817d064619f42e4418995420cac4fb417d8cb2128c10c801510ea1a3c370817d0312113c29186f50cee15942aa86f10b8a12fc5128577106e1b9210cc56b0de21a3c10a86dd0dc204f446b86da842b) (q (ReplayFast.packedGroup 6 0x28740e741878856201a0a6c14d003105ae07f8429074203320b2c77d02721f7a08cc1b50e6d03ce18e81c681b7137426f851281a3069c00c40ad8232006203ec0d100fa008c2ec80ac816f0e2419d842d143502c60f18204815b02b43c1407d90021d443d486d300fa218c00c84a50fca02b43c181a5111609a43de40ad815a1b4c226407d8bba1ff43d486d310021d4405684a50fca0aa416481d10046152c07982cb005a0b7414f8619046608ac03381fb01620bc413181cd152607fc03e40ad816e2ce4400875102ca1e0c3b580ad0dee00740b58449074a061c3fe858101b6008c3b5854b00222aac33c418790021d4405b816b0f7a1ea4369826882d71dac05686f710021d4405b87a90da60dcc3cb87fc82cb1dac00780d0827b0c6c231412d8b020e94224801d031501ce2c082df041e016c166853f11ba01ca05bc0b701a31bdc056c0ad004502de40087510ed60aac09687fd016e0dcc44b87e5034e206400c40b78ed6003c3c1812d0ffa20043a880b708921b4c3de83a50b0203443f284751062110406d827105c504b640087510f521b4c43180190e42069c44b87bc814b1b2c092811f00ce1faa03bc0d500331c54349870100ee1c4407886fb0ad60584349870100ee1c44052871701e21bec00c856b02d627ec129822f0dfa08d40c640f18556050a070c81701571eb42f940a7902e1a4415181d703a6125409685f080ef01dc0d9801880ef02ac382807709f60064145823b0a72029c3808693104a205c155849b005a03841fd85e10b3206ec0b2851d0182155424940e1805a002c05e81dd054218a42d740c5847209e2055c0770392029c125870a80ef01dc38680ab0e2e031437d870111ae006c37e40c5814e1c2c21487010d26060c5a186d681571c54052c5d5003101de03b87050ad2126c3808715014a1bf405584b5128e2bb2055c71503aa0062052c0191122075203bc4490032029c38580770dfa029437d80ab043e0ac438a82e703f620b2055c38908ee225405540a5814e1c2c3808693042a205443f86d680ef029c38583890e021a4c03b86d7014a060c37d40a5814e1c2c052892f03f2023c22240a583ce276203bc00f003301dc00c856b0e2101de03b80a70e160064388813d018a07440528a40818b01dc37f8693125e038203bc6fb00ee1a4c38080190e2217cc09e8535014e09a43d6804c80ef1bec03b80190e2215940538701092901de03b80190e2204f426f8535014e1c2c3498485090e16641638889009a0ddc35a844708d21c3203bc6ff00321c4409e84df0a6a1c04349881305960b442b286fd0b2e0ab415781db04c2179438a829b0c7216bc308862b053201fc18d832d0736061c36b80f100ee01ac0624187827a006438886ff10261c0416882cb0aca0a6c34982af04c218e414c853d03121acc450415f8b8e172424287a6818b2ddc22a401982be1bf406286fb0032072437f80a70e1613ec09e87010d261c54137854b12be09d4382804b0a162b5c1c884dd09e20dd405c8825102e017401687170bc206ec4368b0b0e19057e06281950df5031637f88d70dfa1a4c226401980321bec0f881f505b5027e5db8494803303141bb87010dfe04f400c87150ad21a4c0c387050432020436b809f014e1c2c0af846d0e1a2ddc46382ab0e9a1d02062c0a7018a1c2a0c3c0a70e160e24062409f80321bfc053870b027a1c0434985390e0a0ed436b892703261d8c06b828680331bfc3808693013e00641a881870c2e0c7c3594187814e1c5438586d708ea057e2a580a70e162ec441f868909e2078c437878e82af187c0a9c61707f9027e37f87010d260d4c1ab832105060a14227869080331bfc053813d0e161c043498019069e1bf404f817f02a6055c36b8805076a16c204fc2831182185c04f413d82be1bec09e818703b21c440e885fe830f205c37d413d82be1bec40b813d0dfa1bfc0af81870df504f610781d10e2a0b940d6822a80bb017409e415f8dfe057c0fa825884b710a440d42598e2a1a4c14880e1889a1bf2053c0a70dfe070436b80e10e2a1a4c5bc871704b2096c37e425985ca083c413803683ab175438b41b38bb21c520cac6ff030f1c0434987e081c3029c37f81c10dae1c0434980e10ad61c5438885cb0df6020c2a581b711721a22070c7010c36029c37f869301a21bec24f81c10572061c1538597056e0ac437e80e1036610ec01688890e22065416b41b3804a0ddc1be8711032a143c55989d906e9038637d849f0e021a4c38385eb0aca183c38880e1032a217421d8ab307a61a220c3c0a70dfe070436b870102a216642bc841f06360c743868bc50df9034624f82ab0596034c06f83fb01a1029e0d981870df61c040ea80a70ad61c4412c81310dfa24bc0f381f90d1109660c386fb03aa029c2b580830e2107560c386fb03aa1c442b581870477097c37d41d590e221244d4868883671c5c2ea8714830f10d415583b1094a06cc11d87010d26172a084c1bf09c21782056c1090ffa075405681870e2e064c3c187a90da620043a884a50fca05b413781cc821302b43d486d310020ba43a840ad815a1ff40ea88010ea217643c181850f521e22056c2f303aa02b43b582590fca0bac2a58aab05ea078c047844108d211141bb810885eb02b43b5854b03aa09643f282eb05ea2aa428642f586ee) (ReplayFast.packedGroup 6 0x13a03ec5d700f906fe1a2807c83770d1c03e41b9899a01f20dbc5cf00f906c62bd807c811b023403e41ab8baa01f20cfc36500f906762df807c82ff16f403e41738b6601f20b5c5b500f903b65ba80ec82cf11d4458415f8582084a0acc4890e0d054e161816a82130db4084413f8b3e252a09cc54b036d00462a58010825f152c3774121801e2b2a083c1f3120903662dd898c81af04e401240b796ba009205ac0250eed01de57080b6804f02d44938193008603f43b180d705e212a400c81c1004a01dc27d8105069a009c299881703a21784288895d0a1606e41c4839115ae168c2d4836f10de04cc23f8497099a1772013c077016a249c0c9804301fa1d8c06b82f1004e098c49380b501fa064c021876301ae036416482ad0bca18ac03b84fb09360bc44118a5f0f4e165440a825d0c41036601380b5124e064c02180fd0ec6035c03b81d108be036427384e50bd216ba06cc0b5124e064c021849b01fa1d8c06b82f100ee009c0e8845f09f617840dd87a70a3902d60e0802500ee041c41240a1898e01f203bc07712021e74363866300ef02d40e080770d8e1e7405089270556271c412881701ae17840de8309091212b4097861d0cd9028603b86c70f3a1d8c06b892703260d5c411825d093602d43df82ab102e0c742f08153037a06fc04c80a1061216640ac8110816b02d406c86c7030a03541ab890d04ba0b44089822513a200a404c83f881b302d43ce86c70cc502d60c28357030a0354486825d1446044c4e889b3039902060228047127a1a7a02cc4a5004b00940bf403783fe08c2012c0250dd6067406c81210d2a0094375803703922acc01b81c902be064c0b9813f00fa1e4435d874500b20aac1ab84e70f7e0d4c40b831f037a02d43d8854d01020e1c2cc82790aa606ac3ab841d024e028425784f88243009437580370372048446b8059806e13ec3c886bb0e8a0aac16580d7019e0162090c0250dd600dc3c886bb0cc6235c3a240d9804a00dc46b803703e6057c375819302e61e4435d87450556198c1ab82cb077201e43df8353063e02d43d8838d142502d629c80230a9614440d5837701322af2012c15f02e600dc3c886bb003a112405a85ab054e0aec16182c10e8a1a5401281f300c2182416587b108f60e74090816716d20bb432a80d9045102d60af834d027e01f42da8173006e2ccc0cf831b016a06c434a80f5103a2e2400c41b19666019c2da820703c626c426d40b5806e05cc0af813f00fa16d4599819f06362ac400e844900a202d440e847b00321f54597419f803a112402882f911e60bec0fd80e701ea1a540cf80b50f61067609f824500f905ce09f807d02e6008c01b82df00b604fc03e87910d7621ec131843d03f61d7c5818285048a1bac193852f0339062603e81738ba6008a01bc7df0ad600da0afc023027e073a01bc7df02be1bac01b8023027e01f40d8817303121d7a0b9c1ad09be00740b9869500c207ac114829303f621b43d841738b6a077c160820716e205cc06c41b1804604fc03e81890ebe16d400e82c307c62ccc0fd85d30952247c00c82650f61062609f807d03121d1413687c70ba506263c886bb0fc100de0af86eb027e01f401b817f8fae1d7a044c1ad05ca05c201bc365041e00dc1f1808900ce0954144869482bf008c3ef80770e8a04fc03e85d302bb12a40abc26d003104fe0ae88cf02ae17041a685dd027d055e3c88188827f05fc0ae86bb0f2204fc0af81570c2e14f20abc6bb0f2204fc0af815706a505fe09f818f0cb1055e486817f02ad057e3a284fb0f221aec0af88d70ebd057e19481b102bd06763a281f1033a06dc22f419d8e8a020c45c8694827f1aec09f844d0ebd04fe0be8b05027e1e440c486bb0ad20a1400e86411375057609f83230f221aec1a98189031e05fc0d58350827f0c8c3c8813f09f6057a083c0d5019e035c1a682c5046e03f40e0810501d603ec1d2815d02f6063c0bf810703aa07640ed81e7058e07742f48275037206fc1c88297165617a40dc8391011e06ec49e81bf003211642a98ad712120b3c256819f00ea19ac3ac8439033a1e620eec077038207720f3c0fd00ee070452681dd8cd219ec25683d70ad9076e22f842503a201f4526853d13ed076602480470d7e1abc22a819f0b2e130a0eac0d501fa070411f415d81fa0d5c1a9804304ba05740888099138e054a0aec353020a0d34162823701d60d5c12e804301fa05740a98095050a09d41c8806f048d054e0a981aa81d703ac2398389082215245c188d3002e19cc2d488e081fb0db41b58b1680ef07041a681d50d4e0d9c3c887a500ee208c0c98357050209742b580fd03b21e1429d822514e60b1c4df40fd86361e941b583690f2a2dec22a8451101201f407384af0eaa16d40ed80fd0b4e0c020edc3d5001a14d45af822111be1a1c10041d986ce11ac0ec853511122d7c11081d10ade07ec2a78591045a101c2ee83bb09ae16cc51a41d988d610a410186c307460ea425780e709ae0444203897283ab01dc0c9804305d101de1558076839b02640d54077937e0aac16581cd00ed073e2e9807c839b04ec0e081b5836a0b220e3c07d0ba608da0dac56509fa2cac24a41b3899201f20d3c5d90ff5065603e85d50ff5063615581950fbe05940c6800f0ec9065657d82ca831b1e74098418b8882)))) (q (q (ReplayFast.packedGroup 6 0x26fc055400180020024029c6db0093058402f40098d1e1b8413440018952055c21a8023035a034c06e800106d2001c006836706da1d541d9814100a60102000c5f304d217e430680490002002459380e30a020b4206ec2a911ca26fc134405f8d1e24bc02f40d38d3611340f640a78312029c01040cf855218ea053c15d014e1ce205dc47700da153c34e8859088e02be45587d0814f1db435180e0814701ec0a2407d8a6a137c5b9885306d2001c006836702821e1203dc10b05a500961d280390049017e22686dc80bb1db415581b4804b083c0e64021804a12a401280210e96017403d805f00ba2794010874b0efa059401384730de201b448c87fb00d60f44028838b059a083c2a28a8701f20bf202fc05d00421d2c012805f0efa01ee007891b0de1017e3db805d13ca00843a580250f3a1b1c01386f1003a29d425187fb00be15a421787f707fd017e0d687a709da171c41b813c80bb1d944f281a70175009603d802500421d2c3ce86c700fa01743be800f00bd017603e805d004a1e74363821880fb0094010874b0f3a1b1c2e580a680bf060c378405d80f60094010874b0f3a1b1c02e800f02da1bc202ec05d0fbe01ec010874b004a1e74363877d004e1bc400e85690ff6067c02f888b0f6e0e74412881705462da40eb81d302b1017e012805f0efa15a43ce86c702f60d5c1a982850e99017e03d816b00421d2c03e877d00be009c37880d108ea287405281bf01a501ee0128765015e01ec010874b004a028c37880270efa17644ab40a3815e1d9405d80cf133e028a067c0af0042063205dc0210e961e7436388850ef9029e2b480a6815f00940ca877d13ca1d943ce80f280bf1f7c02ec0210e9600943ce86c70b950096010874b00ba009c37880250f3a1b1c02f88850eca0074501849b0f4d017e010874b00ba009c378805f034606640498201037e205c0e88b15022a071202fc0210e96017401386f1004a0164100805f00ba0084012805904021fec3a580270de21e7440b849b03a206b444581e702461eda02fc7e916a6146202ec05d0efa0094010874b0f3a1b1c15580af034a0d840d4819b0de2024c12b81d905920b2c24d81d1005a02ec067876500be04243d381e70f922eac28e40af8efa0174010874b015a05340a38075024e03743b286b1049d01760ca877c804b00843a5879d0d8e037c02e80210e96037c01386f1004a11d450e80d1015e08040b580d396da1a92057c0210e96009c37880d1036e000c10081bb037e02bc049402580421d2c15580df01a6009206fc1a70ef9034e072876500421d2c01386f10d8e007420f85990596037c069849f02120b22072c2dd040101ee010874b0f3a1b1c043403f80f60532002c00500160392010c0210efa069c09b8765007e22d209bc0210efa069c010877d0f3a12a43fd801b035500fe010877d0952076a010c021007e12ac012403f804200fc3788185026e241c3b2413782de00fc09b802103d60d3455f816b10a21a0c09d884882df008425480fa807f04dc01087c5088a110423b8475007e207c3b2403f85762afc0b5892f072a05e41ef80f510b600fc17d4137804204dc37887c5105d04de0f580210f3a1b1c42184a3121a0cb433340f38d8e068201fc16f026d008601f86f103d61e74363802100e3064c411849b06ae09741908569050a148a010c34d007e00840f5879d0ff615a424a84851376073a01fc18100e203cc01f876482f307bc0f08682807f0b5c56c81e10d0603d41f1803f0436045c4b840f383d61b1c0794071869a07ac363807102ca05ac0bc40718b3e07ac3ce86c7100e01c40b581a10ec901c62cf880703d61b1c0bc8071003a2e54166418183d60aec0c041eb82c21b1c49781f8833f067c04682ab05960b2401681d105ca08240e78569004e1bc43ce86c709360bc405c868300c2112c1fa8764813b080c04e86c70f3a0bbc0f5409d813a1a9c51542038efa1db435180f0812f008c34d873b04061cfc29c839d115e171c2e485710ae6190404b83530bb21ce2101c44900a222bc0358022822f045c0d1816880af015c15e834d038202d408282bf052e0a3c15d820100ae0aec1a681c1016a041415e82bf052e0a3c3c3838b0bde1f44313856b04060d4c1ab83230502073c254810b044d080e0bd818502160532100c6c703f311343b241818d8e05e6079876480af009c02b8145159a1cda0a2c69b0899015e01381450d361cec1a681c1016a0c7c4e3817909360a3c3c3874b06ee0e2c2b2873f035e148c02b8abc82f30d340a28323038d0516013834d038202d42d682a7121a0d4c411817b051e11043c381810c4e05e40a241f78ef2009c3a3407980f205320fac1f103b60b6a0a8cbb90299027615583230cb20d440a88833060602740fb41eb910a1d920c5c10b031505f60be81b3838200920adc1b302e6056a0f3c2e5041e08aa0c6c18d0e95052612d81490d85077614f8462839b0234422401980ea00620bac075029905260ba81cc80c7018c092413b827607d209bc13b026d00660a48018828b051400c414b829600620a3c1470031042e08580188333066400c419b8336006203ac075003101e603c8018835306a400c41a3834600620d2c1a50031076e187801880f701ec00c4133826600620ecc5c109a507562e085dc839b1704268404f8b82) (q (ReplayFast.packedGroup 6 0x4166808502590066000805b05be23740f880830c2a058a009c0130232005e3dc80008027008c05f802310d606ac011801b0bb1002e0fa8000800b13ec000c0010952005a000c0050002075400b4005800a004c005827b01fa1cea005c9cf000b0014005802109be14d45b980f0801700a40008017002602b40ec81dd0d620d740ba40058052004c13d8001002e00bc0ec80190002005c053802b009226e424d802109be0004005801705ba004c056807d0a46124c1ec80950322183c31786b1049e066c58a80e7021a2a9404d8005142201fa00cc013015a090400082cd041e118c172815f155e1ac41ae854700321a62014c013006600bc014886a805f097c34d4029801600bc014802b8aca0082014c0170936008426f800113da01f4249842f091a1914325804100f2166415982b50bd200a41bd8055006a2222014c0210a6a000400b89ed00fa0e7c01582e1111200a4088402f8016005c24d802e80f30244060810c8083005c000819109aa02ea01ac02d022500be0008017005e01f415889f1117e00d42ae855b01d20c2c01fc091116d00d6000801713e2251442a8267096500ce00980ad069a02040718652801700cc00080350042137c00980ad00fa005c01f868f04f61b6c12081d909362c5c02489b90aca181424983d9012a18d4358824f03362c54049800b0082181a005c00b01920312020c20b002e004c0008449171e280c54786e50ade052c3e4824304fd00fe00780338042004c019868f04be03c436d4033806a01040008013002e097c01989ed007e2d143a34033802602b4019403f8042004c0d280ad007e137c1548599083a01e40558ac4808301f404486ea806b025c1668013015a005c000800f0482083c0ec804103ce0b940ee803503be151c358835d0dc6006617e80cb0031025e009825f012e020434d40978026097c04b86dd0db6000400b89ed0dda01f43758021013a09a4372409d802602b400b8001014611ac16a819b035222b41068102812f004c056834d0ca6004c12f8017000227b404e8089012e1d1a04ec001002e27b40448021012e02ac13487b2812f004c0d280ad002e000423680a302a10226067801680fb129400b405d83d20b6200bc00100ba005c06b810901b9017602e801302ad01760848017095602d2024c333153d00e6421809e802f008c0098001004206b4084804908ea01742a7806d00d60f441cd8377070a022401c809d10de005a01cc04900ba008c0098109007201f413580d28113137c29a888903a22dfc116407d88ea01b41e88385002609ac000873901c2027443789a080bb00e40248475004601742fe800102ce0e9404482e500fa03941948b01043a171a044c0010042137c29a8b730112039428b8795110902260f687470652025a03ec00103da1cec321405d8072012423a81090bfa03ca01cc04908ea004c01181ad0072153c036829310b202bc1e8403980920074224801304fa0b7423a8109004600841d280db00ba07b401c82e5011214c414a4039803a0b740828001004200e44a3807d123e1f9c02382670b8619f202ec021003a11241d280db08ea1dc405282570416017417283a702a9017600080210a761a8c3b68475073a251c28d813f0ae2190442788c6809300040848013004606b4063805d082211cc2a78115021e048c00080130091048e000877907821d4a087c54f08e6104400080c7002606b40878049809226d40c540498002012419485c70ade1642087c00100420f1c26f844908e6004c21a875301c21ce40c583310562043a070c7530eda008429a84df16e6038206ec0210eda1a8c078873880bb000408480c70026045402e80dd00ae01ee091807a81e71a8c010876d0e7203843a940dd81ba000202ec43500b903be3b887790ea60e743f380ef01e5048e4da80dd81ba1d4a02ec05d023104560848023022a004c148843500ba000439c873b1455045607d80210a6a000426f80c716e610d4009805d04fa008400081f7022a1ce439d818f154226ec2b2864080bb00040638021004e246c02e41158cb21ce2087c599066a0c142e481290256180a084c5d9004503ce22b85c314b1039601087550d3e03c2071c02101c30aa40a140cf8046004c25280b50132033c12f8744819f1e4435d8021019e09a43d840cf8002035c010854f00da033a06cc0d915e62b0a06fc277009d0026004873881bb0f0409a877881770cdc2e440ab834a222a053c0210a6a1ae40d740a382921b0c24881468133003c3af405f8356008a000c02303560002029c2bd06dd0136357878503420092024c6dd004e1cda012c759004a112400e40018002004e2b580208013004c08c4001814e00040e081890326015c0138021004612a403d869b0e76002439b804909be14d452f83530aca126c2f989c714fa1834316848d0a4619fc04c814f000a044a024c16b038202d401382e5011a083c08781550b520124590873e80930e6c013873b0d36064c29d87a106a6159424d89c70fb10026013805701450006053818900420004026804900121b6a026c4a902ae034c004c4ff102d000602c8001001210d4029868f0dc202ac0264009804600042548435035a055c069800900be1e1405d875480bf17cc306805f03a213f43d680810d5e2dcc2dc405f8592013416882af16c10026154881511ca) (ReplayFast.packedGroup 6 0x8c00b800b005e00cc07880388017001400c800b00b2003a005c005001e0084005868f0db6205c00d88248043002c00c80270e761a6c038400b800a002c007c029038d002e2548013086a00a400780210096056c00586e10dca1bb4009839d106e027a005c0050026003c010800b0052012c0ad81f7046e00d60098539007d003e0028237005200cc08a80bf017602bc0078034803300143c08029039e001405980050f0200a400c81ce807b027422240198952001400c87810066001436f804101e200bc0878039805202ac024803580fa04ac0514019800a1e0400c80290952073a00cc0050dbe00d405a8781006602fc00c8377118a1ce201ac0050f0200a40198115017e02ec057800f00aa01f405185a30b52000409581330142125a014c023000a00a401c817d0eda02d409880c903c9006601a810b003100e6002802901e200cc0178039018e00b421a803d0ad201240518483019201140c2890d06ae010c194832d0eaa199a022c9cf092900f600280c70072015c01680eb005209f403d4039800a00b40758029018e00cc0098005005e015426e80c901f603ba014c005018e00a405a898f01ad00a60028013018e00b4075800b086a00f40228029004e2a8439d869b0ad203ec0fb839d00720a1432080ec8053001400980eb0016011421a876d0d461ce42b480fb03ee0e745db8029013d01160028013006603ac0058539009602fc00a8115035a003c1bb807d00aa0dbc26e808b03ee2e2c1d7886c808300143b686a303061ce201ec00500b6004c00280c7005a03ac0058539086a00f40fb839d007e046401385690ea61db449b809e807f004c05f8811012500f607d802d800a0752005c0050e7e009c3b84005821212a400580048057004c022804706be1aba014c0d50051001601180050bb1007e04680f28037075c07e82f1017a0a8a002c05f094a0012007c04103be0152002c01b000a003c011801f053e1aec3c887450dd6060c069802a803f12a4009801b000a003c016802300660a7c090803d007e2e3c067804f003e1afa027c2ab003e26fc0b686ec803f0aac16481d1025210a4032844500fe1b341b780ff003e04cc066403f8dca1e143578182807b004c08a80bf012604a403e806f009e21e2016c0130066008c14f80cf000a012c39f8b8f0e8e036434c80c1012a16ac36a401b80361d1404b8005095202b4120802b822a00cc039401b895200ac00d82ab005a02b401e87550d3e0b2c15182c9017a075c178403d939e0204043402d80460a7c01981a5069a194c578831b0a5e07ec4bc822a805712a400d8023006600ac15589bf0102060c0028081137e0b240e881d703a60b2c305805501720194000401b89521cdc39d801a8057004c14f8005015a02fc08a822700fa08bc03a81ff00de08b2002c005004500a653a803d059500162ec84a9000900860158473088d0016084800b000a12940d2802105ba02640158477143624e4031811f024a16b404780f900d22ca410886b105f1008601181a500ee01b43a2875f03560cc408d4019824e16ac020805d06e900162528017000a076c45a87910ebe006c0d587e2800b005c37586bb0f221d140c180ad000a205c0e880290482032c04d80cf045e0a74115869504e62362002c0130dd61d1435d879103061d7c1548817104a275c24d8927005a00141fd81fd037a17dc49e803f0611005e061802b01ca1114044808e8027005c00c8013020201b4071401381b6062400980210165036e009817d004202d439c898f018d00860108019802e006203cc7530eda1a8c03c40d782ee1ce203cc2a90efd016e05a817d018e07944a087388033016c00c818880b7005c03c801300b21d4c39c82a90d461db405a805b0efe036c08a805481a712a4056407980f2017a059c4a5016901e600b8013016601e408940b3894a02ca03cc01300f2025e25484a50f221aec043875e80f31cdc1a5805b0b360b943a740198026273c00c874502621cda039c04907e6089a009c013059a083c08180db01a6035c03980970abe0b3402d810d00f204b41d2406580fa0192096c1530145004e4e78012806700cc011412b811e067443783e708fe04cc0dc84968027004c00cc4c501a5004e00c80128003221c00040eb81d60002080c101000104a64af8000824f0944000412390420002039c073000101de03b8000816302c400041158392000200ac0150001044e145800082232a4c000401180220002061c0c30001043e1248000821b085c000410782720002081c3e5000103ce3c7800081e304bc0004005800a1782074c8ef0001039e171800081cb092c000408381060002071c57f0001038630c800081bb0ed400040db85be000206bc5810001034e2ff800080b7016c00040cf8a0a0002065c1070001032646b8000818b001433740c1958e000205fc275000102ee1378000815f257400040ab91720002053c587000102965a6800081472b5c000409d95ca000204dc8930001025e27a8000812b23740004093848e0002048c50d000102360f18000811307cc0004085800a0e0a03fc38f000101f61c8800080f3142400040558a160002024c511000101062788000806b072c00040338a960002017c1f1000100ae1c48000805315340004013802600a40158237000202341f2402b94561ce2014c0130043))) (q (ReplayFast.packedGroup 4 0x18401d8037045900362528009800e001405a40078012002c0038475001a02340448294801b001411b80330016001c0c38475025203cc051885e800f001c004c0130016008c0418107005e00cc000812300a60242003c017003200b4002800b001e004c2b4849b0046029c21a80090066006c00f853900420e740158025004e16bc003800d06ce0db40a040278c8a17e401380310109009e00783b3164e075c453402580260e7429c8a17064a06841b38b5f118e2baa010c00b054a1afc3ca8196803f0134005401b8026002c053804b02e610a423680a501ee21bc2218001003e0dba00cc017005a008c00c801b006a002c01180a70d5e1134012401b801600743a386bf0f2a1f843b040198026002c053804b02e610a423680a501ee21bc221836f014606c40bf823c802f001401680230e7200cc00b84a90026001400580dd0ee214e4351876d00321de41ce801b0ea605ac008803d01d20a5407383770d9a045c07a8b550765006e40a881303ae2da417840198026001400580dd009611240b9842908da088c05280f710de205400081d101e5005e0058005002603743b88539001600140098115006602bc08889a1090603743b8876d168a070c062400f820a002e002800b0032003c0d9868f019211340f2400f801e00a40c4400f8952) (q (ReplayFast.packedGroup 3 0x2e4011800d002a03d4161801d0892014403587710022073c00280130012003c1ce82dd0eda251c25e8959146e1d6a00ac00500121ce401180790012002c0d6824d09560342008c009001606b400a8093049a019c0b440038046000c0038059016e073a001c00300460034002800b00660044354806101c20a3436486cb0fb9000e0038003002f016400380b70311000e00281190012001403c80230006002c01981ad017e00440b8836e8007004c0058007004600cc08a81ad017e003400b836f015216440e7801900da11e403580b100a21b2c08e845b00050066003801307e60e4c11883e101bd005e0058013022a) (ReplayFast.packedGroup 1 0x8c0018083005e00cc002800100a9001600581070025000e00380170026001400587390006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480439 : (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) p2480439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h29 h30 h44 h56 h58 h59 h60 h62 h64 h74 h84 h92 h93 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u126 := (R u62 Z3158 62)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4161,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z938 u20 20),(R u101 (R u71 Z1997 71) 101),Z3384⟩,⟨(R u7 Z304 7),Z1182,(R Z2275 u124 124),Z3821⟩,⟨Z538,Z1393,(R u54 Z2560 54),Z3966⟩,⟨Z765,(R Z1735 u38 38),Z2843,(R Z4075 u56 56)⟩⟩,⟨⟨(R u65 Z33 65),(R u84 Z1006 84),(R u57 Z2074 57),Z3470⟩,⟨(R u7 Z344 7),(R u84 Z1227 84),(R u46 Z2336 46),Z3906⟩,⟨(R (R Z596 u74 74) u92 92),(R u29 Z1556 29),(R (R Z2619 u59 59) u179 179),Z4004⟩,⟨Z791,Z1788,(R u121 Z2938 121),Z4093⟩⟩,⟨⟨Z88,(R (R Z1074 u69 69) u93 93),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3613⟩,⟨(R u1 Z396 1),(R u121 Z1276 121),Z2406,Z3924⟩,⟨Z681,Z1588,(R u84 Z2677 84),Z4023⟩,⟨(R u1 Z823 1),Z1858,Z3211,Z4115⟩⟩,⟨⟨(R u84 Z181 84),(R u7 Z1141 7),Z2219,Z3699⟩,⟨Z461,Z1355,(R u57 Z2493 57),Z3946⟩,⟨(R u7 Z725 7),(R u128 Z1652 128),(R u101 Z2745 101),Z4042⟩,⟨(R u84 Z892 84),(R u101 Z1892 101),Z3317,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u84 Z947 84),Z2029,Z3390⟩,⟨(R u71 Z320 71),(R u84 Z1209 84),(R u46 (R u37 Z2285 37) 46),Z3854⟩,⟨Z551,(R (R (R (R u29 Z1472 29) u30 30) u61 61) u157 157),(R (R Z2588 u118 118) u122 122),Z3970⟩,⟨Z772,Z1752,Z2858,Z4081⟩⟩,⟨⟨(R u1 Z38 1),(R (R u84 Z1017 84) u92 92),(R u121 Z2093 121),Z3491⟩,⟨(R u71 Z364 71),(R u57 Z1239 57),(R u62 (R u46 Z2345 46) 62),Z3912⟩,⟨(R u29 Z605 29),Z1560,Z2642,Z4008⟩,⟨Z798,Z1817,(R u121 Z2942 121),Z4101⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z1083 54),Z2170,Z3644⟩,⟨(R u1 Z405 1),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2414,Z3928⟩,⟨(R Z702 u110 110),(R Z1603 u93 93),Z2685,Z4027⟩,⟨(R u65 Z847 65),Z1866,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4119⟩⟩,⟨⟨Z185,(R u7 Z1149 7),Z2250,Z3745⟩,⟨Z496,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2506 57),Z3950⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R u62 (R u54 Z2762 54) 62),(R Z4046 u56 56)⟩,⟨(R u84 Z901 84),(R u101 Z1899 101),Z3322,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z954,Z2054,Z3424⟩,⟨(R u71 Z330 71),(R u84 Z1219 84),(R u101 Z2317 101),Z3896⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1540,(R (R Z2593 u118 118) u122 122),Z3974⟩,⟨Z776,Z1758,(R Z2908 u118 118),Z4085⟩⟩,⟨⟨(R u1 Z45 1),(R (R u84 Z1021 84) u92 92),(R u121 Z2106 121),Z3506⟩,⟨(R u71 Z368 71),(R u57 (R u29 Z1248 29) 57),Z2383,Z3916⟩,⟨Z626,(R u29 Z1566 29),Z2646,Z4012⟩,⟨Z802,(R (R Z1839 u44 44) u164 164),(R u121 Z3036 121),Z4105⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1124 u118 118),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661⟩,⟨Z446,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2432,(R Z3932 u56 56)⟩,⟨(R u7 Z707 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2694 u124 124),Z4033⟩,⟨Z864,Z1870,Z3263,Z4123⟩⟩,⟨⟨Z284,(R u71 Z1165 71),Z2258,Z3753⟩,⟨Z514,Z1385,(R u121 Z2523 121),Z3954⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),Z2817,Z4067⟩,⟨(R u84 Z905 84),(R u101 Z1935 101),Z3327,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z997 84),Z2059,Z3445⟩,⟨(R u7 Z340 7),Z1223,(R u46 Z2330 46),Z3902⟩,⟨Z581,(R (R Z1551 u93 93) u126 126),Z2613,Z3999⟩,⟨Z785,Z1763,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4089⟩⟩,⟨⟨(R u65 Z67 65),(R Z1046 u5 5),(R u46 Z2135 46),Z3547⟩,⟨Z387,(R u57 (R u29 Z1254 29) 57),Z2392,Z3920⟩,⟨(R (R Z651 u69 69) u93 93),Z1572,(R u60 Z2655 60),Z4019⟩,⟨Z811,Z1846,(R u121 Z3040 121),Z4109⟩⟩,⟨⟨(R Z162 u20 20),(R u7 Z1132 7),Z2203,Z3668⟩,⟨Z456,(R (R Z1339 u74 74) u122 122),(R u128 Z2478 128),Z3941⟩,⟨(R u7 Z716 7),(R u128 Z1636 128),(R u54 (R u37 Z2710 37) 54),Z4038⟩,⟨Z882,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u128 Z3310 128),Z4131⟩⟩,⟨⟨Z290,(R u71 Z1172 71),Z2267,Z3773⟩,⟨Z525,(R Z1389 u92 92),Z2537,Z3961⟩,⟨Z754,Z1726,Z2833,Z4071⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),Z3353,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4164 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z940 u20 20),(R u101 (R u71 Z1999 71) 101),Z3385⟩,⟨(R u7 Z306 7),Z1184,Z2276,Z3823⟩,⟨Z541,(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),(R (R Z2565 u58 58) u178 178),Z3967⟩,⟨Z768,(R Z1737 u38 38),Z2850,Z4078⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u84 Z1008 84),(R u57 Z2076 57),Z3471⟩,⟨(R u71 Z361 71),Z1228,(R u62 (R u46 Z2339 46) 62),Z3909⟩,⟨(R Z597 u92 92),(R u29 Z1557 29),(R (R Z2620 u59 59) u179 179),Z4005⟩,⟨Z795,Z1799,(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1075 u69 69) u93 93),(R (R Z2167 u74 74) u122 122),Z3632⟩,⟨(R u1 Z398 1),(R u121 Z1277 121),Z2408,Z3925⟩,⟨Z686,Z1589,Z2679,Z4024⟩,⟨(R u65 Z840 65),Z1859,Z3231,Z4116⟩⟩,⟨⟨Z182,(R u7 Z1145 7),Z2220,Z3701⟩,⟨Z462,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u57 Z2497 57),Z3947⟩,⟨(R Z728 u143 143),(R Z1653 u92 92),(R Z2748 u118 118),Z4043⟩,⟨(R u84 Z894 84),(R u101 Z1895 101),Z3318,(R Z4136 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u84 Z948 84),(R (R Z2035 u38 38) u56 56),Z3412⟩,⟨(R u71 Z321 71),(R u84 Z1213 84),(R u37 Z2291 37),Z3866⟩,⟨Z557,(R (R (R u29 Z1473 29) u61 61) u157 157),(R (R Z2589 u118 118) u122 122),Z3971⟩,⟨Z773,Z1753,(R u128 Z2894 128),Z4082⟩⟩,⟨⟨(R u1 Z39 1),(R (R u84 Z1018 84) u92 92),(R u121 Z2096 121),Z3500⟩,⟨(R u71 Z365 71),(R u57 (R u29 Z1242 29) 57),(R u62 (R u46 Z2348 46) 62),Z3913⟩,⟨(R u29 Z609 29),Z1562,Z2643,Z4009⟩,⟨Z799,Z1818,(R u121 Z2943 121),Z4102⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z1089 54),Z2181,Z3645⟩,⟨(R u65 Z424 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2415,Z3929⟩,⟨(R (R Z703 u74 74) u110 110),(R Z1605 u93 93),(R u84 Z2686 84),Z4028⟩,⟨(R u65 Z849 65),Z1867,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4120⟩⟩,⟨⟨(R u84 Z186 84),(R u71 Z1158 71),Z2251,Z3746⟩,⟨Z499,Z1379,Z2511,Z3951⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R u62 (R u54 Z2771 54) 62),Z4049⟩,⟨(R u84 Z902 84),(R u101 Z1901 101),Z3323,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z958,Z2055,Z3425⟩,⟨(R u71 (R Z333 u69 69) 71),(R u84 Z1220 84),(R u101 Z2320 101),Z3897⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1543,Z2594,Z3975⟩,⟨Z777,Z1760,(R u57 Z2926 57),Z4086⟩⟩,⟨⟨(R u65 Z62 65),(R (R u84 Z1022 84) u92 92),Z2112,Z3522⟩,⟨(R u71 Z369 71),(R u57 Z1250 57),Z2385,Z3917⟩,⟨Z632,(R u29 Z1568 29),Z2647,(R Z4013 u56 56)⟩,⟨Z803,(R (R Z1842 u44 44) u164 164),(R u121 Z3037 121),Z4106⟩⟩,⟨⟨Z141,(R Z1125 u118 118),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663⟩,⟨Z450,(R (R Z1336 u92 92) u122 122),Z2435,Z3937⟩,⟨(R u7 Z710 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2700,Z4035⟩,⟨Z869,(R u37 Z1880 37),(R u128 Z3298 128),(R Z4124 u56 56)⟩⟩,⟨⟨Z285,(R u71 Z1167 71),Z2260,Z3754⟩,⟨Z519,Z1386,(R u121 Z2525 121),Z3955⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),Z2824,Z4068⟩,⟨(R u84 Z906 84),(R u101 Z1938 101),Z3328,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z999 84),Z2061,Z3446⟩,⟨(R u7 Z341 7),Z1224,(R u62 (R u46 Z2332 46) 62),Z3903⟩,⟨(R (R Z593 u74 74) u92 92),Z1553,(R (R Z2615 u59 59) u179 179),Z4000⟩,⟨Z787,Z1765,(R u121 Z2935 121),Z4090⟩⟩,⟨⟨(R u65 Z68 65),Z1050,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3548⟩,⟨(R u1 Z389 1),(R u121 Z1265 121),Z2394,Z3921⟩,⟨Z652,Z1584,(R u60 Z2661 60),Z4020⟩,⟨(R u1 Z814 1),Z1851,(R u121 Z3041 121),(R Z4110 u56 56)⟩⟩,⟨⟨(R Z164 u20 20),(R u7 Z1135 7),Z2214,Z3670⟩,⟨Z457,(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z2483 u110 110),Z3942⟩,⟨(R u7 Z720 7),(R u128 Z1641 128),(R u37 Z2712 37),Z4039⟩,⟨Z884,(R u101 Z1889 101),(R u128 (R (R Z3311 u124 124) u126 126) 128),Z4132⟩⟩,⟨⟨Z293,(R u71 Z1174 71),(R Z2270 u124 124),Z3813⟩,⟨Z529,(R Z1390 u92 92),Z2541,Z3962⟩,⟨Z758,Z1728,Z2834,Z4072⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3357,(R Z4154 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u84 Z944 84),(R u101 (R u71 Z2000 71) 101),Z3386⟩,⟨(R u7 (R Z317 u5 5) 7),Z1196,(R u46 (R u37 Z2278 37) 46),Z3824⟩,⟨Z546,(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),Z2577,Z3968⟩,⟨Z770,Z1749,Z2855,Z4079⟩⟩,⟨⟨Z35,(R u84 Z1009 84),(R u57 Z2080 57),Z3472⟩,⟨(R u71 Z362 71),Z1232,(R u62 (R u46 Z2341 46) 62),Z3910⟩,⟨(R (R Z598 u74 74) u92 92),Z1558,Z2639,Z4006⟩,⟨Z796,Z1813,(R u121 Z2940 121),(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1076,(R (R (R Z2168 u74 74) u110 110) u122 122),Z3635⟩,⟨(R u1 Z401 1),Z1288,Z2409,Z3926⟩,⟨(R (R Z700 u74 74) u110 110),Z1597,(R u84 Z2680 84),Z4025⟩,⟨(R u65 Z843 65),Z1861,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4117⟩⟩,⟨⟨(R u84 Z183 84),(R u7 Z1146 7),Z2221,Z3703⟩,⟨Z465,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u57 Z2499 57),Z3948⟩,⟨(R u71 Z733 71),Z1659,(R u62 (R u54 Z2758 54) 62),Z4044⟩,⟨Z895,(R u101 Z1896 101),Z3319,Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u84 Z950 84),Z2048,Z3415⟩,⟨(R u71 Z327 71),(R u84 Z1215 84),(R u101 Z2313 101),Z3868⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1537,(R Z2591 u122 122),Z3972⟩,⟨Z774,Z1754,(R u128 Z2902 128),Z4083⟩⟩,⟨⟨(R u1 Z43 1),(R u84 Z1019 84),(R u121 Z2100 121),Z3501⟩,⟨(R u71 Z366 71),(R u57 Z1244 57),(R u46 (R Z2351 u38 38) 46),Z3914⟩,⟨(R u29 Z618 29),Z1563,Z2644,Z4010⟩,⟨Z800,Z1822,(R u121 Z2944 121),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1107,Z2183,Z3649⟩,⟨(R Z436 u74 74),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2420,Z3930⟩,⟨(R (R Z704 u74 74) u110 110),Z1606,(R u84 Z2689 84),Z4029⟩,⟨(R u65 Z856 65),Z1868,(R u128 Z3246 128),Z4121⟩⟩,⟨⟨(R u84 Z187 84),(R u71 Z1161 71),Z2253,Z3749⟩,⟨Z500,Z1381,(R u121 Z2516 121),Z3952⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4065⟩,⟨(R u84 Z903 84),(R u101 (R Z1904 u69 69) 101),Z3324,(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z961,Z2056,Z3430⟩,⟨Z334,(R u84 Z1221 84),(R u101 Z2322 101),Z3898⟩,⟨Z577,(R (R Z1548 u93 93) u126 126),Z2604,(R Z3976 u56 56)⟩,⟨Z778,Z1761,(R u57 Z2927 57),Z4087⟩⟩,⟨⟨(R u65 Z64 65),Z1023,Z2117,Z3524⟩,⟨(R u71 Z370 71),(R u57 Z1251 57),Z2388,Z3918⟩,⟨Z638,(R u29 Z1569 29),(R u60 Z2649 60),Z4016⟩,⟨Z808,(R (R Z1843 u44 44) u164 164),(R u121 Z3038 121),Z4107⟩⟩,⟨⟨Z156,(R Z1128 u118 118),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665⟩,⟨Z452,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u46 Z2439 46),Z3938⟩,⟨(R u7 Z713 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u54 (R u37 Z2703 37) 54),Z4036⟩,⟨Z873,(R u37 Z1883 37),(R u128 Z3299 128),(R Z4125 u56 56)⟩⟩,⟨⟨Z287,(R u71 Z1169 71),Z2262,Z3756⟩,⟨Z522,Z1387,(R u121 Z2529 121),(R Z3956 u56 56)⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),(R Z2829 u56 56),Z4069⟩,⟨Z907,Z1958,Z3351,(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1000 84),Z2064,Z3449⟩,⟨(R u7 Z342 7),(R u84 Z1225 84),(R u46 Z2333 46),Z3904⟩,⟨(R Z594 u74 74),(R u29 Z1554 29),(R (R Z2616 u59 59) u179 179),Z4002⟩,⟨Z788,Z1773,(R u121 Z2936 121),Z4091⟩⟩,⟨⟨(R u65 Z71 65),Z1056,Z2145,Z3550⟩,⟨(R u1 Z392 1),(R u121 Z1270 121),Z2401,Z3922⟩,⟨Z653,Z1585,Z2674,Z4021⟩,⟨(R u1 Z817 1),Z1852,(R u121 Z3142 121),Z4113⟩⟩,⟨⟨Z178,(R u7 Z1137 7),Z2217,Z3696⟩,⟨Z459,Z1341,Z2488,Z3943⟩,⟨(R u7 Z722 7),(R u128 Z1642 128),(R u37 Z2716 37),Z4040⟩,⟨(R Z887 u20 20),(R u101 Z1890 101),(R u128 (R (R Z3313 u124 124) u126 126) 128),Z4133⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1175 71),(R Z2272 u124 124),Z3816⟩,⟨Z531,(R Z1391 u92 92),(R u54 Z2548 54),Z3963⟩,⟨Z761,Z1732,Z2837,Z4073⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),Z3359,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u84 Z945 84),Z2011,Z3388⟩,⟨(R u71 Z319 71),(R (R Z1205 u20 20) u56 56),(R u46 (R u37 Z2281 37) 46),Z3825⟩,⟨Z547,(R (R (R (R u29 Z1471 29) u30 30) u61 61) u157 157),Z2583,Z3969⟩,⟨Z771,Z1750,Z2856,Z4080⟩⟩,⟨⟨(R u1 Z37 1),(R u84 Z1012 84),Z2086,Z3488⟩,⟨(R u71 Z363 71),Z1235,(R u46 Z2342 46),Z3911⟩,⟨Z599,Z1559,Z2641,Z4007⟩,⟨Z797,Z1814,(R u121 Z2941 121),(R Z4096 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z1080 54),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3641⟩,⟨(R u1 Z402 1),Z1296,Z2411,Z3927⟩,⟨(R (R Z701 u74 74) u110 110),Z1598,(R u84 Z2683 84),Z4026⟩,⟨(R u65 Z845 65),Z1865,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4118⟩⟩,⟨⟨(R u84 Z184 84),(R u7 Z1148 7),Z2222,Z3742⟩,⟨Z493,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u57 Z2503 57),Z3949⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R u54 Z2760 54),Z4045⟩,⟨Z899,(R u101 Z1898 101),Z3321,Z4140⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u84 Z952 84),Z2051,Z3417⟩,⟨(R u71 Z328 71),Z1217,(R u101 Z2316 101),Z3895⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1538,(R (R Z2592 u118 118) u122 122),Z3973⟩,⟨Z775,Z1755,(R u128 Z2903 128),Z4084⟩⟩,⟨⟨(R u1 Z44 1),(R (R u84 Z1020 84) u92 92),(R u121 Z2102 121),Z3505⟩,⟨(R u71 Z367 71),(R u57 Z1245 57),Z2382,Z3915⟩,⟨(R Z621 u5 5),(R u29 Z1565 29),Z2645,Z4011⟩,⟨Z801,Z1831,(R (R u121 Z2945 121) u122 122),Z4104⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1108,Z2188,Z3651⟩,⟨Z443,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2430,(R Z3931 u56 56)⟩,⟨Z705,Z1614,(R u84 Z2692 84),(R Z4030 u56 56)⟩,⟨Z859,Z1869,(R u128 Z3247 128),Z4122⟩⟩,⟨⟨Z189,(R u71 Z1163 71),Z2256,Z3752⟩,⟨Z503,Z1384,(R u121 Z2519 121),Z3953⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),Z2806,Z4066⟩,⟨(R u84 Z904 84),(R u101 Z1932 101),Z3325,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z969,Z2057,Z3443⟩,⟨(R u7 Z339 7),Z1222,(R Z2325 u110 110),Z3901⟩,⟨Z579,(R (R Z1550 u93 93) u126 126),Z2607,Z3979⟩,⟨Z780,Z1762,(R u57 Z2928 57),Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R u29 Z1028 29),(R u46 Z2124 46),Z3545⟩,⟨Z386,(R u57 (R u29 Z1253 29) 57),Z2389,Z3919⟩,⟨(R (R Z649 u69 69) u93 93),Z1571,Z2650,Z4017⟩,⟨Z809,(R (R Z1844 u44 44) u164 164),(R u121 Z3039 121),Z4108⟩⟩,⟨⟨Z159,Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666⟩,⟨Z454,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3939⟩,⟨(R u7 Z714 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u54 (R u37 Z2706 37) 54),Z4037⟩,⟨Z881,(R u37 Z1885 37),(R u128 Z3300 128),Z4130⟩⟩,⟨⟨Z289,(R u71 Z1171 71),Z2264,Z3757⟩,⟨Z523,(R Z1388 u92 92),(R u121 Z2532 121),Z3959⟩,⟨(R u71 Z751 71),Z1712,(R Z2830 u56 56),Z4070⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),Z3352,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1002 84),(R u57 Z2067 57),Z3469⟩,⟨(R u7 Z343 7),(R u84 Z1226 84),(R u62 (R u46 Z2335 46) 62),Z3905⟩,⟨(R (R Z595 u74 74) u92 92),(R u29 Z1555 29),(R (R Z2618 u59 59) u179 179),Z4003⟩,⟨Z790,Z1787,(R u121 Z2937 121),Z4092⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1073 u69 69) u93 93),(R (R Z2164 u110 110) u122 122),Z3551⟩,⟨(R u1 Z395 1),(R u121 Z1271 121),Z2404,Z3923⟩,⟨(R u46 Z665 46),Z1586,Z2676,Z4022⟩,⟨(R u1 Z821 1),Z1855,(R u121 Z3143 121),Z4114⟩⟩,⟨⟨(R u84 Z179 84),(R u7 Z1139 7),Z2218,Z3697⟩,⟨Z460,Z1352,(R u57 Z2490 57),Z3945⟩,⟨(R u7 Z723 7),(R u128 Z1647 128),(R u101 Z2740 101),Z4041⟩,⟨(R u84 Z891 84),(R u101 Z1891 101),(R u128 (R (R Z3316 u124 124) u126 126) 128),Z4134⟩⟩,⟨⟨(R Z296 u69 69),Z1177,(R Z2274 u124 124),Z3820⟩,⟨Z535,(R Z1392 u92 92),(R u54 Z2554 54),Z3965⟩,⟨Z764,(R Z1734 u38 38),Z2839,Z4074⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),Z3382,(R Z4158 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480439 ok2480439)
