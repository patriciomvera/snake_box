import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2445857 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 16107044936) (lf 2617548835) (lf 2617548835)) (lf 46734412161093) (lf 61029942616135)) (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (lf 58827026571307) (lf 647239) (lf 132507057873125)) (node (node (lf 47832446984211) (lf 15435874311) (lf 47832446984211) (lf 47832446984211)) (lf 16174686381) (lf 999917878962176150) (lf 17114816747)) (node (node (lf 51129505521691) (lf 12080242740) (lf 51129505521691) (lf 51129505521691)) (lf 1414164371814629402) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 73735) (lf 3195219) (lf 73735) (lf 73735)) (node (lf 55528357404707) (lf 16644694136) (lf 55528357404707) (lf 55528357404707)) (lf 98531217785703672605851654) (lf 57731273498697)) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 7896026205551422750854) (lf 10201194520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282405043) (lf 1117015867454570648) (lf 1720444884026638398)) (node (node (lf 8117414155484147122316) (lf 116560447045686) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 103916399599773) (lf 53332690051105) (lf 3359011))) (node (node (node (lf 83572548509830) (lf 3211615) (lf 83572548509830) (lf 83572548509830)) (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 745551) (lf 1117024664621465828)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 14295916691) (lf 62129856946257)) (node (node (lf 119307817394327) (lf 10469572636) (lf 119307817394327) (lf 119307817394327)) (lf 103915996881045) (lf 14967070875) (lf 3195139)) (node (node (lf 10671579287) (lf 125356808634426) (lf 10671579287) (lf 10671579287)) (lf 12819325103) (lf 106993846205060452603936802) (lf 3375413))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 8486322024707295297670) (lf 6241755205) (lf 62129722712165)) (node (node (lf 117108257235091) (lf 1597447) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 10404369013426501148690) (lf 11543314476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 100617327796375) (lf 123709890978005) (lf 3178761)) (node (node (lf 10625756950164884619280) (lf 15301640259) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1564833) (lf 13134568226422339960868) (lf 3440955)))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 14228774996) (lf 6644129827) (lf 6644129827)) (lf 55530236715013) (lf 13208337187768711561254)) (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 1695943) (lf 132507057823917)) (node (node (lf 84023517546408279781031942) (lf 16643981319) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1974449) (lf 123709622509781) (lf 16846119099)) (node (node (lf 88521223397525) (lf 123157382692916) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 105784551419033653416149022) (lf 3162395))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (node (lf 55528357404677) (lf 123159530176596) (lf 55528357404677) (lf 55528357404677)) (lf 44535120453701) (lf 66528037642341)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 11068532859376786292772) (lf 1080987069898670284) (lf 110620845065368920025317422)) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 6241869907) (lf 1148555359906676926)) (node (node (lf 4228128799) (lf 126456051843126) (lf 4228128799) (lf 4228128799)) (lf 103915996946589) (lf 1585320401457250336) (lf 3309861))) (node (node (node (lf 24740957888517) (lf 3375457) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540137507) (lf 139653010145376) (lf 56628540137507) (lf 56628540137507)) (lf 1679555) (lf 7315742763)) (node (node (lf 29139004497941) (lf 10200743943) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 8043744303020015894674) (lf 62129722499121)) (node (node (lf 119307817394313) (lf 117658213859356) (lf 119307817394313) (lf 119307817394313)) (lf 846776247694688404) (lf 6510321755) (lf 3285391)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 12819292319) (lf 15772475619) (lf 3506485))) (node (node (node (lf 1433745) (lf 3424615) (lf 1433745) (lf 1433745)) (lf 11879637129) (lf 14027432133) (lf 7315742765)) (node (node (lf 99516339658901) (lf 1105992) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 990909030104334484) (lf 203416228479026)) (node (node (lf 102814874558611) (lf 117659287601196) (lf 102814874558611) (lf 102814874558611)) (lf 104465887019158) (lf 123709890928797) (lf 3162383)) (node (node (lf 123705863954585) (lf 16107044931) (lf 123705863954585) (lf 123705863954585)) (lf 1450145) (lf 130307766132933) (lf 3309887)))) (node (node (node (node (lf 106663500726406) (lf 3293515) (lf 106663500726406) (lf 106663500726406)) (node (lf 12013838499) (lf 15034081376) (lf 12013838499) (lf 12013838499)) (lf 97926681079912863791333380) (lf 1071984270166999238)) (node (node (lf 14026940553) (lf 3359091) (lf 14026940553) (lf 14026940553)) (lf 129204227498147) (lf 53331750395977) (lf 1080994218402152620)) (node (node (lf 100615985504407) (lf 85772107743256) (lf 100615985504407) (lf 100615985504407)) (lf 3691421747) (lf 123709622509721) (lf 3113052)) (node (node (lf 88521223348365) (lf 136351522422836) (lf 88521223348365) (lf 88521223348365)) (lf 9224227824150619963546) (lf 122610245099679) (lf 3293467))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 136353669906516) (lf 12148056227) (lf 12148056227)) (lf 44535120437257) (lf 132506789404901)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (lf 103915460059301) (lf 5839167571) (lf 132507192058031)) (node (node (lf 2214797333) (lf 136349643374616) (lf 2214797333) (lf 2214797333)) (lf 12550824083) (lf 6107586587) (lf 2089201)) (node (node (lf 6375596059) (lf 12482797626) (lf 6375596059) (lf 6375596059)) (lf 34638576148511) (lf 15101304993) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419427) (lf 139653278580836) (lf 11745419427) (lf 11745419427)) (lf 1925327) (lf 13355938164705535475754)) (node (node (lf 46732801155093) (lf 11543085063) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 972865490711134344) (lf 131951865233436) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691405351) (lf 6510321749) (lf 3416479)) (node (node (lf 18144022470681) (lf 1597519) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309487) (lf 1876069) (lf 3424567))) (node (node (node (lf 1695903) (lf 3359083) (lf 1695903) (lf 1695903)) (lf 96768164659336) (lf 14832738501) (lf 7584194637)) (node (node (lf 810733705035423890) (lf 14227767303) (lf 810733705035423890) (lf 810733705035423890)) (lf 1369121227842879504) (lf 1540282755446358086) (lf 1859795)) (node (node (lf 120407194820755) (lf 131952938975276) (lf 120407194820755) (lf 120407194820755)) (lf 8120623157) (lf 1008927827197329564) (lf 3293455)) (node (node (lf 123705863938201) (lf 17047249022) (lf 123705863938201) (lf 123705863938201)) (lf 581699) (lf 1062977070778040484) (lf 3195205)))) (node (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 15436734566) (lf 15235080355) (lf 15235080355)) (lf 125358017388738) (lf 1071983720075411622)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 62127843418129) (lf 1957999)) (node (node (lf 118209782145171) (lf 102264782405656) (lf 118209782145171) (lf 118209782145171)) (lf 3959873587) (lf 136903762026649) (lf 69826438225983)) (node (node (lf 6936696433977169445004) (lf 13087719478) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107373) (lf 9371954918371161129118) (lf 3178785))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436579) (lf 126458199326806) (lf 125906229436579) (lf 125906229436579)) (lf 12101532526851584983048) (lf 16712016103)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 88520954929301) (lf 100066027552796) (lf 88520954929301) (lf 88520954929301)) (lf 3557187605) (lf 16846135515) (lf 1974497)) (node (node (lf 86441664369572614550798358) (lf 13893058618) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672815) (lf 7181475939) (lf 3359023))) (node (node (node (lf 112161729937549) (lf 3375461) (lf 112161729937549) (lf 112161729937549)) (node (lf 15503581351) (lf 136355548954736) (lf 15503581351) (lf 15503581351)) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 46732801122309) (lf 12214255623) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 119311307530437) (lf 16175194321)) (node (node (lf 32437539397651) (lf 100067101294636) (lf 32437539397651) (lf 32437539397651)) (lf 3691307031) (lf 6510321693) (lf 3490053)) (node (node (lf 53328528777241) (lf 14362001475) (lf 53328528777241) (lf 53328528777241)) (lf 9371806279240076607646) (lf 13134568226422340206660) (lf 3211577))) (node (node (node (lf 2214731785) (lf 3211631) (lf 2214731785) (lf 2214731785)) (lf 127555161342088) (lf 14832738445) (lf 7315693613)) (node (node (lf 954862087519273109) (lf 15033171975) (lf 954862087519273109) (lf 954862087519273109)) (lf 1450159) (lf 119311441748167) (lf 2039929)) (node (node (lf 981886983952621714) (lf 102266661453876) (lf 981886983952621714) (lf 981886983952621714)) (lf 171531867439156) (lf 1826911) (lf 3211543)) (node (node (lf 123705863905425) (lf 14362001480) (lf 123705863905425) (lf 123705863905425)) (lf 1630403) (lf 1062977070777794724) (lf 3227975))))) (node (node (node (node (node (lf 286739) (lf 3424585) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 16643981384) (lf 2885984291) (lf 2885984291)) (lf 55530505183301) (lf 61029942616103)) (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (lf 32438613270563) (lf 778319) (lf 132507057873069)) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (lf 11879686289) (lf 972895731106496662) (lf 17114816731)) (node (node (lf 51129237069845) (lf 13893009460) (lf 51129237069845) (lf 51129237069845)) (lf 1414164371814563866) (lf 69825498701855) (lf 3473689))) (node (node (node (lf 188423) (lf 3227987) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 17046683727) (lf 55528894275619) (lf 55528894275619)) (lf 98531217821735768159698950) (lf 66528037642343)) (node (node (lf 3422740499) (lf 3473785) (lf 3422740499) (lf 3422740499)) (lf 1417261) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 1253401) (lf 13892780056) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 1117015867454554264) (lf 17114816751)) (node (node (lf 8117414157133615890572) (lf 117659958689846) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685058221) (lf 53332689952801) (lf 3457315))) (node (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 1026919682631049378) (lf 126458870415456) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 876623) (lf 1925227)) (node (node (lf 46731190509587) (lf 3473791) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 14698602707) (lf 62129856946225)) (node (node (lf 119307280507017) (lf 10469629980) (lf 119307280507017) (lf 119307280507017)) (lf 103366241173668) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 12819095707) (lf 126456320278586) (lf 12819095707) (lf 12819095707)) (lf 12819325087) (lf 15504023779) (lf 3391797))) (node (node (node (lf 9961593105864873607174) (lf 3539301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879637157) (lf 7315497029) (lf 7584194667)) (node (node (lf 99516339626131) (lf 1105987) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 990910679573217476) (lf 811091)) (node (node (lf 87421711769747) (lf 11543371820) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 123709890977949) (lf 3227913)) (node (node (lf 88521357631641) (lf 15302418532) (lf 88521357631641) (lf 88521357631641)) (lf 12685025441) (lf 128108474425541) (lf 3522875)))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 87650737709102135901454371) (lf 14362001487) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042086981) (lf 13208364209916567142438)) (node (node (lf 14026940557) (lf 3457393) (lf 14026940557) (lf 14026940557)) (lf 96218878664867) (lf 1827023) (lf 132507057627309)) (node (node (lf 87421443301523) (lf 16644104312) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 136903762043093) (lf 1144052309766652090)) (node (node (lf 88521223397517) (lf 125356405981236) (lf 88521223397517) (lf 88521223397517)) (lf 7010609527555859234970) (lf 105785658228184424664121374) (lf 3195163))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (node (lf 55528894275589) (lf 125358553464916) (lf 55528894275589) (lf 55528894275589)) (lf 57729259987013) (lf 62129454227529)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 11068532859376786292748) (lf 1008921229322190992) (lf 110621361574202983892762670)) (node (node (lf 2214797335) (lf 125354526933016) (lf 2214797335) (lf 2214797335)) (lf 12282388643) (lf 6241869851) (lf 17114800369)) (node (node (lf 6375612447) (lf 131953610063926) (lf 6375612447) (lf 6375612447)) (lf 851282596235411612) (lf 1585320401323032608) (lf 3211559))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 1794253) (lf 7449960547)) (node (node (lf 46731190542357) (lf 10201653272) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 1744981) (lf 13577312605488510992464)) (node (node (lf 720660063086346376) (lf 123155772080156) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 6241869909) (lf 3293443)) (node (node (lf 14966841503) (lf 589891) (lf 14966841503) (lf 14966841503)) (lf 17114325175) (lf 15504007331) (lf 3522869))) (node (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (lf 15637815463) (lf 14832771277) (lf 7584194661)) (node (node (lf 117108525703317) (lf 1695751) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 990910679573102740) (lf 2056419)) (node (node (lf 120407060603027) (lf 123156845821996) (lf 120407060603027) (lf 120407060603027)) (lf 100617260679318) (lf 123709890863261) (lf 3211535)) (node (node (lf 15100813471) (lf 16107724912) (lf 15100813471) (lf 15100813471)) (lf 104466222547104) (lf 128108474179749) (lf 3350935)))) (node (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 15301640271) (lf 15235063971) (lf 15235063971)) (lf 97926681115943859833552900) (lf 1071984270166999206)) (node (node (lf 11879587985) (lf 3391859) (lf 11879587985) (lf 11879587985)) (lf 129205167038635) (lf 62127843418185) (lf 1080994218401956012)) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (lf 3959857203) (lf 136903762043033) (lf 25502253148)) (node (node (lf 121506840682645) (lf 139650057355316) (lf 121506840682645) (lf 121506840682645)) (lf 9224218816401005428890) (lf 140202699612319) (lf 3326235))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 13745036271621) (lf 13745036271621)) (node (lf 15369281699) (lf 139652204838996) (lf 15369281699) (lf 15369281699)) (lf 57729796874249) (lf 136904835916005)) (node (node (lf 14161207443) (lf 3441021) (lf 14161207443) (lf 14161207443)) (lf 130303739125901) (lf 6107603027) (lf 140203773485287)) (node (node (lf 1677893641) (lf 139648178307096) (lf 1677893641) (lf 1677893641)) (lf 6863008549520194945170) (lf 12765570287955625000986) (lf 2089185)) (node (node (lf 4228112407) (lf 13087752250) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 8302034753247350751392) (lf 3309867))) (node (node (node (lf 112711552966797) (lf 3228003) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282290339) (lf 131956831289446) (lf 12282290339) (lf 12282290339)) (lf 1794243) (lf 16040960235)) (node (node (lf 29139004465157) (lf 11543830572) (lf 29139004465157) (lf 29139004465157)) (lf 7449468967) (lf 1531270608053633044) (lf 13577312605488242360368)) (node (node (lf 972865490711117960) (lf 136349911810076) (lf 972865490711117960) (lf 972865490711117960)) (lf 3691405335) (lf 53332555767837) (lf 3424517)) (node (node (lf 53328528793629) (lf 1695939) (lf 53328528793629) (lf 53328528793629)) (lf 140200551866551) (lf 57731139264581) (lf 3506487))) (node (node (node (lf 927837191354318982) (lf 3441003) (lf 927837191354318982) (lf 927837191354318982)) (lf 127555161342116) (lf 15906480325) (lf 7584194605)) (node (node (lf 954848893111279762) (lf 14228185172) (lf 954848893111279762) (lf 954848893111279762)) (lf 1369155862660497452) (lf 1540282755446358038) (lf 1859763)) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (lf 8120623129) (lf 1008927827197264028) (lf 3326223)) (node (node (lf 10805813393) (lf 647240) (lf 10805813393) (lf 10805813393)) (lf 680003) (lf 8707908163813707907236) (lf 3227973)))) (node (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 16107044943) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1630279) (lf 1908841)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 62128917192777) (lf 62129856929895)) (node (node (lf 118209782210711) (lf 10201096216) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 136904298930329) (lf 210015244632158)) (node (node (lf 8117288054694580748428) (lf 12214403126) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12685107357) (lf 9371950412022486253726) (lf 3211553))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 131955757547606) (lf 12148121765) (lf 12148121765)) (lf 12101532530700077023240) (lf 16175145189)) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 102157552558725185994768402) (lf 9372026984762365821102)) (node (node (lf 84122774184073) (lf 102265050841116) (lf 84122774184073) (lf 84122774184073)) (lf 3557072917) (lf 14832853147) (lf 139654621692128)) (node (node (lf 10805829787) (lf 116560715481146) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 6778806307) (lf 3178801))) (node (node (node (lf 112161730035853) (lf 3391845) (lf 112161730035853) (lf 112161730035853)) (node (lf 15503646887) (lf 139654083887216) (lf 15503646887) (lf 15503646887)) (lf 5436448837) (lf 16846250155)) (node (node (lf 83418980732527781374738436) (lf 12214919222) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040468655) (lf 121510599237829) (lf 16175194289)) (node (node (lf 50031738724379) (lf 102266124582956) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 6241820749) (lf 3514795)) (node (node (lf 53328528777233) (lf 14362894422) (lf 53328528777233) (lf 53328528777233)) (lf 12819341489) (lf 13134568226422340206628) (lf 3277113))) (node (node (node (lf 3288473609) (lf 3244399) (lf 3288473609) (lf 3288473609)) (lf 127555161325704) (lf 15906480269) (lf 59930162339885)) (node (node (lf 1237015) (lf 15033491552) (lf 1237015) (lf 1237015)) (lf 16174686383) (lf 119311441649815) (lf 25233924200)) (node (node (lf 1286173) (lf 12080144436) (lf 1286173) (lf 1286173)) (lf 171531867422744) (lf 53332690034775) (lf 3227927)) (node (node (lf 15100813465) (lf 15033172040) (lf 15100813465) (lf 15100813465)) (lf 1728707) (lf 1892455) (lf 3293511))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457353) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 17046683720) (lf 6644080675) (lf 6644080675)) (lf 55531042054213) (lf 13208364209916567371846)) (node (node (lf 82209907429036952849055752) (lf 3375473) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58826892337187) (lf 909391) (lf 130307900350637)) (node (node (lf 84022336846697872777953286) (lf 16107044871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16174686381) (lf 999917878962077846) (lf 17114816699)) (node (node (lf 10478164982626875818004) (lf 116560312827956) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1414162721943142426) (lf 69825364451415) (lf 3490073))) (node (node (node (lf 319495) (lf 3277139) (lf 319495) (lf 319495)) (node (lf 29140078338053) (lf 17047347326) (lf 29140078338053) (lf 29140078338053)) (lf 963883583311200390) (lf 62129454243913)) (node (node (lf 5570256915) (lf 3506553) (lf 5570256915) (lf 5570256915)) (lf 26941055131685) (lf 101553901350691461298487312) (lf 69826438324327)) (node (node (lf 18143619768341) (lf 116558433779736) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 1794139) (lf 17114718399)) (node (node (lf 2214846491) (lf 123157516910646) (lf 2214846491) (lf 2214846491)) (lf 12685058205) (lf 1585320401457348688) (lf 3522851))) (node (node (node (lf 24740152582149) (lf 3318163) (lf 24740152582149) (lf 24740152582149)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 46732801122323) (lf 3506559) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 14430134419) (lf 62129856913457)) (node (node (lf 88520954912905) (lf 13892812828) (lf 88520954912905) (lf 88520954912905)) (lf 103366241173652) (lf 1810525) (lf 3252619)) (node (node (lf 14966579355) (lf 131953878499386) (lf 14966579355) (lf 14966579355)) (lf 17114325179) (lf 15772459235) (lf 3424565))) (node (node (node (lf 1187975) (lf 3359079) (lf 1187975) (lf 1187975)) (lf 11208532105) (lf 7315628109) (lf 62129722712109)) (node (node (lf 117108525670547) (lf 1597575) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 990910679573217428) (lf 811059)) (node (node (lf 102815008792731) (lf 13892943916) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 121510733455517) (lf 3326217)) (node (node (lf 10805829789) (lf 15435874371) (lf 10805829789) (lf 10805829789)) (lf 1548465) (lf 130307497681093) (lf 3211583)))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 14362992726) (lf 11208532131) (lf 11208532131)) (lf 55530505150469) (lf 13208364209366475784230)) (node (node (lf 10805715081) (lf 3482023) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 1958095) (lf 130307497500845)) (node (node (lf 100615582834835) (lf 17046683655) (lf 100615582834835) (lf 100615582834835)) (lf 16174686353) (lf 119311441764505) (lf 25502253148)) (node (node (lf 121506840682651) (lf 126455917625396) (lf 121506840682651) (lf 121506840682651)) (lf 9224227824150620029098) (lf 105785658223678075989245982) (lf 3244315))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 126458065109076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 57729796874311) (lf 66527500738633)) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (lf 11068532857727317475340) (lf 1080978823360118928) (lf 132507192090855)) (node (node (lf 1677910025) (lf 126454038577176) (lf 1677910025) (lf 1677910025)) (lf 12282388627) (lf 6376087635) (lf 17114800353)) (node (node (lf 2080595991) (lf 136351656640566) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 15101305049) (lf 3227943))) (node (node (node (lf 9887797121271134789636) (lf 3440993) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 10846928735012479320070) (lf 131956697071716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1925325) (lf 7449960491)) (node (node (lf 29138736029701) (lf 10469212167) (lf 29138736029701) (lf 29138736029701)) (lf 4228243499) (lf 46734814781461) (lf 13577312605488510992432)) (node (node (lf 972865490711134356) (lf 125354795368476) (lf 972865490711134356) (lf 972865490711134356)) (lf 1499191) (lf 6241869853) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 1597512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 15772442787) (lf 3359031))) (node (node (node (lf 1433735) (lf 3506535) (lf 1433735) (lf 1433735)) (lf 11879620745) (lf 15906513101) (lf 62129722662989)) (node (node (lf 117110136316053) (lf 1105999) (lf 117110136316053) (lf 117110136316053)) (lf 62125695688749) (lf 1761367) (lf 2056403)) (node (node (lf 120409073885339) (lf 125355869110316) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 121510330736797) (lf 3244303)) (node (node (lf 88521223381137) (lf 16643981379) (lf 88521223381137) (lf 88521223381137)) (lf 1597507) (lf 130307497435301) (lf 3547567)))) (node (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 15302516836) (lf 11476983971) (lf 11476983971)) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 62128917192781) (lf 1067481769849749676)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 3557187619) (lf 136904298930389) (lf 25502253148)) (node (node (lf 121506572181645) (lf 102266795671606) (lf 121506572181645) (lf 121506572181645)) (lf 9224227823600260169882) (lf 140202699579551) (lf 3522845))) (node (node (node (lf 40133315338245) (lf 3408215) (lf 40133315338245) (lf 40133315338245)) (node (lf 99517413499043) (lf 123159664394326) (lf 99517413499043) (lf 99517413499043)) (lf 12101532530700077023300) (lf 15638257893)) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (lf 103915460010125) (lf 5704933395) (lf 131407411994799)) (node (node (lf 2214797321) (lf 94568469331996) (lf 2214797321) (lf 2214797321)) (lf 1482805) (lf 14967087323) (lf 2040049)) (node (node (lf 6375596055) (lf 12482838586) (lf 6375596055) (lf 6375596055)) (lf 69823216705583) (lf 1859683) (lf 3326251))) (node (node (node (lf 94568470151309) (lf 3309923) (lf 94568470151309) (lf 94568470151309)) (node (lf 15503515811) (lf 136354877866086) (lf 15503515811) (lf 15503515811)) (lf 1925315) (lf 16040943843)) (node (node (lf 46731190509573) (lf 12080021511) (lf 46731190509573) (lf 46731190509573)) (lf 7449600047) (lf 12544200348022960848916) (lf 13577312604388730732592)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (lf 4228309031) (lf 6510321741) (lf 3449251)) (node (node (lf 53328528793625) (lf 14227767363) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833775) (lf 57731139018789) (lf 3522871))) (node (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (lf 1044931881714614408) (lf 13758931085) (lf 62129722466349)) (node (node (lf 954862087250813074) (lf 14362001415) (lf 954862087250813074) (lf 954862087250813074)) (lf 1369155862660497424) (lf 1540278906820018198) (lf 1728691)) (node (node (lf 120409073868947) (lf 139649520484396) (lf 120409073868947) (lf 120409073868947)) (lf 8120606745) (lf 995415378645057692) (lf 3440913)) (node (node (lf 15100813469) (lf 1695816) (lf 15100813469) (lf 15100813469)) (lf 811075) (lf 1044961022799544484) (lf 3162439)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3244369) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1351717) (lf 16107823216) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 62129454243941)) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (lf 1053944579064430763) (lf 53331750363153) (lf 69826572574827)) (node (node (lf 6715326495144419672198) (lf 13087473688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840803) (lf 1117015867454570708) (lf 210015244632126)) (node (node (lf 8117414157133615939732) (lf 12214460470) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 1843297) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3539287) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 136353804124246) (lf 15369347237) (lf 15369347237)) (lf 12101532530700077006856) (lf 16712016101)) (node (node (lf 29138736029715) (lf 3383707) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486540) (lf 14430150867) (lf 1974385)) (node (node (lf 119307280507029) (lf 10469531676) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 14967070931) (lf 3162371)) (node (node (lf 10805829783) (lf 117660227125306) (lf 10805829783) (lf 10805829783)) (lf 11732412989545260630046) (lf 7181492323) (lf 3211569))) (node (node (node (lf 647185) (lf 3424613) (lf 647185) (lf 647185)) (node (lf 127005875298467) (lf 139654620758136) (lf 127005875298467) (lf 127005875298467)) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 86321931657363) (lf 12482723847) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 121510599237781) (lf 16175177961)) (node (node (lf 32437673615379) (lf 11543273516) (lf 32437673615379) (lf 32437673615379)) (lf 11437260579116744491030) (lf 6241820701) (lf 3547567)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 1564861) (lf 13134550210374361710628) (lf 3359035))) (node (node (node (lf 5435957257) (lf 3260783) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 8707854109071898083468) (lf 7315497005)) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (lf 1450157) (lf 122609976533143) (lf 16712016089)) (node (node (lf 18143888236565) (lf 13087703092) (lf 18143888236565) (lf 18143888236565)) (lf 1531963) (lf 69825498701915) (lf 3277079)) (node (node (lf 15100813457) (lf 15301640264) (lf 15100813457) (lf 15100813457)) (lf 1859779) (lf 61029942616163) (lf 3342663))))) (node (node (node (node (node (lf 1204359) (lf 3490121) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 14227767375) (lf 2886000675) (lf 2886000675)) (lf 46734143692805) (lf 13208364209916567371814)) (node (node (lf 9731940489) (lf 3408241) (lf 9731940489) (lf 9731940489)) (lf 58827831877675) (lf 1712335) (lf 132507057823949)) (node (node (lf 84023517438318590189256710) (lf 16107233392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450129) (lf 999917328870719638) (lf 16846250171)) (node (node (lf 10478164982626875768844) (lf 117659824472116) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015911211163) (lf 69825364418591) (lf 3522841))) (node (node (node (lf 581639) (lf 3342675) (lf 581639) (lf 581639)) (node (lf 55528894341157) (lf 117661971955796) (lf 55528894341157) (lf 55528894341157)) (lf 1035941177349128326) (lf 66527500755017)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 59926403964965) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 1677910037) (lf 117657945423896) (lf 1677910037) (lf 1677910037)) (lf 12148170899) (lf 6376104027) (lf 17114587327)) (node (node (lf 2214846487) (lf 125356540198966) (lf 2214846487) (lf 2214846487)) (lf 12684992669) (lf 1585320401457348640) (lf 3178789))) (node (node (node (lf 24740957921293) (lf 3342687) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724199971) (lf 136354475212896) (lf 30239724199971) (lf 30239724199971)) (lf 1695949) (lf 7315742819)) (node (node (lf 15944596496389) (lf 3539327) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 14698569875) (lf 62129856716849)) (node (node (lf 119307280490633) (lf 116558702215196) (lf 119307280490633) (lf 119307280490633)) (lf 99517749035156) (lf 53332555817045) (lf 3260675)) (node (node (lf 12819095703) (lf 136351925076026) (lf 12819095703) (lf 12819095703)) (lf 12819292335) (lf 15369789603) (lf 3473717))) (node (node (node (lf 1302673) (lf 3408231) (lf 1302673) (lf 1302673)) (lf 15637733541) (lf 100344827939109294114897932) (lf 7315742821)) (node (node (lf 117110136283283) (lf 589831) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 972894631594852500) (lf 679987)) (node (node (lf 120407194837147) (lf 116559775957036) (lf 120407194837147) (lf 120407194837147)) (lf 104465887019174) (lf 123709890928845) (lf 3178765)) (node (node (lf 10805829785) (lf 15436636262) (lf 10805829785) (lf 10805829785)) (lf 1548449) (lf 125909316706469) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 15033172047) (lf 11476967587) (lf 11476967587)) (lf 55531042021381) (lf 131407143526599)) (node (node (lf 11879456905) (lf 3506545) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 1712209) (lf 1080994218402152652)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (lf 1466419) (lf 136904298930391) (lf 3113068)) (node (node (lf 121508719730843) (lf 131953475846196) (lf 121508719730843) (lf 121508719730843)) (lf 9224227824150620029082) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 131955623329876) (lf 11611185315) (lf 11611185315)) (lf 57729796874309) (lf 66528037642313)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 11068532859376786243596) (lf 1728595) (lf 140203907735783)) (node (node (lf 18143619751945) (lf 131951596797976) (lf 18143619751945) (lf 18143619751945)) (lf 12550824099) (lf 6376087579) (lf 2089209)) (node (node (lf 4228112411) (lf 139650191573046) (lf 4228112411) (lf 4228112411)) (lf 34638576148527) (lf 15101305041) (lf 3326247))) (node (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144907794593103878) (lf 136354743648356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1794255) (lf 7181459499)) (node (node (lf 46730922074117) (lf 10470088732) (lf 46730922074117) (lf 46730922074117)) (lf 7449468971) (lf 1531274456545771588) (lf 111225344864161882050265136)) (node (node (lf 972861642219094152) (lf 126454307012636) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228309043) (lf 53332555767885) (lf 3350935)) (node (node (lf 1318945) (lf 1695811) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 8634112179769926238370) (lf 3408183))) (node (node (node (lf 1433759) (lf 3539303) (lf 1433759) (lf 1433759)) (lf 15637717129) (lf 14027432077) (lf 62129722662957)) (node (node (lf 117110136348821) (lf 1695879) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672337) (lf 52232641470535) (lf 2056371)) (node (node (lf 102815008776339) (lf 126455380754476) (lf 102815008776339) (lf 102815008776339)) (lf 3691421721) (lf 1008927827197329612) (lf 3260687)) (node (node (lf 10805813401) (lf 16644595832) (lf 10805813401) (lf 10805813401)) (lf 565315) (lf 1062977070778040516) (lf 3178821)))) (node (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 15435874383) (lf 12013854883) (lf 12013854883)) (lf 116561924366530) (lf 1071984270166769830)) (node (node (lf 7674638256168252833928) (lf 3539315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167022243) (lf 53331750395921) (lf 1080994217999302828)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 123709622493337) (lf 2089087)) (node (node (lf 121508719730837) (lf 12214362166) (lf 121508719730837) (lf 121508719730837)) (lf 12685107381) (lf 8265145767599913156766) (lf 3440927))) (node (node (node (lf 40133852209157) (lf 3424599) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 125358687682646) (lf 125905692565667) (lf 125905692565667)) (lf 12101424440460528091144) (lf 16175145191)) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6936768500368374268044) (lf 6107619411) (lf 140203773452463)) (node (node (lf 10330320810210796666888) (lf 98966515908636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187621) (lf 14832853203) (lf 2040033)) (node (node (lf 6375858207) (lf 12482895930) (lf 6375858207) (lf 6375858207)) (lf 69823216705567) (lf 6913040483) (lf 3522861))) (node (node (node (lf 112160656195725) (lf 3342691) (lf 112160656195725) (lf 112160656195725)) (node (lf 12282355879) (lf 139653412798566) (lf 12282355879) (lf 12282355879)) (lf 1925339) (lf 16846282987)) (node (node (lf 46732801187861) (lf 12080701492) (lf 46732801187861) (lf 46732801187861)) (lf 91277957943850287122169894) (lf 1531274456545656852) (lf 16175194345)) (node (node (lf 32437673631771) (lf 98967589650476) (lf 32437673631771) (lf 32437673631771)) (lf 4228309015) (lf 53332555702301) (lf 3482023)) (node (node (lf 18143888220177) (lf 14228676692) (lf 18143888220177) (lf 18143888220177)) (lf 140200551833759) (lf 59930162274341) (lf 3178809))) (node (node (node (lf 2214731789) (lf 3309933) (lf 2214731789) (lf 2214731789)) (lf 127554490237064) (lf 15906611405) (lf 7315693645)) (node (node (lf 954862087519248530) (lf 14362402902) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879702701) (lf 1540282755446259734) (lf 137454121795762)) (node (node (lf 981871590655615122) (lf 100067638165556) (lf 981871590655615122) (lf 981871590655615122)) (lf 171527438237720) (lf 1008927826794610844) (lf 3178773)) (node (node (lf 10805780625) (lf 14227767368) (lf 10805780625) (lf 10805780625)) (lf 1614019) (lf 1062975421309026468) (lf 3211591)))) (node (node (node (node (lf 1105927) (lf 3260753) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 16643981391) (lf 29140078338083) (lf 29140078338083)) (lf 98530627489893313900199942) (lf 66527500755045)) (node (node (lf 5570207763) (lf 3424633) (lf 5570207763) (lf 5570207763)) (lf 1053944578930204834) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 7895918115861830975622) (lf 10201137176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840787) (lf 1008925627905638552) (lf 210015244501054)) (node (node (lf 8117414157133615939724) (lf 13893025846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916399665309) (lf 53332690051153) (lf 3326241))) (node (node (node (lf 10268844169) (lf 3359067) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 139652339056726) (lf 15369412773) (lf 15369412773)) (lf 647245) (lf 16712081641)) (node (node (lf 46730922074131) (lf 3408255) (lf 46730922074131) (lf 46730922074131)) (lf 8707709974640019669132) (lf 14698586323) (lf 62129856946281)) (node (node (lf 88520954929289) (lf 13087506460) (lf 88520954929289) (lf 88520954929289)) (lf 103915996995733) (lf 16846151899) (lf 3187075)) (node (node (lf 12819112095) (lf 123157785346106) (lf 12819112095) (lf 12819112095)) (lf 12819325111) (lf 6913024035) (lf 3326257))) (node (node (node (lf 647199) (lf 3457381) (lf 647199) (lf 647199)) (lf 127005875364007) (lf 7315529805) (lf 1941613)) (node (node (lf 99516071190675) (lf 12483354682) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 119311307415701) (lf 16175177937)) (node (node (lf 10404368998033204142098) (lf 13087637548) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841255) (lf 6241755165) (lf 3383707)) (node (node (lf 10625473221738958618640) (lf 15033983072) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1564849) (lf 13134568224772871192612) (lf 3391803))) (node (node (node (lf 3288604689) (lf 3285391) (lf 3288604689) (lf 3288604689)) (lf 32438747504683) (lf 663631) (lf 110016382146554406048989228)) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 999917878962176198) (lf 16712007896)) (node (node (lf 18143888236557) (lf 12080185396) (lf 18143888236557) (lf 18143888236557)) (lf 1414164371814629418) (lf 69825498701911) (lf 3326231)) (node (node (lf 1335331) (lf 15435874376) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 57731273482311) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p2445857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c629cbbf09a1313631f863d189a296a628c70f189f2bb436a4c4d8cd62942625c63d0be9312620e8608988f094c57d4b9d86062e7253ac2f114ea018a622c85f0bb12d8e0ec85aa90bf2d8c42f478596961e12621c66b0e1d1e1e1ba8a5c8ebb1d743c34c418ed6018a61fc375126530f620e8c3b8b6e181261cc0ed068930de0778344838b07140bc4c35821e02da619c25b06cd2f461b98a5c968b1bec5a28bd0986308fc1a14c2f84820d225d7c0fb175d30b624d85aa985708741a3480d901a1112614c5b70bb1309e08a8502984b101431585e09847144c37f4c2181ae306a60fc405164f2c9c2ee4c1d880a2cba60dc5531833101426b4c17875a0d9a60ac23d0be1304e07d836898230044607c11906d5303608a836898170e0415783ad05d60faa604c13f04e1301e1298366901f10542fb4749888a1d244074c0580a60b02601c2dd042a0a82600c8510f091f163e287558eaa2ffe459871297fb04541b54b9187662e443874bfb8c6a09ca5fcc57f17ef154438f8b8f0e212fd61c6838b0e1207040bb4bf3917a20ca5f8c329077e0e3a58bc397162d2fbe3b7887f0fcd2fb63148beb8cd629ee37d877794f61c3a06dc00501b61cf4454877697d308dc0084be7882a138a5f2c23f12992f8e0888072957f2afc3ee4be18f9a22b25efc6570ded2f7634085c50bdd2f6e12d861497b3172c12a861497af1abc5eac25b0c252f4e18682fb00e51cfe39f880908892f462db85da979f22ac3a04bcd89421b525e5c313067a2f2654c870e978f07142a08598978b12c42794bc3887201f421a4bc18b6e181a16dc2e505b609e25dfc8b3177b22844164bbb8f8a2ee63aa88b30e212ede17e8b9e97430a345d04bb585c609e25d9c69f0d952ec62e385f0975f0eb41b44bad901611125d5c32106892ea60b281cc974f0c4c19e4ba586e2268a5d1cac706792b361958acc974305940394b9f845e09c23afc75f0fba0e025bfc28f07251d3e3a7881296a30f045a841bf8afe1c7a0ddc1bb071e0e4c0df8b7e973b0bdc0394b9b87a60da25ccc75f11761c7a5cbc25707a20d925cac0e306892e4e1e483ea97231c7c5c7cae111592e3613c820d04f52c0e2a885aa90cb2c0c4324b8b861e0c44189891712322e261df8368970f095c0394b858a3203ac0a74b83860208f413d4abd957a0cf25c0c331065e00425bfc2df00e52df62e185ee96f7170c2fa4b7991122dde3aa889f0df52dd612d827696e71bfc5234b7186420daa5b7c0df068d2db6382839496d719e43874b6984a600425b3c55d0e212d961d1834296c7223445a4b6185fa08ec13d4b5f84a609c25aec5b70c3e17725adc5dd0eaf1d5c42f4b5986e226825abc32106852d561f583cb0e752d4e15b82b908f6015a3adc8310df61d6c4524b51878601ca5a7c257078e0db25a6ca6f00212d2e42888b690b7216c3a8c751113a1bea16cc2d9169306fc0394b4784a60cac1b547c785f2095c13c4757867a1d5c3e347958eba1e525a2ca7910b52d0e17c80729683221c59fc8b110b52cf613d8279041a090a59dc23106852ce61e2838e966f0c941a14b358ea2212c2d54b33897e1392598c75510992cbe25884d2965b15743894b2b8ef22ca6455878a964f1b8c2694b25864e037c1a24b2385fa0c244b84b2185fa08ec1384b1f8aa6135a58eca8311392c6e11e8956963308ec4b64b1786460d0a4ebc9d700212bde57b897e962b23cc504807290bb228442e4b139366237c0084b11847e0d2a587c1fb02a12c363aa882d09ad2b9657289fc96170c2413c4b098e362c1e5708848960b1bcc2fa4b03917a2212580c3b30e3d2bfe350869b15fb018c222876b1156202a57dc36706d6071c08f4af98de213642fa4af7847e27f2427c851109d17ae37e85eb09cd2bd628c86fe95e7169c578c8af1162212a577c4bd0a052bb6549888695d71c6c574cae111092b9e19380e706892b9631d8a0090d322844344ae3821a0da23eac75d0fa92b8645e88ba95bf21a456ec8a111812b6e190836895b3228444f4ad790ca181a56ac5c30c6a184a569ca8b11352b462bf85a6959f0844566c32d00211f4645087d095972304564c8a1106d2b1e3ae87ca958b12f427f4ac38cbe1c3a560c6e90e22224455fc8bd11592af654b87c89577038426084e4956f23a44e680ed01be00442e385f5156e17c255cc21d04f52ade2398416956b22443744ab3843a17c2558c4b10aba134201ec063007a1da44548760955f15143864aad809e0b02555c0ed06952aa63fe877380c61d3c3b94aa78ab2169a552c24504e12a8e10a826095430c041394a9f861209ca54ec3ff09a50c2e185803f04f12a6e28989f8953329fc4594a978eb620c254ac2c1057a083c1504a93916222ba548c23f068d2a3e26386f6951b2164545c8bd10c91f3645e87cc9513061c0c2804902b2055c543c00500c61d04455876a8e8b00143a1c7450e852a16446885e950722c44154a81800a11143a18899101929fe3aa87c494fb00143a7874c94f722bc53cc8b1113929de44e87c391621f0a53ac76911521eea539c23b068529c61d08387057929be195836894db187c12d89fe94d718dc12d827894d326d44e089bb080a133a533c4550021299612586a10c0d298e31189aa94c32984525862314992986314861f14a5297e4d386291355) (ReplayFast.packedGroup 6 0x287467a89f499d3066415e82b70172197c10e8bca999b0efc4dc88df123233346624cad9246232c662446b8e0e0a4c1c6418d85fa11ac35e83a719e61be42658375031a232c6698b54831b0e9c2658ce9195a33cc0c683eb03e6079403982571a0b2b341b3446b85fa33cc2a2846b005200b464f827888d7132c1ba83a7031a0fac669892f0e62341a0c6c4cb06ea06341d38ce90df20f2c1e38cc5009e1cec2358d051a0f063c4994d05899633a466281f3012d11ae23586df0ade115c54a418d874e0efc1f58cd311960632681c28f0021340634485f8842f085c37b4cff807e052a67ec177071d33ee11e82c099f318ec4a84cf78e7226ac67ac62f0df513362c3858515f9064e26684ce831b07cc0c9818c99e715141b8837513361c4445788b1113a1bec31789ab0e62063c4d747998f32018a678c5a5085213c2677c06303be1e663b488a90f3133b63448ceb847a17e25f7c06900ce0f625d0c3b314b51dbe2a287108aeb111c22785748a732fbc031439190fe1dba0c6c571074e33a429c818d03ca01cc146838b87221bbc1c54b81876626fa29cccad0a722e0423b856e970333a465685710a7215bc23c819917420af229ccb810a7214ec1c74ce9888e113c2b74ce7937e27242bf89bc99cb013c0cc4ce186e20dd448b4ad7917a2b5a66ec0dd02160532266c6e3099a177266dc10f0a011d563aa889e99b3197c2fc4b7b847a2dea666c04f012d17ce11e85c30be5297e1ba8a5f199a063c66e4cd7896213420c7c3090a8a1c4445988a1105a22e43f687cb115e22c444e84cb0df60dc419c818f13ea247c47489cd1336334c66d8acf939a23a430d8b8d19ae09ea0c7c5450e2222cc450882d067222bc458889d0df6186c1b8830911721fb43e586f90996189c3168acf1332236c48b89a71352334c0c78b8d04f6087419e80110172054c0a5810f18231ce428e418f8b86132c66989990a8a1c4445c87ed0f9622b445e88bb031e09942f885f508ee105a0c7c03f0b86267c46d8999061209cc30a8613043a08cc21286990d620cf4008810f0e361c7403980d70af20eb40c78938959f0c2466c891d1196248c496892b04b6170c1398615159e08cc608842499b30c242658cd319b2338219cc6e70672134266cc4cb005200fc66c825b19c633145c38739195a2b32671c48d0912185a66cc03f0052279c50c8cd899c329ac5c6827b1206279c66bc21d067a004405c8cd699bb24cc5028371135e15141848cdd14d6295c66fc6271695337648789f1144a336e01f8cd9959a33145c3c36906ce04445c34cd7821a052a0c7c3eb031e073266ac3c706cd1fc608680dd0295192e2bf871b0b4a192c22d87f10821334e0f781fb0ae1333652f83750a8a33344978a5b0e2222b445788bd116220cc45d889d19972804658c6fb06e2186c313862d1356294c526825b1962170c6654ccd94be0dd42a286730e2a22bc458889d199a334637d8ccf8c4618bc4ff4ccd8ce61c5445788b1113a1bec30d86730e2a22bc458889d115a22f445d86fb06e218a431789fd140a27d448f88e9133627342e1825b192e332e3098cc9875a331e34c871c8a6f14dc29a84fe998b0f241e3807299870e6c49c4b69805a00bc30b4b43860e2d0a1ebc03f159a0f541b48367021a2da21eac3d507ae01ca52fc73314bd12b624384ac998319cc3178ca0997f0dc44cf4097807e025a65ec63b19771a0465cc5c50be1297e398854506ea297c49786730e2a22bc458889d196932de31186fa996b1bec317891e993f186c5a5c7510e2120c64188b4b0e292ee65dc889e94bf151464f8a5f079632ac38a88ad115e22f44588833113a1bec30d8a61196232ce314862f13f932c612d836706da1bcc07d81150c2a28ec20d8caf896213d2655c6790ce6293252fc3711356297c652c67314f5327e2a28371194a132c65683cb1956327c37985c706d200ac08680109957132c6568cab06d20d9c015810d041a0042656c44908a615ba655ccab00562b32655c36d005a2b3264fc4cb0546327c65584710bed32ae26582a3193e15bc22984170bed32a608a8ca78a3a054a652c9ab0ce61c5445788b1113a1bec651c62f1335328638a87518ea222ba64fc4770d26115c2b74c9d969e0db40a5802d04b600fc50c80728aef0f2c0f7811106da15dc0a58269031e0faa64dc49b0da932662e186108aef07340a685950a3915c62bb844b0ae1325e31a825b0b860db430a8115084932162e18c84992b237c0394c938dce0ce42694c918cb20a6a647c22f051e0ada404c28f04351fc63f887ef115622a440d88090946111404085490b4d323625b857b09e1322e02781ed03451fce44c87f2991318a437d4c87913e2284444479b83be1fc4455879a8ec722643b14c858d5e1842598c43509e22fcc3ff4837966220da641c5030a0a130c2cc4b35966a22ba0a2c08d028a0102640ca8b115931fe31f86fe98fb156438848139026111263dc323073a0d225a4c36b06d20b8c5a44c7984ae0d9a63bc36504ca0d1a62ccc5918c531d63838bf098e70c841a34c71868e1bd42734c6f874a0d2a636c66b0e2931ae018821d04e131a6372871318cf217c2ed4c658b7a16fc5404c638aa21342630c23f0be930a62028c2898bf0ffc32f85f698bb12c462dc4d118b320c442888b70e21315e2bc850698ab)) (q (ReplayFast.packedGroup 6 0x122c2cb442587f210921ebc3f9084d0ce61708c90828b00a40a2420589162f1a07ac0f50f160812116c69f178108161ba82050aba035c5dc86fb0c3608b448c8711117222cc3f688a10f9620b45d384d7043a17541ff892b196a3404497422d845a1cc41eb422d97721bec30d822d0c961c4445688b9116622f43f688a1106622ec3e5882d0672135c19e83ff043a1cf46808339067a087437d861b04e6096c6678cca8e7b22cc450882d09ae1bec45c87ed0f960ce419e85d5142a087426884b1095e186c3bc8273007e095c39e8073146e278c5668d068e7b33141b1848b0912141c50643d797721bec30d822d0e7a1c4445c88b30fda22843e5882d174e1de410e827304b6333c50e89eb07ad1cf630d89b3137227141eb862904f608f44e0464b93921c4445c88b30fda22843e5882d174e135c10e87510baa0ffc30d8a510bf21a24656422d86e2265438888b911661fb445087cb105a2e9c26b821d0ea217541ff861b134e17e4344899b0c5e26aa102c37506e224ec48889390626081438888ad115e22cc45e88b1114220cc44888bb10962274416882b12aa1bec44f80b901b208b44a88bed0f5208f44a6422d928624f449f86bd0e72252c39e864b045a2522325c4b10afe1ba426785d319e2192a39ec945075a33145fc803f0e7a252244fc711115e22c444e86fb0c3622cc450882d11721fb43e58ba709ae08742ea83ff0f5225342fc868912a120ae49f83cb0e62254465b894f04b63412102c313128624f4466893f054615442a5855b12961ccc4aa873912a22fb44a6823d139e08b44a484b10f52226c45e88910dd2081406c80c518ca253c12d8bfa840b229c3f687cb062608145d347a98df632dc30d894f0dbf096c13942058962226c44f889d117a22844588891116620ac374870f040a191c3d486df108a2042116c115159a0da2102c4b1165e1ba400d82050459273e4a283ad198a00fc138827b04b6186c4a788eb956a1bea3c5c0f507320dc41f583bf07820f0c670899f127201cc2ae80d7007e1c4445788b9116622c43f688a1113a1f2c41687798df60ce430d8ab906790e461c8806282f300145e7877881eb06342658335074e05e41ba8ce107d6248c07a47418e0a1ca236fc54b169914e629c83bc81eb0e9c07a8cc487d309f41bf42d98b8617c2101c741000903d6027819f034602a407a4179874e0a8c0c6812306e20fac1d68179090e23ac4e7899f199a080c1898a110e7228745f689f5142a18bc11e83e90df505e61d383eb05b21e2c66283c70792013c645819f01ba05e4225845708a62a540088add0dbd1f763ef88b1117d1b7e02783cb0dbd1e2e16c83a707d60eb41b882a311b2265c4ca83130406269439c89ab074e2fb44d3823d133633dc1f4c89b113e22f445087dd11660dfc387827d0cbe0ae2101c3130aa21c4445688af117222cc45e88b10fda22843ee889d0f9620b41c0837f02aa080c05c819c85b30e9c1f58371077e2d444cc804f19161e2c1f480dd05b12d362ad844495bb1ce43478be9056e085452f4ab58d3e29e644f8add0e39297e01f8bb68dbf1be439d86df012d0a4614882b88fc70e04236c7ed0fc5115645e87dc85b3025c647823d0dbe11b400884550d1d024e04982d891a322bc53c8cb69017171c10d47a782320da239ec1150295080e2a88ba718c6135c37d8203096a175400d8005045a1cf445487a68f6b189c37d47b1917a2ad23a6c0050b821d343f588568f170e840278c8b057a0374681476b8e0e0e323a7c10b098e02da3a1c291043516c606c85af82be00143a1878c8aef1114354880b115621e22bacae111350fa61d0819f06cb0e1c15b418f851211143a787b4831b297c679818d12be234c0c7836506ea244c566896511a60c1c5c3436592ca234c1838cc4831f063c265857112ca234c2a283350e7216bc2d88711115e22c444e8cb106ca33145c383eb06520eaa1b2c09708f2016a0c7c76b031e0fa42a2817b0aea2594469895f060e0be41b2807301ba04445a6418f831e1daa0cbc57909fd063e2a2817b0aea25944698711115a22bc45e88b1106622ec44e818f0e661ce464b8974831f15140bd85750996334c1f58711115e22c444e819712ca234c4af86f9031e25c439d8cb707ae15dc6548c9c831f048c398818f12e91dae1ba891286cb0c1c17c80730222052c1348acd06c915d64b288d312c623441d683cb077e33144ba895b00ea0c4c38888ad117a1f7445d837f07021c7438f864d059e06c429780630ed622ac3c587b102be000c144418d99e6063417e85749a0f046c1b44ce988ee11e415e45758aea132c2b8876f115e22c444e873919630dd465a892e959f0dd44654575899615d42b88cd3159e1dbc45788b1113a22b445e88bb10661ce43998335099632c46568c978df6332c5f6862f199e27f44e68c96959f0cd42658cd3196215d45678cc49963001c015802901ee052a567c3bf0796132c6698571007e1ce43b788ad115e22e445e88b10fda20cc45d889d0f9632b467483130df62b3c3178cb099d3271467a89b4995b296c50281958c5e1d420c6ccf3031a0bf40ca4c95822a14122d6c9b9192906561d381f507d60e9c0fa8545075a0dd439c85af0b5a33341898711115a22bc45e88b10fba22741c0837f02aa09f4674804f032a32b40a98029198a) (ReplayFast.packedGroup 6 0x35161d283a31269350e0d683809a83252c07188569a7f156c338870c9a7b11fc24185a49a770c9c4284d3987e60fbc2674d3788fe12143654d359426278447e8afc9a67130c37b4d318d361812697caad198934b62e385f69a570f2c1b44d298cda19842eb881314fa12d405f84d29a4f15e438f4875941221d2692ca1d001e00340084d23848a181a690c3bb0772310268fc0e3162534760ed85aa9a37038c42a4d1999ee0c644cb45478a8e169a68bc47f090a1b4a68ac84f0b51344e1fd83fd0ded344623f84830b51118e23184d688c3134423084d29a1f080c3d54d0b9a161622686c3f307de134a685c4b30a4e1342684c4b30a8e15f42994d05835206ac38f4d03890a120c38d4cf787e60fd43d84c918b063242679c3b519bb1a8c38e4cd38cda2032666c69f17052cae0ec855309362caa665cab919630eb41f54cad8af232a634f871a993b19842dc85da992f12cc2a384d099230edc38f4c8b95d21b325d6cbad0a05319620d86990c2130d6251873f10312fe659f880093e3260c4f84be98ca617525e7c36706d6071c5e3c0a7023d2ede4cf800f001a21425d6c11b0b3213fa595cb2b0da52e5e065855309a12e562e186330be10b96308861505ca173a5c1c71b159613c25b6c4050bb92d362a3854f10252ce624e849115292cae4478add909e16aa566c41b08692ae634f871c956b1d2c3fc84209553200c4604aa38386072c2a14a958afa160c57e4769850616fc3b44a6d896a13424f8c00f001a21124f7c0e310a527ae192823506851e0e3e5878293cf0c9c5ca49e3892a2bf24efc5050a0200bc26184c5001e0fea4edc64d13af00143d98288820f02840af8b2b020d274e007800d106521d6007887493a3003c0068852939f09fc54349cd89022aa421149b38c66170c4ccc5f50be225f6239841692bf1acc308493f838202bc090491d8dda1392479c329045e094c1b5836702220f44039803f05fe09c23a0c0e1021a22540a5874111cb00fc03948e1877e0e64467c2fd07d51dae147876b001d11ae198846b001922f6384854291770e641c383df057922c62e286f6915f0ca41e98b6c91570cc419784529153038461a4315862a0c5c3a248a188ea13a244fc47708e613a243ec70910fa0e3a44cc7051671225e2be857f10261d243ba8a7d0b761ec244ac3310982042c449c16f016d22465a8807302ca0e2a43fc53b0e1221fc446c32f0725222e37684e690ff1c24229887d06620e4a43ec17508a521d6006886a90e71bd4197887187ee13a201ec06b00790046483801090af23ec42b485591962152429c90b10a5214646d8850908b235c422486b91e6275a41fc8f7107d20ee481883a9067233c419482d91fe20b2415c90f1055209e4698826904b23a4412445991de1162410c8ed10411fae00f87ea87f300bc1fc43ed91c60fb2325c02d0c951096244842487af12241eb482391de208a211c481084510862408420883f120420f442387e2108a210c3f10841107e1f8841e88b3239422c400f801e1162006c00d08b100464f5801090af277c0084855923a0042429c9ef002121464cc8010908b25f4008483f93b6004241dc9e7002120ce49f8010905b278c008482b93e20042413c95f002120964e680109047274c008482193a200423f5c8e10021114e229801087f30fe400843ed87da00421fdc3fb00211126224801087ef0fdc00843fd87fa00423dfc7eb0f7d1ebe3f587ae8f3f1fac3cf47938fd61e4a3bfc7eb0efd1d963f58764888b21142224063908a018a002c84500091e4642287908ff721143fd457790fe15da40fc87f10f9205e43f881e8f4322643d044bb913212ea3d6c8990f591dee44c877a8ff322643fc477191561dc23fac8ab1759080e45582028ea722a43a9478991521e223f6c8a90fe9082e3f6820a8f6f1fb43db47b991421ee200ec8a10039200e45088028f5322c43d447df91621f7a3b6c8510ed91d1e4288746902b214441d480790a2201a3d1c88d0f45119e44684668eb322343ac4811911a222a402c88d10d51f2e44688048f4b22f43d24533917a14ca16bc8bd05ad1da645e87688dd3225c37447b9912a1ba23d4c8930dd1194643986508f4b21c432847a390ea19422e0c8550b811e8642985c08f2f215c2e04533907e14ca25dc82309751e2e41384ba8eeb209425d4771904212ea233c81508cd1db640b8466888b204422242d78f720b5a105c7a504151da63d0820a8eb31e8c10541b98f2e06e2042c7750109018e3b880628ea71da4031474b8eda018a00ec75300391d1e3ac801c800b1d2c00245778e8e00120ddc4850aed01c61fa8c64807b01c40dd4021804200f23bcc1e319b917ce31a85f28e830ca45cb473d8c762e0a35dc62d14d90936012824c820b008c082424f804a093a25dc3f3097517061fa85c0894711fc251441187de1042354c4850d511aae24286aa8b1b120c2c64589890616222c5c4830b15104e1f784128077008401d4423804e108a210c0270841107e013841e894b11fc252410980460422083c023020d1ae61e98740882f0fdc20b404180520102255c487095512a624384a8823f00ac08f41218056048208ec02b0239192e16e8aa28bab123435c4261805a09822ccc48b0b3113261fd84c888330fdc20c45cf891a1aea2cdc3fd0b9d165e245859a884f))) (q (q (ReplayFast.packedGroup 6 0x382a710c6630e1d335639789c919ce32a262cc6a30d3a2bf2579c4b10aa231623f3caf30e21072e3f3872f0e6a1cdc4e489c5137e072c31e8dd31381072e39789c90e6e26fc0e589190fce1cd44e284ed19ce388446f8e25118a213c40389b5084a126c6f381351c16270c70c86150caa1bcc66a85ce9c4b1c7c6c383ad0d321a7c1b389c30de618e43094dd38cd6186c31c89c3136a16dc24d841d1ba5388e31e823d04e5388639789c90e6e26fc39a89c50fce096c4e1869f1b0e22fc4628a93100e1c3c339866b12b6270417e863d047a09ec01889b50936382a70fc49b1c3b18945d94e1b83b22a9a6c8c6730cd6256c6c889c09c3318e430b47e78fce385e39a89c4886310c409984d695d7091430547e795d61f9c4dd4e158936154438688b3116a22dc5de8811109e1b2c6b585ab0d461a7409881d51b05359633584050c5635cc0998d649c271a7c6c24aeb937a1cbc4e48737137e237c28586ff0c3626d424d863d0c7227044e183d70cd61a7c5628bb30af22baa5eac63d05fa08f413d830300811f9e39b89bf0aa21cbc4e481cb123223744d889b70e2222d445b8811109e35ac3f389b5093616ac2d28e1103aa15f44e0863d17aa197c33886630ce62bf44ad86a3047a1b4c5ca862513852f5670889c118a21b4431286991386170c5ea4e118cd618ac62847e78396246439b89bf0aa21cbc4e48711116e213c6b588b3100622b4570834d11ba26c44db89b5093616ac2d281d50afa38441c887e7077a1c7455c869d0d8a273457e84010869384635182c70e392bc657887149c1f2a4c3874e0d971e1c3a0e5c73703952b7e55c8adf0c1532063358c3d18cb320438741cb937e072c28986fd0a3226d44de89bb0aa212c439787351392339c4e2849b0b4a2c24424884b0d3e2a0c4e18dc70b86319204dc09b02092f6e2e18bda9c17189420e843a9c1326f425889bf0aa2339c38888ad116622dc5f98bbd1b93213c67884ce8e4f045461385050dea1c9c1b441cb8dfe072c6e44e078e1a2bc42d241cb98fe072a41bc83709e1072e4e286ff137e072c4da4e058a8a156427280eb127530ee30e869f187508b630e822c987b1a7c61e4e038cd62702700c63d0dfd37fe2bc8ac49bfb217c38a4acb8a8a1cdc4df8d870aa215644de89bb127612f428580ef09c9072e2ce872f0396272434f80fb022a26f4673841d1b0e2b2c27b4dfb87462d5a0e5c9b50396073c0fd81ef137e24ec24d8df98ab216ac6fbc84b15532a4c38841cb8bf6072c4de89b50c361bf420e81510e6e1cbc01889bf1392126c34f843b1552361a0e5c5131372237c39b872f07ae072a6facdb909ed1ba637487b1158e20a4456833d09aa175c3894df38a0613fc0e480a7023937c63e888c1037d072e282850319061bd40e58d069bdf10743054ded882e17ba6f5c6390dfd37a631585c31381379e24d85a89bcb13ec30a4de3896213c25e0c9c3178227026f0c4350c0a2a2c3ff4cd38cc2334a5a0c4bd09c519b624d85b70cda100c5d98b410bb1377e2bf8a95139a100c21a4ddd917e23144618b3f100e20442ee843d0da6087401882eb04e1376e37186049bb3172437b49e38942278a6ebc6e30bbd37562bf85a49ba71a7c5d9886590ca18126e8c49b1369373e30288691182361a6e6c4b109a213c46e5ca831069372631c89c29b8f12c42658a689b8b039c5894dc3897a1bda6e0c325188d36fe1398277011e01026dec5f909be1bfa6ddc4710bf136e640a886c9b6f322c6c34db584622c4a638c34718e20c9c19283f69b67170c30a4daf937e142c6d74db18dea13926d7cce70b4d36b61a486f3064e0c941fb85f69b570e541c6839b02ed36a63dc88b29b4f032c629c55d18a62d9a6d2c50b1589368e25884b50c12080c3fb841e9b3f0b746cf4da1866205a41c74d9f842a0a6a1cec23b06460e741a14d9d86420d9a6cdc3291711366620f87f910192f8e20c84e284bf33141b3836904be2f8a6cbc4b709722a026cac2970435364e195832d07ed36466a68b649b1f0e9449d4ae98e362ba43654d8d8e1e2bb43664d1f9626347c6c5c3270689362654288b50e1d361e2bf871a9b0b1c3c57686ca98cb2fcc57084f118ca1c6a6c1c4d7192e100457e4b0d819615745868b669b030e941a24d7f8bb21b8c267479387020284324c37f070219240af8793102535f6259854b1ac33584388497d972a25f42fa4b09961216926bdc96b074e252a582c937074e255a120c241160a2d926bcc34506960c9c1928241104d35de39b8a429aeb24d44f388269ae715446b8cb0d0e1935be5b38af11ad135b6193832510a535ae25081dd160507460ab81d1030935a624d8d6783b22c0a57fc6d50d9a128424a8afe824b1544258857f18c613cc09285a69acb154424d870d087a200c4594d6387620ebc3a54d0982b63422586cb0d116535864598bbd099d35265078d48955b253c071883a86070c0c5564d5f896a134a6aec8790d51207e2c486a9103e210a6adc0e310d535660d283809aaf1b8c3044d55890a12042da85c30c0a285a6a9c80d0b761d1266ec7f51a42337457e4d518b9609743094d4f86863536193832516252d961208b649a5f34bc1f5487787661c7233fc67f088a21da0d7c38506fe06bc0af4d4b920a27a457e4d4991f2277457e4c05980a105a6a3c69d0e39) (ReplayFast.packedGroup 6 0x2ae438d833d030a0b1c0db857d062e05841de87910fd13afe1cd8acb07d53af639a8a529d771b9c75ccbbb06793ade6e58bc49d6b1cd451d4eb395261c32758c3b315713abe39a80109d5b139427180e707ed0b7e16f829a9d5726841b789849d5326241b789a49d4f2eec5d34ea5805200b413c4ea3958e2e9a750c4b10196157433c8c549d3f15fc73e4e9d977a3a6e4598d1e9d3315446fe4e978cd63a4274acd2118823a4e2c1871e9d2316dc30e85da8d8f15fc5f98ae1178a0d5c0df46c38afe3a446c386c70d86381a748c8bf118a2a4c427870d0d92169273cc66b1cf13a3e397873514b53a3639a8a449d171cd45174e8981fe0ecc6f88e76822f0cb408b4e8793460dbc4c34e799cf21c32742c98306de267a08bccc5022d3a0e1d4834a822f045c03947858f0a04da740c9ab1cff0dbc4c74e7d8ab207643f34e7b95262daa73cc69f115a2a2c7394e7786320ecc1ae4e758cd61a7c6328e738b6e18743034117822e0da2738c3f307de1352737c9e30d8e1e92736c1c1023d399e195825d06d5023e139808f04ed396e3398bca96d3096c31c8e5b1cce2da41b3836d0de600ac21286149cd7035c064892496d318e45b4825b05ce183c734c6150db700bc212460f84b618e43078e611caa1b6c13c4b6984b618e470c8b690849399e72d825b000e399c2128e189ccf096c39a87249ccb15643f34725865a0d9c173872506d602cc7308bdf97be173a72dc25b1cb6303e1968c0e9cb718e437f8e5f04b6396c13c82db0db6096c730861509f6398e1ef836c9cc31bcc2e483670e4a173a72fc25b0c72386430984fb0de60daa72ec5c304660fe430a4e5b8c721bfc12d8e551cb313ec1b58e5786560fe272ac02904b618e430a8dcf8dd61bcc2e58d1293a725144e94b83883a15fc6e786e3170534ce3818d329c9f08e459b4e4d801e3932263c4c70152150a726c00d08b20ccc68942918d060a42723c6670e1d391626986e30bb134a62eb8d290966134a717c49b0b49354e2dc8d529c2f0c1c17c8cc500e63826088836c9b5f04542868aee9b23072c4e38daf137e36446e8c559169536460e58d91138d319e6338b6a9b5f072c4e38bed0e7227126c8c62d1369339e2a6871099ab04440a84c8582a606f40a74c15858e16ac2d38083036e1d2a5e0c7ad0e952cd61118744965f03041014acb83e62b2a569c6ad0b92184a565c1e500e529a60ce819908f201624dbc5c30d12305203ec07b00fa1b524adc013082523763188c848f0301f403c85a88e572b4c30541cb839639321accb350e29072e0e5899506b20dbc4bc88dd136226dc39583bb07721e0417582fd0612256c4e287370ce626fc38788ad116622d445b8ae1177a20444278cd5137615447178d6b136a126c6c188df8d3a1b423c0c1cb132a1cac1aa8d9110ce1e0430d86390c7a39145e047818dfe072c4ca83590e560eb46c8884b0e6e26fc39a89c506de25e43c083eb074a24ec0ec85591ba216aa3c0c1cb132a0d643958d91109629a438788b3177a1cdc4df8735138a22fc443878107720eec1ab836f12f226dc0e788df137638bc5978d6b160604dc009849b0041237e0e5899506b2073c39b89bf0e6a271438b836f12f2048c46f8e031b5e33546738e09159529a60e5899506b20dbc53489789b23072c4ca835906de25e45498d908e57072c4ca835906de25e43958d918e1e29a66c88e168e571c5c45688b715c2213c38f871d1c8e1cac38b81cb132a0d641b7897911ba26c44db859d0b0615f4673850b137626d439a855114d227142d586a31c9d394e28586fe9ca312f428584e49bd319a43874cd591be072c1ac81230e6e380c4de89bf19aa361c4e186991c8a26d4212849b0c2237a436a4e4f8d3a278a71bca931a3f15443884a6986b2076449d8d1f13821cd453489c49c5f0d6405c80cb12760e946378345064e36d2704c6c70b51380e28586ff0e5e18e41eb8e029a9f2fcc27b411d8392047266ac73719a9347e1d28d4f0472347a702c40709a52c1e38f8b070b4d380e25e850b1b4a2bbc6f981c909ca374e29a85989b8f02fc0678202991702ec3a24c2395721a7c6454359936a24641ac872b8e6e26fa1acc359138618e439589bd184638d43978e08984738dc37f472b86b2270c31c8c2286b30d6431e8c2306b21cac4dd8ccd8a323802395c9bd083a1674258872b138a1cbc4de89c919ce3332395c59d0e550d660e58995138218846e98c23137a107457a89bb0aa2371c717882906b22fcc6574dd38c7e380c4e28e05137a374c7264e058a26126c3108e051c72393639789c897f317645fc84349c973234719ce330e2129a6315866b080a15445348c458e2a1b8c6224e038c7e18f470189c49c13144c28d85191c1139262e185c704c1391e4e4871d0dfe391631c863f13861a7c4e24e4383de3906075814c9c7f15243884e3d8e221c3c23285491019382670489ba9c770eb40e783ea9c731c345768bb29c0b15444dd84bd1c0938de4e084ed0a3614644df89bb096229a44e2872b8e56382271ac6330dfd2b7e34f8ade9c672a4c41a4837906e1692718c5810af62bf2717c5d10b6e371c3048e2d900a20ba715c559189d38a634c8d86989f313c38a4e278ce61c52534c66b0ba2132c2a8883114d12cbe59784d7137a154428789be9b030c846c04e258072)) (q (ReplayFast.packedGroup 6 0x19ac3398a3712d208f413d85f1010e171415082ba97b718e412d86150c2e1bcc3928afb9dda2bea098caed11be1894315813116d2292a4bec5c30c220b9422686531bd904c657686250c360de446f86bd084a04c412d85c31cd104c6576812311be186c37f859d0d7a0de431284250a3e126c4818a391432311c2bf897d0a8a15644a78c75039620ec0728d7317b6087411e896f0ce62f2c38781311a2a22da6b9c06900821f1a5edc32d1596045c183827b010e066c0d18e6d17130f741b4497d9c0e1afc58444258b3a1c5c0918e53084a00b412d825704a60f5c50c8a2d01a2154458d897d0bea17c41ff865f1ae525f610e8ea71076072c196897c9637394c37987d901f2087475383fd039625f608c8b8881f30c1c03386f30de209ec1fe808d010e046478b8369040a16641ee80b70a6a067c07c47d9998a341c03944259ca6048c2128a2d01a215446df821d04663a9c41d81cb065a0efc1b344259ca61f621bccaed11be1af4091842506f2186c312862b1ca626344c5825b0fb3397c3928e5d12f90de61bc898b0246237c576842511ae167438b8eab1aca26121e8c32904ae0f441b3442591ae1af44c384251e3e263431c825b0c2e185439286f315f50de646b8aed11be18f41bc8987084a3c7c5ed898c86f318f4729898511be23544bd898115da126c37c834d0aa23854331867116360de44c687d90d3e1fd42be8b089d23213c6f34e0d86ce380e37a84fe95db237c576897e9a1f089c3378e9095db2da409187170b3a23a470689f91d5627dc4e588e7069a0f5c4ff8aed13fa343c3398e0312c2094c762c2fd1c45343e34f85510e1a22b4570871b157215e41d68f17180e2092576c69f0aa218743358e791d8a2bb4162820104563b6412684b51a1d3aae72984bd0a1618f431c83d7175b36945d68e87889614d45f14e0d91d2048c2768425188e380c7068d870d321a7c4ff825b1c31380e32f866b0ce627f44b0863d05fa08f4711827b0be2095c02085c5010e0b0415d83990541237e54388df1e112a1e543836f06ea26b2543c99106e625da46fc1230b3a1af476d8f2312ee235c78388df1d56380c7438425150e262c33586bd11ae2a1c4c5862b0afe23544bd898109362ba434c869d0d46184470c85b50de2086479285d907fe381c1fe85450ab213a407289369e4b03fc2bf885910c22fcc570884f09e606fc2d285a90a520eec2aa81dd15f92a1e38b85c30c2a0b94308824504aa299c32b8e8909821bdc19881ca91bf23544bd8981093635942a8898b0b862c6c38688ad116622d445b8ae1177a204442785a50b5635ac2be85830262135c26883ff080e100437184b50bea337462c823d11be1e9438e8957058e0a145434b1b8cbe19cc58d8b949e0f3c8c46a897b1302048c76d8f070c4a3c7c7438e531d56359470a898b0cbe19cc79289569e47048c76d836f133a23644cb8f231e0e189478f8e871ca63aac6b28e15134e197c33989591e4b0bf411e8e230be209ec10c804100d20982791cf2506de3c8c3868edb06de126c45c88b3116e2b1c5de884f0b4a16ac2bf81311d0e394c7558d6509a2135c4d386e707fe170c2fa8f27843a0cf2792c36f132e23644ce88db0246126c2ce85510aaa15247558e031d0e15fc79288ad116e2b844278d870b5207540ee8c589e4b0dbc3878f238cd6269c32f8673172a08f44ac4f21957238dc45f4edb8246167431e86391e0e3c7c7438f2106de236c76d89a69e4318e47838f1f1d0e18f4091859d11ae262c76dce031aca3aaa6eec5b7118637744028eda9e3f189434f8b829e3b2e3c55c4e338b960954309497d8b8625f2095c545025638ca623c00b188d38ce71984f6825704ac3f34f1b97e613c278cc579160d349e69385069e2f131408c850696db18842db8b6c9cbf397c37f4f15893a16a2789c3a102d20682624c6210b6e3122788c40308122a02787c36b038e0d9a786c4051afd3c2e7788c729e13266c1b7897e9e0f26341b789a88ca31a6c14386509e0b12c47654f03902a2182780c66f044e1d5c7484eff805600b41b6411f865a047a6bfc71311662ef442e8d7e9dfb24e41d389589df7089c19e4ef992920e9c4b44ef78c5610145de885d1c8a0cec612486590ca1b2a77ac4c11de61bd41a34ef384620fea778c21d1d813bbe27384e507fe15146fe85d888e3139c272847108313bb6015802d06d53bae24d83589dd32cec69d83429dcf0c9c071834686b307642ac83589d333a646144c658cd616dc6328608988f0cac6234c078656301a6abcd5709e93b9632f85ee9dc7096c1b54ebb9d76316a770c6730e1d39b60578e6c9dbf0c4c76ec0d10aa23ae263ac329077e0e6c1b4836704ae094c75f82fd060e01cc44881c118ea0a6a76dc2451ce52bb633585510d9a2bb43864db78c3a1a7c6db4ed98aa20cec38a8bbf18c53b5e2a8857f11662134460870d0b4a1b046c34ed5846220aa767c69f0c3a3b3a769c3a513ce215c59dc3251675049e2bf81269da30ecc0df4ecf8cd63632766c39f06893b2e065855d18a93b2641680e312993b1e49c89e706863ade1188850824f12c4093813102563adc63141278aa2169c424884b17e62a0c5e2812719ad39ee73d88be9d8b19ac6fe8e969d8719cc7064ec18cd6362474b47e98d3e07642ac8711115a22e45708ac70f2a) (q (ReplayFast.packedGroup 6 0x16411782909d330cd40f789170e6a2a1a737ce6f12ee1cd44d6818d1ce326840758ce09cdf05ec734c0e310a20c947634e5f8cf2089c72f488d8e0e2232731c731135d39862b68565176d397e3e28ba69cbb038c11a88509cb31c240b6838e99b7131466d477d87221df40844e558cee155438a4c5d8aba3172718cd1314ce114c3854809865e172c11788089c5b12f46f984709c2b201c21a489799ee225a632c61d18c9368e1f98da297ab0e9c5ea4dc1847e3ba23a0c0070e8110961f884249b2b00246e048f3801223ca6c1c6391cbd0b7e00382de99e317346ca46978aa21c444568ae11b0e2fcc258857f09e222cc5de84cf116e213c67881bf05aa2f140d984850046169c2d280810e961fe4210845b0ea6206434f84a28d231a442268696912f120c44b4cdd9a063372364c47f0d91345e7388d8295ff345c57f4da38dc6368a60acd11182937e61f78f109673120c59c4ddf8c423a6262cc48518b1278e23f89e29bbb120c71844cd8906133254ac483152910962418424822f001c08b49b78c6226da6e0c00b1b81365e1f98d969a97286c6a54891873622423b5c32f0ed52d267768b489bb718d472e4c478012311a61ec61d18791da618e876890e70cc443942df8e120b7a614c621185136561978d9486070e9c18149cd804e2732454c4c5115100f6033803c9b671cdc7464b059a8a2c126adc0ef1ab5346e0748d1a92bf17244af49d19442274244ac0e1112935361918d4c9b5711d402b43d7805e0f5a4e3c1cb138d34c625984b514fa1ff4409841f1a612bb61d28aec9b3316dc258841d080a1824269ce2d09a534be0e7814c9a53107425885b70c4210142ee885910c22fcc4038a9709ea10e426980fb006202e40a74c85990a048268ac49b0c4a10d264bc41d140931ae5028bdb8ce63baa5a6c067007e04840a84b2b8ac2159c0074b27881208ac2ee4b1b92fe3c7c4c346c98d9239ba576c9e715672cec415446988d212b2542ca31097a28f246fc5b70c42176a43ec395038236aa16fc1750662002c22b887d05be0e4a417c625083a1f923f5c08100fe1b423f4c3a71a5d1f965f98a8b1bb613d23dec0e512a51e0e19688528cdb096c1004661877e0ca41b345a184e608bc42944258afe15f46cc43ed81ca21121dec0f905b50de656c8cb685b7167435e87170e75080631a8db2826318ac24d866b0e1a381c45988b5116e160c4018811109e1b2c2d5869d0d4607746ef40f985b603e41bc8aed11be167438b8625084a0fb476d81310a163aac01588ef005e01ac64141318bf604c40128f1f0c4a1a7c24d834d01a21fa468682010b6e19b420287bd183237742698de117661b4c25a84810cc20b1438d8b4d152a160c2d0877f0072042421e8783026d0806068834d1426318c25a80d11a1a325c01286250d3e126c2a88f211c2a198c33884d716120b443fa8813080e160c3f28a7d077a080475347e9804a189434f849b105e2ef43e58a85102221345d986d305d60b143f48a13160607540ee87530f7619cc17847e98b6e101421e8c6b0bb91ef6443888915062cfc40187e91ded0fb6576862501f20fb446f442595da189407c837911be2c6c59383ed8c7a1ef47298c0f07da00ac7318ea487db18f421283fd15660fb441087eb10d6197c70a4b279e3e2f6c5958b27146e394c6078a2b1e420eb4603882c97b71a7c01588ff06da39cc1d6886911822ae2593cf1f0c4a2c9c595c625093639a2593c5fb07ae167438b8a371d561a7c51580d118c612bc371860710d2230438d85790dfa13fa58dcaed0c4a1a7c07c849b11be20a44178a8b15c220447398607176616d432f871d075a301c1b3836d065a00ac4168ab38c7a0fdc2f74a9d8b6a1b8c54e85f48fd316dc31580d1080a34346f0843d164e009c2408037044634a2098c49b145a28ac3128e6881f303e446f825b15da00b41eb82530936167438b81310f7a0b6c755869f1cd228ac2a88b090af23c5c41640f986f2237c12d8aed005a0f5c12981310f7a0b6c07c848b1e2e208a07cc69f0e2e167431e8e5304b600b41eb825304ae126c09187e90626361432f8673156621ac4b38117047a03e42f84ab38c7a167409180d10aa23b7458d8ab28fd31a7c016863d1ca6094c1a681cb18ea366c08c883310d60fdc1fe80c9165617d410e87e8884b301c11983df04e50b6e16d87bd06f22bb446f859d0d7a1c5c4818eab145a3594525863d08490b6e3de88df0d7a18e412d8e5f0dfe1c9472c86151caa0b6c73047bd91be1af409187bd0db62f6a3dec13106f22bb446f8df90c7a3b6c4f28901142e28e4525857f0cd61ef44b7849b1c0e2dac57485550a92384445b82ef109e31640ea8de68f7b28e42bf8a1713ca126c1518e0715d215542a4869d0d461fd43de8e110e1e0bc445b81dd1a293b6e24d8f1f146e39a634f866b1b0937e60918df91cd23c7c47b8c47107d39a66fc81231206311c41d4df9824635cc24d8007013237e44f28a17147228642bf811700ea0c1c73e894f159631d40e583131cd20fac1d6871f118e22fc462846d1526213c1c087110e1e379c295855503aa1922734ca17120227941d3896f0ce62ba4703870f0d3a1a8c2aa8549115a2bf45708c909bf3002c00381231ae6126c34f8f1f141a045c1838e69039631d44a481d91bf139a61be8d850cbe) (ReplayFast.packedGroup 6 0x18a46e0444f9046283456d8a15089e260c07c8a21197e208c5068adb142a113c25e86951e6e398c49183bd1421113e25e871711de12242278451091608fc58b870b1aca267c78b83210dee171c1fe4d6591de08fc671892301f20dcc5104ce38a1a3c9256dc69501f22fb4510482381f2288434a8823143228745f68a14943b122424685c30c6a1842411c9f506b71a5434f80f91442188c20e8cb711362a2c570882f0c162ae407d824506b60eb41b6899e8ed7126c31285511c71111e2898e0081f303e46718a15047e18f434a876b143a2864223882315b62ae445f8a930e1e197c2fc8dbd082d2b6e58b89b90e2e23bc1d683b3133e2b6c6038321014e38c2671c695143a28643b5869f01f219ac760870f043a22b458b8a8b15c226e47398ab9076609141d68d9d133d03e607c876b8e5e289207cc0f9143a286434a8ab919c622fc1228a930e1e19ac3398a151d8a259207ccd650e5e28946718355133e287450c869501f2248c79a876b1419338e50e8a190d2a338c49180f91ac9338e6718d658e6e2842671c6950912122c3b58a0d1b4a144c5048e010aa239e450a476b8ed61a5250ec6950912123450e8ce31c3218e450a899f0c2219ac37586f30e5e1bfc51287370e1e28444568ae11aca283436381bf14120eb41d989b91e92146474289229e9311441ce83971b3e0e326b2c4890c721cdc50886ff143a285434a848b1b4a144c50489f51aca248a64cc6950912123430d86231931208e11f8347064a0c9c4114f478d3e36327a2cb7711813b9e77388229e8701041384f41996e286279fc41d09e1338e12d863919c536b60778dac9e7b19c42af87149e6f12242458f369e7707bc1f54f398afe2f1279ac4890916144c64a45eb81da146457a8c710bd608e4799c4c107f53c8e202866b106320c42674f2181d231ba50ec6331e41274e07d84f68d2b3c8c24684870d2a28744e983090dc13c26086836a98f708ec63d4e638912122c2848ac493a7288450e863b0c6e0c2450a8a1913ea1cc439c8a2514223c2444d889d114a2a0c59f8a93109e274c4c18f331e6a28242a8840518322d7405c821d0695274e5708489089e1144223837106ea267c4918b6b0e2225942ac855113a628241d38daf1cc6283279bc1150a0d3cd67988f3387462dac4b24f3195ce2cec4114f2f84760d2a796c50d15893cae0778d809cc706fc1d68e3b1cc60faa71dc57f037e38ec2d34f2981d2360234aca1d0d2a1cd45104b45843a2d1234aca1d0d2a1a2450a8f29113a1bec31689f49e532a4c5614695943a3c8c34a8a209e4b03b463846958dba197c2448451088e123434a870f11662b647848c9999322862791c73514393c86244848d19313c4631d823f153d3c361ba8922968b187c5a24f098f6a27d274cc61f14f539a612d8ce29cc7113c228844703f607bc508855913a522361b889828ed73c7c4fa43879ca61b6a049c38707420024147876b111a323c049822f1cc60afc0b28e98911b0e84147876b1cd20e2a1c3c3a100120e1c147876b001e39a44464ea784ba0d9a74cc477033d39c65458ae1187632a420d819699630344498417981b203140bc809a8ed700241c383a100a632c43b5480984aa2022734c1651cc700245ce8c8e9cbb293c3358a58901f08dc346880e98d31a146344cb18012013c5a84c698d1a003a5bfc66b0bc129c628986da8ebf06740d0808900b10e261918344870f0e840b6870911562dfa148c0bf14d90a2e14582b680a301440f78735135a3384753405180a20c141f5838700a20c1414888db133e2d44027819f14e205b43458683176d0e1e1488389033a055402881a3009e26541c3897706260c1415186bd11b6267c4ce89970e620fac4d787390e6a0eb40e189a5135a0e0403987e108aa1f7c1618ad9115a22fc38787110e3a11942a486450cfe06ec237c61f0df50e26028838712ee0c1446d8735135a03d4738438787120554028830519620e1a1c4c0510522067469d8e5d06850e1e4ca8739134a3a6405c80ef134215443888c5b115a1b9c3af405180a2398a186c27f0705014638b846f052231a40d1808700a2067418683eb17de05b40b4838707122edc42885cd171a1b7436b865c9b8315446504c6988de0c340bd8731135e1ce439a89ad1cd2269405c895912ee33846e080eb007e269c59e89a10cf2089c30d855118d23ae2783c579075a1c7a774c4051c893b6e2a884d688df236c4cf846f132a2d44755446f8e6226bc23780b912b205ec18487390e6a26944d68dc1134e2dac45c8ac71d8e39a44bb4ec786263bea6e0c0b90c7637044bb8ce101ba03ac42889a104662e342a8869718b609cc09d8147134612bc12a83d70a0511be4ac82910346067476d847b08de3b1c46d899f17a601cc1f5873505ce26b4370861b0c76269c76ec75116d53b6e148805903453b1e0e18eab86120faa148c2911d4f25dc752c17b1a763b1a74cc3451a770c9469d4e6f8e3e0b5438d4e6182aa1d7a472c6791e190a461488735135a06344d08731135e1ce44d28e991cde151438888ad15c2236c4cf8ce106120fac1d681bf134614347218153038e2392148c735135a06344d08e610ada1cc44d78739134a3a64737854500d20bec38888ad08aa2b8467083eb075a0f040df899513460c4c28683811c860554087819910a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f344a44ff596762c944354ff38c5a1bea7f8c28716713fbe59d8f8f1fdb0d2c1a283271a853fae6a1834a9abf03146af4fe98c5a266a7f3c23310a138be2bf8e2e82ef0e340bb8392892f278c35481bb1106125c3b94fe598b21c72536c0c514d905de0e18176951f0cc45474ecd81d20c8c7664fe38472214a7f0cd3f18b13f1e03f8fc69fbf10144b04fdd9a5229427ebc3211fb63f5c7794fdb805203b4799c347046208fc79984708f971f2c4514ef381da053c1a3802b04623bcc1fb84e69fb32b846544fd781be04340a74fd38c7e3f4a7e7c627083a3f3a6edcfad0df52dd612d86351bb62dd27eac98b0c5a25fa7e9ca1104f13f46313841d0afe3f3e37d89d31135320e78f882493a72fcc4e98c829beb312420e8df49f9b253c4a88f1f12813f2e4b489611e3e25c27e4c1ff0511286608a814f029a023450c4fc7810616a27e2c6e1091e16aa2a3c57d0a8d3bfe37a8e57184d30f61228efe89a712c420284d318793f0e06e883a9f833c7c5174b1b9636263a7dfcf1f00213ef612b82709f770d1c7dcc23110ad1eae10187ab0499320e5708c829f6f037442b4fb58e223ece30f87509f6308c44354faf846220fa7d6c84f11493eae63e894695ef2bdc4ff862d14952bde313861f15ed320e5f98a8b09e21b8c38f8c830c113d163138f449f53107421c487187f621c20f6c03f03da052a102c32d04093bfe10e82769dcf3bfc773836c9a4f12bc6934fa78472215a7d2c4910b493e8e4a98519128d3e8651e8519144d3e7e2c084f69a9f10746a74f9d9e7225a27cdc41d12813e66011802709ed3396003816919ca01ca1c1c55307053e5e60c8f958c5a1d6a7c9c89b0df53c560ed8f149bc715fc6f14ab589022ad27c5c0eb1f153e462cc85068327101459f8a83032630627c7c0df10a5372625888bf118a2a0c40a8dc892fb18cc4be4f8d81ba20fa7c5c0dd10d508162628119016e081478b4d438462214a3c9cd430f253e2659d88529ea7172c7a94e178016385a7c3c0e71a253e161eb8dae9f0710e45e1803a9ec3003c7b04f8184b6080472b836a9eff0e6c4e34f7d84b62d427bdc25b16a209e27bcc4bd1eef14342384f758e06163c3944ea78f063a9c4294f73806202e40a54f7184b60db27b7c03f02a13db60fb81e700e53dae08a8d9a8d1725cc345868313a13da6343868113a13d9e40084349ecb08cc4294f638d1a1a144e84f61801a21527afc14d02a6044c01f80729ebb0034007882c9eb71aac00288809eb307b40a58f5781ba214a7aac49b17f12e7e35b8f4085ff0bfc5cf88529e9b13b42a88a31150a14347a648dd8db623727a9c25d0c290f5603983d51a0d3d4677683d514391c9e28987268fdb10843f687ee9e9f18e41eb4f4d8a8a156427280eb12a53d2e3c187a710a53d2612d8367065a267a7a0c6db0c313cde31b86af0c2d3cd6072885295b72b6c01686609e631bcc12d8e570c293c9638088b0996732cc526862d14013c3612d8e5704013b9e12b80729d8b3a142fa4e57865a395a75fc00d001e20fa748c00d001e215a742c41508b2003400783f69cd30034007883a9c9b105434685f897370ca45cd4e1784ba2bea3c1c32b0f0537964e8856d082a13a26d6c2031082163268eca411852290a5e9c3ff17a5331639b8cbf8e5e292264cc0fb1907091463ac3ad06d931a6357861297a71514275412f825e10da08ec11d09fd03e632d821a812703e40494b4381f22d0a5cec0f918d12cae07c8b2a8fd303e43f44b8781f23afa5a8c0f91c2d2d2607c8e4c95b703e463a411781f2045a3ecc0f90fb12b2e07c8aca84bf03e412f400d81f20032235c0f908d51d0607c8740944b03e45ce48f381f223ca4efc0f913bd224607c8890801f03e40074a2181f233121eac0f907a9287607c8b86943303e45a44a1581f2320a508c0f917a5283607c8b5080e703e40394a0987fe13aa4facddb17f526e62d08972933f18d46ed8dbe812b024404a82789307380452549658a7e1bda4a2c1cf1d21248e6f2836a91df28e47288a2c88bb169c22e85a8911b0ca41b5482394aa18fc52946958c722bd2246cb3f1a1d122e20e8d14890f1a743d1444f894234721c1c4b101ae13421adc1ef119d03e64118487113a2a4c44d8455089e282434a80f914420d6c47789230e222fb438780eb03de151450a865f0ce6259417e823d074e233c15c819d075a09f40aa838286b7121c1ad8a2501f22884245848d13721ae41cd899f111a113c7988a08890f22745498487142231f44a248ef913a2a4c2278a090d2a03e451088ef17da1c3c50a865f0ce6259411e83a71b5a0dd44c14489817a033453e448786b61ccc512444f889e22cc56c869501f228847a0869501f2288422788b315b228746448a14889f1c441ad8a250aa21ccc508435b8d2a03e451086bd090e122c38b873b15b612240fd8c991306113c504818d0b66144450689f506b6286431a8e69197d32662448adb0d2a1af407c87170e7623bc11f8c991412145c7924c998912326456d4e638ea22d9a244cadb089e2824411889d15261c442ae89451cc6260c11f83a50911398e07c8f0d144138e613483ea904703e4510882315b536f617e80f495b72b6c50a4d6589623c8a64cc0f9144208fc790894516ce22cc56c88238df603e464c8a208913393c77344518cd6) (ReplayFast.packedGroup 6 0x295a7ebc6ff1306186c47289fe9e670e944a7890313fe3f5c4968f330a16426452590cd1d793cce7eb892d13fe1be419089030dfe260c41190cd1e66253a898cb25225f2cec41d512d8656094c82f8f50957f0e0455f870e9cd31c0c3808e68a2571c243838e688557010c155512991e626a2893cccd14a941c6388907111592e765ce8d2ca11f1c44847870ea24b0dc44c651238d2e28b2890c66b0c56176288fc0190821121e1438486838b15040e2511d86261ec288dc6371e6230ca88cc4c5021e140a88bc3cb213944562ac8e26a2270f2c57149cf87020dfc0ab8159139d39ee73d81bea2232cfc3d48b271a31443e0df90d1a1a222fa84dc9710746426c1a54d979d16146439786951d7a1cd439b8db31b2e3ad42238e53097a3d3c57784ff02263a1e74385989b2f146474781bf117e231454988151402107443980fb1c8631f44a84d19897212dc6cb8df91a3144366248a8d11bd3c6e1138b5b067a100c20487c11b2e3c6a800c32701ce4002885c20d1e8144265438915220f3384498510588b2003c00683f707f6138a881c69910ed44062ae870d116e032c54b84d6837316040ab84f7159206e2568c84d15a143fe2e38998a1fb36cc34b8e8e9ecf2aa47b350fb9ab6251a72cc093122521ce2bf84f688d7024c029804f141a21c44398e5908d543e61db838103621c7a7fcc6791ff1420e34d9082a1ef21541938346a1eb0c845484b99875a2e62675c63d19d543ce1da837f059e1c72878c68d0d0a0032706ca8b15c208b461d8ab91952091420d83ad0af238325ebc63717ad1e9e19087a6a1bb43745ab50ef8a3211c2642c4e50dea3bca0a7cc85029d2e7e12c8b9ea1db08e41fd50eb897e15948754dd98e023762875c7030a8543a642f85e0a1cf03b428b8152a1cb08fc31d827aa1c72ee465b50e1841a08441b350df883a189c3044fe58926127c7f250dd95ce40ca65cc6851971436e3778728a1b33d3c6d250d78a16394c7008f4f1c59435619687a6a1a708ec63950d1952631f2867c66b145543363358eeaa10f3a148434f3784b63cda865c23304e54326514850b1469431e6038826a18b19e4861c22711bd43061138ec0966b08ac59a4bbf880e1d1a05fc66b080a18ac6be85d90dc6310c5df80bea17f032c55850bd92d627ec52090bb844e30922a7c54f202d42e618883131329162e3a488430b150f4e1e9836694e70c845395069a0d2254a32cc0b917550b8632c82e10ba942de25984d0a16b154c0c250b3915e39b45cd4dcb983a372c81d50b19ec625ca857c0cb15e542b63298659057542ae3128a02902f205c3c750a9863a0a0c1bf425184a2086a853c475082d4296049883aa147151455450a1a0461c6a84dcb252135427e0038854a13b0c8460647a3850e1a943d1509b802208d44b850999b2a422284bcb3b10d5425671a83d6a1270cc41fc509181ce214a847c5490cd319f4334881291631c1c458508d8a9612cc62d4f3381de3cca845c22718cd0d961b28198a11318f437f823f18e6137c07383fd0be9421e34385eea10b039c42b50838b7a181283ed07d09c942062608470a0ff4184275507d89c603941fb439f86460e7c61b507b81ce00425d6c50b097a2eb283cc34b06860c946ad4c678cf2319a83bc0e110a541d655d88528bc7138c2f186f6a0e71bb438387091d0a138a838cae11cdd41be07288549faf14647eb506d9e3e249a835c0e710a941063139040804f009c01286089a3319dc2ec4023835a028401149b19a3226c2834cb3b13ce27bc7f5506796762ab205fc66b1e46156c05f5065a0660d2a698c4b11a6119463328650892f121424b4e4b8a92392a640c6251901354e1fa8d5299cb0e846724e178656385a55ac02715692dee31a8b7a9d4b0e947524cff83ee33fa407c5c7101d41160749044a0c70e8c797506188ea106269dc3211a75417e01f8270a0bb00ac08d807285b318d416c505b8d1a1a144f850598c7a08fc6df505786de266a05fc4050c5639142ec80bf019e354a82ac2450459093e103824ea0a70fbc1fa85d8a0a3211c2c4504f8ce62582826c25304e53d2e6038f4aa08718ac821504b8cd6101438788b3177a217472250498c5608748215047807e054a822c0dd1089410e202866b1b122dfa820c61f13f940fe4a6896d1d0708ec741503d87e20fd4302503b89623cfa475c62311d540e605380f29b3318846cc472b9f9e189c20e87190e561bea81bcc5d12a540d616e8bf499fb115c3838cfc9b7310746578db90c1514c659d883282c314c425a8160a06708ec1188826976308e45d8477d93de254a011c0230ef935d659d8d749ff310147fc870ca06308c4008502f96760d2c1a2823b205b0c9c413502b886e10f43138422a0530fd41f785df13c1409e1188854a04b0b4430350238d321b82810c315203f12ec3d8501d896a1ec280dc735125d406625984b502bd405e20584d6892b153c24a85aa8dbf18e436f501594fa211a809c57d0e3d40466268af49d0703a4741500f96762c94415500d81be20aa805c80708752f6631c8bd8a01315744a5500795c22ae2802c85716df0c9c5b750038c5a2dda7edc23f18e13bce0768fdb1de61304800c347047e11c27ffc9ab13463c7c4cd4ffd88322d027fdc0fb1ced3fe64598dd790ba2ef46eb84ce9fef18b43ad8c1a9f9b)) (q (ReplayFast.packedGroup 6 0x294c002839911320ef452b47f181ca4292102ca19040a26a42e6c00522490816102892d000a26341ba8a1888670dd452a4205840a286215ac2b50485081610289ff0c5a10cc6e8894e88670c2410286bd0e62295c219861b10460f5c37d889b113a2b8454985cd1e760e9c3a0cb6b12dd17361d681bf0e3e28e42bc81151e2e2d1c41d44338612240c2198b8d04f2173451083631f8633fa2e6c309086608142e880051e760e9c59e443386120814481803f13fe288479d8735074e29544b783e98c5a3b72102c005131a240c52583090c760fa44d4817f0e6a29541028375125a07bc219817f0fe220ea2e0c39b077e3cea102ca4b0c760fa44d4873514aa0c240bf8005131a240c10289c3077e0dd44968f6b147217043e38f6d10761cc43a0912314ad1706194803f10763d440868a571dce1a5c44a8a2c840b00144c6873514aa08141ba892c840b292c31d83e913520c240bf8903040a10ce01f883b14420cb45714205949618ec1f489a90612253c002898d18fa22e456383d70b3a0df43988a57116e213c4568ae102fe156439e827b0756087471d8ba7107628e405c820487d300144c68371143105fe12990ca82fb013c0298a0d107644ac6d040f9897a143427240d586260e12002c433074625bc57b8a530ce6001452b80d50e5a05fc52a40d5800a295c57b8a5308660e944a78a431e663342002c17d15ee294c21983a312de0e944a78397138603e44d483b3000a290c88a8b8f037d001607c89a908660e5c4e183e902fa0e8c4b78af714a60e944a78a1713ca240c4808005145a03b428b873714aa2fb47ed8a4a800b0ecc33983190aba12c45b38ac11ac22e4455f8c55115a16140ac80d508aa0dfc8548287000a2a0420585c087d310cc49685cd14ae03e44d4839713860ecc0be83a5129e0fa452185590afe076458343e9925a03e41f489a88edb18f452545cd8b9a1ccc52145cd88660e8c4b78af714a619cc1d285cd129d05f60be8a570eda33463978a548edb10cc1d1896f15ee1b16529867302ff1c3c4598ad919a105f651c8433074625bc57b8a53072e270c07c89a906320e944a78a1713ca24041d98e69222a22b422a8ae11d260dfc87983810e3e1c74143815b0af2125c0be8a55222a22b422a838102b62b8438e90a91d2622dc42788b90f6e15643398b4b0b561b140ed817f18b21db44e74f33999e37420beca53222a22dc42788b3177a156450b89011d7a28b44ff85ab03b605f468b4ebda1b2394a734ca1713ca240424cc3b30ce60c643878b91157e22b445c88b702ae05640ad845515c21edc2c4837f215243cc4208843108e0a1c53e87f5072201242af82ef09321db63b6801b055d207e22a8ae106fe43e487983810e3e1c74143815b103d2bde57b8d818e72290a629c73714a92cae2ae88e495ef10cc1d2894f074625bc1cb89c301f226a463e88b7109e22b457084550ab21af418c8a1713ca24043988a5707663a4c1bf871f21e61c74143857d0d52125c44185ab03b61dca219c433149608fc2198a4b1c9e0d0c193883a95a30d0c379899894331cd452a443395a2295450c8ebd0e6e290c21990cd13fd075e0eb818695a303e44d4837314312ab61278e76943344c4496470b864630c22e6ceeb13fd0fa639b83e88867253c4f3912e87d30dcc52a411b977a2b4207ccf3314aa046c4598bbd15b21bec30d83e901f23fcc4ff40f981f228e41908a4b186243d41d280b9129e2ac451680e701da20ec1298dbe87d33ccc52a811b11662b6437d8f3314aa0cd411f8af68237046c11d823f12de2dac525411b823637ec4b7870f0cf219cc32f8a4b14a618ec5d8411b8642046c41d8b67145a086607383468237253c5568c6e81f3286449680f9145a0c8450b89e51206240408d8bab068e36041cb83a3129e270c4b7855d04320eb451080750e22369c58688ad0dce115411f90a91496103c4e7421982360c841a390d521c220ea08dc11b155a03e4516855d155222fc1f483cb0432295a1f4d0d5107508661d6871f0af20f5c78b883a8237286407c800b01e60e9459d40f981f214245218f2b129e15647998a55143224b40ec83d7097a31f43f388b9116e15e43ae884f0a0e16ac07d8b4b13fe3ccc52a862d0866292c09b80b921e903e662980e71076046c07c8b468237314c073912e81f3046c62980e710763cac4a784bd1e662954190834104322d041f48a431656173407c86f687d3240c6e8861b04a62d0c13942199e6629541cb89c3074625bc629834101ce20ec19083ff043210544ff8a4b0c5a0fa210ccc5301ce20ec25e83210e16295c1e58e691b3a086437b470b872e314c1a080e710760c8420c8717097a171c37b83d7158a14fc38580f984a603e21f4c67916d622b4459845510ba17641298c070b6a1b9410d83ad07d1314e25e832112060d1c2738c53023208c41fb4c5387ae2bba50cc32118a628b428680ed1431314e62985111486445c52b89030642303451083ad022a3ca44a7855107ae31f445688b315c22ef469384d1017233fa629c321143202e4074894f07ae309c2578c529e671cdc52183211e660d148338f3322623f5a89bc69714713f5e75e8fd7145a24b46b789fe9faf3ccc573912e9e6735dc7998a2d074a0e8c4a7896f0aa61cd45298fd713fe35bc4968513226b28e434b91338e5e) (q (ReplayFast.packedGroup 6 0x81646d806d00d60194016802b111a16b20bec23f11fd02a684184cc80f733d44744005840a001423c8a52800b05f451680a9000a263415584e106e226a403d80b901c220ec2198253015200144c68903077e28844e1803f14be09c44b7821d1cb510ce054817d145a0384749407b80f6290c05481fb000a26341b889a90866240c0a68153021a00fc41d8a21180d0aae03d8a43015207ec219806702fa28b448185cd13522884088814d14de038441d417d80f6290c05481fb000a26340be8a550d8a270c23c8a53055625bc4708af6855701ec52180a903f600144c6818d0eda1384033806f05d6240c339870f117222cc3db8bbd0eb6253c1cd81651122067c13e82aa8edb01ec52180a903f600144c6890301ea25bc339870f11662ef43ad894f0b822bda3adc0a9000a263406b837115622b8c4d446c594aa01ec521875b0e7202a403d8a4303f600144c6890301ea1b144b7475b800a263452a818d086601ec52180a903f6240c3ad896f0612294c770876d115a123c57085b30e660f7c2bc8a5716862c040e489a902a209a41b6476d85d619cc6678c508eb700144c6807b148602a40fd8da089c3240c5a14433800a263403d8a430152146c52a8517145a240c0fd8dbd12de10cc44e8a9308f23b84529447980f63602219c07b148602a428d8a550df6333c39c8a5286cb0ffc675420594aa05f603d8d76815324b403d8a43000a26341ba8c5280f700144c6807b125a208c219407b800a26340be89a906e2295403d8545040a294c4ff80a9145a0d94525844714721cbc52b8e2f0d8e21221b2c20514a601ec2a28005131a19ac1b240a993fe0f5c0548005131a05f44d4837114aa1cbc28c807b0b3a28e46d28aef0226374a054c005131a05f44d4837114aa1cbc52b820514a6126c03d85450afe38bc70388490cbe19ac3398ae1149625bc580823d0152270a0bec07b0a8a0814529817d14aa333c5a544238cd61d54644417d80f605f41028a5313fe144c51c85450846212c4794423a14601ea0bec20514a6260c33589ff084605f4707884a88470814529866b00f61514002898d145a0d9677b8bfe82fb27fc1eb807b0a8a0814529872f1b5e05f452b41c189b613840a9417d9c5e28e2054c2fd073201ec2ce8903058202a415c84790ae60a34895853b1eda2fc4467864b20be2832054c2fd073207bc1ad87f102fa0d9203dc07b14aa02a4411417d8126240c0be40a980f629540e08a2d0152146427284af0dea23bc1028a530e5e2bd452b84230e8222b4621876c8e8315fc5f98ae109e62ebc0df4423815201ec52a8005131a0704516851909ca2bd430d84af09d60ffc55d8e51040a294c50b89e51352053c188803113fe20ec24d81ff087a1ffc40087b11526388462187a11c79070603d81c1135202a452a8a192269070603d8a55000a26340e0894f01ae22620e0c07b14aa081452981c1074e25bc68f8673116644d4002898d088e27fc77b8a4a838307bc002898d015201ec52a83110aa2240c0ce815503820eb40e18b430e2222b445c88b708da1cbc570884f0702295c71d89c314720f042898f5e838307bc054807b14aa240c0e0872f029a295c289913680f700144c6820500f6298437d889d1526108c4a78a4b0df216741ba8371125a26a40f787410e330e9c17e8b5488d71bec44e8a930aa231b2211c20500f62984525820514a619ac166c559194101ee03d894f040a3ccc529407b8eb628b42e8820514a600144c680a9142e2794481890113fe333c24d86fb1136229c44e88a508aa2b1c54988071dc225bc1d3846b13860c4c38885550a92388471e88130fea1fcc3fc87bf05e210f421a842300f60b0c565819d02aa0e0416680d480f721e437d889d152638844518811114a213c44d8ae100f61b4c35581bf076e1c643c08c4085e3104c00c801b067901ee03d82f088d70e6c481846b1e2642925afc23316bd05067b68141169d1d6e05484cb0eb6329c4a741c1833a0fac0e08b42994f1be42ce8005131a240c1ba8371125a26a40f78a19194e00fc28e8a21029a0434749cc071075329e50c81ef194d1d6e1028a53000a2634054855301ae0dd41b8892d1352286451c875b19ad286608a8cff168e2d3c08b883a815308145298a1914aa333c0548a1914aa1bec5168e699c6e22726d0c9031b79334659a880c95ef0dc44d4475b999e1d6a50cc0a9145a28644114ae39ed628e250cc0b9113315444ff820514a6126c554884b0b4a15e41eb8af318b628e4257851309fd1fc606e90a481531fc452a8899104602a44e187f114aa03ac397894f15ea295c63e88ad15c228e42858f851e9e26a45628579160122664ff87f114aa081452988991496310c45b884f104603ac4a7855911e738bc89948998fe2295444c8823925a081452980051045226689387f1840a294c3f8892d01d63ccc4a747f1800a0dd44c640a9800a2634054892d06ea02a4496820514a6001444c40a981c220ec07580a901721fc44d482530cc11fc64a7896f040a294c002898d06220dc452a8519222a22e45638efb130502a6002898d0fe2253c054883b01e20a3c50c8a550a3223cc4d4831107320bf41178c8f16a602240438c7d14be233c0a888ad048a0eb407d87cd06b92866002898d06e244a244cca5510470ef489940a981c224b40548331040a) (ReplayFast.packedGroup 6 0x1c7e94871800e21c24bec00712f924b6003892c87ab001c1ea4a39800e3db2516c0071ebd23a600388e8944b001c7c34a21800e338a50ec0071c611fa600387e8942b001c5c34a11800e2d423ecc0070fb128360038aca9217001c6c9425f800e097a476c00718e1238e0038d129157001c455488f800e28921fbc00707ed0ff600383fc88a7001c229487f800e299a1fdc00707f51f16003887e8893001c22440f5800e03d232ac007144113860038a1c88f3001c5084459800e2832039c00700e50f8e1b8898e85cb001c5a142ab86e624ba13bc371135509d61b88a58831f0dd4497411d8b8618cc2fa407ba19e28ba028c93900a226aa036c5831a0a169a035c7350dfa0b92032cc27022a14447c8402f8d3e20bc07d8c75200d00b612d86148057047428140298aba035c00f87c50679007e3738c548013154431584050cd6311423c400780f6007c37e8009000e00a413b882a80530024003882504ea1384155885700d600bc01587171e3e285441f401f84ea138400480070556215c03d806b005e00ac13b882b003e209478f890a803f00240038855005a00a403d827905fa209c155885709c209dc41582750d3e0bac0c783e300da01ac03288e311da007c339882509363c7c3128e1f0caa20fc6118ae9110e223c22c8e5307760ee42be8a93109e190c58a8d3f1ad62bf232ac009000e0aac42b84e104ea1a7c017802b09363c7c312883f15d2130c62b427584ea01ec036802f005a18e43b686150caa09dc2e7490b907e144c50a45fb872e271a03dc07b12150b862fd82e0800b2e7c0024a19a216001216cc2d90009285e88d800493ff2f5c00249f59bb200124f2cc690009270e2fd8be8936f3cdc00249b39c6600124d4cee30009267e61980048cdb19b400246df8dbe00124c6cbd90009260e2fd8fcc92fb373c002496f96ea00124afc97d0009253e7338004925b3df400249239c2e0012487cad50009241e786800492073d2400249018bf6347247fcf31000923ee7b8800491ef3a9c00248dd91ba0012479cb7b000923be7a9800491d33dec00248db9f02001246bcf4100091a5634a800491a727d400248cb9bd6001244cc923000922464cf800490132024002460f8c1e0012446cd83000908061008004907726cc00247258e4a0012411cb690009204e4db800485cb0b9400247f196fa00123dfcad300091db670c80048eb738d4002425f84be0012362cb9500091ade6a880048d6b257c00245f38be60012359cbfb0009096612c800484ab0954002425d84ba0012358c6b100091abe35b80048d5b1acc002464f8d5a0012325c6b50009172e2e5800484b7096c00246338c66001231bc637000918d631a80048c7318e400246418bf6192a2eac5fb0ba909862fd82608c33186400246178c2e0012309c6130009185630a80048c23184400246318bf62982314c6af0009166e2fd859a8b93172400245c38b8600122e6c5fb0c810f5e2fd83d68b5b29ac002452b8c620012270c275120d11e62a88f2287c723a415583e311ee01ec4858009000e215c13a844d0e5e241c03d890b00da00bc016890f0b9e3c7c70c890287c701ec485872f00f6242c00480070556215c13a8907089a01b4035802f005a00a4015890f0b9e285470c800511d2189434f849b0dfa09e417582fd0da6234c44386731c1d0aae03d8737121509de03d872f121509d603d890b0c7e00b40148b0a80f7063c03d82aa840b152c85b407b80ca01b40358205162a01ec0c78029001213840fd90e6840b00240c7807b040a23dc2708029005614445874205866a063c0048007040a22745418277106609d42704205840a1bea13bc277119601ec0fd80290056052c05c8ab084ef0dcc0c7417d9f2a307203dc07b116605f2102c18f06e2235c01680290c3609e413b8309047e081203dc02d00522b6437d861b00f614ac13c417d8012001c0be886b07c6215c2a9871087c7001c00488330b5a063c1b8827583de00a4004802b208a052a0bec18f055616b407688e90012001c42b802d005200ac0a585cd08f20f8c4598ad90df6186c0be82748b9b001c00485ad01da00a4015814b03de20cc4748857069605f46e845ad801213840c7417d8c5a05f2295c309120d13861b9909e88f3002400383a5086731f441942ab86e2235a102c8ff0c52241a0c7c2050556235c21988f711b600b4004802b000e11e4379836d075a0f2c487818f1216138443586970e6e23ea270c8db005600b41b683cb121e0eb410283130052238c4768009000e1cdc42b910f037e15fc41988c7117e23145c2846d15262054427909f07021c3c388852b08ca1e4c27984b90c9223a40ea8de71d5d063e47b802f005a00a4004802b000e2b3c270814b02a202e42d688fb0a2e23a443584b1211a316c2ad818f0df6186c31386151205063e18988e311da226c453889d08aa2b8488e8ac715260dfc87982090c9e2e9c38782a7031d16b600480070d2e443c7c5883289c3002400381fb03de215c887883288f33bb446d44338012001c219886b11b600bc016802b08f2232c1b5836d0dea3bfc1d683cb0a0e1444487857917ee215a23cc2ab11ae236c01680090056001c1ba836d12160f2c39a8737121e241c1de885688670aac46b88db005e00240158aef1b5e142c84f837512150aae46d8d3b1dd9)))) (q (q (ReplayFast.packedGroup 6 0x16fc0bc820508c2162a4e9c96b005a27ec1138ec1178100b64b58b55148e2fec01689d31482089c5208a451d82232a4e9ca470c7a2dca016cb55148e1bf44b5835516aa2fec5228a47125226944e98a4113f62a740168a291616034420288611df62a5c649402d93f619cc28586db1b1218ac11386732186176c2da802c953b29143398bc893a72d54523896b06aa2fec49489a513f6274c54e84ed17ff1b6c3364a9d948a19cc51a90c90a160344397870f12be22e427d8ac71b3626fc5d3821d1075274e5aa8a4712d60d545fd8a450ce624a44d289dd11f218944e9821d198a1c3c34f8f47015222b445982eb21922a2c5de827301a22a7469149d3948e2914339892913a6432406880291796252c56d89be93a7291452389dd11f232fc054c41d0c4a19cc387869f1e8e22b46c282ed05de2a2c4e9849301510d565ff835497ef34cc7424b758d7a36ca1aacbf706aa2dd2619ccff00b1309e2e383fc86ab25ac6198c27148233142238a35148a19cc38788ad0e2e315c34f8a8b06aa311262bc69518a71d6c538895e988b27ec3128dee986725ac1b783711252291c5ff8a450ce6308c5208c27844e2914760869514522914612d04313f5308e662863d0e1e22b4570871d15721a6446585c314e218425ffc37117f71cd452349e58a56170c4f243c3929611640f983c30782024c5fd8ce510ad2fee4a58093077e26946a08fb713122fde1b7892897c336cc62188ad15162b846628ab906aa08b252bcbe11195135659280ed0a320d1437a832507ee139a0e5c1cb1252295c19284d51452146477944d597ee295c26584d5148208e441d44d59b66072c49489fb14ae0c9433584050c561c3c4598bbd10ba30942ec821d0dc60d1c05c80e9201213525fbcdb3039624a452b832500163ee41a380ed145203a44a5855d17ee171c31e899897ef28a4520866b13f62f866fe8c2894af072c4949005039624a410e823f14823a3452b89fb17831a548218a2894af08fc5208ef11d19072e52b8ed302462f045208bd903960c8487a83dd20720da20e5ca5714522f641d1896b1da6252c11f8b1703961cbc52488f913ba283c4d28735148a12643398f0497b32fc46184bc194ae28a44fd87351412291252bca5714822f8465f8e8d0d3e19ac47c8a0f17b20e5c1d18ecf0e1e3b040e5896b05de0bb4456822115162b841168ab910ee32a412681b717812f6659d8bd897c3232c52b8a410996142c86489fb0db62fdc31c898d17b242146d983dd072e0d1c831862b133e072c10e896b134a319c07f85b517c12fde28586db099643243798321064626940e580ff0c722f864d28a57148218541228cc51b66310c5f08e7694af380428586db14ae18cc2e1861117ee2be45f886f695f313045358af897ef1c8c32b806a89bf137c1a34a578996380486489fb083a142c091823f14ae41644d28245198a36cc58b862503960ecc56f4bf1864a0c9c42b4be986e626925eccae710ad2d465a88a3497af2d0c7c94b518df62d4444d49cfa152273a5d7c03f173f19542704b958dea28e40fb83c709c12e1e1298c0714220f1c32a8b8d1472021c0488096970b28e40a84b7d8b960cac37b4b7b87ae36ba5bac371148d2da650b803f0ca92d561ba892896a327ec5a1ca8b0d3e188c20e8aeb005d2c5603a8072961f0444039448d891a219a585c2a30cd6174485e425d84ba1adc57bccc906cd282647c8a0f13ba02fe05f878190be310a0d4c1a90e5e394c7a7850b1c021cdc5d641a98a1612f472981b31c023d3c7168da5022606a439b8e8683531c5c74741a781da03e207ec4cb01fa146428a892f14021bf407d81b3147603fc4d58d9b138a3a3c0d38f2b131e191c12d88ff06d5069e52280fb036628ec4a881a7104503f651780fb0366232c51d86ff0c3628047478db3083a15fc0d3895101fa1e044e981a88367142c7298f4f15dd06a649780ff1355069e2bf8a01083a069c5708e6f0e361a940d441a7915a31f207ec8ad1092280420e8e8f1b6615fc0d98f3f207621cc64686e70e221c3c2aa80fb145e05ec3c0892f01fe03f40d347818a32390a0d9ce8f1b6615fc56488c10e361a9438f81b3115a280420e90fd145e1c442bf8ac9118239bc42487ff0a8a15242aa8af71a9624bc3c0849d0a3203ac50484368c8f10746d98e8f0afe39f418990fd1c962c2c42488ad0e221c3c2aa80fd10e620f4564846d118243e4879871b0d4a2bda07ec951083a15fc50d89e901f603fc4d58b0f118e230c23688050f260eb41da836d01fa091435286470c192c3e2bf8e6f0e361a9407e4b0b9d1e36cc2bf841d17e62b84439871f1da203ec1d689ab06da094c1b4832d00212bde2bf8bf3109215242aa8d4b03ba16a424e8a0083670eec1db81a793562b6c4e240fd93d2286c3fa8a2f0df2069c2d4849d1a9603f40d98aca834f03ec50d8905039e069c62081dd125e146472041a98ab215fc732910f18fa392c0d481db116e352c4278fa495c72fcc5458d5695ab15e42bf8da514752b4e1f381ef206a28e2567cc631b650a56592801084a30cbc14a825082ef002c147809302ed2b2e52c8d97125d05061ba8a58807b1164039803d07d5001e00381408bd7001c2f54a6b800e43b2533c0071b792986003908894af001c84c4a55800e41f2529c0071d59292e0038ef49487) (ReplayFast.packedGroup 6 0x292417e86250d3e02fc5148365148226de5d68c8114690d96016823d0c7a3804711827b21920914018841d0c16219c4368a93100e1c3c21c865f06c902fe34f8625005a0bf450789dd11f2157405f8da71552290437188671a46388a4b5c929005a0dd44c4894f847637ea480c90113f6232c6408cc492033804520476585460e8c86e473d805a310c3878a410cbe33ea33ec23d057113360168d4120c50a2e12485ae83230e9c5068191051511be4fd86271f5228d219fc10d17350a9e180873d0c7632ec01f8d0104e636ac60182ba81470cb4784402d899a0cfc05182a7005a2624190836b014e19f431b8fb9153d028e0518929005a26240e58be9148d0cfe0168989054e028c49481cb148e096c5f442a7899a02e4016898903960a9c5148a4712d60cfc52086790c3e11bc44e8a83167e3ba44fd446f867e00b44c481cb148e11bc520433f867e00b45ec8988898f16dc33c855d103e35fc4728c550e26007c433840f1172368c141822104150cfe0168989054e28a44a787651166217419f890113f50cfe1538a29005a26241d2894b0aba028c49484cd0172253c3b288b3177a135c1ff8397137e3c1451a881f117e15c419f83410cfa18ec2fa8cbb0bf21bac34380f31d22029c26385790b1e292438f8b01075a0da44d2494f805a26241d2894b099a0d0433e80a312520a9c514896b0cbe19e4520863b0bf20ffc586481f95262cb23b2c3a5165a252a153c2a712d619e4520865f0cfa00b44c4863b17621d92153c02d131219f405189290396291c153881f061218ec0bf8be8903f0a9c33e802d1312290440f88d18462095431b8a9e903f00b44c481cb1d32291a3bbc32504620d1a3b2c02d131208fc5f88776854f00b44c490850eca0a9c5204765805a262405189290396291c38788b310ba207c10e8765068d207e01689891496072c523881f07fe13a42a281a71941207e01689890396291c0d385e08f330e9461b4777a10a0d1a3b2c32117d119f652289fb005a26240e58a470c5e32944b540a3805a26240e58a4712d6133407480ed129628a42ae80a30cfa29143a8c67311a21c5233ec02d1312133406f88570cfa29042e38fa701da18ec4cc40a3805a262426680df10ae19f452080a30ea2291412a89e48ea300b44c484cd01da28a4074894b0aba072c523896b0ce61c544598ad919ea27ea33ec96b0cf200b44c484cd01da28a4074894b0aba02e44fd858b880a35c2266c96b054e290433c84cc854f00b41538988832b065477044f591a23b82266c70f005a26240e58a47034e1d4224cc3190f6111860fb9046834f18b44fd40a3805a2624051894b074a3c845928fb8814700b44c481cb148e25ac0d380a313f60fa452082a7847e2fc41a340a3814628d20d3c02d1312292415389a509da069c38888ad11662b6423084cd0932072c52389fb09ea1bec3168a41047e170c4cc44f58a1a3bca24cc96b005a262450789dd11f20c3c19189bf0766126440f44cd805a26240e58a47034e327a230c02d1312069c38888b315b2072c52387b513f5069e2a2855d034e28a21aac23f20090a9e0168989054e04341908fbb06aa252c1538115146a00b4051898886ab00b44c482a7021a3ee479042a7805a26241908d2b14923ca44a582a7075a0efc32a89bf00ea05e40168989024625ac50789dd11f202e406f80ed10ae28a40ff894f0aba2d9c45688b915c21e5438e86a7151234143cc81e0854f00b44c48f291296427451a82a7014702e407680a2854f00b44c4817986422d3c67f8a390caa31dc0a5409b864226a2016c96b06aa26940168179148e1184524858b013629045b58727117223ec5638d9b0caa26fc67f80b91d8d026e4b58355005a05e452384610135028e62e8a28813717444d28a490b16028c153809b11b50a9e4d2832d13f6162c0918a0f13ba23e403381e70792341c12f8a350c4e3f3c5a58579099a07342ae81631295028e2e889a51492162c46d809b0792162c5378856813727ec4d28a490b160f5c313809b1ed636bc4df8a290df62d2c189855b0a96226c44e845515c22a4c87c90f31bd235245a78b14813727ec31389a50246283c4ee88f9146a2d4420e86fb16963f3c522889b114e22742c2858708f211545f98ac715261c3c334877f099a32bc2ae809b020a252c05180a10b820cf44df82a7070913362c286270df622745498de90e1e19f440687f30cd21dfc3b288a5100e229c56385871136107426681050002104c7c144cd97e610743f284f50d4e1b9c3bb84cc8b17283c4ee88f901f6045451a858b0e4e27ec313841d1f9e1bec2c2889b114e22744528bf30fca2b1c549880709ea32bc35286a70e1e1b9c33e880d099a1fcc3bbc2f117851c9e30f85b72115162e08a89fb0db60fa43368a4088c305e4523802d06aa2694230858b0e4e2ffc52047278b161c9c5f68a448e4f1b6c4db458b822a0f2c47d446182f2291c4b589fb0c4e1cc46528a44836b1ddc67a41799b6600b41aa89a512d6277447c86bd13a629044fd81790e2e380453885130a32257c0548a3482f30d544d2802d13a6290452481b502f2333451441b58a26425439341799492274c520896b0ce600b41aa89a50246283c4ee88f9146a1b6c258870f115a22cc5f98a8b177a19b4312841d2076420c27a80fb036a2e6c4df83130f62)) (q (ReplayFast.packedGroup 6 0x11fc38c485b86ca3c6a42bc61d10b506e60e981b88f9718ac825406b8e5e01aa3d5c0250f551de62259086867f0cfc31c473b8cde42ea2d9c63b19d916762ce873a8a3b167428e45238b3a148a2b9c59d0ae515be2ce856e8a431674290451f8b3a147a255c59d095512a62ce84a88b3316742cc44278b3a109a2b8c59d0ae100b62d9802c83f307e401641fd83fa00b20f4c1e9005907ae0f5802c8ac7158c01645618ac200b20fdc1fb00591426284802c8a23144401645678ace00b22b5c56b005915a62b4802c83e307c401647398e7200b228bc5170059146e28d802c8e671ccc016450f8a1e00b228ac515005907d60fa802c8e5b1cb4016473d88ee36ea39bc23d05b10d961aa8a1f03861cdc1b28a1b06120dd449083710b5a26721b2c62f0df60d9444d473786aa287c240847f0e7a0ffc39b8a1b0c5e1b7239bca2306aa287c0e187370c5a1de450947378e7a0ffc240847f0e6e1f2c21a47798b8627fc1b8899c8e7b288c1aa8a1f03861cf450986350fe2197c3bc873114351de63178b791a6d1cf61aa8a1f090a11fc316873d14361bec45188110cd61b2a39ec73114451cde1aa86fb143d1c6631684050dbb10d440388a50df51b063178b7688df120c24287ff15c21c6c237435583860d5449085d78bae0cde19b8a068baf18e42418481070e394c50584cd09ee03ec07f899d04b60dac3798614899b2b244608d0308dd0cde37c8337005a154469e872f1092288c1b2cae11a050d560e1863906a9070e0e18a1f06ca11be3978a2286cb0d9450981c3143e120439a8a1b187621a44608d0287a71cdc01643658386287c19a836512421cd43978a1b14460f0e39b83bd00590d960e18a1f088e282c39a836486ab0d5437f436594361cdc397802d14463c7c4f943558906120423f85190a26146c5038a0b005a15442588836867f1214240847f0c3618fc31e8a1b142619ac2db8864866f1cdc50f41ed890a120423f85b70c4210146f041a797e62a2c27886e3034d070e0f68a2303861b8c1ba83711242267439883cb143627cc3118483090a120465b889b17e62a2c79f860b1416091408a836c83db070c2db8a131a06230456c837506e224844ce81ed196e286a0f6cd03117e2a4c31d83090e7205fc0168821021a2d3c51c833707d60f240f68c7d12850cde31d830902fe2084196810d1711070e0e18a1b0c46069c54582a7913632da0e1c7311446340c4618805034e189c4f941a78902121430241918a16232a0c1c4910aaa16aa05fccd10cfd00b601680bf1296060c49481a70386291c1ba83731312269411d8c6f099a0bf413981910e32072e36e87e88387069c0c18929005a072c39a872f1d5227ec52282fd1c4629045048a29038618e447f83871ca6085657d87250ed9070e5208a4913f60f5c4db41a7805a070c52382fd034d070e0c18929017e0dd41b98989134a094c26641a7830624a405f894b005a0a8c0e587350e5e3aa45228a4904ae096c6bd8a0d07d60eb432a8ab9009e22fc549873c830702fc4a5802d05463a0c4c48183034e26941b88a4703de35ec1f583c30e5e36cc5f7821510ae3edc15382e300e609840e187790d2a274c0ce851313f628a452085451aca28d2153c0bf129600b474189890306069c4d28371148e36cc7118a4117c21a5431c8a2904e608746124215817e252c0168e831312060c0d389a506e2291c117821504e6388c31c8be114810856016822f017e252c74189890306069c4d281ef054635ec1f583ad06e2291c6d98255042a2f8415c8a410cbe308a0d3c0bf129600b40d381ed03060a8c6bd81ef07d6195442b825314bd07b608680dd03da01cc1e38ee6834f060c05f894b005a0a8c0f18d7b1725060e17e802c817f060c52381a71d1a29044b58183148e208c1eb80bf14de28a428c872f175a240451a41a78306291c0e58989017e111c6668364830700b437c82fd0306290411e81a7054e09cc31d873a854f069c524896b017e00b417e8183148208f418a88e102f6094c12d83551312299c5148b7b13f6189c5a88a450d120a9a0d3c0bf12d600b417e8183148208f418a8a0f13ba1cc48968a4506aa26240d389bf0626299c51489fb0c5e1bec5a5889b114e2274452855f0a9a2a2c5638a93100e1c3c710865f101a0b643f98b7b05e228d4237841d006210d413886c115d50c5651c825718122d3a0d3c3cb0629060e0d3818317d6291218ac3291736238419f83d2830727ec4b580bf034e00b417e8a0f13ba23e437d889b114e227422a8a8b158e2cfc5498e6314521d944c487110e1e339c72385450abe20342d685b716f60cdc5938a3507fe175c18a90df067a444405c8183040e13ac06a800711c226fa2d6cb690b590cde05f896b034e1bec44e8a93005a283c4fd8e6314521d944c48e47167e23e42db8b5d16f60cdc111911114690f4e56983d292d702fc01689a512d6291c1b8898920c602e40768a2917e215745b28a411f2e27ea4b5c0bf12d61a5451489d3148236cc537c55d0cd627ec20289e58c5635fa4e9cb750e5e315a4b5c02d134a0bf405f817b17c2290411e8b750c7a111c6628e23148a09ec51a82450c8227ec312803f083a2d4c56f839917010d965148a3501ae317205fc929017e269475483730396291a05fc929005a25ac52387350e5e208c4fd83d7148a) (q (ReplayFast.packedGroup 6 0x1982358c6b104b2243a544c2fd0c7a08f415c82730c821b12540c5c30c2529d637a8327005529be3168b4a94c715645788aa694c30dc451ac993129f2bb44aa894f146a295e6628a5c946b25544a78a350e72296a523c65518f21f6251aca5712ea3b844598ad9148e32dc19f8a3494af291c1908b65146b2fb4528494f948e295c51a894f12e9295e52d8e8f148e297463e88b315b2281452b8a3f14be096c31b8c0f1daa2a7a52fc6271ba1295e50284ed0df63fcc36d86270cda294251aca3518d624ca523ca351266291c5198aed14be25541d1897514ae33146358e8e94af295c4d74a5f95ce2aca52bcbd11265291e51a8933135e2bb44aa837314ba33147478d6f1409290639a8a5b0012281251aca05146a22745498a47146629045288bb90aba25547418b6b12e928d651a8a5d14823fcc5284a498c6e096c3df4a35946a403c5238a41140a28cc5288f2107461cd44aa897514b6157433c80090a36295a51ad00f148e29045028a3314a208ec4ba83a50e6a255451a8a5a948f29040768a4b148e43bc52e4a47a01e03b45258a4114a20e944aa8a05148b18b42388dd10a2d29065228a411465291652284cb066e08fc87f882a948b186c31d863d14b62974502819512ea2d2c741855d12a9290619b823f01da0d1c192882a943f286c2a88a1e946b18ac595417981be04340bc4a0f8c7615441ba8371126626bc0bf8a0f105604341b483bf0caa272467f803f062602e413d8bbb1e4d28a65078b9e943f111c51f90fd0df2287c4c9900f140a111c51f86bd0936315c57683e712aa288c63e4a1f94ba28142238a3f1d1e126c50f895501ae2bca50fca5d0e6a315c7478a05088e28fc26581ef143e1c54511c41d115a22cc5f98803177a32bc7058cd701f63dca50fce8f0cbe19cc4ba823d074e0bf46028cea9437146c7004a1381ba20aa507c32b065a20aa505c69f15161f948038c990c1525be46d810d12dd27d64fa89a0871b11641c64a09872e26ea503c15902b623824ffc23b04b618dc55049fb8f5a093a4f9c3a313e527d61b9892493e721ac06f8f2e83d707ac0fe80728aeb15d438d49dd9fea24924e9c3751309273e71486108a1f143c36d49bf9f16024c0ce816910d526de43d86a8934b044c2cc499d81da11c24c4c5410b31228665d8ec48ff71fec44040bb82b202ec0c2475f874a279a0d0c75f114206824c0c7f309e1053e07c8abb029d25ae3a284cc92cb1a6430840bf8626035c19e87c10f922a2c5708a970706134451d86e30d3e181c43b8ab9048a305c7ff405d80ba02fa4b1c05d139d252e02e908e9287017468c492180ba334a480c05d186919a602e866891c30174540402380ba008a46ec05d1aa514e602e853890cb0174677483780ba34c2410c05d14e9203602e8df88263017409847f580ba3a523c9c05d0f25192602e86488ee7017468b475380ba358a3a5c05d1a411d2602e8afc8cff017433f444580ba111239fc05d0e7d1c6602e87488dbb01743fa465980ba1dca1c8c05d072117ae02e8c4080c7017403145d780ba1d4a278c05d1019133602e874a80e30174038402180ba0082242c05d1511120e6588a30890330341e4806488ff19b412d8c0f0db511be12d890e88870dc45db444196b2261221fc3b311d503c60bd80f087b70dd448f43658afe32a20f6c53d12c9070e2e3823f0996266431a8cb7113a2a4c192833518622aa42ae8ee11609017e39881ed0796070c02f81ed09620c8461886310df62274541865918c507b653180608387017c2588551074a1cc487189ab12a20c846ce82531b4e24bc8898010834f08fc58c41358aa2389a094c6a105da1b4a02fc05f00c2189c4cd405f80be01862a88b4a80bf189c31189f91b3a094c3d38731002101764f9844300ba018421f844100be04a45038135143e0d940f68d350c4e070c4c08485090211fc11f81a714363c44184824521ca182c018900b10d90d961b28a13026a287c0948a070e3227ca1b2c9f306ca260409483558b8618d411f8998867f0c8431a823f1862267c12d83db04e50cde11f8b6e834f04d450f862f120104d619b812993e60cfc2788129141624842418481026a287c26684f701fe26741aa89810bae36545308621142504a6241848110ca27cc19f8a0b026a287c2788921099a13dc237847f087604a468885d7034e2122278c86513e60cfc5058135143e0d544c08483090211fc28c80ed15ea17ac30d84f1095e2cc45e9883689e303b4877433f826a287c285833f0dfd04d6240847f026a284c4f983650c5a260437d84f1114a0ffc70a4135929604d427889f30c36189c2e18c6089e32194241848108fe1bec44d88a517e6213c2d285450ab2250c07784e9095e12f42788a0a826b120423f83ff13e604d451189890dba27cc3178627143625ac46e413590ca27cc1ff8483090a120423f871b161223142ac8807109e250c21b8d1101de04d4490823f16de20841a348658886110421f806100be0174241848508fe1ccc39c8a23143623844328ae9130219cc33589631a6a2d944c4c32710430c94410496b897a27d42e18bf690cb21941e98a1e929723844c0492983f60532480c485090211fc37d889b114a228c54588071022355421a8c5f0d9523e629a853d09c523861b289f290cb18bc4f941a7890612040d347198902) (ReplayFast.packedGroup 6 0x9ac0a582b50e5e242c2fa80b905fa0c24256846b0386123442244ad81724114008848d904e3c04416446b81720bf4184846b131e25e446a898b12ae261449b861d098d11ae17e830908d624144e28b23145e25445268a590c62131a235c46b1456293c31180610e6511ae780861d12ce25cc2358732856b28441358245060e0bf4184832b065a0c843798005121621140088827145217d434f882d091a39ca12fc25f04d2284212fc32d065600fc412800504be1cd439887390f0628a47e88627107e2d2c5bd855110d5097e01f8655062a0fac196832b0892114c412887f1216001437980110c4a097c41587330e5e1e0c5f68dd11eba20cc2fb83a70d25097e196832b104a001431283d70dea097c41f81151dfe141c28985790f061bec7ec889a84bf1a7c3128b83083a0f4c3c186fb1416226a002c25b125a16b415a86df04e21acc18a803f04be195437986f5065a0cac3c188fb105a21fc4128453089203ec08881150276050c75f84ad00e611c47f9800510d6226c44e8a290b2e10142588bf31506133c79c86be856b0ad401f826f11fe097a15ac92d0b5a096c3f68069056a0c844cf817904622ff41e583fc856b1fb40fb8069043a24b42d6825b056a267c5fe836b075a0f2c08688490b96286434c85cf08ae195c46d84c891d3262c4e0896d19562f2a46dc8e90c72186c4b7892d0b5a2a742ce851702a602e446d88f79322271c72e8bca91b71bec46d88a713263a8c4e444c989922df246dca790df5212612d82b517fa267c1e5836b021a1fb4034892d0b5a0ff643f83fd0b9e235a15ac7ed00ce1bd4196832b056a045447d83cb1cae114c03242b586560cb437987ed00d224b42d6825b11ae0ad41e5887f0b9d0ad6379825b11ae0cb419587ed03ee01a44b7892d0b5a0fac15a809710fe11242e784a90e651fb647486390c3625bc12f8655065a0cac3f688f70df622745498c4310591fee10e80b9067a21123f6c92d0b5a2964500879b0df6226c570825b125a1fb43d4899f04be0dac1d683cb007e043452d82710e3a1a6446b821307f91ea619687a88fdb096c5fe8c0f0f530cac008479b9966189c336896f08de236c483899f0db600fc173905c88d313ac234809102a507a60fc81e900e51d5626083fa8d7f151401646038aba25422ffc2450c361a643018a8083870384008417d82fa0dcc488417d86e224dc21085ff0d7e037c41980b9128e25040e1817d1299070e11889470386171c67c89988d7f250483189350eee20cc19b83e9129917fe28b80ed14961ddc800883289e7118422c41018972040427942fb85f618dc12c827288bf020443285a688b7024c4df442186e20d3a1cfc91912223964837435386460e5c618434f8bfe0d4c1dd857f0fda10841cf84b106e60d3c1ab8bc5106a2fcc424889b0df62a0c2a887a90102169c3cd845a873f10842ff87ed06a60ecc22f8373073d117e363845f1276251c1918c3888bf3b344da439f924a24641cf8910884310842ff445d872e30e2210c37306a60d5c1a787ed07720eec2bf855908ba2124425884d17e62b845498ad909ee1c6c38686fb0c8a1afc30084210ff61aa222ec5590afe02042d289e317e62b8467b8f9909e613dc38d85d7096e2ad440c845d0c02128c37d845f0ea9278e45687108fdb1a5c4f187ed06a60ecc1cb855914be2ab453789c506e627044688919066e2c4a4f1c7ed06a60ecc1d6857f0e2e1be44f189bb064616747558c31039e28ac5538fad1fe5278e1a983b315ce2cec4f183231b6a37141a549e3868a03b41b9906a8fdb0d4c1d986c70fda24ec1918c31129a18b457689470a632b9c29847ed86a60ecc36387ed09960e7c5738db520f11fb61a987ed07661b1c1d68eab03de0dcc34b89248fdb1c5c37c859c8d8f0e5c6c745ff8e2e1be42ce897f06a60ecc4bc83ad0afe0d5c1b98915061217fc1f581cf03de399449b45ff8afe0e6c49b855918fa374445688b717e6213c27b842d0b49174e12a8452810302042d3445d8d3a31644f1845d0b4a155c43244659a5e169a1a9c35308ca0dcc1b881bf117e23047a28a9315b21bec4bf891f0c3e27dc4fe80ed066e2aba1a9c35315fa1bea1a9c4b108ca15fc0df88bf118a20545e28de306a617fc3d4446588ca12c42bf81bf0d8e22fc46288291092226c40a86fb178a378c1a987a90aa212c46e487ed08b7134426785a50ba6116c88f446586e22bec4c2846512fe2bf437d8ff30c5e262c4c78309108a095411986b295fb226c57081be955b18bc6ed8e2e88cb0dc41b989150afe13b41a6871f118e22fc3ea846d1526119407084c118fa1c3c38889370cbe15140f784e9033a068c49f906108ea33fc39b805888cb25ec63e870f0e222c1449b84650a92252c1cd87af12f20c641bf879304fe2ab257dcafb06e62bf419380e7068e08fc57383710afe1d7c38f88bf152631f43878b050cf2253257ec00b124a27cc19b89671cf628aa57dc373037e22fc5498afb124a3ec47908faa95f72bec8138c7d122203bc6374afb81da2abe5578347064a1dbc4384aaf847e40cc118882d10e219e45574af1850e09fc3a4408181021692569c9eb15a52bb637d88a5109e226c5708ad91b82154476b8679164638ea575c71910852b4e5738832956725dc550cea512712a7e2db8695146629046624a9d84b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a63c184e080b702ac08882e5021a001c002815300b6195403983eb099e095c3e38341062e134c3978661180e09a4322405b800e02ac08882e5021a00142d6831700b6214c2698b8c80b716b418b800702a602e410e80051c021cbc37f82670cc2016c07580e904d208bc2cb8a3f1fba28ca2cbc8e91d82165c2bf8a3a80b702ac08882e5000e0434322823b0462112402d46459c02001c05c80ab021a087400280f7099617141178c0711d20eb47608d9680b712a402d80968b8b21fc22984490ae6441218bc1530e6231fc0028007017202ac08882e5021a03ec10e834d13da242451e8d4310a6297420e899103fe08bc1198b8d0afe21cc4b98a4f0c3620d441c85b71bea2cfc40285db164e181432286a710b60c5c3d545ad899e02aa2cbc8e91d8228ec6e58a2e89a7214c11985cc899f001c086821d000a1ce41e98a5910a63b041198a4e81572d3c51c826b02a2001c5a78a3904d6052c05c800501561e0c4f68909147a34ac52e84cf0a2e28c4269836d048a366439c8a4f14b208f4054897289a702ac51e84cf0a2e28c42588007169e28e4135814b0f0634ac52e890913da02e410e8005075a19541df8075138e1ce452c84d3149e08fc11e8233132225cc7ac831312a60cf43e087c908aa2a5c7028962899f02ac5a78a3904d6052c28e8b4720ed02ae13585190156146a135c00704ca00fc32a836c81572d3c51c814b0e6a1cbc5a3800504d209ac12280ab144e12b67e08a3284d70dac5b8832d01ed02ae05c8d9b138e2d1c00280ab147e366450f8a508157001413480bf0aa602e4055841d0afe3732134ca131f1a03747df40bf93062552055c553000e0874002883f147628fc0bc80ab0c4a02fc4c3425f9536280a0e1c62317ad04ee641882a800f097c0038269048a095c1298a3904d602e4267813b0b5a070c399872f15e612b20e1c00704d20914129825704d6097c51c84cf027616b400281c314ba3a3c6628a130e6a38044aa8a510ab219ac38a88ad151631242cb41c3800e09a4122825304ae09ac12f8a39099e04ec2d680b903860f4c2568f57206d070e0038269048a094c12b826b04be28e4267813b0b5a17140e186970959070e05c873503863a2c2588acf0e8220a22e2c00704d20914129825704d6097c51c84cf027616b42bf80050d7a3c7c654859d1186380440285968b5b001451e8f8d0e5e3ad41e98e01129228fc51b85591cf1133e08a8f6f148d132620e86270b8904ee002800704d2095c13582450992133c07d811102760b9413d861b0b5a10742e2cae31f2516b613484cf021a094c41244cf800e09a412b8a3904be133a264c00704d2095c51c825f0992133e5d78150899309a4129810d022a20fa263c48d113909ae51c8461161e0532134c25f14222ebc13841ed8e722962003c1ed000a0f5c1348007075a19541e583df007e09c413d825306c61bf47ac8cff14ba254c05c9077095a154c28e848d18b604f645f8d26800f09a40f6800704be0014606826b048a095c12984c901f604340888143027a0b9413d86fd14061474172827b0c361bf451e841d15c622b4267886d102a21cc52e870f0e62197c2638e5c899f0b9413d86fd147a3124527863b1586131a134c1ed04be001428d85110e661ce428b8a03147a297452c8a31083a189434f826904d609146098db884d728441b6814304e109a600283ad0caa0f7c56f803f154907b6003800504d607b428887330e72145c13483eb075a195401f827104f6094c1b1861b029602e437d889b113a2b8454184cf0b8a16b44fb8a2f168628ca2e2ca1301ba23ac00845ad956225548038950899f28ec55c8a3e84d3097c26741ed8df2001c12f800503da0b941838a1102223d44523825304d2052c2cd851c83db07b413586f9000e0fac1e5859c83db09ac00286f9000e097c1848eab0e6219541e483bf007e09c413d825306c618ec0a581ed0b370f5c6d785ac83db0f5c28e8a1d015a3c5c03284570b3607b2267c30707be1382135c25f07ba303400286f904d6132c28e87330e72133c5008a0513f2188c65b889b113a438c5058a930aba3e6c38783a7209d133e606879b0df6226c44e8a930e1e1c442ae84cf147619cc77c44cf97e6001420e8c13195d09ae12f83dd181a0f9400286f904d6133c086814304e209ec12984330b9a0d863988360856b1ce415a45ad81c20d822cbca0113fa08b450244cf87ba132612f836886c320fc4128fd1105509ae1ee83e504be09ac13d803f09c109ae12f83dd06d20d8431d825f07ba30341f286f9000e00140868111028604f41388b5f048a095c26389f7145e1474513873304d628ca263c51710e207042fb846b0dd617142ce85d50e5111ae29a842686c3186c18ac65f14f50ad660686f91a560db42ce82450a2e28cc4fb8a2f144e09ae39588ea84bf0014379832106520cac12f826b04e209ec18a825706c20d7c30d83eb02a2052c37e890b056a18ec2fb865f138611ac53d84ada0ee28c2235c65f017211ac2888a7b1eae40dc51e448d8aba2aa2235c4cb0b3a14747ba80611eae3d8c1d542b58dfa0cac190800508660ad44c88a4f20ee28c47ab895314063a7461042b58c360184195861b0df62274549832d056910ce39c85cc856b3e2c219426b84be0cac194832d06420c3c379800505ca28440f38111048a) (ReplayFast.packedGroup 6 0xa1c54a8b39080610da0fccc470db619b412141a59322296431b825b126224242418a9d0612271c47f827904e6285c189836b0062087402083ad079603ec19e807514ba1f043e4845515c230041c0837f026e069413f82870cb2220c354871c82f30e0c06b8abc827f443450141398d32363208ac2570c2e23fc17383668223096c46b410d82b6055c3a440f78dca0e02051c03f03f20542032c2f71f7900be17087290d721c046014007805e001c032826f170d0196003802f04da09ac09f803f0caa0fac08a810d01f609940888073000a016c41f887f104a189c20e86fb11361f9434c82e90562198414f402f800a0194088802f022a2ff460783d702720db45a386f50a0e14441e584530b3100be032811105ca09e430d805b005e028c09c810d01ee05e410680b9107e1bec258889d1506318a106c17900b600bc07b80a302720434032811105ca09e430d800702a607bc106823f108a20fc41986fb163a0e0a106c0a302f2016c07b8139021a00141b0821082f3001c119820f00b600bc07b80a3027203ec032811105ca09e430d80050df208742e687310dae1bec44d889d17e62a0c59f817902a602e41068caf1e72325a106ca37183e27e20bcca3907c20ba207bc06502220b9413c805b0df2001c00284ad000e028c0fd815302720434002802f043a20fc07b882d1a52209207bc02f000e043407d806502220b942658005047e211407b88250b8210745898caf062620f456387fa8147019410680a302f10836032811105ca09e401784cb00b61be4003800504660832108c06502220b9413c805b000a1be42e6420d8a3a10ca0bcc83f00ca044417282790c36016c01780050df6226c5f98ae102f203ec657841d104905e641f800506da0eb41e5882b037e2ae439c801080cb0194002811504a6043407d824500b620fc264882480cb095c51c825300b600bc26586f9000a01940a880b9041a0eb41e5835f02f2084406e8a1307f221fc229844907f623ac2408c111a490846002805b075a001c1318267042208741348ebb11d6180a134c007043a1ce42a88eba84230efc1e5805b000e08740028211141e1ce2133c33504ae28e4003826304a6016c07a824282f30d7c1df83cb04a6099c1348179143909a61e583ad00b600144c9898b0c3e23ac37d898f113a38dc39c426784a641141e583ad00b6001c002823f132624dc475898f0e72297c4bf421194b627241088cb6841b01941b4800704ae28e413183eb068202e41338253005e132c10e86f3065a0ca448580f7108a2c4c1d38bcb1dca2cf2056c9490d2e2552017c02f0f8e28e410680ad10d602640bc832d021a261403281511a5602e406e894704d228cc478800500b6001c10e83ad0caa0efc03a89bb06262e9c3e087c311d61154570889d145e0e040ad81570e7206fc38e90f30df617f480f84cc84d3001c695805b043a00141a68c0d144e0ad451980b911e215fc8878c7d0ab2399445c907103b6074c5638ba70a7102b6056820d800e08345088b8c82230f2470440ad800e02b41318a10815b016c00280ad104a189c13485170f8e28e4003821d04f209141538067079204441f58065068202e4422859b0df63d44453830f17450a9e056800516f620fc229887f104a016c21384c901f601942cd8731079634ac2ea90da84d302b40028b7b0f8e28e402d813919aa03ec1728b8d04f2209441f82450991084653b8ba682770c4c78040ab90ae343a017c00704ce02ac017813b000e016c13386f9000a21ac108823317fa1734513873114663f4439c413b80b60014196810d181e0db46958a27075a28cc7e8873911d628ba017c0ab000a001c02d86f9015a00bc09d882b0e621734008823d09ea209a09dc05b000a1be4003822f046608c42e6873112ea294409d8992805f02b400283d71b5e02ac02d8007005e20fc7d78987045e08cc134402f815a0014003826700b60c5c2678739002200bc15344cf800e016c37c8005095b08cc219431780b63f44002413b9fe604ec44e4269946e1c9c4b440ab93ee02b44128007046608c4055897e815b043407080648157001402d89fd000e099c0518825045e1c9c4b0405b800e0874002805b015609a405689f7199a1cd44fe8ec1140109a6003826f04d6050c37f40ad815602b408a851302732d3c5c240ad8156016c4fc872f07a61a5c50240ab80b6280a032cb4f1472052a02dc007043a00141eb805b16f604547b58b4f04d62d1c4e38a3902a2052c2898511017227b44848a311f1e3d5c3c188531e9626444a98d2b148e02b478b83ad07920c4c2a98a5d00ea01942bc833d0a4a1f043e4845515c22a5c1c0872109ae055c35286a708021d2202dc007043a001405580fb021a0444172805b028604e451e8d43083a26447b28a4f03ee28c428b8853045e2e344b985cd0e622974439883502772cfc86241398156016c0868007000a146c3978735027208cc008813b107d04e6055805b0e6a0014397851b0a3203ec003821d027209a425681f7883a32bc7818b6c8273016c28d8007043a00147d08a37080a16dc31085dd10ba3a6a02dc0ab0222001c10e8005062e016c0fd8b95147204e412b81f71c02290c238872f099e289c51d8009146d133e1348d29095909a65288f1f149907de18b805b03ee19541344317800e00fc13786550dfe)) (q (ReplayFast.packedGroup 6 0x28f452e857f075a3a7c38f8953043622fa054c05b011a04e4031824504ae094c05e8a5914ba24c406683bf142a254c09d839912e6280c339870f115a28c448489ed07ae02a47758a3d150a14240cb8fd882770fac2ce81ea819b264449889c7062604ec4a9813d115a280c1eb80cc827b296463e8e211e7a339c50189ed0dba210452e8a590d3e28c4484862507ae03343ff813d10de21a423688c121e643e465487490b12127c712413d87ae182c20e8a3d10a604642848aee8277297452c8e75149e283450183d7019a22b43878ee10cbe25cc11e87e8819b29643128a5d0d3e28c45458fd90c1615e420e8a3d150a167428484fe817b264412b8245126204f452c81f714ba02f40f580cd01a224244f6908d041e254c1d389731efe19cc34f80d1042604ec77083b5076e2f2c45688b3116a089410f8ae1177a204465482430ab6099c278874911c21fcc1778d5f0822189436642678b7a121a121ccd705224054685420f8d3e12346d388670dc642ac30340cd87d60eb41df89c70626084c066897283ef24c412b899101a204f439985510796296426581f7141a0fac1d3897315e6316c3398a3d095e280c1eb8523093613fc2bc8e0683ef24c42a88aa9109629644a98d69140504f639889311322034452e87390aa204f439c8a5d0d2e3d2c51e413d875a0d8c1eb869718b62aa409e8a3c835f140c282853d0b31018e046813903ee26440318a3100b6120c3c18367126226441df89c706260f2c32a83ad1406083c1218a4f0b6e18842028b5b043a06bc13942438c761ce4139821d1dbd083e52e8a5904262ae43e58973117e293c549848d047a1c3c4a9865f0605072e6d38952835f17340d785510e7106be501861b121227b452785cd0b6e397c20286bd0dd235fc5ad84b3096a199c33b805c817b29741de8a5880c707dc4c88139011a016c05e8973041e0eb432a83cb077e271c18981af00c603361df89c7075a0f7439c8a59019a231c45f846d15260dfc387827d0cbe19f472e406392e6018c2ac8953074e07cc027859d0346039479a85a1045e072a031c07500c506be1df83cb0caa01d41d6854500c6151438888ad15c203340f64063938e0c4c52e878312121c44456845515c243e41bf81bf21e61c743268a3d00c6303c3d98fc914390326064820c817b02f452781af147a083c1d683cb14ba084c52c863b0e7209cc0bf8521037e443c7b288bf12a6130410dca930ede2952109cf1d1dc1083e3c18366835f303c7b282730c762964339870f115a2b847a580cd875a0f2c55c8a5c817b26442658931121227b42db8679041e19844e3831304262164431885d08aa1ec456388b31d8e1c4c06480cd017a14a4810878b0f1a122414181ae842726448618a02841f2644113821304360db407d824314ba1cc410742438cf216dc2bf908b0e1e22b45f98ae109ee180438d421b875a0f2c73d8a5c8427264411382118e72083e7608a5883ef0234107821d047608fc4b98a4f03ee28c433c8ec114b2084438988b310ba237c50142119e56254c2ac873883ef083c6a18c0f147a08fc527821d011a0c841b580fb03ee280a107c32100b6083c1a380b3064227bc07980a706da0f741a1420f9b3a0f7459b420d83b21e1463e413994060bac046830905fa0b944b983c9041a0db40e48f0f14b218943778a590ce63d1c52e81390e51083618482fd12e60b9417582450f060f246838a3d083a296431286731e8e297469580fb15c6221412141a59e0a1df2059d09118e50236501805b034a023454e825b041e293c106821301660c844cf8c7307960f1c0738bcf143a12f42e5821b16fa196c14e40b3811a25cc1078a4f1262264411382110165090e64d8732842702cc10e805b041e293c0d2862b011a25cc337825b12620eb41e58a5d0422350c607870f18ce22b42da8ae1198e235a108ca9d0796195403a8a4f0c5619bc5278991138e0c4c52e86bd121227b4108870f11ee16ec45680cd017a1154570874521e643e4266420f84b6240c31a847f0caa3d94047420d80b624c451881a5011a25cc54e89c7041a264410780b90196254c8248c6e841f1e04202862b0cde39145de88b3188508365188313044e120c3ab873a811b023432a80b38f06267a046c6bd041a18d417e825b00d21e0c1b58367079602cc607885305fe08bc2e58743011a021c04885cf0c3213f427d820f0d1e167423b802c841f0f7416040b3953a096c3c1836707960dac03486bd041a18d430d82fd1262311c1fe8bcf0166083c138821317be235a109c21d0b6a084652786bd1cba36242ed420f947a01a431a82fd04de021c10788d70b920a8415d82b70cbe0e9c34789531e0a227c518420fa15a173a106c2fd04b6168447f8c0f06ce0f2c1e386db0c2a185c0fcc5c90b9d069612d805b14b218dc0d289ff060226442d088ff142e280c607847f06d60eb41e58a3d179e1b6c52780b314ba185c34c87390afe14843908471117e28c42418a831839069652c863704b6069419089a91e1e11e41398d43014e0c844cf83dd175506964b98a590c6e096c02d890913da26440d28a9d0612271c50188ff04f209cc50b8313006201041d683cb00ea29740fc821d097a303c39c8f6510a6293c10988ef0d6e226420d8699041a0cf405c8470841b1f043e4845515c2201c1bf872104fe) (q (ReplayFast.packedGroup 6 0x2f431783148423090c4b880bd0c5e1bec44e8a93047213a437884c1037a2b0c2fb41bd80be256405e81bd0421099e32f85e90bca25943654243817a017c4ac8371017a086c4b4805f12b2255c076873112ea108428b8c848437017c4ac80bd043603e211cc05f12b202f410dc0ed042102ce05981af92ae069e02f895906e202f2059c0b30172069c49a8d4518de279c81941938c5a1bec0c9889c834f15740d380bd04362d2a0d3c0b3017208fc1a38777205902ce05e805f12b202cc0d385511d66227437d837306e2186c4898957043608fc19b81af11662ef426b83ff0bea171c413421b817a25b4316896083d71b340f586ca834f02f402f8959042202f439c8971034e123444e8cf512c1069e39c8971034e02f402f8959126a3c8410d41a7817a2fb40d3421b86e6244a108c37112ad06be7908b67126902ce059866b12da02f409e89130cbe017c4ac837112ae069c0d78f21196e131c49a40b3827a244c32f805f12b202f44b880b30cce25b41b889570c762ec4107c337104d07de18d901c816725c439c895d1d3a08140598edb1fbe19fa0d7c1a705b104f602f895906e602f209dc71b0e3a0eec2c440b38ab6118a02fc13b12c2083c05e805f0c5a069a02fc0bd00be2584107821d027a1bec44e8b3f0e72069c4b8840516fd017e4b0820f027a06bc4ba83cb21c202cc4ab83211a56084402f8d7912da1cc4004897080bf02f40598957035e25d41e580071226258409e8b051ade25c402f8a16835f06bc07d8961041e04f4059895703ee40cc44d811917e63e720d7c1af064204ea0d7c717027a132c05e86f906d20dac1e4821b12d2001c12d852307ae06ba10dc0bd12c23f4412d4211814e209a107c20f07ba02cc5ab8956841f04ec5ab8321041e267a02fc34d00be1ce2107c0bd027a0cd4582855d1696189c4b0413d841e227454980b312ae259c09e821112e2310c4b690f501ce431a108c0b312ae259c107889d15263cac49a8c7d0e71083e059820f12ad04f61ee813c841f25840fbc0bd0df618b4313833f12d904f6059813c83d7020c41041d1933e41541b341cb8c0a1824169824c827b259c09e8956837b08e4413413d967604f209dc0b312ad04ae2be85471cde02040368864816702f41ba80b2817b06f405e8d451ae902f60e5812b017a07642ac813b12e222dc4278c2d12c1072e63e80bc837b02f4095813b12e225cc39783bd12e906963618db6827f18cc3f8413d95ce209a095c12b122504ee39a8972825725cc095872f12e904ae09d8973025618f44b6863f1e9e186c1e989710d3e258424d8fcb0a2619ac00489671bfe2ba2095c973017a04ec09f812b12ce394c09e412b825600244b0413f92da04ec4b98447017a04f639a872f1f9625d209dc973027625b4397873518ad04ee4b089730d2a259c05e800902571cd44b840bd87a625ca059c007122502a628b8928811b0124023831912c502265738b3b1a8642441a54063875a0ecc2fd83ea805f023401780bd00c6087411f8211149d018e03180bd01122974017832104a60914046805b126204ac51e80a9138e02cc6188739149e39d452c40b3864204ac51e8a4700ea29740598a31121227b41d183a512e6254c065855d16ce22b445c88b508aa2b843ca81d11406369c586908d0dce1b8c20090f30cb21d2433487a2827319e46148a02825702cc51884b102560e940e5412b816628c41908c310e720d2c72e81a4817b022452e802f00c6094c04680bd147a04ac0598697146104ae51e8245043a08ec11f8973149e19e409f40bd8112297405489c7005e0c845238075011a018c1298245121227b405e821d047608fc6a18973149e02643d38b6b0b6e19e41d688ad11662b843b4885d19221c7c38e85df0afa1a9c35284cd0e9210343a240bd816628c42a88711115a2b844298f4b075a1c7c2bc83d71e2d02a601783bf072e1e9c7c4408987963d2c054806701121cc452c40a9805e0f2c09c806304ae1ccc1908d2b04a6016c498807307aa045c0de8a3d1a860fac05983a5146242bc4a94089805e02341908d2b00b62f1c78590f5149d00be031825304ae04e4046805b1262264405e8a3101520f2c3988a59025628f40fb8733041e00bc859813b149e07ac72e821b1d82160412183eb043a1a4404482b682770f2c399813b07d6073c506813c82771ccc13383a712a6076409d426787563cd43c188531a5613040578f2521d6379210dc05b011a04e403180a90e62264405e8a31126204ac0fb8733041e28f452c8a4f03d639740ea858114c6254c1d386910485083e033846b084e086c10742438e1e3b0445b821d044e213c4b98e1b0606254a10dcbc70a422cca107c7831a5507de031825304ae045c42941eb80b6023403180a90e622964527861d132216dc0958a3d0796091448489ed005e39740f58e6d18ca22bc4e383130e1e3b0445688b5116e089c54587b11022213c73984b709de2bfc3508fc7104107ae1e58d2b0dde1ca4387869915ae22b209ec9530277156438888b7109e30b4501412b87963d2a066ceeb140502a602d808d0272018c05e8a3104a629740548a03019a1ce44298f4b098228f420e8931147a14842bf8e9f12a604ac52a40cd926202f41eb8a3104a60f241af83630e72214c26080cd0a42141c2bc89891cfa1ef405b40cd95de) (ReplayFast.packedGroup 6 0x10c62188c7d11662ef40648a4d18422802218c3d314b1032652c80d7066a157423c892f217e28ec1e98a0109a22aa473e8e8103b212bc4258579104616ac1eb84310a0e03ec0644479a1fa111c51d406f80de079c516446f8a1a11ba146c28d00bd11be5a08abb07ed08ae06f90628447088c11589d6856f0adc02f446b8d3e188c21c415182a2029c0a94463973a017a059c2ef016510ee344805e85931b5416486ca887315d437d41e187221e740f0418388420ecc18c8711169622b445b86270c5e1154570884f21520dfc1c090f920261c74879828703761aa40c1887b10f2220c3d08b290cb21ec40ed9019014a1dc221ac43b12b610d2219c9c70d8e0e22213c3b31cf5109633c871287ab15543c943499ed21fc43df8e84846f08dc02f400f801e00341fc423d8aa227da0d2c23d00bd025633581a4812312ac04a8069012201e65c6826080ef406c03b8915123e002449584cb047e18f439a891f15a224bc1d1805f0ce61dac41d4077899601e448880770d2e249a03cc551099639ac38888b3177a01e44958c19123d01e62a88711116a20444598bbd099639ac31e8735123e24bc24d8ebb09ae08741ff85f9023a197c70e40778e2e24942a886f9119205ec21287351c02247c497849b06c6381c3b5870d0af2160c2be834912be22b445988b5116e017c27d845515c22ef4408884f17160f545368b03122e01dc4e380790da21fac176886480f3073c0bd86990d46243c432825900ea11645d4807280ef246c46483b319e642a455f88650b5e01dc03c822501b22efa212c92b0e6a24bc004891e88270a8c1d189eb07a61094573903315ce132c1a59079082510961d189eb0ae21d7c206441389ba1712206c44908a615ba1fec6730d990fb62de865087ab11bc12d890715ed0e667d98b6a86bf017c1cc8978840b08145758d0a860b0c641d9837e84d309a439a898e84d30f4c35e872f13260d7c48a82691636144c18242698e5e0d7c48a86bd12fe09a428c898518a600244c543c988fe096c44843638cbe19cc1b0cbd500bd0d7e39783bd132509a63ad8268869f194c308412f825e3b6a1a4c23d10750cb632f86731512017a18ac5510e190c4e202866b13c90c16700826885ef198c17342dd8cd6326a168c30500bd0a661cc805e84d3262c4bf872f07a61cd44c9898f0cd600244c288cb131e25fc70f8b1b045b221425e8e7083670fb449b414f87ee17d200dc66b0b6e18740a78c43115a22d45458ae11022006c34f871d19e6009c1db81ea803708b476085b7188622b42e8832913260c4c11187b107a62434335861d188622cc42e90530b6e17644568a8b1d82006c18d8a33140a0f5c25783ff1dd6126c4998d850a321a6c2718943147e06cc6d28537134908b60a7861d0b6e19ac0bd822d07a60c4c3878ec1115a22cc45a822304562a2c5708cf70f62217440880270bb20ffc18d826914660f5c502849b1b0a1a6c4a18a3f0366369428581c911f21662134c61d05a108b60a7831500be0e9c17e83d31d8208743358993045a221470f897e845b264c34f83d315162b8461d822d053233cc6c38c9104d209140038f4285a3387c17b4299932621dc559421386720a6416e8612829f18742db866b065a1a7c845821318ce3b3c73a8d8511aa0b441d983b70442020c0a7824c865b43044c943298606254c1e98303065225344a9832d0a62351418b8c43115a2b845458349075a0ecc49c832103a10d2610981bf0c72394c4a4432d929a251c004894086530c0c4a9894d062b0c5449b431b8b6e10142058836862b0c543158940862b19ac38788b310ba0c5402f8d0f104624e41b789110d2a251c39d8940862b0c5418bc72f12a90c56151866b0e1e22d440888b310ba22b45708455062624f446690f919e607ac34c869f0d3a208c31c893913660ecc580836f070214bc4888695128e20cc04c815f0f1a1e3c59a871908162dfa181cbed12990c061d9821285ff0dd41b88911000e24e217bc5b7004e324434f8cf318760b4c6c381eb083e1fe449042e986ea249a173c3ef1302104a170c50915890b5629685290b490b4e2be871a856b0b5481242b1870242a450342a7800e266a14fc3db12fd0a761778bcc84df1a7c20f87fd04de2ecc36680830cb20eec55c426f8cca19d4212871a84d7289c21089a084d301d40f9830719962732121c335150e441a11cc97704370d3c4c3420f938e26f44e484211329069e01789ac827b089c2f040b3893e1b5202fc05f0166259a05ec59f0d95017e4b081a712ae02f409e891301da017c2a28a6f12da1ddc10742118ab22d8a0dec1db03a620820d7c4bd0a1213920d0c03f08b1053e3d684cc80bf02f402f821b048625c431786fb04722274549814f037a06bc28b8211082a136463e8935034207bc0d1893f1865084610881bc835f06f40a782391b622aec27281af14d60d220dec0bd048606f44b8407d89361b2c164843b00fa00ec3b085d702063e7a0a7c0bd048625c40a781bd97da25b20a7c24312e202f402f89590c5e1bec44e8a93047208440a78e851666145c63e83711609053e05e824312e208e410d86db12d2017c4ac8269029e06f42728517084225d431a86b4837b13040de82d8829f086c4b4824312e208441ff80bd00be18bc37d88a5100e08e420e8d150872145c018814e84d3)))) (q (q (ReplayFast.packedGroup 6 0x20ac69d850b0ab20ecc583857f107d165e192847781fa0d0a239c0ed20d5104e07e84ac835311cc23b84e280bf06a402f422b8456017a151c41300bd084e15182128aeb416c02f406580ca017a29ecc7b00bd116e22d805e8a532b4c02f452193e6017a0bbc17700bd13f63b2805e89df1cdc02f44e191e6017a26ec5f300bd13664f5805e89a7202402f44cf99d6017a264d0f100bd131e869805e895b29cc02f44a59972017a243c5b300bd120e726805e88ff204c02f4431a0c6017a214cc2f00bd0fa6407805e85bf0a8c16f43e39c46017a1d5c2a31b3d0906120805e87532d9402f43a7919e017a1d1c88f00bd0e8645d805e870b33a402f40f581ea017a19ccc8f00bd0c7e151833885fb2d8402f42c19642017a15fc2a31679013e027805e85670acc02f42938526017a15ec2a30d250aee342805e851f0a3c02f42b985fa017a02ac2a300a90166151805885370a8c14d42ab857e017a14ac2bb00bd09de15e805e80a7014c02f42758d1a017a126c2b900bd08ee160805e846b0a8c1d5422f8d06017a0e5c22f00bd063e11a805e830308ec02f4141874e017a08ac3a100bd04261d4805e81fb0e8c02f4011852a00444c740938126296407e892f021209dc4c7410981fa24bc008c011072e045207ec09314b203f45268011028225441ba8373131e26ac1cb83bf162e40c411d8ae70f4e017c5178ea1147503f6008809314b20dd41a9898e8023024c52c8011131e03f40c789aa81fb024c52c83e30023004407e8429028225440498a590ab2042449780ed068e08fc5268a6f140104260a0895101fa024c52c8c7d11662b641b989ab0df6024c52c8431196500460498a590f5226ac0848011012629643d489ab064e0f8a084c32507c503f607e8275135610a40498a5914020aac4c7876521ea017c1f48a4c81fb09d44d58007125e024c52c8429138a05044a889e9120a02e450087a90e66296c155898f0eca03f483d834100be07fc1298dbf0c361bec5a5889b114e22742a6855f08aa2b843ae8a930e1e37a46558669067e202c3bf87af04fa072c87c90f306fe0e143a4824d0e5605640c08039021204da0e5c42904ea26ac50087a90556263c83d80fd0682024c52c89c5000e24bc1298dbf0c361bec44e8a930e1e197c3b2805f195634b41ff814112a22d2c2af89e90a9a37a436e881b0fee19a43d7833f114a201c44d8a8b03fe2414372831f039629f420e8037147640ac523807509490aae0498a59031f001c0c742758852024c52c8275131e11fc13a898f0852120c526809314b205044a88a4b1402291415544838126296413a898f0852120c23c85170555120e13a898f0852024c52c847f81da0aaa23cc23f11d910a62148479131d10a6214809314b228bc1aa8cb308fd10a60498a59085211fc5174479812629641b8847888ff024c52c81411cc6254223cca2f1356001c4978479149a28042028141161a254223cca2f135605044a88007125e024c52c855d06ea2d2c4c78431867e10a63138a0081fb2cec573907b01f905060a08429131d0506218892f01260502218c43101d20a544c74431800e26ac2188275131d10c60498a591d060e9402f8b11149a0fa4500435b94ce017a14ac09314b209de003827684eb024c13a41a9874e0d6a08acb3b052903f6818834a81930e744e34093835203f4064892f0df2024c4a88a01022a11e452641a981fa032449788cb0a2643f451d4115880a1574218898f0c42045426b80b911ca426a08acbbd11662d9a064c0fd0df2048c08a898f085203244a8411581fa1be409180c912a20f4c07e80d1066a048c37c8115138e3a043978a5b140215440938d1f1dbe28ec459821d177a3b6c60c83ff149a18f46258d730de6171c3ec830708fe004208ac33515b63a0207ec6f91d1604544e38483090e3a047478e8b035228ec1e9857f01fa24bc049869512a231f44568d4f1401121e58b839715ce40c2241c6f9022a271c74581a91476001c56d892f12a21cbc2438a5a822b3a2c0d484831356001c49786db0e5e296c1e9811515aa263c7958e7d12a104560d486db140228ec323863904b61db408a86150e4a183a241ce8f0906254474581a914761be41d98acb090f3a7c1e94483885239fc049c6f9125e016c4d580930736271c2418acb0e5e2e82241c6f901260e6c4e3892f00b626ac214898f02f63a3c25683d281270f4c3978a5b0852263c24384830df224bc02d89ab062207bc0bd8551095a271c04986970e2228ec45c8513088e2b1c5268efb017201bc23082e5096f11641f5409380be024c00844ad8aa20c4449789e9120a0ecc68f8697115a22cc51d87cd08aa2b845de844707020c1487c9013149a041c73b8207091230645004489818a16c2243c6f9125e016c0f78e8b159603ac28c83ad08c205340d488cf127e29a2241c72f14b60cd41e986971476120c497847f1d020f7c86a448383de03742898481821e053223fc5510e2222cc5de88ad15c21a5c51d833501a2318c75d8e81043a1b7c86a811907ae0eb46934429874a279c59d8010819329641e980c9131e10a45de88b318f90e761ce805e885324bc06583d30aa22e5c26b86e307fe280460d8a4d0c7a08fc82c85f9023a091432f881f06b2219c21784290c11032649780cb14b20f4c63e88b3177a28040648c1b1499) (ReplayFast.packedGroup 6 0x20441b28e1f13f202f622389fc812b001c2a2855903aa2aec02d80eb03de390c7288461024224fc0e3819b00be11d402c407d8d3e19ac2db861d00fa176442c885d15c222cc444871b017a1c3203ec07d0c3a16dc335869f07fe0fbc0ea870d1cf222b445a88b7004a2a2c5708811109e025403686050e362ae416986cb15fe107c2d187f9182901f62db866b1c3e221c59f8a9322421c341ff81d4806f24344a78993006e034452e873514b60dbc499812d14662bd434a8519140a186c31e8f4f198a29448088a9f00fa28fc25e85031b4a044c2cc844b0a6e3ff203ec49b083a2fe41ff840903aa1c5462788ad116622d45f98803102201f20eac5450ab213ac0bcc0eb00b504b64a78993006e0dbc49980d114ba1cd452d831103aa15440fa8a5118ae18f42238a05147e189424d841d096204b47b3805b07fe05e410e8cd91db107d60ea80d1148229720eac0d114ad04ce0a0805a825b034452e873514b60024528849b0aa2111c62b8a3f03de10745118f670e2a0ffc32f8673099d0346530803784ce26bc00389330b7a024c502849b01a200dc3e48a7f109e22cc1b040d184ce26bc00389330b7a024c502849b03ea253c4c9890d14661544068800915524234528884b110e38041088b031ad616941e4851f00b6075431284ed06c6163416482fe806f07d44d78007126616f401b825b0c7235cc1c3861503f21db201bc4cb06f2099c4d78007126616f40498a05093607d44a789930c4a0ca47298a3f083a392c705848b006204cc01b812d05ee016c56d833f139222b45d38c3d15c50bde77590cd0ce20bda1bcc267135e001c49985bd0126281424d880110062a4c4268361867e084402d4329940a07d413389af000e24cc2de8093129e18f46268a511dd6006c194433f867e07d44d78007126616f4049870f1886197c1b08a50867f26bc00389330b7a3b84049432993922b6c02d41f5929e07d44c94317800e0f22133c94f13260f4c0faca5d03ea30fa116c56900b507d600389ae82fb381c2d581ab10c9039e0fa805a81ab0ffc4518811114a201c5668266815b0a2406a405b862e016c4a983a9045a24dc0be8947015a24440768777066e20ca056c05b12a608b449b817d128e02b418b83731272039c4a88ee1065222cc1bc833e81cf016c4a9837312720c5c07383a9929a19e438788b320062502073c30902fa251c116893721ea18ec073817f10650c5e116893702fa251c58285288607197c12642ff8cb2211a0c9ca25185505f6116893702fa0c5c265805b12a60d54181417d92a205f4398895482fb254418b805b12a6064c49c817d12920bfc48883a903f614441e18371126d0f0e468883301be12021d4c05b12a608b449b83c312761b1c38583a9129a3704316894087870c5c02d89530aa20bfc0c9893902fa233418c83b31a3e22b445b87cd08aa2b844278305070204ac43b8c9121e6193408386a91cee27ec43d42ff83260bfc49c43a98e16253433c839c8327254418483170c6e2a74003825b127624444a082730e72087402d89530aa23b7c0c98be5126d0c5e02d895307521c3c4598ad9062e1bea1d4c22d126e0f0c1d4877710650ea61e1822d126e0ea407e8679129a0c9c54843c3845a24dc1d480fd0cf2253433989510cbe02e41a0863b0bf20ffc39c8e9d1db50ea6116893707862544339866b129a393c28a83a8878708b449b83c308c62534727850f068a145619388328a1f08b449b84cb01e60c9c6184463878608b449b8679086208b449b8181126e132c079832706850f0e02d8953045a24dc1e1894d0c3e018439c43c39c9e2c9441943178c4e250217fc05b06e6254a116c05b05fe254a097c27d049902fe39a872d0a2a143c4af405b87a60c5c4a0805b129a1cd44a88009128e19ac37c80bf12223e8c34a8983045a387a05fc05b0e6a25441948941129a00244a383bd015b1b1c298405b87a6016c056894680b718f4397805b0e6a394c1c380bf023b170c3ad806b069e1b12056c72f12aa1cd44a8805b119a132c2a880ad0e22111c4a088ad116622d445b891109362b844018bbd1022213c6168d6b03aa0f0c4af811d08360ffc09743c389361a7c312876b15721b4c33982c71041016e3978955047e1cd44a886f908c624e402d83c31221118e11f8269034a1c5c39a89510ce61c3c1b788ad12222b8462b8447195225242bf8a1a846f08dc2314247848e1d62214c32701ce10a22deca350e6a1e1a2d9c15f165217aa2d8c311217216b666180508b43196433444df89be17d22cfc36f123d166e34b8a508b2f001c4d14279847a15643cc894080f301e413c45219192001c46c409f813e1dd21fdc3750e6a00ba061c4b501861342189c5f50bee186c32f8dc08547361c43b89a28237046c66b402b8056032669d824080571be4064802b086202e415183d301fa1cbc39a84d90126346c1898521201a2c941fc83fb10662d9c57988ad107e2b842898197832e2c02189c0fd09b20a8c42a8925064e11dc1d4821d1256410c48f402b80560c9c120c18108ed042639a80928057048c1a6843105460f4c079810909b2356c1fb83f907f63abc397882b024e154441f802b0dfa0904412831310590c6e207831a85471cbc0c0839d09960f4c37c89c70b2e03f4151847720f22b9c26a834b0a521bd483581d914a6)) (q (ReplayFast.packedGroup 6 0x17c2259c1f516650e4e0bc822d09d5006e34f88ad116a2a2c570881114ca32a400d8ab8822b0454147817702da0e4a250c0eb0865085639a832104b608520e4c5030392118a246c165039912260748d45205d05ee0bd8572846b05ec11a40f382f603ca0ccc17b0ae1015e0bd805680ab05ec02a405b8332016a0cfc19f00b5066e0cd805a833b067402d44818ad6016a23bc56300b5078e0f1805a83cb079402d404f809e016a0c4c18900b507ce0f9805a83df07bc02d439b8736016a1d2c3a500b5037606e805a81cb039402d40e381c6016a074c0e900b5014e029805a88eb15b402d416d82da016a0b3c16700b505960b2805a82c7058c02d418b8316016a0b5c16b00b505a60b4805a88cb1c5c2ce43d98e2e0f62231c7170b31116e38b85ce806f1ca401b44478e6600da221c6ad006d11062c98036879f0f3c01b43cd879a00da20fc58f006d0fee2ca803687c71abc01b43c5878a00da1e5c3cb006d0f26314803687871cc401b43a98e4600da1bcc72f006d0d96381803686c71c0401b432b8e0a00da102cd0d04090976195825c86c3035c2444223844e088a19fc3f50e990a9e2a982a6823b18cc08e42dd8c560b72196c709151d099e0c0826682ef0cbc0bb4329800e35ca18ec7350d150c367ea8120828f0cd40a342cb8e6a3da2127c2cb049d0bfe190899e85f300ac0c740118e5e0042167c2cf13b50bde501873514010bd6484873512090b1e80d8930856b27b439a89e8855f35b41a342a99472143483b8a2c854f032c0ec8186854711343bc429b8c820a520d6c3751249045608a805a820f06b408342899b521c3a0fcc1f9069608c4141cb25105907e606f80cf967620b205ec007134e262c0678717002202f2067c007134e262c01b872f017b0dc4527408f9256023c39c8321069a1c5c51588fd13c2166c51b8a4700d2019c05e89c1077e2b6c6cd87a7180e33f458b8bf50536060205ec0750aa21c444598bbd052222dc42788ad15c201b422a802100b607cc75583ad2026008c373831d09a2371c05c80cf0bd610c42d7830c804743cc2d983808043154438888b7109e22b4570806d11662ef445c879508aa2c346d380cb03b21b9c05e8185030e43cc01180150041023e1908a2b0d7a23f44f083a501fa0e5c02d89c10aba2d9c6d38b4b115a22e437384b30962186c22a8ae10f6e43e48798a37148e01d42eb86590f7619a417a81f9043a023c820825a84df001c4d341d7863202340eb896284cf03f415c82b684c30e0c610825e846f12fc28b856109c9063e11b8325031e11da11bcf8f0861068e0d1805a841f2c5c1cb8b251fc50836795805a83f30abc154804b15e107d62b2805a83e30dc415341e98ace2f9a013c37f07020a240ad802683ab096430b41c7828e04820a8c283050e23820a4c1e90a2228b201ac0350e8d051e39a83fb150d04361bf838104fe04320a0c9d1088627c2096c44114610486134899081df0be41f540eb81de016a068c673172215fc1e9402180420832062c7e111660dfc1c0871304fe056c0ab85a0817b154c246884b113a16ac37d842f09ad01ee73789b680bf15447fc40118e6a00440494027888a1eca008c05f002200dc03d826907a619ac18a88ad116622d45458ae110ba204405e85b70c3a1a7c687802719522ae45d986cd0b060ad42508820817b00dc008805f07a61be40048697012b097c465407f83e2016a03dc07b07a501f615285830d9101ee015866f062a22d440888ad0df21a5c004825f0dfe186c31c89f911ce2b8454585b71c1a30ec55c82b504de266a02fc01109961cd437c803700be144c28d807b0056024c03f807d18a501fe4fe8a37093615fc2a886731c0d01ee008826900be144c28d807b0b3628da03dc0370e6a024c00884cb18a6146c2898735000e3ffc18884cb0df201ec03ec69704be19cc3b5407b8a36144c39a80071ffe18f434f86f9057206941f1899904f61bac37886f30b8e05240a3814311c6098405b82e302aa0fac14c89c705460ecc3f188c680bf017c1e94071807e05445a6405f9196004401b83d700be042405e869f223215443b5849b0ce619c4584802b0af215f413484ff1c06325425786ed098601ec47e89a70622358462d8ac1080e0314038407b8aa235841ff823711c5017e39a80930e6a017c2a8869f0ed6126c78f86250ce62c2447a85831bee2c0c38888ad116a2b844088ab90da60b1c03f882080bf154450089f91dae12c42bf8365177a2b2463188c5178a02e442780fb08c9004601b86f90e6a004428c851314e2146c4fb8a2f1f42126c2bf8f1f18a628ac03d862b1c0e2ba42a285590d32016c0f780070c7226343b686111f1609642da807d04d2422c0a0805f08b606741ec816312f901f61d28ff4803706dc0f5401187a600dc37c873500223a2c00d89c700fa315c2238a271e3e27da03ece8b00fa001c4d088f10e6a28ac03d8c43115a22cc45a8a8b15c2217440888cb0d3e18742db8ca91a1e29942c181ea80fb09a41cb8ff4803700dc0088e8b003609a40158ff5000e232c1d289a10d3e016c43b8559171e389a00dc03700223a2c19a89f71196006c78f8a2b088e289a008c735006e001c00886950d3e01f404a80d10ce61c444568ae106ca1c6c2bc8ebd054628dc10782990659034638686950e6a004445688b515c2) (q (ReplayFast.packedGroup 6 0x36e04e85328157048406d8379011e089c055844713da24240d3867906220f0c0499115117222cc45a8ac710ba204419e80d30182280c2b28593093632742ed82ed0d9616ec7ad40db86f2048426a808f0cf2069c055844703de092451881790786280c2b280930936036c4e383c507360fac17582e5189e05942a2819c81b70c44113867917920cf4091890913da1c3c7088d85115a22cc17682ef08aa217409e8c9d0bb6102435585bb1106036c32c815d076203da124c447011e06261e18571012502ae05581578732023a055c0ab0492111c04783c30b6e024c337861d03120de44f689091262445445688b302ae2a2c5de885d138e3a5c2ec8397044216640448a3086370fb4434908282af076430e866f0b6e27b448481a7222a156418c88ad117222d47608a8b0f2a2044110822914ca02ec14e83af04062afc0ab85ea83130e941bc89ed1212069c0448a310aa20c6c4e3832b078a0c8c1c7816502d20b947f5818907d50c6e30e866f0b6e3b8418c8d7f115a3b043d88a8b04420c6a2b4c0e310fd14a682b891e89ab00bc88444b9874a15a2124c44704920f0c049808f0cde187c05582cd0b3a023a124c08f088e02ac1e180930c3a19bc2db85a30b66126c1bc8909001228c426a80ed14963b841cb8eef115a22cc45a88b7138e1434545849910ba20444278a3d1892176436582d50972092429445b386f2280a055c08f0b661684055819512fd16ce09085a12182023a2d1c011034d0b7616e8a028b430f0c049458b81f6162a2cec3a5168a15a22cdc3a51fdd166618d8b96859b19e416645938d7a1594501849b1c55163e5da80788b1709141ae44d589aa3fba2b8c009140515b6592882483c70604555416783c6059c0ce453181ba214a294c69b101910362a88a6e86db29bc48f4367935a1cd44d5411f86ce047c1b641a983522f8a1fec373123107f60fe851700e10e161ad8b5886d333841b1c19503e10d0612a90908583032c2ae858a821b00bc54340c58cf20c64065855d018a1c4c5de88ad08aa0dfc1439017021909be07e8088822f00ac17c893081bf300c14a40bd8cd63282047c08f017a045c06f826e83f30ef40844117822e07e205ec9a7011e262c1b780bd12550ace1d683a684df023c4c5837904de293a131c04f0346016c0b681690ade098c1c2428381ba1662131c28f081908ae116851702f214c20fcc3d3149d04561978114833f05b4268819f08b20acc1c54117811e09bc4c540df81be293c39a8a4d000e0ef449540df811e262c1ba81f8811f15c452780df149a023c08b80fc83f3001c495408f811e07e449540df8e720f0c047892b0ae2293c4f088fd000e269c2108a3701be0e94074903f069615b44fe8327021e2b9c26280b7145605a42a881831381037e2b88a4f011e24ac06f822b105a14a446840df8ab20f0c2b88a4f011e24ac00389a7084228dc13189e111fa27f40c18dd11382410422c88d1105a037c0878cfe84c70f0c047892b0ae2293c4f088fd0e72098c07e8397074a27042ac8007134e060c4fe4263811e24ac184873907d607bc2b88a4f0ab2023c4958b4b20822344141413b88ea014c0d140cf8cb23f84423813a811f15c4527808f0e72098c0678a2b1cc615c46598a4e819f023c39c8363134e15c452780cf07ba0b0431882fe8583023c2b88a4f019e1ce407e8cab14f5098e04787390ae2293c6598571149e0d8c4d3808f04c60d042238739149a0eb4475836909da0e9437d889b114e2274570875d15062a4c38f8d47030210c412d809b0b1e02e416080fb035600c409b4369874a048c4918ec9205d0d0613183a5011e039c1d34263811e1ce41318a4c860f188c34f8cb7190e0ff2131c571149e045e0ca89fc811f0d8c4d3808f022e0c1c5ab4117811e0d8c4d38321068e0d8c4d383cb180e0d8c4d383210796098c1b4408f86c6269c1908117011e0f2c1b490e104c7029c416408f8ae2119408b834104620d8c4d381230ae2293c2c9808e822f0d8c4d38117060e2eaa08bc56d030215c452783c3079629346ce82ff04ae098c65b8117113a2a4c88a83a503e60faa2ccc16900b514a68208dd0860f15c452783a506e6269c19085591d3e2d2c51b861b148e0c1c294882d0232410404d459583e601ca2c7c34b0b1e02e45158d3f04090d8e09183628b272b9c416458f95ce0d0c192882c86c715c41b18a4e819f2b9c067457180560f4c2c783a5002215c4495458f9676163c41645718e6a32ac2b8458f8e6a07e4495802b19560c9c1a280e307a61cd42b8c571149915ce49f805a8ae33bac4fe456d846220b22b5c48f0b4642822b4c0e9069512461b98d3a890b0dcc19089a70a8a3fa45a5404b8922012a1d7c3af0ea6322c24245659966024c527862b1405158e198832f1089155e83f81a28a630e4c83081a28a5308c4826451b84aa33c228cc3b302190f3e01f83cd879e0f3403944259406293c090842510be43120eac14d0216043c03986db03a9145631b825b04e5143e4e38a3d1d120b1a281c373123d0d8e1b9892a801f1bac1b28363001e18421d5c00d02e21d3a18fc3ab063e184a10bc5cb042d012e33d85570096100c23344d78766115457090f3060a42a443b828704063572137c37506e209bc49544d1809e067a1a7c17901f104fe319834f027d133e32f8673034a) (ReplayFast.packedGroup 6 0x13ac44580470ac2159c4e3814108c21164840847110a61bd414b887c8097069c00f8097011e023450186bd0aca24244f6866f0936031c0908089013a3b841cb8593115a22d46c289c705de1154025869d06321462063c01f0936025c047866f044e422c188870f1792384437185b90b7622b44598efb05da0bbc570885d0fea17842018409152a1b74101854901b503162658a3d150a3dda046c08f003e280c51886bd0aca2cac047801f140628c4046809d024102361139042803b032c2ae8097003e023c62188b90f2a22b422a88b30766075c062808d0452103c019801c817733c422d409d874a41a203ec9c708662c5c0718fb080f715f4011405f812e22d440888b310ba22b45708a8b003e023c337869f0b6e187474b8ca914ca1b3436582d300f9012600f83bd012d00862af840321d21c4a00fc0930e72024c00f807b0092008404780970ab229bc02f8e9f06e60b341cc88d113f2266c35d8c0f1049017e047809718fa22dc42788ad15c21564537833513ee055c468847300be10842bf852106ee41c4040806d0bae1f5a02fca4b123e3ddc4fc404786320ecc182809d10ed00860248097003e023c2a9805f03b2032c7fb811b0cf231f48808ecb0fce0d641b988b90816160c3ca82a7030a011c01084a3102e058202fc0490aa6007c0478a6f123e023c00f80490732154c537807b00be027e468856c80bf023c00f80490aa629bc003899b00f601242a9801f012e023c5378399072e31f44598bbd1a7222dc42788ad15c201b422a88b50cf226d468483b3060a21dc13f864d0376239c04684970816119a024c01f00be01ec1d28049013e0d2c11880bb15ce0d14242887081770e941a58d8b1f61027e03d83a5009203ac071909680bf01ec024805f074a025c047834b0462027c525838915ce2eac8138db51d6e0fdc229844910fe109c273850d1d7d027e1d289dc80bf03a407589248093025c0478679003e01ec6e083150c36187c31688ad15c20e940248373024e014412e809b13f204644124049803e023c33c807b1b82187c31683a511a215b448f401f8126023c04b813916d622e43ca88ad15c2115402f82c71d3e15640ec873505ea0ad403d81a7003e28c40448397138e0ecc05d9013011a42a40c380c702ba15dc2db809f0931007e04b808f02722dac45b884f11662ef445c8795115a2b8445a855900be0b1c0ec867905ea0ad40658ecb05820a9c6b38547052201b400f854f0dc6012402384a31202207440c87450bae0884142824682bb0bd415a89c70632135a09cc07b074a023c33c8735011228c418a88b310ba04e4468815c82731cd41d28089146204e4047405f81261cd40d381db012e156438888ad15c21cd403d825711a23e3c02f8a310112292c23883971eee3e8476889c680bf1cd403d809703b6023c2ac8711115a2b8412b88d11f1e22cc5de867905ea0ad417b805f080a20c4061821d04521b9c1a584d70bf5095e04b808f0cf21cd412b8a31011203b41cb89c7084e2c0451e85790a1a336c6a182ae84af1cd40478ddf1405076e39a859b00f5057e39c8092813b1934158407b80f6023c33c809d061a29ea042c3d1027900e60ee8039093a0212060c50d09e63aaa04ec07b011e2dac4598ad91fe60dd448f808f16d622cc56c8ff303e101ee084802f2212095c090809d034e0c4452c8739012e023c0af8a310cf2089c17a82b518fa156445688b9116622d445b8ae1158e21744278efb0172034c06082f7009601ec63382890bbe10bc703806d05aa16ac2bf81cf03b628f425d84cd0a1a0b0c516407b95c2025c04785b90b76237444b874500f60b4a12bc09d14b21ce42ac842482bf19e406b8b2d15323bea04ec0930e72048404b8109034e0c440498309005e023c5b59109115a22e445981ef08aa2b84563885d1df60bdc8628637013a271c1cd8eab08b200fc15f409d87660c1487c887721e60e0480982870d5202740af8791110102ae0fa85410339025e223808f04ae0c8c223809704ae02ac07e808f078632cc049866b1b820b740758ae720c90b7607e843101c6136443542578156025c07e802b088e023c0448a31078629640158570849303ac263411f89122494086c0eb0861025e22380970ab20434090808f0786108c4c740978156025c086813304d2048c54383cb04920e9c0f281f300e6095c08f8c0f1089043604b83750219062e0c5838a821b025c1bc810c817b03844224097888e023c04b855905ba02f2191c55905bb108c2d0418994de07c205ec0970b4202ac2238559011e19ac38a88b7109e22d44088379121202f450182dd09360b240de85aa817b1af42b240978156111c04780bd012e0f0c5f68092812f04cc1bc83c3126228c415c81ef02f20fac09d84a9079a013c04b40bd811e111c2a8818906460f0c05e809286470f0c6594189811e111c1bc818884930f2c60340cd86e632d2055c08f0786024c33780ab196629ea055c447011e0f0c049866f049202ac1bc80cd126102ae22380ab0786024c124808f0cde0cd4091837b0fb60de44848559222a0c8c45a8a31102203b4525899d140615942c9850d09360a741768e07147a16041c84323888e15c404742498786024c0558447011e0e941bc80890ae228c20aec77d1fd904f60f28594815702ac1e18cb3194a024a07bc0071341))))) (q (q (q (ReplayFast.packedGroup 6 0x48400f8009012e00440bc8465018a00740bc813303de04ec20c83a7075a0ae40088311003e025c047857f037e231c45f88c508da2a4c40a8101001a091402380fb020633fc22c89c70e1e38fc72a8648801b18dc4dc87bf098200340fa84e8822b05b47b0409588ea07d47b0407d921200444644069935a004448b40678996007c047800908a201f200fc01f012a019c1e98a3080cf0f4c0928097012a00740d3802f0572442407e81150862060405c8127023615744e38713115a22e422a8795060a09f4133824d008611ec0c38057039e01a403383d907d5049e04a8125005e02748844125812a007417c8121011e1ce40748e5d0e1e22cc77b8a02815307ec09983a7057200bc05483c108b214c40a4804f0ae633fa029c1a3033a014c0b4816d13a2036c429411b812a007408d839d0241046e04a811986de24c208ac095011e19ac074411181ee2492079c3b50d4e1c72010c677004103a61e981ec81b71c1c0bb40d1803a138c0d490610555027e5d38159044501fe48e811509d606740b483f6803f057c35e809f07a6159428b8097011e01fc00f80951cba27b448481a7140604841888c43115a22cc22a8ae110ba03444e383b3060a33cc55f8d4702b2056c11188f70042176c06988dc81a3025c00e81fb07a6001c14c83a7075a0f0422c8ab903fa134c154409f803a025404f80c707a64422063c02b04dd02a608a83390e121c1c02989d0813f0f4c0174095812a057a04dc90b168102565f6808e80ff0074099807f0455023600e807d0012023c09180f706e2261408f855914de27da044d0d51e0e3c5a03ec5510012023c537800900fa022400e850312fe104c4cd40898aa2023c1ba836c80fb0024049808f081a01f400e8551011e25fc07e8fb5013d01f62a88189011d018e29b805d839213fa004c009012e007402e802b0212022400e802b0096025a02ec08f146215c404b8a31001224c40d38127147a154400e82b90126017431b807d024210c446882fd0efa076407984c5014e148c0a2850100c63c6202ec097146200244988127147a00bc00e83d70a46017409080fd030229d41a1407d8126002403dc14712610176004893106de069a024c073051a0e2a004c097003a023c02481090cd601742d1800911e227dc315849b00f601f463e85591b0a384445b86a3037a2b7203dc639138e2e442bf8a270a2601ea03ec1ef02660e9c15c84d308b221ac06e826280f7271c5c88d850af21a6466d89b310d5002600e82f90242023c335855100120c5445688b3116e2b845de884f00f60984465407b803a0ae404b81331c76025202ec08f009204243358097003a16dc30e805d11e203dc02fc01b0e1d0176047861d0b6e19ac003801d012e154400483151cf2009400d899a8093025c00e82f90242023c4848a31034e154418880491406002420280930c6e1a5c3888aa91afa358451e88ad1166200442588bf095e12d422a8bbd00da308460c813303de02e41d383ad0e3e1c742bc86991366214c087814b19fe141c01884590836271c21b849d0045012600e82f90242069c1888551121227b404785b70092280c2028ddf0e222b046be86670cee22cc25a885d00ba2db2024c08f0b6e025c00e866b0c3a006c18a40479be20d7200fcef301da1bd4238401d803a023c5f6801e803b011c1e9801f012e023c02480470cde00740088ee1115a22d445b8a8b15c22044427805f00f6126c70f88cb0c72142c1c38215122e0844550407b812e023c4cd832103a20eb40df8ab9032227e202fc08f003e025c0248047003a3b8445a881111662174008866f069a435c36d805f0c56126c70f86cb0c72263434c86110b6a1bac37981930bb5017e008891f13f2034474f84a0803b0124023801f011e0074315849b0012017c4d080f700f6232c31c82ff0136096c28f83df02323ec4139407b803e025c047866f1c25017e047801f003a002447889d5093618ac02480970cde017c03d8925026215642a4855500fa2e446288d850b060bbc62c407b808e025c024805f1196023c00f801d00123fd42898fa1084e282202fc08f003e007400488f113aa012404b805f0602445403e401d803e025c0248047011e19bc4fb823d062a22b445988b717e62a2c5708bbd109e00744cd80070642247c0e88125075a0f1c4fc8ab9119618e404d825b111a13ec08c860f0c290076047801f0cde025c18a88b7109e22cc5de88ad15c2272c4738049008e017c465806d011a247c6b58291003a271c58b83970712087405c8dd718c6153c85b840f18b2337403d86e30f4901ee140828512d5007600f808f0cde025c18a88b7109e35ac4568ae108aa2e4418c801d076601ea046c69704bd012602383d3008e023c04b8121044e007c760866f00220124046862b0936422c6c283bd0b6a1a6448b888d022102361de891e8093023c00f866f0242089c38788b310ba40a41a680490a52232431580c681130ef4492404b877a01da023c01f012e023c0468a030d7a159448489ed0cde069c0238089013a0e5c38789c7115a22cc1d9831908aa2b8442e8abf06fe42a46a390f902b2056c7f2880d1c220a945bf40478096069c017801f012e023c0468a030d7a159448489ed0cde048488482270622145c5e4870f1df622b445980b908aa2b8442e80a90bc20ffc20184090726) (ReplayFast.packedGroup 6 0x86a00dc0030a5632ea006c003024600340908635047e35b41a383411b7d003600d8a87001a19cc38788b315b21bec1b98ca2801b03f4006401d800625fc27784e10c5e126c06a401b8006024c00d8121047e23446b69091068d006e0018093024644241b9823f11a234ec10c88508033000c1a9856311621bdc38489f0802f11fc00140098ba2000e004806713aa00644f682b50006005a004c019003e002400d80038032007404b8003003e023c017810900421a7c30e855918fa3b3c73a866b115a22d445b8025058a2b84408884f00da07aa010c0970032046c017401b8032007c00480970032007c026801b00d20ef41b3401b80a6006402681210042023c084861d012e007c2db8019000600741b7807d18fa19ac00d40218032242402681210622023c02985b7012e000c033801f0ab231f456088ad116622dc257845515c22174427836f1262280c3108b27007236441d990f3060a21dc58083810d4a05641118021112d00e600c8003003e156404b801d05720a6423280810a1a006400e8299057211c483b81cb051e00e406887c50639014e0298019135a025c0348003003e18e47298e9f1345014e00c804d02420c4404780970032000c033801f003a156463e88ad117222dc3e6845515c22b1c427836f00fa014c498805f1b220ecc87983051da221dc58083810c9a2a1451e857902b2027c286850101a603ec167820706b9017e04b8019003a0ae400f829909a6017c040ce3b1479017e3aa801920ee3dda029c097003e0044084891f0c7238bc7298926809b006400e80c680670dc44bd40198066023400c40338066006400f8003011e15640c44033803200740198fd50006374400f4039851e072c126403381fa078a00cc019003e0cd4001808f0ab229bc14f401980ce00cc00e898501fa12b400c4033803e007400c80030ab213f41868b4a80331be4033801d221203f44fa800d95ce40cc26c8343069612442394003812e023c00183f1001a27b415a80170cd6006430e8c3b151a414a00cc08f00ce27541fa83ef07e2007c00c8f551395005e00e802b04d2265c188808f07ea0fbc67b88592242272a006c003003a019c4ea800d049225ec003837512350036047800307ea0fcc1f88997002e187c006905310b22a2c3d883510c11003604780030cbe19ac049800d1362226c019400d8006025c00f89970842276403389d5003a04cc0068039123605e4060403980060dcc4cb4017932e019c4ea83f507e6007401c889b0f6226c418884d312f6005c29e4039811e00ce7f989ca802f03ac0d940038006005c029802f003e002404b801d018e07e200cc735012e186c1c3832904b6044200bc067002e014c00189d3003a04cc256401780060dd4029801d09fa025c001801f011e1be40918133015a119418686fb113622744528ae1109e017c0428979192203cc0528017194219dc00c874903ba02042d58b39053d006600f801d012e15f480985a7075a073c1d34017812e023c001801f061a1bec44e889b15c20074091808512f202940798c91167e229c3ae8ad90d7a04cc2a485550e921cfc03a81dd0ece1eec32a82f3074e079477380fb002e013401c829e802f00cc09b8019002e2d72042c133077e02141d3405f803a04cc04b825b142e18dc12e865507c223fc0d98845009e016c057836a80a7014c02f8095156502b608688d4814b023c5498e46812b0dcc001405f86ea000a029c01d0006025406380970266007c02983bd00a1014e00e8003012a031c1b78120801b04cc0f281f307461164039828d031609da001c053012e003404785b7003a019c00f805f124a036c37c861f09fa245423280c50df62d2c44d889d0a92155422a8ae1223a2a4c0798e470e3211143d9800301ca1dd2001c003014a02b2072c01f012e3f4448f40c5826624641cf80c5010a045206dc01f012e019c492808f12620b1c335891f1e3e387c49388850a16383202fc00700a7003400e806700a6245c02f86f9023e4422062c2b90266115c11787070526036c13b804f10aa0cc41c6405f812e023c46485b7003a0b1c335861d00bd014e0728097003a019c00f801100a6047c080842106e20312080c01d0266007c080809680a700340728179002207bc00e813300ce007c04b811700d201f4090831114060e9c23283ad00a6271c0928545033a155c0aa850d1f420e043ee8ed0824b023c3108311003e025c2db8711158222b445987cd08aa2b8442e838119223b448098b27020e0294145835c80a705e400881ef0266014c22c81f5009e0c741d0805a81cb019c4928095011b1be404640958012007a006c00d003a04cc00f809701ca001c09286f90572096c2328515149218dc50b81cb012a23fc32a83e110aa0dac05784d0824b025c498811b8e6a096c31c8329070e044630a86170b92116a072c00d069a019c088400d801a1be400e8067023e03948844115812a04ec08a819c81cb003437c8097003a04cc00f80e502030b6c02840e58df20074033811f003e025c2108371011a03160bc8f79130d023600f809705b60232006c097003a04cc00f808f001201a40068931058e18e43358e53070e247c493898d093618ac2bf8ae90d3218442da86f1018a039442a40c5811e19ac00f849b1c0e151427483ff20c244840d1894510c1003600e8067023e)) (q (ReplayFast.packedGroup 6 0x3e611c826b0d2e2e92070c98512ee25ec46a897912fe15440c140b5889600140a28157022d002e0ab87090986115c0a280b105ca021c005817504360c7c2a18c7d072a15e45cc88ac81631c242618aa303ce044c2c881730399021e2e980da8093001420b81c4804b05b40cf81f303ca1164024401f800a05140ab81a50201006e853823a800b03e434a8004801b02d4058819b0296021c02c4005800a0032007c259029d003600f801b004a27b4006833501c2003c0a280f90036056c0a383e3012e064c51c82a920ee1d5436d813704ca052c05883a90ded056e0ab80f9028a184430989b30db6096415440e1803e006c0ad400f81f205141e48637040e1844309800f0db6143425e8dc3042e084c19980e119b6139c20f8189169201f432e415b82f60cac0a2815702b6051c22180970eaa1bdc455833101ca112415e806e82f70cac1e4863702b7051430889b302b61b6a012c01f003600941e18369012505760ca899a803f006c00f415ba126370a00fc0f9028a055c0d282b9003e09ec13984bf06ca00fc12c82550dee0f340398a3908a602d4058803388820732002c00501f1009607c80250065006e07c8005003500ce4bd800c8037006c01989ec823b265c4d88cf7061e0c4422e897a8067265c07c8025006503e607c837901f2056c31c83d30df20b1c0a2811d0ce61c3c4568e53070e2b844e7892682b703e41bc80f9043207e41e9411d81f218e40d28387023903e600c822113da265c1b9891a809b013404940af84aa0fda00dc221001a0cd40a2801b015e26b452c80f90a2e07ec0ab82150e1e22b4570815b02ba1a6443b89c7028e025c0c990770eaa225411b846103d201cc3258140828f055c0a28147013e194c03f82bc82bb055c4d9885320ee11840ea415b834a05140ab82b9003e09cc11b825520ed03e600d8464815f006c006814506e2024c0ab8215036a266a00fc09f023e039200dc221001a051435e8637040e02bc4d683110e72006c10e80170612064c04c80e10982007c63e88ad117222dc5708ac7109e0cf4069815d01f20cb40bd40f98ab203e4274815b1479007e31b814503de007c0fa81cf03660704037401f803e28f42bf81ef032613040708309002e051431b89ad040e13a403e80ab03662744132864f02961b8449f84ab0116066a055c1ef01c202ac0b589c703360ecc5808059118e33fc185810d8faa162a00dc335003502be1108123001a0dc42908739001a0dc419a801b021a03840a28637012e1d544cd80170612081c0578c7d0ab222b445b8ae1109e01b4111817b08ae14d411389a3221e15fc71d8f1520e208a611a837d0a71089e286810f13bd088e2ac846f09d2268c0adc07d0afe37542b58e64815f0434070899b002e051431b82070d7a07bc2d88051003e0e6c4d18995015e088c0fa8bb702b61efc0e0c2650381088e0f780970eaa13a40cd807d044502be0868637015e05ac0a58bb704ca1efa111c57f0612048c02c807519fe022c07d86e10d321c6c21c88c7117e23142368a93102a213c4a584f70f3e10b42d481df076e356200dc309002e051431b82070036062404f827304f60bec25f8255007e28e41fb805900e603840858895075605c40a686ef09b62a8c0cd82351d550886121800c815712fc1cd816d015622f210dc39b05bd00360068269043318e41c3801d0239000e7248002842b133c001420f984e000a09fc13f0005081e151800283d307a40014203841e000a05fc0bf0005080665e800283fb0d4c00141ed8852000a0f5ca9100050776358800283b70c4c001400980120cfa0ebc4df0005047608e8002830700240c141d188f2000a0d2c1a50005073e1658002839742c400141c9801210d20e2c4dd000506f627780028377120c00141b38692000a0d4c5750005064e7b2800283230024173418b8bfe000a0c4c8a10005061e19b800282ff0d54001417795f2000a0adcbdd0005056639e800282af18d4001414f921e000a0a3c2d9000505162e1800282772b44001413980120bc209bc201000504c63598002824f05fc00141258992000a08fc4a50005046e2438002822f37b40014115a0e6000a088c5e3000504367f380028203266400140e59d0a000a06dc8d300050356788800281a30fa400140c580121e5a060cc31000502f60048ae4815b1a0400140a58576000a04fc5f50005025e1198002812b2adc001408f80121042046c6870005020613a800280ff1054001407d8bda000a037c5ef000501a62fc800280cf179c001405f8b8e000a029c43b0005013631d8002807318f4001401d847e000a006c00d00330c5c001400d8032003400e8025800603b42e18635047e0cdc3bb814e803b000c31a823f1b7e095423990f68033003448a801d0032111c090897f004a15641e18cc1131d0096001897f0c6a04842e1801f0db618441e48024803300744bb812112fe006439c8025832a263a00cc009000625fc31a88d50242170c2108987097a007c2ac8dd1030618bc4bc80930546006200fc0030a1a05e40f7806f029a28b4172810f04b2234a00ec01f088e000c090847f12fe263c00e8cf4803f007c4bb402183f6145c0bc8133045a067455d807f038a11a4016401f8006048431a81a509de0ae427085750d6609ec12c8255007e28e403980bd07ee042c0a682370a1a) (q (ReplayFast.packedGroup 6 0x1451889ed121200cc01a8009138e002c5b38a990091002e1d98311003e19cc7708b91157e22b445c852f03621f3422a8ae1158e0c148548d4706c20cf411285af014207dc73b80c50f5e093a004c00f0d7a26b40908311000a28c4484800b008a07ec00d86730e1e22e44598ac70f6e2ef4024839b004600942a2848113a2190c0348149147a12c466b828914da036400481ff043e082415680430132016a034c0dd0a62064c28d4049801e055c4d68311000a28c40a280d7067a087408040238016003c0fd81570736009401180dd0a62064c12a80bb1365008e0fd839b004a0524011401b8532072c00d4045801e26b408c8120806b00cc35e8157000a05142258457003e0af408b4033801e002c074400f80aa003a00bc01d028a055c04f83a50119003e00b800f000a002c884837103e226842ae8b4b0e7218bc04940298016111a00bc00f000a26142ae800b0e2222cc56c897f19ea057a007c00b088e002c0079109002e007c39c83630125005e4bf8017032a057a00bc0e7160a012415c81a5074e06a409882e307b211dc0b380dd010d003e005800f22121ce40498363002d00961e080ee802f1ce4049800f01ce00144c2897712fe19cc3178cf51942228c2a2854b0ab6204405980170db6008c06e884504aa04da011c39b033a059449f82e519fe12da00bc005130a25fc67a889d1526226c57088d512f6055c2768511002e0eec38f871d0af21a6466d89b31089005e62c80cf07721c72007c39b01ce001415c801b0102029400781a901ea21d2007c39b08ee0092005c055000a002c518855113da24240908017078629648848023026a19cc45988b7177a213c501849b14da2c0c2d281ab001e035c01483830069003e0058017078629640028a312212008c09a88b7109e280c2a8849b0b4a15e401983e5001e03740458530801f003c51c800b000a011436d851d026e01c40a6825500e6042c4294045801e28e451680690326043c67f804480d3003c51c815704f604c401f814304aa214c022c3cd00e6058c0e640338016048400b83c314b244240078a3900460014518813511662ef44d6831102ae15440198a3d0db6147466b813700e202e41e68e3902a500ce52c8a31026a22dc4278a030aa2126c2d28b03035622cc5de8a6d13da242427680331d7200d68468225043e36b2019c06f138e2964518813511721edc45684550ce602e419d80450066064c0878cff02960f3413683ea806700cc01a4045833a068c0aa8043181500d60ac856e8067112c22b82bd00d2429c02d853b0345008e0078a3902ae0ae40d2807504f604c414c83dd007e0954429804900e6049408581710065005e00589ad02420c440ab8005146205145439109002e31f406b88b911662b1c5de833d043a3b6c1ff809e802f0c440028a310aa227b448480170e2222b445988b708aa2b845de884f140629b4095806d015a0e6c4e383b3004642a41c085af06c2101c1128045006902b60028a310aa21c444568ae1121222dc4278697025611543e68465147a07bc18881571d560eb438e8699029e26cc122853110a60d74087810719fe0e0422c89c6802f005c232400b80aa002a046c0c116760c9c1fb400b800a002c04689a10aa225dc00289a1001e442451c835b015a266a046c37100160232056c3c31982024a046c97f000a26141e180931cd233d203ac2b9034a0e9c1e7827a801f0f8c007406f83de0f141f582e502260fec246400b80160156002817e8017001407c800b00aa197c884806f012601d40da81f080eb00144c2897f0c5e3702037c08d015a050202ac0b5000a44240ab805501c207c41b889a1132a063468f8195117222cc4d58ac7177a0c240ee80af00de035c03a8ba680df043c51c815701ba33fc0378072815f2144045c25501b501be002814502c6066c853806e80ab055c884800500aa07c41b889a10aa21c445a588b30c5e2ef42d680d71d7601d658f821d07fe01a202ac1570016442405a8005028a26144bf855100ea066463e8dd1115a22e4459862f15c22ef404980c30116015405c8b1f07fe01ba02ac1dd14720c240ab856300aa00fc67f8b8d021e211202ac1dd145a055c63e88ad15c201540398113016e037c34c86d90e3611f42bc81cd02de02bc06d40df82ae051430889b307f213e444940b7828212ac32786e081170c246e8855111aa25ec1d684590e3a404c01f869903162e3413d86e1108a0874253810f028233fc32187070cba02e413e8c5b163e1b9c37184070802082c470407591aa25ec002898502ae07bc1cd807511822b6467a809306123aac22c803f171a211408780dd19fd01d61cd81ef02ae051403a8cf501260c2475583ad08b21c7401f8699171a184437083f901160a0a03ac39b0aa2048c44e88a51526213c18a812b0ce619a4049879f00da07bc0918eab06120eb422c871d00ea1a640ef8fc4816b002c0de8081014a0502024c00502ae069415c81c5009209cc853844d01bd02660b4887e803700140d282b900360712005c0050896115c88480b50cbe007c15e80f90a4a001426181dd028e28e404c810f00160384387837103e242e445688b3134223644cb899508aa2ef40c680b7046a035c0148eab1db608941d6840102a20dfa05bc44b01ba05ac00680b680170014198821b0332002a0a3c309010d) (ReplayFast.packedGroup 6 0x8600180310076009401083710b2d00860108511000a07ec09186230d3e19cc01a8ee1005a363404188ad031a0bac176837115c203dc290871d195208b41d681b704520faa010c1fb007a001c01080050c461a7c37d843911d62d2c44d889d036e15342af811d152616247108aea80431af401081fb007b001c1c2402580620ba401d80251dc222cc56c8cf5053d00b6002869f0ce600d4387848f115a00b45708cac804b009401d8031007a0014871855d035900f6012803b000a000c1eb80050a12188c34f843921c615e42a28505035e029c07840258006009401dc09300061ce2018c00302be00ec002897f0c4e000c46a803080770014001803b130e057c01e81fb0083010447540438cbe04ba020c00712ee0eb41d9835f074d00f6002800307ae2454235801b0af20b844c2403b800a057c4bf862711aa0094018c0050ce60c1c475846b19420bb417781b70a4e1964828402581ce0066002813300270acc475400d800a189420e831b0936201c40a8e0b09163234009803b03221d843b186750ea600342eb82ed04fe1a8412582d7110a1b3a006c1030371000e018800d004a048400180050032280c1eb8c7d115a22cc45a88b71516200c5de8811109e00140d385590246126c31289090b56169422781d3007a0e0c20e8e0b091615ec8418013032200ec33887610592175a01ec0050af2242451e8f2d1462035c8468c630b1a1b8c4218a650721006600280190ce6280c24d8625034e3b8445688b7006a31445f9884f0d421a6c1778005024627b4484817d1e9a15242aa8a3d0e92377420e810309ed0066017801880631354012c005001a32dc44e8a9318fa003401280030062065400383cb034a0ae409983eb03e604f4020806480630094003829e804b00340018031221200940f840338c463742018c00d000644244bf802599ea2274549819518fa006600282b9034a07bc09983a7079a00fc02782710c820ada006c0930786000e16d8003001a048400c802f000a154438888b9158e280c52c807b11662ef453688b7109e22b45708a8b08aa27b448489ad009a0c2401280d71d76423462d8edb043a089410f86e3080209cc47082450d4a18342158606804b0c44091806d025600944e383b321520e041b085af044a0cf2012c00503de0e6c01283eb034201e200cc00300660064006c00d000600c400280610c4e07c2019c00709960014049804d0612069408d805304e6429c14d403180620012006c0050006003414f403192fe00362a88cde80070b6c0028003000e00bc1eb8093009a0c24093800d053e189c7e886fb11362b841ba892701122152006c005009a024c184812707ae25fc3138fd10df6261c44d8ae101122112001c12d05b6001400191090062024c0268309006600344d68c7d115a2b8401e8235138e014c0d281bb10ee0244811403d935a280c0218a3d150a143401e8193112a0cc408788a91576140429d8462807b00142868093061201341eb820104f600fc031803c8087001463e88ad17e61074887835710e500f6286846f1682017c12880e5016201ca019c0052212024c184800300620f5c00689ad18fa156445688b715c2213c71d8a3d150a14340198197138d00ce002850d07ae018c286809306120134237811500be025c1978b8d04a200fc01e400d800a31f445981f115b21ed2001c2db000a44240188093009a16c41848043135a000c1cd8133138e00cc006854508ea07d43888091039e22b43708ae1220500360028193098226b418481ef02f20d3c2748a3d00fe01f4033857f0122003437086f70156195c0a04033935a27b40bc820104e609140198a3d0a1a0d3c2598475028100ce1d98033037e011c46388bf08da2a4c38883d50e1d000e002830903de05e475583ad0b1e00fc22c89c7008a000c0c984c10092151423a871100b222b4730805a8093068c274807f00b1000e002858f007e05e413982e3000601cc0c481f502cd01160028053034a09343208272808700142d881f106e2189c4cb88d900a216b44ca8efd0df6226c44e88a5169611545708a93100e15142a4855521f203cc6f4834f09e21d244d187f3093a10740e440358ce63612019d013171e38fa018c005024225fc31386fb114a213c403889d1526226c5708239221231f4002850d024612f4090897f0c4e23544bd817903de0d3c25984e702a628b42a2847513e20ffc01882c300da190c21e8b3908bd008e00281a703fa0c044e3401b800a157431188eb08d632dc65081b7113a198c3388a830035007e19084f50481006e06590bf0409006649881c714b1005e88a8092801f1d4400240099d6200160048639000a051437f8017001218e400c86ff06f202fc39a8005012600ac0078015803600ac88a8673115a22e445b8ae10f2a213c03b8553089e032c0ec8da722023bac1538e1b092a42d400a808f11ce160c3f787890bae33cc0b0401b93ee2f6c492401980120f4c011801f0032008c004801b06f1006600780090e6a00144fb8925145e19cc77583d2802f29c4308806b089a194c08b400f8032005c0074029864e038c1a2400f8012008c00783d28047002431c8005028a1bfc538806b089a105c09f400f80120de4007801b8012012c084400f800a002413489a106de2492005c321074a0302004c019005201540078121135a)))) (q (q (ReplayFast.packedGroup 5 0x14312800105f203f40f18e631fe900ae0008187003a0134107809f02020fdc07681d1064a075a012c005000600442ac8025005600867138673004100ae01286bd000200ac2324025802215640018109012600940188367005a0b1a018ccdf000900b6002837313da24240ec855900020f5c0fe804d01aa09144e3850f07662c1c2bc802d1cee03ec282852302ee141a016c1d90ab20ecc58383190f9e1f4c3e887df109e230418290f31fe20842012c0050002060407e805305a2093432080d4802300041d28029167600741a5834301d615a4379813b21f611241fb84530072076c4e840039336000400e8003017a004404a81870eee2092001c003000207f44da90d10011004648f837305ed000e00083a5167600a4412400180020de4000801100020f4c0018001004a01dc4924025877a00b2001c00500020f5c0018027005a0094002802d00620f5c0008003004e27e42bf80050d3e3b0c38d4031800a0f5c0008003004e00b4012800500020f5c0018027005a1a7c48f89f91d3e361c45f8a930266000401c8085057206946238329023e0a84181870e805b042400040279b4a12f42858e5300ba018c29f809b0221000e00280010e6a0f5c00180931ffe09a42cf80259e3e0ef44934021916a204470f4003897a142c0318df309c900060018447000200bc0018001140600840fd89ad0242009401d8027000a0484312869f024624247708673006a22b44598d8d093e124c5708bbd05da2ae438d83bb03c20e44421802d1462035c62e8d0a805b00144848ee1115a2b8455c874b07761a7c38d88b90f2a22cc18889ed0a2e00b42a285670ac227443218cdd0a5a14bc3dc81850b7e034c5974027804a26b418880271462157406b8c5d0e2228f4456851115c200c400489c6804f00140d282b90d3e27b428b8031138e0ecc43b88c7117e1f542368a93060a3884387876f1e7a09f432f9075052a07fc068802700ae092c7fd80a2806300140d282b903f60a641d383ad08b22ae401f80a3118e04341384025800a26b40fd8a0301d21a7c31280251dc20c0433988ad138e3634570839b05d6332a012c00501d226b40fd8133057206941d380a9075a271c55c88c7117e11b4549830500861c3a010c4d50003000c2238003004200940af800109ea0012000c1fb02be00c4002835b000e188c34f8123196e23ac235889b114e227445283ad0b0a161c5458ac71526201c1d3903d02660a647108f3d217213c43f987630ef604e41b8899b083a20bc7c18001020900c60208004804b0014010803b0c461bec44d8025221200140e183da804b001434f897f122a20bc07f8b4312ed) (ReplayFast.packedGroup 4 0x2e001802f0002000c190846500121564018891f01aa030474f825307ba27e43d388248013000400580038006111c00480030026000c1bc8005001200440008203138e166c2ac82f91212280c7f7812300060f0c1f383dd14b2126c33991150c4a22cc45a88b7177a204442786cb02520a7434c869b003228f4511800c8033007417c8673093624245108a311606381c0d585790ee600dc05c86ef03d5004e1bc89ac8023000c2238011001200040018379078624c452c8a031ade3bac5188673018d00260018447000a00240158001003a00cc25c4009800a00244cd86270006000419a8ab31ba2111a004c0030012111c066889d152631f4008400981260f0c001c003000200241e9802b0026008c0c7401380020024001802b03f6004c0ae80c88027001400081fd0056004c770830111661b044da4013800a000401580fd00250026002801900060004010801b03fa0f4c4e38a03135a24244f683190012189446388bf118611b45498811060a2d9c79e8a31018e19cc14380b30a31006e010801900060004012899b122e006c4d0819501fa13640f68850804b001400081fd087e0ff200cc003004a000419a8ab300320082012c00107a6027200cc00501ce00041d2801906023534060402182be000e0028003004a00442ac802b0042)) (q (ReplayFast.packedGroup 2 0x90413c800f1401001e00580070005002e002800b0df2000c1eb8011004e004c006906d058d0036006800100060c841208bdb0211004e00283d70006002c0088027001a247c74f89f88023002c006800100060c84120801502110036002800100060c84120820d074a00a40848bab167619cc87d876b1049) (q (ReplayFast.packedGroup 1 0x4003815e80030014000801f0005001e003837900060d340d380070786001400080030642090400586270df6227454980170011002e00080030642) (ReplayFast.packedGroup 0 0xe0f4c001834d034e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445857 : (runProg 6 (evenMask 217) (s2445857,get4 s2445857 0) p2445857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h61 h62 h64 h66 h84 h92 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445857 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4110 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1723,Z2600⟩,⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1027,(R u37 (R u7 Z1971 7) 37),Z2780⟩,⟨⟨Z509,Z3929,Z509,Z509⟩,(R u84 Z1221 84),(R Z2219 u123 123),(R u121 Z3142 121)⟩,⟨⟨Z656,Z4023,Z656,Z656⟩,(R (R Z1470 u30 30) u61 61),Z2389,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z871,Z4127,Z871,Z871⟩,Z1788,Z2650⟩,⟨⟨(R u1 Z398 1),Z3861,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),Z2031,Z2813⟩,⟨⟨Z545,Z3949,Z545,Z545⟩,(R u121 Z1265 121),(R Z2274 u100 100),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z703,Z4041,Z703,Z703⟩,Z1534,Z2439,Z3477⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3752,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z908,Z4147,Z908,Z908⟩,(R u37 Z1879 37),(R Z2694 u100 100)⟩,⟨⟨Z446,Z3883,Z446,Z446⟩,Z1128,(R u121 Z2100 121),Z2862⟩,⟨⟨Z579,(R Z3968 u100 100),Z579,Z579⟩,Z1331,(R u101 Z2317 101),Z3319⟩,⟨⟨(R u71 Z742 71),Z4059,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1581 96),Z2511,Z3563⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3782,(R u7 Z316 7),(R u7 Z316 7)⟩,Z969,(R u37 Z1910 37),Z2754⟩,⟨⟨Z470,Z3912,Z470,Z470⟩,(R u71 Z1171 71),Z2161,Z2908⟩,⟨⟨(R Z625 u5 5),(R Z4005 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1381,Z2356,Z3351⟩,⟨⟨(R Z783 u32 32),Z4091,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u128 (R u96 Z1642 96) 128),(R Z2567 u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z830 1),Z4115,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1728,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z362 71),Z3828,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z2792⟩,⟨⟨Z519,Z3933,Z519,Z519⟩,(R u96 (R u84 Z1226 84) 96),Z2250,(R u121 Z3150 121)⟩,⟨⟨Z679,Z4027,Z679,Z679⟩,Z1489,Z2404,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z883,Z4133,Z883,Z883⟩,Z1819,Z2658⟩,⟨⟨(R u65 Z418 65),Z3866,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1098 u30 30),(R Z2058 u100 100),Z2829⟩,⟨⟨Z551,Z3953,Z551,Z551⟩,(R u121 Z1274 121),(R u37 Z2281 37),(R Z3263 u123 123)⟩,⟨⟨(R u7 Z713 7),Z4045,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1543,(R (R Z2460 u44 44) u64 64),Z3495⟩⟩,⟨⟨⟨Z264,Z3758,Z264,Z264⟩,⟨Z932,Z4152,Z932,Z932⟩,(R u101 Z1890 101),(R u37 Z2710 37)⟩,⟨⟨Z452,Z3895,Z452,Z452⟩,(R u7 Z1139 7),Z2112,Z2875⟩,⟨⟨Z590,Z3972,Z590,Z590⟩,(R Z1339 u122 122),(R u62 Z2332 62),Z3324⟩,⟨⟨(R u71 Z749 71),Z4064,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1585 96),(R u121 Z2525 121),Z3569⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3787,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1002 84),(R u101 Z1932 101),(R u62 Z2762 62)⟩,⟨⟨Z478,(R Z3916 u100 100),Z478,Z478⟩,Z1177,(R Z2168 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z631,Z4009,Z631,Z631⟩,(R (R Z1390 u92 92) u123 123),Z2368,Z3382⟩,⟨⟨Z791,Z4095,Z791,Z791⟩,(R u128 (R u96 Z1652 96) 128),Z2579,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3668,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z845 65),Z4119,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1735,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z367 71),Z3833,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1056,Z2022,(R Z2801 u126 126)⟩,⟨⟨Z525,Z3939,Z525,Z525⟩,(R u57 Z1239 57),Z2256,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z689,Z4031,Z689,Z689⟩,Z1497,Z2421,Z3447⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R u84 Z892 84),Z4137,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1831,Z2674⟩,⟨⟨(R u65 Z427 65),Z3875,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1107,(R u57 Z2067 57),Z2839⟩,⟨⟨(R u28 Z558 28),Z3957,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z1280 121),(R u37 Z2294 37),(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u7 Z720 7),Z4051,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1565,(R u128 Z2477 128),Z3519⟩⟩,⟨⟨⟨Z288,Z3763,Z288,Z288⟩,⟨(R u84 Z944 84),Z4157,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u101 Z1896 101),(R Z2722 u61 61)⟩,⟨⟨Z456,Z3901,Z456,Z456⟩,(R u7 Z1146 7),(R (R Z2140 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R Z597 u92 92),Z3976,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u28 Z1343 28),(R u62 Z2341 62),Z3331⟩,⟨⟨Z759,Z4083,Z759,Z759⟩,Z1590,Z2541,Z3575⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3801,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1936 101),(R u62 Z2767 62)⟩,⟨⟨(R Z487 u66 66),Z3921,(R Z487 u66 66),(R Z487 u66 66)⟩,(R (R Z1203 u20 20) u32 32),(R (R Z2191 u44 44) u59 59),(R u121 Z2942 121)⟩,⟨⟨Z638,Z4013,Z638,Z638⟩,(R u28 Z1398 28),(R Z2378 u126 126),Z3388⟩,⟨⟨Z797,Z4102,Z797,Z797⟩,(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z4123,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1761 u66 66) u100 100),(R Z2646 u123 123)⟩,⟨⟨Z387,Z3854,Z387,Z387⟩,(R Z1070 u69 69),Z2027,Z2806⟩,⟨⟨Z535,Z3944,Z535,Z535⟩,(R u57 Z1248 57),Z2265,Z3231⟩,⟨⟨Z699,Z4037,Z699,Z699⟩,(R u96 Z1528 96),Z2432,Z3469⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,⟨Z899,Z4142,Z899,Z899⟩,(R Z1842 u44 44),(R u84 Z2682 84)⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,Z1124,(R u57 Z2080 57),Z2855⟩,⟨⟨Z573,Z3963,Z573,Z573⟩,(R u28 Z1291 28),(R u101 Z2310 101),(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z728,Z4055,Z728,Z728⟩,Z1571,(R u57 Z2493 57),Z3536⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3775,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u84 Z950 84),Z4162,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨Z460,Z3905,Z460,Z460⟩,(R u71 Z1163 71),Z2145,(R u128 Z2893 128)⟩,⟨⟨Z605,Z4000,Z605,Z605⟩,(R u28 Z1349 28),(R u62 Z2345 62),Z3336⟩,⟨⟨Z771,Z4087,Z771,Z771⟩,Z1605,(R Z2562 u58 58),Z3582⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3820,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1940 101),(R u62 Z2771 62)⟩,⟨⟨(R Z492 u66 66),Z3925,(R Z492 u66 66),(R Z492 u66 66)⟩,(R u96 (R u84 Z1213 84) 96),Z2198,Z3052⟩,⟨⟨(R Z651 u69 69),Z4018,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R u28 (R Z1416 u20 20) 28) u32 32),Z2382,Z3424⟩,⟨⟨Z802,(R Z4106 u100 100),Z802,Z802⟩,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3654,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4111 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1724,Z2601⟩,⟨⟨(R u7 Z344 7),Z3825,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),Z2783⟩,⟨⟨Z512,Z3930,Z512,Z512⟩,(R u96 Z1222 96),(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨⟨Z659,Z4024,Z659,Z659⟩,(R (R Z1471 u30 30) u61 61),Z2392,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3701,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4130,Z873,Z873⟩,Z1791,Z2652⟩,⟨⟨(R u1 Z401 1),Z3862,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1076,Z2034,Z2815⟩,⟨⟨Z546,Z3950,Z546,Z546⟩,(R u121 Z1268 121),(R Z2275 u100 100),(R u128 Z3239 128)⟩,⟨⟨Z704,Z4042,Z704,Z704⟩,(R u96 Z1537 96),Z2444,Z3483⟩⟩,⟨⟨⟨Z247,Z3754,Z247,Z247⟩,⟨(R Z915 u66 66),Z4148,(R Z915 u66 66),(R Z915 u66 66)⟩,(R u37 Z1880 37),Z2700⟩,⟨⟨Z447,Z3884,Z447,Z447⟩,Z1129,(R u121 Z2102 121),Z2863⟩,⟨⟨Z581,Z3969,Z581,Z581⟩,(R (R Z1336 u92 92) u122 122),Z2325,Z3321⟩,⟨⟨(R u71 Z745 71),Z4060,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1582 96),(R u121 Z2516 121),Z3564⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3783,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z997 84),(R u37 Z1911 37),(R u62 Z2755 62)⟩,⟨⟨Z472,Z3913,Z472,Z472⟩,(R u71 Z1172 71),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z626,Z4006,Z626,Z626⟩,Z1384,Z2359,Z3353⟩,⟨⟨Z785,Z4092,Z785,Z785⟩,(R u96 Z1646 96),Z2570,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z833,Z4116,Z833,Z833⟩,Z1729,(R Z2619 u59 59)⟩,⟨⟨(R u71 Z364 71),Z3829,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),Z2795⟩,⟨⟨Z520,Z3934,Z520,Z520⟩,(R u84 Z1227 84),Z2252,(R Z3155 u126 126)⟩,⟨⟨Z680,Z4028,Z680,Z680⟩,Z1494,Z2406,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z4134,Z884,Z884⟩,Z1821,Z2659⟩,⟨⟨(R u65 Z421 65),Z3868,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1100 u30 30),(R Z2059 u100 100),Z2832⟩,⟨⟨(R u28 Z552 28),Z3954,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u121 Z1276 121),(R u37 Z2285 37),(R u128 Z3295 128)⟩,⟨⟨(R u7 Z714 7),Z4046,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1551 u126 126),(R (R Z2461 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨Z267,Z3759,Z267,Z267⟩,⟨Z935,Z4153,Z935,Z935⟩,(R u101 Z1891 101),(R u37 Z2712 37)⟩,⟨⟨Z453,Z3896,Z453,Z453⟩,(R u7 Z1141 7),Z2117,(R Z2880 u64 64)⟩,⟨⟨(R Z593 u92 92),Z3973,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1340 u92 92) u122 122),(R u62 Z2335 62),Z3325⟩,⟨⟨(R u71 Z751 71),(R Z4079 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1586 96),(R u121 Z2529 121),Z3570⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3789,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1003 84),(R u101 Z1933 101),(R u62 Z2764 62)⟩,⟨⟨Z479,Z3918,Z479,Z479⟩,Z1182,(R Z2169 u122 122),(R u121 Z2939 121)⟩,⟨⟨Z632,Z4010,Z632,Z632⟩,(R (R Z1391 u92 92) u123 123),Z2370,Z3384⟩,⟨⟨(R u96 Z794 96),Z4096,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u96 (R Z1653 u92 92) 96),Z2583,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4120,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1737,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z368 71),Z3835,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1058,Z2023,(R Z2803 u126 126)⟩,⟨⟨Z526,Z3941,Z526,Z526⟩,(R u57 Z1242 57),Z2259,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨Z691,Z4033,Z691,Z691⟩,Z1498,Z2424,Z3449⟩⟩,⟨⟨⟨Z152,Z3716,Z152,Z152⟩,⟨(R u84 Z894 84),Z4139,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1837,Z2675⟩,⟨⟨(R u65 Z428 65),Z3876,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1112,(R u57 Z2070 57),Z2843⟩,⟨⟨(R u28 Z560 28),Z3959,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1282,(R Z2299 u61 61),(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R u7 Z722 7),Z4052,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1566,Z2483,Z3524⟩⟩,⟨⟨⟨Z293,Z3769,Z293,Z293⟩,⟨(R u84 Z945 84),Z4158,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 Z1898 101),(R u101 Z2729 101)⟩,⟨⟨Z457,Z3902,Z457,Z457⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨(R Z598 u92 92),Z3977,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1344 28),Z2342,Z3332⟩,⟨⟨Z762,Z4084,Z762,Z762⟩,Z1592,Z2544,Z3578⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3805,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1937 101),(R u62 Z2768 62)⟩,⟨⟨(R Z488 u66 66),Z3922,(R Z488 u66 66),(R Z488 u66 66)⟩,(R (R Z1204 u20 20) u32 32),(R (R Z2193 u44 44) u59 59),(R u121 Z2943 121)⟩,⟨⟨Z641,Z4014,Z641,Z641⟩,(R u28 Z1404 28),(R Z2379 u126 126),Z3390⟩,⟨⟨(R u96 Z798 96),(R Z4103 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u37 (R u1 Z1677 1) 37),Z2590,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z4124,Z859,Z859⟩,Z1765,Z2647⟩,⟨⟨(R u1 Z389 1),Z3858,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1072 u69 69),Z2028,Z2807⟩,⟨⟨Z538,Z3946,Z538,Z538⟩,(R u57 Z1251 57),Z2268,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z700,(R Z4038 u100 100),Z700,Z700⟩,(R u96 Z1529 96),Z2434,Z3470⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),Z4143,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1843 u44 44),(R u84 Z2686 84)⟩,⟨⟨Z441,Z3880,Z441,Z441⟩,Z1125,Z2086,Z2856⟩,⟨⟨Z574,Z3964,Z574,Z574⟩,(R u28 Z1302 28),(R u101 Z2311 101),(R u128 (R Z3311 u126 126) 128)⟩,⟨⟨(R u71 Z733 71),Z4056,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1572,(R u57 Z2497 57),Z3545⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3776,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u84 Z952 84),Z4164,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨Z462,Z3906,Z462,Z462⟩,(R u71 Z1165 71),Z2154,(R u128 Z2894 128)⟩,⟨⟨Z609,Z4001,Z609,Z609⟩,Z1358,(R u62 Z2346 62),Z3337⟩,⟨⟨Z773,Z4088,Z773,Z773⟩,(R u96 Z1634 96),(R Z2563 u58 58),Z3585⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3821,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1941 101),Z2772⟩,⟨⟨Z493,Z3926,Z493,Z493⟩,(R u96 Z1217 96),Z2205,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z652,Z4020,Z652,Z652⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),Z2383,Z3425⟩,⟨⟨(R u96 Z803 96),(R Z4107 u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,(R u101 (R u65 Z1703 65) 101),Z2594,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3656,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z821 1),(R Z4113 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1726,(R Z2615 u59 59)⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,Z1030,(R u37 (R u7 Z1974 7) 37),Z2786⟩,⟨⟨Z514,Z3931,Z514,Z514⟩,(R u96 Z1223 96),(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨⟨(R Z675 u30 30),Z4025,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1472 u30 30) u61 61),Z2394,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3703,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z881,Z4131,Z881,Z881⟩,(R Z1813 u100 100),Z2653⟩,⟨⟨(R u1 Z405 1),Z3863,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1077,Z2035,Z2817⟩,⟨⟨Z547,Z3951,Z547,Z547⟩,(R u121 Z1270 121),Z2276,(R u128 Z3246 128)⟩,⟨⟨(R u7 Z707 7),Z4043,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u96 Z1538 96),(R (R Z2456 u44 44) u64 64),Z3486⟩⟩,⟨⟨⟨Z259,Z3756,Z259,Z259⟩,⟨Z917,Z4149,Z917,Z917⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨Z450,Z3885,Z450,Z450⟩,(R u7 Z1135 7),(R u121 Z2106 121),Z2866⟩,⟨⟨Z583,Z3970,Z583,Z583⟩,(R (R Z1337 u92 92) u122 122),Z2329,Z3322⟩,⟨⟨(R u71 Z746 71),Z4061,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1583 96),(R u121 Z2519 121),Z3566⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3784,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z999 84),(R u37 Z1913 37),Z2757⟩,⟨⟨Z473,Z3914,Z473,Z473⟩,(R u71 Z1174 71),(R Z2166 u122 122),(R u57 Z2927 57)⟩,⟨⟨Z628,Z4007,Z628,Z628⟩,(R Z1388 u92 92),Z2362,Z3359⟩,⟨⟨(R u96 Z787 96),Z4093,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u128 (R u96 Z1647 96) 128),Z2573,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4117,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1731,(R Z2620 u59 59)⟩,⟨⟨(R u71 Z365 71),Z3830,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),Z2798⟩,⟨⟨Z522,Z3937,Z522,Z522⟩,(R u96 Z1228 96),Z2253,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z682,Z4029,Z682,Z682⟩,Z1495,Z2408,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),Z4135,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1824,Z2661⟩,⟨⟨(R u65 Z422 65),Z3873,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1101 u30 30),(R Z2060 u100 100),Z2833⟩,⟨⟨(R u28 Z554 28),Z3955,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R u128 Z3296 128)⟩,⟨⟨(R u7 Z716 7),Z4047,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,(R u128 Z2473 128),Z3501⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3760,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z938 u20 20),Z4154,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z454,Z3897,Z454,Z454⟩,(R u7 Z1143 7),Z2126,(R Z2881 u64 64)⟩,⟨⟨(R Z595 u92 92),Z3974,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1341,(R u62 Z2339 62),Z3327⟩,⟨⟨Z754,(R Z4080 u100 100),Z754,Z754⟩,(R u96 Z1588 96),(R u121 Z2532 121),Z3572⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3791,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1008 84),(R u101 Z1934 101),Z2765⟩,⟨⟨Z482,Z3919,Z482,Z482⟩,Z1186,Z2170,(R u121 Z2940 121)⟩,⟨⟨Z635,Z4011,Z635,Z635⟩,(R (R Z1392 u92 92) u123 123),Z2373,Z3385⟩,⟨⟨Z795,Z4097,Z795,Z795⟩,Z1659,Z2586,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4121,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1755,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,Z2025,(R Z2804 u126 126)⟩,⟨⟨Z529,Z3942,Z529,Z529⟩,(R u57 Z1244 57),Z2261,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z696,Z4034,Z696,Z696⟩,Z1499,Z2427,Z3458⟩⟩,⟨⟨⟨Z154,Z3718,Z154,Z154⟩,⟨Z895,Z4140,Z895,Z895⟩,(R Z1839 u44 44),(R u84 Z2677 84)⟩,⟨⟨(R u65 Z430 65),Z3877,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1119,(R u57 Z2074 57),Z2845⟩,⟨⟨(R u28 Z563 28),Z3961,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1288,(R u101 Z2304 101),(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u7 Z723 7),(R Z4053 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1568,Z2488,Z3525⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3773,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u84 Z947 84),Z4159,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1899 101),(R u101 Z2738 101)⟩,⟨⟨Z458,Z3903,Z458,Z458⟩,(R u7 Z1149 7),(R Z2142 u58 58),(R Z2885 u64 64)⟩,⟨⟨Z599,Z3979,Z599,Z599⟩,(R u28 Z1346 28),(R u62 Z2343 62),Z3333⟩,⟨⟨Z765,Z4085,Z765,Z765⟩,Z1597,Z2557,Z3579⟩⟩,⟨⟨⟨Z334,Z3806,Z334,Z334⟩,(R u84 Z1019 84),(R u101 Z1938 101),Z2769⟩,⟨⟨(R Z490 u66 66),Z3923,(R Z490 u66 66),(R Z490 u66 66)⟩,(R (R Z1207 u20 20) u32 32),(R (R Z2194 u44 44) u59 59),(R u121 Z2944 121)⟩,⟨⟨Z644,Z4016,Z644,Z644⟩,(R u28 Z1410 28),(R Z2380 u126 126),Z3394⟩,⟨⟨(R u96 Z800 96),(R Z4104 u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3642⟩⟩⟩,⟨⟨⟨⟨Z61,Z3691,Z61,Z61⟩,⟨Z864,Z4125,Z864,Z864⟩,Z1773,Z2648⟩,⟨⟨(R u1 Z392 1),Z3859,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1073 u69 69),Z2029,Z2808⟩,⟨⟨Z540,Z3947,Z540,Z540⟩,(R u57 Z1253 57),(R Z2270 u100 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z701,Z4039,Z701,Z701⟩,Z1531,Z2435,Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3724,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z903 84),Z4144,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1844 u44 44),(R u84 Z2688 84)⟩,⟨⟨Z443,Z3881,Z443,Z443⟩,Z1126,(R u121 Z2093 121),Z2859⟩,⟨⟨Z576,Z3966,Z576,Z576⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2313 101),Z3317⟩,⟨⟨(R u71 Z736 71),Z4057,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1574 u32 32),(R u57 Z2499 57),Z3546⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3778,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z958,Z4166,Z958,Z958⟩,(R u37 Z1907 37),Z2748⟩,⟨⟨Z467,Z3907,Z467,Z467⟩,(R u71 Z1167 71),Z2156,(R u128 Z2896 128)⟩,⟨⟨Z611,Z4003,Z611,Z611⟩,(R Z1367 u59 59),(R u62 Z2348 62),Z3339⟩,⟨⟨Z776,Z4089,Z776,Z776⟩,(R u128 (R u96 Z1636 96) 128),(R Z2565 u58 58),Z3589⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3822,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,Z1957,(R u62 Z2773 62)⟩,⟨⟨Z500,Z3927,Z500,Z500⟩,(R u96 (R u84 Z1219 84) 96),Z2214,(R u128 Z3095 128)⟩,⟨⟨Z653,Z4021,Z653,Z653⟩,Z1447,Z2385,Z3427⟩,⟨⟨(R u96 Z804 96),(R Z4108 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u101 (R u65 Z1704 65) 101),Z2595,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3658,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z4114,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1727,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z361 71),Z3827,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2791⟩,⟨⟨Z515,Z3932,Z515,Z515⟩,(R u96 (R u84 Z1225 84) 96),(R Z2222 u123 123),(R u121 Z3149 121)⟩,⟨⟨(R Z678 u30 30),Z4026,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1487,Z2401,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3706,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4132,Z882,Z882⟩,(R Z1814 u100 100),Z2655⟩,⟨⟨(R u65 Z415 65),Z3864,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1083,Z2053,Z2824⟩,⟨⟨(R u28 Z549 28),Z3952,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u128 Z3247 128)⟩,⟨⟨(R u7 Z710 7),Z4044,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1540 96),(R (R Z2458 u44 44) u64 64),Z3488⟩⟩,⟨⟨⟨Z261,Z3757,Z261,Z261⟩,⟨Z928,Z4150,Z928,Z928⟩,(R u101 Z1889 101),(R u37 Z2706 37)⟩,⟨⟨Z451,Z3886,Z451,Z451⟩,(R u7 Z1137 7),(R u121 Z2109 121),Z2869⟩,⟨⟨Z587,Z3971,Z587,Z587⟩,(R (R Z1338 u92 92) u122 122),Z2330,Z3323⟩,⟨⟨(R u71 Z748 71),Z4062,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1584 96),(R u121 Z2523 121),Z3568⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3786,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1000 84),Z1931,(R u62 Z2758 62)⟩,⟨⟨Z476,(R Z3915 u100 100),Z476,Z476⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R u57 Z2928 57)⟩,⟨⟨Z629,Z4008,Z629,Z629⟩,(R (R Z1389 u92 92) u123 123),Z2366,Z3372⟩,⟨⟨(R u96 Z790 96),Z4094,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u128 (R u96 Z1648 96) 128),Z2577,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4118,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1732,Z2632⟩,⟨⟨(R u71 Z366 71),Z3831,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,Z2011,(R Z2800 u126 126)⟩,⟨⟨Z523,Z3938,Z523,Z523⟩,Z1235,Z2255,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z688,Z4030,Z688,Z688⟩,Z1496,Z2420,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),Z4136,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1830,Z2664⟩,⟨⟨(R u65 Z424 65),Z3874,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1102 u30 30),Z2064,Z2837⟩,⟨⟨Z557,Z3956,Z557,Z557⟩,(R u121 Z1279 121),(R u37 Z2291 37),(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨(R u7 Z719 7),Z4049,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1564,(R u128 Z2475 128),Z3506⟩⟩,⟨⟨⟨Z287,Z3762,Z287,Z287⟩,⟨(R Z940 u20 20),Z4155,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u101 Z1895 101),(R u37 Z2719 37)⟩,⟨⟨Z455,Z3898,Z455,Z455⟩,(R u7 Z1145 7),(R (R Z2138 u44 44) u58 58),Z2882⟩,⟨⟨(R Z596 u92 92),Z3975,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u28 Z1342 28),Z2340,Z3328⟩,⟨⟨Z758,Z4082,Z758,Z758⟩,(R u96 Z1589 96),Z2537,Z3574⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3792,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1012 84),(R u101 Z1935 101),Z2766⟩,⟨⟨Z485,Z3920,Z485,Z485⟩,Z1198,Z2181,(R u121 Z2941 121)⟩,⟨⟨Z637,Z4012,Z637,Z637⟩,(R u28 Z1397 28),(R Z2376 u126 126),Z3386⟩,⟨⟨(R u96 Z796 96),Z4098,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),Z4122,(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z1760 u66 66) u100 100),(R Z2645 u123 123)⟩,⟨⟨Z386,Z3841,Z386,Z386⟩,Z1067,Z2026,(R Z2805 u126 126)⟩,⟨⟨Z531,Z3943,Z531,Z531⟩,(R u57 Z1245 57),Z2262,Z3211⟩,⟨⟨Z697,Z4036,Z697,Z697⟩,(R u96 Z1527 96),Z2430,Z3463⟩⟩,⟨⟨⟨Z156,Z3719,Z156,Z156⟩,⟨Z897,Z4141,Z897,Z897⟩,(R Z1840 u44 44),(R u84 Z2680 84)⟩,⟨⟨Z436,Z3878,Z436,Z436⟩,Z1123,(R u57 Z2076 57),Z2850⟩,⟨⟨(R Z568 u44 44),Z3962,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u28 Z1290 28),(R u101 Z2307 101),(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u7 Z725 7),Z4054,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1569,(R u57 Z2490 57),Z3534⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3774,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u84 Z948 84),Z4161,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨Z459,Z3904,Z459,Z459⟩,Z1151,(R (R Z2143 u44 44) u58 58),(R u128 Z2890 128)⟩,⟨⟨Z602,Z3999,Z602,Z602⟩,(R u28 Z1347 28),Z2344,Z3335⟩,⟨⟨Z769,Z4086,Z769,Z769⟩,Z1598,Z2560,Z3581⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3816,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1939 101),(R u62 Z2770 62)⟩,⟨⟨(R Z491 u66 66),Z3924,(R Z491 u66 66),(R Z491 u66 66)⟩,(R u84 Z1209 84),(R (R Z2195 u44 44) u59 59),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z647 u69 69),Z4017,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z2381 u126 126),Z3412⟩,⟨⟨(R u96 Z801 96),(R Z4105 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨Z88,Z3692,Z88,Z88⟩,⟨Z869,Z4126,Z869,Z869⟩,Z1787,Z2649⟩,⟨⟨(R u1 Z396 1),Z3860,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1074 u69 69),Z2030,Z2811⟩,⟨⟨Z541,(R Z3948 u100 100),Z541,Z541⟩,(R u57 Z1254 57),(R Z2271 u100 100),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z702,Z4040,Z702,Z702⟩,Z1532,Z2437,Z3475⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3733,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z905 84),Z4146,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u37 Z1873 37),(R u84 Z2691 84)⟩,⟨⟨Z444,Z3882,Z444,Z444⟩,Z1127,(R u121 Z2096 121),Z2860⟩,⟨⟨Z577,Z3967,Z577,Z577⟩,Z1320,(R u101 Z2316 101),Z3318⟩,⟨⟨(R u71 Z739 71),Z4058,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1580 96),(R u57 Z2503 57),Z3551⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3780,(R u7 Z315 7),(R u7 Z315 7)⟩,Z961,(R u37 Z1908 37),Z2753⟩,⟨⟨Z469,Z3908,Z469,Z469⟩,(R u71 Z1169 71),Z2158,(R u128 Z2899 128)⟩,⟨⟨(R Z621 u5 5),Z4004,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1378,(R u62 Z2349 62),Z3341⟩,⟨⟨(R Z779 u32 32),Z4090,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u128 (R u96 Z1641 96) 128),(R Z2566 u58 58),Z3591⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3823,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1025,(R u37 (R u7 Z1962 7) 37),Z2776⟩,⟨⟨Z503,Z3928,Z503,Z503⟩,(R u84 Z1220 84),(R Z2217 u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z654,(R Z4022 u100 100),Z654,Z654⟩,(R (R Z1469 u30 30) u61 61),Z2388,Z3430⟩,⟨⟨Z811,(R Z4109 u100 100),Z811,Z811⟩,Z1712,Z2597,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445857 ok2445857)
