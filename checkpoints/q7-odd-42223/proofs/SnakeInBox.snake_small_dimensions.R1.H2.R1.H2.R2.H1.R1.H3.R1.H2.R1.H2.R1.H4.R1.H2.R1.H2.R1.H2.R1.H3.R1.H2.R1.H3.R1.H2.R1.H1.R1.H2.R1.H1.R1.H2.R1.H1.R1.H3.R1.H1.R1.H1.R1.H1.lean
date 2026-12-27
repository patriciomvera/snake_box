import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2462832 : Store4 := (node (node (node (node (node (lf 155653) (lf 8486322024707295297670) (lf 12396576851988690042896) (lf 3285391)) (node (lf 1216014783430770704) (lf 12953460911) (lf 1843297) (lf 3162479)) (node (lf 396334361072533512) (lf 16778772634) (lf 128108608659657) (lf 11274838056)) (node (lf 106113677861009) (lf 1630279) (lf 1007699) (lf 1597519))) (node (node (lf 2483101701) (lf 8560081976655523119240) (lf 14698569875) (lf 3326229)) (node (lf 5436219409) (lf 1482805) (lf 6913024035) (lf 1105987)) (node (lf 120407060603027) (lf 140200686117023) (lf 16040943787) (lf 13423181896)) (node (lf 55528894275619) (lf 119311039013061) (lf 2056315) (lf 123158724870216))) (node (node (lf 40134925950981) (lf 792728653582860428) (lf 53332287348761) (lf 3326257)) (node (lf 115459056910483) (lf 34088551858198) (lf 1062977070778040516) (lf 105563317338136)) (node (lf 4228112407) (lf 35738289045536) (lf 16980484269) (lf 12080300084)) (node (lf 125905692598437) (lf 1679555) (lf 68727664902236) (lf 15301640278))) (node (node (lf 6198790635083801870468) (lf 11745452199) (lf 14967070931) (lf 3260747)) (node (lf 87421443301523) (lf 106115288719513) (lf 9076870068535266394278) (lf 12886179904)) (node (lf 35736342700049) (lf 1728707) (lf 16040960209) (lf 138550679928886)) (node (lf 56628540153895) (lf 14027432077) (lf 9408965512754617893054) (lf 56628540153895)))) (node (node (node (lf 1106053) (lf 26940786663433) (lf 15101206733) (lf 3211529)) (node (lf 1695889) (lf 106114751766673) (lf 436900846807679008) (lf 3309935)) (node (lf 119309428072601) (lf 1564735) (lf 128108608430249) (lf 13892911144)) (node (lf 8265006124671624741008) (lf 12027736550504854511682) (lf 679987) (lf 15033172035))) (node (node (lf 4630814725) (lf 11745468587) (lf 14497235140) (lf 3195163)) (node (lf 14026940553) (lf 32988906012692) (lf 15772475619) (lf 1695879)) (node (lf 981871590655615122) (lf 17114325167) (lf 68726792478821) (lf 15033794656)) (node (lf 55528894275589) (lf 8560262138234951729288) (lf 16980599019) (lf 704591))) (node (node (lf 40134926082057) (lf 1062944631225090188) (lf 6510288969) (lf 3350935)) (node (lf 1243022085866012676) (lf 105015777091735) (lf 1062977070777794724) (lf 10201194520)) (node (lf 10805829783) (lf 869299194036617376) (lf 130307497500845) (lf 138550545711156)) (node (lf 99517413499013) (lf 1925327) (lf 140754468946156) (lf 125359358771296))) (node (node (lf 112710479126669) (lf 16040452263) (lf 68725987057741) (lf 3244369)) (node (lf 711652314142883974) (lf 101716973658265) (lf 9076870067985174806694) (lf 1278031)) (node (lf 88521357631641) (lf 55530236715013) (lf 17248919785) (lf 109964048269376)) (node (lf 10847144907794660253730) (lf 1695823) (lf 17249067201) (lf 10847144907794660253730)))) (node (node (node (lf 1204359) (lf 468400752277372936) (lf 15101206673) (lf 3244303)) (node (lf 1695919) (lf 12953460905) (lf 1153045214564843680) (lf 3219847)) (node (lf 972878685320454294) (lf 1432179319744348190) (lf 15638012073) (lf 126455112319016)) (node (lf 11208532131) (lf 40136939708425) (lf 2023635) (lf 15436636262))) (node (node (lf 13221798021) (lf 11745452195) (lf 52232641372183) (lf 3211559)) (node (lf 1204243) (lf 1507509) (lf 59930162520101) (lf 15436144742)) (node (lf 10738704538) (lf 9371810785588483047582) (lf 15906726061) (lf 2080940)) (node (lf 95119098552483) (lf 630851) (lf 17114816731) (lf 15301640271))) (node (node (lf 92918464454789) (lf 4228259887) (lf 15101272265) (lf 3211591)) (node (lf 30238650343447) (lf 1107989974287310998) (lf 61029808136231) (lf 125354526933016)) (node (lf 12819095707) (lf 1153027619828400288) (lf 1648378493627121710) (lf 13087719478)) (node (lf 8412526040113757855906) (lf 1679437) (lf 17181941996) (lf 126459138850916))) (node (node (lf 112711552835717) (lf 35737416572945) (lf 53332690001951) (lf 3277149)) (node (lf 18143619768341) (lf 833265998702641304) (lf 57731273498665) (lf 15302099044)) (node (lf 123705863954585) (lf 125907840344261) (lf 17248690353) (lf 123158187999296)) (node (lf 127004935774371) (lf 909391) (lf 17248821441) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 101716168335497) (lf 5839151123) (lf 3178773)) (node (lf 3288473609) (lf 3557187619) (lf 6913040483) (lf 1409159)) (node (lf 87421711769747) (lf 17114341567) (lf 7315742819) (lf 12215222326)) (node (lf 1017906985415508131) (lf 3837319124235667931144) (lf 137455464104146) (lf 2080963))) (node (node (lf 1368199) (lf 130304007577771) (lf 423386749323493398) (lf 3178801)) (node (lf 3422740499) (lf 1499191) (lf 486445941139210276) (lf 92369177608216)) (node (lf 1302559) (lf 35738356162593) (lf 16980484325) (lf 13087703092)) (node (lf 125905692565667) (lf 876611) (lf 2072701) (lf 16913129596))) (node (node (lf 92919001391241) (lf 7449600047) (lf 123159866572952) (lf 3342663)) (node (lf 47832447049751) (lf 106115288719541) (lf 495453140528185382) (lf 11275567144)) (node (lf 1318945) (lf 680003) (lf 16040911023) (lf 12214517814)) (node (lf 1368103) (lf 6241755205) (lf 9445881521099734106302) (lf 17047535718))) (node (node (lf 253969) (lf 106114751783085) (lf 123710025195679) (lf 3318163)) (node (lf 48930482233365) (lf 16845889691) (lf 7047258185) (lf 11544100904)) (node (lf 123705863938201) (lf 15369609413) (lf 1153052362329948336) (lf 17047224384)) (node (lf 127005875298467) (lf 1958095) (lf 3195139) (lf 127005875298467))))) (node (node (node (node (lf 286739) (lf 1384489) (lf 12396644407632502292496) (lf 3326211)) (node (lf 1187975) (lf 106114751766697) (lf 53332690051105) (lf 3211631)) (node (lf 119307817394327) (lf 16778608794) (lf 128108608659625) (lf 13087604776)) (node (lf 123705863905425) (lf 56630687899719) (lf 1007667) (lf 1695939))) (node (node (lf 4630585349) (lf 8560118005452542083208) (lf 14564352197) (lf 3227927)) (node (lf 10805715085) (lf 29140480991253) (lf 15504023779) (lf 1597575)) (node (lf 14698127515) (lf 12819292335) (lf 15772442795) (lf 1409103)) (node (lf 29139809902597) (lf 128107668906181) (lf 8389615723) (lf 125357748158536))) (node (node (lf 22541666230281) (lf 1062946280693907620) (lf 5973401673) (lf 3211583)) (node (lf 29138736029715) (lf 30239925518358) (lf 1062977070778040484) (lf 10201096216)) (node (lf 6375596055) (lf 35738154827808) (lf 15906480301) (lf 123157382692916)) (node (lf 99517145063557) (lf 1794253) (lf 68727664902204) (lf 15435874390))) (node (node (lf 7379382255801213173892) (lf 12819226795) (lf 14967070875) (lf 3293515)) (node (lf 100615582834835) (lf 101717107875993) (lf 8781695141208057757862) (lf 1278019)) (node (lf 53328528744465) (lf 1859779) (lf 17248936169) (lf 17047142454)) (node (lf 56628540137507) (lf 15906480325) (lf 17249067261) (lf 56628540137507)))) (node (node (node (lf 1204357) (lf 26940786647049) (lf 14027432081) (lf 3227913)) (node (lf 1302663) (lf 12953460909) (lf 436899747296051232) (lf 3342703)) (node (lf 119309428007049) (lf 35738356211759) (lf 15638241481) (lf 11274993704)) (node (lf 1335331) (lf 927851487757353094) (lf 67076786634802) (lf 15033983072))) (node (node (lf 11074084997) (lf 129204361732267) (lf 1720516) (lf 3178789)) (node (lf 11879587985) (lf 29140413874196) (lf 15504007331) (lf 1106006)) (node (lf 88521223397517) (lf 17114325151) (lf 68726792429645) (lf 15302230116)) (node (lf 10773132748219717271556) (lf 8560262142083443769480) (lf 16980599003) (lf 1695830))) (node (node (lf 9740205143287027277828) (lf 1062946280693858444) (lf 53332287234073) (lf 3178821)) (node (lf 1237015) (lf 101717107859607) (lf 1892455) (lf 13892780056)) (node (lf 12819112095) (lf 1153027620231119024) (lf 139104127393965) (lf 17047126068)) (node (lf 125906229502117) (lf 1794243) (lf 140754468946156) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 16040583343) (lf 1567305453124927564) (lf 3293521)) (node (lf 819742003801809030) (lf 106115288604825) (lf 1908841) (lf 1695900)) (node (lf 106113677910173) (lf 11953832472922519257092) (lf 15906709713) (lf 12885549120)) (node (lf 10847144912193109418018) (lf 663631) (lf 141304358772929) (lf 10847144912193109418018)))) (node (node (node (lf 1335431) (lf 468400752277356552) (lf 8265082710607389065360) (lf 3260687)) (node (lf 927837191354318982) (lf 11879653521) (lf 9445746397715736690848) (lf 10201653272)) (node (lf 972878684850667656) (lf 12953575607) (lf 1049465172316979368) (lf 138549740404776)) (node (lf 11476967587) (lf 44535120453641) (lf 2056419) (lf 16912449603))) (node (node (lf 882795696314450053) (lf 15771984035) (lf 423386749323591750) (lf 3227943)) (node (lf 1543675923) (lf 12349513892) (lf 486445941139456068) (lf 16912539772)) (node (lf 87971467575436) (lf 1581121) (lf 139104127639781) (lf 100067638165556)) (node (lf 99517145063587) (lf 745549) (lf 2089211) (lf 15302516836))) (node (node (lf 92919001325701) (lf 7449485359) (lf 15101272217) (lf 3227975)) (node (lf 47830836387863) (lf 1107986675685179542) (lf 495453140528414790) (lf 126454038577176)) (node (lf 14966579355) (lf 1597507) (lf 16040943847) (lf 109963377180726)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 140204310388959) (lf 138553766936676))) (node (node (lf 112711552966797) (lf 1369121227842846736) (lf 12913153249393756454942) (lf 3211615)) (node (lf 13745439023113) (lf 864792845495894168) (lf 7047274569) (lf 15436316774)) (node (lf 123708011454623) (lf 15369576645) (lf 1153052362330144976) (lf 125357211287616)) (node (lf 100617059377319) (lf 1712335) (lf 1157564759124213952) (lf 100617059377319)))) (node (node (node (lf 873787397950718084) (lf 128105521160359) (lf 12470404365078690807826) (lf 3195157)) (node (lf 5435957257) (lf 3557187603) (lf 7181475939) (lf 12080701492)) (node (lf 10671595675) (lf 106115691372719) (lf 7449960547) (lf 12886310976)) (node (lf 1351717) (lf 3837319128084159971336) (lf 17114783975) (lf 13422420040))) (node (node (lf 1630343) (lf 95119232770189) (lf 1777753) (lf 3211569)) (node (lf 3025491222364862709779) (lf 34638307680295) (lf 125909316706469) (lf 11543969816)) (node (lf 2214846487) (lf 35738221944865) (lf 15906676941) (lf 109963242962996)) (node (lf 125906229436579) (lf 876635) (lf 68727732019293) (lf 2080847))) (node (node (lf 110511187435657) (lf 11879702699) (lf 1794139) (lf 3162443)) (node (lf 10256632915856673923090) (lf 101717107974313) (lf 495452590436827174) (lf 1409180)) (node (lf 35736342749209) (lf 811075) (lf 17114718383) (lf 123157516910646)) (node (lf 30239321546787) (lf 7315497029) (lf 9445881521099733975230) (lf 17047715964))) (node (node (lf 647185) (lf 11879702701) (lf 140202833862815) (lf 3342687)) (node (lf 396334361072549908) (lf 16845725851) (lf 7047258153) (lf 98967321215016)) (node (lf 106113677893777) (lf 13758931077) (lf 1153052362061512880) (lf 13422362691)) (node (lf 127005875364007) (lf 1712209) (lf 3227907) (lf 127005875364007))))) (node (node (node (node (lf 548899) (lf 26940786663461) (lf 14027432137) (lf 3350935)) (node (lf 1302673) (lf 97318390276241) (lf 436900847076180048) (lf 3244399)) (node (lf 119307280507017) (lf 137451705548954) (lf 15638257865) (lf 109962437656616)) (node (lf 123708011454617) (lf 12027664488512367419458) (lf 811091) (lf 704579))) (node (node (lf 2483200005) (lf 8560118009301034123400) (lf 14497235140) (lf 3277079)) (node (lf 14026940557) (lf 33538661720085) (lf 15772459235) (lf 13422878792)) (node (lf 10671579283) (lf 12819292319) (lf 9224444023324234498218) (lf 1695916)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 8389615707) (lf 138551887888456))) (node (node (lf 40133852274697) (lf 8707655931444491223180) (lf 48934106505241) (lf 3244351)) (node (lf 29138736029701) (lf 34088551759894) (lf 1044961022799544484) (lf 13087473688)) (node (lf 6375858207) (lf 141300197744825) (lf 139104127590605) (lf 125356405981236)) (node (lf 125906229469349) (lf 1925325) (lf 68727664771132) (lf 16912449622))) (node (node (lf 95117487743109) (lf 16040452267) (lf 1126021967331868826) (lf 3342667)) (node (lf 100615985504407) (lf 106115288703145) (lf 9076843046387410583718) (lf 1597596)) (node (lf 53330676293657) (lf 1613893) (lf 16040927409) (lf 12885450816)) (node (lf 56628540203047) (lf 13758931085) (lf 141304359002337) (lf 56628540203047)))) (node (node (node (lf 1335429) (lf 468400752277372964) (lf 15101206729) (lf 3162383)) (node (lf 1433735) (lf 11879686289) (lf 1153045214564909264) (lf 3252619)) (node (lf 828750302635278472) (lf 35738356211743) (lf 15638241449) (lf 123156577386536)) (node (lf 2617548835) (lf 1035941177349128326) (lf 2056439) (lf 15301640259))) (node (node (lf 11074117765) (lf 11611234467) (lf 1769668) (lf 3195173)) (node (lf 14027202705) (lf 32988905898004) (lf 15772442787) (lf 15033491552)) (node (lf 87971467575436) (lf 140200551833775) (lf 1639370194860933196) (lf 15436447846)) (node (lf 10773348921001831055364) (lf 8560262142083443753096) (lf 2072827) (lf 15033172047))) (node (node (lf 9740205152083120300036) (lf 1433647) (lf 6510288921) (lf 3227973)) (node (lf 30238247673875) (lf 855785096552431766) (lf 57731273252903) (lf 10201251864)) (node (lf 14966595743) (lf 1153027620231119008) (lf 9298226494919463764140) (lf 105565330604086)) (node (lf 125905692565637) (lf 1925339) (lf 17181942010) (lf 138553498501216))) (node (node (lf 95118293049477) (lf 1450033) (lf 1826911) (lf 3227987)) (node (lf 819742003734659206) (lf 864792845495992488) (lf 7047274597) (lf 1278038)) (node (lf 123705863954589) (lf 11953940561512599404548) (lf 17248886993) (lf 13893107776)) (node (lf 96218610196643) (lf 647239) (lf 17249050849) (lf 96218610196643)))) (node (node (node (lf 1335443) (lf 128104447402149) (lf 1728595) (lf 3293455)) (node (lf 1187857) (lf 12953460881) (lf 1153045214162190496) (lf 1278087)) (node (lf 972878685320454280) (lf 12953575599) (lf 1925227) (lf 17047027752)) (node (lf 15235063971) (lf 3837319128084159971396) (lf 2056403) (lf 16913031292))) (node (node (lf 1122439) (lf 1053937981860438178) (lf 423386749323591702) (lf 3309863)) (node (lf 3422724115) (lf 1482916) (lf 486445941139456036) (lf 2080903)) (node (lf 10537353356) (lf 35738356260913) (lf 130307900350637) (lf 105565196386356)) (node (lf 125905424130211) (lf 745551) (lf 2056427) (lf 15436734566))) (node (node (lf 110511187370117) (lf 4228243495) (lf 14564270233) (lf 3260743)) (node (lf 47832447000599) (lf 9076653869361651826838) (lf 495453140528414758) (lf 138548666662936)) (node (lf 12819095703) (lf 565315) (lf 17114718443) (lf 12214460470)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 140204310388927) (lf 17047519332))) (node (node (lf 918820095555379332) (lf 1369129474381430800) (lf 12913148743045081579550) (lf 3244383)) (node (lf 48930482233367) (lf 864792845361676440) (lf 7047274537) (lf 16912711804)) (node (lf 88521223381137) (lf 13490495621) (lf 1153052362330144944) (lf 126456722931776)) (node (lf 127005338443943) (lf 1695943) (lf 3162371) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 6789194545579406164104) (lf 1794259) (lf 3227925)) (node (lf 3288604689) (lf 3691405347) (lf 6778806307) (lf 12214919222)) (node (lf 120407194837147) (lf 140200686117047) (lf 8255299691) (lf 1409091)) (node (lf 29139809902627) (lf 3837319128084159954952) (lf 17114783927) (lf 13893173320))) (node (node (lf 1122313) (lf 130303739125925) (lf 53332287348809) (lf 3244337)) (node (lf 10403111059) (lf 34638307581975) (lf 128108474179749) (lf 98966247473176)) (node (lf 4228128799) (lf 35738289143856) (lf 15906676909) (lf 12080242740)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 68727732019261) (lf 2080975))) (node (node (lf 110512261177481) (lf 11879702695) (lf 6376104027) (lf 3195211)) (node (lf 10256777031044749778962) (lf 101717107974297) (lf 131407143526567) (lf 12080873524)) (node (lf 53328528793625) (lf 1614019) (lf 140203773485287) (lf 125356540198966)) (node (lf 30239724216359) (lf 7315628109) (lf 9445881521099197104318) (lf 30239724216359))) (node (node (lf 647199) (lf 106114751783081) (lf 140202699612319) (lf 3178861)) (node (lf 396330512580509704) (lf 12752076954) (lf 7047028777) (lf 100066832859176)) (node (lf 123705863938193) (lf 15369543813) (lf 1153051262549885104) (lf 13423370312)) (node (lf 6715398561535624495238) (lf 53331750395977) (lf 3252619) (lf 6715398561535624495238))))) (node (node (node (node (lf 1161964990027153412) (lf 22542605918217) (lf 114912724066449) (lf 3178761)) (node (lf 1433745) (lf 11879686313) (lf 436900847076180000) (lf 3285391)) (node (lf 119309428007063) (lf 68723839311925) (lf 15638257833) (lf 11274936360)) (node (lf 123708011454609) (lf 12027736546106405347394) (lf 811059) (lf 1597526))) (node (node (lf 4630683653) (lf 8560118009301034107016) (lf 1769682) (lf 3326231)) (node (lf 11879456905) (lf 32988906012708) (lf 15369789603) (lf 1105999)) (node (lf 14698111123) (lf 17114325175) (lf 1941613) (lf 1409110)) (node (lf 55528088969221) (lf 8560226109437932765320) (lf 17114833147) (lf 17047289928))) (node (node (lf 40134926016521) (lf 1062946280693907596) (lf 5973401625) (lf 3277119)) (node (lf 1243006692703223812) (lf 105015777091751) (lf 1062975421309026468) (lf 109961363914776)) (node (lf 10805829787) (lf 141300197630113) (lf 139104127590573) (lf 126455917625396)) (node (lf 125905424130181) (lf 1794255) (lf 68726725247036) (lf 2080854))) (node (node (lf 95118293082253) (lf 12819226791) (lf 68725987057755) (lf 3178833)) (node (lf 100615985488019) (lf 106115288703129) (lf 9076870068535266164902) (lf 13423050824)) (node (lf 53330676293649) (lf 55530505183301) (lf 17248936145) (lf 13087801408)) (node (lf 10846928735012546469922) (lf 1062963875027648652) (lf 17249067233) (lf 10846928735012546469922)))) (node (node (node (lf 1597573) (lf 468396903785332744) (lf 14027399313) (lf 3211535)) (node (lf 1695903) (lf 106114751733905) (lf 1013431976446263456) (lf 3187075)) (node (lf 972865490711134344) (lf 1432179870104141854) (lf 128108474212521) (lf 125355600674856)) (node (lf 6644080675) (lf 1646665) (lf 2023651) (lf 15302418532))) (node (node (lf 13221601413) (lf 15772000427) (lf 52232641470535) (lf 3309861)) (node (lf 7674638256168252833928) (lf 12349513892) (lf 1876069) (lf 15301927012)) (node (lf 87971467575436) (lf 140200551833759) (lf 15906726117) (lf 16912842876)) (node (lf 10773348927598900822020) (lf 647245) (lf 17114816747) (lf 15034081376))) (node (node (lf 84122371432581) (lf 3288719399) (lf 5973286937) (lf 3342661)) (node (lf 47830433718291) (lf 1107989974287311014) (lf 56631493189671) (lf 123155503644696)) (node (lf 10671579287) (lf 1153027620231053472) (lf 1957999) (lf 12214362166)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 16980590828) (lf 17047486560))) (node (node (lf 112710479093893) (lf 35737416622121) (lf 53332690034775) (lf 3244381)) (node (lf 1253401) (lf 864792845495992472) (lf 57731273498697) (lf 15033663584)) (node (lf 106113677910169) (lf 13758963909) (lf 15638077617) (lf 12885606464)) (node (lf 100616656707747) (lf 778319) (lf 17249050817) (lf 100616656707747)))) (node (node (node (lf 1597587) (lf 101716705222823) (lf 6107619411) (lf 3326223)) (node (lf 2214731785) (lf 3691421747) (lf 1859683) (lf 11275395112)) (node (lf 155037179559963) (lf 12953575583) (lf 7449976939) (lf 12081004596)) (node (lf 11476983971) (lf 3246987285079943315464) (lf 1859795) (lf 2080835))) (node (node (lf 1237127) (lf 97318390292645) (lf 396364601467912214) (lf 3326247)) (node (lf 5570207763) (lf 12349513892) (lf 468429893160960036) (lf 10470227992)) (node (lf 10738704524) (lf 35738356260897) (lf 139104127639725) (lf 12080144436)) (node (lf 99517413499043) (lf 876623) (lf 2056411) (lf 16912449615))) (node (node (lf 110512261111941) (lf 7449468967) (lf 123709622395033) (lf 3293511)) (node (lf 47832446984211) (lf 1107989974220062870) (lf 468430992672604198) (lf 17046896664)) (node (lf 14966841503) (lf 581699) (lf 17114718439) (lf 13893025846)) (node (lf 8412526040113757855876) (lf 7315529805) (lf 9445881521099734106334) (lf 138553901154406))) (node (node (lf 918828891648401540) (lf 97318524526761) (lf 140202833862875) (lf 3277151)) (node (lf 18143619751945) (lf 12819194011) (lf 57731273269289) (lf 2080924)) (node (lf 106113677893785) (lf 125907571875973) (lf 1071986469257216176) (lf 138551351017536)) (node (lf 127005875314855) (lf 1827023) (lf 3187075) (lf 127005875314855)))) (node (node (node (lf 1409359877) (lf 8560118009301034123428) (lf 1728659) (lf 3277077)) (node (lf 5436088337) (lf 3691405331) (lf 7181492323) (lf 12886007872)) (node (lf 10537361555) (lf 140200686117039) (lf 15906726059) (lf 1597612)) (node (lf 55528088969251) (lf 119310502125765) (lf 16577781943) (lf 13422477384))) (node (node (lf 22541666164741) (lf 130303739076749) (lf 6510288983) (lf 3309873)) (node (lf 14161240211) (lf 34088551858214) (lf 130307497435301) (lf 100065759117336)) (node (lf 6375612447) (lf 35738289143840) (lf 16980484301) (lf 13893009460)) (node (lf 95119098552453) (lf 1695949) (lf 68726792364093) (lf 15033172054))) (node (node (lf 110512261243017) (lf 12819243183) (lf 6241869907) (lf 3244363)) (node (lf 10256777044239291965458) (lf 106115288719529) (lf 9076870068535266394310) (lf 12215091254)) (node (lf 53330676293663) (lf 1630403) (lf 9372022478413690945710) (lf 126456051843126)) (node (lf 56628003282983) (lf 15906513101) (lf 9445881518900173848766) (lf 56628003282983))) (node (node (lf 647215) (lf 11879702697) (lf 1008928926708908190) (lf 3244397)) (node (lf 396334361072549896) (lf 16778772650) (lf 15638257893) (lf 105564391079976)) (node (lf 123708011454621) (lf 8412634141899923931268) (lf 1007715) (lf 1695811)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 3260675) (lf 8486285992611741450374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b323eec3730849 0x1e823efc43f089a 0x1e7a3f0c7bf0886 0x1f863f0843f0892) (w 0xc3421a85890581 0x10da06cc0d908e2 0xafa3f1c0d50882 0x78426a87e58b0e)) (q (w 0x141c0fb82248fcf 0x5f40b680928fd3 0x183434786388fd7 0x24a3f6c08104e6) (w 0x181430147ef8656 0xa4c2bd4603800e 0x9b419e47f18822 0x17ec346865e8fe7))) (q (q (w 0xaa23fac007077a 0x17f42fd47f7852e 0x1a4430745fb800e 0x17f600380810bf2) (w 0x1fe6005801503a5 0x12423fdc0670495 0x59419f47fd8822 0x20060d282a68fff)) (q (w 0x200e14980590449 0x201629e81cb0985 0xafa403c19b054d 0xa2c1a7480983c2) (w 0x20360cb82009017 0x181604086050c2d 0x2a411046178cb2 0x13542c382c2901f)))) (q (q (q (w 0x183434786069023 0x109a409c081009a 0x111c3cf4815883e 0x92c052857c902f) (w 0x135240cc53d051a 0x108c262481b83c2 0xd94214481d8b2e 0xb4c0aa80e8903f)) (q (w 0x1a4432e4821859e 0x208e04083bd0c1e 0x1f22412c4550225 0x302413c773030a) (w 0x165c2124829883e 0x70428782209057 0xa1c148871a905b 0x14441438220905f))) (q (q (w 0x18a634886289063 0x172a419c41d084d 0x6cc15748358a82 0x9f613e8092906f) (w 0x97c41cc14b0125 0x20f60f782cc9077 0xaaa18bc3170125 0xd7c1d4483f852e)) (q (w 0x12da420c01b06ba 0x1312421c49909da 0x1634180484586e6 0x16cc182484785a2) (w 0x19563438654860b 0x130a424c5570bb1 0x6dc15a484b8a8e 0x213e25184c0909b))))) (q (q (q (q (w 0x24a428c1b50445 0xc1c397485384c6 0x215e0f9809290ab 0x89a42cc31305a1) (w 0x24a42dc2250322 0x109a190c31f0642 0x1154087485d8b2e 0x7cc19182cc90bf)) (q (w 0x218e19382d090c3 0x214a432c2770125 0x52e18083030296 0xc5418b4853828e) (w 0x46c1928846862f 0x219e0bc810e908f 0xd0a434c22d0605 0xca43f7486b8132))) (q (q (w 0x21b619182fe8fdf 0xad232ec65d0779 0x47c414486f837a 0x21ce29e84c890e3) (w 0x21de1b988758382 0x21b243cc3730981 0xc94180486d8452 0x21b4049887b8236)) (q (w 0x21fe2c185c490fb 0x22062ad827f0af5 0x220e1cc809b0729 0x146e28b851b0965) (w 0x81e103818d03cd 0xef2442c4990969 0x24a2fbc5f70cb6 0x2122443c2950502)))) (q (q (q (w 0x164c2ec48498b4e 0x7dc270488989be 0xdd41d4488b8aae 0x1294260488d80aa) (w 0x9fc049488f8a5e 0x224e18c85d89123 0x13122e4c5390b91 0x131244ac1c706fa)) (q (w 0x225e25183730a02 0x31c2fa868f0c31 0x1a1c3234619800e 0x20418888998c26) (w 0x74400681d69137 0x78427b820e801b 0x13c40f0820c83a3 0x22762bf85c283af))) (q (q (w 0x1cc125489f896a 0xef430086609143 0x131a330c6710c03 0x14442be48a386f2) (w 0x229e28184c2914b 0x832454c0490201 0x197c1de48ab83b2 0x22b627f84c28cbf)) (q (w 0x1302457c1cb0569 0xb3a458c3710a16 0x165421548b383ee 0x22de24c84d2916b) (w 0x24a307c60f0101 0x135a45cc28904f2 0x35416048bb8706 0x22fe0d2883e917b)))))) (q (q (q (q (q (w 0x230606880cd0bf9 0x230e24f84a10fe9 0x20e2462c58d059d 0x20e616982d104ce) (w 0x10b2463c3ff0735 0x164421248c988a2 0x233614b82c29197 0x1de2332c6650779)) (q (w 0xb9415b48cf860e 0x234e22c842c91a3 0x23562cd84ab0b31 0x235e2cd855709bd) (w 0x892305c68d0c15 0xc2415f48d980be 0x1936346864c91b7 0x237634785f5000d))) (q (q (w 0x237e0338175026d 0x238620b846f0865 0x4c2471c87f0551 0x8b40cc48e5823e) (w 0x6c4116824091cf 0x1486290823491d3 0x23ae25184a50abd 0xd3a476c4a311ad)) (q (w 0xfcc2bd48ef8632 0x129426148f187f2 0x23d628688f38a5e 0x17762ef858d0bb9) (w 0xcb6196832f0125 0xa9a13ec28f04f9 0xc642ee428f852e 0xc2406582d48bbf)))) (q (q (q (w 0x23de065843485ab 0x23e617083130699 0xb4416780e510ad 0x23ee18482fe90af) (w 0xd3a47ec2971001 0x155c2bd48ff82b2 0x1ad418b49018a0a 0x241614b82be9207)) (q (w 0x1caa483c2971011 0x155c4444909834a 0x242e15e84369113 0x202309c6870c25) (w 0x18b244cc30f1132 0x15742ec462d8d22 0x17a42ab8574921b 0x128c27f84c0921f))) (q (q (w 0x221c08d83009223 0x23be47785b30632 0xbfa489c5550bb1 0x149248ac5b5045e) (w 0xb3248bc5970b2a 0xb5a48cc0370072 0xdc01c86b50b3a 0x247607288469237)) (q (w 0xbfa48fc3c50469 0x9ec04949218b6a 0x249608d8923851a 0x249e25a85870555) (w 0x196c347867d0a59 0x1a3c315465b877a 0x17d600381ad0bea 0x12d233ec067026d))))) (q (q (q (q (w 0x150c12349298b0e 0x24b625381989257 0x135241dc0ab1075 0x784107492f8a9e) (w 0x24ce028821c9263 0x1a49ac5f1069d 0x163c26345f98bf2 0x24e606a82c2926f)) (q (w 0xa6c14c81a30bf5 0x24f62d985e09277 0x184c040493f8b3a 0x250624c84d48c27) (w 0x157a290c2650a41 0xd7c1c5455f87f2 0xe361af838c8717 0xdfa23fc3f708fd))) (q (q (w 0xe4100437f86ba 0x7f601c81fc8403 0x20320ffc03903fd 0xdc075480d84c2) (w 0x3b601b80ec81d7 0x104a074c03701d1 0xd4031441387e6 0x18601a806080c7)) (q (w 0x23aa49fc327127d 0xfac20148eb87f2 0xdae1aa836a8807 0x11ca1b6c35506d9) (w 0xfbc23a447387de 0x10061f5840088eb 0x106a2a8c3f10aa1 0x13b4442441b86b2)))) (q (q (q (w 0x223622a888c910b 0x230a429c08f10a5 0xb8c42b48c386b6 0x1e2ff800690af) (w 0x2022ffc6110101 0x1854040460d8c1a 0xef633183bc8103 0x1a0220dc66d0835)) (q (w 0x1a3c30646118d1e 0x1856348861a8c1b 0x19722fcc6910bf1 0x1a34329461b8d22) (w 0x1876346861c8ca7 0x18ca311c68d0c45 0x1a3420d46338d1a 0x1e34380068837))) (q (q (w 0x19aa32bc6790cad 0x19e4040465d8cf2 0xef633c83bc8103 0x189a310c6490c41) (w 0x192431b46278c92 0x190632486408c6f 0x6a1b1c3630035 0xf0400d435d86ba)) (q (w 0xd861b0801a8783 0x6a1a9c3530035 0xf2c00d435f86be 0x19263c0801a8797) (w 0x6a331c7830035 0x1c7c00d466b8efa 0x19e6381801a8cdb 0x6a340c7990035))))))) (q (q (q (q (q (q (w 0x1b9400d46878f1e 0x1a3e3c8801a8d1b 0x6a348c7870035 0x1d9c00d46e58e72) (w 0x1c7e3a8801a8e07 0x6a362c6c50035 0x1e2c00d47398f2a 0x5e00b83ce8037)) (q (w 0xf3a007c00f079d 0x1a8c1e740198032 0xe161ab8384879f 0xe221c3c357070d) (w 0xfb41c2438986ae 0xe1e1f68386870b 0x198a1c4c3ed0711 0xfd41c546638d52))) (q (q (w 0xe361fa838c8717 0xd4a351c0391019 0xec1af43538d42 0x1926353864886bf) (w 0x19aa1e7c6a9079d 0x1a64336466b8d4a 0x19e634b86788cdb 0x1a1a340c6b50d01)) (q (w 0x1a5434646878d5e 0x1a3e358868e8d1b 0x1b92348c6ab0d21 0x1a7c38146958d36) (w 0x1c0e34e871e8dcb 0x1ce2362c6930d89 0x1ab400d471f8d66 0x1ce604588528037)))) (q (q (q (w 0x1b923a8c5e911dd 0x1db4116822f002e 0x1d9e3b6822f001e 0x14f400c800f03a9) (w 0x1df612382410a62 0x18ac32f852b0359 0x1d20d6c8dd0bf6 0x198c0494781805e)) (q (w 0x10aa3c1c229045a 0x49c1e5478786ba 0x138c2c784e68797 0x1e2e14b82c089c7) (w 0x1e3e36c81a50de1 0xbf23c8c0ed0219 0x1e5618b80930236 0x107c07081250181))) (q (q (w 0x9e4144879481c3 0x1e6602880ae8f2b 0xc9c406c5b305fd 0x46c19282fc90a7) (w 0xf8e1f1842a91df 0x91c4a1c3e50855 0xa6c2fd494587c6 0xc9c18249478532)) (q (w 0x25262528598860b 0x252e22684490d8d 0x252c367844f0f41 0x110c22786cc9297) (w 0x1b3440b86c68d9b 0x1b5c22787a68d9b 0x253621f87aa902f 0x253e3e7843f0f8d))))) (q (q (q (q (w 0x1b3a4a8c5b708c9 0x1f7e3ef87bf088e 0x254e36284470d21 0x1b2a4a6c94d0f5d) (w 0x5a4aac7af089a 0xa2c49a4957922a 0x8b44908018926b 0xbfc11681fe92b3)) (q (w 0xb34168858d0b3e 0xa0c175834892b7 0x22e4072895a92bb 0xb844ae834904f2) (w 0xa1410e42798626 0x394191809300b2 0x6642c782d3059e 0x257611681b103de))) (q (q (w 0x257e1a986490bf9 0x32c08782190221 0x109a10cc1d90586 0x19c12049618b2a) (w 0x1f2427d870c92c7 0x166c2ae84de92cb 0xfb430b838892cf 0x25a606a876e8c2f)) (q (w 0x25ae00c80170d19 0x25b600b80190cd9 0x6400b800f0dc9 0x5c007869492df) (w 0x3c4b649718032 0x25ce392853f12db 0x4024bac03f041d 0x17424bbc04302c6)))) (q (q (q (w 0x6542cc45d18a82 0x13c424c84d692f3 0x99c0ff497b83c2 0x3c00b870292fb) (w 0x25c24bfc7570032 0x17dc33349718e7e 0x13c425a49818802 0x3c4b549838932)) (q (w 0x25be3b6896e92d7 0x14ce2d485330b9d 0xdc61b885010981 0x1222280c65d0c69) (w 0x5c33c465d8802 0x2616384800f0032 0x261e2f785e30ef1 0x26261f583ef0911))) (q (q (w 0x262e1b083630b31 0xac24c6c5e30f75 0x128426b498f85b2 0x264e024820e9323) (w 0x265639481cb0f91 0x265e10680210421 0x12d24ccc14101f5 0x5941a1499b833e)) (q (w 0x267e2d685cc933b 0x1caa4d0c5390de1 0x76426a49a38a72 0x269e1b284c6934b) (w 0x6400780170e3d 0xc7416749a98f72 0xf9a18ec59d05b2 0x56c19f49ab80e6)))))) (q (q (q (q (q (w 0x26be0368032935b 0x26c601f81a70425 0x17fa4d9c4a7098d 0x18ac0d749b582c2) (w 0x266e24e899a936f 0x11aa4dcc0490735 0x34407f46618cc2 0x5841a149bb82ba)) (q (w 0x1e5c41149bd84e2 0x270604e8100937f 0x13824e1c63f04e9 0x14142cf84ab03f2) (w 0x271e0368136938b 0x17ea4e4c2bd0421 0x175a24ec65f093a 0x26da4e5c5550b5e))) (q (q (w 0x161426b49b791ba 0x273e24d84b2939b 0x8324e8c1af041d 0x202a4e9c25704a6) (w 0xc2449a49d58612 0xade17982b6926b 0x20124ebc2890ff5 0xc242ee48058946)) (q (w 0x276e0e7866c93b3 0xd424eec26903f9 0x78410849df8516 0xdcc41584c493c3) (w 0xa7414f85f893c7 0x279e119819893cb 0x27a620b84190fe9 0xaba4f5c2dd05a5)))) (q (q (q (w 0xa4c44849ed837a 0x27be0cb82349123 0xaaa4f8c11f0601 0x9844f749f38352) (w 0x27d620283e693df 0x27de2fc86510709 0x27e613382690bb1 0x1c0a0862501b9)) (q (w 0xcfa4fdc2c3057e 0x10a24fec30d02be 0x12fc2e749ff88aa 0x71446844bf8856) (w 0x28060b2834091a3 0x260a501c38309a5 0x162421a4983834a 0x281606a8441117a))) (q (q (w 0x134a503c4a90b31 0xda44a34a098b0a 0x28361e1837e9417 0x1862507c19b0569) (w 0x15fc2e04a11804e 0x285605980da9427 0xb5619f82d501fd 0x24ee156893b0551)) (q (w 0x10b250bc3650855 0x69425c4a1986e6 0x26962a789a49437 0xa9a50eca130965) (w 0x30c15449299252 0x183c2ff85f9128e 0xa9c0628946943f 0x11bc4114a21855a))))) (q (q (q (q (w 0x59c1a14a2388e2 0x59c4114a2584e2 0xcf41a189fd0616 0xafc10282a6944f) (w 0x28ae233865e9453 0x28b62e285c307ba 0x28be23385a50b89 0x28a614b8a290679)) (q (w 0x3fa518c9e50585 0x162421b49c99392 0x12ac13381fc9467 0x155c44488d709ce) (w 0x28d64f2860e89cf 0xe0c21b85890585 0x17f251bc0d5088a 0x10e251cc1dd03b6))) (q (q (w 0x57407f4a3b8706 0xc2c18687ec947b 0x29060c682a6947f 0x10ca521c2870ae9) (w 0x4742324a458706 0x291e4e68432823b 0x292604d80970911 0x166c2eb81570bb1)) (q (w 0x13fc4764a4b8aae 0x293624b84c691db 0x128c29e81c10985 0x29460b58092949f) (w 0x1382529c2871141 0x87a52ac5530952 0x294252bc29105ca 0x14fc2e74a5182f6)))) (q (q (q (w 0x201627f88048a7f 0x9ca52cc1a10bf5 0x161c25b4a5b834a 0x161c4004a5d854e) (w 0x178c2cd884894bf 0x94c12784d49093 0x2840a285fe94c3 0x298e128848b090e)) (q (w 0x299608a81490225 0x882533c1450911 0x29ae2888a6983b2 0x192e46e864b06d5) (w 0x1272412c0e31049 0x14a42e1449d8936 0x30c1554a6d8b46 0xac2537c1a50536))) (q (q (w 0x99c0cc4a7185ce 0x16dc4d44a7384c6 0x112c0804a758b5a 0x1bac4b5444b8092) (w 0x87c05382228dd7 0x25ae22a842c814f 0x112a0a7c14f01d1 0x17c1134a7782ca)) (q (w 0xfe41fb85d694f3 0x23de23688f694f7 0x178253ec6670801 0x71c1134a7f8a42) (w 0x53e05e814e9503 0x10aa4e6c9cd086d 0x165c2154a83883e 0x89a543c895150b)))))))) (q (q (q (q (q (q (q (w 0xa140288a89837e 0xc160a783049517 0x2a3601b803905a5 0xd82543c37d150d) (w 0xacc547c1b30386 0x55c23f4a91883e 0x17620abc5d90bae 0x1b02549c5b3064e)) (q (w 0x2a5636a86bd060e 0x5561698155059d 0x2a5e1b383690fe9 0x28b254cc3ff0739) (w 0x126445d4a9b94da 0x47c09a48bb89de 0xffc0b3848a953b 0x12ac0f884e0953f))) (q (q (w 0x7cc19182ce9543 0xe2e01d838a9547 0x24ca410ca8d1041 0xc4c1674933837e) (w 0x2a9e2c784c2954b 0xf9a504ca09086d 0x2aa60328031047a 0x13be24c84ef0969)) (q (w 0x1a02555c591084d 0x2ab63de8019002e 0x2abe1b481a9096d 0x186251bc1e1146d) (w 0x8bc1814ab1803e 0x2ad60e182b29567 0x162c26a851d0aa1 0x10c01f8a348a3b)))) (q (q (q (w 0x2ade0cb81fe946b 0x2ab63de800f1559 0x4c4036811f0d01 0xec1c64ab9826e) (w 0x1e061f28780871b 0x25b253ac5b514e9 0x12a44b3496d8e4a 0x2aee2f785d092cf)) (q (w 0x24424d1c5411345 0x21439c49118a72 0x25ce2a089728e73 0xdc2458c53b1161) (w 0x128c45643718946 0x24ce1428932915b 0x294a444c59b1111 0x2a3441c4a538a86))) (q (q (w 0x2576171895c9073 0x27a24dfc7bb137d 0x166c27349e986b2 0x192e1aa864a89cf) (w 0x288a527c4ff149d 0xd5454b4a2387de 0x298e4c48a62952f 0x2af61fa83f909c5)) (q (w 0x2afe01c803b09c5 0x25724f3c4ad13cd 0x1154415495d8026 0x2b0e43c8ac186e6) (w 0x2542562c5970981 0x154c2924ac78246 0x4d2564c22f0a62 0x14c44d44acb8246))))) (q (q (q (q (w 0x78416149a98a86 0x6c44734acd852e 0x72438f48e78956 0x6742fd4acf836e) (w 0x11a42e34ad18346 0xc1c5104ad38a56 0x184c31280de9443 0x2b560d281ac81bf)) (q (w 0xc02490c51f1241 0x2b662db8ad78246 0xc0a56dc2290481 0x16bc4894add8b6a) (w 0x2b7e04086889227 0x2b860b1804301fd 0x1772571c06d0495 0x2b12572c5e90aaa))) (q (q (w 0x2b1621588d30a16 0xf7e2bd83df0ae9 0x203218ac31505f9 0x16dc4344ae78632) (w 0x28c03b48698246 0x231a574c131026a 0x152400c48c7808e 0x91c2a1877c95d7)) (q (w 0x152c29b80188efb 0x29cc0a8809295db 0x1cc00c84ad15ba 0x21a40d888e912c6) (w 0x14924b1c22d0026 0xcc4539826b047e 0x2b742da815110fa 0x6418b87ef095a)))) (q (q (q (w 0x4c434807300ce 0xa5c45e423f845a 0xcc6183833c84d7 0x228a256c53515d5) (w 0x1df2451c1b90a92 0x21a4491896392c6 0xc0c0a8823f0026 0x1d1a539c22d05fe)) (q (w 0x1d1439986fb03ae 0x12b41244aeb8662 0x20ec4b14aef8372 0x21a4116823f109a) (w 0xbe453949638026 0x213411f89630266 0x29ce0cd84b492c7 0x4c474828510c9))) (q (q (w 0x2194426877c90cb 0x1cc11682fd0236 0x23a6434896312b2 0x258c17e811b1246) (w 0x239a4b1c22d0026 0x8fc4ac41f183e2 0xbf211fc86900e6 0x20ec09648e7924a)) (q (w 0x91c491811b05fa 0x2496009822d047e 0x21a44928aed1351 0x1f440d28746924b) (w 0x21a4298801892b3 0x2bb4491824695db 0x8fc00c8add0236 0x2b760098869045a)))))) (q (q (q (q (q (w 0x1d32575c20315d5 0x2bac3b9877503ae 0x8fc577819b036e 0xc244928869045a) (w 0x150c124486984da 0x2b74116823f10d2 0x8b400988e911ce 0x239e491892a90d3)) (q (w 0x8b411f82fd0236 0x24aa474cadd0026 0xcc437d4aeb845a 0x1bfc2a18249036e) (w 0x21a4575826d0612 0x8fc116892515ba 0x46c099424991d2 0x2bac41d824910ca))) (q (q (w 0x2b74009823f11d2 0x4cc3ca892a8267 0x2b74009822d047e 0x4cc47788e68267) (w 0x4c116823f15ba 0x55455180928267 0x92615a873e847f 0x166c53d483b860e)) (q (w 0x15a4432c7bd0b66 0x24410181fd157a 0x12bc2a6822d0f6a 0x170a434c3c9077e) (w 0x160c15f48e99076 0x17843b6830911d2 0xfe42d985e90b36 0x1ef455e81d907ee)))) (q (q (q (w 0x141c1fc83f30af6 0x8f411c88690e12 0xf241df84af0a9a 0x1d5c3dc87b50a4e) (w 0x13fc4f78abc90d3 0x922474c3c90a7a 0x24fc3de48ef834a 0x21a4492c3f907ee)) (q (w 0x21a63da88e90f66 0x23a614f80cd0585 0x177e1fb83f90bbd 0x27be2b4892b8f7a) (w 0xcf4127809d04e5 0x190418482bf067e 0x16943de86650bba 0x20ec2e18a6d0b06))) (q (q (w 0x14443ce84b306ce 0xfa41fb83f90406 0x29ee27584990efe 0x29ec38489830491) (w 0x24943ab89ef0eda 0x8f443485270ad2 0x27be3dc853d0f66 0x884216810b0d95)) (q (w 0x2a5c35180c3043e 0x160c2d2893f0552 0x29b40d083650f7a 0xfe444f84b30b86) (w 0xdac38483e907ee 0x169432f864d1306 0x170c53681a907b2 0x1cfc44f84b30b8e))))) (q (q (q (q (w 0x1db441d84ed056a 0x132c293877f07d2 0x1ecc24c87b9047a 0x1ef211ec2390a7a) (w 0x27bc478823d0bd2 0xcf211cc8690472 0x8e4392423d8612 0x20ee2838abc8473)) (q (w 0xf1c1e489730471 0x21a653982b48473 0xac24b9c2e50561 0x71452b49ef85b6) (w 0xc2449e4a578a1a 0x86c10b88f0927b 0x86e05982c2842f 0x6a449f86030eae))) (q (q (w 0xa9c15486650342 0x29b42c185a508d2 0x1ebc18385c30b8e 0xfe42f485e70eda) (w 0x1ef43bf83e907ee 0x15044d4853d0f66 0x23c629383c70e4a 0x21bc39f4a7383b2)) (q (w 0x29ce384872514e6 0x15ec10a8217055d 0x85614383f907e6 0x241418485dd0f79) (w 0xfe40ec83f70eae 0x29cc10a873f124a 0x230210ac7250e12 0x1b2c07e810102c6)))) (q (q (q (w 0x17c417587af12aa 0xa94478876d03ca 0x1dfc1f483070342 0x12cc01489250eae) (w 0x12641e385411352 0x20ec3da84ed0a4e 0xf410f853d0f66 0xa1c10a85690442)) (q (w 0x924384819b0e4a 0x29ec2bd42178336 0x92614383f907e6 0x10aa478c11f0cc5) (w 0x24ac3b64955882a 0x22140cd82170492 0x1ecc41d87b50a4e 0x85449287570a7a))) (q (q (w 0x1c941e385411352 0x17a42ef42178e12 0x2cc47d878a8493 0x1dfc0d087f70bf6) (w 0x236c17f45df8052 0x18ac2ef81ab03c6 0xa41ec85f70cbe 0x16942d184b30b8e)) (q (w 0x22142e185830b42 0x1264293877f07d2 0x1ecc41d87b509da 0x1c2449287570a7a) (w 0x26a411c8215042e 0x6ae39283c70a82 0x1c9210ac1a5041d 0x22ac55e42178a7a))))))) (q (q (q (q (q (q (w 0x66c47742398f6a 0x24fc0fe45df910a 0x1ed446b8abd0956 0xfdc1fc87bd0bbe) (w 0x80c29383f50122 0x2460d582170f66 0x149c43285df0f69 0x6ac3d980910ad2)) (q (w 0x16b42e54091842e 0x1db412487bc8357 0x16fc15284ee842f 0x68405b81ac8493) (w 0x170c4a382a70b16 0x2abc1248a9b14da 0x119c24c877f07d2 0x2a6c4a382a88493))) (q (q (w 0x2b8a277c77f07d2 0xb7415845df837e 0x72447882fc8bef 0xb1241dc237036e) (w 0x8ec181486583c2 0x724331811f153a 0xdfa331c2b5036e 0x109c25e80310746)) (q (w 0x198c39248ab8856 0x198e1df88ab0b2a 0x208c476852b0f65 0x20240b3826f0f6a) (w 0xfd41f4833f067a 0x1baa1fac9fd0efe 0xf1c1e483bf0cc6 0x236e0b386048cc7)))) (q (q (q (w 0x1474218868b090e 0x15fc2c082c309ae 0x14761f485c510fe 0x8f2331c6630569) (w 0x179c2bc85dd04da 0x2441f983f707f2 0x1e7450187b4847b 0x14a43d9850b09fe)) (q (w 0x23be27585190a2e 0x6b211ec23d0f79 0x1e2c1fa818d0166 0xc1c3bf83e9120a) (w 0x14443ce43f5804a 0x78421b87090706 0x1eac4a6851d057a 0xc2c2f0859b0f6a))) (q (q (w 0x1d5c4fe83f50612 0x168c49287bd054e 0x21fc2d085810b4a 0xfe447185c70b8a) (w 0xc1c11e87af07ee 0x251c15343f589d6 0x2a6c0d28a5f155e 0x13fc28287b30f3a)) (q (w 0x13ac3d7877f07d2 0x196c47787aa8a3b 0x1dfc1f48513095e 0x9c4a347ab8406) (w 0x69415382ad1086 0x1eac28587b31536 0x1dfc1f4851d0f6a 0xfd42e1846908ce))))) (q (q (q (q (w 0x198c39f83070f5e 0x924277451d842e 0x1ed43ce8499155e 0x143428385110f66) (w 0xfd4183851d0e12 0x13ac331873f0f5e 0xc243ff4249842e 0x1e0c05889f1018e)) (q (w 0x9b4121824b00da 0x66c012861d144e 0xa9c154865f0eae 0x160c2d085a3124a) (w 0x119c23486eb0492 0x2241e483bf0f5e 0x1aa41f483c7011e 0xfd418380910efe))) (q (q (w 0x8f410b86630e7e 0x85c331873f060e 0x182c2ff40898e4a 0x2442e7404b8096) (w 0x2243dc808f8b5a 0xa2c49f85f28113 0x85e1fb83f90e4a 0x24f211ec0e305a5)) (q (w 0x2a9a124c3f707f2 0x23f414787b30336 0x92618383310492 0x283c27d81d70471) (w 0x1c2413688af0f66 0x1c24124873f050e 0xa2c143876d0be6 0x85c3ab87b904da)))) (q (q (q (w 0xfe42bb8573011e 0x1c94044809107e6 0x1bac0bc848e842f 0xf241f983f7077e) (w 0x85e10b8453078e 0x2242b985e70f79 0x8e604883f307f2 0x1bac49f883b056d)) (q (w 0x267418483070e7e 0xa1c3b685f31402 0xfdc1df83f90516 0x1ee413683c70792) (w 0x8e439287af0d96 0x24404485730aee 0x85c04783f907e6 0x23e06584388113))) (q (q (w 0xd82048c19703f9 0x6ec0e78217883e 0x9262d685ce8473 0xb4e17081770691) (w 0xcc6003861f0191 0x4d21a4c3650971 0x63416143bf80da 0xf260c685fc878f)) (q (w 0x180a031c0630439 0x12221f4c0c3018a 0x1cba1f9c48707aa 0x4da1fac9a30a7a) (w 0x16d456443f782fa 0x2b411243f98952 0xd9421640ad8152 0x13be46787da891f)))))) (q (q (q (q (q (w 0x147637a83070dc1 0x1c6a2fec37b0859 0xc1c3ba466390aa 0x14f443c46a98fae) (w 0x2243f546cb8946 0x24e04480928e13 0x21f218bc089062d 0x2240a547258112)) (q (w 0x1cfe04488868297 0x248a3abc0891071 0x22442b476d8112 0x1e7604489028eff) (w 0xc823a8c0890ea1 0x2243f743218112 0xcb6044832c8f57 0x6213cc08904f1))) (q (q (w 0x2243ca40198112 0x1ebe044895c8f2b 0x255a3d9c0891171 0x22400b47b58112) (w 0x3e044800e802f 0x29423dcc0891121 0x2244b147bd8112 0x1df6044877c8fd7)) (q (w 0x9f2256c0890959 0x224473427d8112 0x4ce04481328fdf 0x11d2044c089047d) (w 0x1a3211fc48b08ba 0x242437c483986fa 0x215e2d385cc9077 0x22242ab82c709c5)))) (q (q (q (w 0x21f62ab84e0858f 0xc02443c19103f9 0x94450f4891829e 0x233e0a080fe9173) (w 0x239e2d385e30b99 0x1662477c0190cd5 0x141446b48f18b66 0x240e06580fe91f7)) (q (w 0x215a491c3070551 0x152426448578bca 0x3c347492586f2 0x24f600b80191257) (w 0xd7249fc80b0e59 0xf3c4a6c0170032 0x6a4abc37d06f2 0x257600b800f0032))) (q (q (w 0x3c00b80190d21 0x268e2db895692c7 0x4d40a480a30311 0x255c26241498262) (w 0x7ce0f98092898b 0x2572528c32705ad 0xe7c2154a738246 0x2a8e2cb8a7b884e)) (q (w 0x2a4a55ec5af1291 0x243474ac98a9e 0x12a42744add8022 0x155c2714ae38aba) (w 0x1c92576c50715d7 0x1bdc3988aef91be 0x24a578c6b50b5a 0x11b42ee4af380b6))))) (q (q (q (q (w 0xc2457bc54f15eb 0x25264a4895695f3 0x1dfa428c1ef10a1 0x13923bfca8d065a) (w 0x16cc5774afb83f2 0x2bf62d8895695df 0x1a1a3f4c7b90fd1 0x2bfe00780170032)) (q (w 0x212a580c1750125 0x141c521484b8382 0x45602d81149487 0x2c0e0c0816f0125) (w 0x2c161be81cd098d 0x2432583c5b313e1 0x103c480490d8b5e 0x16bc2d880189613))) (q (q (w 0x1a603481369617 0x2c360158031074d 0x1d5a57dc4ab15f5 0x4dc587c10902ea) (w 0x7ec19182d69623 0x21ec04943238b3e 0x38c4384b138646 0x2b1e20e8ac6962b)) (q (w 0x24c17c81fb059d 0x46c2cf8a8d0e4a 0xbe627f8afa83f7 0x16a4007806f026d) (w 0xc1c389406f8b56 0x215438b4b178df6 0x2c662a085ce90ab 0x22d44ab83e506fd)))) (q (q (q (w 0x4dc2d485ab00de 0x4d408481fa80df 0x1a0403688df1572 0x7ee3988b150fd6) (w 0x16a62d68b190db5 0x1a420fdc1fb0ded 0x2e415445ab8012 0x18d205cca1501b6)) (q (w 0x16b458c40db8cae 0x195e3e687290c6b 0x186205dc1170175 0xaa415381a3033a) (w 0x6a08bc5890832 0x7fa45ac1b70392 0x7fe16b82ff04c2 0xbfa58dc76d0495))) (q (q (w 0x2bca0cbc2d7032e 0x163458c4af3806a 0x2c3c0378b18963b 0x1b9a037c455163a) (w 0x2c663798b0f8706 0x1cc20cbc19703fd 0x2ae2037c6f700de 0x40c0fd87310266)) (q (w 0x4b2037c5a900de 0x96426c412d82d2 0x184c13781df067a 0x231c23880b90c4a) (w 0x1e9c1c18433086e 0x1f1c27a811708aa 0x1e5c3dd84ef0fb2 0x10ec0fd82b901de))))))))) (q (q (q (q (q (q (q (q (w 0x7fe3a5871500de 0x1b42c680cb1621 0xe0c00d8725086e 0x11543d08b1511be) (w 0x1ca409987bf022e 0x1f2c356878901de 0x1bbc21d83070e1a 0x7ec0ff87430f9a)) (q (w 0x2ada037c77900de 0xbfc16781ff84c2 0x1f3629e8b1a8d5b 0x27aa037c5f700dd) (w 0x7cc166497d92fa 0x5d408641f39232 0x27ae0b48b009233 0x1e1a48cc0591231))) (q (q (w 0xe0c1cc478786c2 0x1bb458c8438956f 0x246442381f29603 0xc9404941f385c6) (w 0xb8c48c886103e6 0x4340b4809283e7 0x79a423c0531232 0x20f2588c5f90c62)) (q (w 0x1ee410e483d864a 0x1a043d787309633 0x9dc14280928f5f 0x10da58dc1b1043a) (w 0x7ca58ec4190166 0x1cc20f9c6f70d6a 0x1ad458c4b1f837e 0x1a0458d87309633)))) (q (q (q (w 0x135c0ec8b19163e 0x39408284370b0a 0x1ad417180cb01c6 0x11543d3838309e6) (w 0x1f1c0f9843b0fb2 0x1542037c1fb00de 0x29d40a541058d06 0x2c6628f896283f7)) (q (w 0x2c6e21a8415084d 0x122258fc3750065 0xf6c3254b218142 0x2b0e2858ac29647) (w 0xe92592c9610b9d 0x4b2593c3730a16 0x297c25b412d8236 0x2cae0a084349653))) (q (q (w 0x44a592c5411649 0x216c4204b2d81c6 0x216e01a81129083 0x2cbe1b9850f0751) (w 0x14443dc888d1081 0x24643ab484180be 0x2102088c2e30222 0x1d5e02f8b2d14ca)) (q (w 0x6cc547835d0851 0x44c1598ab5006e 0x6cc10b84268227 0x210602980350566) (w 0xb8c4208b2d0225 0x2cb6099836094cb 0xddc4d7c1cd135d 0xbe62cf82f886ef))))) (q (q (q (q (w 0x5d4309824d0125 0x2e4087862502d2 0x10cc21b84710196 0x3bc59284ef022e) (w 0x1cc435a879700de 0x1bdc15c87cf0f76 0x11243e38383118e 0x1f3c3ec84f50f4e)) (q (w 0x10a420f8b2c8173 0x1ad41b98377022f 0xa6414d8a1086ef 0x210c508c2a7055a) (w 0xddc596c7d5034a 0x1bc0778b2509de 0x2e43ec87310f2e 0x1bc21640b98dee))) (q (q (w 0x13d41c1839906ca 0x1ad41b9811686ef 0x3bc59284ef165a 0x1f64398879700de) (w 0xddc3d380550dee 0x253c3e380b9007a 0x13ba02ac7150fb2 0xdf410b40b995e2)) (q (w 0x1ad417c842d084e 0xa6414d8618822f 0xa9c1568aaf042f 0x1f540d282f994be) (w 0x1e9c1c584fd022e 0x1bc05c879701de 0xa6c0138b22822f 0xab425b84b50532)))) (q (q (q (w 0x13ec0d28a5f054e 0x45c1c78a190faa 0x1c5402a806f0172 0x186202ac5f70e96) (w 0xa9c26b8025031a 0x16242c284190552 0xe0c0f980cb086e 0x45e3cb80ef09e6)) (q (w 0xe3408b87570f4d 0x1ad43ec87c7129e 0x45e532874b05c6 0x7ce17186b50fd1) (w 0x7cc02981f10d01 0x44407180e50e62 0x1d2c05c81170b3e 0x1bdc037805514ca))) (q (q (w 0x73c0dd867880ab 0x27c42ca80c080df 0x72415a40b9823e 0x45e04e8b208223) (w 0x6a0d5c5470355 0x66c25b41f38222 0x27721bbc2b5092e 0x151e27284df0322)) (q (w 0x12e23abc1230261 0xc1c51449dd87ba 0xbe017837e9453 0x236a532c9570855) (w 0x78445d48db82be 0x276e0dd89da95e3 0x5a590c1e11281 0x4a2592c11f1566)))))) (q (q (q (q (q (w 0xc43c3415182a2 0xbfc0a88302965b 0x17f4117800e82a3 0x107420f836105fe) (w 0x291a598c7eb0b2a 0x10f621e84f70706 0x2b6a523c2e90561 0x7045534b3384ee)) (q (w 0x2cd617489ec954f 0x22da59bc0a10915 0x99c17f48b789da 0x210440a811284cf) (w 0x210627c851a8227 0xf2259cc6350e61 0xcfc482809d049e 0x8e421443c9867a))) (q (q (w 0x2cee1b982b50473 0x8e61b98239112d 0xc2c19c8b370c1d 0x26fa44bc61b144e) (w 0x22b43ec4b3784de 0x17ec05982c303c2 0x6740d185ff0a4e 0xa3c18585c70336)) (q (w 0x238c5128a2913fa 0x1f3c14b87bb0f2e 0x162c28c85c291c7 0x26fc30c85a3016e) (w 0xa3c185819d0346 0xaa45128a2913fa 0x119c23482970f2e 0x1f524dfc7cf01de)))) (q (q (q (w 0x238e4df88e311fa 0x943c580b30791 0x14c1be89ae8793 0x26be3f589f10d02) (w 0x16542db85b514c9 0xc2439889af137f 0x1bdc4fe828f0792 0x1f3c3dd87970552)) (q (w 0x26be4718715052e 0xf242d2852b112d 0xa3c2e285c714da 0x225e14b82a913fa) (w 0x225a532c0b10d01 0x1f3c3dd8797129e 0x1e9a44bc9af0faa 0x14c1c182210a22))) (q (q (w 0x7640f48681086e 0x45c16187eb08ea 0x19cc05880b70166 0xc2c1368a3f0c62) (w 0x1cc4513861b0c32 0x66c0d481a10792 0xaa44fe828f14da 0xa5c3dd879701de)) (q (w 0x119c4a786f70e2a 0x26bc3ea889708d2 0x1a0244bc7cf11c6 0x13bc44b48e386ea) (w 0x1543b18b390fb6 0x41c21340558ef2 0x107c08f88979052 0xad43f581c90d02))))) (q (q (q (q (w 0x253e15886f70e62 0x2cda02ac0550e96 0xf644ee49af84e2 0x17e4304804c93bb) (w 0x152e2a585ce8c13 0x2cde392828d0ff5 0x162a59ec1a50cb5 0x3fa20dc9470836)) (q (w 0x15142e74b3f9492 0x2d0612a84d48a8b 0xe225a1c2650abd 0xe261cb839d09e6) (w 0x17020eec1dd1469 0x13f41094b458a52 0x14f42be4b478092 0x2d2e0e687cc9693))) (q (q (w 0x1cc2ca84211649 0x47c0a48a9d0182 0x10860b0860e8293 0x1be40e481b70cf1) (w 0x6cc0e1866c8cf3 0x70e33c81b3837a 0x1ba33cc59f1165 0xd6c269406f838a)) (q (w 0x149c44248b386ae 0x6560ca8362969b 0x39e07381190181 0x46659285b5002d) (w 0x1cc033814b0b6e 0x1a3c08f8a9d0262 0x4cc56e82b50392 0x2b7602482108267)))) (q (q (q (w 0x2c961aa835b0965 0x1cb24dac15b1369 0x462099c6f30266 0x52a5a7ca9d00e6) (w 0x3c4774b5182fa 0x56c21048ef802e 0x2d4e59987088843 0xaa25aac9e50581)) (q (w 0x128c4254b578536 0x2d6600b835c9097 0xba048c2610121 0x15044d4402f87ca) (w 0xfd625783f484c3 0x2b8a4d4c59f15f5 0x166c4864ae38b36 0x218e2ce8862921b))) (q (q (w 0x228a528c59d14a1 0x13fc36548a3894e 0x23c62ce88f08d97 0x1dfa55ac2e91569) (w 0x13c4590477f85c6 0x211e004884695f7 0x2ae2590c0091695 0x2a340444ab98fd6)) (q (w 0x12761ad849c8113 0x28f2089c2e90225 0x16743bf4a3d81a6 0x11062208a3c8eff) (w 0x212a1e4c2a50791 0x644c5484b8a06 0x7dc16b4a3d801e 0x14ac2594a8d8b3e))))))) (q (q (q (q (q (q (w 0x1a2e31b868a9697 0x1aea5adc8e50d1d 0x16241534b5d915e 0x16dc4ab842496bf) (w 0x2d8e2ca8b618b6a 0x22b426089a91659 0xe624d4c4a309fe 0x150c4d5436986d2)) (q (w 0x105c21949ab8812 0xbc09b4b6588ba 0x28ce51988bc805f 0x24ea567cacf0e5d) (w 0x2d9e5108ad10186 0x134a519c0d51465 0x2d9a5b4c517093e 0x14ec2604b67860e))) (q (q (w 0x1834333840296d7 0x65c43d80e88ccf 0x278a074c595083e 0xe9405480610056) (w 0x1222015c3730752 0x1a3a030c3f314fa 0x2a639687eb0232 0x23020dec1bd05e5)) (q (w 0xafc16081e503c6 0xfce0d28b28874b 0x243624a7d9422 0x47c5a84b298022) (w 0x1af443786ba96a3 0xba44f6872e96db 0x2d7454a49ed8e92 0x19c0fd4a958666)))) (q (q (q (w 0x7ee09a813100e6 0x662559c5b51565 0x17b44cf41ed83da 0x2dbe24e84b696bb) (w 0x24a5b8ca6d0e55 0x1e14411406980d2 0x2dd60e782b496e7 0xad22d5c5ab0e11)) (q (w 0x1a20dec2b1037a 0x8c411980190e12 0x2dde0c9852080d3 0x17825bcc1651311) (w 0x1ea45b94b7b8aae 0x2df656c800e96e7 0x1fea4ccc13d1331 0x118c23f4b7f9552))) (q (q (w 0x5c51e4b8182a6 0x152e2a58a3d879e 0x2dfa5c1c2f505a1 0x2b64130876d0816) (w 0x46c17f82290126 0xc9c16742618602 0x1eac38487fc96ff 0x16cc2eb85db0ab6)) (q (w 0x17fc5b387ec8ffb 0x1ac4392872c970b 0x2e261d1857c970f 0xcf2452c40f1149) (w 0x21bc3984b8b849e 0x1440df8032971b 0x1465548b368067 0x3aa509ca130969))))) (q (q (q (q (w 0x178c41a4b8f8656 0x24009866c906b 0x1ee41438b918022 0x4d405181308f73) (w 0x47623e811c8147 0x296241ac5ad1069 0x8d41814a598352 0x16945164b938652)) (q (w 0x16442154b958cbe 0x2e660da821e972f 0x2daa576c1f715d9 0x11b421c4b6b92ae) (w 0x144443b4b9b8196 0x15e02b8b1e90ef 0x15a58fc41d1479 0x3a02bc1bf00da))) (q (q (w 0x177c5298acb0a62 0x10d25cec1bf00da 0x2e7e2c085a508e6 0xd0c19f8099147d) (w 0x23940e14ba181fe 0x6cc5a88ba3856a 0x2e442d986db056a 0xd5c1ac843696a3)) (q (w 0x287c0b08ba09723 0xa3c185830d031a 0xaa4062826b0586 0x1c9c14b80d5088e) (w 0x1c7439187190e2e 0x52a5a8cb5110aa 0x3d43c54ba58146 0xc344d640f5867e)))) (q (q (q (w 0x3540b28ba0935b 0x1f7c39187270e52 0x2e3c4144ba181de 0xad40d9811f160e) (w 0x3bc5d088550db6 0x15420d9c71916a2 0x233a56fc3f115be 0x694109413d827a)) (q (w 0xe0c27984d696a3 0x60c5818054971f 0x281e2d78a069743 0x20c051812106b9) (w 0x47651e811d0312 0x214a5d3c459084d 0x16742cc811d0a46 0xf3c5ac411d8062))) (q (q (w 0xdbc08e85b10b5e 0xb744c7842b0062 0xd7208ec2b50562 0x2e9a073c08b01ce) (w 0x47615882dd023a 0x148e2f085630bb5 0x1a1a2b1cb0b12f1 0x1ba4bcc68f09da)) (q (w 0x11fc53f4b0b89ea 0xc9c17f887b0326 0xe45284b598b3a 0x2134088898b006e) (w 0x107c20e82b516b2 0x214a5acc59d0b2a 0xad408e81370476 0x74c15a411d909a)))))) (q (q (q (q (q (w 0x11641ba811d05b6 0xb745ac842b084e 0x4742b182b4823b 0x10ac213845906de) (w 0x4762ce82dd16b2 0x27c448d80310329 0xc9c2d982b511e2 0xc415a41958856)) (q (w 0x2c4c01683f68ac7 0x3a4034814f0f0e 0x21ec56c81951236 0xad417f830113e2) (w 0x167408e83270b66 0xd82034c2dd05b6 0x2dd448d80e98376 0x16cc15a89f1032a))) (q (q (w 0x2bf42cc411d864e 0x1a20cac42b157a 0x2c7c25f4069823a 0x47615a85450a66) (w 0xac2074c1cf01d1 0x169c2e7406980d2 0xfde2ab84e885b7 0xfda25fc03710b5)) (q (w 0x141c46b45338b36 0x216e10181b28a8b 0x16cc4f8811f1725 0xc4406a8b9090f7) (w 0x17141eb85a31046 0x246e30986470b8e 0xe4c1c381e10099 0x32416184190fc6)))) (q (q (q (w 0x3fc5c8801f13ca 0xc1c18880d501f6 0x183c24584751236 0x17fc30e860b0ca6) (w 0x262430986470cee 0x5942268487028a 0x2dc05a858a8c17 0x3ec07f801f0192)) (q (w 0x1674283888a8c8f 0x167404782d69117 0x2af62868b489237 0x2bf62a48535002d) (w 0x4da43ec59b10f9 0x1b41df8b13828e 0x1ef41148314877f 0x8bc3ca8246862b))) (q (q (w 0x171c234865e963f 0x1ed656c87b49693 0x19c03683170f0e 0x196a5acc7eb00e6) (w 0x170c2e283dd16d2 0x2dd62ce8b7e96d3 0x2d125bfc5b50b31 0x8141614b458b46)) (q (w 0x268e2da89a29727 0x14c4123828d0e49 0x1a7c4b787670b6a 0x5245ce86e49753) (w 0x5243724b9d8fd6 0x10e25d5c84d0222 0x3545198a0915f2 0xb0c12c8a3495f3))))) (q (q (q (q (w 0x2eb60f0886515f6 0x2e7638d882f1739 0x89a56ec4f715b9 0x1fba5d7c19b105e) (w 0x1cc09a82fb0236 0x2ece2ab8a929763 0x2ed62a4853512dd 0x2ede01282a5143d)) (q (w 0x1aca5dcc1d91209 0x2eee34f869b060e 0x25361ba836f1299 0xb0c15f814101b9) (w 0x2ef609181fa81bb 0x105c4f48a971695 0x162c55784178832 0xd2c0c08316952f))) (q (q (w 0x1041cd418186a2 0x208c30783fd0bf2 0x128c45348c7918e 0x2d2e22f858a914f) (w 0x1b9233ec17d0cf9 0x4dc098806d023e 0x8a44064bbf8fd6 0x5e44f580550652)) (q (w 0x203638d869f177e 0x2a6c5d489ab0ee1 0x23f44a383650e9a 0x16fc2dd82a707e6) (w 0x13ec38d876b0eca 0x25a40f549ab834a 0x2d1c10780ff049e 0x17e432586310092)))) (q (q (q (w 0x26ac4cd88850972 0x74537876513ba 0x1c6c03681350246 0x2aa20f5c1a509f6) (w 0x8a43b380930816 0x149c3b6877d0496 0x1d9e091806d0d3e 0x1704216843b03d5)) (q (w 0x12d425c857f06ca 0x1b409a81470ece 0x69438d82a10406 0x25ba0f5c15909f6) (w 0x28c0a580730b6e 0x1b9408f8a9d1566 0x1c6c3f5869f03d6 0x1c6c40686c1177e))) (q (q (w 0x167456441eb8eee 0x20360618b568ecf 0x165c20e8bb5098d 0x4ac0a549698856) (w 0x1c243b68229048e 0x2efc33e89bf02da 0x7ac3b9853d0d3e 0x23261b988c88e13)) (q (w 0x1dba384c7090e35 0x47c5d249ab887e 0x25a41be86e513bb 0x1fac34f8bbf137e) (w 0x2c1c184878a92d3 0x30402a874d0196 0x47c20f8149162a 0x1fac4b481cd0dca)))))))) (q (q (q (q (q (q (q (w 0x1c6c38481eb0ee6 0x1c262cd8a0683d7 0xb0c12c80d7118d 0x161c250849f0fca) (w 0x2e3c47084d908e2 0x13f40f08383087a 0x424251802e887b 0x16c421582b10b32)) (q (w 0x4da017c59b08aa 0x10ac15883e50212 0x2442b485248fcb 0x15744b38ae302ae) (w 0x166c4b785af0952 0x10f43ba87e5005e 0x109c22a87690716 0x1dbc02a80690e9a))) (q (q (w 0x1204101876b0eca 0xbe4d581eb0e6a 0x1b922aec19103a5 0x1c6c20f884d0222) (w 0xbe0f58735005e 0x37e30b81e101bd 0x2e223f2c50b10f1 0x21e6213842b0742)) (q (w 0x1cd40178bab0e35 0x2be2017c48103d6 0x28820f5c4f30706 0xeec29648c794b2) (w 0xf1a296c46b0777 0xa5c3fb8bb701e2 0x10ac2ca8b86878f 0xfcc37983650cfa)))) (q (q (q (w 0x1aa4147875f0e5a 0x16e4199874712b2 0x24aa33ec7d109f6 0xc9c48a8b0715b2) (w 0x12b44d947d18fd6 0x238650b83f2895b 0x16dc2da8bb11279 0x24ae358872d0de6)) (q (w 0x25662db85b51279 0x259e3f589c716b5 0x1aa439686f302fe 0x38c4be82d092d3) (w 0x8d24bec2dd002a 0xd2a12dc23704b6 0x5fc37942818502 0x185e12786169357))) (q (q (w 0x2ace2068451164d 0xfec2b788ff0911 0x15d42bc85dd08da 0x15be1a787bd0ab6) (w 0x23fe2d284670b81 0x2b2c091802d15d1 0x14c449e4ac98786 0x1db457cc24b0a86)) (q (w 0x2d5e3588acb025a 0x1cc05487ab15b1 0x1cb4358806d00ce 0x2a44038b568153) (w 0x2d5e09987470e5a 0x2d5a403c297100d 0x2d5e0998747052e 0x1cb40548acb15f1))))) (q (q (q (q (w 0x2674153826d0336 0x1d1c14b8b570da6 0x2be63ec86f30266 0x50404c80211171) (w 0x3ec080833f0686 0xaa414c82ad02ca 0x1ac4577872c9173 0x2d5e57c875f0de6)) (q (w 0x150c20580510d1d 0x1f443f580850fde 0x1cb45c380a90292 0xccc24085b30d62) (w 0x2d5c37987d90ebe 0x1cb2028caf90fb2 0x1d1c35486358c6a 0x14602883330266))) (q (q (w 0x15ba354c45513c5 0x28e22b7c5e90516 0x3f416180c50186 0x1f464dd829715c2) (w 0xc54114812b048d 0x7bc5cc4af98f7a 0x2a060298a8096af 0x24f2169c31305a5)) (q (w 0xc542a185310246 0xa44358896715f2 0x14439686f30eea 0xa5614a8316927b) (w 0x4cc178892b170d 0xd42495c6f3127a 0xa0214ac34d052a 0xa540bd87bd062e)))) (q (q (q (w 0x5dc0bd892a8503 0x1443ba86f30502 0x1d443ec43518d62 0x1dd435886f306a2) (w 0x17a43ec435180a2 0x146028877506a2 0x173a1a8ca590cbd 0xe6a29bc54b0a6e)) (q (w 0x25a42e14097812e 0x4cc3a380510f96 0x25622a5c6350fae 0x1a3c54e89dd00e6) (w 0x1ac43f589670bbe 0x1cb414386f30d1f 0x259a2a5c54b0a4e 0x2a4396819b16a6))) (q (q (w 0x160c3ec86f3054e 0x1f2c4b486b10a96 0x18d4099874700a2 0x17c414086f28a97) (w 0x1c44358867d0eea 0x1f2c2a586350fae 0x4d22a5c13300a2 0x1cb405487cd1626)) (q (w 0x1ff2054c6b10336 0x218c3e186cd11ee 0x1d7c2c488c90b3a 0x1ac4054828f054e) (w 0x152c37987d90bce 0x1443e5863512d2 0x1d7a054c1330e8e 0x4cc3a3826b0626)))))) (q (q (q (q (q (w 0x152e3e183090da6 0x1443e585f1127d 0x1443e589ab0a96 0x150c4ac8b868a97) (w 0xa1c4b3868f02fa 0x4cc2a582ef05ea 0x1cb402887cb0152 0x148417f40a98de6)) (q (w 0x2a40bc89668267 0x1cb437980510f96 0x2a645e86aa80a3 0x18a406180cd0175) (w 0xc3c32286430bf6 0x1a04528869d0d42 0xe400980090022 0x8ec09b40bb806e))) (q (q (w 0x2b6449083ce8a43 0x1a3229fc5cf0a7e 0x152e00980090022 0xdc01c8a510d69) (w 0x5e434646298d3a 0x5dc3464635821e 0x19f620e83ce8c87 0x142321c6430219)) (q (w 0x14e448884c91616 0x4431a453989d6 0xd40098009006e 0x2400889530876) (w 0x10fc355468f8026 0x24008868f0036 0x20cc23f468f8026 0x1644291469d8116)))) (q (q (q (w 0xc2411084270b66 0xbb41a1833f04da 0xae401c81770dca 0x1a7400980090022) (w 0xdc0878159097e 0xa5c153819b006a 0x4434686290d36 0x14da291c0130012)) (q (w 0x20cc2d3866d0b22 0x1a340bb8bbb084e 0xdc008810f0a46 0x148e01a80130012) (w 0x1543468177021d 0x4401a80370a46 0x1ac2291c0130012 0x22bc357884307ee))) (q (q (w 0xec01c82b50336 0xd942c8869907ef 0x15442e842d084e 0x12fe29184bf05ce) (w 0x35407d84831635 0x17a42ed45238c52 0x4c00480110d02 0x624045847f0612)) (q (w 0x14de25f808b0106 0x155409b83e5079d 0x1a3421686810bc2 0x22c23f85370612) (w 0x20cc00980090022 0x3fc00f833087cb 0x9ac14e829f0906 0x35435088bd140a))))) (q (q (q (q (w 0x4400d86ab0c52 0xf92241c0130012 0x148c4b084831556 0x24008801b0d56) (w 0x1a3c00984bf1652 0x120e1c1805087cb 0x286425e86a509ca 0x1f8c1fb82e503a6)) (q (w 0x10542c882b1056a 0x2174216842706ca 0xec01c80130012 0xc2457241d38c52) (w 0xac4172869710ca 0xe457180510c52 0x74c00d43f78076 0x12fc59480090022))) (q (q (w 0x13a20e9c6b50026 0x166c01d803910ba 0x2400886810aae 0x3144f944bd8026) (w 0x2ec59786af09cb 0xe0c238846f0d4a 0xec01a87e3086a 0x1a5c0f1826b04aa)) (q (w 0x35414b82c303c2 0x7c2fd40bb8c52 0x58c32280fb01fe 0x1a843538899061e) (w 0x5140ae84868a47 0x78c05d84190a46 0xb0c12a84bd00a2 0x74c34d829704d6)))) (q (q (q (w 0x24008801b0d3e 0x18a406a83e50d1e 0x2ee00984bf1652 0x182c359853f0a95) (w 0x57631483090616 0x2d541a0824f0c1d 0x11bc04d815d058a 0x3fc243848b003e)) (q (w 0x2ec0b280d901f6 0x6c35086a701aa 0x12fc59480090022 0xf94314868f0026) (w 0x59444c40bb8d56 0x2ee4b080ba82bb 0x16c41e7836f0855 0x74e2da86b50b2a))) (q (q (w 0x155c55f83a30855 0xe8e05d86b10683 0xf9644280290965 0x182225ec163167d) (w 0x1a844cc813d003e 0x1abc468869e897f 0x14de25b81650d36 0x8401180fb107e)) (q (w 0x14fe314868f003e 0x31401280270a6d 0x257c29f80fd01fe 0x78c34b84bd097e) (w 0x10e41d184cd03c2 0x4400d8681071e 0x161420a80130012 0x35416182550832))))))) (q (q (q (q (q (q (w 0x18a43478589117a 0x1a9c12a815c81fb 0x7c51c804c82bb 0x181c0ae80fb01fe) (w 0x1a3c35086a70c1a 0x2ea026c2550c52 0xf744f443418682 0xdcc357851b0966)) (q (w 0x1a9c504842b06ca 0x10aa1d1c585082a 0xe8c4bc84bd86e6 0x122c1a0805103c6) (w 0x3ec07f801f0136 0x11c4217804d02c6 0x106445e82c301fa 0xe3c06a84150b12))) (q (q (w 0x24008801b0d02 0x136314868f0026 0x295c29c81b30dc9 0xb0c43a82970d36) (w 0x25e4266869706e6 0x2400884eb09ea 0x18a415c80390026 0x15a442240fd8996)) (q (w 0x28d4037858f126e 0x96434d85e10bba 0xb0c40882970a9e 0x1a0431486a10d4e) (w 0xc2400980090022 0x101433e406f86e6 0xe9c562842b0a5e 0x1bc0f086970a1e)))) (q (q (q (w 0x74c01d803506e6 0x3f421a847108da 0x6c340804d0fc6 0x2ec22c80090022) (w 0x2ca4314868f01aa 0x159c2f0406f8026 0xd41d38b970bb6 0xb6c35943418076)) (q (w 0xd9425985270b76 0x26c24585110682 0xaec409858b02c6 0xe3c31486a704aa) (w 0xb6e34b84990612 0x10841a0c61f0c8d 0x279412c80070a46 0x160c14b829d053e))) (q (q (w 0x14fc16d82c31022 0x1abc5d684990d2e 0x1a8435380fd00de 0x11b43f181d30d02) (w 0x1164026843508e2 0x1a3c59480d50176 0x24008801b0c52 0x166c5bd406f8026)) (q (w 0x1a04184806f0d62 0x13421a846d03a6 0x2ca406a80bb08b2 0x2400886290d1e) (w 0x1a9c0ee406f8026 0x2baa0e9c6290d42 0xe40f286b10a12 0x7a20eec6290076))))) (q (q (q (q (w 0xd0206dc38701b6 0x14fc4af800702c6 0x1a5c0ee80db01fa 0x161c14e829f03a6) (w 0x22f413582c50b06 0x1a041c786a100de 0x13421a84710fc6 0x2ca406a80bb08b2)) (q (w 0x4400d86290d1e 0x1a6a003c0130012 0x18a4135806f92e6 0x18a414b806e81b7) (w 0x1bc0ae82c280df 0x11c431480d501b6 0x1be0b2869f02c6 0xfdc57385210469))) (q (q (w 0x1a5c3e8869b056a 0x59434f868d00de 0x11b400380ff02b2 0x1a84353804d086a) (w 0x116434080d5011a 0x1a3c00d8b290176 0x4c00480110c52 0x74430b820e800f)) (q (w 0x24c2026c049168e 0x1c355406f8092 0xdc1738642800f 0x440098007006a) (w 0x1cc34c40db8012 0x4dc0988123079e 0xac4084868d01fb 0x1a5c21e86b115c6)))) (q (q (q (w 0xec01c86a10d4e 0x2ec35584550d4a 0x6c347800700aa 0x36c00980090022) (w 0x36e0038a470c52 0x57600388e700a9 0x13ac1cd85070905 0x28fc11083ff0132)) (q (w 0xe401a86a704da 0x7a20e9c2030c52 0x2cc58e82c30706 0x185431980c70006) (w 0xd0c0b3860f0bfe 0x66c012830b03a6 0x2eec15482a70792 0x1a84353820302ba))) (q (q (w 0xa5c22a86a501de 0x1c35586e501b2 0x18a406d869b0176 0x24008801b0d1e) (w 0x23b435740038026 0x366314803b11fa 0x19b406c88351775 0xc34b843d0d62)) (q (w 0x1a9400d86a10d4e 0x1a6c05d86ab08aa 0x44004868f01b6 0x1c31480550026) (w 0x1cc09183ce8007 0xbfa06cc1370262 0x2b8c2da822f0f3a 0x1a5c21e86b101b2)))))) (q (q (q (q (q (w 0x19b40bb879105d6 0xd435086a70d1a 0x22c041803b0072 0x24008801b0572) (w 0x1aac22a86a50026 0x18a434780bb000e 0x26410740038006 0x133c2c54007841a)) (q (w 0x1da045c8110576 0xad409b823b123e 0x20c009800902fe 0x2b9c35a4077811a) (w 0xc2a5869f00ee 0xae40de869880ef 0x1dc07783330c52 0x1a4c229863480ef))) (q (q (w 0x2401b801100ee 0x1de00180350026 0xde01a803710cd 0xda041c13b067d) (w 0x24d4054403788a6 0x5fc33680371652 0xc00980090022 0x18a403b869b052e)) (q (w 0x24008868d0d3e 0x28dc34b40098026 0xbbc228821d0d4a 0x4c01b84271652) (w 0x18a415c8039006a 0xccc001834304da 0xa9c0cd854b0012 0x18a403b869b052e)))) (q (q (q (w 0x58418583c68153 0xdc594826b135a 0x1a9c00982a70152 0x1a6c14b80030d42) (w 0x152c004862900ee 0x22c3398b9e8153 0x78c26884cd0bf2 0x20344d682c3086e)) (q (w 0xdc594826b01aa 0xa9c0548025082a 0x215c3598bbb0552 0xc24086a10026) (w 0x1a3c03b869b052e 0x152c00483330c52 0xec01c8ae300a2 0x2d745dd40378d56))) (q (q (w 0xde01b86b48077 0x1a5a01dc3330075 0x16ac10e80d51726 0xd0c59482ef04da) (w 0xe401a815902f2 0x66c19982b9011a 0x152c01d8297054e 0x1dc34d80090006)) (q (w 0x3f400980110c52 0x142001c54b006e 0x132c2af400989fe 0x4e265838c8023) (w 0x14201ac4a300a1 0x137402840378952 0xee2ab80508073 0x14203bc4df00a1))))) (q (q (q (q (w 0x138c028408b89c2 0x2a62748050811b 0x1a8a05dc4cb0401 0x141402840d98996) (w 0x3f62cf805081b7 0x1420aec4cb0a25 0x140c02841d38a12 0x806283805083bb)) (q (w 0x14211ac59b00a1 0x12ac02841f783ee 0xaee2a9805084d7 0x14216dc55900a1) (w 0x7d402841f983f2 0xd0646b805083eb 0x1421c3c8d500a1 0x2714028438d9202))) (q (q (w 0xe9e48780508747 0x1421b8c37100a1 0x292c02843c791da 0xfde4248050879f) (w 0x1421ffc8ad00a1 0x213c028442f94aa 0x128e44480508907 0x142254c4e700a1)) (q (w 0x201402844ab949e 0x7c60f88050897f 0x1421fcc3f900a1 0x132c0ff44cd8d96) (w 0xb1e163805083ff 0x142267c8fb00a1 0x1fa402844d1921a 0x137e521805089bb)))) (q (q (q (w 0x142270cb0900a1 0x151c02843238646 0x65e265819689c7 0x142273c4cb0d59) (w 0x212c02842398472 0x13fe33c805089d3 0x142281caa100a1 0x2a3402845059352)) (q (w 0x14262658b008a0f 0x142287caed00a1 0x281c028451390fa 0x148644580508a37) (w 0x142291c53300a1 0x229c028452f8e12 0x14de2a280508a67 0x25f2028cbb300a1))) (q (q (w 0x132c5a145398996 0x156c18f85dc8997 0x14fe57a891a863f 0x2b522a2c0030f0d) (w 0xa9c27285a50342 0x203443f85c50b8e 0xdec1f3454794da 0x154e1c289908a97)) (q (w 0xc5a049c0030125 0xc39243178006 0x52e001814a8aaf 0x1db22acc0030e7d) (w 0xc3a8455f8006 0xc8600183208acf 0xcb22cdc0030f55 0xc13c432d8006)))))))))) (q (q (q (q (w 0xf0600183c084f3 0xd822cfc0030f29 0xc1b143618006 0xd76001835c86c7) (w 0x1eca2d5c0030f05 0xc1e546078006 0x1826001898a8797 0x2a3a30ac0030f79)) (q (w 0xc13e46178006 0x187e00187ee84fb 0x2c0a26ec00309b9 0xc57746298006) (w 0x190e00187cc8c6b 0x2cea323c0031521 0xc11c46738006 0x19e60018b308473))) (q (q (w 0x141233ec003166d 0xc0fd45058006 0x986001826083f7 0x2cb20c0c0030301) (w 0xc4f5468f8006 0x1a5e001894c8d27 0xc5234cc00316b1 0xc5de43158006)) (q (w 0x3a600180e88d37 0x2c7a34ec00313b9 0xc5d0469f8006 0x15be001856e8d43) (w 0xa52351c00315f1 0xc14042958006 0x8b43f581508007 0x8c40f64151802a)))) (q (q (q (w 0x6040b7860683db 0x264025416f93be 0x5040eb821504a2 0x78414b82c3120e) (w 0x20e04183c88097 0x2ee20c0c2e309fd 0xc6c31442158612 0xc02118c8f90696)) (q (w 0xf2c1804281862e 0xf2607e85988637 0x175a27fc2010119 0x3a415a46a58076) (w 0x14e62ce85388d4f 0x4da355c597098d 0x1bbc18b806702f6 0x8d401d85d88d5b))) (q (q (w 0x278c40e842a8d5f 0xd428946b186e6 0xbac46c46b38012 0x1b2e25383628d6b) (w 0x1862369c2590aa1 0x7645ba46f3963a 0x97612e88868e13 0x55a388c50b0d61)) (w 0x21120abc595083a 0xd43f247258a16 0xe5b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,140750441873565),(3,468396903785332753),(4,15638241382),(6,1026919682631073957),(7,128657491853445),(8,1144045712696524903),(9,1630311),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(21,70126147119322284827148440),(23,9298023790596242014249),(25,7231902892548143808645),(26,15369789542),(27,15772442726),(28,131406874599526),(29,17114718310),(37,141574580498272641970268838973829179179012),(38,17281708413190526589696146536373886992),(40,1153061708849668198),(42,139653010686105),(43,905318644199956613),(48,117269383594356077916061712),(49,4056937535863762914958918949142660),(52,140200014946461),(55,31435871668052554829561881),(59,9076870068534930620518),(64,1824000733125787664),(65,12961311758887716442220577809605255189),(68,9076626847213192265872),(69,9076870068534930358374),(70,1071984267951915110),(71,680095226685743174),(72,100067035119783),(73,11678236816),(75,31435318297265438485389329),(81,10537353361),(83,8560118005452542083217),(84,9076870065234516426854),(86,8560230603689764896913),(92,104464141959315),(93,819750800901554279),(108,100067035111527),(109,15638012006),(110,84023517550922875531362322),(111,14290783158438320202267231978667524112),(112,10671562899),(115,63475874371180876157657220),(116,1031440325292630162),(117,100066162573463),(118,100066162565266),(122,26900997842411247316148249),(126,16577388646),(130,215511728996398),(136,12148121733),(137,118759403888793),(138,7969898764533436194961),(139,436900846807425041),(140,981896880563921043),(142,1139548161188864181),(150,87421711753356),(153,1126031311234236578),(158,396351403905458184),(164,8265006131268627398803),(165,137449759260816),(167,10403119255),(168,137453584621731),(170,1107986675685179551),(171,9445881518900173865171),(174,1049464070926041191),(183,1153027619828375705),(192,855784545856987238),(202,1148553160279474386),(203,75566940379783134308384871),(213,140754468774061),(214,170159296342070071981092684342297813467140),(217,631425589077569216715839307801),(222,864791196161384600),(225,99516876472360),(232,3800358072196287201288),(233,128106594902118),(235,3800484172986323378212),(238,128108473950310),(245,633902372935540777143270563865),(246,1017909734395904163),(248,95119098536038),(249,8264956591673061818464),(250,96218610196582),(251,100616656707686),(252,100616522457190),(253,95118293155964),(254,819750800968704162),(255,94019519832167),(256,15637749862),(259,10846928735012479344649),(266,105014568083509),(267,2435208936549068742660),(268,65288230010875998231781426),(269,247725469846380563),(280,9445602261634725052569),(282,17114783846),(284,1031443075414007910),(286,9076626847212990832787),(287,866587347456169585243265957918),(292,2072812),(301,1053939631060721826),(302,819752450236145829),(304,75565427746763591828676732),(307,137450698916007),(309,15235047526),(316,869295345007591577),(318,106114751733918),(320,137451906744464),(327,32989040255012),(330,140750441873568),(347,7084369478953727197336),(349,16040943718),(355,77380661339757836670263398),(361,869295345208893593),(362,40877493286889463046032985057843683336),(365,16040452198),(380,2109620684733040819335873308164120),(386,1148518521703170199),(394,869289846644121754),(395,12953575568),(397,1126020316117876868),(398,1148524020133961894),(399,1153061707239137455),(400,140200686117008),(401,100617059221606),(406,140200551833744),(408,2435204423603391184900),(416,1148545463496523878),(420,887268507200036900),(424,2150185509078721687468452501299218),(425,89070240825411),(430,108312768168068),(431,109412279795844),(432,116009349562500),(433,124805442584708),(436,31435797948640151952490501),(437,1459208065542299652),(438,1459221259950268420),(440,1062975419899781222),(443,1022416628195565636),(447,1026932878649892996),(450,179226167279687),(451,1148555358027145318),(452,98530701312902803938115592),(453,1638599),(454,9445881498006969516134),(465,1071967224515027046),(466,2089281327771814240621441486815236),(467,9408902454660233035878),(477,1639370194458206284),(478,14942340130748496445506),(479,95118427398277),(480,112710814679172),(483,140203102093414),(484,1126024165750923366),(485,120407396147332),(487,1153061709117907046),(495,1153052362061488304),(497,15906521293),(498,3984965150914137309189),(500,15089733919009159716885),(505,3837377668281373466665),(506,15906676860),(507,140204712640614),(508,15772000358),(511,129757741351014),(512,1513254010118275088),(513,1513262256791060496),(521,1008921229187940496),(523,170158797841034074156605337934371743875076),(525,8052418699641302172931672040947716),(528,14462598670296438546457),(535,1108014716520022118),(542,2089328376143321533751472157024297),(544,436896994691325960),(549,3578997135614587117588),(569,1576312652513886238),(570,1576312102422495262),(575,123160269373598),(577,1062977070777794662),(583,1769541),(590,30529029805962833669799940),(593,9445881511200907837542),(596,77380661339757836468813926),(597,125905692598374),(598,8449590678241492107427),(606,15369650377),(607,125906229502054),(610,8634121187518869880996),(613,1144045712696500327),(614,125907571679334),(615,1148542163283918950),(616,1153061708111528038),(622,6789226070776260657254),(623,9445804952204587901030),(624,9445881494157000843366),(625,609136625364764877852272533606),(626,454892702778204165),(627,75566940379783685070979175),(628,1139536611417333862),(631,1144052856702607413),(639,1071965574308085862),(640,2760999),(641,9076870068531105128550),(642,8707894635969509474406),(643,855784545856962662),(644,7379400247656848228374),(647,1148526768912932966),(649,1148545463496261734),(653,1148553160681996390),(654,1135012669683114037),(656,1148542162075721830),(657,1148542163082330214),(662,110025089009753898154172492),(663,140203504844902),(665,1062975417483559014),(667,1148542163082354790),(668,77075773324007489383063655),(671,5192928279892960026539137587404870),(674,10872832132),(675,309515538592842564732845465625),(677,1062963875027189893),(680,201218077835310),(681,98531291685277654776594467),(683,1126000523767685264),(684,12953460894),(686,8412490009117648527492),(687,11879686302),(689,13221929093),(691,140200685863069),(695,631420753780200194819241025624),(717,17114325136),(719,869292046472790173),(724,2072732),(725,6383343651911002882180),(740,140754468946149),(744,17181941933),(750,1153061708313116862),(751,8707655931444424056965),(762,30225580640747787370250244),(763,12282405017),(764,1769950939722170372),(765,1787965338231652356),(766,14497194117),(767,1783468336479453200),(768,14794766178158820032578),(769,1842008533760098308),(770,1842015131635269648),(771,106114751766686),(772,1126035157645672580),(773,2535541388632694724605089060954128),(774,1751943139087859728),(775,1765453937969971216),(776,3187055),(777,1805986334616305680),(778,106114550341789),(779,950359038520238226),(780,2435123353312540377092),(781,14499618272979467206722),(782,3252501),(783,923333042776555660),(784,3350805),(785,3252503),(787,3350807),(788,106114550341785),(790,3219749),(793,3252519),(794,1148518521904537753),(795,3350823),(800,3350833),(801,1031419433430794380),(803,116010826244265),(804,89070240825423),(805,2804229396312455528452),(806,3252549),(809,3252551),(810,3285319),(811,15033401440),(813,32947139744651717431099458),(814,831925026319285443900576366608),(815,14610298737421724516418),(816,32040076413534073967444034),(817,1135012670756855861),(818,15053020595190753755202),(819,29017208394613596604317712),(821,900808995714924616),(822,94568872820868),(825,125908578541749),(828,972893530740859037),(830,9224434986983760363677),(832,139648849559684),(835,1026909785281298532),(837,3006759),(838,89070912028804),(839,108312969625746),(840,89070240825430),(841,95668317429913),(842,810737003167514676),(843,128657491828933),(844,106114483200141),(845,120408134361212),(846,137449759285395),(847,8707921654817823629452),(848,1144009973669503121),(849,8707732494287625265309),(850,9445881521099733975142),(851,125908242833554),(852,1044961021121560729),(853,1062975420302393508),(854,1008912432222281824),(855,1153061709118160998),(856,127558718398628),(857,140203101831270),(858,70125113998057619821215897),(866,729666712316706840),(869,125909316288644),(870,13423018073),(873,201218077835327),(882,864780198695960640),(885,128657491853468),(889,217903743633644973154847858692),(897,819744202422255670),(900,140200082071591),(904,15369576612),(911,1134996176338190460),(914,125909249630372),(918,129757741654118),(924,16778535071),(939,14698152093),(947,140754602614895),(958,65893098789592479042961548),(959,1148518521636069520),(960,108312365498509),(965,34088551882774),(967,1026913084486623269),(968,55617303037778584379998344),(972,62870636635070970534658181),(983,9371770241095262421124),(986,918838789199339667),(988,11879653534),(1006,125908578615497),(1007,15033630809),(1008,15034024025),(1009,3579060208551909056537),(1010,129757741859017),(1011,4058752127206357917737),(1013,11611168925),(1014,2877912777171883245584),(1016,9445804950009054306449),(1017,97311141642300),(1018,262470492037476332791580999684),(1019,32989040254996),(1020,1026915284316102803),(1021,8707655931444088512657),(1023,436884902144081945),(1024,454896551270432809),(1025,8560118005452541993105),(1027,90713736273973),(1028,463904850171019305),(1029,1153027620231028896),(1030,32988905807891),(1031,70125409069397757016703121),(1032,4058752127205888016406),(1034,1769619),(1035,139651399745625),(1036,9445777926758532939921),(1037,4058752127208773836841),(1039,14497235013),(1040,9076626847212990824594),(1041,262470492037476332792386404368),(1042,7416419880578258722952),(1043,8412440461270913384512),(1044,10335994003),(1045,15235481796),(1046,69218419556783805007446152),(1047,11879653440),(1048,7416370333286648807560),(1049,1794264),(1051,101167217844387),(1052,1031432627436093586),(1053,1026915284315185189),(1054,6789226070776596390038),(1055,30240126828564),(1056,499958389288804420),(1057,56631627382820),(1059,55617007930405251917725829),(1062,12148121763),(1064,70126146975197199200444552),(1065,17114259626),(1066,1135006073687121981),(1068,1107991623554752662),(1069,77078318979195461024882713),(1070,1859800),(1071,905311496300576904),(1072,828762948495548566),(1073,140200082071702),(1074,463904850170945558),(1076,815210913162109026),(1077,292766963275538441),(1078,137451235827885),(1079,12148121769),(1080,10537320595),(1081,1044961020786090148),(1082,1044961020786090153),(1083,125907571679401),(1084,1153051261073432752),(1085,9408893414473548931219),(1087,68725651243059),(1088,9445881511201578803369),(1089,3837319124235667931153),(1090,59380540940324),(1091,819750800968704165),(1094,1044945627757355141),(1095,129208187396292),(1096,137451705401495),(1097,9445881521099734106305),(1098,1044961022799323269),(1099,945857636909392019),(1100,2877980340512545292304),(1101,2877975831965115596816),(1102,68726725304380),(1103,4612172464368527048740),(1104,8707786537483153735837),(1105,125907840114851),(1106,9445795925764081000593),(1108,3246955742287815188500),(1109,128107199168677),(1111,15369412781),(1112,125909249663177),(1113,60480119693379),(1114,8264956591673263145056),(1115,60480052568134),(1116,1967611632577615003521228873080852),(1117,463926292795432998),(1118,391847256133091353),(1119,454893802491289620),(1120,1582191373794443236556237485244420),(1121,31133492715770148257153028),(1122,1130507972424163494),(1123,982962173850994471634034958354),(1125,16577659076),(1126,30240126844950),(1127,3246910701343672049672),(1129,123158725689496),(1133,15089873544343584096289),(1134,1751936541212688388),(1135,95118293147793),(1136,7748100940848622379049),(1137,1144024819492470930),(1138,10738704531),(1139,2089213),(1140,30239120105491),(1141,1144045712361414830),(1143,1053962173263970376),(1144,140202900865207),(1145,129208187396260),(1146,129207985578148),(1147,1004385735937810514),(1150,454896551404675113),(1151,68726725288027),(1153,680091924392255496),(1154,34088551882790),(1155,463904850171043881),(1156,1026915276597567525),(1157,26599578134324323885178919),(1161,1153061708850094270),(1162,15772139693),(1163,1071986469458567338),(1164,6789163013784072274065),(1166,828762947421708441),(1169,562985691106394132),(1170,1044961021390069924),(1171,3984965149811403948052),(1172,3984965149811873849380),(1174,1031417784297619619),(1175,1076417492459208742),(1177,6789181034780523896965),(1179,1112518865702125732),(1180,391843407506751513),(1181,14647012065089696374804),(1184,495453140528439334),(1185,14094540941),(1186,945868633502228650),(1187,1787965339506991108),(1188,9224480048271821783237),(1189,123158725328985),(1191,17047134361),(1192,122060489244826),(1194,1605715),(1195,128658230165701),(1197,57430765657768411845165206),(1198,1053965472738410592),(1200,2056408),(1201,128657491853398),(1202,1026943871617933408),(1205,13490487449),(1206,128657491853484),(1207,1053962173263904832),(1208,1053962173263806516),(1209,12953493673),(1210,3837107435809445978117),(1211,3579064689608527872017),(1213,463926291654434857),(1215,1053962173263822902),(1216,262470492148165809933201719312),(1217,486445391383273513),(1218,1053962173263708200),(1219,17249050688),(1220,53332220174368),(1222,17249050703),(1223,12953510069),(1225,3837251552646923583513),(1226,1008905833407086688),(1227,468400752277372933),(1228,396351403905458196),(1229,486445941138989091),(1230,436884902009765913),(1231,2097405),(1232,139104126992484),(1233,16846201029),(1234,1076452127142633570),(1235,1062975421308764229),(1238,292766964819157017),(1239,628905579811949209898700840990),(1240,3837377657284981891077),(1241,1062975419295498403),(1242,14610172622886114959385),(1243,30225580694790982898696196),(1244,31435318297265438485454873),(1245,3579064697305511960584),(1246,292766963879583761),(1247,2056421),(1248,3246847647099859902472),(1249,1819489437118480400),(1251,95118494507141),(1252,2109588495269298967992738181750792),(1253,1153061708850094302),(1254,31435871735624143372337174),(1255,486447590608248900),(1256,5922721126019523259307649279262724),(1257,499956736397221924),(1258,1153027619090071615),(1259,8707732492637753811089),(1260,1153061708313116735),(1261,1031423832014233746),(1264,3837386668332997222408),(1266,1769950941131726852),(1267,129203757678755),(1270,1135000025098584116),(1271,12282405033),(1272,137451705442451),(1274,1062962225491771532),(1275,25994561772653001140486148),(1276,9445881521099733590183),(1277,1744450650623804191919751550877700),(1278,436884902009823263),(1279,115462211403929),(1280,436884902143983641),(1281,4058752127208774099017),(1284,33249297426088779860983830),(1285,119989614167855545297838131),(1286,1026941124987101316),(1287,1482789),(1288,2545947952736230473752),(1289,4612172464368527310884),(1290,10256632915856673923093),(1291,1720389),(1292,15369699529),(1293,3984965149812410720297),(1294,4612172464368527310916),(1295,12961311746505595449669219843739615236),(1296,119990499580043686068912153),(1297,262472608284899501994368417808),(1298,436884902009708561),(1299,17614238560734473457059873700251623472),(1300,4611978786491718869033),(1301,980486293957030778804621639746),(1302,980486294547367123758996799548),(1303,68725987041340),(1304,14499438109750234103812),(1305,3247018808627530489881),(1306,1582191373794627758048966672064521),(1307,3800421132487614603289),(1308,1582191373794258791636246970105860),(1309,3800452665933491150870),(1310,1126035162478100684),(1311,23576451842971867531247632),(1312,270245118056128547),(1314,3800452665933491224649),(1315,12148088985),(1316,436900846807162889),(1318,1062975419295498339),(1320,140200014823574),(1321,923333042709495965),(1324,14647169694375189192722),(1325,91882088771732427979923472),(1326,3837377668281373466660),(1327,454917992216961065),(1328,468430992672432175),(1329,119687235224578136406892576),(1330,139648849444883),(1331,3579064711051554848799),(1332,8560081976655388672039),(1333,7416383844085396471847),(1334,68726658211900),(1335,454892702174224403),(1336,12953493657),(1337,8634085144973324542048),(1338,16845996156),(1339,3578997148809330630676),(1340,70125113957525223174865049),(1341,14094508231),(1342,257522055983544829412792107032),(1343,631424986976067842369496899746),(1344,70126146975193350909665413),(1345,1605779),(1346,1859780),(1347,127558718136453),(1348,70124486732196270763475077),(1349,8560118007651766509701),(1353,1153061708850118839),(1354,9298190421031528144920),(1355,1393962650317601929158577436860647036391145506),(1356,31435650374687562141933576),(1357,980486294547344605760859947068),(1359,3579082729848782200849),(1361,15235358919),(1362,1107991623554752678),(1363,9113754549483296104617),(1364,62871706564247692854304901),(1366,139653681987788),(1367,3837377684774920298501),(1368,2435123353312540377097),(1369,125909182521542),(1370,99517144965253),(1371,31435871735624143573909512),(1372,139649587871901),(1373,16980123821),(1374,9445764404414980137129),(1376,125909316739225),(1377,129757741654169),(1379,14899962013),(1380,120408067317917),(1381,14698127500),(1382,463901001746030614),(1383,1135006622973837436),(1384,14647012061240600338450),(1385,563005485268705340),(1387,137453651869853),(1388,14698397853),(1389,792729753295814796),(1390,3800358068347996520473),(1391,499957835841650704),(1392,3579064689608527888401),(1395,17114341546),(1396,918828892520923268),(1400,3800484190580187258921),(1401,905319193217540233),(1403,1153061705090981983),(1405,495452590638030889),(1406,1067479020399337619),(1407,1053967671761666148),(1410,1062975421308838021),(1411,140200484511891),(1414,8560226109437932511365),(1415,900805694293991495),(1416,163424407381515613989675089924),(1418,100615851286675),(1419,9297969753445880012840),(1420,1067472972145844310),(1422,396364600662204435),(1424,1031419433027993733),(1425,4021714505177285935108),(1426,59380608049219),(1427,1031443075883933894),(1429,3468384250458863558687),(1433,788225053888381068),(1434,99517413531801),(1436,2081021),(1438,2211045117290069552543043246432293),(1440,4058752127208773902383),(1442,68726658211932),(1443,328789163828871193),(1444,8032143720700791109189097545547836),(1445,549493036850831410),(1446,130299040931876),(1447,119858378547347),(1448,3837377660034230853640),(1450,14499438113599665651716),(1451,70126146975197199670255779),(1455,45633759518756),(1456,138004078985426),(1457,16846201048),(1458,418884799030812742),(1459,119990499580043686068953113),(1460,20771662145633617718882062355829112892),(1461,8634121187518869881037),(1462,92918933520408),(1463,2109620689871418346621656369348612),(1464,1026915281429946428),(1465,32039855021072293331976208),(1466,140200082071718),(1467,131403183644837),(1468,436897547668693017),(1470,1053954475742699653),(1471,135255702651090),(1472,15034212507),(1473,609124534778335603159515463830),(1474,20770769625516127530229560698988601360),(1477,292768064666460199),(1478,17047134377),(1479,463924643527991334),(1480,48384350642198),(1482,980486293957030770558150131772),(1485,1004385735937810502),(1486,8265006129069604143168),(1489,99516541018152),(1491,123159396810904),(1494,17115859162239356116218811026260541449),(1495,8560118005450527997989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462832,get4 s2462832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ce2dc80690365 0x90428f8acb12b9 0x1cfe394806d0bbe 0x1ca43f581490035) (w 0xa1c529873f0e8f 0xccc07786ef0e52 0x1cfc0df87468e7f 0xccc39480ef0dde)) (q (w 0x1d462888a788e7f 0x1d6a3afc0e310c5 0x6fc00d875f051e 0xc1c394819b0362) (w 0xccc39f86cf00aa 0x1b459941b18cae 0x166c583801b108e 0x1db639487eb1232))) (q (q (w 0x2c1c10e80530035 0x1e2c161830903b2 0x1bbc3f5876d0196 0x1b3c02a8729052e) (w 0x1db60d883330e7e 0x6040ec88bb0f7d 0x1db43ad832716ea 0xa1c0d887510f42)) (q (w 0x1cfc36780550e52 0x2cc30c41b18666 0xaa401281a10586 0x195c1838789051e) (w 0xb8c3ad81d9052e 0x1cfc36787c90362 0x24c34987988edb 0x8840968b330ad6)))) (q (q (q (w 0x6c029806d0bbe 0x1db437787eb160e 0xccc02a8729050e 0xb022b5c73f0d9e) (w 0xa5c14782a90106 0x1e242b583090107 0x1d6c32b83070f5a 0x1b3c3e481b105c6)) (q (w 0xb8c3ad88070e7e 0x195c18387c90362 0x2ada0d8c73f0d9e 0x1e8427987bf0fc2) (w 0x88401e805f0583 0x1b3c02a82870d66 0x21cc1b283330e7e 0x1ca40d881c10a1a))) (q (q (w 0x15ae1218728807b 0x15ac116837d0035 0x1434439853d050e 0x15ae39481b10382) (w 0x90a349c2e30ebd 0x15ac255869301b2 0x1cfc3678055050e 0x6c429e81c10666)) (q (w 0x2c1a01ec03d0e52 0x1d0a0d8c7fb0b36 0x1b3c394803d166a 0x52c098403d8e7e) (w 0x6c08f80a38146 0x15d20a5c7290fd6 0x14f4286824304ca 0x14c453942658382))))) (q (q (q (q (w 0x1ca435183150a86 0x14c43ab895c8ad7 0x6a39fc7290a86 0x15ac39f85df11ca) (w 0x1ca43f587710506 0xf84209403d807a 0x22945a684e08e7f 0xf601e86ee89c3)) (q (w 0x9de14282770125 0x1ed2142c0a50e7d 0x1b4033801b062e 0x1ca239fc7290fd6) (w 0x5dc13c46358c6a 0x5de394863500aa 0x1ca412588a10e7d 0x8de11b859e8c6b))) (q (q (w 0x8dc03686a3026d 0x181c56d42378e52 0x52c0e6816b0c2a 0x1ca434c89bf026e) (w 0x11b42ee87ce82d7 0xc242c4854f086a 0x35443282c31022 0x78427887bf0fbe)) (q (w 0x1d6c367803d0e1a 0x9c025459f8f92 0x6942788843107e 0xf4386838f0f5a) (w 0x283c421460781de 0x55c2a78afa8d33 0x152351c03d0e1a 0x232c21486a314e2)))) (q (q (q (w 0x181c3a1869906ca 0x1f243ad859f08aa 0xa2c17082308b3f 0x210a118c72900aa) (w 0x181e0d2848f891e 0xb7429c88b50565 0x8c430387430a73 0xf4386872908aa)) (q (w 0x1a8e03486ee8d33 0x1cfe37781110e8d 0x1ca432b83070e86 0xa6432547578ee2) (w 0x260c15383f30a56 0x4443a181a514de 0x1b3c3948747003a 0xf438684f10cae))) (q (q (w 0x1d1e1c787570dde 0xc4c1a7856b0ddd 0x1a643a387290516 0x7422cfc7c90b3e) (w 0x1c34024875b141e 0x1a662cf87a1007a 0x1b3c34c86a30f9d 0x1ca429c82308d33)) (q (w 0x2bc43df4539807a 0x1c3434c85390eb6 0x167c3d087c9007a 0x7441c8897a8a73) (w 0x134c3b3823083a3 0x1d6c02483910d9e 0x13c424c84b703a2 0x1e8429c8743034a)))))) (q (q (q (q (q (w 0xf438687c90b3e 0x134c1c187be8463 0x84c13685750a9e 0x6944c185270462) (w 0x13c40ae85390e86 0x1f2424c803d0e1a 0x1bba109c59f0f42 0x2572118c7290292)) (q (w 0x103c20283170636 0x2b04118828b0afa 0x164c25381cd0036 0xdcc3f28873111e) (w 0x8c6394853d0a16 0x199c2a780d31411 0x9b412780a10af2 0xe0c27a8b47041e))) (q (q (w 0x131a202c3fb0092 0xd94202819b1056 0x1241cd839907a6 0x14f43d686cf08b2) (w 0x1e841c187e10e52 0xf438684f50462 0xcac2ee44058426 0x15e4145855f00aa)) (q (w 0xd94236839507f6 0x16142a784c7148a 0x14f45c784d9092e 0x1e841c187e10e52) (w 0xf438684f50462 0x14fa278c4050426 0x157c2b28055065e 0x11ca197c7290516)))) (q (q (q (w 0x199c30283b30cf6 0x28242c28a450286 0x15e20a1c38309a6 0x50c2a78573065e) (w 0x1ca429e87ad07f6 0x8c43d083830fc2 0x764202821309ea 0x1c340f0875b03be)) (q (w 0xa141254143807a 0x125c269854f0af2 0x14f443984c7065e 0x1e841c187e10e52) (w 0x101410984f50462 0x13c40f0875b03b2 0x50a0efc03d0e1a 0x77c1b283951106))) (q (q (w 0x1e841c187e109e2 0xf438684f50462 0x5dc37741438426 0xf438681e10eb6) (w 0x10430c82aa82ef 0x2e3c10785870942 0x1d0c00d80b102ee 0x66c4ca81cd0372)) (q (w 0x1e8420280ef0286 0x1ca43c484f50462 0x84c257803d0e1a 0x50e0b586ee8083) (w 0x210a020c0410f7d 0x26d413a416b83a2 0x2d7a0bbc09d0c7a 0x4f40a284350416))))) (q (q (q (q (w 0xc1c2238b8501a6 0x2ac20e8c26f04e2 0xa9c15682990536 0x1f220efc3070416) (w 0x181c21687e106e6 0x5040a28107086a 0x16243ad8a5116ea 0xa9c14781d91136)) (q (w 0x1c3427a87ad041e 0x195c18387bf007a 0x2e3c1b28a4c8427 0x14f456187a10582) (w 0x66c10281a50f92 0x74436781df0426 0xd0c19f827104de 0x1e243b885f3060e))) (q (q (w 0x1c3439485b90f5a 0x1efc0208657007a 0x18d411b81d483a3 0x260c37785270fd6) (w 0xf438681430f92 0x50e394828b0542 0x56439489c70295 0x50c2f985b303a2)) (q (w 0x1bbc02086570b72 0x6c1b28a828083 0x21340cd81c91086 0xad402087430e52) (w 0x1f220a1c0410e86 0x1043a18143115e 0x268c0a540418e52 0xffc0e680090906)))) (q (q (q (w 0x1bbc39480410a7a 0x1ca4145856a8287 0x202c35687288297 0x1bbc394814b03a3) (w 0x8d4028875a8297 0x6941838055051e 0x1f24020803d0e1a 0x7563b886570286)) (q (w 0x175c0838b811051 0xec11a85b3084e 0x72400d8055083e 0x1d0c158884d056a) (w 0x52c020872903aa 0x6c20f8ba683ab 0x1ca442682b50392 0x3f40bb82d483bf))) (q (q (w 0x83c3ad826f03b2 0xc1c1478b6716a2 0x77c3a182f5034a 0x754367894b0092) (w 0x1e243d0814b0ee2 0x1f24020870d0f5a 0xf40a189650cae 0xa6414d864a83ab)) (q (w 0x297415382ad004e 0x195c183889f0a56 0x50c3e481a512ca 0x742102c03d0e1a) (w 0x1dc414586ef0ad6 0x754394838f040a 0x29ec16384a883a3 0x36c0e887430562))))))) (q (q (q (q (q (q (w 0x8d401d8157007a 0x1cfa0abc1d50082 0x1d0c394815700aa 0x10aa0a5c14b03a2) (w 0x21a20abc4270742 0x149c53d84cf092e 0x25943e481570aee 0x36c01d803d0286)) (q (w 0xe3c10287430082 0x55e0a585e90ee2 0x178400d81531051 0xad419682cb161a) (w 0x133c046859303fa 0x9ec2af857114f6 0xec01e8157051a 0xac402080db046a))) (q (q (w 0xe3c1028743109a 0x1ca40a585e90ee2 0x55c20f81f282af 0x8143a18729109a) (w 0x52c2f48771071e 0x83c384875a82af 0x1d0c0d2830711fa 0x1b3c0ef82f50092)) (q (w 0x259432b87c90e1a 0x55c3d0803d0286 0x7460a585e90ee2 0x7560d2830705f1) (w 0x17844ae82f71289 0x157c4148b810796 0x14bc2d980e1020e 0x72400d841f084e)))) (q (q (q (w 0x1d0c15a82b1109a 0x1e840e880ef03aa 0x8d42f4877102ae 0x1ca432b87890076) (w 0x25943e480410e1a 0xf60a5803d0286 0x15ac47289c70035 0x17cc14586ef0fd6)) (q (w 0xf4394814b0b72 0x2e7437f401b8cae 0xf62dc801b005e 0x1bda020c3510cb5) (w 0x152a01ec055007a 0x2ab403681438a86 0x24541fd8ad90a8a 0x122439887eb0292))) (q (q (w 0x1ffc18486f7028a 0xf40b28055060e 0x6220a5c01b089a 0x52455c8545077e) (w 0x1cc45c280950fd6 0xd0c3ff82510dee 0x1542268989060e 0x52c00d803d02ca)) (q (w 0xf602a86d70f2e 0x165453a837b0855 0x62420381428297 0xdec4e388d30e72) (w 0x91a0a1c14b00da 0x46c0c480ab0a62 0x8bc03689c7026a 0x1b45658143001e))))) (q (q (q (q (w 0x1cbc0a487eb0a8a 0x15601e8b3900aa 0xf4055c5a90de9 0x14c4556403d80aa) (w 0x1561438a530bbe 0x50e1fe84690915 0x2d220a4c679084d 0x1694305415794da)) (q (w 0x28941a185c504a2 0x11d20c4c1650ffe 0x45c26d80ff0862 0x9cc2a880790132) (w 0x19dc31f8689031a 0xef43fa88c31442 0x11a42338b950c02 0x20341a187ff04a2))) (q (q (w 0xc1c4c488b9018a 0x196a0e8c165089a 0x122c2a385a507ae 0xc1c0e885c70b8a) (w 0x74622681651312 0x46429885df06a5 0xf341e2871d0fd6 0x11a451541d58dc6)) (q (w 0x134a0efc98914c6 0x29120f9c3ed07e2 0x113c4dc41fd8886 0x84e27a81f2840b) (w 0x1ad2118c0131565 0x20b439142378522 0xa1c391424780be 0x11345bc4247848e)))) (q (q (q (w 0x5642b386e884f7 0x6c1f783eb0912 0x113413d876b0f76 0x8c400d82470d92) (w 0x136c27981d90f36 0x1c1c1f883ed03e6 0x13b40f942138426 0x10ca109c2130f62)) (q (w 0x8c61f783ed087e 0xfbc3cd81fd0f51 0x1f92123c2130b0a 0x1ec412387230a7a) (w 0x84e10984970932 0x10cc123c58503e5 0x81627e8204850b 0xa9a146c4430f51))) (q (q (w 0x255421942ab8b7e 0xb061f683ef0f52 0xa34163c39506ca 0xa361f683eb09fa) (w 0x1ea2165c4490581 0xfbc1f685890866 0xfb41f5839485ab 0xb2e16583650892)) (q (w 0x13e43d884ab0e45 0xa3438382130596 0x7d41e780928597 0xe2c1a0808d0b26) (w 0x1eec01d85e70fe2 0x1c1c1c782130402 0x7d6165801b051a 0x1922146c1c10a65)))))) (q (q (q (q (q (w 0xb2e00c8017001e 0xf62f185ed0079 0x16cc0bd8b810501 0x5fc2f48615063e) (w 0x114400d42818ace 0x5fe0bf801a85f3 0x6a18fc5eb0035 0x17b400d432d8bca)) (q (w 0xd46229801a865f 0x6a1d0c5f10035 0x5e400d417d82fa 0xef62f3801a82f3) (w 0x6a1dfc4090035 0x11e400d43f188ee 0x101623d801a87fb 0x6a203c40d0035))) (q (q (w 0x115c00d44098822 0x6160c2801a881b 0x6a0b9c1730035 0x5b400d417182e2) (w 0x61e0c3801a82db 0x6a0c1c1830035 0x123400d4411892a 0x114e248801a88a3)) (q (w 0x11fa00dc4930035 0x120420944578902 0x116624084588827 0xf223ac4810be5) (w 0x143443a403d8bde 0x11e604386a088ef 0x2daa11bc511046d 0x13dc037447b8786)))) (q (q (q (w 0x37e1f680de80df 0x6ca0f5c44503d5 0x9ec36441b38406 0x1732222c45505f2) (w 0x11fe3dd85a7131a 0x91e1f782471489 0x120627987a90886 0xa12246c4070af9)) (q (w 0x91a142c3ef07da 0xf1c3dd424789e6 0x13e41424247848e 0x1d542878706850b) (w 0xe6c06a87bb0092 0x1ec427c82850872 0x1b243cd838b048e 0x10ec1a882f90f52))) (q (q (w 0x91e1f783ed07d6 0x10cc1ca8415103d 0x110c1f783ed07d6 0x12461df84508737) (w 0x1146123840708a1 0xb2c4e584810469 0x91c24887bb1066 0x812123c4510f36)) (q (w 0x1092102c3ed07d6 0x20ac458442588c2 0x142c44784250596 0x1e6a165c2f906e6) (w 0xb2e12382cb03ea 0x1c8a0f9c49903e5 0x10140f9838d0abe 0xb2c3d884070f76))))) (q (q (q (q (w 0xe6c3cd4425848e 0x1d521cdc7a9084a 0x10e406a87bb0a1e 0x1e6c14282050e0e) (w 0xd4417c838b0d92 0xfb43d4839b0876 0x81616587b107de 0x174049814d0821)) (q (w 0x1a5a0a6c2f9048e 0xb6c0a683ad1066 0xeb2142c40705f2 0x9fc1fe814d0d2e) (w 0x91c142857b0f72 0x1eea0a6c40705f2 0xaec2bd87b9080a 0x1c1c3cd8407029a))) (q (q (w 0x13ac27d84f909da 0x91c16587b1040a 0x5341de87ba829b 0x8161c583c6829b) (w 0xe541b9879b09e6 0xdcc3cd84490f76 0x5341f683eb06ca 0x9fe21f8b72848f)) (q (w 0xebc03f807d00f6 0xb040a683b7076a 0x7ca123c247050b 0xa0437441f389da) (w 0x1eec0a6827b0ed6 0x9ec4b586c884f7 0x109c20a823084f7 0x1e6c267839f0f52)))) (q (q (q (w 0xfac0f983950f76 0x91c3d8814d07da 0x140a0f9c28506ca 0x10741b086970576) (w 0x8c61ba8591083e 0x25cc21384450ed5 0x13b4383879b0462 0x7cc27584fb09f2)) (q (w 0x7ce14282470f62 0x1ea406a82190d91 0xe7c0ec87550586 0xd04289852105aa) (w 0x5344c487bb02b2 0x84c0fa879b01b6 0xfcc2df848483eb 0x7d438384fb1436))) (q (q (w 0xfbc1f581f30e7a 0x1ec423f87b7029a 0x9fc1428365048e 0x1f41d783b5029a) (w 0x1ee1db807b00fe 0x1ba4090808f1051 0x9ac01b86490d2e 0x1ec1f783ed0426)) (q (w 0xdd40a687a9087e 0x13e4163407b84f6 0x1ec403d879b0892 0x5341f683eb048e) (w 0x64007854480f7 0x1ec44d407d802e 0x23e03d88c080ff 0x17fa0a6c07b0359)))))))) (q (q (q (q (q (q (q (w 0x1ec32f41ad80f6 0x7d603d860c83e7 0x183a040c07b0101 0x1ec309421380f6) (w 0x8c603d86048433 0x186a123c07b0cc9 0x1ec330427b80f6 0xa1603d865a84ff)) (q (w 0x2262160c07b1045 0x1ec51f42c780f6 0xb5603d8a268597 0x28e216dc07b143d) (w 0x1ec516439b80f6 0xeb603d8a9a873f 0x236a1d7c07b1469 0x1ec24e43b580f6))) (q (q (w 0xfae03d8b3c876f 0x26d21f6c07b0fd9 0x1ec21043ef80f6 0xe9603d83a487fb) (w 0x199a210c07b16dd 0x1ec3fa442580f6 0x111603d89808873 0x2da2228c07b1759)) (q (w 0x1ec54b446180f6 0x105e03d841688ff 0x22e221ec07b0879 0x1ec5c2448180f6) (w 0x12e03d804a8923 0x5da041c07b0105 0x1ec020417780f6 0x124e03d8b948083)))) (q (q (q (w 0x8d203dc07b02ad 0x10144ec41579086 0xef4136855f067a 0x127632681f2892b) (w 0x136e23484cf86d6 0x13c657489430269 0x19da27bc2350d49 0x23cc26245218caa)) (q (w 0x14ce1b9896a898b 0x24a29cc1930d1d 0x48c051424d849a 0x145c14240a38b6e) (w 0x2dc154453f87ba 0x2964258829b0b16 0x152e02e82208a8f 0x12322b2c5b30aad))) (q (q (w 0x21c209448d8a22 0xeaa008c011010f 0x16b42e443ab880e 0x5cc0c380928acf) (w 0x15c62af85788ad7 0x96a26fc03b09bd 0x16d417e82af106e 0xd3413e8739028e)) (q (w 0x291212dc2e50696 0x9f624c84171446 0xabe18480950749 0x1534204832109a1) (w 0xe9c01d83df0af6 0x13dc1e784568643 0x13de1f884f68a9b 0x130c2ba826911d5))))) (q (q (q (q (w 0x15ce18b82fe84d3 0x280a2bec17d0125 0xc341d7458589e6 0xcf2162c2c50586) (w 0x28940d6826f0616 0x2ae439843af93fa 0xa401382ac8b3f 0x41613d81048b4f)) (q (w 0xdfa2d4c25715bd 0x2c213842b05f2 0x17361c186f28b93 0x146628c85170b09) (w 0x13722ebc5a30b86 0x14c434f44dd80b2 0x5e420684108bc7 0x69c4ba45e5880e))) (q (q (w 0x8a430f8aac8bcf 0x51c30a812b0246 0x178a095cab9062a 0xf3408c868100da) (w 0x4663f5812b078a 0xafc06681db0bf1 0x154a095c9e516aa 0x3440d6808f0ca6)) (q (w 0x31441f41db81aa 0x46437b43158346 0x282c24945538e62 0x227c29482a714ba) (w 0x17ae4d085ce8bc7 0x6aa2f6c27113c1 0xf42e841ab807a 0x267a2e8c6db0a3a)))) (q (q (q (w 0x2aec395403d807a 0x96c36c45ef8ee6 0xbe01786e084b7 0x17c62068407164d) (w 0xaa2f9c32f133d 0xf6c1b6402b8a16 0x101c208436d8b86 0x2741f645ff85f2)) (q (w 0x181609d83ec8c03 0xd82303c0cb1199 0x5c4049460d883e 0xf5c1ca41718306) (w 0x151c1cf418387b6 0x11a42e185290bc6 0x2732307c5c509f2 0x184e221838309e6))) (q (q (w 0x16a64e685a91411 0xb32208c4090821 0x2d5c3dc80e5064a 0x2a2230ac2e303de) (w 0x2184049461b80a6 0x11e40864635824a 0x16407182e30d26 0xc942c882d0821b)) (q (w 0x218431a80930182 0x30608680e305c6 0x2e3c45d84a10be9 0x11e61928092821b) (w 0x1a4212bc2571621 0x24644238093107a 0x1bb41718861162a 0x1fac4e386908c6b)))))) (q (q (q (q (q (w 0x18d458a81030e4e 0x2b2c58c41038dda 0x17f40df85df0482 0x394348827700da) (w 0x1c9c31a8b150fd6 0x2a02081c1030dda 0x10341d542778526 0x66c1a4429380be)) (q (w 0x2a61c580a88693 0xeae289803b01b6 0xa4a289c2870ea1 0xc1443142938a22) (w 0x10dc2c08460860b 0x1fe4076885e8c6b 0x16e174805b02ea 0x3ac10188710385))) (q (q (w 0xcac2cd805b05e6 0x3ae03482b1068a 0xbfc0c9868f0859 0x3ac58385b301d6) (w 0x115c53f40ed8472 0xc0417f811b0326 0x71417941938b66 0x11540c9834501d6)) (q (w 0x1a415880ed05f2 0x6cc17940ed9592 0x1aec18c871b0367 0x2b2417c84550326) (w 0x1aea1a2c0690562 0x166c38d805b0366 0x1a4158832b0632 0x17645bb82fe80b7)))) (q (q (q (w 0x1cbc1a2823900b6 0x3b62d980ed133e 0x10b420f853905fd 0x1cc20d9c42712c2) (w 0x123c395423981da 0x8e611c819b0ce6 0x1cbc4cf811d01d5 0x1cc42d983450326)) (q (w 0x3ae11c82f91592 0x219402d8b070385 0x221429385cf0e5e 0x8d42c6819b0e56) (w 0x1cc42ce871901aa 0x1c9c22a86bb01d6 0x19b418c8b0680b7 0x7140dd81cf05e6))) (q (q (w 0x1154398859d00b6 0x1cc202dc0eb0562 0x232c395836502ae 0x66c075805b0ce6) (w 0x244133888680b7 0x1c640b580eb8a46 0x70c1c5873100d2 0x165c2ca841f0c2e)) (q (w 0x1c840cd872b084e 0x2054336411d80b6 0x47608e81bb039e 0x1a438c8af101d5) (w 0xe2c393872b0e42 0x70c30b85950b2e 0x16c39880eb883e 0x21ec347842a82af))))) (q (q (q (q (w 0x16cc11a851b070e 0x28cc17486ba82d7 0x5ac57883830df2 0x55c39880690e32) (w 0x47421d82b10e4e 0x16e02d87210e56 0x2dfa08eca171085 0x47c2784037806e)) (q (w 0x6ec0e7866d083e 0xef4357405b80b6 0x1c5c034873082af 0xc9c0cb40698db6) (w 0x6ee15a8716832f 0x124138813d00fd 0x16c15a41c584a2 0xad44f889da839f))) (q (q (w 0x87211cc7170db6 0x22418480590fe6 0x1c6c07e81f70302 0x95a0c0c6f905c6) (w 0x22ec1c18585163a 0x66c0d081810932 0x1c7415482a7004a 0x1be408184430572)) (q (w 0x95c2c2418180d2 0x55426e421d9176 0x87407e81f70112 0x161c14c829b155e) (w 0xb8c15c871d0302 0x1a437c810309f2 0x60601e866282ab 0x1a20aac06902aa)))) (q (q (q (w 0x1444446421d8302 0x209400981ef0cda 0x297212bc05f05c6 0x88c1d4819b06ca) (w 0xa6c2d38b228447 0xa9c52e89290532 0x95c288822284cf 0x1a4276801308aa)) (q (w 0x554390805f05c6 0x22210ec21d0df2 0x3f40fb81d31006 0xb8c0aa8721043a) (w 0x71c33641558df2 0x22402c80a710a2 0x200a044c2e3047a 0xb32053c6f905c6))) (q (q (w 0x7b20e3c86108f2 0x38c049866d036a 0x225405381c701ca 0x1be417180890b1e) (w 0x1cac28681550e56 0x1caa044c6f902aa 0x29e37c81550a1a 0x1d7c3bf82770cd9)) (q (w 0x2240f780a70e62 0x1be417181550e56 0x29e2868a868113 0x143421386b108b1) (w 0x39637c8089083e 0x3941de81331525 0xc9c05385450b66 0x39637c87310b3a))))))) (q (q (q (q (q (q (w 0x23c407284bb1505 0x1be40538545083e 0x107426240a78e62 0x29c25381b511e2) (w 0x29e39886f90a1a 0x203458882991481 0x1aec223872681cb 0x9545c541338112)) (q (w 0x94c19e415583ce 0x71e2a881b584b2 0x17e4318815509aa 0x126413381a90342) (w 0x1a14536838f09da 0x556183880d118e 0xc2404c890305ad 0xfbc1a1833f04e6))) (q (q (w 0x4cc04486bb0e36 0xef41c640998c7a 0x1ffc20387310267 0x55a0f6c26d04a2) (w 0xc2439881ef8b66 0x2640f6833d133a 0x231c0aa80fd03ee 0xae438e8307101a)) (q (w 0x1aec37c871b00d2 0x556053872b0112 0x5540f6c03d0e5d 0xf4034415580d2) (w 0x7644a081f6843b 0x298412a833c8447 0x143a12bc49909aa 0x88c04c82570716)))) (q (q (q (w 0x29b427c86f9038e 0x1c7440688c70d0a 0x1cbc33187310b3a 0x1cac0aa8721043a) (w 0x1a404486bb014e 0x233c19f40898e36 0x251c137817705b6 0x113c0248b470532)) (q (w 0x26f413382a70b4e 0x69438e818107e6 0x1a4044871b09f6 0x1c740c08a7c8133) (w 0x1a404484fb034a 0x9bc0bb40998132 0x1c7419f833d16ce 0x5560ff8304814f))) (q (q (w 0x2dd42ce820300a2 0x11a42008a6680a3 0x298c13781c50922 0xef42268165133a) (w 0x2d9c334873100a2 0xae438e80a7137a 0x80c15080ef05ea 0x1c6c03481810112)) (q (w 0xa12028c06903da 0x141428c838316ca 0x1cac38e852707ba 0x1732053c4430132) (w 0xa9c1e381a3033a 0x170c2c187310552 0x1c9c1c58443014e 0x1aec38e86db162a))))) (q (q (q (q (w 0x26402881810e56 0x29e0348089071e 0x20ac20e847b12d9 0xdcc22a87dd111e) (w 0x29c39041778a16 0x1aec04c872b02ee 0xe0c0c140a780a2 0x66c1ff87270886)) (q (w 0x16941538527050a 0x171443f85c70b46 0x1cac044871d09fa 0x29c03481810132) (w 0x2240bb87208113 0x26439580510d76 0x1b6a028c06903da 0x14602880698502))) (q (q (w 0x2261ed83d70739 0x2661d0817f0bfd 0x1562028c0510e61 0xe841a6834b02e6) (w 0x60627e8992814f 0x198a0c1c4f51035 0xa7c10d41ed8502 0x7c012820e83ff)) (q (w 0x168c2d281f2803f 0x7b60f687168437 0xbba10ecb8f0e4d 0x20bc100821f0642) (w 0x186441d80ef10b6 0x7640c680b30d66 0x16e438e89050f16 0x66c02887190542)))) (q (q (q (w 0xe2a111c3bd004a 0x65441d853705f2 0x1abc2c9859512c2 0xef411a82230612) (w 0x1c9c0f586ba8447 0x9de028871906a2 0x1c7439381eb0b99 0x1aea142c0510e32)) (q (w 0x2642f2871b10b6 0x2661de85b900a2 0xa140c6818f0439 0x286441d421d804a) (w 0x1c8204cc2f90132 0xef41118099043a 0x18640c6810c8133 0xe0c21e8b1d043b))) (q (q (w 0x14438c871d03d6 0x145c26a41eb804a 0x86c24985c3093e 0x18642fd80f10286) (w 0xa9c01281ff119a 0x1c6a111c4f3052e 0x1442dc885b0502 0x7ac39342858df2)) (q (w 0x1c6414b82a70132 0x2320f5c72100a2 0x20ec046c2010716 0x1caa14fc03b0d66) (w 0x16542d081950c1e 0x241418486af0b26 0x7ac11a829f03b2 0xa5c15380990e3a)))))) (q (q (q (q (q (w 0x7ae39080510e32 0x9438e82850c31 0x14438c82970552 0x16940a6807a850b) (w 0x2dc40d0860f14b2 0x7fc102872b1212 0xa5c38e82a9004a 0x1ee1c780510e32)) (q (w 0xef4100838b0945 0xa7e45d8726840b 0xe3c4828309040a 0xaa2102c0510e32) (w 0x814224807b0446 0x14438c82970e3a 0x1ee257883b0342 0x1b6a102c29f07ed))) (q (q (w 0x1cbc03d81ed83da 0xa844828309040a 0x7b203dc0510e32 0xa120f6c5b90542) (w 0xe0c22184370832 0x6840d281ed0e4e 0x81401d808c840b 0x236257883b071e)) (q (w 0x1cc2102c4430e4d 0x198c49186db03d6 0x1c6414b872f0e36 0x10f410e41eb80a2) (w 0x1fdc04c8b1d004a 0x1cc41e38383051e 0x3bc102871d0db6 0x1c641c7838b0e4e)))) (q (q (q (w 0x7b4398409980a2 0x266397809903db 0x1c74174843d0df1 0xac410ec0510e32) (w 0x272c23681fc8447 0x10542c8837912da 0xef4213842d1066 0x1cc41e3822306a2)) (q (w 0x1c9c10280990e2e 0x24a04cc38f0716 0xeac4fc81710822 0x44c37c8af1079e) (w 0x2584213885d0b22 0x14438c8351077a 0x64415a41138e4e 0x245c4b685fd0cda))) (q (q (w 0xeac048854d0ad2 0x217441985370682 0x14440a8961084e 0x88e11a803b0e2e) (w 0xf9c15a802d0ab9 0x15a4048891712da 0x14dc1a083ab0ada 0xec02885970846)) (q (w 0xdda016c717046a 0xb4215859906ca 0x16cc3958223046a 0x158c1bf402d8e2e) (w 0xb41e1841d0856 0x22aa016c7170716 0x1a3a111c3c3083a 0x16541d5842b0322))))) (q (q (q (q (w 0x1fe4111854d0b26 0x14425481bb046a 0x10ac55a8a0c8377 0x14dc2c985970a9a) (w 0x1c5c1c5802d0376 0x14ac010827c805b 0x12cc1cc88831082 0x191c2158365096e)) (q (w 0x7940f184d30df2 0x22ec1c18af1043a 0x1c74089802d0932 0x8141c780510e32) (w 0x1cac27c872f0e4e 0x8639887170132 0x232016c1ed0e5d 0x76436d86190166))) (q (q (w 0x940d0873100f6 0xa5c01687f7054e 0x1cbc04c872b0042 0x3bc02887190e3a) (w 0xb647387308043 0xe3c22c40218042 0x129c0ca407b8042 0x10741f884650796)) (q (w 0xcb442d408d8b62 0x1be413b831f0e36 0x1c9c0468235146e 0x8435d883300f6) (w 0x1ee1be80510e32 0x1cc2046c0d51475 0x1c5a03dc95700f6 0x1aca04cc41f0d4e)))) (q (q (q (w 0x233421b81d90706 0x1c6439380d50e62 0x26620a809900a2 0x8435d842b040a) (w 0x117c2e2407b80f6 0x8439041138b16 0x16c18481b2832b 0x109202dc717056a)) (q (w 0x74c21741b38142 0x1a3c0c88a19001a 0x10b420e86970b22 0x210c1508815084e) (w 0x1cac21683650336 0x8c080400d9432 0x20a011c36b004e 0x12f20ddc33b0672))) (q (q (w 0x1ec39041d3883a 0xb120e9c3cd03a6 0x219407f81e10616 0x35429d83710df2) (w 0x1aec4b6885b02ca 0x1c742858177111e 0x1c9c398837303a6 0x5de0288719005a)) (q (w 0x74e11c8309039d 0xb4199866310aa 0x216c37c41ed8db6 0xc2411c873116ce) (w 0x50c0f687ff0926 0x14542da86bb02ca 0x5dc390807b0042 0xb439780510e3a))))))))) (q (q (q (q (q (q (q (q (w 0x5de21f87268287 0x14cc0ca41438286 0x88e17c8a18843b 0x26435d41438286) (w 0x8740a18721040a 0x14bc51b85f48133 0x23343988025031a 0x1c74406828f0fee)) (q (w 0x1ec2da81ed095e 0x1c9c06a81430e42 0x26402887190d76 0x74c38b4099843a) (w 0x1c8403d85b50132 0x1cc203dc6db0286 0x17fa04cc30902ae 0x101c1de888102e2))) (q (q (w 0x93c04e86048287 0x24143c5833d067e 0x73c38b885511fa 0xb436d807b0e56) (w 0x64a0e7c0510e32 0x26411a82b515b2 0x2b7c47e8afb0e2e 0xc2436d872b07da)) (q (w 0x1cc42d9830b061a 0x1cbc03d8b71039e 0x64e0288719005a 0x29640068a6903fd) (w 0x77c02d87f7051e 0x14440a1845500be 0x1cac38e80210e42 0xce4136807b16e2)))) (q (q (q (w 0x9c437c885b0d76 0x1c640e787310326 0xb439786db00a2 0x1aec2f28194801b) (w 0x9ec16a83fd077a 0x17142e385a50a56 0xc2c36d872b0e3a 0x1ec5b881cf0e62)) (q (w 0xb4397800d0686 0x1c5a010c0510e32 0x1c840f58af11746 0xef404c85ff0e4e) (w 0x1b6c03d872b0666 0x5640e787310b66 0x1c64016800d0686 0x119c16a405b80a2))) (q (q (w 0x34010805b08d2 0x1cbc03d871d16e2 0x360288719005a 0x8d40b580ed01d5) (w 0xad40cd81c303ae 0x3442a833513e2 0x73c18487310b66 0x1cac01680510e32)) (q (w 0x1792006c6db00f6 0x1c9c22386bb077a 0x3410287210db6 0x36398800d02ee) (w 0x1cc2010c6ab0855 0x36006871b00d2 0x115a016c0d51599 0x76a028c46302a6))))) (q (q (q (q (w 0x9640cf82c3000e 0x194409585f913ca 0x2bec4bd88e9070a 0xeda02dc4fb03c2) (w 0x30c50984b508d2 0xe8c0544069854a 0x1ee13581f901fa 0x1d6204cc16d0af9)) (q (w 0x9540f340a98b3a 0x3b612c8b4081d7 0x4ae0af81670425 0x320a1c55f0ef9) (w 0x16cc44941538516 0x6e0b8801a82d7 0x15fc2c0890b171d 0x25a0bbc3830886))) (q (q (w 0x11c45954097813e 0x64e0e0800c813f 0x64007801706bd 0x67e0dc800c832b) (w 0x159a0dcc4cd0019 0x143455341c1865e 0x6e203801a839f 0x3205fc0bf0855)) (q (w 0x14f400641d39032 0x77e437800c83af 0x320f5c3070b85 0x66c2a541cb8396) (w 0x320f6c51109c2 0x2bec3688205915e 0x8760ff89fa8427 0x14f43f58b050d89)))) (q (q (q (w 0x8e600686b70172 0x93e00f81ff0c31 0x32c0c184970471 0x1af44838acd0612) (w 0x128430c42138426 0xaa40598183003e 0xa5c0f084f5159a 0x84c57d86d08473)) (q (w 0x2724128808e8427 0x9de07980f1003e 0x9f656e899713ed 0x2bec40880d50f81) (w 0xa1610981e109ea 0x17e4118801f12ed 0x1f1214fc6510cb2 0x270a0e0c2850382))) (q (q (w 0xa941b642e98102 0x2374327862b035e 0x22a41ce801f0c06 0xc16024809d0142) (w 0x9dc17483391151 0x78427a806f060a 0x2702182c25101a2 0x17e4118803f003e)) (q (w 0xc141c286510cb2 0x78413e825101a2 0xac366430589ea 0x12841c083050876) (w 0x60c26c87e70afe 0x80c47488111166 0xa1425781e109ea 0x2042015c2130382)))))) (q (q (q (q (q (w 0x7060f084f501aa 0x15fc14284af0609 0x23a40c184a10fce 0x704015844d09b2) (w 0x13d440882131166 0x29dc174430583c2 0x9de12880d104ee 0x9dc18fc9a71531)) (q (w 0x1bc0cd830507ea 0x94414f83850092 0x34424b84a104fa 0x22cc0c184d90fce) (w 0x78427a88e91022 0x704015844d050a 0x239c3ea402b8426 0xc1c11c41c195f6))) (q (q (w 0x22cc109c02b01de 0xf74160423989ea 0x170c51785c5144a 0x18ac04a81f484ef) (w 0x8a408d81af0126 0x1bc4006820d132e 0x9dc19a830105fe 0xc2c3ea85b30472)) (q (w 0x78440881411166 0x60c24f84a10afe 0x1f4c27a87e70612 0x1bc20e0cafb0382) (w 0x8e63ea87730502 0x172a0e0cafb0382 0x154a13bc5ad130e 0x13d43f383090ade)))) (q (q (q (w 0x20a2140c1c10a7a 0x131c3468957024e 0xa04117822d160a 0x32c017828b0486) (w 0x125c0f084f51022 0x340e0853d0306 0x1c12882e88503 0x9dc1404285841a)) (q (w 0x50429e82850336 0x13d43f381e11022 0x12220e0c00d0382 0x14841c2423f847e) (w 0x17b404d8047047e 0x41c989d0808f 0x196411f80dd070a 0x8c433b86250c5e))) (q (q (w 0x78402382190102 0x265c31681ae8003 0x419c812b041a 0x17ea000c30b03c2) (w 0x265c1d782a903fe 0x842040c1bb066e 0x2cc1c987f7066a 0x196411f80dd070a)) (q (w 0x86411886770c4a 0x78427a8081008e 0x3bc000830b0282 0x136457d88b30056) (w 0x161c0f088110282 0x1f9c0e081830942 0x29240d6400189ea 0x11e4cb82110bf6))))) (q (q (q (q (w 0x9c419c81f500c1 0x10f406b8431008e 0x12840e0830b0002 0x60c26c87e70282) (w 0x78427a88111166 0x1f04392879e8003 0x66c0c18afb092e 0x10fc0f084f5041a)) (q (w 0x8c413880010892 0xe1432c830d0616 0x13640008449087e 0x13d43f381e109ea) (w 0x18627a87e6808f 0xb9c15980e90851 0x20fc0cd87248103 0x1e7c1b980810e82))) (q (q (w 0x11c21d87c10ede 0x2cc058849715f6 0xe1432c862701ba 0xac077844909b2) (w 0x421f81830b0e 0x60f084f51022 0x12a023c4ad0019 0x3200fc1a5003e)) (q (w 0xe0c26c404b8a82 0x26e3a0873b0103 0x1f4a06bc0010be5 0x10342038afb164e) (w 0x35c3e280810f4a 0x401581e109ea 0x209c40540d78026 0xe84000802b0ee6)))) (q (q (q (w 0x2bec18482130ee6 0x101c59389071166 0x401584f5081a 0x3a61de87a681bb) (w 0x784040877b0425 0x2754483412b89ea 0x4ac3b4818501d2 0x427a81e10102)) (q (w 0x37600680dd0056 0xa9c3fb81a30439 0xe8440540e9852e 0x3a4183876f030a) (w 0x241c0c183090942 0x401580ef03c2 0x4c06e800d0f0a 0x2bec3e040d781ae))) (q (q (w 0x37606b8741040a 0x78427a85f10135 0x35c00980010056 0x2bcc087409b840a) (w 0x8a40b8801b080a 0x16cc00680cb05fe 0x10343ea83bd1022 0x18457d83090f46)) (q (w 0x13d406e80810136 0x6e000802b03c2 0x1bb2015c59f0ded 0x1f6a030c6b701aa) (w 0x45c4e4409b9672 0xd6c26b40438086 0x52400640d786ae 0x16e42a984ee81bb))))))) (q (q (q (q (q (q (w 0x43e120800c81d3 0x7e0f0801f117d 0x2dc063c621018d 0x16f41b5858b0c9e) (w 0x2214133802707b6 0x13b424c883f1086 0x76441840b7852e 0x1b0c06b877b00be)) (q (w 0x41445b41178e02 0x151c0f283850b4a 0x186424981ff0ca6 0x7c21f852b022e) (w 0x6a40d0819b001a 0x113405b82a514da 0x136a00fc4ed0892 0x171c25988ff164a))) (q (q (w 0x12641528a6d003e 0x113405b81a909da 0x8a4006401f8892 0x41618c834a816f) (w 0x32056c1d90159 0xa1c00641178512 0x5260e6800c8257 0x320b8c1c90019)) (q (w 0x6fc0064183836e 0x6de2a1800c835f 0x320ddc5310019 0x90c00641bf8496) (w 0x7262a4800c8383 0x32035c06b0019 0x1cc006407180e2 0x736122800c80e7)))) (q (q (q (w 0x320fac2830019 0x1b40064213845a 0x87629a800c80db 0x32114c22f0019) (w 0x8ac006422d8476 0x196032800c8457 0x32033c0670019 0x2134006422f8aae)) (q (w 0x8ee436800c8463 0x3211fc8a10019 0x2454006424191be 0x9162af800c8487) (w 0x32125c2790019 0x251400642778ff6 0xa062d5800c84f3 0x32141c95b0019))) (q (q (w 0x202c006428593ae 0xa26529800c850f 0x32145ca8b0019 0x24cc00642a59146) (w 0xb9e554800c8567 0x32182c7eb0019 0x12ac00643218c3e 0xcbe492800c865b)) (q (w 0x3219bc6430019 0x19f400643399642 0xd06274800c8677 0x32088c1110019) (w 0x7ec00643458bbe 0xd2e43b800c83f7 0x321a6c4770019 0xcc00643519666))))) (q (q (q (q (w 0x986130800c8067 0x320dec1bd0019 0x2bf4006435b957a 0xdb634d800c86d7) (w 0x321b8c9c70019 0xfe40064377897e 0x7c60f8800c8703 0x32146c28d0019)) (q (w 0x6c4006426584ca 0x5460a8800c8363 0x3202ac0550019 0x1594006416f82de) (w 0xe3626f800c870f 0x321c9c4950019 0x2d3c00641ab8356 0x15e02b800c8747))) (q (q (w 0x321d4cb050019 0x46400643ab8ae2 0xede289800c8233 0x321e6c61b0019) (w 0x73c00641438286 0x73e0c1868e801b 0x43a1e7c0a30745 0x183212fc26304be)) (q (w 0x1834213426382e2 0x8c413182b487b7 0x5c40c1860c84c7 0x1d603a81cc8307) (w 0x27fa1fac2630855 0xd86335836106ba 0x10242d7859b0bb1 0x15541c981bb0af2)))) (q (q (q (w 0x298430043f7860e 0x1774184833d067e 0x8ac0498139080a 0x80c1fb858f0a4a) (w 0x15d4203840902ba 0x15540dd83930af2 0x1d4a115c3070b5e 0x1afc05485850526)) (q (w 0x4ec308878b0aa2 0x9cc1f6863902b6 0xfe604e859d0406 0x100638080830df9) (w 0x149c2bc84090b35 0x29841fc84011306 0x175419e833f0726 0xef424c84ed0612))) (q (q (w 0xf9a206c0130b3a 0x2b5c4bf83bf00e6 0xfcc29383650dbe 0xfe42008a291306) (w 0x8ac19e833f14c2 0x16342578499077a 0x29b420680130b3a 0x23821fcc30709da)) (q (w 0x91411f440189da 0xc044c2811b036e 0xa3c36c819b15ae 0xa0211fc3070dfa) (w 0x6c41a282ff0236 0x11fa0d8c30104ee 0x1264276829702ee 0x1b9c37686df02ef)))))) (q (q (q (q (q (w 0x105c57b843284ef 0x13b422183830b0a 0x269410f42818932 0xa4c28882ef0af6) (w 0x114a149c2a1080e 0x174c2ad82770132 0x16741de830714da 0xfc40db807c868b)) (q (w 0xef41a285dd0af2 0x25fc0bb866a868b 0x6400b8963001e 0x15840d88276801f) (w 0x4c0cd8293068a 0x8fc09581a10666 0x16342ce85910802 0xc1c536840d07f2))) (q (q (w 0x12bc24c83bd0456 0xfc4007401789da 0xd141df80170bba 0xccc0cd81a10526) (w 0x8fc09583f90026 0x29b420685910802 0x8ac2c6859d060e 0x13b424c84af077a)) (q (w 0x2d4140864a801f 0x2a429585a70532 0x221442182ad054e 0x29b4206800f051e) (w 0x37a007c3bd060e 0xcfc07f813d137a 0x13541fe839101ca 0x113c2c28257116e)))) (q (q (q (w 0x1a1430c8267038e 0xa6405a89470bf2 0xab415383550b4e 0x29b424c828f1086) (w 0x1352009c4ed060e 0x296a00bc6d301d6 0xcf419f8a61013a 0x1a143188017013b)) (q (w 0xa6c4a385f90c7a 0x6840d4849909da 0x126404e40a9834a 0xf6410d409d89da) (w 0x126425985c70b86 0x53c0cb40b589da 0x11f404940df8602 0x17642ed807d0ab6))) (q (q (w 0x8a40e640eb9226 0x25220a7c2450376 0x49e4d18829024e 0x4ba0bbc8eb0aed) (w 0x2b4c10d41978242 0x61c14a41b1875a 0x231c0d84187862e 0x90c56c807c838f)) (q (w 0x71e40681c6839b 0x167c182869d06b9 0x1bdc216896106ea 0x8a607788170876) (w 0x4044cc804507d9 0xc82022c2511152 0x26403e80b700e6 0x167c1218ad902da))))) (q (q (q (q (w 0x40619f83090dee 0x40608085530ef1 0x19720b6c0b70381 0xebc2348145038a) (w 0x2d9c30581ad0cd2 0xd0c3ff826f04e2 0x1e5c51785530ef2 0x8a608082290136)) (q (w 0xde4134880f0825 0xd340c9835b03ae 0x9b43ea850d0696 0xccc1a181c708ea) (w 0x1f6c11487150f2e 0x15da080c1011672 0xa140e084130996 0x75c196837911ea))) (q (q (w 0x1434148834d0326 0x46608c87788453 0x26a080c6f70202 0xe8a080c10101d2) (w 0xfd40e785c90786 0x1d2c10282b504c6 0x1d2a0e7c6f70202 0x179a115c101040a)) (q (w 0x16e27d805b03c2 0x119c243846f0f8d 0x73c2268b390fb6 0x26bc4d88420847f) (w 0x263c15a87790336 0x35406780d30ec6 0x1112067cb8d0e2a 0x33c57080ff0092)))) (q (q (q (w 0x1e5c24483f506ca 0xfd2067cb8d0e2a 0x32411880b111c6 0x3fc024803f0f4e) (w 0x18745c6871501f6 0x3263a5879703e6 0x44418480b90d01 0x26bc37b8a010462)) (q (w 0x1de205ccb8d0e2a 0x3543b180b9131e 0x13ec3e380cf08e2 0x113411f80c90196) (w 0x1d2c5c68715039e 0x8ac3ea40b98202 0xd941fa40b98172 0x1f5427d8529139e))) (q (q (w 0x1d2c5c687150456 0x12c12440c98202 0x12c06487da8097 0x1f5427d8a1c8193) (w 0x122c1eb83d30456 0x11345c6871508d2 0x2e4080874b039e 0x11a05cc09b0192)) (q (w 0x5640154047833e 0x142c209402b8172 0x15d40df83e1014a 0x75c2f481530af2) (w 0x42a782b70396 0x80c07783770396 0x2d9c1d740b98572 0x168c2e140c9860e)))))))) (q (q (q (q (q (q (w 0x28940da853f15be 0x35c5178189135a 0xe92067c4f503c2 0x944db8335053a) (w 0x60456e88a90bda 0x33c388873b0092 0x2e425781650192 0x23a427a80d70056)) (q (w 0xba064c44d03c2 0x32400040cf8b72 0x32606781d707fe 0x1c01f81db0589) (w 0x35c03789d3041e 0x40600084f503c2 0xde4043c0870aed 0x120c396825d110e))) (q (q (w 0x40401d86b30012 0x80c06780c90336 0x32601581d70572 0x1b9a067c009074d) (w 0x24dc0b540038006 0x6041ce819b06ca 0xfec28580030092 0x7842a785790aea)) (q (w 0x54c067800109ea 0x2e417880c90bd2 0x80c01580ef03ae 0x412001c44d0572) (w 0xae410180ef05e2 0x76c518863a8173 0x1c106803f04ea 0x78406b89d3041e)))) (q (q (q (w 0x514228400789ea 0x9f406a843510ca 0x35c01f820b136e 0x135c14e858911d2) (w 0x2b8201fc1e10b0e 0xa7c174838501aa 0xfc4dd821104a6 0x35c2c3829d09ae)) (q (w 0x10a01fc1e111d2 0x1774163815908da 0xc240a08259069e 0xccc01f88090586) (w 0x2e4150854f03c2 0x40a9802b0bd2 0x104a01fc44d09ea 0xba42bd83df012a))) (q (q (w 0x2b740ae89bb04a6 0x784101838f0092 0xfc00340438a9e 0xccc22680010086) (w 0x60a9802b0bd2 0x401d823502d5 0x6001802b0bd2 0x171c2d183eb054d)) (q (w 0x10a2001c5c510fe 0x2b9c07440078306 0x3a201fc629016e 0xfc0a9834f0bd2) (w 0xfc18c80e8807f 0x10e05b82fe807f 0xc2418989070dbd 0x67414c82a68173))))) (q (q (q (q (w 0x33e095848c8193 0x1472080c2350ded 0xefc1d5403f807e 0x16c43758405036e) (w 0xec35784d10bba 0x4240574105877a 0x102c1b280070216 0x125c3758093096e)) (q (w 0x16641e580b7045a 0xad40cd830105fe 0x44434680e1048a 0x42e2d986f6815f) (w 0xbdc1e582790dd5 0x1c083815d9052 0x2bc24b84b706ca 0x384122810b0b32))) (q (q (w 0xad4131868d0336 0x40417983810222 0x13ec10182b10572 0x572003c3770de2) (w 0x98c19282c9048a 0x15da057c1110d1a 0x1b9c1e480db0072 0x9e40c0840b05f6)) (q (w 0xc8c12281d90126 0x3f405e812505ae 0x98c1f182b50336 0xe408583008073) (w 0x1bac2db831a8073 0x44434680af0072 0x1b7c16e86b70702 0x1b62003c2b1000e)))) (q (q (q (w 0x1e118800703be 0x1e3c01cc1d707fd 0x7e436f828f015f 0x12c109851d0332) (w 0x1c36e81f104d6 0x3bc17a882081c3 0x1b7c55780fd0c32 0x13ec1338a5f0536)) (q (w 0x1bc4153828f055a 0x644025819f0a3a 0x5437180e10336 0x1b740f886d90316) (w 0x6ac36e40e1800e 0x80c0574107800e 0x2be0cd80070dba 0x1bdc2d082350b31))) (q (q (w 0x1bd428e860d0b86 0xa341a088950a4e 0x1c36e803503ba 0x7a40ff412581c2) (w 0x7ba0aec63314b2 0x1bd40e386f7064e 0x87c17186b70096 0x7dc0cd82010256)) (q (w 0x1bc42e886e30db2 0x1b8400386dd0072 0x6c20b5c0af0336 0xc2c0d0810502ba) (w 0x20c37b86f10612 0x2bc36c86e3024a 0x1c36e86e10fee 0x41601e86f4815f)))))) (q (q (q (q (w 0x1b7c00386dd015e 0x1c36e85d102d6 0x16641d4860c815f 0x160c2e189bf0a4e) (w 0x41c37a851d054e 0x2bc08080e1006a 0xefa083c0070dba 0x1c44a383e70362)) (q (w 0x1834375801d06f6 0x170c29386e3083a 0x143c23a401d8b06 0x4ac53d887905f2) (w 0x13ec27c86d90dce 0x109c215836514ba 0x170c1c08527003a 0xa9c14785830dbe))) (q (q (w 0x2bc07085b9060e 0x1bc400386dd0dc2 0x181a003c0ab020e 0x2c42fa812703c6) (w 0x942cb84a706c6 0xa3c3fb84c306fa 0x1744286834d001a 0x12bc00386e303ae)) (q (w 0x81436e81930406 0x1b345878634803b 0x1bd406580e30dda 0x12bc371803d024e) (w 0xd8c22d86e709e6 0x255c1be8597094e 0x23d41a6800d0986 0xd2c0eb85d10a1a)))) (q (q (q (w 0x81436e8193000e 0x93a006c01d0dbe 0x23a00ec7f703c2 0x6740d1824f137a) (w 0x7840418acd0616 0x9627a87f7051e 0x24ea038c15b0921 0x6b42d48623142a)) (q (w 0x4ec09f8508811f 0x2c3c22185d7011e 0x1adc56186e70dda 0x9bc13881d700e2) (w 0x9427a833f067a 0x1b84003800d0db2 0x504284408f8dc6 0x1b9c3768443028a))) (q (w 0x2ae0eb8ac300fe 0xbd437b815516e9 0x1bb2057c2a1000e 0x1b9c12c82550102) (w 0x13d40578ac30156 0x1b8400380250dbe 0x1b64082808f0dc6 0x12c1d7001a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7121006215735313506329),(1,309512818435952448323109429289),(3,12886179942),(4,15638241382),(6,125906967666844),(7,631424075817055088270878711861),(8,628945781908712744723743039585),(9,4612149944718706778148),(11,60818144098058098976735078722750971938),(12,128657491853475),(13,60480052191273),(14,2109625634377356393084489197436952),(15,309516143387879346411172962325),(16,129757741613220),(17,97926238358055094761816089),(18,8449473562653363707920),(21,2080793),(22,3800421122591875735577),(23,1135012665723715625),(25,882798445429096581),(26,15369789542),(27,135255702519910),(28,15369273446),(29,17114718310),(30,2072629),(31,9297861658812512444469),(32,269902968419188930727979032594),(33,16778772655),(34,26599061539910320144982036),(35,125908712718499),(37,253),(38,17281708413190526589696146536373886992),(40,14966546529),(42,9371927867082958676101),(43,110512261275781),(45,255046176642897882154669514777),(48,85772107964439),(49,4056937535863762914958918949142660),(50,9731940485),(51,10537279629),(52,170159130148033020083452690353982858764292),(53,13758505101),(54,10537246853),(55,3800358072196287201305),(56,2535464628188644617500903119986704),(57,13758603405),(58,584369360253519451893135442052),(59,9076870068534930620518),(61,130854165962854),(62,15705260236),(63,283756466425544720),(65,2435262985794327339061),(67,589330793883406368461481697377),(68,4021858630813608386568),(69,9076870068534930358374),(70,31133308239327159508197401),(72,100067035119783),(73,11678236816),(75,3837319124235667644433),(76,95668317429856),(77,2080892),(78,752698677451901354793912148005),(79,3579064714901120868383),(81,1794205),(83,106115624271968),(84,17614360282423149048046542276857847845),(86,8560230603689764724775),(90,119688268314312107067195452),(91,1433771),(92,7121303485749534302249),(93,819750800901554279),(95,13154607251),(96,100616656593043),(99,1841985443143499780),(100,32988905938979),(103,1153051260469190752),(107,57181517406246),(108,100067035111527),(109,15638012006),(110,14497071261),(111,631424986975923723332861755495),(114,1338787602968178620470389259837444),(115,63475874371180876157657220),(116,139646365835317),(117,77380661420849019517124752),(118,468430992672546863),(122,26900997842411247316148249),(126,16577388646),(128,16577167462),(129,100616656592982),(130,10469998645),(133,2056348),(134,2089303612808289068183989728198660),(135,96768433094796),(136,1482885),(137,4612235511464104263730),(138,7969898764533436194961),(139,12953460881),(140,17046937664),(142,115455633956900),(149,1450153),(150,87421711753356),(153,9408776336827094974560),(158,396351403905458184),(161,8043591157540055138444),(164,15369281669),(165,16845414524),(166,20771398479256600140790525060318380036),(167,129203623411852),(168,16779002019),(169,1581233),(171,1148555356684468320),(182,129754184671396),(183,140750441873561),(184,12148056197),(185,106113677910112),(187,628944875140651142094492401838),(188,88521223381088),(190,88521223315552),(191,106113677893728),(193,14161453221),(194,106113677860960),(195,1153027620298227808),(201,15369314469),(202,128657491853511),(203,986376289861656716),(207,15369281699),(213,16980418613),(214,217706389553168),(215,11342749829),(216,14610384311863233495100),(217,3542139695506781487134),(218,61027257909295),(219,1941709),(220,15369576550),(221,1941739),(222,105565331562648),(223,129754184581260),(224,129754184630436),(225,99516876472360),(226,217899512208795381413552922649),(227,309515538777255961724656721945),(228,15906676941),(229,15369412773),(230,13691764893),(232,2535563674878206124311999018237977),(233,1153049063324942481),(234,129204428808259),(235,1941733),(239,1482921),(245,563017030878896181),(246,633902376551498977443769884773),(250,12953460905),(251,100616656707686),(252,100616522457190),(253,10537353340),(254,463922444504809545),(255,30239120072723),(256,15637749862),(258,1876149),(259,10846928735012479344649),(265,1400995),(266,105014568083509),(267,2435208936549068742660),(268,220455168622608),(269,1783494180170465346),(270,15906726117),(273,15369576544),(276,76775239055140751257346145),(279,137451235680400),(280,1482915),(282,17114783846),(283,905329639316308121),(284,15301640256),(285,16778715311),(286,9076626847212990832787),(288,10537345169),(289,1925310),(290,1450142),(291,1837526928123854914),(293,106115154313369),(294,10604380207),(301,9445602264933125554216),(302,819752450236145829),(303,105015105847436),(304,9224295379242528579708),(305,1728693),(306,1153047410500821161),(307,3837377670480396722212),(315,33234391679445836526687607754588594210),(317,1769972933713297474),(319,3911142140323983622210),(321,7010591510958058045590),(323,140750441922720),(324,112711284588701),(325,1044936279962296453),(327,32989040255012),(338,15369609379),(341,4612176961917619159076),(343,472936922368302842318548049924),(345,828755251309977733),(349,16040943718),(352,32039854976030799500132368),(355,288265013855240208),(357,2398360486598624477200),(361,869295345208893593),(362,2150175605558333572413412910489648),(365,1338787602665688857101006006255620),(371,7674768866606102749317),(380,14564270176),(386,1335453),(394,247727119315181573),(398,1148524020133961894),(399,39216871107052722036145141128234147848),(406,15369314406),(407,127558718431396),(408,2435204423603391184900),(411,125905088528524),(412,125904685727877),(413,1126029661496967325),(420,887299843549888613),(421,15369576617),(422,15369535657),(424,96218610172044),(425,89070240825411),(429,1153047412648313001),(430,108312768168068),(431,109412279795844),(432,729667262072520776),(436,31435797948640151952490501),(437,130307497607315),(438,14698127484),(440,10738704517),(447,1026932878649892996),(448,1925222),(450,179226167279687),(451,140200014749840),(452,98530701312902803938115592),(453,1638599),(454,1153061708178464870),(457,9408911431616407543868),(461,163424709428498568361369796612),(463,119688268377364150849388604),(464,17248559200),(465,14631018643),(468,129757741858949),(474,1842025578270933025),(475,905324691513966745),(477,1639370194458206284),(478,17249067104),(479,14027432032),(480,112710814679172),(483,140203102093414),(485,120407396147332),(486,8560118009301034016901),(487,1286291),(493,14496841860),(498,3984965150914137309189),(500,15089733919009159716885),(502,220701673193193488),(503,1783461189653897241),(504,140202699612256),(505,3837377668281373466665),(507,633902378211971632261690302517),(511,129757741351014),(513,1513262256791060496),(515,14027399264),(516,14026940512),(525,8052418699641302172931672040947716),(535,1108014716520022118),(540,32039854976030798694727684),(542,255044967790932801663772581929),(544,436896994691325960),(546,32039854998554296940249104),(549,3578997135614587117588),(556,119310434631777),(560,2535603289261916225449469965516860),(569,1576312652513886238),(570,1157564759123951713),(573,1053969871523299533),(576,240186966424658279866619338772),(584,2535464628188644617500902918660112),(590,1463728159052103746),(615,32039854976034099578814468),(625,609136625364764877852272533606),(626,454892702778204165),(627,75566940379783685070979175),(631,1144052856702607413),(635,9445881521097921052768),(639,1071965574308085862),(640,2760999),(641,9076870068531105128550),(643,855784545856962662),(662,110025089009753898154172492),(665,15369576601),(671,4095668131704727093314),(674,10872832132),(675,982961267451935292378690527269),(684,12953460894),(693,106114550341728),(697,137451906875536),(706,495452590436966473),(719,17046962333),(744,105563585749045),(750,1153061708313116862),(753,20771297054831297478852444382684422180),(757,139104999407716),(759,139103522553920),(762,30225580640747787370250244),(763,12282405017),(764,1769950939722170372),(765,1787965338231652356),(772,1126035157645672580),(774,14161297540),(775,309521885785522507104398049333),(777,463918595274227734),(778,8560320675132556468377),(780,2435123353312540377092),(788,106114550341785),(793,3252519),(795,3350823),(800,3350833),(809,3252551),(832,139648849559684),(835,1026909785281298532),(837,3006759),(838,89070912028804),(840,89070240825430),(842,810737003167514676),(843,128657491828933),(852,1044961021121560729),(866,729666712316706840),(869,125909316288644),(870,13423018073),(873,201218077835327),(882,864780198695960640),(885,128657491853468),(897,819744202422255670),(911,1134996176338190460),(914,125909249630372),(960,108312365498509),(965,34088551882774),(968,55617303037778584379998344),(983,9371770241095262421124),(988,11879653534),(1009,3579060208551909056537),(1019,32989040254996),(1023,436884902144081945),(1024,454896551270432809),(1030,32988905807891),(1042,7416419880578258722952),(1044,10335994003),(1047,11879653440),(1049,1794264),(1052,1031432627436093586),(1057,56631627382820),(1065,17114259626),(1068,1107991623554752662),(1070,1859800),(1077,292766963275538441),(1087,68725651243059),(1089,3837319124235667931153),(1091,819750800968704165),(1096,137451705401495),(1099,945857636909392019),(1102,68726725304380),(1103,4612172464368527048740),(1113,60480119693379),(1115,60480052568134),(1117,463926292795432998),(1118,391847256133091353),(1122,1130507972424163494),(1123,982962173850994471634034958354),(1126,30240126844950),(1139,2089213),(1143,1053962173263970376),(1144,140202900865207),(1145,129208187396260),(1146,129207985578148),(1147,1004385735937810514),(1150,454896551404675113),(1151,68726725288027),(1154,34088551882790),(1166,828762947421708441),(1169,562985691106394132),(1171,3984965149811403948052),(1172,3984965149811873849380),(1174,1031417784297619619),(1175,1076417492459208742),(1180,391843407506751513),(1188,9224480048271821783237),(1191,17047134361),(1192,122060489244826),(1195,128658230165701),(1207,1053962173263904832),(1208,1053962173263806516),(1218,1053962173263708200),(1229,486445941138989091),(1230,436884902009765913),(1233,16846201029),(1238,292766964819157017),(1241,1062975419295498403),(1245,3579064697305511960584),(1246,292766963879583761),(1247,2056421),(1254,31435871735624143372337174),(1267,129203757678755),(1270,1135000025098584116),(1271,12282405033),(1272,137451705442451),(1274,1062962225491771532),(1277,1744450650623804191919751550877700),(1278,436884902009823263),(1288,2545947952736230473752),(1289,4612172464368527310884),(1294,4612172464368527310916),(1296,119990499580043686068912153),(1303,68725987041340),(1310,1126035162478100684),(1315,12148088985),(1324,14647169694375189192722),(1326,3837377668281373466660),(1327,454917992216961065),(1328,468430992672432175),(1329,119687235224578136406892576),(1330,139648849444883),(1333,7416383844085396471847),(1334,68726658211900),(1336,12953493657),(1344,70126146975193350909665413),(1346,1859780),(1347,127558718136453),(1354,9298190421031528144920),(1359,3579082729848782200849),(1361,15235358919),(1362,1107991623554752678),(1367,3837377684774920298501),(1377,129757741654169),(1379,14899962013),(1381,14698127500),(1383,1135006622973837436),(1384,14647012061240600338450),(1385,563005485268705340),(1387,137453651869853),(1395,17114341546),(1400,3800484190580187258921),(1405,495452590638030889),(1407,1053967671761666148),(1411,140200484511891),(1415,900805694293991495),(1418,100615851286675),(1419,9297969753445880012840),(1426,59380608049219),(1436,2081021),(1442,68726658211932),(1445,549493036850831410),(1456,138004078985426),(1457,16846201048),(1459,119990499580043686068953113),(1462,92918933520408),(1470,1053954475742699653),(1473,609124534778335603159515463830),(1480,48384350642198),(1485,1004385735937810502),(1495,8560118005450527997989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bb45878443012d 0xd0c35b8ac30dce 0x75c0128271137a 0x1c00686d909ea) (w 0x110c21b400d8dc2 0x32012c6e7161e 0x81436e400d8ba2 0x29b4054400d801a)) (q (w 0xc1c3fb82a9055a 0x3437880070dc6 0x41436e40818dc2 0x99c0fe86ec811f) (w 0x117422f858b0546 0x126427685a50b8a 0xc1c00686f1000e 0x9da04bc0810dc2))) (q (q (w 0x68400b80cf0572 0x4c36c809d077a 0x18dc32086830dee 0x9fc123827b0006) (w 0x13b437185270a56 0xc1c53680070932 0x25c00686f10dc2 0x9fa001c6dd011e)) (q (w 0xc25985c707b2 0x126427686e3012e 0x23c1838a6d000e 0x3437886e10dba) (w 0xe3c01286ec8007 0x296426785810166 0x12d41f284b30b86 0x1c24c84ed0dc6)))) (q (q (q (w 0x1b841838a6d0102 0x99a012c00d0de2 0x942dd860f0a8e 0x28bc0d8800709da) (w 0x1b8c00686f115a6 0xb2a012c6e1060e 0xb5400f848b0142 0x2740768017076a)) (q (w 0x21fc15381a50342 0x9ec3208683004a 0x28bc5698633048e 0x20453680030362) (w 0x1b8c36e808f060e 0x1c24c84ed0dc2 0xad4001c00d0de2 0x66c0c1811c802f))) (q (q (w 0x343788007002e 0x11ec37540038006 0x40401a8009006e 0x72410e86ea800f) (w 0x107c023868d0752 0x10ac006c597083a 0x1164214401786e6 0x183441483cb12ae)) (q (w 0x11645b08300803f 0x1834121801f017a 0x67c0a4868d003f 0x42c2cc4025802e) (w 0xa3a01bc101006a 0x8ea01fc5b9007e 0x38c42c82830b1a 0x9401f86df05c2))))) (q (q (q (q (w 0x1a340e586dd0006 0x66c0c9819f0292 0x9405c8036804b 0x67c36c86dd0c1a) (w 0xc0c981490396 0x11e03783fe804b 0x7841cd8035063d 0x2414128830e8103)) (q (w 0x2b4432280810422 0x1b8c18a89bb008e 0x13f422480030666 0xc4c00f40478092) (w 0x5405880470dbe 0x9400b86e70016 0x2a12005c6b70006 0x24b200ac3a906fa))) (q (q (w 0x7e00a868d0426 0x70410980150d19 0x7c0ec821104da 0x2c35b804909fa) (w 0x2e01280170dce 0x268c2b981170381 0x1bb200ac9b30426 0x1b8c1d48035087a)) (q (w 0x7844fd401f8892 0xdc0d1819d087a 0x1a3430680b1007e 0x11243718297003e) (w 0xd1c0b6401f81de 0xb84125816f0c52 0x2c00a801f0dbe 0x9400b86e70006)))) (q (q (q (w 0x2c15a86dc8017 0x5da005c02503ae 0x74c26180a50bd2 0x6fc1a6850d0f02) (w 0x70405b801583ea 0x2c36c81f5004a 0x1a005c1d70006 0x1662003c5950b6e)) (q (w 0x20e200bc0350202 0x107420f800d02a2 0x29a003c007002e 0x4a2006c3a1030e) (w 0xbf42db89a3017e 0x5cc17880b70476 0x2e414381850ad6 0x3436c83a10dba))) (q (q (w 0x1c00582050006 0x64c1328014800f 0xe840a981d7000e 0x17aa003c0030016) (w 0x1c37a85ad095e 0x15ac05b8ae6800f 0xc2f48319069e 0xc02005c00302a6)) (q (w 0x16cc18c85dd00a2 0x3600580030bd2 0x1b7c57d831904b5 0x76400185e9063a) (w 0x13b42a7849909aa 0x1c378800d0076 0x3ec06185fa802b 0xb1c18781630c8a)))))) (q (q (q (q (q (w 0x13940f680930272 0x8dc35b8061117a 0x7940f186d90522 0xccc371829715f6) (w 0x2c21f80030bd2 0x76445b8b0f0ab6 0x153c376849909aa 0x1bc4006803b09da)) (q (w 0x2e00a86dd000e 0x2a9417082df01bd 0x16cc00586df0b3a 0x13540ec80030632) (w 0xec276854f0932 0x1bdc00386f1001a 0x102401d857a8007 0xea003c4eb09da))) (q (q (w 0xac36b400b89da 0x560bf8002801b 0x5e015894f0dad 0xc169891d0ab1) (w 0x1de401586d705c2 0x4b419c401f8ec6 0xc1458a868100da 0x284452e40258006)) (q (w 0x1f5401bc1a509f6 0x1e5c59c84ef004a 0x3bc00b874b0666 0x7e006801f0ec6) (w 0x9600181790b3d 0x15c3d7403f801a 0xb8c02f88250006 0x1c543b1802b0dae)))) (q (q (q (w 0x9041174047803e 0x3a43cb860f0b42 0x1f6c3b180470f4e 0x5c3a5803f1672) (w 0x1a0201fc02b0dae 0x1d8c2868615150e 0x1f54060801f0e2a 0x1c5401586d7007e)) (q (w 0x7e0018763003e 0x75c19780d900e9 0x87c02c832d0452 0xbac1488a81044e) (w 0x66c28686a90572 0x3a400f8297054e 0xae3ea80170e96 0xcbc1ad80110ae9))) (q (q (w 0x1434196812b03ae 0x1aa4015847511ea 0x1f54153819b0a1a 0x3a42dc801f052e) (w 0x152008c0170e96 0x27c4340806d1596 0x1684182819b0612 0x1e5c307828f0106)) (q (w 0x5c3a5800301d2 0xc14532402b803e 0xaa40d481a10c32 0x3a414b8797051e) (w 0x7c00b874b0006 0x3bc01587a700ae 0xc08c80110006 0xe2008c0250136))))) (q (q (q (q (w 0x3bc3cb84fd003a 0xa5c153819d0336 0x3a400f88fd0faa 0x5c3a580110e2a) (w 0x9429987a6804b 0x3a400f88fd0faa 0x5c3a580110e2a 0x97a006c00d0136)) (q (w 0xdc421680990062 0x374213860d00da 0x14c1af4011860a 0x7e27b800c802f) (w 0x2732012c4070265 0xf3c001402b8706 0xd42018c2b50386 0xbc37f403f835e))) (q (q (w 0x1ee40d7810e805f 0x3f42838b82808f 0x14e0be800280a3 0xa02ac0ef0d99) (w 0x27d2008c2f90022 0x244292405780e6 0x974043888680b3 0x1d610e83a880c3)) (q (w 0xb0202bc36f00ad 0xa040c2d504de 0x98c2134087826e 0xfbc43580fe811f) (w 0x30c06288c705b6 0xa9c0d089ad1246 0x1e2c1858297060e 0x2445c887848123)))) (q (q (q (w 0xef400780ea8123 0x16cc04a828902ae 0x231c1288309035a 0x1e143858343067e) (w 0x66c04880d501e2 0x248c06189ad054e 0x3e14b830711fa 0x15141b880430131)) (q (w 0x24618285b3160e 0x14ac2588b4b04fd 0x25e53685c50b86 0x26e0d081a50299) (w 0x1c00783870ea5 0x2c1c983bd004a 0xf6425984f909da 0x3404d85c704fe))) (q (q (w 0x139404b857f0b4a 0xc1c536880d054e 0x15e41df8984800f 0xec1c683f70726) (w 0x29b41de80a9046a 0x170c0d28527052e 0x116c00683070b06 0x20340d281a9029a)) (q (w 0x160c2e1829914da 0xe0403e400b860e 0xec1c98579077e 0x116c0068013077a) (w 0x149c295800b04fe 0x29b42c1887f0b86 0x1c001400b860e 0xfc456340078016))))))) (q (q (q (q (q (q (w 0x4ac0ea828900fa 0x69400680030e02 0x1c18382a70336 0x1f402b877a8017) (w 0x210c05184f90702 0xd54151800314ba 0xa242db807c801f 0x4ac00181d50676)) (q (w 0xab40cd81a50e02 0x170c3a78527001e 0x1c0058583052e 0xef40064007860e) (w 0x1c02a80cf0017 0x1c223870b0a4e 0x231c05a400f834a 0x170c2c182a90186))) (q (q (w 0x3d43ac4013860e 0x340ab8309064e 0x1c22381eb0b42 0x71a009c013060e) (w 0x4e0098057860e 0xd0c13680250019 0xab413380f909da 0x154009800f060e)) (q (w 0x3e02b8007089e 0x1c009c4470f09 0x1a2c0f34007801e 0x22cc06b83f30da6) (w 0xee41aa800509da 0x1f8c065874f00a2 0xa840778785086e 0xc24226835906ae)))) (q (q (q (w 0x1ffc0b2834304a2 0xc1c199800f000e 0x16cc04a822e800b 0x1f8c006874f00fe) (w 0xd641ab8785013e 0x5941a182510006 0x1e22683070ffe 0x6d410385010805)) (q (w 0x22cc06b8399072a 0x66c01c84f31106 0xd5c18382ad0fee 0x1dec00983b106aa) (w 0x143c680070446 0xe5c12881b2801f 0x3c40798343067e 0x3c3c2843701a6))) (q (q (w 0x1c00982230ef6 0xd641aa83b10f1a 0x1e002830706ae 0x4341c483650041) (w 0x17ec0cd818d07fe 0x31400386531442 0x1512007c1d70186 0x165c20f83050752)) (q (w 0x32009c1d70856 0xc1c19f83090122 0xf1c00640218006 0x170c1ee852c804b) (w 0x160c43f866f0cfe 0x1418382a71442 0xecc1dd4051800e 0x1e7c279808880af))))) (q (q (q (q (w 0xf742e28581086a 0x86c23585c48113 0x19bc02b84730112 0xe7202bc67f0cea) (w 0xf5421a879f09e6 0x169410d847307b2 0x15c2e185c70b02 0x1c00283070cea)) (q (w 0x15e0ad80ef0d9a 0x3c044c33b0ea5 0x16942d1827f07aa 0xc1c2e185c70b42) (w 0x1c5b381d70006 0x25e07782230d9a 0x171400785a10111 0xc18383dd07ae))) (q (q (w 0x3e0038b6703ae 0x1d4c10c80e70499 0x11ac30980670ce2 0x255c2e2841b032e) (w 0xc02085150b46 0x18340c688cd031e 0x1062fd818b06fa 0x3c02085a50225)) (q (w 0xdf44668545012e 0x4c0c5818d031e 0x66c15180570bf6 0x3dc078802500a2) (w 0x840ac816102b6 0x3bc11186cd0716 0x30c0628007060e 0x8041e6400f8006)))) (q (q (q (w 0x85c15340138256 0x16cc0064021855a 0xee01d800c804b 0x6fa020cad70005) (w 0x2143dc8065035e 0xf9c1a481be80a3 0xf1423d405780d6 0x2b4c517808080d7)) (q (w 0x9841218b7c8103 0x2dc01f8142810b 0xdc40a38acb0126 0xf3c38f806d026a) (w 0x2b2c0a1403f860a 0xa840368135028e 0xc1c1e7871f06e2 0x212044c003060a))) (q (q (w 0xf3c38f814b05ee 0x11c0444085860a 0xdc409a8147010a 0xc1c1e7871f00da) (w 0xf601e8003060a 0x1c7c0a5808505fd 0xc18281fb079e 0xcfc184804b008f)) (q (w 0x242042c03d02ca 0x2261b880990652 0xc141b683a30e3e 0x1400688e70006) (w 0x239c00280468123 0x59401e833f0612 0x2b5a002c00d0122 0x6dc57f40478b62)))))) (q (q (q (q (q (w 0x1b408781bf0a3e 0x1e8c20782e68123 0x7141c38853039a 0x6bc147870f0eba) (w 0x11c34380910336 0xc241368305160e 0x59422687ff0686 0x340028003007a)) (q (w 0xf3c0448686808f 0x340028047060a 0x88c02a40058006 0x12023c005089a) (w 0x23c400640558446 0x2461f8800c8113 0x14940ec892f03f1 0x13ac306823313ce))) (q (q (w 0x130c1bc837d11de 0x217421684271066 0x66c2c3800516c6 0x1543fb8753055a) (w 0x248c2c185c30a4e 0x108c2634097807a 0x23dc4a840998b2e 0x25241ae83cb1052)) (q (w 0x2241be858f094e 0x1d4c2c489bf0856 0x26402a879f0fee 0x160c2e18527012e) (w 0xf4156819b1246 0x140078005008e 0x154022833e80ab 0x11c01e8005001e)))) (q (q (q (w 0x1140b08070808b 0x13cc2c3800714c2 0xf4156819b0072 0x154002800f1246) (w 0x56c076807e808b 0x1141a1833d02c2 0x161c0cd803909e6 0x3c49182ad0fee)) (q (w 0x3e002803d00aa 0x13542d185170b85 0x4f410580e503a2 0x1ffc1288491061a) (w 0x140cd8039133a 0x11c0038481018a 0x742022c03d001e 0x135429f85c30b46))) (q (q (w 0x2842fa848b031a 0x2674257804504e2 0x314002819b0072 0x59451780070902) (w 0xf40078047101a 0x127c2fd839e808b 0xe4022857f0942 0x120406280050336)) (q (w 0x3c023880d000e 0x11041c24045807a 0x79c0e282090622 0xa3c128846109aa) (w 0x170c29f85870c8a 0x26745108a630b06 0x142578a2f0ffe 0x17e431883e90cb2))))) (q (q (q (q (w 0x31402282a70532 0x3c00381650902 0x11601e8047101a 0x5240cf845907b5) (w 0x114023c1b90072 0x116002800f01de 0x1400780ef008d 0x9cc03c8310808f)) (q (w 0x2884147863d0c8a 0x1c4ce87ff04a2 0x11c27a803d001e 0x164c56b4007808a) (w 0x132447984c312ae 0x11427580070336 0xc24001800503ae 0x1e01e800f0ffe))) (q (q (w 0xc141b883cf0a89 0x160d58004801f 0xa84007817d007d 0x21400380050006) (w 0x27f40404005800e 0x129403a400794da 0xfe01e828e801f 0x133a019c0650065)) (q (w 0x13f4026404586aa 0x1362ce800c808f 0x3202ac5af0019 0x8d400640658b62) (w 0x1d62f4800c80e3 0x3203cc3270019 0xcac006407f8632 0x216194800c8103)))) (q (q (q (w 0xa006c5e10019 0x4840014089823e 0x26608d8002812f 0xa04dc1230005) (w 0x5d4001407380e6 0x27e0bd8002813b 0xa036c06d0005 0x5a4001406780ce)) (q (w 0x28e09880028143 0xa052c1350005 0x1e42734003825e 0x54404d8302814f) (w 0x19c04340a98426 0xec27f40ab8126 0x1540ca8076815f 0x196038859300ca))) (q (q (w 0x860108aaf04cd 0x1d0203bc0890601 0xe6a059c76f000a 0x354107804706d2) (w 0x11e02480cd01a2 0x3205ac03d13d9 0xb8c46282cd1736 0x18643fb40b7809a)) (q (w 0x10dc3a48419155e 0xaf40f180b5148e 0x22dc2a780b70ec2 0x1f1445d838303b2) (w 0x1c4c184879301de 0x2d627684990892 0x1b5400281df0e91 0xc0205ac713016a)))))))) (q (q (q (q (q (q (q (w 0x21402140998132 0x20404c4043804a 0x941804099804a 0xac404488290592) (w 0x8c415a81710a8a 0x2e60448896816f 0x98c05b82b1037a 0x44434340bd8666)) (q (w 0xb4205ec231017a 0x1a1a05fc04d00f2 0x1cc04340c180da 0x24c04f834e80e7) (w 0x27e02180990ab2 0x6e2a7801b0075 0x54c1d08015069d 0x1d7400080bd0ee6))) (q (q (w 0xac4172870f05b2 0x1dcc03f80bd0ee6 0x29c43684001817a 0x605e87730002) (w 0x43e980bd0bdd 0x21c04480c08003 0x90a00ac0a90146 0x9400a40a380f2)) (q (w 0x2f60218092802b 0x5404ec09d0142 0x43a280050da2 0x76401540018472) (w 0x1e405f82cf0196 0x10c0554015809a 0x264049402b8132 0x2a404486948143)))) (q (q (q (w 0x9405440ab804a 0x19c02980868183 0x14e02180990126 0x1452f86c30041) (w 0x8627d803d034a 0x1b401983510141 0x10e405886e5010f 0x6a41b283670b4a)) (q (w 0x17045a2819b0342 0x2a43b28a13143a 0x1dc37240a1804a 0x7fa054c0a9035e) (w 0x26405e40c383b2 0x20e01e8082817b 0x27a062c9ef0379 0xbc029407f80fe))) (q (q (w 0x1c0c01e8006813f 0x1e4402783530d2a 0x25403380030112 0x2740608099017a) (w 0xc01086bc8007 0x31c123400385da 0x28bc14d802706aa 0x14ac40082ad14ba)) (q (w 0xf40d2889f0a52 0x26c4b8402189f6 0x274051830100e6 0x40108079004a) (w 0x8435e402780a6 0x14c0008003004e 0x2bc43484003813e 0x1c0c304836100e2))))) (q (q (q (q (w 0x2e41188111004a 0x8600082630562 0x444084807306fd 0x1154131842b0562) (w 0x840014027811e 0x1da027c003037a 0x13a03bc02500f2 0xda001c003016e)) (q (w 0x1e4c0008749007a 0xdc2fb8020806f 0xe04f80030daa 0x90c04e80731309) (w 0x25405e402180f2 0x11a423385a30582 0x171c2e1830b061a 0x45405e40378106))) (q (q (w 0xb02027c455013a 0xc2c186852b153e 0xdc2d285a30b76 0x1c1430784490106) (w 0x1bf41768701009e 0x10401040378df6 0x2c5c01b802500f2 0xc38980010d72)) (q (w 0x1ae4013809f00a6 0x69c19840038006 0x112c07f80cd008e 0x59427d80050092) (w 0x12740114021889a 0x12e425a84690936 0x8e22688ff1426 0x6dc03e809b0149)))) (q (q (q (w 0x9140cd81bf029e 0x5944cd80210046 0x86002873709f6 0x13ec024804701fd) (w 0x36c237805a8047 0x66c011873b088a 0x9141fd81bf0aee 0x16fc24584870036)) (q (w 0x8429385290a56 0x2f404a8067000e 0x11340b287330132 0x2242003c0050e6e) (w 0x3bc01280bf00f2 0x3bc17a80070037 0x1c05b81bc800f 0x27c029800101de))) (q (q (w 0x1dc56740078006 0x6f40028749056a 0x1ddc002874901de 0x1bea003c0070006) (w 0x1c37f80050062 0x27401540038006 0x8603c8040800f 0xca001c04b0005)) (q (w 0x109c30680bd06ea 0x1b02011c0c108aa 0x2b40494027800e 0xc240408085057e) (w 0xfec242846d001a 0x1c4100803b0aee 0x364031400d804a 0x6fc0e0806700da)))))) (q (q (q (q (q (w 0x2f415783008057 0xac0d786e50112 0xbbc14b84e5001a 0x1cd422687650e9a) (w 0xc6060802501de 0x25bc04480510781 0x28c0108301017a 0x284293803100f2)) (q (w 0xe3c39a80c1004a 0x76449c876e8063 0xde1008297043e 0x1064948069124d) (w 0x1194236808d0edd 0x6ec03e841d0136 0x66c01b802b036e 0x13941c780250082))) (q (q (w 0x3bc226874d052e 0x16fc2dd860e8057 0x119c177802a806f 0x1cd40778031006e) (w 0x102c02b402b8eca 0x8405e896f036e 0xc401b802b0146 0xae39a80250eca)) (q (w 0x1f2018c05d0179 0xbbc1e880a30042 0x284c0148baf008a 0x144401288ff143a) (w 0xa65a287690062 0x89400680430175 0x1cd43a682ef052e 0x1a5c03389f4801b)))) (q (q (q (w 0x28c01080bd12de 0x20bc0148527001a 0xc428880c1004a 0x1394020400d8ed2) (w 0x1d341778297175e 0x27d2014c0ef0e6a 0x25bc34b8067036e 0x940518021017a)) (q (w 0xa5c5d782aa806f 0xdc3a682ef0052 0x1444018800d08ce 0x20bc226802b0ed2) (w 0x2a2006c73501de 0xbbc1138225042a 0x9439a80370e9a 0x13ac27c87690062))) (q (q (w 0x9c0778777001a 0x14c00081df105e 0x8c39d400d8006 0x21c3624023948e) (w 0x10e425980b106ca 0x2b4c44e819b0352 0xf444f81a114da 0x2db406088ff164a)) (q (w 0x19c05e4027800e 0x178c014c19b037e 0x1b0c2958527007a 0x4ac013800716da) (w 0x168c02284b2804f 0x6a423484670afe 0xf444f85c70b86 0xac5b680230057))))) (q (q (q (q (w 0xf401482668047 0x8c0038b6d0a4e 0x882011c12b004e 0x7fc0ec80af002e) (w 0x1c401d85030162 0x2964061821e802f 0xf43fb803f0336 0xbbc01e86c30362)) (q (w 0x9e150812b0572 0x7dc0578aa30115 0x1c427580270d7e 0x1c36384ed0076) (w 0x1c0ef86bd09f2 0xc02980010046 0x5c30c4023801a 0xfc0cd81a90342))) (q (q (w 0x1b543c982010552 0x29aa00bc297007a 0x18643d281ff00be 0x66c0d481a1016a) (w 0x5c01f87f70106 0x80c5238749007a 0x5e09586d50f26 0x7dc009823d0e3d)) (q (w 0xb8c026803b00f6 0x59c0af83ec8027 0x161419f833d04a6 0xeda013c499016a) (w 0x9c3d282670336 0x1d2401e801309da 0x1d84171810313de 0x401186d5002e)))) (q (q (q (w 0x34001820300a6 0x4e05580a48003 0x5e03382010516 0x5c05d82b30025) (w 0x30405e804300ce 0x3bc06282b905de 0xdec0194013800a 0x28c18089710156)) (q (w 0x9405e80790042 0x3140098733000a 0x400280ef0006 0x1cca000c04b001a) (w 0x10ba001c6bf000a 0x1d403f400d80e2 0x814000c0010027 0x860dc8000802f))) (q (q (w 0x22a011c32d0001 0xec01c806b00c2 0x1c401a800903ae 0xdcc00040278002) (w 0xae28680008053 0x2018c1d70001 0x130c0004033894e 0xf62608000806f)) (q (w 0x201fc37d0001 0x255c0004041854a 0x11619b80008087 0x2023c8f30001) (w 0xd2c0004049952a 0x1461a68000809f 0x202bc36b0001 0xd400040098012))))))) (q (q (q (q (w 0x16e3928000806b 0x202ec19f0001 0x64c000405f8752 0x18e0a4800080c3) (w 0x201cc0390001 0x1ac000400f801e 0x6365800080d3 0x32035c4591065)) (q (w 0x10c02a82bb00b2 0x138c1af8057007a 0x1740308071006a 0x19400f400d80c6) (w 0x1a401d800b001a 0x2601c80350012 0x7e402e89e70031 0x2e20e860d0082))) (q (q (w 0x3f400580250b31 0x2e018803500be 0x240118021004d 0x6dc51e40098016) (w 0x1074306805f001e 0x164421585970b2a 0x17402d400b8856 0xa4005400d8066)) (q (w 0x143b4400b801a 0x1cd2006c0130e76 0x243a686ff005a 0x244232400f8026) (w 0x165c000806b012e 0xdc01f80430b26 0x184028804f008e 0x3a000c0310056)))) (q (q (q (w 0x1b3400680b3002a 0xbc27a82f50022 0x12c00086ff002e 0x600480130d82) (w 0x13c023806b0085 0x3e015806100a2 0x2640cd80670089 0x1bec399806f017a)) (q (w 0x2c006801b0012 0x4002800f05ea 0x7400440058026 0x13401280a68017) (w 0x32400580030012 0x3c35c82f509ea 0x1436186bd0092 0x4c00480010096))) (w 0x3801700a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h56 h58 h59 h60 h63 h64 h74 h89 h93 h94 h106 h107 h110 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462832 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z969,(R Z2034 u56 56),Z3324⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u120 Z1217 120),Z2435,Z3818⟩,⟨(R (R Z572 u28 28) u140 140),(R (R u93 (R Z1496 u89 89) 93) u94 94),Z2676,Z3985⟩,⟨Z801,Z1765,(R u57 Z2924 57),Z4083⟩⟩,⟨⟨(R u1 Z38 1),Z1019,(R u121 Z2109 121),Z3420⟩,⟨(R u7 Z344 7),Z1288,(R u57 Z2503 57),Z3913⟩,⟨Z632,Z1589,(R u101 Z2742 101),(R Z4005 u22 22)⟩,⟨Z873,Z1855,Z3105,Z4107⟩⟩,⟨⟨Z157,(R Z1123 u94 94),Z2230,Z3551⟩,⟨(R (R Z436 u74 74) u89 89),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2588 u122 122),Z3945⟩,⟨(R u7 Z722 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2794 120),(R Z4026 u107 107)⟩,⟨Z903,(R u101 Z1890 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4141 u107 107)⟩⟩,⟨⟨Z188,(R u71 Z1167 71),(R u101 Z2313 101),Z3666⟩,⟨Z520,Z1426,Z2642,(R Z3965 u14 14)⟩,⟨Z775,(R u101 (R u65 Z1703 65) 101),(R u120 Z2888 120),Z4048⟩,⟨Z926,(R u101 Z1935 101),Z3263,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z976,(R u120 Z2051 120),Z3352⟩,⟨(R u71 Z322 71),Z1222,(R (R Z2460 u64 64) u176 176),Z3824⟩,⟨Z591,Z1553,Z2683,Z3989⟩,⟨Z809,(R Z1791 u3 3),(R u57 Z2928 57),Z4089⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1051 93),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3443⟩,⟨(R u71 Z367 71),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2525 121),Z3920⟩,⟨(R Z647 u69 69),(R u93 Z1594 93),Z2758,(R Z4010 u22 22)⟩,⟨Z884,Z1868,(R u121 Z3136 121),(R Z4116 u107 107)⟩⟩,⟨⟨Z161,(R Z1127 u94 94),(R u60 Z2240 60),Z3613⟩,⟨(R (R Z465 u14 14) u42 42),Z1373,(R Z2593 u122 122),Z3949⟩,⟨(R u71 Z736 71),(R Z1653 u94 94),Z2798,Z4032⟩,⟨Z907,(R u101 Z1896 101),(R (R Z3205 u110 110) u122 122),Z4147⟩⟩,⟨⟨Z288,(R u71 Z1174 71),Z2343,Z3691⟩,⟨(R Z541 u107 107),Z1434,Z2646,(R Z3969 u14 14)⟩,⟨Z785,Z1728,(R u120 Z2896 120),Z4067⟩,⟨(R Z940 u3 3),Z1958,(R u120 Z3299 120),(R Z940 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z995 u28 28) u148 148),(R u120 Z2057 120),Z3385⟩,⟨(R u71 Z332 71),(R u120 Z1226 120),(R Z2485 u110 110),Z3868⟩,⟨(R Z595 u74 74),(R (R Z1579 u29 29) u63 63),(R u120 Z2692 120),Z3994⟩,⟨(R u65 Z840 65),Z1822,(R u121 Z2937 121),Z4094⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1060 93),Z2188,Z3500⟩,⟨Z387,(R (R (R (R Z1337 u74 74) u89 89) u94 94) u122 122),Z2548,Z3930⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1604,(R u120 Z2783 120),(R (R Z4016 u22 22) u63 63)⟩,⟨Z891,(R u37 Z1874 37),(R u121 Z3143 121),Z4120⟩⟩,⟨⟨Z179,(R u7 Z1137 7),(R u106 Z2260 106),Z3644⟩,⟨Z499,(R Z1390 u89 89),Z2613,Z3954⟩,⟨(R u71 Z745 71),(R Z1658 u94 94),(R (R Z2830 u56 56) u63 63),Z4037⟩,⟨Z912,Z1905,(R (R (R Z3210 u94 94) u110 110) u122 122),Z4153⟩⟩,⟨⟨Z292,Z1199,Z2389,Z3746⟩,⟨Z547,(R Z1444 u124 124),Z2651,(R Z3974 u14 14)⟩,⟨Z791,Z1750,(R u120 Z2905 120),Z4072⟩,⟨Z947,(R u37 (R u7 Z1974 7) 37),(R u120 Z3310 120),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1004,(R u57 Z2080 57),Z3412⟩,⟨(R u7 Z340 7),(R u57 Z1244 57),(R u57 Z2490 57),(R Z3902 u22 22)⟩,⟨Z626,(R u93 Z1583 93),(R u37 Z2706 37),(R Z4000 u22 22)⟩,⟨(R Z859 u89 89),(R Z1842 u164 164),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z4102 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1106,(R (R Z2195 u59 59) u171 171),Z3545⟩,⟨(R u1 Z401 1),Z1341,(R (R Z2567 u58 58) u178 178),Z3940⟩,⟨Z705,Z1614,(R u120 Z2790 120),Z4021⟩,⟨Z897,(R u37 Z1883 37),Z3158,Z4129⟩⟩,⟨⟨Z184,(R u7 Z1149 7),(R (R Z2274 u107 107) u124 124),Z3651⟩,⟨Z512,Z1421,(R (R Z2619 u59 59) u179 179),(R Z3960 u14 14)⟩,⟨Z758,(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),(R Z4042 u107 107)⟩,⟨Z917,(R u37 Z1910 37),Z3259,(R Z4161 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z1210,Z2412,Z3756⟩,⟨Z559,(R u93 Z1489 93),(R u60 Z2661 60),(R Z3980 u22 22)⟩,⟨Z797,(R u106 Z1755 106),(R u120 Z2909 120),(R Z4078 u63 63)⟩,⟨Z958,(R u101 (R u71 Z2000 71) 101),Z3319,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z970,(R Z2035 u56 56),Z3327⟩,⟨(R u71 Z319 71),Z1219,Z2439,Z3820⟩,⟨Z579,(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2677,Z3986⟩,⟨Z802,Z1773,(R u57 Z2925 57),Z4084⟩⟩,⟨⟨(R u1 Z39 1),Z1020,(R u106 Z2145 106),Z3425⟩,⟨(R u71 Z362 71),Z1296,(R u121 Z2516 121),Z3914⟩,⟨(R u93 Z635 93),(R u93 Z1590 93),(R u101 Z2745 101),(R Z4006 u22 22)⟩,⟨Z878,Z1858,(R u57 Z3110 57),Z4108⟩⟩,⟨⟨Z158,(R Z1124 u94 94),(R u60 Z2231 60),Z3608⟩,⟨Z443,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2589 u122 122),Z3946⟩,⟨(R u7 Z723 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2795 120),Z4027⟩,⟨Z904,(R u101 Z1891 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z4142 u107 107)⟩⟩,⟨⟨Z189,(R u71 Z1169 71),(R u101 Z2317 101),Z3668⟩,⟨Z522,Z1428,Z2643,(R Z3966 u14 14)⟩,⟨Z776,(R u101 (R u65 Z1704 65) 101),(R u120 Z2890 120),(R Z4049 u63 63)⟩,⟨Z932,(R u101 Z1937 101),(R u120 Z3292 120),Z932⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z982,(R u120 Z2053 120),Z3353⟩,⟨(R u71 Z327 71),(R u120 Z1223 120),(R (R Z2461 u64 64) u176 176),Z3825⟩,⟨Z592,Z1558,(R u120 Z2685 120),(R Z3991 u107 107)⟩,⟨Z811,(R Z1813 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4090⟩⟩,⟨⟨(R u65 Z64 65),Z1053,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3488⟩,⟨(R u71 Z368 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2529 121),(R Z3924 u107 107)⟩,⟨Z680,(R u93 Z1595 93),Z2770,(R Z4011 u22 22)⟩,⟨(R Z885 u22 22),Z1869,(R u121 Z3137 121),(R Z4117 u107 107)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1128 u94 94),Z2241,Z3632⟩,⟨Z493,Z1375,Z2594,Z3950⟩,⟨(R u71 Z739 71),(R Z1654 u94 94),Z2799,(R Z4033 u63 63)⟩,⟨Z908,(R u101 Z1898 101),(R (R Z3206 u94 94) u122 122),Z4148⟩⟩,⟨⟨Z289,(R u71 Z1175 71),(R (R Z2351 u14 14) u42 42),Z3694⟩,⟨(R Z544 u107 107),Z1437,Z2647,(R Z3970 u14 14)⟩,⟨Z787,(R Z1734 u42 42),(R u120 Z2897 120),Z4068⟩,⟨(R Z943 u3 3),(R u37 (R u7 Z1962 7) 37),Z3300,(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z996 u28 28) u148 148),Z2059,Z3386⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1227 120),Z2486,Z3896⟩,⟨(R Z596 u74 74),(R u93 Z1580 93),(R Z2697 u124 124),Z3997⟩,⟨(R u65 Z843 65),Z1825,(R u121 Z2939 121),Z4099⟩⟩,⟨⟨(R Z87 u74 74),(R u93 Z1067 93),(R (R Z2191 u59 59) u171 171),Z3501⟩,⟨(R u1 Z389 1),(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R Z2562 u58 58) u178 178),Z3936⟩,⟨(R (R Z702 u94 94) u110 110),Z1606,Z2784,Z4017⟩,⟨Z892,(R u37 Z1875 37),(R u121 (R u93 Z3144 93) 121),Z4121⟩⟩,⟨⟨Z181,(R u7 Z1139 7),(R u106 Z2262 106),Z3645⟩,⟨Z500,(R Z1391 u89 89),(R (R Z2615 u59 59) u179 179),Z3955⟩,⟨(R u71 Z746 71),Z1659,(R u120 Z2833 120),Z4038⟩,⟨Z913,(R u37 Z1906 37),Z3254,Z4156⟩⟩,⟨⟨Z293,(R (R Z1205 u22 22) u56 56),(R Z2406 u63 63),Z3752⟩,⟨Z548,(R Z1445 u124 124),(R u60 Z2655 60),(R Z3975 u14 14)⟩,⟨Z794,(R u106 Z1752 106),(R u120 Z2906 120),Z4073⟩,⟨Z948,(R u101 (R u71 Z1988 71) 101),(R Z3313 u124 124),Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1005,(R Z2086 u42 42),Z3413⟩,⟨(R u7 Z341 7),(R u57 Z1245 57),(R u57 Z2493 57),Z3904⟩,⟨(R u93 Z628 93),Z1584,(R u37 Z2712 37),(R Z4002 u22 22)⟩,⟨Z864,(R Z1843 u164 164),(R u121 Z3036 121),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1108,Z2223,Z3546⟩,⟨(R Z410 u137 137),Z1352,Z2577,(R Z3941 u22 22)⟩,⟨(R u7 Z710 7),Z1620,(R u120 Z2791 120),Z4022⟩,⟨Z899,(R u37 Z1885 37),Z3166,(R Z4130 u63 63)⟩⟩,⟨⟨Z185,(R u71 Z1158 71),Z2276,Z3661⟩,⟨(R Z514 u3 3),Z1422,(R (R Z2620 u59 59) u179 179),(R (R Z3961 u14 14) u22 22)⟩,⟨Z764,(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z4043⟩,⟨Z919,(R u37 Z1911 37),Z3260,(R Z4167 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),(R u120 Z1212 120),Z2418,Z3757⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1493 93),(R u60 Z2662 60),Z3981⟩,⟨Z798,(R u106 Z1756 106),(R u120 Z2910 120),Z4079⟩,⟨Z961,Z2011,Z3321,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z971,(R u120 Z2049 120),Z3328⟩,⟨(R u71 Z320 71),Z1220,(R (R Z2456 u64 64) u176 176),Z3821⟩,⟨Z581,(R u93 (R Z1499 u89 89) 93),(R u120 Z2679 120),Z3987⟩,⟨Z803,(R Z1787 u3 3),(R u57 Z2926 57),(R Z4087 u107 107)⟩⟩,⟨⟨(R u1 Z43 1),Z1021,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3427⟩,⟨(R u71 Z364 71),Z1305,(R u121 Z2519 121),Z3916⟩,⟨(R u93 Z637 93),(R u93 Z1591 93),Z2748,(R Z4007 u22 22)⟩,⟨Z879,Z1865,(R u57 Z3111 57),Z4112⟩⟩,⟨⟨Z159,Z1125,Z2232,Z3609⟩,⟨Z454,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2591 u122 122),Z3947⟩,⟨(R u7 Z725 7),Z1639,Z2796,Z4028⟩,⟨Z905,(R u101 Z1892 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4145 u107 107)⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R Z2325 u110 110),Z3670⟩,⟨Z525,Z1431,Z2644,(R Z3967 u14 14)⟩,⟨Z777,Z1712,(R u120 Z2892 120),Z4065⟩,⟨Z935,(R u101 Z1938 101),Z3293,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z992 u28 28) u148 148),(R u120 Z2054 120),Z3382⟩,⟨(R u71 Z328 71),(R u120 Z1224 120),(R Z2482 u110 110),Z3854⟩,⟨(R Z593 u74 74),Z1559,(R u120 Z2686 120),Z3992⟩,⟨(R u1 Z814 1),(R Z1817 u107 107),(R u121 Z2935 121),Z4091⟩⟩,⟨⟨(R u65 Z67 65),(R u93 Z1054 93),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3489⟩,⟨(R u71 Z370 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2532 121),Z3926⟩,⟨(R (R Z699 u74 74) u94 94),Z1597,(R (R Z2776 u22 22) u56 56),(R Z4012 u22 22)⟩,⟨(R Z887 u22 22),Z1870,(R u121 (R u93 Z3138 93) 121),Z4118⟩⟩,⟨⟨(R Z164 u3 3),Z1129,(R u60 Z2242 60),Z3635⟩,⟨Z496,(R Z1388 u89 89),Z2604,(R Z3952 u107 107)⟩,⟨(R u71 Z740 71),(R Z1655 u94 94),Z2804,Z4035⟩,⟨Z909,(R u101 Z1901 101),(R (R (R Z3207 u94 94) u110 110) u122 122),Z4151⟩⟩,⟨⟨Z290,Z1182,Z2382,Z3701⟩,⟨(R Z545 u107 107),(R Z1442 u124 124),(R u60 Z2649 60),(R (R Z3972 u14 14) u107 107)⟩,⟨Z788,(R Z1737 u42 42),(R u120 Z2902 120),Z4069⟩,⟨Z944,(R u37 (R u7 Z1971 7) 37),(R u120 Z3304 120),Z944⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1000,Z2064,Z3388⟩,⟨Z334,(R u120 Z1228 120),(R Z2487 u110 110),(R Z3898 u14 14)⟩,⟨(R Z598 u74 74),(R u93 Z1581 93),Z2700,(R Z3998 u63 63)⟩,⟨(R u65 Z847 65),(R Z1839 u164 164),(R u121 Z2940 121),Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1072 u69 69),(R (R Z2193 u59 59) u171 171),Z3505⟩,⟨(R u1 Z395 1),(R (R (R (R Z1339 u74 74) u89 89) u94 94) u122 122),(R (R Z2563 u58 58) u178 178),(R Z3938 u63 63)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1608,Z2786,Z4019⟩,⟨Z894,(R u37 Z1879 37),(R u121 (R u93 Z3149 93) 121),Z4123⟩⟩,⟨⟨Z182,(R u7 Z1146 7),(R u106 Z2264 106),Z3647⟩,⟨Z503,Z1392,(R (R Z2616 u59 59) u179 179),Z3958⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2834 120),Z4039⟩,⟨Z914,(R u37 Z1907 37),Z3255,(R Z4157 u63 63)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1206 u22 22) u56 56),(R Z2408 u63 63),Z3753⟩,⟨Z553,(R Z1446 u124 124),(R u60 Z2656 60),(R Z3978 u14 14)⟩,⟨Z795,(R u106 Z1753 106),(R u120 Z2907 120),Z4074⟩,⟨Z950,(R u101 (R u71 Z1997 71) 101),Z3317,Z950⟩⟩⟩,⟨⟨⟨Z35,Z1017,(R u121 (R u106 Z2096 106) 121),Z3415⟩,⟨(R u7 Z342 7),(R u57 Z1250 57),(R u57 Z2497 57),Z3906⟩,⟨Z629,Z1586,(R u37 Z2714 37),(R Z4003 u22 22)⟩,⟨Z866,(R Z1844 u164 164),(R u121 Z3038 121),Z4104⟩⟩,⟨⟨Z141,Z1109,Z2228,Z3547⟩,⟨(R u65 Z424 65),Z1358,Z2583,Z3942⟩,⟨(R u7 Z713 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2792 120),Z4023⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z3167,(R Z4131 u63 63)⟩⟩,⟨⟨Z186,(R u71 Z1161 71),(R u37 Z2278 37),Z3663⟩,⟨(R Z515 u3 3),Z1423,Z2633,(R Z3962 u14 14)⟩,⟨Z765,(R u101 (R u65 Z1692 65) 101),Z2843,Z4044⟩,⟨Z922,(R u37 Z1913 37),Z3261,Z922⟩⟩,⟨⟨(R u7 Z315 7),Z1213,Z2424,Z3810⟩,⟨(R (R Z570 u28 28) u140 140),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u60 Z2667 60),Z3982⟩,⟨Z799,(R u106 Z1758 106),(R u120 Z2911 120),Z4080⟩,⟨Z964,Z2022,Z3322,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z973,Z2050,Z3351⟩,⟨(R u71 Z321 71),(R u120 Z1221 120),(R (R Z2458 u64 64) u176 176),Z3823⟩,⟨Z582,Z1513,(R u120 Z2680 120),Z3988⟩,⟨Z804,(R Z1788 u3 3),(R u57 Z2927 57),(R Z4088 u107 107)⟩⟩,⟨⟨(R u1 Z44 1),Z1022,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3430⟩,⟨(R u71 Z366 71),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2523 121),Z3919⟩,⟨(R u93 Z644 93),(R u93 Z1592 93),Z2753,(R (R Z4009 u22 22) u107 107)⟩,⟨Z880,Z1867,(R u121 Z3132 121),(R Z4113 u63 63)⟩⟩,⟨⟨Z160,(R Z1126 u94 94),(R u60 Z2233 60),Z3610⟩,⟨(R (R Z462 u14 14) u42 42),Z1372,(R Z2592 u122 122),Z3948⟩,⟨(R u71 Z733 71),Z1652,Z2797,Z4029⟩,⟨Z906,(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z4146 u63 63) u107 107)⟩⟩,⟨⟨Z287,(R u71 Z1172 71),Z2332,Z3689⟩,⟨Z531,Z1432,Z2645,(R Z3968 u14 14)⟩,⟨Z778,Z1724,(R u120 Z2893 120),Z4066⟩,⟨(R Z938 u3 3),(R Z1957 u110 110),(R u120 Z3298 120),(R Z938 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z994 u28 28) u148 148),(R u120 Z2056 120),Z3384⟩,⟨(R u71 Z331 71),Z1225,(R Z2483 u110 110),Z3866⟩,⟨(R Z594 u74 74),(R (R Z1577 u29 29) u63 63),Z2689,Z3993⟩,⟨(R u1 Z821 1),Z1818,(R u121 Z2936 121),Z4092⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1058 93),Z2181,Z3495⟩,⟨Z386,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2541,Z3928⟩,⟨(R (R Z700 u74 74) u110 110),Z1598,(R u120 Z2780 120),(R Z4015 u22 22)⟩,⟨(R Z889 u22 22),(R u37 Z1873 37),(R u121 Z3142 121),Z4119⟩⟩,⟨⟨Z178,(R u7 Z1135 7),(R u60 Z2243 60),Z3641⟩,⟨Z497,(R Z1389 u89 89),Z2610,Z3953⟩,⟨(R u71 Z742 71),(R Z1656 u94 94),Z2806,Z4036⟩,⟨Z910,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3209 u94 94) u110 110) u122 122),(R Z4152 u63 63)⟩⟩,⟨⟨Z291,Z1187,Z2383,Z3745⟩,⟨Z546,(R Z1443 u124 124),Z2650,(R Z3973 u14 14)⟩,⟨Z790,(R u106 Z1749 106),(R u120 Z2904 120),(R Z4071 u107 107)⟩,⟨Z945,(R u37 (R u7 Z1973 7) 37),(R u120 Z3305 120),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1001,(R u57 Z2076 57),Z3390⟩,⟨(R u7 Z339 7),(R u57 Z1239 57),Z2488,Z3900⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u93 Z1582 93),(R u37 Z2703 37),(R Z3999 u22 22)⟩,⟨(R u65 Z849 65),(R Z1840 u164 164),(R u121 Z2942 121),(R Z4101 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1103,(R (R Z2194 u59 59) u171 171),Z3506⟩,⟨(R u1 Z396 1),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z2565 u58 58) u178 178),(R Z3939 u14 14)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1609,Z2788,Z4020⟩,⟨Z895,(R u37 Z1880 37),(R u121 (R u93 Z3150 93) 121),Z4128⟩⟩,⟨⟨Z183,(R u7 Z1148 7),Z2267,Z3649⟩,⟨Z509,(R Z1393 u89 89),(R (R Z2618 u59 59) u179 179),(R Z3959 u63 63)⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z4040⟩,⟨Z916,(R u37 Z1908 37),Z3258,Z4160⟩⟩,⟨⟨(R Z296 u69 69),Z1209,Z2411,Z3754⟩,⟨Z557,(R u93 Z1487 93),Z2657,(R (R Z3979 u14 14) u63 63)⟩,⟨Z796,Z1754,(R u120 Z2908 120),Z4077⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),Z3318,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,(R u121 (R u106 Z2100 106) 121),Z3417⟩,⟨(R u7 Z343 7),(R u57 Z1251 57),(R u57 Z2499 57),Z3910⟩,⟨(R u93 Z631 93),Z1588,(R u101 Z2736 101),(R Z4004 u22 22)⟩,⟨Z868,Z1846,(R u121 Z3040 121),(R Z4106 u107 107)⟩⟩,⟨⟨Z155,Z1121,(R u60 Z2229 60),Z3550⟩,⟨(R u65 Z431 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2586,Z3943⟩,⟨(R u7 Z714 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2793 120),Z4024⟩,⟨Z902,(R u101 Z1889 101),Z3178,(R Z4140 u107 107)⟩⟩,⟨⟨Z187,(R u71 Z1163 71),(R u37 Z2281 37),Z3665⟩,⟨(R Z519 u3 3),Z1425,Z2641,(R Z3963 u14 14)⟩,⟨Z768,(R u101 (R u65 Z1698 65) 101),Z2858,Z4045⟩,⟨Z924,(R u101 Z1934 101),Z3262,Z924⟩⟩,⟨⟨(R u7 Z316 7),(R u120 Z1215 120),(R Z2430 u107 107),Z3813⟩,⟨(R (R Z571 u28 28) u140 140),(R (R u93 (R Z1495 u89 89) 93) u94 94),(R u120 Z2674 120),Z3984⟩,⟨Z800,Z1761,(R u57 Z2923 57),Z4082⟩,⟨Z966,Z2029,Z3323,Z966⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
