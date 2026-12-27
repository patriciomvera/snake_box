import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1491011) (lf 155653) (lf 155653)) (lf 22542538801160) (lf 123709085556937) (lf 132507192074417)) (node (node (lf 10805715085) (lf 15436734566) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 8265118743802991411352) (lf 3350935)) (node (lf 720660063086346376) (lf 69823350956079) (lf 140202833862815) (lf 3277139)) (node (lf 88521223381137) (lf 43985364631620) (lf 7449976939) (lf 12483526714))) (node (node (node (lf 1237127) (lf 13893058618) (lf 1237127) (lf 1237127)) (lf 1342130966965370923) (lf 51132995625029) (lf 16712007896)) (node (node (lf 3025491222364862709779) (lf 123159664394326) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 132503030833297) (lf 1810525) (lf 3277077)) (node (lf 88521223397517) (lf 105015911309471) (lf 123710025212113) (lf 3309935)) (node (lf 2885984291) (lf 745549) (lf 7584194637) (lf 12215189544))) (node (node (node (lf 110512261243017) (lf 126456722931776) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 51682885648454) (lf 8389607516)) (node (node (lf 98966516727957) (lf 138554572243056) (lf 98966516727957) (lf 98966516727957)) (lf 29140413874196) (lf 139103053766813) (lf 3309863)) (node (lf 6375596059) (lf 12953567408) (lf 7315431461) (lf 1695879)) (node (lf 3557105701) (lf 6241755205) (lf 62129856929839) (lf 1491116))) (node (node (node (lf 1302673) (lf 13893173320) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 136904298930391) (lf 140203773386943)) (node (lf 963857191877664902) (lf 549473243359494186) (lf 1826911) (lf 3211591)) (node (lf 35736342749209) (lf 117111747322053) (lf 1071984270166769830) (lf 10201096216)) (node (lf 100616656707747) (lf 909391) (lf 140203773485231) (lf 102266661453876)))) (node (node (node (node (lf 548883) (lf 14228570196) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 14026940553) (lf 16644694136) (lf 14026940553) (lf 14026940553)) (lf 11216124835161333678096) (lf 1794139) (lf 3293449)) (node (lf 972865490711134344) (lf 11732417495893935505438) (lf 8265145767599913156766) (lf 3277149)) (node (lf 123705863938193) (lf 110514274869385) (lf 549499634927362090) (lf 1278031))) (node (node (node (lf 22541666164741) (lf 126456320278586) (lf 22541666164741) (lf 22541666164741)) (lf 102815948431523) (lf 50583239802948) (lf 8389615723)) (node (node (lf 46732801122323) (lf 138552827412566) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607889) (lf 53332555767885) (lf 3277079)) (node (lf 121506840682645) (lf 140200551833775) (lf 123710025113761) (lf 3219847)) (node (lf 225203073663139875) (lf 12175328519692063703106) (lf 139104396091627) (lf 109962437656616))) (node (node (node (lf 900812294652502150) (lf 139650862661696) (lf 900812294652502150) (lf 900812294652502150)) (lf 1062946280693858444) (lf 122610110881943) (lf 2072812)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 1482900) (lf 139103322218701) (lf 3178801)) (node (lf 10805829787) (lf 12953452704) (lf 557092) (lf 15436144742)) (node (lf 99517145063587) (lf 14832771277) (lf 69826438324327) (lf 13423181896))) (node (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 136903762043033) (lf 140203706269886)) (node (lf 18143619768329) (lf 4501284809600976371738) (lf 69825498701911) (lf 3162443)) (node (lf 53328528744465) (lf 1630279) (lf 136904835915977) (lf 116558433779736)) (node (lf 100617059360931) (lf 1958095) (lf 9372026984762365821102) (lf 12080242740)))) (node (node (node (node (lf 1327238) (lf 16107618416) (lf 1327238) (lf 1327238)) (lf 1044931881915957412) (lf 132506252353681) (lf 1007699)) (node (node (lf 7674638256168252833928) (lf 17047347326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 6241869851) (lf 3211535)) (node (lf 1270046982769172498) (lf 106115691405471) (lf 53332690051153) (lf 3318163)) (node (lf 123708011454617) (lf 128106595147913) (lf 1958123) (lf 15033663584))) (node (node (node (lf 40134926016521) (lf 139650460008506) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 120960776315076) (lf 8523833435)) (node (node (lf 46732801122309) (lf 136354475212896) (lf 46732801122309) (lf 46732801122309)) (lf 3959840803) (lf 12839366271999406669900) (lf 3326235)) (node (lf 990879889489084564) (lf 1581121) (lf 1013431976714764448) (lf 1409159)) (node (lf 11476983971) (lf 1794255) (lf 139104396091565) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 122060287959190) (lf 2089087)) (node (lf 47830836371475) (lf 104465886920854) (lf 121510330736797) (lf 3326257)) (node (lf 10671579287) (lf 1613893) (lf 7382818886) (lf 17046757502)) (node (lf 98967322140834) (lf 13758931085) (lf 110621361578709332567638062) (lf 14362706006))) (node (node (node (lf 2214731785) (lf 139651399532616) (lf 2214731785) (lf 2214731785)) (lf 16040583343) (lf 136903762026697) (lf 3187075)) (node (lf 17593863946248) (lf 12752216218) (lf 69825364418591) (lf 3293515)) (node (lf 10625756950164884619280) (lf 12027736550504854511682) (lf 136905372803241) (lf 131951596797976)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 62129856946225) (lf 123157382692916)))) (node (node (node (node (lf 2483200005) (lf 105565599039546) (lf 2483200005) (lf 2483200005)) (lf 1044931881915941000) (lf 6107619411) (lf 2039929)) (node (node (lf 5570207763) (lf 131955623329876) (lf 5570207763) (lf 5570207763)) (lf 97318390276241) (lf 14967087323) (lf 3326223)) (node (lf 120409073885339) (lf 140200686117047) (lf 53332622934096) (lf 3309933)) (node (lf 8265006124671624773776) (lf 8560226109437932765320) (lf 7584194667) (lf 16912711804))) (node (node (node (lf 9740205152083120300036) (lf 13893107776) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 97318390243469) (lf 120960574849172) (lf 2072701)) (node (node (lf 99516339658901) (lf 136354877866086) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 139103322218715) (lf 3326241)) (node (lf 2214846491) (lf 35738289045536) (lf 1925351) (lf 12886007872)) (node (lf 29139809902627) (lf 1679437) (lf 1080994218401956012) (lf 136350717116456))) (node (node (node (lf 385055) (lf 16643981379) (lf 385055) (lf 385055)) (lf 4228243495) (lf 119311441764553) (lf 69827176546398)) (node (lf 118208171548823) (lf 104465886920854) (lf 8265136760400524181660) (lf 3326271)) (node (lf 14966579351) (lf 4899512325) (lf 60480052314150) (lf 98966247473176)) (node (lf 56627600613411) (lf 1695823) (lf 140203907735783) (lf 16644407416))) (node (node (node (lf 5436088337) (lf 14362992726) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 123709622395033) (lf 3260675)) (node (lf 88520954929289) (lf 1564735) (lf 123710025195735) (lf 3244369)) (node (lf 123705863954589) (lf 1035945575865442438) (lf 1117024664621465768) (lf 11275567144)) (node (lf 22542605918217) (lf 62128917192721) (lf 62129789829168) (lf 138550545711156))))) (node (node (node (node (node (lf 286725) (lf 13423263816) (lf 286725) (lf 286725)) (lf 26391030841352) (lf 132505178579145) (lf 132506789224625)) (node (node (lf 11879456909) (lf 16107044943) (lf 11879456909) (lf 11879456909)) (lf 62126769446929) (lf 9150562459341049888920) (lf 3178761)) (node (lf 7969714099905612644488) (lf 69823350956063) (lf 140202699612375) (lf 3178845)) (node (lf 106113677893785) (lf 40136872591368) (lf 7315742763) (lf 12886179904))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 51132995624981) (lf 16712007896)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 53332555817045) (lf 3326229)) (node (lf 121506840682651) (lf 140200551866551) (lf 123710025212065) (lf 3342703)) (node (lf 3422855203) (lf 876621) (lf 68727060930637) (lf 102265856147496))) (node (node (node (lf 756688309946753158) (lf 131954281152576) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707655931444491223180) (lf 51682885648406) (lf 68727664902236)) (node (node (lf 116558702772373) (lf 139654083887216) (lf 116558702772373) (lf 116558702772373)) (lf 3557064724) (lf 123709890928845) (lf 3326247)) (node (lf 4228112407) (lf 12953567392) (lf 884804) (lf 14228185172)) (node (lf 2751766533) (lf 7315497029) (lf 69826572574823) (lf 12483657786))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 123709622509721) (lf 17114710238)) (node (lf 1253401) (lf 549473243359494170) (lf 53332690034775) (lf 3227975)) (node (lf 53328528793625) (lf 13691846853) (lf 136905372803303) (lf 109961363914776)) (node (lf 127004935774371) (lf 1712335) (lf 140203773452463) (lf 105565196386356)))) (node (node (node (node (lf 548899) (lf 14362787926) (lf 548899) (lf 548899)) (lf 128104984289445) (lf 132506252353737) (lf 1085498367919390896)) (node (node (lf 11879587985) (lf 16912449615) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 6376104027) (lf 3326217)) (node (lf 972865490711117960) (lf 11732696719070832476190) (lf 9371954918371161129118) (lf 3211615)) (node (lf 123708011454621) (lf 114912455614601) (lf 16040960235) (lf 1695900))) (node (node (node (lf 40133852209157) (lf 131953878499386) (lf 40133852209157) (lf 40133852209157)) (lf 129204227498147) (lf 50583239802900) (lf 8389615707)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 68725987057749) (lf 3326231)) (node (lf 121506572181645) (lf 140200551833759) (lf 123709622460577) (lf 10201653272)) (node (lf 11208532131) (lf 1695949) (lf 132507057873069) (lf 11274936360))) (node (node (node (lf 1155085) (lf 13422362691) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 122609976533143) (lf 2072796)) (node (lf 17044108140563) (lf 12148048020) (lf 123709890863261) (lf 3244337)) (node (lf 10805829783) (lf 565315) (lf 7248314404) (lf 16107233392)) (node (lf 99517413499043) (lf 15906513101) (lf 69826438324271) (lf 1409103))) (node (node (node (lf 1695919) (lf 131954818023496) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 123709622493385) (lf 140203706269886)) (node (lf 18143619751945) (lf 105015911211163) (lf 53332690001951) (lf 3195211)) (node (lf 53330676293657) (lf 56630687899719) (lf 136904835915945) (lf 117657945423896)) (node (lf 127005875298467) (lf 1712209) (lf 9372022478413690945710) (lf 13893009460)))) (node (node (node (node (lf 1409359877) (lf 16644489336) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 5839167571) (lf 1007667)) (node (node (lf 1543675923) (lf 117661971955796) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 8255168603) (lf 3244303)) (node (lf 1270064574955216914) (lf 140200686117051) (lf 53332690051105) (lf 3342687)) (node (lf 123708011454609) (lf 128107668906181) (lf 16040943787) (lf 15436316774))) (node (node (node (lf 40134926082057) (lf 12885450816) (lf 40134926082057) (lf 40134926082057)) (lf 97318390292621) (lf 990910679573102740) (lf 8523833403)) (node (node (lf 10182836929063844724740) (lf 138553498501216) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 3959840787) (lf 12839492374438441861196) (lf 3178785)) (node (lf 990879889489084556) (lf 35738356162593) (lf 1013431976714698912) (lf 12080701492)) (node (lf 1368227) (lf 1925327) (lf 132507057627309) (lf 123156577386536))) (node (node (node (lf 112711552966797) (lf 15033172035) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 118761685827734) (lf 69827243663455)) (node (lf 1252017190694215698) (lf 12752183462) (lf 139103053717661) (lf 3195187)) (node (lf 12819095707) (lf 46734412161093) (lf 7382818854) (lf 10470227992)) (node (lf 98967590576290) (lf 15906611405) (lf 110621361574202983892762670) (lf 15033794656))) (node (node (node (lf 3288473609) (lf 14227767375) (lf 3288473609) (lf 3288473609)) (lf 8781505959783715651750) (lf 119311307448473) (lf 3195139)) (node (lf 17593863929864) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3342667)) (node (lf 10625756967207516225552) (lf 127008023060679) (lf 132506789159081) (lf 136349643374616)) (node (lf 8486322024707295297670) (lf 53331750395921) (lf 62129856716849) (lf 126455917625396)))) (node (node (node (node (lf 4630683653) (lf 12482797626) (lf 4630683653) (lf 4630683653)) (lf 1400875) (lf 5839151123) (lf 16712007896)) (node (node (lf 3422740499) (lf 136353669906516) (lf 3422740499) (lf 3422740499)) (lf 132503030833321) (lf 14832853147) (lf 3178773)) (node (lf 119857371906203) (lf 140200686117039) (lf 53332622934048) (lf 3211631)) (node (lf 8265006124671490523280) (lf 8560262138234951729288) (lf 68727060930667) (lf 17046929534))) (node (node (node (lf 92919001391241) (lf 116561118134336) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577765) (lf 1761367) (lf 68727732019293)) (node (node (lf 117108525703317) (lf 138553901154406) (lf 117108525703317) (lf 117108525703317)) (lf 3557179428) (lf 123709890977949) (lf 3211559)) (node (lf 2214846487) (lf 35738289045536) (lf 1892515) (lf 1105987)) (node (lf 2751766563) (lf 5436448837) (lf 1957999) (lf 138549740404776))) (node (node (node (lf 647199) (lf 16912449603) (lf 647199) (lf 647199)) (lf 7449468967) (lf 136903762043093) (lf 69827176546366)) (node (lf 118209782161559) (lf 104465886920854) (lf 9298167940976811344028) (lf 3350935)) (node (lf 14966841503) (lf 5704884293) (lf 15638257831) (lf 12215058456)) (node (lf 56628003282983) (lf 663631) (lf 132507192058031) (lf 16912842876))) (node (node (node (lf 5436219409) (lf 15033172047) (lf 5436219409) (lf 5436219409)) (lf 62126769446959) (lf 136904298930329) (lf 3285391)) (node (lf 119307817394327) (lf 35738356244527) (lf 140202833862875) (lf 3293521)) (node (lf 106113677910169) (lf 1646665) (lf 1080992019110232232) (lf 1409180)) (node (lf 26940786663433) (lf 101553310987325458780586000) (lf 508967238280806448) (lf 139650057355316))))) (node (node (node (node (node (lf 548869) (lf 1491023) (lf 548869) (lf 548869)) (lf 26391030824968) (lf 114912724066449) (lf 1085498367919587536)) (node (node (lf 10805715081) (lf 16107823216) (lf 10805715081) (lf 10805715081)) (lf 11215908654132681310224) (lf 9150593986187843141784) (lf 3211529)) (node (lf 972865490711134356) (lf 69823216705583) (lf 140202699612319) (lf 3195229)) (node (lf 123705863938201) (lf 43985364631560) (lf 8255299691) (lf 1278019))) (node (node (node (lf 1630343) (lf 117660227125306) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 46734814781461) (lf 16712007896)) (node (node (lf 29138736029715) (lf 131955757547606) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607913) (lf 68725987057755) (lf 3211543)) (node (lf 121506572230805) (lf 140200551866543) (lf 123710025179345) (lf 3252619)) (node (lf 2886000675) (lf 876611) (lf 8389501005) (lf 105564391079976))) (node (node (node (lf 900803498022609030) (lf 136352327729216) (lf 900803498022609030) (lf 900803498022609030)) (lf 1062946280693907596) (lf 47834259308566) (lf 8389492828)) (node (node (lf 116560313385109) (lf 138555109113976) (lf 116560313385109) (lf 116560313385109)) (lf 12148048020) (lf 139103322218709) (lf 3309867)) (node (lf 6375596055) (lf 106115624206496) (lf 884772) (lf 14362402902)) (node (lf 3557072901) (lf 7315628109) (lf 62129856897071) (lf 12886310976))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 136903762043081) (lf 17114710206)) (node (lf 18143619768341) (lf 549473243359428634) (lf 69825498701915) (lf 3260743)) (node (lf 53330676293663) (lf 14228717765) (lf 132506789404873) (lf 10201194520)) (node (lf 100617059377319) (lf 1695943) (lf 9372026984762366017742) (lf 12080144436)))) (node (node (node (node (lf 1161964990027153412) (lf 15033876576) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 128104447385737) (lf 123709085524113) (lf 1085498367650955440)) (node (node (lf 14027071633) (lf 16913129596) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 6241869907) (lf 3178765)) (node (lf 1269787) (lf 106115691405495) (lf 9371950412022486253726) (lf 3244383)) (node (lf 106113677861009) (lf 128107668906183) (lf 1941739) (lf 14228357204))) (node (node (node (lf 22541666230281) (lf 136351925076026) (lf 22541666230281) (lf 22541666230281)) (lf 129205167038635) (lf 46734747664404) (lf 8389615675)) (node (node (lf 46730922074117) (lf 126458870415456) (lf 46730922074117) (lf 46730922074117)) (lf 3557187619) (lf 68725987057741) (lf 3195163)) (node (lf 720662262378037388) (lf 7084410014100092207262) (lf 1013431976714764496) (lf 1278087)) (node (lf 11476967587) (lf 1794253) (lf 139104127639725) (lf 13892911144))) (node (node (node (lf 147339658502148) (lf 1695811) (lf 147339658502148) (lf 147339658502148)) (lf 3288719403) (lf 122060287959238) (lf 16980476124)) (node (lf 47830433718291) (lf 12148048020) (lf 139103322218653) (lf 3260721)) (node (lf 12819112095) (lf 581699) (lf 7248314404) (lf 16644104312)) (node (lf 99517413531813) (lf 14832738501) (lf 69826438291503) (lf 1695916))) (node (node (node (lf 927837191354318982) (lf 136352864600136) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 136904298930389) (lf 140203706269886)) (node (lf 17593863946260) (lf 104466155389082) (lf 69825498701855) (lf 3244363)) (node (lf 53330676293649) (lf 12027664488512367419458) (lf 128108608430249) (lf 123155503644696)) (node (lf 127005875364007) (lf 53331750395977) (lf 1974385) (lf 116560312827956)))) (node (node (node (node (lf 2483101701) (lf 16912924796) (lf 2483101701) (lf 2483101701)) (lf 1044928033423917192) (lf 6107603027) (lf 679987)) (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 6376087579) (lf 3260687)) (node (lf 102815008792731) (lf 106115691372719) (lf 53332689952801) (lf 3195245)) (node (lf 8264866511433774596240) (lf 8560262142083443769540) (lf 1925291) (lf 16107405424))) (node (node (node (lf 9740061028098951421956) (lf 109964048269376) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 95119232770189) (lf 120960776315028) (lf 8255266875)) (node (node (lf 10182981044251920580612) (lf 139653010145376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11289668610479358230546) (lf 12839492372788973043788) (lf 3244321)) (node (lf 990878240020267148) (lf 4362584112) (lf 1013431976446263456) (lf 1491079)) (node (lf 1400995) (lf 1925339) (lf 139104127393965) (lf 126455112319016))) (node (node (node (lf 253969) (lf 15435874371) (lf 253969) (lf 253969)) (lf 4228243499) (lf 122060220711062) (lf 69827243532351)) (node (lf 1252047977422446610) (lf 12752183446) (lf 139103053652125) (lf 3244351)) (node (lf 14966579355) (lf 5167980613) (lf 6912786470) (lf 92369177608216)) (node (lf 1368103) (lf 14832738445) (lf 140203907735787) (lf 15436447846))) (node (node (node (lf 5435957257) (lf 14228774996) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 136903762026649) (lf 3227907)) (node (lf 84122774184073) (lf 12550750362) (lf 105785658228184424664121374) (lf 3178833)) (node (lf 88521357631641) (lf 963883583378350214) (lf 136904835670185) (lf 138548666662936)) (node (lf 1384489) (lf 62128917192777) (lf 62129722499121) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 109963645616186) (lf 4630814725) (lf 4630814725)) (lf 32438747488291) (lf 102157552558725185994768402) (lf 2040040)) (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 106114751766673) (lf 14967070875) (lf 3195157)) (node (lf 119859250970779) (lf 140200686117023) (lf 53332622835744) (lf 3244399)) (node (lf 1335331) (lf 8560262142083443769480) (lf 8389501035) (lf 11544100904))) (node (node (node (lf 110511187435657) (lf 117660629778496) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577741) (lf 52232641470487) (lf 68727664902236)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 3557179412) (lf 139103053766869) (lf 3227943)) (node (lf 4228128799) (lf 4362469408) (lf 1925283) (lf 13422878792)) (node (lf 3557072931) (lf 6241787981) (lf 62129856929895) (lf 139649252048936))) (node (node (node (lf 647215) (lf 17046683715) (lf 647215) (lf 647215)) (lf 7449600047) (lf 119311441764505) (lf 69827176415294)) (node (lf 118209782210711) (lf 1531963) (lf 9298154428528259072156) (lf 3178821)) (node (lf 8191210140627843104918) (lf 5704818693) (lf 131407277777063) (lf 102264782405656)) (node (lf 1324083581899038754) (lf 647239) (lf 140203907735727) (lf 17047060606))) (node (node (node (lf 2951695242168969035784) (lf 15034081376) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416572945) (lf 136903761928345) (lf 3293443)) (node (lf 119307280507017) (lf 35738356244511) (lf 140202833862871) (lf 3342673)) (node (lf 123705863954585) (lf 40136939708425) (lf 1117020816129196200) (lf 12080873524)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 62129789599792) (lf 12483739706))))) (node (node (node (node (node (lf 286739) (lf 1695926) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 132506252353741) (lf 1085498367919587504)) (node (node (lf 11879456905) (lf 16643981391) (lf 11879456905) (lf 11879456905)) (lf 11216124826914795094032) (lf 9150593986187708924056) (lf 3227913)) (node (lf 972861642219094152) (lf 69823216705567) (lf 140202699579551) (lf 3244381)) (node (lf 106113677893777) (lf 43985364615176) (lf 7449960491) (lf 13423050824))) (node (node (node (lf 1122313) (lf 123157785346106) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 51132995510293) (lf 8523849851)) (node (node (lf 46730922074131) (lf 136353804124246) (lf 46730922074131) (lf 46730922074131)) (lf 132503030800529) (lf 68725718605909) (lf 3227927)) (node (lf 121506572230797) (lf 140200551866527) (lf 123710025179297) (lf 3187075)) (node (lf 3422871587) (lf 876635) (lf 13429788193594314408012) (lf 11274838056))) (node (node (node (lf 900812294115631238) (lf 138551351017536) (lf 900812294115631238) (lf 900812294115631238)) (lf 1062944631225090188) (lf 51682885550102) (lf 16980476124)) (node (node (lf 116560313417877) (lf 139654620758136) (lf 116560313417877) (lf 116560313417877)) (lf 1482916) (lf 123709890928797) (lf 3326251)) (node (lf 6375858207) (lf 106115624206496) (lf 7248314404) (lf 15033491552)) (node (lf 95119098552483) (lf 14027432133) (lf 69826572574767) (lf 1409091))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 119311441666201) (lf 17114579134)) (node (lf 13745439023113) (lf 549471593488007194) (lf 53332690034719) (lf 3342663)) (node (lf 35736342700049) (lf 14228750533) (lf 132506789404841) (lf 13892780056)) (node (lf 127005875314855) (lf 1827023) (lf 8855513644349823500462) (lf 109963242962996)))) (node (node (node (node (lf 1335431) (lf 15436529766) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 132505178546321) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 17046683727) (lf 14027202705) (lf 14027202705)) (lf 132503030849709) (lf 8255152219) (lf 3162383)) (node (lf 50031738707987) (lf 106115691405487) (lf 1843297) (lf 3277151)) (node (lf 123705863905425) (lf 119310502125705) (lf 15906726059) (lf 14362574934))) (node (node (node (lf 40133852274697) (lf 138550948364346) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 50583239688212) (lf 8523833451)) (node (node (lf 46732801155093) (lf 131956428636256) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 68725718556749) (lf 3244315)) (node (lf 8117288054694580748428) (lf 9371810785588751483038) (lf 8302034753247350751392) (lf 11275395112)) (node (lf 1351843) (lf 1925325) (lf 139104396091597) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 999917878962077846) (lf 16980476124)) (node (lf 47830836387863) (lf 105015642742935) (lf 139103053717709) (lf 3309873)) (node (lf 14966595743) (lf 680003) (lf 1892455) (lf 16912539772)) (node (lf 94569275629730) (lf 15906480325) (lf 110620845065368920025317422) (lf 14228488276))) (node (node (node (lf 1187857) (lf 138551887888456) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 123709622493337) (lf 3162371)) (node (lf 13745371906056) (lf 12752216234) (lf 69825364451415) (lf 3260747)) (node (lf 10625612834976808763408) (lf 12027736546106405347394) (lf 136905372803273) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 62127843418185) (lf 62129856946257) (lf 117659824472116)))) (node (node (node (node (lf 4630585349) (lf 17047142526) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957384) (lf 5704933395) (lf 8187953202)) (node (node (lf 3422724115) (lf 126458065109076) (lf 3422724115) (lf 3422724115)) (lf 106114751766697) (lf 4501428942933745877018) (lf 3293455)) (node (lf 120407194837147) (lf 106115691372703) (lf 53332555735073) (lf 3244397)) (node (lf 8265006124671624773784) (lf 7969930299079227113608) (lf 1941613) (lf 16644276344))) (node (node (node (lf 9740205143287027277828) (lf 12885549120) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 130303739125901) (lf 118761551593620) (lf 8255135803)) (node (node (lf 10182981059645083369476) (lf 131956831289446) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1482805) (lf 123709890978005) (lf 3277089)) (node (lf 990879889489035404) (lf 4362584096) (lf 1013430876934635680) (lf 12483354682)) (node (lf 1351717) (lf 128657491869900) (lf 1135039063399416012) (lf 131952670539816))) (node (node (node (lf 385041) (lf 16107044931) (lf 385041) (lf 385041)) (lf 7449468971) (lf 123709622509781) (lf 69826438225983)) (node (lf 100615985504407) (lf 12282282134) (lf 9298167940976811344076) (lf 3277119)) (node (lf 12819095703) (lf 5704851525) (lf 60480052314150) (lf 11543969816)) (node (lf 25841275035683) (lf 8707854109071898083468) (lf 132507192090799) (lf 16107536496))) (node (node (node (lf 3288604689) (lf 14362001487) (lf 3288604689) (lf 3288604689)) (lf 35737416622121) (lf 136904298930377) (lf 3252619)) (node (lf 119307280507029) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3211601)) (node (lf 106113677910173) (lf 1035941177416278150) (lf 1117024664621465800) (lf 139648178307096)) (node (lf 26940786663461) (lf 53331750363153) (lf 62129789829200) (lf 136351522422836)))) (node (node (node (node (lf 1122439) (lf 12482895930) (lf 1122439) (lf 1122439)) (lf 1342130966160039970) (lf 1744981) (lf 2040024)) (node (node (lf 5570256915) (lf 139652204838996) (lf 5570256915) (lf 5570256915)) (lf 132504104607917) (lf 122060556427418) (lf 3227925)) (node (lf 88521223397525) (lf 105015911309487) (lf 53332488618016) (lf 3285391)) (node (lf 2617548835) (lf 8560262142083443753096) (lf 8389533805) (lf 98967321215016))) (node (node (node (lf 110512261177481) (lf 123158187999296) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 52232641372183) (lf 8389607532)) (node (node (lf 117110136348821) (lf 136355548954736) (lf 117110136348821) (lf 117110136348821)) (lf 29140413874196) (lf 121510733455517) (lf 3260711)) (node (lf 6375612447) (lf 106115624206496) (lf 15705358498) (lf 1105999)) (node (lf 29139809902597) (lf 7315529805) (lf 69826572574827) (lf 12081004596))) (node (node (node (lf 1216014783430770704) (lf 13422420040) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11879702699) (lf 123709622509769) (lf 69826371108926)) (node (lf 819742003801809030) (lf 279255615845777434) (lf 9298167940976408625308) (lf 3227973)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 16040911047) (lf 105563317338136)) (node (lf 1324114368627269666) (lf 778319) (lf 140203773485287) (lf 12215287860))) (node (node (node (lf 9731940489) (lf 15435874383) (lf 9731940489) (lf 9731940489)) (lf 62126769446953) (lf 9150593986187843240136) (lf 3326211)) (node (lf 88520954912905) (lf 69823350956091) (lf 123710025162911) (lf 3227987)) (node (lf 123708011454623) (lf 44535120437257) (lf 1925227) (lf 1491100)) (node (lf 26391030841380) (lf 101553901350691461298487312) (lf 62129655382064) (lf 12886392896))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4c0f28ae180da2b7e06b82d495bb189c3204adb8042009422a4ad994120af256bc3230ccd2b560648ad389c21142568c593045d2b3e0e38229047d2b361538acb807e085a564c41909c61102563c6270cb92b160278181026d19be393866f00191b7e39286de9587032422246878e4a1a1a560c36b07012afe14b834081ff021407f80448c4b15c431246f38de60ea255ec1d505b52aee0e082049573240c4184ab787ee0e124c2c2d705aa09b44c24ab58b2618224cfc751133d2ace0f282d295630be416d4aaf815e03ca556c0c901d92aae1ab842c955312ac2154aa78ade2a9623b8622954718442154aa186ae150a54fc3f5070d2a7615f8a9b8c2a10aa54cc4610c3d24f60f0893c952f04541764a9586d6155246fc29d051a01b2142c28511be017a549c0bf0f351a46348805e95230dac2a84a8f817e0b22546c15502392a2e23b861e951311f430f4a8787fa2a1602f86f50e4e1a3a541c5b514ad2a060f382d28beb17d42a24a7f882610aa53ec0c9139129ee1fa851e8ddb1bb41d44a79882610a253bc0db08a529d61ab854c94e705ac0764a7188d21882537c27f067929b61ab897494d70d5c2174a6985f20b4a533c4690c3d299601980f294c711ec30f4a6181b60b5252fc0af085903e607c820e94bb15cc3074a5b83c20b4a377c7090cf70ea433d86ee94b307542aa4a5780a6092252ac03301dd24760be891c94a70fd41c24a5181b60b5a527c4bd0871293605782c294970c341784a4987a6163c1db4a4780be0c2c522c6950e3e1b5a521c59f0c7d29060a78a3f811601b251ec00d016a19bc393869a9477035c0364a3989f6198a51bc15f066d0a4e149806c946b1cb4519c53b002128c6154829500d928be18d8664945b16a4515c5af076d28a61b9844c8dd3022c132806c8ce319c437483a8944f170c274865e944b1ca43394a2385060fe42ff419b8c4e18fa0cbc19700c2066a0fcc1f9033e0772510c5810a85287e0aa849d0a152876209844294370e0c03a8380943302bc50bc2bd0c2a10b250ac63305c1284e309865c942307043fb4a0f8bba0a4c3064a0d8306061441f49e388f2278a505c22905dd28263098640940f27dc0368a05822a0c8417849f7844a27da4f6c22513d9280e13682169403170c2fb49ff8aea18724fec2ed02ee089403649fb8dd60ea24fcc0bf137127de18f82ee93eb165c32349f38a02199a160c2ab058127c6192832700d927be27e866693db045403649eb838e083a4f4c11505e9279e11482f493cb02ec4dc46698cd222424f1c18502052786229874493bf0c8416a46818d560ea434086f286230c3c18849dd89d219724edc91505dd09a617882f5029a09a24ecc28b00d9275e05c82c893ab0c9417749d383ca274618f82d0939f15bc30d49cd84520bca4e5c4cd0c95272617c82d4938f100429b49c5881611e429b49358f3224d43bd49c386360c7403649c1842e06ac10c49bf861a0b524dec229048126ee19182d49373134c21a49b78a7a0eda4dac479030a0422134c26900d926ce0e582cc9363072c16349af8942191a4d6c29b0b62183a4d5c1cd13530a6c10c43cd879e0f3432349a78bba01b24d2c5d90cc9268e2d8864693431aa4372c71f0dc9267e46a82ca933b0dcc229499b8c5a19024ccc6110c81265e10b82190046251a4cac31905a9264e10b8947043126462388620931f0c64332498d83c20042188c31100d9262e0118010930307944c0498983c20b424c3c263130b0534036498383c20b5a4c0c31505a125fe063810092fb0a4403641d38432085c0d581d292f70724163497986260bc24bbc47d12c90d9e1ce839b078e0d9a4bac413085925ce2d8864892cf1ce44b387c48d5b1ca4356474b8e9600424b8c73911a925be3a6801092db128421a496b92d60a5c14d884292d71f1415287d692d31ccc00847318e6200424b3c1c7002125962ba862492c711f4312496188160e724afc74310ea01b24aec7390021256e39e88d492b31cdc008495788f206440844955854a183235fc71f0d7d254e0088951835e0b324a7c155023525361e683629297116c30f4949835e0b1a4a3c1ab002125162e289438b7a250602f83a90d2224fe39486ea927b0b4c16b815701c124ee1a88436927311b449bc4c7086924d6324864b0b5a23ba499c4d30c9524c62708666925f06d4008455b85f2156c169492d82a2037a495c119093d24a6274851a924f134c32749258b2e1922491c4cb09760eda490c3190ccd247e0db8218923b063c036491b80be00e434787270d05246605f82cc922f08fc48ac2290021244e027824892231b9c34cc05f0d021a62487c04f0121243614f8344921705fc0c9806c9213165c321490786a210b2482c0a30591240e155890183820aea47fc4130c2d23f615582bc8463092412281ad046123ee0b5833691f311d430f48f7882214ca47ac5710c3923ce006805f0ce61ca43484677801a19d633b867491e30aac15d48ef897a133c1db48ed81460b32475c35b11d300341d486750e4a1bb2473c3b509b92396316863e8cff0034340867e91c701dc470c05f050e237e34787270d9123760e682c691b70bac122436586ca0f5a46cc18902f201b246bc5dd0cc923560e4801091a7159c0f3821691a3207441188cf86ae10a2466c1ad0021232e26084d5076d) (ReplayFast.packedGroup 6 0x49e09188391246049c59184d6824f049c131812509422c7c1508843164a089c40c4b2586462d3c4244b1f8e7220e409284a100da0c8458f4a498082042a1e4c04101b626d2093c1231072248c1e4812710862c94113c62d1485049e1e48123024e04920aec5d50cc9049e41c89230b561ce45a98819055623f415d80af036e1d7c1248241030a013c09382270b2601b406b815d0a42182a1e4c123024a20e439c84bb09420f242cb8a4909be21241918af71032013c155823f167706dc15d44df8c4e190a1e4c83909422d4c58f4123824a0f2409184a109be0a741468639083e2cec250806d160e2db456f8b4096db0a7431c841f1676281a5abc1c10ea9048e1e481250942048c26fc02100462b743a8831905b1048e1e48639083e0494250812309be0cfc5878b4096ab02bc15e4b4196b62d025a5c59b16b12d064cd875c94eb17642b044df8c72107c59d84a1160e061c0278ad909be028c0db812d049208fc24d8a48939b06dc46dc0af1539048e31c841f061a048c19f43c98792135e40c84a113350f26092873914ea21241e484a1169d0f262508b1f024a2d0442486270c72210c39c841f1676128431e8597169620d44e686270c72107c59d8b5511b62cf426b83af07920f54588860b048a159413585ea9697049442187390c72107c59d8b4b139b0a84147806d064227325a5c4a116822124313863d0b2e049431c88430e72107c59d8b5511b62cf426b8b4b14ad236e17c831f0642196c03685bb009e182c04688da96831ce409284a114ea2c7e4cd881894eb0c8c4ed4125824a1f024f0c58b0cc904964f0812509421ffc4018b410efe201c39a8b57100e248c1168b1f16a608fc2cb81b714e92dae11f8b698b2e2d9e0db854496cb0c4c1774b6395ba1d425acca9d085606fc0dc8417082a23a2594c4f109de25024f9c31313e62ca25abc29d051a01b418889cc96a7248c1168b1f04892d2e0db8a9d06ae2c6c21449e193c21f025a1c4e1025316ec3364123830e04a409149e193c22d0a4fec9fd00bd27863ff89e10e6a18e420f829d051a136c59d8b5716b1278609287ff083e18645a5848716a6008401287470e5602bc554841313c12d4e31c841f09b62d545ab8b5302452d2e3ff87350c72107c26d8b0f16ae2d2c59e804f09ae0f4c5aec011045209125abc639083e2cec5ab83109663017c0b789fd8d1e1c9c35949ed922a090246dc8db025904963ff89fd16ba1f043bf84a10c72107c587847913da04945a049e387d6255e2dd85fc824b278c146829d12ae038c0928b5881b3036427f844e92af11e431c841f161e255c59889ed87ce0f8c29a49578042007c4ab49e393da278a5afc99b0f01278e31c841f161e0d12092c9e31246049411682f296932b744484b3f8b86154a4f6c9ed0c72107c59f84a113362d7c5b08b4896bf038c5af8b5513c52d861d583b109b92d7e250899b0c72107c59f880713860c444158b4f10612cfe23c8b0f081a00f459f84990a6927f64fe8b5d89421d6c5adc0af15b12d5e31c841f09b6018c0c3829d009e2d54096849b09ae0ebc1e988db046127f64fe87c0969f189c2cf863c93fb18e420f87ff1676136c2508b4f13fa2d5c146873516822d6603689cd822a27325abc7350ffe18e420f8b0f169e27f42508b4b16812916522805e8d2b1c7c34a4b51887e15525a7c9fd0e6a18e420f8b3b166312845a749fd8c72107c26d8b0f053a00f402780910792135c24d812d0c72107c5aa84da93db107c31c8b3109b61f0414f89fd003e2d444f68b53830e0cfa5a8c4a116621f044fe801f0c72107c59d8b4f16621f0431c841f09b60a7c0c3834893fb2cc431c841f1676136c250829f16a22d4c1a049ed853e18e420f84db0942266c5aa87fd0247136c59d89ed024627f25aac4a1014604ac54e842b036e1844484c90904912d4e39a8b4e96a30a7c0c3890e969f0c445a04b4d95ba20c25a5c4db13da04944e6c9cd002127b659e89ed07a6135a5a1c4a11683266c3fe49ed9676136c59e84d707aa04b44f68244967b126c1784b3b87560ec426b4b33904e20c42748824921f103c4874b318942107c31c840b16662cec14f8b31167a2c3c23c8b430a6a00f42708b40967b12845a3818b167a2b625a4c72d06221e025a3c29f06912d162d9860a96870a7c20584a10c722c3c23c853509c2126459f8b4193360d1417c8ac70ea20c444184b3f81220f5402784dc967b02bc3a94b3b96662c643ee4b3396661f0259cc31306892cde491878093c7008400f872d13c61caa59ac5650bb21832599c40b053e2cb459889230efd2cc614f878b165f062c1a44b2d8baa16ac3054b2b8bba19aa594c9c300da0a341a24b27804e0e72592c819164708b41774b218b3e191258fc12705e92c762a082ba963710942a44b1989422b7258bc74900212c561ab8aec9627036c0824b118c1a183c1e9858b076d2c3e0c1819109b52c3624c844c961703242214b0981920b62583c317062a01b2582c30d0f452c0e18982f1068a04545184b0189fa113257fc9230ef12bf6151897c95f72bdc3334af9931a0b4a57bc329065601b257ac0db02112bce01d809091cf0ebc4734af186562b7a577c3e907c61832576c6410c2210a2575c41308892ba616a8ae780420042572c3f50bfd137e50482ba89b7137c1d684da95c7)) (q (ReplayFast.packedGroup 6 0xafa5d5c4e509da25025d4c02d02d203ca5d3c03304092e96014820094571f3451587d69747105c2154495892a044a484c2e3057a04344844ba188ca186a5cfc8bb173b14ec5884b9b80be1c842e74b97972e19da5cccad30cb92e5e0ce8b10972b1dbc29d89fa972726c43a54b9187e225025c7c00d0d8a087a5c6c11d02652e2e2b1861c97130ddc29d8700970f06dc4764b8593621c9a56acad50a35294e0198a529707125433a4b8187ba24441b84b7f8ac6186a5bec7ab0f4e23ca5bdc4110a6d2de613d859b12812dde3138ac7066e0cd4320813f091613cc03b86990e252dd60e381e105ae0b4c06b831f00da00ec14c820e95bf0c3419f8adf11bd2dce14b833e96e30c8c17b4b6f855a0abc33b4b6d87a60f3c21c4b69822a0c841794b6386460bba54bc28d053a2a5a5b0c4e509d219ec349861696bf167c3db4a9786222a5c0364b5d83821de25a9c22504521b6c0364b4d8cee16943764b49848a16ac1db4b378452257249ac78b12692c963a3801096231d3c00849fb8e56004239ec73500211cb63a180108e531d1400847278e5a0042392c75100211c7e39780108e2b1cf400847118e820eda382c73f00211c0601280108dff1cec008437987ca0de21bac3e506e90dde1f283768db71d04008437187ba0dc21b7c3dd06dd0db61ee836c86e30d341b8436f869a0dba1b6c34d06d91b6636d86d88da31b6c36846c78db61b1a361c6db0d851ae636d86b88d631b6c35846ab8db61aaa351c6db0d451a2e36d868a87531c441d4405f8e22017a006c71100191bee38886fa8d131c4434446798e3e19e220ec72508391af639286bc8d4f1c94353469f8e4a1a7a371c7250dc50ad639482b48de31ca44fd46738e5219ca369c7290e291a7639487048d2f1ca434e468f8e4e1a3a20ec6ff08391a4e380841c87531bc41d442b58da60ad202fc69700bd1a3e347805e8cfb1a4c02f400d8cfa003233cc67900192bbe5778b1089bb0f8426e4acd8ae62b32587c821166d10761a7841c8ba30f842e843fd87b60ff22e7c3e10b9d174e1f085d289ef0f7c27b44f387be13ca27ac3df09e90d7e1a5835e87f70f6c1fd43ff87b60ffa568c3230cd91ba61f486e894830f9c5204047803e011a021c01f0085011600f804481c3008407040df8042037a0f8c02303e1179e1f485e683df008c0f741f3804607ca285c3e70a1517961f485e48bd30fa42f4450d87ce1432284c3e70a1117ae1f485ea8093007c0244a4584d62b4207fc01f01fd287e1f38a1e925b008449649e38cd6278c2994a2586320d1a34ac69500bd28360068a250d4927ce2558640825304a42fe49ed855e0ab40df867693b7196c2fc82790cb217e40a38281130f2914184493f815e23f248bc4f3075224fc385490f848208ac00846738ce60032484c0a30261190e1ab838287ab08ac12042358956190a041c349010503161d683b50b6d022e2558a9c81071e0c04180c50ffe1ce441c82350ebe02bc5ac808b140d0bb60458986846b0314041808b0ffe1ce441c8a0d140e2062041cb4d0e72276c3c18083103218b43ff812305da206411a884885db1ce441c89f315ed08d65a48adc8107031413182f90ffe1ce441c812306460c84424806d0106023c09b80a3158e1384299883f09562c9458740c587aa1d7c0578b590f0603143ff8739107208d4255883f0312281a11ac3d50ebe08d439c88db036e27b44878916846b0f543af80af16b203140a683d50ebe1e0c3ff873910720c8c18f884900da23643138081107e12ac46d81b7121103161ea875f015e1ce441c8123083e0adc3c18b5316b22c8c5ae80c500a608d41db811905d92d764f6890f01892d4e1ea875f015e1ffc39c88390246107c15b8b5316b323f440c4b53863e0c84036804f01892d3e27d8666941b1adc506878287ab0f545a6c8191697266c5a4c2ab057a108c5a0c62d165f0aac30b49f385f2206402782ab057a028c097810d05c50f561ea87ff0f061ce441c8181140d0f563c1873913b61ffc39c883902460c7c190806d009e27cc5b483d4964b06dc54e4b1f89fa102c22f852c961f20e439c8af9108620dc41984ab1552184431e85970b36168c1238b59044a1e9414c806c95ff0f2c04840c5818a04da57cc2a1051e01b2570c0a911e527ce0278b5c92ff06bc008490f846e0bba375c03d121d1b361a884288d6f12ac4cd46758226003433a86ae89bb0ea42e786eb0e521c6a26dc479081614ba1eac13305d608fa092c6cd0e3e1ada091c12502460f543e244d789c211321eac4a107aa2d6c3ab43d589420f5420f8639161e0d0a1eac30d13361f0a091c1250942048c57c8b5f07aa128431c841f09b60a3414e84d716c213740bf8b1e91cf037416a44dd8c72107c26d8b6107aa0a744bf84a1053e0a5c26b8b3d09ba0ee4473892313e61e6a473c639083e2d8447384db09421e143c4879515fe1d4c0578b4b09bd25fe15b841f0c720f541468b0f09420a7426b8b6112fe2b8254dc4990ccd242e54d82bc87ab12845af8b250c72107c5b084db167a13741e983d5048a0894491890b06892c962508319061a2c924bfc021003e25fa592c99b16992be60918782824f1ce457c4123824a048c5928126889f036c2274b258942062c597829d09ae0d0a58fc06d1247008401182d089af0c645b18b49160d) (q (ReplayFast.packedGroup 6 0x30b427e8532986721bc2f683eb07fa2cd437c88bb0dc617061b68554821f192c44e804b0eea20bc445810f0c660bfc32e865b09c2170413b825b18fa080c45980330a66102c43745c18c660bfc32e8ca50d2a31ac3548a7317ae30bc06a410f8c9622743ba804b111620bc2f6810f116623246528c2d0a6613f4454897506ba31742e04c2d87d6102c4378bc580662f124f1c50109f601b40278b8c8b83222c42d86990cfa1a446728c33175e21bc205853309c213f4454841318ee2872087cca502d629cc53280f3005231e413b8c7c814313f447b8af70cd5012e3ba882f11821e64644893f0ff2222c42d80a10146029c0568131026e012c3ed804f021e22cc2e088c9186e0bfc62b8cd88b831dd405680a7014609fc3a7888d1116216c2e0806d049633640168c8f04091706280815313c5043e05680a704fe30fc63e8cd881431dd441788c11912222c65280a10c6630dc17f8c0d19b902863ba882f1182222c42d8c0d04fe028408782798052070c102410f84fe32240878a55174e0d5c0dd8c4b0859043e652827f1912043c5fb8c2d03fd043e13f81bb0b820e8420a842d04f215042fc8c85021e080a2e0c0e90b8102866068ca519121a646728c35199a10540e180a099cb184431a863718de1bca666cca519121a4433e8c0d186a30cc6664ce3840a067c10144258c2e10942a14ce185fa058419d4cdf84fa09dc66c4cdd98d6197266dcc0b0ee931f60b58c7c99b31a6433e8677037630ec2a486350c6e0d6c3794ccb83be080a619c1bb199630ca66bc05307ad33565ee8202986b19f43488c3519a7029c0568cd1987619da065c0a7019603b22e9c71b0ba5333e18c82d2985b30b4666c4150141043e31b83a1006600b41fd86f90dea19dc34782b3021e0bec12b82e881d316842cc85410de619fc20b80a70859028631b83a7074209fc5d381ff040a00a40168ccd0bfa0fec37c86f50d1e0bec0eb833b192e19dc07482b3021e0282666c25b00be19f439085d303b2185c665c2b30ced32162fc85ff04b62a1654283fa98eb14f45884c2d985a168437886f70d220fec63a4c2d8bf230b412d86908b8317e42ff8c87190a2e8c2e04cc9911a0eda663c2ff1939331643a83b6998707045264cc1880e14ca65fc5b10b6a22141db4cbd881614ca639cc631886197432d8c5309e616fc2098c729977032416a4cb98b7632de4c787de996b1efc2da85ad17a932ce13f87c499632dbc3764caf83761512656c1631957050c0764ca985f22af2653c19d12b13296016816701e5328e0d582d299430aac1714c9f8396295c1db4c9d84fe0cd264dcc53085631b66378c6c993307fc00a82028b8319cc33b86910b821bb264bc20501d60cea64ac0330401324e251851a99230bfc47d4c8f836e0b32273c4e70a3532361fe851e99170f6c1f085fc99130bf40b08c82990f0ef41dd842e990b12cc38486950b8219ea641c27f067509e613c85fd0bfe096c2a081fe99031bcc33f8c7f8562185a63ec2fb067531ee1ed83df0a3931e60b58bf518c61a3c34886950cfa1bd438786a918f631bc63c86350de131ee209841701a931e65fa8c6318de0ff428e84f718ef185c06682b10ced31d612d85fc98e731bc3784c7187e212a428c4c6f88560f042164c6d8cf61c242594c6b98a61a3c34a87030e1e13cc209897508560f042594c67805a03cc03c807700ae318c10185fd040a170c0cf8c670c2a0acc21681df18d3007433986ba98cf067c631863318661aec0ef4c6598a613ca631c34f069610b2627c6910c66313a630c2f905aa1f7a62fc16105fa0cda62ec27705f60cd2618cc411861316e3198c4717e203b262cc8fd0fbd315e13e8167067531560b0814501d9314e20a848b085530be1598c2e98a313a406a4c4f97ea30d261fc169187d313620a84a309ca125a625c413082e312650680d497e318cc0a28bf0988f04f409f865c988b27f40b94c3198621a42621c3e107be1962620c34f0c2d30fe016828107f201f261dc2b1187530f631984ed17e130ee0dd8c399636185a61bc633060a171c32d4c35986a185415882b3085a0d743394c35986630ae5fb8c2b0a9130ce0dd81c3186319cc617c4170c2d30b65fb854d18570d6c3784c298c961eea613c7ad076d30963ce89b10e3d308e2d086ec98430bfc32e4c1f85fe2efa60ec1c50a91306e1b58382983305ac5324c1798062eba60ac3171461304e2b7861c98230c641a14c0f84ea0d22606c27f181705ac19e4c098fb6301e0e58b10980b06ac5884c03836e0b1a600c93f0ff12ffe0ea82d297fb170c32c4bfb87d614725fcc51d0be6197a5fbc5990a892fd620a84a308552fce2df85990bf12fc6183865c97df14ec4b74bed93461f3a5f5c0c905ad2fa608e812e97cf0d241a1831711bd2f9641c83b697c7191c5f0c59717bf07042a24bc7978e114a5eec1d516112b5656a80ec97b70c04181867c97b30ff433886f497af18cc17f89dc97ab1fac1db4bd383aa2f4616982d702ae03825e7c54f0af52f360b587909797201c1db4bc9835607c25e3c0dd0a1611325e2c357070d2f0e13681f0978318cc4ee4bbf8c662ed25dec9dd10152eee1a88548977327d42a24bb7894612a43794ae182da06e40df8ae0976b170c32d4bb38cfa1b8c1b74ba18ade2e825d8c1c1175f0d5c2a44bad8382) (ReplayFast.packedGroup 6 0x154a4d3cb07068523ae3f385690fe51d0e0e5874a8e5716ec30240a185f219aa02dc05b01421f0c410873717ce1ff2050c05b104630a43ae872b0c22028431d842b15da006c40f881b0c5618a41e186f3014e329a050c05b18521cac31388310eba208c40c881f10361914255882719e220ac05087c28e57016c39587c28e7f105c216472b80b630a4411875d0c8212ac41384af094e18fc40c881f1036167436388310142290c41546c7990a33e212accaf11d5028602d87810ffa25644108737014223dc57d40a190421cdc27e850113c6038419481e905b5016e614805b01421da45a587588143016c614862d01421b1c42788730fda0aac395889904aa1cfc31f472b90e6213c31682550b3618fa363cc2900b6028449f82270fea2d1c3df44f586860d2414e89c281430284427887319ca1fb2050c62d127e190431f87e50fd21f8c25384af190a317462f859d1281016e614805b01421d9c395875717ce1d6a09cc13b028a146a050c7690ebe18b432084af094e12ac31f82270ee2167462e87650ec21bcc36380a105fa017419b82b1043e04e417240a18eca1d84378870b0eda31744a0806f04fa0cf419a807105f20bfc101877709ea07543ad87670e560b6c0648a1d0ed6028406e89a680bb0bf467f833680b730a402d805d044e22643a1887517e2202239fc62d0b060b843e782f9121910762468616851f107430b405d80b630a441d8c5f190a3174316863f0c820adc439805f0d8a19f434f83c5109e18b42ce8941091a124463f821f00ba0b9c15980b7003608e600c854880bb087c17282e7056619dc0148d0304f1016e614828f11ca167c02d862d11ca0174320417384b6094c0ff405d8b4a167431684a70e7e028c11c80ad014e3344376405b91ca16942ce862d02e610ac2178c79082a0d5c5e283dd07c2016c02e8c67188615446694bc58856105463c8c630dda2f1461f8c5b19aa33320b9c8e50b4a167431684ab094e05cc39fc3d90e7e220c5f8880482e733ac631833102e630446318007037615242108c8099ff04e41714ced84a61372669cc3f186621ec441888f10be21fc14f840b166930466318ced182133366088a5502762992608cc1110221dfc3e08817101a1cd44038803121a0c6c4f18cbc982330441a487dd053e230a11cc84d0e761f1c3c2823910010a3e614862d051e1902644c5d50cc531e6016842f01e6150403b8204978b315c5e280a7015a19dc10ec2b1037608725e2cc57085610bc6758615082e150433b821d83ae08740d4428f985212bc25384ab19fe18b41478bc5106e20cc424859d0dda334c0b94bc58c5a31e42ce8bc498f30f8463c888e978b317c62e8c85095e129c2558c3f192e108c17f833701ca3332147cc29095633fc2cf828f10861e0c41f87c51a022f12147cc8518ba317c14784af094e1674619428f990a317462f8c89095e129c2cf859d051e34060518427193f323c2a4428f987e220c3c4859719d61cfc1ec8c630e0a0674676885f081614cc68084fb13c60a3c64f4d03866603ca644c4af094e12ac43d859d191133fe4728c28978b1ce441c8cff1a020fac2058bc5106934062998b2d051e278a67fc61919fe14cc29883eb0816120c41a803314aa0e14064836908a933fe27d850117ca014c5c64cfd853e020a67dc1c1058533e667a8cf792820584181833699eb09dc180833499e7072c4ac4ca7994e19fa678c27f0bf2321431f8645067a0cd4314862b095e0584677c25d128133b61ab8a5514ca10b409d8c4a99d70d740e1854899d312ac56e4255855618b447e82bb133618fc05280ab03720f1400686770d8a1bb424882e705c6095410f4ce590760aac62e8c5f190a23f415d8691014a02ac6724ce78d2233960dc867299c303540784cdf85fe2b1a66ec59d0c7d1ae63678288847308e409b41738dda05cc01680f300ee338c35c4cdb882a10a266cc53d12b933565fa8a7f175229ac37886f70e160ff428f851902c613da35cc279185e19da0b9c6f10e161bcc35c8c5b187e05cc18280ed01e6197401484f3082603346404ccd92822ddc1a68444992f21744a04c8990a62502642c27d18fb059c19e4c7985fe196a11cc04f160e08e263bc5bf0cb51bbe37784b084730b1411c833e98e712bc2d1863c98cf0f6c1ef851898af0d3c1a58428989f0f6c1f085f696cf2d9c1664c3f98c62502619c7cb0f8e2502483c0a3120d30a60258c2898630bfc19b4c158b7a1542087c2830679012e325882f0096043c423874f111a20545f8c349182a0d0a087c775113a2304087863318620c1c5f88c3d188e197445980f109c213c401985311152117c4374c31986e18cc4458c330ff202bc15582bf18ce06fc0dc8c30986724144458c3718ce1a5438786910c66211c6198c7305f20d0a619cc371116319c42d8c4e821f211c4648c111029012e3258775113a20bc025810f18be1dd405680a7127e1fe4445885b1866232417f8cdf01461dd46478c9698671dd405680a71116216c66f8775015a029c445885b19b622cc6198533081621bc01982050406067c33b8c5d067a30d60b3867c9867138427e88a9143a032407380e5102a080c654833a985b3354078410f8c9622740258775105e32940878c5502c2338462d80ed01e609d446480cf03fa07ec4548a650a920d6c619851d1166)))) (q (q (ReplayFast.packedGroup 6 0x37fe26a85af0c9d37be2ec8dee9bf3061c6fc4dfd9042232a6fdc29b14ad37e60bb806c9bef11642264df58b5219226f9c07300ea17fa6f8c18306911ba618c8343068236cc3744d3f89322a6c69f86629bdf13f43314ded8bb2198c0ad86649bd701d4038851c822f045c24f4de98536181a6f3c19f057537962308d070c3615ac2ba8376955319ec38784f694830a8c14889c3068629043334999895626645544de3837a0aea5bcc2830b462de26f0c36b088d377e0b480f09bbb12846d14ddb81c6037a0f7c56303dd37662cf854295df05ac358c4ab0a35010e23b840b073a010c04280870d6214d424c8aee83df17644d285610a7609b40f74dd788b6037a6eac59d037623a26e9c36b15d5374605380ad0ce524de05f89369b9f0be419a47378e6e1ff26e6c4a50c89372e2cf8dc5895619126dac56b0c413656252862b0c8135fe2d186449ad3190431f83c5094a1bb26acc513158d348e17c815f067d329e13e8d589287057c08048ef89d6138c4a048d189c2348a39bc737194e1f8239bc7370f4623d446847378e6e23464a1882a8e6f23bc4178db510321cdc41888d1104623e43ae8d7f0ac6186c236882702d635a41f5819b0b2e183c13a833c9aff234441188f90eba36fc40e80331b6a20644148dc5104e05ac6ca845b104a0dac0788d7f0aa936566e288ef105e1cdc0e08d950585372615682ba9b8b234441181c10f0211b416180a3126d1cde468882311f21d7430f894308da20ac41388f50e6e1e8a6dec16b1b030be419b473791a2208c4158dbf103a36d440c816b0ca21cdc0198dbd04ee09f46e2856306ee3604412845b08a6371e06480f09b0305ac40f8d809b8b36d440c88d1104636fc40e8dbd04fa09dc0b58651103e186c22d88251b0336040678a47066d370e16182bb1b8302ac5b74dbf88e2273a6decdb5103205ac6da833d103136ee348867d0ce62dbc05282bc9b73167c5ef49439b6a2064477882f11a2208c40d881f0c3e252c47c847108da20943ae881d104e05ac1fa8c0b04fe0a0c3d18d471052167c4a18d729b6b208439b8db517ce1f0a300c601131d36d66da87c29b6f038416a4db590421cdc6ba87809b67052c16a4d75830e05dc5838d749b5b12ac5ad48d18c3e23bc41788d1103a119423e8477104a1d746cc882691a3234441588ef105e167c55048d18c3e107c477882f1b5a1d7423e846908f620944138413095623426d6c61f11de20bc6d68b5a9b5f096419a4dad9b5a02bc6d7881d06ae23bc4178975085e20942558461104d36b62b88dac9b63199c22482d49b5f23bc41784ab154a209a6d6ccc30f4536ae52c82d69b5307042a64da7838207fa6d2c301060625026d1c351087126462ba89909b3f166c6cf4da184f62de44a08d9f8c5218fa6cec5c70b7e25026cdc2c313da0af26ccc413015e2aa24a1c4eb09c6147c25685ff0bee09ec4a14d6d9ada0b5a653cca70f85365e0ea855687db0fb44a04d95904e20c431389f31046028c6c2496588ca25926c9c5c50bf9364604980d29b1f0dac1c24d8d8d4e034a6c5c45105ae09b40ad832e9b13170c5484d87875a12646724d85886a360e25086409b0300cc0b580f09aff03243fe81d505ad35f600d8a3c8b0b161430b4d7b8b3e066a6bcc3510a8535de0f582da9aeb237c1a04d7387ea147206fc45301be11326b8c5b50c9d037e0ac80de9adf170c2a84d6d83c225626b5c2d305f2197a6b4c82708ea116c3ae8b3302d61472679ccf30f8535563178d549acf1b9c371869917b6171c32f4d6583821f826b1c41308813586180827b0675308e2cc8c229abf0d645b74d5d819204226adc09b01a535660b6833c9aaf170c5da865f0c5e2eaa6aac6311281354e1aa83809aa312f421a4d4f8c6219625c8c3f9172135365ff85529a97110c30889dc92c715bc4b14ac186ae2b026a4c3571431351e2b5861c9a8b198c270851c9a870fd42fe4d41897a192a69cc3d30c9534ae2748518934f05ac19d48ef934e23bc3e149a7934e34ac411875d104a34e432584a114fd34fe18d85e69a57187c23a882308fa269c4128d2b1a7b12843254d3b86ae0fd456049a79a76299c3ae497d9a7a269c583817712fa0d0269ec18705460d2269dc61f08ca116c40e88231a6e34e605789050fc134de3258d35894229aa699c45b0c3534c65d8881c9a5f09c42f34d2d8b5a0eda695c413083e2342694c46d0c3d23be324864b0b5a20844774d27898a192a692c27f174d25364a68434879b0f341b14d2398f2198a690c033070d347e3fe862d102934760b283369a3704240838181018d3466051815f0215345e4f187c49a2b116c2264d1384da09bc3324d118dc20db2685c2671a15343e0e282be9a1b282c5884d0b836208ba149c2a70525342630d85630ade0dda683c4611601339e0df8ce69a0b05640704d0386da340637186ec99ff07042a449118aa615440ed891106d933e60cf855299e302ec21a4ce586c610c251dcb0705a60b540f68a3a99ab106420d88e8968b033c06688f281a3034450e4409854210245a24cd3817a0b32668c32302b933362f08664994f33cc1634c798b761542608c4e90cb12f163e982c703962c92358c40b08ee14da2c1c2e105c6160c08986b10de52bee2538640928b17fc2fc83f907e225124f1c2c7039625720fbc5f903ee) (ReplayFast.packedGroup 6 0x2d26776800f04523bd45058efd05da2d240e389d9048e04547884b4996921e82782caf91e092d2678e8b4910213c7650582f9193a1ffa776ceed136d3c6e0db823f152e07043f14f19901e394c40b4f1781720b1278ac1c10fe53c4e35a81709e0300cc1014efb824620ea567c1eb05a527a61ab8802847708a477a8efb1dda08a477a8acf1a5a165c11d8f0113d13c461e981329e032f7c16387f89df30be45054ef798ae02a43394acf84523bd47804a0d816202a45068d9093d31eec4f489d893cf14ec4f38a0a93b3003c567829913b12dae5b5824493cf3bd41148efb13ce003c1148ef51dee3bcc13a8a97169206bc12385971e2215124f3cef5001e2b3c14c82631df2279a788cf0f05f23c4419a87a49e230be40e087f90fe6394c3fd83230fbd3c3e3db81c10fe93c3645f859f11893c2e64e88109e13394c64e88489e0f1eec71d87b69e0b1edc3de8e530f693c0e3fa827f0f3d2d2611482ef05ea054c77a800f1dda2be45a44f01835e091a77fc62713b93bf61148efb835e08fa77aceed1de93be60a9806c9def3bb4269864f1a5b16d46964ef580a626da5a4c2450b662d22779c1cb12312ef65de880c9de3167c2a64eef86c213442184ab79a721922018c031156d3bb608c89e69dbf01cc0794e25815e343c71282be9daf02bc2154c59814e2e8a187c30f05e51abe39a88071dbe061c62c83111dae1abc40a4ee193461f0262ccedf100e1cd40bb8a3106811abe76f81830e6a201c0bb8a31031620343fe8ee1102e1abc3ef88070e6a3b8476f818b18b20b22357c6330eb60aac15e8add015602942528c3d0576066c0db85970d5e09043e04eeb8cee35a2357c2ab1002086c17381131c021aba1e5c60d0796181a76ac7c11daa0b1a62cc817101a18cc05189f3101202fc62c4ee98b521932770ce6d1dc205dc5184ee78cba097432c4ee59daa1f02771c05f0e413b861a483430552270a76fc349053e1f02761c45b1bae36fc7614edd82320bc276dc58f05dd3b66260864a9daf192c3248dff098216a45e54ed583961cf2769c0f101e6024c06a4ed18d2a1aa406a492f88a634540108a1f125e0bda767c5a5095a1912766c62719ba066c32085a5094a25026e0c2c30576370473d4ecb9cca28ca764c1bf037219da4fec9fd02e13b1e2708ad09d8b344c16d4b87885a2e1c2a44ec396fe0dda760c5b30b56332275fc4bd0c8d3af62d887dc96c331045b04ebb805a377a64dcc6319353ae60178ab69a070d346814c4b869e312a5bac00f16e92d861ef8b6099030d2c64049db9886276a6d0c2831b4131ae1ef8c6a928b322c4a24c9b87be326a704cc7b1c1138362b38e0c9cf30d2c73c4d3f876a34fa6cec3e11b392e461ed8b9091df0f7c4774b2987be2ca25d5c3df1755340e1ef8d029c330d2c70c4cd5869e335264bc88f192d26167328984927b003c49e4eb7865636ca6fdc5b31bf5010e2b780429a1300946844eb58c562bea626c631189928ae65f8a2a9d6702e44fd4cbf8b5a32fa758c7cd076d3abe41083b6911322241db4379804a0de21bbc02506ed20b639b882c9d5b0cd419e82fb02da19f2755c1b103e130561b68c149d5309fc0ff4ea789321432752c0a3020d3a8e31b86169d4316b43244c1d86b2307274fc891076d3a7600c80b49d3736243f74e9992f61c9274bc5ad0c993a562258449072d3a4e5f788b89d232c8c29f4e8f83c225ba681c4e909ca340a26bc4d70a393a36010802508a538960de8e249cb70c3472d4375804a0dd2745c749127a2c5a744cb0711ce01b2743c30d05a53a160f2831f05a5361e26a864c978f34546c38bc69d070d8c21c4e819cca004273fc3f702da147a73ec3f70a3939ee66e8d689cf30d541ac88e89cef13a44ee8611088139d616b815705a539ce31386589ce30c8c3324e6f92f62c5a736c34906820c6c6fc4e6b86c6293a4c6c98d05ad341616a8d050ccd39a64bd8b109ccf12ec24f494d929a10da732c02100460b5a5b8c15116e1398e0f2832905a5398652d89689cbf38d416b4e5d85a62636011898c9cb70b540a88a4a8297052c0704e598b86167c2fc41a58c4e250433e859d0b92162435e8559034a077272bc3011cab173432d4e538c4e2ed2728c1c913f525c64b882c6954b15d45524e4f92f62c9271cce3905a539360e487289c9707243984e49858e391e0e4873c9c6f38dc1694e4583922c926b5c4e9167e170c0ea8d6a9c870cfc1398df89c830c341a04e3f83922c4271ec31b11ad38ee2cf85448a970eec2a54e3983c21ca271bc1e1162138d60f089688433010410c4e33807e0862479c16d06660b840d0824d11e505460a880e0805702ac01580f29c6307ac16b4e2f808e0422043c211010e085251fc78b076d05260a48a3e945b22245164e2d8ada0dcc2b047118e220042715c3e907ce198a1eac5ab07a938a6551863c9c4f070415780a5057d33763148cdc9c4b150407484150859388e2cb85429c4335e42184e1f8362083a16cc0d705b1387606d845d08a5386e2ea898e927724ec2a44e198cde1b741af4a2f8bc628ba70bc37308ce29da70ac073148d384e06b81089c23057c19e4e0f8216052c0834e0d83ce085c085810702960a4a705cbbb08613826128851f0a3601ec0a3867c9c0f1af433e4e0584a6093c2a94e0383820a1a700c1bd0ced)) (q (ReplayFast.packedGroup 6 0x43a117c2f91e91044e035883911e20aac47e80190152044c17c82ff1e7e2242089c78b039e22341f183e7066a0cdc0af81131dae21f2089c00d04f60a0c42683d902ca1a4447986ad0ce618dc08981a105bd01ae77c822f05f200340358821177e3c6a035c06b045f201c0068f3f112208bc44086698b863532248c0a5015619fa1d9c29701050ec6020894c87573c443b341cf839e201a032c0650f590b9e171833500ba19042488da0839f003478f8a42813f0dac220406580ca201a034c2e7013e185a032c00d00ca20e413f806907ce0fa419a82f905e2208417f866880cb019478f8069039e1fac5258821055601a40068065109a0f641d883b3075618fc2cd88fd0576266c05181b9037e128451f81311dfa062c3b3887d014a3baa0e7c1f5058e3c9c0e749b786b6150a47fc3510a991b6e12c81fe845f1b6c1694069876201a408e822f1e860192117c06507ce0fa40cd8f07112101ae186880680cb201c03588211e5e20e444681f507620ecc1f183e7075638ac4488633045e1d9c51f8ef5030621f44eb87eb055626dc05187cd00ca21e45e082f9067e23fc43a84d30c9e08f409b406580ca036c7a5810108ce011a4dbc9d711fa1faa117ce2b11220ec41d983ab045e1fac51f888d1e5e20e416382c9014606dc006806b104230dc42683d907c60f9c77a8a8f10fa21d461e8ba90d222fd4615422f801a01ac4108c371e5e20e4446884d07b20ec41d983e307ce0eac51f8ef510fa30f411784a109a626dc43a841711b602bc7648ba90cf908be0e08f410a8901ae797883900d60ecc18682ef045e3cbc41c830d16a53d362748a1c9e5f3cbc1d983b107560be479f889105fe3d2475749178c5e18c41df89169c0f381c0ef4f4b87ca0f9c2274f4996a61f327a3c61117f93d160b58d729e87167c0064f41801a165c2cf864f11193cfe1f383e90cd91b6e0f586da9e7b3b2437641cf835e073a5e4c56917913cee3f587cd1e4e0b1a79cc18306853cde325888c9e6b057c6144f2f993a0032795c0c9088d3ca62508e0a9e4706dc5d749ed93da293278ccdd10d21221632b8550801b003478c888507c60fa43024e1f83b6080a022c4cd0c9d0036006804496a7282c36d46c794260afc1c9c4270a9101164468f190c9100363e68f23008a1fac42683d907261b1c2878f351122066c1e2800d16a6071416180b11c3d2d4e31384a107b20ec41d983e307ce0eac1d3848d0916129c51f8ac71dce196443a830316a621e4794852f08de11ac220876710c20dac01585cf02ce3b8a794c15f030a1d9c05580f3002a0b0a5a9c3e507ce1d0622b844c801b128479b8f190e820ec4034806507660eac00688fd05863abc0db8b52801b3cd4448819b078a21341ec800d10ea02a4253859d0dda3c765b78de30ced003679a889103360f1431384a10a1e3c741d3848d09162b1c7738659001a0ae430b400d883e028c79a8891109a0f6415d82ad055e2dbc337800d147a1c745ed86dd0d82173c642854903ba0d441af855508660dac22b88789e3b107c1e2884d07b2387e2ce86ee8d8f3c7402287eb110a21f41c986c70f5a15cc4308c1d1e563cba363c0450fd621f442683d91cf6070415d82c30a92006c5b743939e3a1902022c8071e46221478c83b107660eac1c987ad0ae61b1c3e681cd059628fc0e680650172011436d8e1f04811b1e14d87cc87273c7c1d883b3075618fc320839310ea129c51f87cd1e3e190479a8891078a21341ec859d0d8e1d9c05c8f2887273c7c32084a107620ecc1d58393147d3cde1f183e704ea0cf40af85329e6b3c6444283e307ce0fa4305866b1e6709d46e74393817e0eac21c843507260d8a5a9cb5304813cc62558b149e5f21341ec8e7b16de0af2796c74100d2019436d8b53038e0902795c4a5109a0f6460e8e7b19ba18fc5b782bb0c2e06f404c8b4c9e530b14793c1cb0db53c8e79188389e4b093c1004f23910a0f8c78c83e90c160a7c3e64f1187ca0f9c7884d2389d22774691851a9e4306cc0f84f1f87620ecc1f383ab07d218b43138eaf15a2224278ec6271df13c6644287cd076232fc76085971e32066c4484f1b910214ec36d4f1987620ecc1f383ab07d218fc3168f071d5d3c4606d84549e130be477f4f0795a2201a117c1b5045d3bf61d883b30756060c51f4ef583163b5e2668532936f12842698ed710e914f6776853b0a7a3bd2495c4c1125514f64e5897b136e193c25084d309aa130429e83b30fd6220443e8875179607846b5887914a225943b3886114d702bc53549b78b2e26dc32584d310ea18742ba8aa110c114f629e8efc9e0b1f446c487c89dfb0edc08c81b505e93bd677c85e51de926de55b864b098226da77cc3e907ce198c4484ef59dda17b455b86490a7a16e2776c88d0bca1f6a721ce751d0a01b25b4c47708c20dd25a4c3f50bed179629d83af801e08a477a8eed16922da42f28ef9075d276644c87f50ee236b445745e595f216cc12243af9dea08a45a48b6913b22d8c77683af0476003c2f28e4313623c1477e8597048a09d419a88411092394c4214f05836e3c3c11f8f05193a3c6a77ec6391e0e3bf464e8bdf0fe9390e1868e429dfb2104784884296933bb41d7823b001e08a477a8b49152e2d9412285b30bca390c17c8f191021390e1148ef5001e2a5c11f81ab1c85) (q (ReplayFast.packedGroup 6 0x9f45ed5009866a01dc4fe5005a00a209a803c7d3200b179459250038a360f6425186f09ab718bc4ee83031ab6185a4d0cffd13421e3a800cffd2002224c439884f0f5e22742748cf515ba066c7398fb5894a12b42c08fb509b9400667489a111513ffe7f48fe0934313a47fc8a1d06de26847fd4ffd860634727fdcd9101a6026c15e4ff989d2358a5d9c3dd17653fde3a88831111a1f727facfe910453fce1a68e7710a1340627489dd1cee29e428c862f0c620dbc1dd8d009fe30abc0694cef894a12b42c08cef09b93fbe3c78bd70f01356617f8d5918613fb64548bd7105d3f867f087ae9fd716044a087ad1f953c2605d89e7158a236401080230e9e1ca478482da9fd31f3c7f3c5e50e593f963e88bd70f853f8e2698be29fc321cc4278823055618cc17f8c3111e223f41718335037e3e127efc9330f5d3f76499847e9fb702ec3964f0792be1f3c7838ac49f7f23c447e8335037e3efa7ecc16d0a2606fc0dc8ef70d213f5e05882c29fab25a447e895895c32b8447e4d3192020aac6984fd399d22c4234dc0b3187619bc34d404780c2053402381009fa333a43cc4fcf83ce0b5c73a80fd1f313f365c588429f973b9c26e86589f932f5c45448f398620cd447e88f1015202c4479487d90fa1f6a7e3c7d11f8b17943944fc38a72342a7e0cbd710593efe05488f293a307b44e84fbd897e13445ea4fbb92f625ba7dcc0db13062c5a7dbc383143600d270ec7011c393e1604a88f299df29bc64e87ad1f0a367c0b28cee9f6b1eb44a04fb3941627ea7d8c539076d3ebe11d87288d9b12843664fad8302040a7d5cec906a61bb27d3cfa70fb1112e225866c9f53140c3364fa7900e1e5a7d2c18d02f601b26d8cdb10c3d2d262dd8b48937f036c4df4de98ace37a27d1c5030cc53e860c0806c9f3f23e444c4f9d812a28f2796c7791e5a1e727cdcf910fa53a3e74782d69f330a4c46949eb853227ac4b74f9785421bae0c086ea9f2b181404786069f27130c4444f918b5a0eda7c7ce6515ee28c2580c4611a122c027c6ce6515ee0b4c16a81ed01ae01b27c4c03d1f1123ce0b288f29f1700f40364f898302042a7c3c5090cd93e1613f8d429f0711ec06d84531f0318847bfc56b0aea0dda7bec58119d93dee420853b12b93de61bb8a769eef2b1473288d89eeb08ec4fd4d878b6a361a7b9c57f128129d62b38a749ee3296c58b4f6f898213545e54f6d898213544444f6b92661e4a7b4c02707053d9e52188ae9ecb0f041c04f6386460b6a7b0c361076d293e2d68543076e0d445274f5f83ca01b2777c4591ddd3d7632784cf097a3a7a7adc9ef114d3d661fe85189eaf17541db4f5592661e5a514c45f14513d4e451853b0e513d4659688888e83229c27e874083d707ac5e84f4f8bca3a02783c4d509823c1a7a5c7b50a761c7a7a4c53b1d1a00427a1cedd1111141e57b86670cca141c7a0c5dd00d93cfe5d8889c9b630c646d84f3b97ce2c1a374c98f1cca1ba279bc895099a1e32797c64b0b5a13046624f2d898216b46134f27866e3c7e0a180f0910322043e24f1b84a236ea788c15105e13c1e29c8cc49dfb1e343e78ab70c92192c2d68ef989820eda77ac0a301dd0f3625e83cc9dd724cc3ca4ed7898a0f32744ce430a8939b649987789c8707043ce4e2b8bca1cf2711c51f091613da706c5e50e3d37e666e89409bc7382419b48cb8bca1c92006c00d119535d60068e428bcb00342f243af801a0eba57ec00d15f934b60068d2c9a9b0034736423b801a08ea4f3c00d13cd0526006814897e30034744497d801a25f25f3c00d1ae929060068a40975300347064b75801a37e227ac00d09e928ee0068a3a852700341494b53801a2fc2583c00d17cd237e00688de960700345ba4a97801a2a5a1dbc00d076d2b7e0068ade95f3003458342ed801a0bb257bc00d15ed27c600689f0938700344e14ae3801a2c0a518c00d15c5281e0068af8930b00344c2492f801a28c248ec00d123909a6006826891b300345034311801a0c42036c00d00d9224600688d8911b00342f28010910300342f2895c90fb00342f28b1090f316b474f48758a761c92430c1bd169921360578a72879b0f3421840898112023c10b48398a761cf2410c797100e20b21f4c3e910d5201e00685e512dd1fae0e08e0a8f9b14ec3a5478b91262ec443247678a762c921f4cbb111310f9e380892e87cb205440484d30efd0f8e44d879709a623121ecc51b077a14720e7c89d0f32134425f8cc88227134c25e84cf147d01ae29d845915ce2672032c35714bd003679d81cf111a003403284d30f1501960e78f36801b21d4035883900ca21e408982f91e7e22441808303100e29843b380af001a21341ec83ab96aa293430a81a3085a00746dd822f850631f2089c06510f221d40898821100e08bc05783aa845f00341f483e7100e2b44448806b10720cd415e87eb0c26196c2f8854280cb21d4089882100d620e411783e30f9a019419a82751c463cb21f1c88100d620e40068335066e0a0c13d8351015e1d9c05480b100ca21341f283d907c60d5c4308041072e11e443e81650d2219f43398b6f1bc522062098113104210b43f5c06b1072003442683d907ce0fa415e82c3066a0cdc403861303460abc00e828304f62b4433b867d188e2242117c875022608bc41047ad82da) (ReplayFast.packedGroup 6 0x13a43f7907911e6209283cc4e90fa22c0c3945077a0ee01b450e8e851842209283bc06f203e287443b9077114a170c5fe8c710cbe18bc3188da4a0ef01042b9829313821ca283ac98d02713d7e4918f5f05a141ce09c841f08fe41c606d898ca0df20a4610c633184141b644f906b951e1e6a834c9d70f35419e4eb8782a0cb02e43c8506393ae1de209ccbeb027141864eb8fd0a0b72b1c829c513066d413644d9047817a0b227efc72d13621f3a558c0c913ae038c16387930e4e40d40d58ab09d0306ac1634beb85920b1c07b82d703563a0209ccecb02722fac4228849107e2104234847d08ea20f441a816f10752fae09c8ecb17d61fc43d98fc11f93411c3c84fc1920620b25f5c1391d962fac3fb87fb0fe611a423e84750fde1f9c0b787ec97d704e4765904d17d6231c464846908ea22ac44f84130f363f045a0882c9f833f7c3ee4bc385ae2f0c16a4beb97d63f24234847520a61e343e78fe71f813f2644d845d114e1e5c7e087d9075e25ba5f5d05b08d22fac4168ce91f91417e67488ba97d711a482e8ce90f322fac3ed505d99d222a282dcce91189413609c8ecb209a231c45e846908fa11d44558871113e1f744b98d3b118541660648aeaa09b04e4765904d0f721ed4234847d08ea1ec43d4816f0f5d415e209809ea0ab25cc3ca5053914e11d44494eab85de0b4c133c2671d5541463e783af0e5941364928bde97d713a41d789f703e22faa7e2c0c9143905be1b58ff882733b2c071813902de1f8c41988490f4a20fc420884719d220ec22e8473107a3f1441a50419dce146c28c8c4700f22cc20b7cecb02de41327ffc06f11b1363619a833704fa27f20b7c1391d9605bc3be879b0ef23f443c6847308ba407c3c78d8d07c2410443f4d8d89d233d47fe879915ba12b425290370f2505be09c8ecb01c605bc3f487fb0fe61e7c3fc8fff0fde13a477f830320861fb423987e706d611040188447083636345ed5043895640aa7ffc7f908ba33a43f6416f82723b2c071816f0f7a1ed43d587a70f763ff43138ce90f5e117423987b10f5213a4608836b0b92111c55ccd690aaf1a9c7fd416f82723b2c071816f15723ffc42e888f117a22ac44f900d08e621c41b58441088a00c42758ffb0d521a5413b81db066a09742ab4fff9d9604e40b78ab901c63eac2398fff07c221fc43b90419522217a7ffc0e31d962ae47d58473203e3ffc8208869114622ec2748cef83362b7467a8cef1ce5410680f80e320522b7467a8ffd095a3564252903709d22ccc4f38728a06f39cc2e48941038209f46f58204a053407c4548fc510dd3ffe3ea8fff203f0d341a7885109d211027ffc7d10f923f1627490409f57225c44e889310e6213c3138add09d240347fe8c11095a129422185c91e7b1bc4597c6a51ff52ae655c885d111e232445589f309562b6430986290c5629e432280a905760f0c79e4ab999d23fb41f687da82df11740b78fff113d05be233813902de217444788c910e227cc2558ad90c2618a43158aed01523eac15d416f827233a4445885b1d9605bc1f6882f11e718cc17f82ab11e50fb61d78b1082df33a43ed413995721e0c55c883f10921e943f18ecb108220cc41b80e31f8a20f42748139107611cc05d84d3106a0dac54884471592110401885c90b9a184421c89dd06a2050c1f68380827320fc42484e90826287406481390f8a05bc363c8190d6b18cc597416f8f4a0ebc80f82f903821b1a09cca7f0a36146409c8d9100f21a9c35a816e9f8b1e943f1845d08ce20ec5d888349f2f0ddc22a4ab99d96413455c879b15721de481480db01923b2c7e28ecb2052036c55c80c91f2e107c23990430f1d3e5e3c784e9143a1e3255ccecb1f2e1fec3de87dd15723f7e1d787249f2f40a406d80c91f2e1ec42748a1d1fbd3f163f987ef09d2111c50e836b0fda11cc3f34f97a05203dc06b80db0042032482889330c323b2c071847f06f63e5c81b82ff104a2ccc50e88229f2f038c4fb88d9158a128426084d51f2e0be47e28b23205633127cbcfc509d228747cb505192661f3c827cf4d0fa141363c888b50fe21ecc43d80e32092411c413504b80e227f2823d0470fa5412631982ab1862317402e89fd05fe01dc19a5047875e2c92822d025203d410e27480e30f261e143c3904186d64034220503f9cee40f63c9903b86d61e1a81ac3dd069a104c2748a2713ba197c31786310b9a40d4817c3dd06760f64817827706d6137281cc7a317ae1ec281bcff31fb213a45eb89dd0cbe20a440f88230c2218bc31885c30b9a2874817903582ca05b48194fd98fde21dc44988a3104a18cc4788c3d186223f432e8e571fb140ce6aa869518de1aa46c85031863e0b4413382eea05f0cec1ec851d04fa2f627c5c01f1f153e5e44b895f144e3e5c44c502d8b5e2f52815cc67060613a453f8a1d0a3636440b686a717b540a616b8ecb05aa09b4790502783660b6a812c2db03620bba811c77d0f1a2ec43c3502192d223c44ac501f85b60bbc13381f0a03b22a47a6889ca0373f443c65019907a405e2748b0b83ce2c2a80ac53b12d12c2e808861116160b5a809c4e917d72fac50e501183ce29a44ee4f9d80323e72807c1e7008215b410b827514d20cd234ecffb0d4a1aa434e86951dce189c31884b4a01b185420d82bd057606fc0dc8a3ca017))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c70c438981b60e2282dc1391fc241dc06d905aa0ef3fb43138add1886356440d90371049416e2a78388a0a33f844f28fee8713114c1bb8451086a10dc24c83890a16053c08150378c4e13a456e84ad094a395c7398ffd0b9225040b6833d206701ec28e502f8a9e40ac0518b5d058540ae05d9050a05340342214fd982261e3259dc4e90a9e0be4190903f13ba289c73b865f1f1618bc318902f02be040a569c54f0272038c5698f7916762c8c7d58fd916323c227ecc89d039e3c2259dc2f91676416c56e4b3b81c61d3c59d902895a72b4c7e2d01f1ffa33d43ed87cb0fa2189c56e863f09d20f14252903695a73ff467a87db0f961f1c3138add0c7e0f142528ad3206d3de67bc8453208a009459d4fbf8f06153c4ae83af0f892eb65cc861317593eb639483af0fa13c865cc86131c860afa782c6111731324e1558fbf066d2fee3198b9896770c8418f806d1f163eb2570cc3119ea3ff457088f08aaf3fe41ee84e9143a10ec80f8413206a0c0c180902b0aae12a42518abb1bd640cc5fd89408aaf0c0c13e855717b5277e7ec82ff1049274e2728c9288ff3c8416d41399d9604e44e988bd1e0a22ac23f847d10e20dac23a889f20b2277a23fc9d308fe1fec59d80b90f352cee09c89d308fe267c3fd447f93a6212476581391e0a22ac45e847f113e11cc4388b3b1f6a02ec3cd4b3b917a227c239887106d6032406b80fd088a18542aa81d516761d441078215052615da7dac79b06d6227c3a8885d01c63f147da802710620e0c47888fd003a41dc84ac41b0126111283bca3d033e155223fc9d302723c1420f847f0f3641dc07b89dea113071c107828b053201b283bc84900823f1406b872514b61f740f081c71606083c145832e9f8b41e4080815f02ea36047af4f0581b6277e4c1872493a7277c4e981391d9622b483a8469114211f4433836b08ea416444a49d393be04e476589d301ee260c58b847d1e0a1c546c488f50e953c1623487289c731e1c6c4879493a7274c06489df08ea11a47658e3920ee225a71cc9d301fa035c01089df08ea11f409c8e391e0a218c6c488990ae24222782c4e91f8938e607e80d708fa11a484a8e3900420b3c10b8263052601b414c8f04a12b21942b888a507ea170c2fb85970b3e192445449d38272260c4e9895ca127362444c49d38272260c39389df0272274c39b898308d22f5c39450919b121d2a782cf05114942360f2820e93a741e44e982d520130c84732806c93bf04e44ef9009212203dc846509193be41d409c508d9c8a0b2a804c9df1d9622b409c90750192036c06b80fd114242342398895143a13c441f887b01c64244413863305fe30c472b9008a123422c592508f96062c92846c8a10fe21d1c433836b088a154430a85c30aaa22bc0ea82931676083a845cb030fa5365e17c86571b2e0b42843c6730d7607727cec41f0e8e214c0718fb5104e18cc17f82ab11e20b8c47e82e103423e7283ac98316493e5e05c87829e9b39347a682cb039307243964e4d9c9a0b2a6f0c9d717d725ec39349df97d6277a566cac70f31277e7658acd13be1384274883d01b6119c7cb49df959a3b2c42089df0192036c41e9075107611cc6f08834a0eb287441e4ca98882184432e8ca90aa9277e56690748dd7010439c8bc1144e206442189d30ae6277c149806d0dd6074a83ac13920e7260c4ae4fb5817641e44e982d5064201b25fdc5c918212b36839813903ea3b2c0718acd17f641d4064802101b639f41ef84e509da13a445488a310a2189c31f8add0a260cf419b8e5716f20be47da907b80de28c27dac4ed07be238273ece7d0fe61f9c6f087ee9cfb407c73e887f11763a763138add1ce6066c7fe8ee71f6939f680f8e7d0886111c30a861108360f741b5865910de17246b482bb057a1a7c74e4e7d90ee22a4432862715ba39cc72b8ffd095a12942e4894102da39f25fdc46708e6224c44b8873109e2274274862715ba12b42528e7317fa395c7fe819b0b76172444c8597128215cc0b68bfb0c0941d6566907302723b2c83a847f0d0213a44548add0a263f764e483368d03038c340908721021e4c071877d203e3ff43c78ffb0d4e41ec05182bd0c2618546088c43088217241b58d6910dd1a067ee906f20fa407c7f68ffd03362b743138e731ff60f142528c430b921a02843c0bb20f2274c16a82f9064201b4563874e959b41cc09c8ecb159a032401080db01ae03f484384731126225c27484430c222ff444c857321130a4c4e0872ca10f11fc499908109d21e3a840c78f207a111a83fcfdd16660f7c27487ef10a23e127eed06f1fba197417f881d1bc220927eec6110c66110c4124acda0e604e47658fdd08ce11cc449889717ae208c4e989df12be1cb40f08989159a0be451388989fbb41cc8408fdd09d241fc3c74f8585560af415d801905560bfc31982e318623e1419a5081a0e63b2c84090859ed6225a840d07302723f7483f8fef0efa41ec051908105f2262416887150e52420e0ea8a94a103284c15e507b939241ec51b8100a0f7274c00f803b00da0c844c4871520f61ca283fc45d0f193f76839813920ea3f7283ec7e117ae1fba83dc36b1ced41e601d8181020141d622e89830e593e860ba8fa0a0e704e483990750042035c7658467019223cc83bcf4d114523ce80f907707be) (ReplayFast.packedGroup 6 0x2ae643b88511f0a20924e8c613057526e684182d2934302f44a6469d9e5632a21c4ca7710790c2629c8bd4847738e43c941e984fe3962081c7d10f9236243eb402383d2008c76588ac804b050c2214023804607a47bd4023804607a47a54023804607a401280b91d961e4a012c02303d200940818ae1157202ec4d04103820602ec3cc87930e4e2b7456782f920a62b32081d01b1fd233a47768fd280ff417c44b402580fe009401180e320fa2d6405d8fee80ff008c05181e900fe33ec3be407f93be40540518cfa804b008c0f4813901b6009405d84530e0214ec3c9402581b6008c05181e9027200944d08fd500fe35dc17c8bad17f61f8203fc07f0fe5009631c909d03d200941c48792804b036c31c8023014607a409c84530e0208ec81282f90faa385c79087e71e0a2aaa011c2c900461e9c3d581e9004a1ec427481031d3a1eea081c023027226e401180250f6240e43cf84e90f4e1eac0f487b50272038c3d787791ff2104c50e80c9140a274418487a906de3e2c37086e702061aac0af896c861313a450e87a706ae25d405480b10a9206f43398ffd165d0096011879f0f4e1eac7c287a3027200943bc40238592008c0718ab9061241f45cc8fed1ffa2b843138add095a310c6ac881b166620948068ca70d3a110a5ccc023061241f409c80e313ca2d664d0901f1ffa33d46538b590c660bfc6218c9296b3207c59988250d2a287459dc6a91ff525b66ad90028613008c09c80db06122b844d0845109c225b43f08cdf0ff125b64b68c6715ba20bc42d8f8495c333a4417888b10b62b843fc4309827227941844ab98efa1e043c287891f090c26011830913433f843f643098046036c09c83090fc218cc17f8b988613008c09c80db03d201fc4ce8d3080ff215443f8ae11051008e16481e90272038c03f843b09d2407c011877d0f120c247e88b3b0f310c263be879308760c243c6902306f62682011c07f087607a40118ab90ff233a477f87ed05f21efc5918fbd1e112ae60718b59157210ec5e18f0916322e725e1c43b203e13a40719001178621cc677889c978733a45ce4ab981c63ff421d901f09d21f6c3e5862719d2066c55c8e7296b310ec80f84e910fe1fcc82f88bb1677189c0cd8e731ffa2ae680685811572110a011c02316761efa011c1e9087624cc4ef8a05203e13a409c89f70046032450e8f06804727dc5028f0709d2223400f802302060b6c0af82f907b2274c19d8c8313ba197c3178cec967724cc27480e30f9e3fe450e83dd1ffa33d47fd86a9194e1a524efc7d5075f0ebc58b407f83d204e403f87930f1e277c7e887990f1a2ac64b68adc93bf0c241c4ce1720450c2620f85391fb210d2096d0150fe501fe0f481391ea6009650280db1ef2114c4e8802500da0604081807f025a287c22841e98272038c0f4887b0f6620fc1c48309104e41244ef430983d20c224efd0650fe10e263d9909711420c2441380e310f60bfc3198e570cba13c46c643098a9e3f220f4c1e90612028c7cb87e31f7e2d62184c1e90f4a20cc41b81390612206484b883d071220ec4ef893b859606dc49d49df9032240c3f1438989d218cc0718c3d143a304406485c9185e0414069815f20061a92184c1e920ce07a409c9097107a13a41c4883b061207a43d28139212e20f43f184e91fc60e2684b883d143a032482041e993be07a409c838901763fbc06d8d8b05a90e264ef81e9083e153c09c8ab107120b2482d87ef0ff21f9459d4ab193be07a420f854f02720e241648ab095a72eec2194ab1a0a241f24efc9df03d202f405d841f205e1df24efc139212e07a44ef8ab10f621eec3d387ab206d2ac609c90971562275c5694ab18272425c5588ad3a03e1e3c3cc8789206d2ac609c9097203e2ac456987f916771fa481b4ad38272425c55884e9203e107c0718ad3019240a2558c41f0a9e1fbc56980211f8a0ebc00849df827207a44ef89b993721de24efc2c9027207a420f89330efa425c3c784e9203e038c806877b088627dc0648b3b05a907a60f48bc32062038c558854f2072277c2ab8bd70fc12f0e09c80db08a6036c38081b305ad07a67d581e90a9e40ac3c641e98272153c0f48bc31563275c3bc854f1a3613a450e8ab11ff1346e39489b10fa12f0e09c854f03d2038c5e187ef0f3e13a450e8ff9019240d417c902512d12f0e2a78bc30ef21c7c1d7879c9787153c07185571f5a1e3a0f4c0db08a639945e182d705aa0ddc0f481ab064201b47c582c71a353eae09c8faf1f5540c64498bd710453eae07190971f56425c8188873109e224c81b889ca063425c07190610fde1fe48218efe9f57153c8188fab0f5d40c6674905d0aae1eea7d7c1391f5e40c416481390fc22f5c84b87eea0630b243f690970fde13a450e80c90efa041c082801f02ea40c27d7cfaf1fc20adc2a7813901c6425c81c855713bd3ebe31c8faf213b1e343e7909b84761cb27d7c1391f5d426640387d8a063041c0829031010a01b27d7d0971f5e1de43d88a0509d23fe450e836b01921ea408390311f153ebe84b863901c6155c3c78faf0fa1425e06d9041820e041404289848613211c31382dd106620dc2a7813901c60e2441e84e91dfe30447738bfd2082172425684a50ce219ec37a86d70612015462381430a3a111c1b583fc9fc720ec7f18782a0ef)) (q (ReplayFast.packedGroup 6 0x1e822abc55702721ffa2abc1391352155c4eb87de8aaf04e4404880510020c0418180e319260dec233880b09d2104c2ab8ff90d5628724d4c9d702721ffc09c89a919522024233837b0a9e04e45cd880a935304e40718ca906f6119c4d48cdf146e225a66fc7df1016155c4074ca982721f7c649c8091762200a5fdc6490b2e36a25e1c139101915361e2854c975b01e44fe4b9d8b5a1f024b6c07720651aae1b78bb30dc21b9c0b686ab12d92e6e21d8ff31ff227741ee836f0c5e18c468086e109521bc2599ce2b0f812cbe0e5896e96170f845cd4ae199d600da566c549150f0d5c3e44a3789d2277473b8611088640d440449a99006119c4054875901233a440a41c985fe1ff209cc01f0f36007c42481390712072443a80bb00421fec20f8751117a2b8445589a910e201047c4810b1c1e01b40af81e5067a09d410787dd038e1c924d4c85d01c60dac7da80c9088a185420d82bd0576155400c819f1479268616182bb0a92151415682af003641da4cfc2c3183a264e15682af1479263615682af1af90e461c883768713007c44f801f071207243cd87fb0172267a1c4c1c9003e22d409c8ae111560e24013804110e20d5c53c8387094212ac1fa88c911863af43234389803e04e40e4879b0712028c47e88d58e4a20c458187dc87131d440858e0f030201b43ee81e50ea223641458831041e06dc47841c9803e072483487fa8393007c01187bc80ff317467340238f361f740e088f1119620c200fc139004601fc00f8021931a008200fc01f107e008c09c8bc3003e20fc011813910820724020883506ee2e641c441c98272008c00f8841107e2b841bc883d09d22d6441a8a871ad6210a00fc07f004604e40e4801f131a28cc46a498d8082268246ac13900460724020837714ee009c03f88d5115a225443386eb11412356020803b003e235451882f9131a2c5c0f08d75178220a24c6c4e916b21c544d4899313052356394898301ea39320e4c07f004604e40108ecb0391041e0518a6c804302f408382cb004223520e4c1c90272008c03f8e6515c20de4543898d115e22b472285c30aa6307c0ea8827041e35d414c87d2931b23cc51b898d1ad622624c6c4e9143a03244c64a878ae60d9a4d4c0b90f0d07261bb8139004629dc0e488ad112a219c450836b15d6032483a41c98272008c1bb8a771cca01fc0e488f3135228de4eb879293532e646b5886a854f0a4c15380d7130a384a0e4c1c91146225c43484e906ae28744ba80c91d49072647989a90f0e28dc06b81c8946f420c16b41c985262a540ea820f036e2ebc0e449a98172041c4c9c0c91e9923ce3c780b91c991bae1b586428d0315c44d441998ae22cba03fc07f0ece01fc3f886eb116620fc0118139033222543c88add0942189c456874715c202ec7ce88a10866035c1a8868110ce264c7b3468186d63da447941998c4e22b441f8e5710f6008c09c879115c222840cc8a370d02219a51bc4f101c60dac4798aeb004e03247fd83851b2e1aa419b80790d291bae03f86eb0f2127267a3844291e72d641b588f3019211142a886150cae0af468c833691e7365c51b81088e73036c4c18e1c8dd704e44f2813900462b8403f88a1115a1fc4375868180821a0406b8747164a078484487d28dd704e4011807f107e1fc444a819909e2104c071886706d611140648d970d02009c1c283371ff601e43538f128d031d1c083810901462c940c0817511fa2624036831f104d06665ac8a1d10ce0324020810701462c9447e908b104d01fe011813911e601fc5e188470f0621043138739004604e4570883d09d21bac5ac80d7106a264c5ce407f91e6008c09c807f15c20664585878e8333066405d8c9301922ccc55888a88333405c5fd407f91e6008c09c8bad00fe406c7e880e30f1e13a40cc80410d02032473e41998f1e13a43be8acd06020c0c4e480c901ae4204221844706f6185430883dd057a3044051810b02be066419e851d07b201bc2f98a8693932724566407f91e62eb401181391cca01fc64980c901ae32a401d804100da3a1483f4ca99926035c05d810b030201b40f28e851fca4224145820f036e4082649c0bb020a41e44c2407f97f613a403f901f1926032480e844707ba40da649c9831fa61cb25fdd05d11252eb6011813915c123ce011813911e62eb45e1cae120312eb6011884120e220f42748b59106a1ce483980c901ae110c4c98611173b2ff442146eb89d22d6441a8041021206040ba8f5f05f21baa599c4e9088618448084b0b89d22c2c01148f39d9623ca4c9c04113252cbe1498216957315cc3fa48f38272008c59788f3157239943c980410f1e35ac599879501ae264e2b9829313252cce08482d502be360255cc8f301b604e416b81d514ee0da42aa879291e7008c5978e6502722b844f288f30fde1fb471a901291e723cc2748bd71572208c50e80c91ad92ae60208e85140a01b40c081091e9e032450e87ce91e70104451889315723a14502806d030223cc0844b2f82720ddc53b8b33165e1e3a599c02302720ddc53b8e6516661fcc3f387ef17330dac274869c96672ccc55c84e917ae41bc40e8b5986d61a72599ce85140a01b401d8181021203247a7801114b60be43e884e91a952cbe274908101920b5417c903e91e703244794ae181b629dc567c9830e01) (q (ReplayFast.packedGroup 6 0x263288331083e00227baca5b0e613db60e5871e9ed3119430f4f679a361e52783c7c70f0a179437f454b877e152a74ec0ad1e0d34062f289fa94e723ec3ac421b9a021df2004c139043600247b382f919d2208671b8814801304e410d8f691d3a0bfc00486ab8d561e8a004cce9001110863ec82ff1041026e2ce863c8027169431e400982d60c04181885b1116004c2548f6d194e0cf45378bdb0d321a9c37e80090a3a13a42a48427084229cc30b809b01a90026254800914ca0ff27b6cca71aa93da609c821b1ecf23ec74e4f5984fe269a676c737044333b4177421b84422f1410d4c6d98da2a8a7a9ce750526083a73ec5891849358617c82ff0e6e0bbc5cd8ced858e39944664bf98f822ad6715877e8d571aac3bc433985060ce24bfc97f058d16264bd88dd0e610e8e67687c0844334f41104009884631ec34884a9156a03c410080091ba2069c30b42219cfa1624009c16b0a3e004c03d833c802705ac28d84e90a3e31ec62c8c5706020c0c17f8bdb00be1a4435386c501aa29cc078833d1ba2004c4708ab503f60e8c1dd8221085218540d4401382d629bc0094ab58d321bf4470803307f924ae49587d8943f3eec3dc492b8c963a847b6458991f639f2184c42706ba246c079421b802e1fc473e816b13a60c243f487e512561fd46b08ce7143e0be417f83030fc20bbc10d80130942193c2cb8a230b11004e181816b1ac2146c28f8c5914f613a41fc8bdb0d4e035407880ed0026246a50fc33b05062fe2495c0170efa005c3f88e7d06121e7c0b58baf0fce0cdc17c82ff0fbe1f8417782f1143e2ad42508ee912552ad63998a05052615cc28f83eb125616a455a492b92562ffe6ff8bd48613005c3f88e7d03ea05ac1848f0306760be40ff8bff0fbd0c263be81f511f60be417f87df0fc20bc46ff8eab02320c22759c2ef036a27ea26ec58109b939f609c80170eb21d4c73e89491d6539f600b813905921d6272cc9b313f5213634c8bab0dfa3d621bfc2590aa5005e1bf8017109a07043d287ff05f2049a217c5b517c90dfe09c884d0ebe293441d4017909a04e441f801710761d7c057883306fe0af45098513038239621bfc1391cfa1d7a03ac42f0a3e03cc03a8c8706fe0ff401c868b0df939660768e5901e5005e42681390ebe20fc00b883a9e9b0d745b74017815e20cc46d82bf0c26185415682af1426277452f84ed0a262abc076801718913d1e6f580f0851f2dbc1474f219b8632145ed4dfb8fa61e445918dfb1dba0eda789ce5711c13c2646c82a112253c1e01480f29e0b094c4704cb195b20af42538cb09ddb25cc3e74ee5979a0cda116c5ad045a0902765d0550ef53af675282f10fae04646ff8df51d6100261a680091ff20352752cd870e23179459182f102321c4271ac35b085d339e25483f10a3d2fe66b0833b1ab613b45fc4c519bfe362a2c4cd55128236742c4484d827238d44268769112a213c439889d02d60cf47c2827510463ff447d819b18a2165c0db8ce70f9d213671a8139109a1db445980af057a18541618a5f0a82066a426ce9d1b5a216c4264e9d99d21dd273ec0af121538761578e1c9c6b04e471a876d10f6214c44a80af127e209c15e82c3121618544068c6f14be00745b78e7d179a0cdc19e80f300e62f6a73ec7070e8e21ec31c84b30916284c5ed8fff0fa539de308862f193538d609c88751cee21cc7c288230f1a38d43e74c5182d60aec1618dc3055a0abc0558bdb0ce601cc4b686a518a203c273bc139109a39dc3a9484d82d62abc5aa8a4d109a0cf40fe8e589cef04e43b28f850eba2f0e5e187569cb3185415682af00ca297c1ae86730d0a1a9401c805518a237aa5e1c6391ee92cee31884e50cb921d61a7834b109e297c3b0454d8782153209cc13910ea205a558cff70f35232e46587dc946f026430b44938926185a4f2c33700ee094c62389fc83c7071c0f1821290eb2f0c09c87ff10ea04e44f28875027228dc59d8ab098eb31d40e74b3b8fbe11740718801100a2054405862715ba2cec2749037095a1294181830118223fac0cd4965901e20444058d8910050f367c089651a2a114c0ac83cd0a152ef60e3872696773ff440584e9100a2ef432f83350c22094c4b684430d2a2cea726c275066939164bd87289c73073478b4e358c72426a70ec0a90579385e0588d0e9b2f25ec396473f81521cfa1efc3e107be197a2abc1390aae20326c5c5a9076d35f605182bc85eb216c3138c4082370bbc08d82f49adb28d43c94b919de625ba4f2c0bd1dca0b321f9cb910b9e137439183f30d31155e09c88750aae2794558c8150efe02ec55849e5827221d42ab89e50efd356e6ce8d550cb5356632f865d0c6236725d1c0a917452e4e5c987d68237054c08d4b85970a1dea6a5c64b156e192426085a9198934c63df89730fe9346e3eb8d198bca1d2a680c5e512d133be2d48a2a99db25cc4084875827221d43ff49bd839626f2673c9bd0e59337e17c8ca99736072264cd0991059324e1018c99006d21d609c8875146f04e451b877e97371f04505873c946f28dc05c82cd036e2cce4928544946f04e440288010fbe3e1459987fc93cf26c400845578aae04e43bf45578272203409c87ff0aae04e422e880b17ae1ff43e089e70e79155e09c8557101926a63d186ab9c1a1e722abc5570272) (ReplayFast.packedGroup 6 0x39f410d4a31924628c21f6c3ed1869168e31786310b451aae32d865d0b8e31aa2d1c61118d90fb61f685a30f6e220c42b86ab1bb61aac1f685a311061edc31380090a1e2e1a355c3ed0b460bfc41583ed1ece168e2d18c9d0f4e1eac3138add18e6129c19a8337188e36822d1c5a305fe1aaa39dcbad0bf9168e18183010c4e1cec057819b1886166c2d18b5b190a129c61f473b84fe0c0c18082ff0c4e0024287819b1886166c2d1833d15ba412c2538bad13fa17f403785c319961aec378873b10021e143e388d910350fb61f68c358f76230413f833505fe13767c0882e83bf32bc2ff81df190e080a1f6c3ed0c4e35ec3db88570f2a2b7467a819b095e129c60084dd0cb5300617f8d1b10552e1e6c6865c958738343bc4ab5a00220a2542c21b0fc1156e2ad87c09433170c13f85f90bfa0efc5da8bfd1cae0c0c5428ce3190a3c64635455b956a1ff21f6c3ed0ab6002428787bb10b6222c460827f0b8633ac59f8bf30bfa17e40ed81d9077e286431886ed0de203a433b824701963aa250cc3bf176a2ff41818ea90a8203a420a848b0851156e3138d7b0f6e220c42b8e570ab515e668c882a802712bc009455b8c4e18fc56e8c8519ba16942538cf687db0fb47f2881487db153c0f4857900120fb43dd88c10eea1fe413f85c3167e17f40ea83eb0ab62944454455b9ade0da42098d8910de11e41ca8351170d0fb66bd87f50ee2275c3ca41e987da156c00481e9154a4064004455b8ab60d5c1f68a19186a00222adc55b001207a456180e318021fcc7d687de980307a46a38e6e9587351c531876e8ab7156c0048a9903d200245618c01154a200a600cac303d2392474d4ac3801207a45528ac30fce23743e44ac383d22b0c375c4130dd52b0e72287ee87db156c1f646eb86d62b0c6d5455b91ea07a21f6c55b07da1fd437581e900122a946a4886a8dd707a4004877108f636d445b88111f062a94452886b08260dac3758795088a009c0c28d5c87db156c1f68737204235ec600502183d2002480e877508f6307c6da88baa03b18cc52143ed83d2002480e80e31af60fb445d8fad10290fb63ed854f07d9091e0b08246a03b07a40048d7b0eea11ec6da87db07db0fb43cc501b8d7a0772806c97b0e95156e2c481e9801207a42ad900c9e6b133479a500d93961de2698c4b9184d156e0048a8b0ab6002480c81e88ab72ec4806800903d2156c80c800903d2406c2f68d30a03700cc2f680e307460b1c54c8bd1036e0754100501993961e1a2adc1e90ab60022801c64b200619222bdc4c91ae1156e2bd855b2025405e2da8bca89370be40e482f105de192c3248ab70936163c5e5457b93961df22adc61d0af6156c80acc9d17253a6e74d87f4a027272c3bf50118c92192c55b85a909720eda806c00903d230d65318c34a00716b47ffc4b9147d30d64e58752856b3de43fc41e9801207a415a8c351ffe2a9c6a487a886cb16cc20383649fff30d40048a630ea930d60f48c35154e002261ac2b5198630d26edc33719ea27b43e64c35856a002461a8a630ec530d60048a6316ae2eba15ac2b51cfa1e7a15ac1e9171630d20d3cc8519ea1a4415a81a3034e08021b2c05306c930d661a80e3001207a46ed804388ee34240214ffb8b2e066a6edcc351ff63ffc004846106ee376a800c9df0f253ffe401880b1ffe203a7fdcc351ff61f9c3f980091ffe2a643f74fff86ae00cc60d4ffb8012399454c8ffb1cca3ffc4f387c89fff3994019835713ce306c3ea4ffb93ce1f4261acc350012298c3ad4fab827e27f261ac009186a00245318e651f5530d653187588f9b058461a41e99ff61f340f48cc30f75332e6718cca9ff707a43dd8ffb193a23027fdc7f9180b0be460288148f9b07a43ba8a63001107a60f48d7b0f993fe668c87949fe717c419a4ff18696150a643c0eb190e2a1210dc21b0f7d3fbe76e8cc893db27b45aa4fed803a2dba754c27f1d5208140ed8a85805a00cc5424feb9ffe36927f2cd7b1021363667a8337027e36320f4c1e91f931eec31382a683d33f240f48fe319861fca658cd9f19613f8e1638b1703961f520f4cfc903d22e4c7f0c7f5015e3c3c16141e99f9207a47bc8cc30ff13f5606480db1ba622a27e9c42705851d0e3a187d69f93002430f847b0eaa1dd43b881e90edd38ce2b98293135a079410849ad8ae60a4c719806c854f2d7c31f41d3808215cc20589ad054e074a7e2c1850172042a7dfc37912c1247601d810a8d7f1d3416b810903ca247234ec36b0826185c7df85551cae0ab435486bf03b9194e329869c9f7f104c34e861715d613c47f84f179e2e1e4a7dec479123a041408580d71f152b3e06d8acf1e453eee3258649097228b2791c46314ed194e3298550820f3c8c08382ca9f6b1e1c71c87c892c315cc4b041a58f0a1e3c1ab8aa106d613bc27885a51436069278bca731e2d2cbe3cb87d9165e3c5a7d7c34d0aa1394672882c69f5b079c6da846117a13eae4f387569f3b29cc1654f6d83561cc2539ca731c9707347254a739eda1e72123c1670d2100260048b2500121f4c3288331083e005c4d887f080131944198841f002e002409c8a7305f20bfc3f0822b8f7e282c4b4412b825613040068d2d0456091a7cbc8dd0f853e2620f80c28013300c0044f8190fa1e627bccc09058d30161698c05058d)))) (q (q (ReplayFast.packedGroup 6 0x41343288a630aad272615b813f0ed22a3c3a943ed87da0b2a4c5c3ed1cca418c7e781e7175200ec68446439ef22e54004850f0c86189c73289e7188628a43e14643a0020b241f6c0b91469069600483ed131606943dd8799159e02e40c289c9115221bc1b58fd50202009c32141a587da262c004873b165e00242a78e571886418c567837916263ed44eb878f034a415a597c54f0c4e1eec567837911522c4c437836b0ca52c4e23c85731a952ad682582049317262c31389fc94530bfc5c3498b988600242878b87131627f64eb879893170b1c0db854906b62b7466e84a719ea0c0c16381b70a920d2c378869104fa0cf4038820487db1dd41f68e510ea90fb631387530eca00242878641170e12bc25382ff0eba0be449187610eca33747f5875686731b0c391413f83d21fdc0f48b2f0ee504ee2d28542809704ec4c5804b015e04fa025c98b13fa012c09d87e50fd21f8431980090a1e30dc32e8339027e28a40b082470d3237443898c7f08260fb2514c13b009627f44c580090fc218cc32d85bf0672197461b8bb50fe60cec2f88aa10fce13845148d6c931727f4025830306020bfc4c587e093fb012c09d89fd027e2866057821a93fb0c0c18089fd131704ec071841f10ea2d544c583aa93fb012c10d498b8c26310a4bdc0a31f39245e7cb87a2827f318c09d833907be0024287813f0c72245a355c2ef0b2a06d429f43ef92f62ba2025c04b1cf9077e17c82ff19d9012e09f8639027609fc02580090a1e322c66f833b0672058416480a318c6168c355404b993a002409d827f027e18e4071841f05fe077c3c084cd1c22012a0efc3ef0a9e0c0417c8009027609fc645898b005a09fc6458bdb0d7a04fc180830305f2143c09d833d175a27d40ef498b985a332c35e87cc921305446bb898b05b50fbe17f83ef156923b65058e9087df09fc09d8c8b06020c0c004850f027e18e42e18faf0bf217f450c83bf1ab635540db88ed194904fe2f682c4827717b41f780090a1e04ec09f88050ffa18cc6ba413f97f204ee2f683ef0012143c5ee813f066a0a0c13d833702be2f0c1628d8d099a04ec31982ab121104ee1ef80090a1e0cdc0af8d6713fa284c09d8a1d057a20940518463162536361ef8dab0f0135b63f287ef136e2ca209fcbdd027e002428785ed07de0cd413d83df1b1a23746d587e097bb17b41f78009178604fc28783df17ba35b47a7833504f60a0c19b87d503ce359c4fe82d70276036c50e87d097bb17b41f783df17b936ae6b386330cb904fe2f6813e9b1b1f0c60f87d50a761cc25e1c0090a1e17b41f78bc30eba18cc3b28d75986e19746b3c337066a01dc7d54bc38bda2f0c1624d5d9a021d4a6adc3db1d51352e0208d4a98cf02c477b484d98ce21326acc3df1ab5168e31385a287cf116c1f343f387c20fca6a5c02106cd346e7328f52879b116c1e6404782ae011a684ce651ae9016e0fa805a98db24cc6a5400f801e422261ac3d31e59036623180d897c716c47604b6996d234221e8c3d106c52f0e5e18752827f0fbc09f4b9b8696152209fc00917360f7c2878335066e09fc141827b0f4e1de44fe89d7188e04fc3cf86130c5e18c432f8e1d0576385c2f881bd0cee150c1ad86ec973732743aa46558076083a1f7c2f905fe0fbc5cd87fc87df0fbc5f182ff0eba1e044eb87e105fe1d7440d881f03ea0be45408a61105219544124be387de0be461a81f506060c040048eb314c2248c5408be304ea31b46ac87cb1a3535660c28b0311b200ec02780910e52103458b8d890e29346e3e887d50f8e1952636c7850f121e4c32a878e97c7143c759892319160cf483d89fc87df0bfc162800907de1d743c084cd05fe1e8c17f89d717c61f825d6c4cd099212e43bd8b23147d0fbe00482f906060c041f7850f175a1e74505871e975b09fc645833d20962aea5bbc2af05790fbe181830105f20b14004850f04423c0c3be833d099a1fa45d689f50bfd0b16004850f16ee216c44588c10e760b1405783ef0672245e2d1865d18aa1aaa1f7c88b10b60c0418183ab815e0eaa162cb770ff20b1440a43ed882a13ca162c3ed16ee230439d8c6d01c6346c45d81e705ae032416283ef08762f421f7c33b02c222ec19c888b10b6002445489170cba197c6ac8d670c2216ec63783711c5a03ac43783ef0709245e45488bb1116216c28784e1145221bc6ae865b0bf2245c2fe4d5d8b8e2e0463580eb0c850b1613a87db039a083c16280271de9346e1f68b77118231b4004850f0b862ed432f87db1cee07344764c6d85f22054540866911751cee5bb88c107da2054445873b17ba22ec3ba80090a1e0cd419b828304f631b445489fd027e04ec50e4c6d81b638c45884bdd8012143c2e1865f066a0cdc09f828304f627f24e4c47918d91cee3ba888b10b607d417c881514c222a454088bb0b121fe432ac73b0b860be432a855317ba272239dc5c308260c0c18080090a1e31a4058873b05062f6c5b786168e771cec19e4c018cae160479e8a1c96ef35ec44183ed03ea3004471c6270cb6002428788e3066a094c5bb48e38c4e2b1c32d8335066e13c412988e2980335ec60087949a330a2c0364c6988260af416182ad055e154c0ee8c69085933de0fa8f9c98a731546298c3e8673059c19c4c878c4e196c7f9863e98db01047e24c3583ea) (ReplayFast.packedGroup 6 0x295a1f3c799098e11b43f541d18ac6074422d8e8d003e038c1f38b891bad0f9e2b1803103a20f9c22d86270cba138468a8f4906ed0f9e433845b0ca20be417f882d1a522f1c1bb8db50ef219441f3879c90cf116c340c1c11e522b720e8c1d10062158c00f868110ce200c5348d5b114129a66768627100220340b58641095a12946ae81c5037a335a433cd7b08da29a2340c1d10062189c00f856317ba1a0442f884b10ca219c32084ad1b8239ec66e81c5037a2dbc66a86168d03007c5c881b7038a06f434088a11dfe35ec3d988f5115d228647d88a08d03007c67682ff105a1a046ed8c2c99db189c6214c2d85f2189c6168dab02d6190425684a519af337466b4c2d8c4e35ec1b58c2d02d62b2454886410b9212b466bc6ed1b4a19dc01780a501e530b617c87b31bf622ba340c2f90f6222843e8816b05aa03246bd88a50d02009c0784b91803e36345c888511dfe214a5c8c6271886107c6768eff0f662e4477f836b15ba30b466b4d8d803e189c6218d8d1bb7407c4294dab8f662a044564d8d85f235746bbc7b31aeb296c5924d5d8c4e3702676c6271b8222825eecd290ac524e63ce83db911a1de20e8c0310ac6007c0e8880307b635740e08801100a3c821edc80b1002143c0e08e3b100a107c4088bdd1272203a0e8c0310c4e007c2b181c11aea074442f884b1b82219a0e8c01f03a223ec20f87671aed074600f81c11c76189c20f82f905fe0c0c180882d19da153c0e8816b067a09f46d584e907b6376c02f83a50e42173c32c43db87b614720e8c1c11c7607d415b87470fa61e444578b230bca3b741db81d11b1933b66bb901f1bb633b443f4ddb83823c826d5c1c110ee21447904d7790a621ec4508bdd115935d601881c10ac611b46bb8d750f0d35de2b1846d0062070471d8d771272298e5318e0a9aef0704236850f083e36ac0e0846d1aed36ae6ba87850f122f743c94d778f1e35d62638e0a9adb0f442194031856a00c42b18d4b9a961f7a6aec80b1ab73bfc4064d4b951e1dfa534c7a10c4a2042018c563129635b40188563003e352c6ad8d5d1cfa1fbc3f8879f09d2079c5348ac69abb1fcc54787929ab7038c6ad8fad03d61c7a6adc0e31d161ed26a5cd291a961fbc5cc87f09a97352c68084e913720be45634d019c8a1ec25bfc8f50f3d00c601887e71aba158a018c01f0ac600c44a58b7f1002202c4028d5b10192dfe23687df126e1dfa018cb7f00610f9e2f283e696ff252c2b140318062158c5bf87e5151e1e125bfc01f1a022dfc399877d0fe635d40db87bf1aee14e449c87f109d22b1c17c82ff105a3b745ea8d8d8b663c226bbcd7b0fe935d63f48d250fea24e43f88d5b82d613a419e8ac704ee09f41818ecc96ff007c6948a8f00662f346e38fdc927311b45bf4031803e158c071854f06ee356c6eb8803100a200468087df0efe00c405f89391019356e00f85630a9e0ddc3288d29178e356c6b6c7e71abb2a3c3c34bc788b62f1a6adc62719da34041b58d4b02d613a45488ac9067a2b1c32085c9095a09f480f8da49a971fc45478790806300c477f4d018fde2a3c3c74ced87c22a4443b4cd7956a15442e486ee985b0d5409d4ab5891610642204563956a07a444e85631859326613d87cc985b07a43d78d7b11ea2262395c5410705158e0f481c11c762264431801f185a225c2b18add003e14e43288331002e143c439884f03822f0c71d88990c4e1f3c64c8da90b2e1674377848909163314395865899331e34250884f0a1e0d446458c990912331264cc4b11b861c1a645c4070b66335a616c1e910e6213c4318add094219441988017038238ec44c850f17ba1e2c2308dc310e619441988017185a057c3e685370a62092c20884ff12bd30b619e900b066d2f760e08bc317ba2f7c2ce836b15ba1bbc245844097bb185415d4bc386aa16946d44ba983d21fb25c8cd4711592ad60f487ed03d23f7a51bcfdf0fd90f3e51b8a3c871312dc7c9424387a20d8c1e78242803f0e2400f865106621dcc3cb8139098e11bc6784a7786020c0c55a833c8e57101c39546bf88f201045308a811f7d1a761b5888520ad007e1c48e930712007c40941d38b62011200fc3891136012c45f801f0ca20cc43b981390d7e23145c8874d1752074c5d483890ee62e440fa854f003e226c3fb886d06ee29dc34e4ba987121dcc5c881f5003e226c3fb8651066204e423c846310da1a76453865386d6194c34e46bf8712204c1c48b910a9e226c02588bf0ca20cc43b9813917522f0c020896106f2036c35f4bc38712189c00f87f7110e216443683570c7e16745d781c5037a1cfc75a8b4c97530e243b98b910c4e007c3fb81f511361944198813908f2118c436869d114d2e461c487b9003e0e24597c7f703821e5c4788c98945328a41604b1394b61d2a531c4c70f290e26531838895a71f3c567cfe70f19298e328833114c604e21c4c01f0c3e07a43b4845b07121d543ad893d13f528d66ae87569453028c56949c985fe04fa1c4c3890eb1155e4998752806300c42568adc87131d4c0fa8b5711e21d5c09fcd010eb900c61b58a91159217240188da480432e443cb401f803e204c4e488f9056e04fc404801f856e04fc32883310aae27241c4889b0f720084237801e8713272419888f90ca2298c1c4455783ea0adc09f83311392)) (q (ReplayFast.packedGroup 6 0x206c40e882f0fc20d5c3138add1d6a18fc257859d12820fa467f806f143620943d1836901b603647af436586ca3e021f1c65311750d9617c83010606189c66e819b15ba310c00984a7043638741b2841307c60fa442586f10dc21a941b780d308890fa6209835714da185c1f2c2b90a910f8e2098e1d18861a7430b884b055a1bcc600867f016233ac63443658c4e310c1b28a6110c90d965d78c1d037a2d34530885083931cec17f82f90eba1d5c3a983650e21030666f8fdf034a190c73e40218eba2984412401f83562f4200bc01f0042107c31c801707c6192a035c51d07b20ff2018c27f143d008600b889b0012005c00f889b00963eec45f401f803e005c01088b102d601ac19b4021802e007c44388c50fb2189c03580210f2e201c2e5882c8043005c59780170062008423589370f2d00c600b889b0012005c44d88c501821fdc00b8887003e330c02588bf0042102c3138bef1172072419b833502c2059c01841c9802e007c66187b9009622fc3ec829b004215cc32882f905fe20b43cb81c91646014c2d982450c1208942f541c9802e0be417f8bc71059030600b889b002e231400b8a1f002e3e9c4168017003e189c4438859190a33d462f86990c82129c2578cdd0de501ae00b84208087044c32540178042010c4c881e9154a365c00b40438e6607240108043174211c403583e90f6a1edc6128021003e038c1f280c10c432efc41643e9803e0fa4010804303922e84399847101c60f943108839018220b47ac88ae81833a3406084d31dde193c008858d0bca16e2060c6ab0a7e06d40608d5102351aae1da85950235188639981c9004211c44bf43e585f20bfc355882c8393010c39981c90c421e8420f86390fbe07041f28bb88ecf165c2a246219142007c47d862107d21d9a450c01f0c42038c17c82ff105a2424178462187d2008402187331b7e072431088a10f661ec43da8a270f6d228600f88fb10731fc45ef8597124e1e42310c01f01c60be417f882d05e2054482241c980421ccc238801f01c618843d088390e6600846df80210e6611c402189f9003e038c010873308e218841f48bcd0392320c4084621858e18845e8896517911cce0108f69003e0fa452b80168d03172432d41c985f2072447687c0808700847b4804283bf099c17740438086077c4a387f90042005c23881e90f76070463a8e0a83bf010c0ef872f0f661ec45eb89391059077e4a380210086005c23886810fde1ccc3f88bd70f7e20b4446877c8087077c3dd8021003e038c02188c1198e22820efc021003e038c495804308ee251c0ef8fc91b723c3c531492b9256007c01080e3008635ec5c449478042126c4a3801f01c60b1c5e881ab03d21cb24b2cbd100ce09b46db40178ca20cc400b8ba8925707a444e449b88e2187a1f4ca8b0041077e010801f01c6077c3fa8aa50085077e6bd87f8804300840ef892b0f2d0f3621c83a396da0d8a0efc02103be0e8c1f48a990ca20f321f4c1df003e23d46a3896501c6158a1d1c3e903be07a46cb41df8746194419881df1532126c3cf894b002d126e0ef8021074607a43d7845b13f21de21f4c49b0041077e1d1894b03be00840f48eec83bf007c1d181df17ba30b44a589a707d130b6616845b12ff3a344bf4c2d9712269e025827f134e22525eeca99074507460e8880887d30fa43fa4b9190c6012c43543a380420e8c00f48af992222ba5c4c1e911310e8e5c483a311ff192432585a902250e8e5c483a311fe24cc3c3879517ba1ec45c887b297bb2f74019827f15752f763f787f1172313a47a243a39712349c071823b1006202c406816b09d235cc1d14b898936295e071823b128f07a4404423b858e39944a38bd083bf008400f82ff105a19440ef8d610476295c22d8ed70799295e328833114ae2a6400b4a578fda012c47a87f484770be4071823b100614f678882d484770be40ef8b910c72038c11d8b89074614f439e423b83be2e4447f823b11ea20444528a57115d08ee2f6823a94af351c52b88b684771e3c6a3823a9723358424d41df9722077c4a5849a97230be407181df03d22e44431880317121e1a5c8c0e309362e4475e89cb1712203460687a097232e443c784e91e8a3b2a5c4cea517112e4647f87909713134c178864f05de054476d8d0b05b523fe2368ed6893707a432883310fda005c4e5878c83bf077c24d486d83362b741e2848b1ef900c65da8f12804300c400f8021116205ac5c48c3110590086018801f110e23145c4882d004207d417f86270b9730c462f833502ce35ec47082530cb513ce21c81b711fd00865c4882d00621ee401087f7142223c2010c0310fb213cc010889a89e700c45c4882d05fe231400f886d0066143c44388591d6a2f74616843b066e05840b38627158e196c279870d0e1e1b8c34a83710b962e4433d4c2d803e00c443688c506ae107c01982ff01c6120c5638add09c21284618815f0a5e0fac1c34bdd9d6a189c31f8e570b4a16743788247066d2f1e5918f4297230d541c14b8980623e9a534c3d108710ffe34786f507fd069e0d3861694af0dac27482f91e560b522b1ce65127a00421f3cdc31d9202946cd41d180962042018c01f0ac6074401887bb102a038c4a5893d162100c601881d1003e158c1f388b302d630c4450cf811059219e76e8fef17c6) (q (ReplayFast.packedGroup 6 0x160450c8c3e834f01147c080e7066e058419a807704ea0114092804b0c4e2b740cd865b094e12bc2cb82530b0230fc05380ad084e069c61989bd0e3e1bfc1f441a783ea2382073c3030602039c0d38221808a04943fc885b015e29345aa8a17055a00740fe8dbb0f9a0cf40398aae834f066c56e84af094e189c07383010606011409280090a1e069c0b38a1918c630fc3e686950b021c3c32c8c65082625d430b821b03fb3fb452641a781ce01140928a1906c9039e02280e706020c0c0d381671f022b7425384af11ba337461941a781ce07d44bd83de824b310c313888a81cf01147c086271886011416e82f901ce057c7c08add0942189c15b81250146029c0758423034e1de43ce8edd164604dc0298c26824b01147c08add095e129c0fe830106060882073c2f903fa0114162833d04ea04943138c4301cd07f60378c850e5e1de43d088d90f39039e02282c505f20cf413a83df024a2b7421184270c4e029c18083030096238407380f103fa1522073c2b705ba039c0d3c303034d0f7e19e827505f20114162812519da0d9656e84af067a03cc0398c6306020c0c004850f0b462bec110ccdd187d04963cc87db1646301c43340458012012c0228681044224fc09241d387be318c3294045808a1a04321800903a60d943df41d380961f5a022c6810c8618e4004850f0096107c0718125015e21d40e98a4d16aa242c50b801d16de0f0438384b3091232fc02246818c86002402588dd0d01194e2d18c6b0cb9190e004804b083e194c32180e30c721f0c17f83371e6a1dea321c63901c6190c17f833702be30a426690548ca7002402586530d0340443eb4653809625cc7fc464392e620aa1f6c65b07da19722ebc11f059915ee01f809089bb38fc16643ed98aa3c121f4c1710a9237542a14045808a1e521b2c1d313961dea0e9c5b1053619342bd84a1139904962eb87f4818317943e0402181821e341b28125099a1f3c01089a31131008606087cf0ed21e340e987af024a365c3f68365099a21cc010850f10120cd413d8d670cba284c31982bd1046028c7bb41258182227431381d300420d942878c870249074e1f480c10f1a00841b2833504fe22640e987ce87d303041b288730042143c44e8627170d0f262b983e881b30eec2a140c1804203641b280c1009620443bf84cd1dc106962a183c5085105c62538cda81830f7c28780c1102903660d280d900420d941e484dd0c8605c402583ed0ca505c602583570e7e143c34081d30f0a05c22bdc57b045a19340228ffe8d031f1c0b846538f0e074c3e4464380960fb432144dd89ba175e3be84cd13461efa26ec04b13ae305c3c383ed881611e419a833704ea057c4e285350972138432f85bb19de182a1e4c02106ca012c06c81a50c72143c42b83c90fea0fb43db84dd116e38748078b9106ae05c619a83370a9201dc0de81c50cde1acc364817100b20a1a26ec36500961e540c287b710ae0f7c28784dd08f201044da810b0192036c05188a5082628742d18681193513762a7804b06ca2e441bb86531e4622921f6c90307c73d9c41543c980962e4a0d2c0d900960d943b88753099a268c3ab40d989ba00841b2850f079203641ef8335034a1c44417863313ca196a0d2c9030d3a20ba06cc3650a1e175c06c81a51e2e29cc1f643c989ba00841b2850f07921aac3888799066a09d43dd81850e9e1cec1f1831f064201b42088af3009e1f6a1f1c7bb0e76298435f8a8111520f8c43747118096189c092c65b066a0cdc1298077188e0a1c09281708d573e0434ec5cb15b90f2601083650a1e0f242ebc7f90fd203021e4c4dd034a03641e4873a89bb1dd43b2802106ca143c060c62700962e1c471402186ca143c17c82ff018200843b4882310123cdc3c687cf140a27dc505895f1fb62b12010c0c106ca404c02580c105fe0d94010822190561e04266869c80430d9417c82ff01821374010804b0bae088438886bf0d56143c16182bb0a9202c4309834b0a8a310c2cb80450ef229dc5b7900a8e23012c7b346ab8382390c2d88b230af634c432645d780960be41b2822100960d942eb8bad1dd219342d88a2b1dba1dea321c1c119fe15141ab8597008a1e1a2ebc04b17220d5c67f87b714c22a044528653116d08863fa877d099a011476e8ee92059008611080210c860884025882b12462984328840b08f21aac25084c9097229fc75780a30b523ef403385d70a1a182c29a82751c211aae025822110561a764d187c28c87041c40e44dd8096030417f82f906ca1d743b88753008a3b742d783b7099a3ba2060c3650182128417f84dd15ba20ba26ec3650182128456e8f808793262c78b43658ca20cc409c80090ed103660d286428183030406c836505f20f244278809113a1fb4313863f0b3e226435f87af09b70704210ccff0586263415d43c985f232a439d82ff09ba0c0c17f84210fc21e040c284db09c21e0440d881f0c4e18fc2d2865915ba129c2e58c010f460f24412442184360be435f86270a1e18fc2d2859d18862b7425384211586172e0e08fd319fd1086180830318661e74721827d14ed0fa602089aa86cb0bfc0e4ca350eb9036617c8ca901820be406c8769109e218c3f681c90f5e29845408893112e0dac4428b58839307044cf82ba81b30304180830305fe0be40e48365103e) (ReplayFast.packedGroup 6 0x27bc55b8a9b09b1047e439812b0982140c614849f023e254a095c7d7197e193c3eb80110e8604ac4d948739bfe192c3328a9b1ead1afe4f7880d02d6199c69e84e10a3500c643988770d7e27bc4588031181521de33286670a062adc324858b179521ce43986bf117e199c2818a2d0c9121ce40886650cce17542818ab7179514f63cc84cb11650f7e02587f907be05ac025881505f21f6c60382cd1622028c556902687bf012c45482f913de22ca0d6c1ad0fde0be402587f90cce140c55b864913c22f520d6c1ad05f20f7c41289ef104e05ac537891687bf0be407188730a7a0be41ef8876910b29bc3d9487780963012439c80b10b20be41ef4859809620522aecd0d0fb506b617c804b0aba22140d688c1114a20ac1efc2ef0cce199455b85030b260eda0d6c04b05f222840d6882f0cce199428185d5156e3aba0d6c04b05f20f7c05181ad0ff21df476e88af0cc906b642c82ef059a06b458843df80960be420f887310ee0be4004804b07be38dc3dd43df911605ac6528cad07be291a442c81105f2012c44288a0915f17545ff48778cce19943258ab710ed228645488250c962adc3248b3d1b15221617c804b0aba012c17c841f102a199c332864b156e140c2ea8f6f09b121de28185d5001a1362439c8b310b3199c3328ab70a063d5a2aec9ef11524044452404b8012012c2ae87fb127e00242ae8ab08d6700246d688b5015e21744478ad916aa128425384af055a0abc3cd8a4d142e00741a88cb111d2230c3ee857f19163b7474f455d8aba2164359804b10cf36b4429874710f602bc20f80e3057a2b6430982ab095e209c3c88a4d142e18fc0db801d0b2e32c43e98f0913b12166025855d0fe20be433384e115dd20e615e8613149a285c2a0863e8f17051c0124765954a2194032861114851cee09e8caa8abb0be435986670a0227bc2ae82d48e673ad447446f7819226ea359c04b0d56012c17c87df100a200405782bd15b20ab415784a1094e12bc3bf8a4d142e00741a88cb111d220443e0857f19162d3c5e546ab8fbe36b440646818fd21f941b244818fde1e2c3d841a780de1a720d1c7ab0f4e1aca070c2750c1616cc3ec40578a020382025c04b05f20024240805710620bec17e88170012038c418862d0c82128420f81a7067a057c02d81a30f79069e42e888f0346069c3de41a394b61c9202bc48100960be4340805705f60bf40d1862d083e038c32084a109561aac19e815f00b635da355c85310f635d40d387b283471aac0af81a30c5a038c521841f0c82128402d8b130f6d1aae19e81a30c5a290c441885716261edc0d3c27d06c9068e31689230c32107c071869d13de199c3328b4f09c2175432084a1034e068c19e815f00b62dec24186ab0dee1e3a355c15f0822248c35586f799762872355c061076e1ec4028857a834f0f746b18876834701bc20f81a303121e141b241a380de17b40d340578096207c02b882702d6302c12881a3028e1ac20d1c4ab00120c2c0d186d680af1a0417c848100961ccc355805704ba0964128850f12461cec415881b103e3ad46cf80450bfa1bc437b83fb07de3c043d1473b883e038c34e89ef0cce19945a780610822209427085d90baa358c4148b0f1d5e0cf43c0836b00a2057c40e805b0af61e8a399c04b05f2050c0a38a1d13de2092355c04b103e1a0417c80091246291c037869d0d5620aa388c66709c2140450e806d01923b12355c81b103e1aca34ec6670cca14047a046818d3a1aac340469d80960be434082fb05fa2004402877f0d6620443e086670cca2d3c280869c8dff0be44f746b39d6a367c02289411b4231f2340c04b0ff9120624080090ca71d444f387dc8abb038c0704481809620b417c86b30ca620b434086bf01c6107c16982d50cce199430e861f1a2605642ae84810a1215bc1da85e68d7f0b5433384490c3d1ace17c804b0d021aae31689f310191a0607189ef0cce19945a785011b6e18b43bf87c10d021a7639a85dd0baa281c0368bcb009e16cc118468194862042329c797105a18b432989f31161194e416862d0ca618fc2f686391e19194e45f86438cce19945a785010c8515ee149857a8c871d342ee85d5112201b44448495899601445c6404b85f2012c004888f07da282c38244238cce0b1624e894e80970be416282f101c6012c21d815108461f048128730809705ac004804b0847282c574873c87db199417781b514890b1616283df84a20cf21b2ceb519ba04944a042c5920a32ac48282dd00120c2c36b869504433b7c19e41d39d6a28240d488e883473ad4320864515da315c31483c30cf5049625780e786b62bb2025c7dd0fa627bc3e84045895e35fa004c04b03460cdc0b0833500ee039c02281250012143c417885b0c66196c32e825303a61f3412380a7015a19dc35682b1092a0b8a025c01703460cdc0b0815f066a01dc0738045024a012c20f80e30c4e2b7432d84a104a6069e02d88e08347011407382ff105e2b7425784a710360c04181812503460d940b38df88347039c17f8045105e2b7425784a70c4e206c09280a7015a109c2118cdd0de6185c33f81a30a91039e02281250012143c02580e7066a0cdc03b8161034e0b143fc885b044202bc13b85a307d90b160d380e7066e058419a8077008a04943138add0336196c25384af04a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32743d445af80621644240837b06ee341c241864289032a9454c8031066e0cd45ad8161094e12bc240884b10be36844354481815e29b43b288a486a703945c588f5154e0d4c2408b5b095e129c0188337066a05840b384831096217c3d482771bf1120e20980648903039447a8b691a0e2a9c20f848086a71e7c3f98aa70fce00cc3f485ed0a1e00c419b8335190a058413b8b010fde0dac1c1838506a60ffa072c0e50d39012e018804a81cb16bc340803101ca102c7268b3481cb00c419b87e7083e038c0af8def09061fbc1ab8a79094225d429880e509c2287234ec6810b2116be2d78681815e20e22d7c0310fe60cdc19a816102ce3814340459180621fa43f2804b0fe9125657b869c847719f41f388e083df0114355823b092a07ba11dc031066e058411d44958efe00c42058337066a057c13a87df015e2d6c50b84a106a21f0465e8c8b165a13ec5e5423b80620cd43ef8801100a204413d83aa83df1f7c6a48802808b01147bc41a3837619ca022c0450476068c01881ef11f62f120f7c0311532405401884950c3e11dc0fa80e3171607bc2c84495892a3274452449583ea038c5c587d103df0b1c5e881cb12ca07c20d1c77f0b5e125411d804500623c2c1988aa70e6a200c0f786bf0e6a198c33385d50bba068a0f7c1f516d207bc407836b09c2358a24ac4950b5f00c447d880c892b011424a823b00623c2a24acb691a0e202a215c32305a508ee02280e30856125421d823a8b231f5437587c8892b34041648a990146266436a442b9c921e8202bc66700ae0b520d1c32d1122054c2158e671795011601885af008a1e64462847f01c2068c454803101c603843a7841f193a230419b833502be09d43ed805106560c8c57b849500b6104425d8b2d1991068e018841f01c6068c23fc8fb1165068e27e874f193a23044f783290646224423f805a81c339a43dd40458b5e00c407180e10dfe164419b833502be05840b380450f221d1c36a82770fa622340d1404580620cdc0b3816102be0cd4071804504ee068c1f6c32312460c8c1f641a39d6a107c02d84a114f219043228c57078618a4316881f12810116018833702ce058419a87130e223ad437b8d9f008a09ec61988dd03451c4e5f587788e233994018833504ea0cdc0af871106560c8c3898af7092a13ec3308411076e1634305471181c610ec732871100c236da2c8c6ff0b221b5443d88530baf00c419b8335190a05842eb46ff806223ea36ace4f0f65164601885910f0a1e2419b833502c2059c3bd88dd0ef2175e13b83648b2300c407185d70daa27bc73284fd0cc60ca42c88a330bcd12561d684948def40343db46d58daa190e4528c9d0f61175e20f80e30c860ca437b86ff0e8a175a37fcadb0dfd1c4e73286ff8652175e2eb8af68def0c8c19484fd0e8a2094448862d0daa1ec46c1805a8dab24f439446438cce2d3c491850107da199434e85d5031212541db43ed96c624541f640e18b5e1e5c50f803101c61c4c37f843b0e861bdc3a6864306522bdc36a841109f6198419a827501c23d443ec46f780621bda3a1ca1f03ea2d8c191880705e2054416d8fc320891c4e01888fb11611bfe2d78031114e13f43cb8a1f0e9a3d6c1948af70daa1bde64e88be8dab1d342eb45af8b5e205235fc667064a27c42ebc89111ee11fe25d847e8b5f00c420f80e310260cdc0af87c117f2347c32084a100b623743d0404b866e0cd40b0804a8af700c419b455f87a614ca23fc6630baa0edc215c4cb1981012e0228eb51b4100c601880090f3610ac02588c90c962adc23f44b3956e192423fc4c11d3e16b43ee442b801200c4025864911910fbe46489cb0f3500c617c826b00610f7e31a861683fb2a94536886e806321641ef8031015e012c209878b10b6002415e890b055620bc50b8c6f03fa1b54383830b04a20cf40b584b309161bdc50e43df8096222c01880af00120f7c459816b057a0cf415582510e76385455743df80961bfc454438f87f2147a184c5fd16861472018c03105f209ae332864b15362adc324858b076d09966c383b6835b164c13585e6806300c442c82f914fa065e4988a1c823f0dac4374051918218643a7843b083e1a740318061031210443338665169e13842ea85d91992132c0288b7b090615ec50e80c908fd00c617c80311016038c682403180120f7c0d682fd05f60be44f780310fd21f943f8816b023e29bc3d686990e26065c2518bb709ee35cc2cc83090a85065e53d851b18b213dc768826517e904ae1fa89250bed047e17c87f50cce199428185d517aa16bc32384d50ef900c617c89ef05fa0bec16e804b083e038c018811f0256065c0af816b0666214c43d824707de1ecc61484a118b209e433981bb19c630ac075838d882a10aa0cbc2f9025627bc0258a6f1cba22143bc8a6f0f56065c25084d5098229ec1db857f067a0a0c62c8ce70a363b44629826581e202b448d419794de107c0718c290c9e1e746c385ad076e140c24f8a730bad04ae20f877f13de20340b58a6f0f421cd40958f6f067a1f0413a85ad039a243a095c9ef101a05ac53787a10bda1864071864f02562e745e585031f52127c4968e4708a21154243855f071a0e3c39e85e703660994109412b8b6a1f0208fc2f90d7e397449189ef05ba012c20f833101c6047c0cb8c29083e) (ReplayFast.packedGroup 6 0x387439946bf8382220435f4743808215b410a474185562d54397c62d0556266c66e863f078a1074377472b8daa211224ec49d15191c4e7cf88f90f9e0a7c6f8878c8b0f185c60e841b0832335473c813a85c7095c00c8a1505c6196c2c381a1012a2e3a388c1c10bad1bfe21787c48def036c4dd46eb8bb239c236bc02f1bbd1b5642188f50dae187c41a8d171f9a21043d287e30daa20f437587ff17a62a52375c475176220ea36bcc1310851b564a5883b0f4a2ec43f1442f8b5a10ba35fc8f110311ace40c86ab91021e0a34ecef312b9026e314809a8d031b7c37c45af82d616ba2f8c627158e196c19a819b0be221b20a0c30705c6050432e4661947234bc5a7430f96ea08941874643855618b435b88f111fa07140de83ce8c37005c44f80090eed18162cf85d684af0c1417082570cb5175e4e8863e875b0eb41da85b88b8b196432f82511aa916a60f0800e8b2305ac28d814718f61a5436b86410c5a0c2a24ac473086912067328011017e2542173c62d05cd0f6e31682e100ba0cd412688e0875704f478f42f78782150a176c3e11dc61742162c93112d906d60da82c505ed053e1a6834f0889015e004814f00ae39b43d7405780ae053c1d582ed1266351c694899112961e3c3c88793207a31e42c842ed80120a9e3c681a79b0e3cbc324414f85da1de417687bb07b620b431687a70f56069c3d9816b066e0bf40a786410c7e12945bc833c829f16a402b814f05da1eec1ed882d0f62175c3cf81a70f661eac0b588fd01460cdc17d82fd054e11c43d487b717161ed41b58eb90b890a9e3168d84834f053c26381a705da015c0a7846d07b620b43dd84950c5a0cdc0af82a70e5e12020d3c3db105a0bb40a784c70f76089c1ed882d05fa0bec17c8057029e11b417685d70f3e1edc70581c5037a23f439780a5034e2df22ebc2ed029e16f6547877887b70bb439783db075512563d082ed829e038c17684950b5224f4588882d044e015c47a882d1322038c49e85bd02d6220c452886b066e0be417d82fd0b8a2a0445b836b1d7116f602b8d29164916a60a7894b00ad12562de82ed892a16a42eb82ed00ae053c6df880d1016200c0b5833705f22694407836b18f219922ebc49500ae053c23686250b532054408855f9a3e290a24ac77f1c560eaa176c057029e038c2d4414f8abe038c00487af029e24f4396414f80ae00243d7814f112a05ac19b82f902ab296c396414f9a8e341c5528376825f01ec06a896d0a3e1a9c245870d09ed015e004889b1eaa0eac02b8797118a201c416862d148622fa02bc8c507561ee440980091136038c3cb82ed00ae22c40b5812f066d015e263829b0e9a015c24a8189082223dc596866109f61024444412f87561ee44098797100e20b417e82fb05f223743fb862d0bda002444d88870e9a199433385d50bba23f4051860511621904250812f0bae01b2097c50502aa053c4448053025d181633285dd0cce12542638891169e14040278be885db1ee400482ed116205ac19b83ab0f72204c403882d05fa0bec00482ed116217b4443874d0a0e175e03785c591c2302a043c0871a3208422b5c1b317a10eae1d5877a8713079c53a42ed8876226c2b5838905da0dda2dec9bb0646296c57345af87ea255c6a245a988b6186c7bf8dd68af735e421b42ed8bb21d3427e8fa319120bb4444438989fa2c7c64483888ad71d0444d43ab80121f043ec856b075615ec41685a90f3e0aac72182ba8b53002447a861d0aea1f3c3eb87c909a634a432387d30b2e0fd42fb85bb0b2336f4332456b8fb21f6c3ce88f50fae167c00487c10fb21e743e78d290fa605ac4c887c9151e1efc2b58d330fa2360454082d321061f522b5c79d11ea1f5c4c887c91a521f4c1fa87cb0f8e15ac3ea894b0fa20dac56485f70a8617142de835906aa1bcc37686c316de0aec0de81dd0aa91636376862b1ad115ee32584d31b2e1eba2afc00910110fbe0e28e00846313045ea41618462013c03641178a0a045a025c3710e55011609a8081026100c665f8a2b0b521f5a004c009008a1bfc45a83ef0012011401887bd0012011442e888f0bad00c602280090f3621743a8888f006207d42af87fb16aa0cd42bd8613055609d4025816102ce1f7440b883111c21acc526863f04960c840db8597122601b22afc04500123a62240cb7b09290a4e1278334811317642b38293011218321e5c06d15ee178c33242ed880e17642b383cb0cd61814176855e88ff1f4c6c386490c9613047cd43ab864609aa1ccc4a91c69014615587fc808b014402280311dc90116022864b0c922adc26081fd8b1a0eda072c14d0659014602289cb0ef62adc801404580620114072879900a211fa0d4c5530b0e06a2028c7f9102a0e6446080af00a223140fe87bb006232720fec74f1bca07f4454439980a22314553835390de107c47a8f3f0f75014642d888b00620144460833504f60cdc0b083aa80a3038c0288b5483df00fc1cc40518bda0aac417832300a227bc45440e5808a07bc07286ff10ce1fc2072c045090203941a9859100620cdc0b083351a8e2d6c25384af0b5e32743d587a71b4116be6a38fe08903011407283530b221204018841f01c60cdc19a815f02c2059c2d78b5b0942129c257864308ee271c29884fb10ea3f8464e827b0f563dcc613464390d6)) (q (ReplayFast.packedGroup 6 0x4ba442cfb1025d1d0e3a1812e8113022409743cb879604ba1c4c389025d078e0f1812e91073f3c09743918a9e0e42440c54f1d5521fe519812e90ef153c8224873971604ba436ce31025d07ae0f5812e90d33e340974867950204ba42fcde9025d21667cc812e84cf153c13348559c5a04ba420ca2f025d20a62a78d3e901f269409748059a8e04ba3f9cded025d1f5651d812e8f6b2cd40974793933a04ba0f6c1ed025d0dce1b9812e8bb7176c09745e38bc604ba2efc5df025d14ee29d812e83cf079c09745678ace04ba2b6c56d025d15f62a7857c8ad315a409745658aca04ba0f8c54f03e1179e2a785e683e7153c0f945618ac204ba2ecc5d9025d14fe2a7853e8a7314e409743798a9e0de22f5c54f0bd515de2a7857686ef153c1bb476f91a604ba3a4c3130cc91ce6253838c88470c4c21189788e6b07fc03982008df705a47a346bf8a8a00742a146b18156343a330c27f0b5d161e7328734847706dc5dd412f825e22b42c388410d6206443a4823b101d161e33088bb1fc61dbc35f86fb10d2198445d9001105218b47f187f305561ac443f880f0c7e3ee42ce88a311e206f42c346fb8d6204bc456876f08de198445d9001105218b43c98041101e1ce41bc89610df51e4e3b78fe30cc222ec35fc6bf0f691dbe33088bb200220a47f187f31696225a2e5c2bb0c26172c32047658d920cf2330c6b101c604bc45687d51ed6008445e8ab712e619847c886488cc30ed433046b18d6222ec3b790848d631e4c3ea86b11fc61fcc3b7812f0ec91dbe3ea876f1fc61fcc05788050f251d9643f88550e5d0ebe17f82e284772c1c3ea41398082036c23389811f4904be7f187f3075e1ed411d876f0e92070415d880f0faa0aac41489f7025e3e9456f412f9fc60ebc097880f04761dbc28788410eca04e21d7c23b0ede143c3c987d510b20ebc09c48598faa0a5c6f8484d85760b8e31982e290731164228483787f20a042ff423b8f2620dc45d823b098213541db86490b5a1f5241bc23b094204bc45b8837108205ac47d822f067a2b7413d8590906f1e4c3ea87491e76203a37dca43116d077e743830d03bd1b6e1558c9d1c3a0aec17e807e847708ec41c88bb0df620dc44b423b8a8a20e445d86fb112e3f8c3c9823b036e3c543ea87b50db60a5c5418a4f124d1b6e7f187f3037a071478a812f116e21fc42a884114461b6c3b7816b11f6302c3a282510ce636ec34283ab028e35cc01c46db8df6225c41c86db117520e609788b70f261f54521862d0d6120de3c98597124d1bee09788b71b9620da1d7c3af0df520de32588ba8fd319f43f489408ba737346cf819b0c8a12b437885d2903f09ec1998a7b1ae612940a3894081f73e9407d8980900f02c450b801d058520161d788fd10511fa61f78bf68f970fbc37645c59b3a17142fc446788ce2bd214ac34906860a74188423ba00220a40518fe311fa1fca0e9c30d05dd04be09788291fc61fcc11d81d2825f1d2409788410f261d440c38b7506220a523a8c34306920aa4188423b901e04bc42082a506921e4c09788410e922f9c3ea407f994e01fa0e9c9030f6904be7f187f30662143c097865102721dbc0e988fa825f3f8c3f985ed10fe215445e87510ede00240b58745112e0cdc19e82510f26277c41482ab18be1f2c45d862d047625b403980f1025e10f430b47518f26277c3c980e31fc61fcc43f8829055623f447880190ea20cf40b28ead0d3e1fa444b80b50f96026445d862d0c2d1fa67f187f311e2215470e83ee8ea33f8c3f9882911e206dc40782751e2a1d443da47cb89a6268c3ea4143857a0ab4161816b01da03cc19b833d028601cc00a8f1a852b0a541a047ab919a0b1a3c5c34906860c5c57e4789801200823b2c7b5116e09fc3f987930eca23c40ff882903aa0c8c50282db16c63b7406d81ad1f0d1d9678a87b48df720a43a486fb05560aec0db880f0ea20a6457b8f708ea32c5c3a7c1e10e8f19547c746fb9cde1fca187c30f02651b6e32786db10d211cc37d8d511a5a1f5236dc7d50b6a1b6c37dc0bb0f251b6e1bd8e828d930cd40ff8205027a096482546bf8fe63c5415d82c319fe28240518ddc8d630ebc41441d386021d14004887f10aa074c45b87930d6231b445d862703362b7466e85a50dde122c32c85cf04aa1c72358c85510fe1e4c0e988b705fe20a417c87450012225c34e88bb05e2134c08c8c510c9d1a763138e7b07de37020e9c22f0e8a074c12ac3ef1b85074e5ed833719320cd2056c6bf0fc6275c0e988470d3a20ec255883710661d7c11a86110c5218ac7148c59085202b412a41d38f8a211c34e883b1e62211c2cf88470b3a1ac42d281d28d631a74675883a83a7074c4ae86bf0fc602e44d941d38d62194434e883b108e20dc419875f095631641f485410e9a074c3648289040a1b6c1fe8bd90dea2fd434780eb09cd1b6e28f81630e8d1b2636486cf0d1e1bec0b18c8c83a712ac62c86db049a093c0e947478a32147c0758bf514fe2aa236dc74d18b207fc10281d711d219dc5fa86f901d63232358c8470d3a20ec255850f106e20cc424862702721d7c62c8ceb0026026c2cf874707d215043a686b102e6196c12886da8d6312ac4268bab02c61ac23a6c169005a147c03d82048e8f004c1ab83e88d3b1afc3f1869d0f891d160528b768e67) (q (ReplayFast.packedGroup 6 0x176c30449f181b60644084803d114229824f7c18b1161279e46189e592e61f724f1c35f0dbe1bb2050c27511160cd428080a093c316b480b497f91fa1fb22c6c07112fd0f861f0858c8f970f843e5428987c20a22397c3e10e5d1a061f086808db70f8436d46c987c21b222e9c3e10ba51a761f0869c8fd30f843f4476587c21d9203fc3e100fd050e1f0814293bf0f84703473387c21cca4ecc3e118451d061f0874093a30f845ec43db87c20f6a173c3e105cd0fa61f083e891d30f84474436587c20d921ffc3e107fd27361f08da4848f0f8412347cd87c21f322d1c3e10b45272e1f08d6691c30f8447049c787c23b424e2c3e11aa9261e1f0898693870f8459849bd87c23e124dac3e11c490a161f0828493670f8475649ad87c23b324d5c3e11cf5269e1f08e78934b0f845db499f87c2355a4cec3e11ad126661f08dba931b0f8466a458387c2160a4c5c3e1168924461f0891081d30f84074497f87c231124bec3e117b525061f0894092f70f8464046ef87c21bba4bcc3e1185525d61f08c3e87530f841d4467187c219c233dc3e10cf51bc61f086f08de70f84379469987c21a6234ac3e10d291a461f0869080bf0f8402f468f87c21a3a376c3e10dd919f61f0867c92cb0f845a6496187c22de24afc3e1148d246e1f0891a835706ac0f84957880e14da4a9c2bb05561e024a8cbb50fad253e05782be928f064c45048f791ee22c21cbc40d072d24e605c892d13c624de05c892d017200244d889fa925f00243ad492d8eae00243e2470b87c21c3438586e3182a1bc2495c1d5199d248e206819304d1246620384c30a59245e1b98df6922b118430f48959bea20fa447c47b0c3d21ee205860e90a711bc429487989fa113a429c4c5086920fe3258ab709720eda40fc4c50c95171662785c48e0b0cc467e43dd87ba3b4212bc63304ad0506319814087670cc41d9456b88ea15aa044c061011114d60a68db28a1f131479b44878a1e121a0cac50f0329136628784d8890b143c242450b8a1e142a284c50f0a1109a629a82688a5f14bc13445338a6609a2298c53104d114b629682688a6f14dc134418f831e09a20c9c19304d105e60bc826882fb05f4134417f82fe09a227cc4f904d112ee25d8268897312e413444b7896e09a20c8c19104d1149e293826888af115c134446388c609a222fc45f04d111e623c82688a4b1494134452b8a5609a2208c41104d114a62948268881b1034134440b881609a2291c52304d11486290826889ff13fc13445018a0209a227dc4fb04d113f627e8268880f101c13444c3898609a2265c4cb04d1132626482688803100413444c7898e09a20c2c18504d106260c48268899b1334134446f88de09a2262c4c504d111ee23d826888c31184134446d88da09a20c5c18b04d111ae23582688d9f223c71e88b487c30f8429d870488ef11dc134455980660e121f0c3dd07c21542207c16b18f6103c0b58c7b028602ac3a2833d11f6094425684a50072163433d83a911d2370c38786cf0e42067c14385d100aa01cc4b6855901e210fc27b40398f5a1294256816b18f60cf447d81430b1a207c6d080ab0d0e00e41d547f1894a12b40b58c7b0e8a15fc41f881b0fe2163241fc62d055623c462087ca901b20bc48187ba8fe31d1412a47d3924e361c43c47b3926636e4464479190fa20ba144c0770d961f34144476d81e2312402c805507560cdc14442698f221f4c8028bc50fe209a448187b288ff076437085c085330a64145806c81f323340f280f9130109a63c8847f107e22e44064045808a09a4098447f912a1db423f87d3211e2032413c03b1f1d11fe23f8827112a1db43e9887b10a61e4471c87f10e5f2d2c39749058ae6086244ac7d3120a002444a879112321fc423f887b10a6401c3a088268d03167c0048605038a06f42a18745081e0f0470c43fb87760d7c34083fa914f09742e8430f914e22b41198115061d099e133842a922707d402b48f791ee05ec444490f88ba425a484c5d90cc515862b385608cd319a44334905838e2c92196c5bb19f1098e2ec85670cca198c3038f9502b6225c131889b0659097e18682ef1496161c720825f029123de4588341062a2332174c2ab016202a45c78b8305d11d0e0f387429167035c036447f916611fc3c840439d42010a08dc2290bca046a3c5c211041e00fc2bb45878b0e1e2a09cc587027103ee2c380fa852b161c14a48ed8b0e3cea3a8c5870ea11eae2c387aa861f161c18748e38b0e279a46fc5871f4105862c381608113161c04440878b0e021a1e5c587079523762c389ac91b3161c71948d38b0e3c22446c5871119220e2c388828333161c0cc487f8b0e21fa466c5871f4921662c388588a0f161c28348c58b0e2bf245ec5871a9905262c381489177161c5f848b98b0e25f245bc587148122d62c38b7489eb161c27a47d58b0e1f52458c58716a522be2c38b06915b161c46f48a78b0e2a5a451c58715bd22862c38af89137161c57b48978b0e27c2448c5871385223e2c38ae29117161c50348898b0e24ba134c58704d10c462c3831080db161c03648878b3e2262060c7fd01821dfa430c7ff0dd71dfc35788108a9f13b4623851a881f33743a28a090c82191415d86b10c5621820f7c573081e07ba008c5870021077e2a781de835b153c0d6412f8dd6) (ReplayFast.packedGroup 6 0x95c4e5420d93120042105c46310f1081e2d48728835f096c84341998c660bfc65041398516423207ec19910e2209c07e813903c21c5209cc1390c3215dc10a4199827221ac38a80f9106a307c40e8b030f9104e609c87e701fa1c5407c883510961f2414d8b030e9e207443882ab05fe063647882e311f904e64ad8139031a1c540f08d1a831b03e441a80e3007608347c7887119a6008209cc1390f921c540f081c7042104e614d87c881f300440d780f881f70c5c16c40c7949e03ec06380f901fb1c540e387c881f721fc02081390aea264423e837906cd031e06380db1302081c4c188cd146a0422063c0f91492082c06b80c701f603f40cc887f118a289423a80c9031a374c5254199918a06641678346831b22e43c740c79132031c0c68578818f082c06b88c506f621fc52b80c712de15dc4e040c7821622e407c8e4b11f2031a52bc625149f03e4524c96f038e1f62105c20b1d1d081e07c820700762284168420b91ea03e44c088cd04162922525d093113d082e512820b0c3929264c1887f0e4a42443944a3588d225ba509c04108f2042207cc0f90b0d0a4645c879a81f30a4407c4899807615e64508a3087c7284c44c83e31dd623021f1c5790c5a0f8a2bcc8570af228cc50986df9356190436f84ad146a282c2a44a35875e0d7a519c641095a18fc2ce869714162672510c46f098e33c250cc18f02fa01b22bcc8570fae1e543978578942f12ac1964a1387c6284c5a588c094271e5476c80310c9128161918edc93f3107c3c440e58cc6199c44d889704e203924eec4fd12fe226c50b497f831e1034134496188d6102c29b4955817a0082415c47914910c3e3ca87d7061e20aa056c0ad0f0522ee37186ec90d30a9419f4291852223323f8c7f10a3521362c085ce90830104239810a8fe301e428c47ab83220d1a2dfc4e912d902162dd806f0f0a161c04680850c16255442c85970ae617342e487870a860d545d543f38c6627743c7865d09ca196c2dd8c3d0f0a2ed40f38c370b7e35645c083f310aa354c3c345b98b0e16e40bf88c506811d1e15285b906811636076858d01dd1cb676a87de8e13210446646978bae167415d85491abe0f822dacac903b223a22a3c27b1b25143e0f38e86881f024c06a86a50d2e02da201c4ab015e167c551823487f7070c5d243cb8816061423c8536878b1eac0e9438191422acc45d42ed86d60d5c82b8aeb152a15445508a1b0702051412d8a210bde0bb21cfc57308160e7a1d7c01d00360b0a196ce1d1d6a19045768645141218a41e187cb05750b9e262864685c3151c1fd85fe82ab3f7c4118155065a227c7ef87ed05c2240c3d742e19fbe1fb4170876905ce0be4433880885cf0cd44788275036e20240f3874685c30b9c44c8fdf0fda213c62f88f10e8a0b8417d810f87de1f34087867c85c33f7c3f6874511e2213c19a833704f60fbc3e641a185560b8419a833711e223f43a2824d03421f3400c8676865b208c3f682ab109e0bfc426897e85cf3f7c3f6884f05ce0cb44de889e865b20241d7876914661f3c1968a19146a1eba1d7c0890f5e0cb67ef87ed05563f7c48087ec85cf0b9c44f85d91012198c27d85d90fe60f2c2088a130f9e2864305408983ce022443442e786622812153c6650822226a0d3c5d51912140451741559fbe1fb4411890302aa3f7c3f688230556213c3d782bd11e200640de87cf065a218c0d382a7075e227a153cfdf0fda1f3c47882ab057a213c32882a70e5e337420742a79fbe1fb462f80a50032227417389a30a1e39fc0b582a7066d069e3c68fdf0fda208c155884f147a026430b862d034e2272196cfdf0fda208c3e7829b078a1da4010832d113d0f162b98fdf0fda208c3e7829b11e20aac15e85ed13f22864307887b07d6100c0b5851f198a1fc4173432d91e206dc3968808854f213c17c82fb0d2219cc196866482ab1f3c0aa82a685cf3f7c3f687cf09422274155884f1d2e19342cb85b50a8633141e08489096a1c1c38483ef0cf602641ef41559fbe1fb441182ab1132213c316899b11ca01740aa841d12c1055641188991fbe1fb4155884f11ca266c1e282e710120be43168d9f057a23c40aa8c0b079f1074377415580323f7c3f688230556213c0aa87af03720f3a523c18900d9242627d8908941f15cc50745b99142064c2c344d98b720ed426c41cd839a079c2b3829b0421291617e8d1c948333743794a3b865614043334a398536297251ac5d910bd0a9e153889c945f222c3054a2d82fe064c03649f989120cc444c8a2f05fe28b43c6889d098227e2517c899113e28bc519c909101e36f427d4a2f8f9e0aac44c884f145e05ac15e82bb067a029405581c1037a38141f78c5f11c21b2c039896d210e03c45a8876c945f28bc25d878c945f213c4d18741113927e644e89f90c8e2272516c6271076066c32083c50c4e213c19b833500ee196c623858104a62502381c4b50ce21c0a1cec40b073928ae0c58344944f1e3440488ed0f9d288e18a82c9116a030a50fc601144928662d985ab198921ee2b9887a942f13f4333472d8e9e1cb250ac03f0425284e44587ce852b0a541a081930621282e1f782af0c2e026415e4a0796de0aea502c7cf140a20ec17f8acf1045281641d884f140a17c444e404582320112502c50f17d927e62d887ce93e7)))) (q (q (ReplayFast.packedGroup 6 0x6f433986bb0476154c2dd824d0f9a174419e819b0d3a09d42cb840b0c11093612e8253066908ee0ee8259052508561b6820f8aa2155412d81dc834b1d1484382ad1bcd00663ce87c500321f2402081a503ce15b44338f33042d06963ce80190f920104103843b01c61f140838379034a1f74010841f08e6093410a85730fae2cfc2e189a1036e06f41078275067a0cd42fe80790602406c4be4215842a08ec1cd424d83c21cc20d2c79d00620c8c7ba4019820e1e7410380310f8e006430a82ad055e307433b81af03ce069416b8d091cea10ac0db80c9007621643ee854508861f5c27789d8835f2a540d78a908033041c3ce82070f8e0af415d8019036e06f40d28a9506d62a4484a81ae834b1e7401887c503ce219c68482f90076393410740318f3a1f0c01887cf125a081c08382ab0826385c3e382bb037a387433f86170c6e18d4379835b034900c63ce80310eae09343ed810709220b143e444918f8618b43e38a330e5d0b163e1862d020e0aac0208473057a18fc051859f1c1e1f5c47881b711b109363ce80310f8a041c3ab881f0f861f1c4de87dd05560af405182c50f9211cc12642c5820e1f143e18757040e207c47881bd148a1f1c4de87dd05560af400c81b7083e0b1451e809901264254221836b09c6220c0f38f8f0fae209c03783f5041e185c13a86350bfe0cd42d082fb18650b1608387c305560af4051824d9f1e398c01d810b11be1dea018c491020e1f0c15587c50f8e0b1415e80a518be23c40de816705f20bfc17d87dd021e0b9c33384fb0061059e62f82ab057a029405581a10c6e0cdc19a8167133219d412642c5820e1f0c15587c50f8e05ac4de82bd067a1f740528c5f066e23c417c82fb021e0b144704491820e1f0c15587c70fb618b424887c30f8e1d02248c2bb037a0af43208491095a12945204579961203c22b7ccb318161f12083c1070ad71f3c3df84810ef5041e08387be81ef11e407b449b99461cc20d9c2d303661cc2083c8d11259040e08181070fa1040e5288e810e6101963df87cf0662007c09187db09421f1c3bd84c109aa1334758857f02061d5c07c86e90fba019405884031c862c6c214835b140e1bb2201c4e50c62274c77387f10a9e270a081cba30afe1f1c05788db17ea0e643e540659c862a7200fc7d9003e1f5c03288f50f39019603287bf0ad6007c3eb87d90c3a15bc44c40658ad6007c3eb886d01c624b43e0841f0e620b1c4588a231945007e00f81030f923da43ec401f82061f243ec801f09361f3a00fc9430fb601944368403003e1f02081c5790f8a17b44a187db00ca1f641bd86610f3a372c3e7894b100a040c3ee88b7117a1dea330c95506f62a1c330495590da00cc54f80648cc319843e78a8f0ef519863df89431b721f6a2bcc06510da005c2bc87dd0f3a198443687d900121f3c24d87c8928721b44a180e3125a15ae3e787d90f82187c4a5856b0021250e3bd89550f7e256c3e48943014602fc69b87ce928725544a1495b8fb23da43e08955003f1efc43680e3058e007c39849558fb221b407187c10c3e256c72189550f923da42388e5b0f9e1f0c4b7c0af058125563bd895b0f3a2ec44aa495b8f8222e43bd495592661f3a44ccbb10f91019644c87d908c21f4423687cf082611dc3e4886d14da0194051894385921efa482ca250c021872479c46d0c3d1ee63dc87da91570fd46a18b430a3113663258ab709b21922436c86d0f9e1d5c3ec861f08fa2a1c53387d1082622ac21448d193ae1dea455cd3d1155231e4689056915721b43e787db0eae1f6444c847b08d211f425587d108262a1c21448998c3e1f62436c75711f21f62435c4bd08611ee66dc87be8af3005c48987dc886f2dc44dd439d88ae1132172c3b50bcd0b3e2ce85a50f9506ae0d587d911da1e5a0d5c84503560b3c3b942df862e22844628aca859f005c02b88c684db15cc1ce41ab8fb206ac3dc4243853624120d5c96f018e211400b88c7104e07844f58f8e831f344c0d5410980da3e2c0c7839702120da482c40f7859e09b40368f8b0af1034627580d081eb329c4a0404781ae0b5407a80e312aa053407a80d701c6011c0828473004103d6578906880cf23cc03387bf01ea22ac43540f580ce1efc479818f007622ac08080f71cbd019e07182df00ce25a444c806711e611bc43589850211019e0338969033a1f9410381f5004e010401d80f50fce3e3c43687fb06d62d6427785550aa20e0c2e685c906aa07740bec6c30de5019e479846f05ca00ec033806d01ae05f4082406785ca0104479846f0f7e25a40338299038e088c121843685cb23cc2378e0f05c90e760208479073923ce72f80d711e6250c03648f3840e23cc3fd84e91cbe035c064895b08862f5c30887e118220c7c4338b990b862ae43f3495b840e256c02087e712d22e6429d495b83ca085c14c87be9287397c45587be85cb0b944b448f39cbe1efc7c788ab81ae00ec2d489689133035c172c5a90f7d0b7e01087fb11363982126c24d05be184c17248798fda1e243fd4207a0e2081a227c575040e036c2318a5103ca079c435898500da284c0ad8377089d21ae01d8579831e04222baca61040d0d9e4a1851a840f0d9c7c780610076081c3e843678f1e03e441e88ab01c623cc3f7885105b23f1c41242d985560bfc31989bd0cba) (ReplayFast.packedGroup 6 0x89c3cc880505220a943cd861f07e609ac4a586490c962adc26c85ad105228fa135c797100a187c1f983f50bda1e3c560878d0c92192c02183ad1fb2162c13543f391e611ec230878d0ea6120c3c742a58c660a9218bc01900861e32152c8050b86006455f82f90cb50a464ff8786810b1dfc0428beb0ef9021600c82970dd216e43cd82a510ce021414842a585f2228403783f285232cfc0ea8bbd0421021630c80850aee0dec15585b9052218cc620833103ea00641528b13062e228401f85a90e950a9661e86330b8630dc6b784271822018c1b686e313b10216148825f0b720a9445c834105f20c5c45087810c661974042865a85231ba41484079805e0e1403c80f0819f0dac04f84470832033c4a0445f883e1e24176444b8ed2115c3b544218842147a213c4e51a9d1086245851c883b05940b686908837051c19b438f86d6154412d820f210e1b0420d805f088a051404f4389894610a21bfc429082e105447442ef84ba0dfa170c25903b90b7e1078fb70d121b02083c5d5020e3222131c7f30bb2159c13188c50c0d0b5e0bc8a4685a337cc01a42c58b8618cc60842a98356204a149cd350c990a1e4da8aa084d7198c332831d0a1109862f6896b0ae6181a11dc627033616742d282bb15ba282c20e86ec836705b41c740719af201c20c6c5df0cd905fe3168a3282b7058c273413b813618f42d286f2820f19940ad85088207176433640db837a23a2061c6290c561bb2047c41700cb04ec1f4401980321f02031c5f9047617da018c4e10a5d007e0c58348803300640d9830d0f860be403287dd003e06343df401f8062018c00c801f0b721e7200fc1b30032007c3e4875700c60c545168107036e303c5d34031803e1f24081803080cb1ba400c40638032041c03187dd0632126a031c10709360194064801f0f92041c0db803100321f1c17c830d11421f0c037863300c61e74398819d01b6196c61e875714aa37440b9869080c7041c0db801903ea03e43ab806312de00c2032c1071eda0b5a00fc01f0365018e53987be803f0064450801f030e1dea00fc019062a0c5c031808f00ca0c643ee830d0f8618cc45082f9020e0d2400f82a912a101964668064811f006418c87dd061a1f0c17c8bc10fa1007e3ab801906321f7418687c30c66007c450806f05f206dc018841f0f8e09ac3ce805b0942196c32e8c3d18b2139467581730cfa017c34886770e4225e44268cae80cb3e2c2334063803206cc450806308be248c270801906321f7418687c30c660be432e40638fa2018c018801900ca028c53f84a1011e0d0c018841f0032062c061408f803e00c420f801905f20c6418a830d0fba28b43e1805b0c661e74135874712a101960318019011e0c5418b8a2d00ca09843eb406580320c643ee830d0f8618cc17c801f0062107c5da826b0f3a016c164806482130d0c0bf8340811f00641a1818b0ef5018e0478018807b104c23c8063007a0424483810a811f064423c89f106860d2418c83171142023c4bf8ea70a6d041e00c810706321f7418687c305f2063416387be84c322241a44107858e041c3bd417f82fe2222083c0190f7e00c40838757015e098416880c901da057c1a1426180320d041a182611169041e79c801881b700c406480db209d00c62b58031020e1f7400c82f9061a1f0c0c6c2ab0f8e0632135c1e70ada0b7a083c7cf020e0a4c3ed41079cba00c43ee81070fae1e74721877b1342189c3e38a33003228ac47b8275174e1d5a083c0310fba006408387db0b3e23943e1826b0a1e3a22135c62700320cc472985c317fa051c4ed85f90bee094411dc07b050904f631388e513b5041e3e780310fba19a472188f10f862ee417784cf097a16547584031820e006418c826b0fb600c43eb8e431c75041e00c83191cb901c66be843880631f3c01880191c363ac400c88ff0ef60ee43ed86cf0f8618b415587c7057a18fc2ce8617013223c44cd848d0f9500c600c83190cce14144448e3d0ef622d4512402b990a266200cc0190f8a041c3e381c1120600ac6598abb1b4e33fc53782bb193a0ebc09e807116de09644be895e8057041c00c81c100562684083801903821f1c3bd8cff0a8a0aec161835d06b6165c5b784270e2e0cb42d387db0afe0034326402b8056041c00c81c106f62b340e087c7084100ae08380190f8a07043e38009005633fc64289a105760ebc0198ba7055a2dbc13b82891e4e2662015c7c500121f3c00c8107056e07046598d250f722aec13c802d0ef6249c2b7859705c1006608380190eae08ec3e482c50fb633743a2802b148618142cf862b037a269c2a1402b80621f1408380190eae24b411d87c9058a1f6c01587dd06461f1c3a282550e3a33743ce87d7049a0e6c7b1828709220e242ec844b06e912462a98e051b5d0e6e0ea855303cd093612685d080571f1c3a282550e3a1c1c3658cdd0c4e35ec0cd8add0d3a1694258848b091a19647738ac70b9e1f344be809f067a00ac0398617055a1db211dc23b0fb60b1600c892d0f9e0a4e499877a84770dec00c892d0eae1e743e281070f8e1a043eb85730e8a095411d81e7050e0a4c19a82f90602203c3ee42938f8e09d412888fb0be2102c3da87dc850f1b2c00c87570f8a1f3419e8337050e0be4039857884771d1412a871d19ba0dec34089a1038a)) (q (ReplayFast.packedGroup 6 0x12c62588216876b17b430c865106621caa083c3b5020d1cae39588610e9636c44c787570bba18744668a1e8eaf26540a589048e970a9c3cd449180ea1eda1eec1c1037a07141578b6f0ce61b2c38e86bb07b601de19a83371c0a01dc70143db914e0b842a9437d99ba15142a482c3057616941a583af055a025c5b787330ce61c7451e89a1049a2a4424885510aa6091c1be81a5066e03c41d58c8507b9069e2ea80a10b56182c20885ed0cca069c17c8897066a0cdc028807707b61ff2398c35707d11ca63ff892f10111c8626183b6897b104c467446d8c3e11b44a48915059212f43908728897b11dc25e4721814629b47ef461b8c3223cc30f847b0c3510be49c8782803310bc00c4717921a006209cc1390031090e12180188e2b278400c4709945e006214ac29500311c1651c8018839b073400c40a18142006208dc11b00311bf63e9801885330a6400c41e383c60062372c70500311b3e42f80188d732a0c00c46ad91c600622d4c5a90031021e043801884cb099400c43c987920062351c8d3003108b61168018801f003c00c469d9eee00622f2c5e500311a265f180188d032dac00c43d587aa006233acabf0031198659b80188cbf2dcc00c463596060062303c8a30031020e04180188c03222c00c45fb965a00622f8cb23003116ce4fb8018809f013c00c4237846e0062111c223003108f611e8018846708cc00c42a185420062146c28d00310a2e1458018845308a400c4297852e0062122c2450031014e02980188483090400c4249849200622d5c5ab00310f862d98018838f071c00c41cb8396006214dc29b00310a7614e801881cf12ac04d80e71e6219145768ca71d6a0f844e8854106ba1bc4343851f083a00dc13b8204811709c42f3407587c640343fa4015815e022c2558aaf002a01d21d9c3b30031178e1f187f4844b089400c45d18d4602d211fc23f0031171e3ff82070f49044620a84e50c6219642e38c4d0a9e11945fa83890fe219f4356801b012a19dc63f81108b8318bc63b45b7869a1552217c6490c9612e421745b1832216be5a380188247048c3c183cb106916b6711851c8b2b270c673405f80be1ae22c5c6990df9010e021801884df0064476875283e300843af41b1885639c421b826f036207c20b0c161131d15e634280370d223c9455d407180e22ccc0db8b57058e1d62038c0710ebe22e43a9407180e21d7400c80210eee0c8c7d94481836e2852038c4810eb20aac225876100e21da415e80a911e200644b987710aef0fbc2b7c7ad148a15ae4d9827b0cf901c6240875905561d4c26989270b2e01c2240c75309021da41988019126e39622abc8a1068114f627c85308897192c2668752834f069c00c41c991ca072209fc76100321d4c397813e8813268c00c433388120062010c3330eea155c01043338c4e112c3b08d950c82066c3a980190a7a0ccc4e4833686670ccc289865c8a7b12b419a833d02da144c4e685811ce5112e22587750032189c3b085090ea627244e5865c8a13189c72b83010be1112e5ca8021083e14f43b880190a1211ac2258d890ec514f6010841905cd149e24586ee8a1313141738d710b2e16b41db85058a860d4443544f580ce1f7a273c5c307ea0fe41f8842709ce2cfc32f865903b6184431789c50aa21bc40128d1089cf170c1fa83f909d213b448844e38976120a26cc88d0031133e3b580091125132645c8798897b00644d88714896327040f9449b80ae1d52241c483099214f2241ccc9099a28fa012c4eb004900c60af803088cb3b9c3f8869088b7035462486a903b21b942e043f383b22cfa1a3c8af00310b9602487fb0efa186400b87e3003223b43ef42a791da0062148c35719d60a42047cceb011d0a460478428809301243ac82e505221f8c15387f50c3e126c23a847b0fde1fb42098dcb06ae1fe469e842885cb2a243f3429180921d6447c87ed054e1fd430f888f08fa11a43f387ef07ea2b0438484f50031012630f83470fbe0c6433383470fbe01242938501144a08c645680188093012411888eb0c3908c602487e708ca0d1c15384830fbe058618c892102c214241da85e71a260b4a0b0c159132901261f98275068e0a9c3fa837b01c60a4440280190906178c2ef82310fda1df449988b5068a2ce4448831d009205840278aff0b6d08c600c8dcb0ff21df46c382310c950a461f9827505221fb422d82e4890732dc1a342e58fde0dac1a382a70fea294c3cf87df1cc624845128eb7131e0b942844291868e0a9c3fa8dcb0ff20a4400c43f3868e0a9c3fa83f507e61fe44928cb90bf50fce2cf8ae4868f0a9c30c87e30012244c3f6861f08da11c41f987e6854f187c15387e3090618743ef8601068e263c2ee88b50ef9120e15387e306321f7a153c873054e1f9c2418b7e854f11c44b182a68907126c3f784830eb200243f687df08da12c40b5803306d61f9425e44b182d612c225ec0f1152a0e0c0ec81db06b2262a258c06f07ee226c498851c8937116c23482a78fda00243ac429f853e00620d3c5d5054e069a241c61f08fa11d423487e70fda1fbc439846786d6231a223c973003110662d8801887e71fd478185ae875b3a8400c417b80c205ec0ac8e2e834f16ac0d342a58b5a0062148cea1156e192c4148bd484d71d344e8408597d602143cb85ed0efa) (q (ReplayFast.packedGroup 6 0x12ac494413d82c21e640e986270ef20cc43c280af0e72099c3ca85c3027a166c63989ed0dd9099e05780c70f2e1dfc0b0879904de1e0413586e502be03b4064887683a709bc3cd87810efe099c0e9426f82c22d2c3cc426b861a1dfa0b0c1611d9506a663f8caf056207640dd84150a920f0c0d4821d8b4e0ea438c416182c21de4042877903f71e0412f877e82c31dfc0b087871762305c3be416186f605843a981e9868e233418a828d068105860fa87850dd21e6c59f8d6f07e6076c0b08781078a1df45ae8a4c82c3170c6758633177e196461783070cfe19dc373867d06da0a0401684ef0bf203a410241138b862cfc273842703b617f4500828103f616642d0899f07562502063c01f0f2a031c08981610f3607a430e8bcf1ed21e3c6b5877e83d3044c063801f0c3a07a430f41618226031c00f861d0c3e05840f4c477179d058630f8113003e07a43c3847d08e23da43a9878d00121e0c0b0877e83d3007c30e80c702260dec5e74113822607a43cc861d0ad21e1c10e878d06ae031c5fd8778843b24d40f4c1130c72031c3bc801f0f2a36e43cc40c7900a18640638783002e07a43cd891311f21d4a0f4c0c70f0607a430c80170f36244c3a9878d043a25dc3c3421d803e1e541fa8a6715821e3a0f4c0c70f06186400b879b1226223c3a940c7803e1e540428781018e0a5c14a40c7803e1e54042878113fe031c3cc8805124a07a4211879a83d3007c3ca878707ea2802063c01f0f2a02143c086191b961e343bf80c7100a0c340f486690f3507a600f894b0e9206b421b405f87ee32545d3824f00bd063e2a7818f16761394213825d0fe2261a0c7c6ed16de153c37884650f96236c5b0417b96761394773898681d7282448040df92da017a06cc3e1076d008e0bd879b13ca232442e80230f7a3a643fd874502ba232c1f788f11061008e4f288c902f603640b181690f36008c3fd885d01be18ac6e688cb106241ac44f873902e203ac61d854104023744102824f0d21037e01187fb10ba232c418862d151e227c2558ceb18b2004c04d813b0cfe087464b40d983d2037c0c7817b095a147c1df80d881bf09ac44f826f01be2322137c57f08323d7206fc0df0ff609ac44f859d0a86026c1a884a1152610e2135c5ed02f6279c46484ab0135063e2f680df0ff605ec74c87bd10ba063c13789e71d3a2324255851f18b223a42558291037609aa137c0df20da1fea0a2c14509ed07a64f288c8831f05ec4f28d95119105ee3cd80df0ff62a3c44f800910921e6c4f7881681bf037c4f288c910ba015a06fc85d0f36279406f88c882af094453280f30e7600bc470412f853621ea06fc7411fed015e3a2825502b901261bb80de803f015c00f85ed00921b54137875a803f04bc2f680490daa055c0f4801f053e05ec513894b06820be477f878e82f7055c00f818f022612ac535401f8bda012436a817b0c3a15c40c781131762007c3bc41938622064c3a841e98bda012430c872a831f304c2f680490daa1e1c153880282f723cc513401f8bda012436a829f003d05be26487ba82af0184097c5ed00921b5415386ae80c3111c3cc40498092055c09780610c32005c42e815d93563b3c061412f8092186400b812f0092186400b80570eee217435683e705c9055e024861a80c3012430c80171192012430c801713c9015e2f6805708f6258c0ae86250c4605bc3d5871300c2055c23682e480c3015c23d896302ba0644312862302de1eac0308049082209a429b849914ce14320abc8a110062ec43d0406180c2055c717416f83222224301817b04d1015e439804900ae05744b188f7102e200c3d0862508ea11a4513816f1015057630c8057009217b436a8017025f23d43de41138d5a0b9202bc6ad05ca015c02486190bda044c36a801711f2227a089c8f9144d015e5d88963009217b4438880303d223dc36a40498e96044c09788f5182601243d4815d0f6212f425084088093044c0e08baf0c3e04bc47a8c130f52012402b8469020e2f7c3c385971bfe3be4323412f8092304c0978737031e0d4c43286f710050d4e0898049031e0d4c5338bb10f610d4e024818f0ae2081c538880a831f23d460988730226015c097873706a612ac25e87a90e22200c2cb842b0f0e063c351435388ce21ba097cc13022604bc2098b4106a504be089804900ae1adc09741b5840e202a0aeca67009104be53388a88227044c47c8048822723d451b86190f5e3f044048c1310c60124533812f0856420c44940498226012451b815d0f1a23c47f4873682bb044c0248a3711ea07043d740498bda0ed436a811311ea00243aa8c130a7e1ab45d8804882271ab42f683b50daa23d430c849b0226012430c8fc08227044c191812f02ba199c26c81b482271d6c76188730d5a17b41da86d500ae044c60986191226126c40a804910062f0c38881c10b3a0b0c05580a510160dac54a88010b69044e2f683b50daa1d5c038811300123bf2089c94b0226015a3abc0570eae3b0c089c107022610223b4c775001222723abc3b50e51015e3ab805681cb01b428080e504d114fe3b1800910c506d60da853e8363101c1db40578c3e1ab447980490bda0ed436a861908f6118443987691226015c39481b11f811da6479847b0d5a01243b18769176223d43aa475788ee273a3a5c6ad0091) (ReplayFast.packedGroup 6 0x18a0cacdb90f4904f62508433017702ec01e41059be6246a05fc1691be62aba01cc5e50079008e05f87bd102e008c3bb86530ff604f4464810510ba190c46a40238ca61fec0ca8849027a232408280bf10ba008c0b588fb092208bc19e82510b22367c01c4195817e205c3de8149917200f209ec03d0966192a09ac2f910cd041632987fb020a02fc3de8817026a1ddc07c844f109204f441888fd0146214c44f803d030a20ac438845f10fd04d609a86530ff604145268545113e165c1734135817e04143de8817007a16e44248009113e04d423589270dfa165c28241358ca61fec09a80a311fa3fda09ac4c5036e065402986b9026e04d41458148832b39ac37e4105820a2ac20c5c4c70079041646486530ff62174397403b9432042c082803b116504f605f87bd102e18d439240bf817e04f43bb8023118600240c5889e827b194c3fd80bf027a038c42e818b113e070413f833d0d920aec70e8bb1194e059467582ad0ce615e20c5c03d0ca61ecc3fd413d81c6194c3fd885d1186279446481c10a92337416182bb0a8a0ebc15682af0b4a1ccc51e40eb944200f205fc03d102e0a9c424408d817e00f2042c18b0079018626c803c808f2a3c01ec047007a1e3449a808516ba018471d8794810b01843ca80eb010a07ea030c0eb053e04f43cd806103961e040ef877903da1dfc3a3850f01f217c44348e870a6a07940ca85eb010202347fd8249041218220f6c1cb0f0209ac07541df8efe07d407581cb0f02077c5c2877d038203ac0e58781061a0a7c01e8e87067e07540f688cd04021d4c01989a0839701843c2813d0f36011c0d0c2ab04750676478862d1416057209ec0eb027a03ac40786650b76154c495877e8327064c08440eb970a03aa0b0c1b71b46152207ac0bd19ed03ae43f87830f0a1df40ce80f519ba03ac0ae8d951d9e1af437986f10da21c6c0b08add1412191415d859f0382072a0b0c78500ae1d4c7678d9502ba00f425081610c7628cc0cbca0b1341058666e819710fe00f43c687850a8a1afc2a1863f07de0d444f18611012610cc1bd845d02c21e3a075c77d01ea33740ce803d0f0a068407581d38a8619141e086ee81d71df40ce80f503421e0c66e887f007a1e142cf85a50dde1bcc3788add01d61b0c368871b06fa072e03b81bd07b506860cb887f007a1e3431586410942122c2468617057215244d08351013e10cc22b878e833b028c0cb80f581ea1e620cbc78310fe1e1415e82c319ba1dfc3098615055a0abc5ae81c1038a290c1f786730f2a0f74365899d0d4a1aec03b820f05f20c0c1b481970ea6034c2ba826d02c1065e43f87830f0a0b0c15e8cdd0c26290c1ee82af07de1b2c03b897d0a1206463e6822082c340ec222414591e206fc0dc8c5d18be00aa080cab50dde0ef47b240f5807a0c5a073c63305fe068206bcd9501e9005600a815f0105031e00480e680bb1064131403d90fe00f4023cb850ef900f60638783083e1e243cd877f00121d4c3c28e1d007a201c023837b00ba1de410381010cf219cc35480d700aa01bc069889b032d04060ce872681af031c3c180090ea61dfc3c28e1d007a201c023837b00ba1de4103843b06f2104c02086a5028a057c0b2841d01a6092c50e85130a2a242c53c80a306a2040406b806d03de151c3ca4145867a0cdc12880250d2101760048ca700ba19dc33786730df21a0c01b814502c210743488337028e01aa0b0c2771c3d051613f8a6f0406076c20e40478f0e1dfc063878300121d4c0238bb1040e1de202ec1b91b91011e3c380c70f06107c3c484670f3500f60638783083e1e243cd877f00121d4c01e8779008e1e1c1bb820b08ce1e3a023c0c70f06011c20f87890f3628ec004875308f227743c78379082601740a2806d1f1610341cb86cd0a6d05161948ccd0cce13ec2418a3f080214da02ec15f143229bc19488d70f2900f60638783083e1e243bf80090ea6081c02e84790082051450c8e13007a01b20a2ce85027206dc4a9405d818e1e0c00487530efe081c3cd84670f0d011e023805d0c7e184c15d87851c3a191407bc4af07de030a023c04700ba3712023c77f008e1e3c0638783083e1e243cd805d11ca1e0421589bb03aa03242a98a1d0b763b1a023c0c70f0600243a9841f008e0ddc3bf820b0f121e6a023c77d018e1e0c004875308761dfc103804714c203dc528405d80ba031c3c1841f0f121e6c320862d028a1e0202ec63b02c21e0425384af185e017430a82b103220d7411c842c8323129c25787850b3a23a202ec0c70f0600243a9878500ba185c2c1841305f21e3c530877e82c3031c3c1841f0f121e6c0a2c3ed0efd031e0b08799028a066c0b08799018e167c3ca40c7818e1df40c88f89059106462cb80c70efa0a7c39381cb0482088c46685ae828b1e6c374877e827b0c643bf40c7827a07d4063879702c21e641d9815f03221d4c0a2862703a628b425580150a3629ec11a8ce71ade166c68141d3827a031c3cb81610f320ecc0c88753015e057c07680c913021dfa0a2c13d018e1e5c0b08799076606443a980af02be03b40fa826f0f021e140a28a2d0b661dfa0a2c0af0e7212ac00a8d990a3629ec673870b02890646137878102c2064446682251fa22d943cd413d84de1e040b0879903a61dfc09e8753137e181c0c8878f02be))))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c0c88c2681a726ec4ac4055814200f408f800900e223c40e98025081208e46388bf7175e01544d48207143a03244dd881d0082034c051839306cd034e5fa80d1857e15247a686ec80ab2fdc004827f03fe2aec6f58ceb006e15e4341868b12f21a3c4d28bf503ae319a00ec0890142025401e80b300aa007420480d3047204a470e88070ade19dc0e087a6803b0254059808900aa0094050803d023e128428c83eb001a064402c823918e22e8c62b801d0f4615bc09488070ced00762bf8ba318ae06e40df801d06fd01662fd81070542141a00ec57f003a0eec474841517ea0ae402c8ea30f45016603f8d6480ab0094050800900e2081c21d8a1d045e0324050800900aa23f40948a0c80ab028408f800900e226ec17a402581420024038803d00b2059428d851d0942102411c8d7300aa29140e980d3037a07040e282070826358c06880250ce6421c19d86e10be6154c1b740d3838226a202ac165014200f428d84a1081208e46b984a300aa002403888f1173625e434280d3040e26a413f8ae11575034e0b2851d082600942fa833a8113034c06380a1016602547c0882f029e23c447e8c21148a0224011414f90b620bc4788a451c3a01fa069c0c710b6028404a803d0472034c3dd86db0f21034e05080c7012a02cc11c80090eea00f443e882f0ade291470e86a7102a034c50e820681670254063814f016602843c48815105e008c2708ad6829f031c04a80b309c2028401e811f029e06b411c8c890cce0c8c6fe8408835b025406380b3029e06b4050803d023e002403881d304c614540d9861508520d745b78de3067906ce0508095018e02cc08f814f001201c401e81ad04c60fc428a8ba30366074c270841b050609ec19d82f904ba096433685f90aa6165c2ef82651bfa193a132c0a1023e281413242838fd20e9c1414263974606cc01e81d309c2147c0b282630bfa16ec6e7866c85eb06344ac428392821054249426384f619f44038f1c835b028401e811f001201c40e984e1094612a42898511035a0bd43d18207082613ac131827b050623bc3f48599055e16142fb426384c60cea17ac27f1906098e17c8308835b17b45b185e506462b4418481ad04fe219c38f41d398c6315c40d80a309421a720a7c095018e02cc2ad411f93f2008a059c0a111e23874059811f029e15bc40083ee829f201c70e8a4511fa0024038812903a6081c2b786a70cee36440a741d38ade19dc62b87a70a2629ba094c1bd11e1047e05980a1100e387442d8b970add02ce0508789004623f470e8a4511e208e4223885b00fe02263dd81b7001206f440a885b0eea081c50680890486104c08f8444812b0284004875909ea1e7c10d87e10142031c3fc87e5001221e45228ca718ba1a640e9844704723c0c5378c9d05f202cc04a84e10a2a04a2059c517134a17f42c085fe812b1a3c34186950d421f944558c93012a25042cc8caf128a277a04ac4150c6e2fd421484970036025405941d38142329c10d87e1148a317434a870f0f12031c3fc81d304ab111c11c41d389520e8413f8c7107e213dc2ff83c314f1071e0e38022818f02842558dc515da282458e87df014200243ac8dc500ce1e7c2cf80a10956315c06341c7844a27520d3c2c313260aea06bc8e50b4a167462e8a4501ad064619185f0831b071c0f0874f1cea0a620abcff5007905562a8818c8207144c29340a1807a3fd419882dd02a9015e31682ab188100ae31c800900ae0d341a5884f1bb2215c01588fb02d60cf413a8251020602844258157143615242a182b905ea310431d859082070be442b834f069a214480f84410046138408183a50696002c7d785b719fe229c19c81dc81430d2c22c80790a923ebc2db854319fe06dc2dd81d50b2e1e9c2b9860904260fac1c584d680f311642b2891706e61e4c27080c90a3a03c41f58b2680af015c015c02b0696376442b80790c260aac31f88011036165c05082c3036e1a8c01e40a186960f9203cc02b188218b4783881a8057074c66e82b70012184c1568a09148618fc2f185970b4a06443778489091600ac011837d0bb202843058407110900ae16180ab0c7e290c2848ac70cb20c0c0158509058602ac3a2800904aa266438e87cd109a0cf403989a101e201e462441918c2618fc50482ad19ba1d140e282b904aa2594244848b034e008c2848ac7032225f20d3c6130c7e07042cb82b71486178c66e865107ba176413181a70142182c2038c2683a733743a2800905761ac41b6862b03a606f44b2436d99ba190431f85a5079d0d4e27e80228223128c0884137826e00f218bc58b07f90426458894702110c56260803c860f18044f9806c85df189c60842b1897e00f2153c4b70e410a563b488468313062401e4291897600f20d7cdf10079033600f860f0c1615f42ed407986d62a540d7838f019a01e2145c789154220d213bc4cd007909be1ad835d12f509ae3d280090f5d05560aa883a8403107c3c48023007a0f2c10084e3101a334440a426785ca1fda11ccb930bc508d63f18efb108d08be1a68d6310a1088e05687a483a307443ff4221803e1242105c2290e3d082605e8f9c817302e401e42039212008a100c4cd079507ee37f864883c7078c0084185830a00f20f7cef9007907b61d6883e83bf0a5c1a441cb81f220520a3c2ef028e) (ReplayFast.packedGroup 6 0xdc46c42d581ca0b52197c14505a5021e725801103c239d404340cd80da1804066416782ce0cba0f7c6490c962adc15281ee86730c84072831f00da01dc56e804f0176128409b432f822a0bc2180c04f00d90bde17c8ac709c214cc20888a10fbd0b8e27884ef16521a642d282f702750b762ac851906e2139445d42a38f760be441041cb81ce008a0a0c83d00561fba09ac017108e04d40e589a1149a05020e5c847052e072c155882f1c8220520e5c1cb108d095e02783110ab9072e15e829710b60d241a0818705f20c44171882e8283072c3ba41358282005c423885b102a143c41782ab057a0aec09a82e28283050440a41a58316115c0428d6d026d050660e81f5002e211c42d80f90eea1d1416e88a9054620bc155825702820aec0d281bd167e31244cc88c10dae1d1a151c30d07020a8c0c3833e85bb2a5454885cd0349005e03b841f002e0b7442d87f900561dd4180882f102a0c5c3dd863516210c5e01584da834f069c60e89a086031fe4015885b05b10b9e19d819485bb010c03b406b8fc21e8c0e089a0802f005c0358077011a08bc21c83a30c9d01ae2c4801700d601dc1738597098a11ac710406b802e0cbc010816b00d634f4494411b811a13cc166406b865e0084648887f065e01dc0358021203e1ec44128113114a004408d84191d7d01ae22c893b014600840b58d3d15a9005e03b80171812334a00bc017067201dc3ba886f0f7601ac2358079811a0b72035c85b02d623ec180830300d613a428e83d900f2302c13e831680f30c0c180811304fe0fe45f98bb315922732035c85b00d6044c43f406b91520c0c0b5886f10b6230403c806b194a3aec13e809304f2116a035c30306021a3c48886f50cae01aa00bc32f0eea0d8c47d837b002e0cbc3ba83390f7600cc1b1816b01e230640498077011a18641808303059a25340db8485174e10ec13e89c686c701dc0b0c08d03160584166435d83160d3e21c833b87a204da19cc077011a1372197d04700ed07f614881fc865706b40114329828a06e2193c35307390c961a98022829f05540a7806c8423159c0f382108647045c0df41fd87a607f218ec843112a211a18dc45706a6114218cc04f00790c1e0bc8189060d08ce01e823305e50c4e4ab896106c50b760c5843483f703940dc41958176062c219401f8daa07ec4238d170fc6007c0ca41ff8b761384011401f803e017447c894b0ac61ffa0fdc01f03af010c02e415988a605640eb412b83fe0b72094c5bb0365049e16182bb01620ab4474408b81ca220200fc01f0daa167c4928846803f1ab400f87e317be1e9200fc9ff106a07d436a87ff003e1d7c2e3888f1a76201200fc9ff106a1ab43f180af003e29b441e401f93fe20d436a801f024e0be404588050c3e170c09584608117211c3138bb51ef5007e36a89151b96211c00f861d0c3e20147bf808b08aa04a40fd408b88923364045430f81ca219a184c18100d90246027809085f7046408d895c85eb014c124408b8046022c0df42dd862a2f9216bc31503f50a860bc806c85070624148853284cb050c3ff42638b561c2212ec10f037104ce23585250c1604cc30742598b762a44073424d821e01b2099c57d01cd00f6099803c826304c401e417982f200f2123c4cb007905d60ba803c82ef05dc01e404f809e00f20c3c187007906060c0803c8307060c01e422f89a600f2029c05300790816268803c83ff135401e4119823200f208ac11500790486090803c83bb194419741d78ca2142a0e9c6510bd1008e3318022837f199c01141b98cca008a0d9c66b004506b6280802283231784011418d864a008a0b3c3270045055618e8022829f0c6c01141458652008a0a1c32b004504a62818022823f0c4c01141178632008a087c5dd0045041e2ea802281cf176401140e58646008a06ac54f08c9034e62b837e81670d2c4f140ab882a0e22050c29f061d0256313865a80ff12e4325407b944e017203bc78901410176050883a80b322545c987f480ab0b5c01e404589f6008a01bc0dd09fe1142015c059006e00f400480a10056216c02e81430146015425f811700ee011441740778056216c0a180ab02d60cf419b825105f21d1452288f1037a043c4cc83e300de25b403684e11655015601b802b10b6050c055816b067a0cdc12882f90e8a19440048055148a0aac47881bd021e0fbc4cc87070e1a1c74704807b00e625b42d6842101e2138421f843d096a0f7c1dc824d02aa0eda02ec02b006e00f43c882ab05ba00240508059006e00ac42d8331057a02ac0528c5f028a23c440681bd0ce6059c35286bb05f20bec0ee82471332043c19e806f00e60f8c07880d500ba11ac2058a0f01c901764378a95101d016600480a100460154021802b10b6039a02ac03d00561e4401bc00900860282012c773003e1dc200ecd2510dd003600e800d01420254044811f0166200401b851b0fe22e8c0b2855b00fe1e841f780250d9619f411c82fb00ee017201bc0950112003400e88010142128420482390ab6009670e8576803b003404a88f10ab5003605080950112047c059803d001201c4012801d11e2074c02a84a109aa13043f8851917462a741f580b101a6041c01b823900b2003201bc00907ea09fc0ff8205006e1a14341867303ae1a3a069c207031a287406480d2820f)) (q (ReplayFast.packedGroup 6 0x13d403380bd0076205205ec06708de007404b826900e9025e6ec8a4316420d4430984a11afa10ca048c06708de007405e83b1086a042c1538a190a460644011406783da011402e8009003a019c1a98091031a03dc062807501b6392c099809711ba01b429f8411162a128402a8532818b0244022805d0012007403380f7031a17b407e8e4b0266025c14c806d00aa013c124823f018a163c4fd83b70072091c08e831881fb00240b887588123007402280670876081c40a806700ba03f41a98463030a024429884a11629024603a843b040e024440140fd80ba10ec1038de102e21f7a033c05d0012019c0c684cf01ee03f403a829b01b6392c0e682ed0a7e23642b9840b1cea18342dd839a81b700243b08759065a129c2578e1d100e337406d812681fb00242cf88e50eba03940fd81bf0b7613841cd8b09143903de497805c80cf01740bc80f7040e378403381a710de03f40c48074834f061423c80411c2616a458840fd840e387442d841310de0d5c5368a790a920ae41f7854313b2123c30b40f7834e3784033817100ea0244103817100ea03dc2cb80e705da03f20d3c1f5111e06aa0bcc179102902460c280908313096422f86cf04061a220bccde102f21f7c03a80f70b2e04bc073880b05da200a07bce1d1fe2151432280f70c7d05e62cf88e502e21f8455087e7030a059c0e3829900da013c2068af282e3167c7f883a0828b195403641338286239a022c0450031048e04682cc812f07941974045808a062c0998843074620d41b7883d04b2025c3ff410f90662064155862d06d9039e07386ce808b0074099858912d6210c02e8639003e1f8c11a81230ebe352441a8573081604bc30685ab07c2043c5f2804505060a8429941239086007c419812306ae1cfc0b88549059e2a82099c59f11ca1aca069c2a5184d025e0dc8145028601b4208803d008a008a047cc5d128100f613180d2803b00743d280970eaa0096015879f0b7a09aa00ec097004a00f4047805d103e007409981790ff200ac0c64179811e041c0d3815f02f20624300806d021e071c3f0833711ca0be42cb837f0365069e04781070eb217b402e818b12c21f9c01981a70436359464288e518ba317c2d2854107fe0e1a0d3c18b12c21f9c1ae8759192a07540518a5501920c6c5e887de8267062c0468435067611ac295817903120f341268708820f07040158761034d007604b8025007a023c02e881f020e04cc0c6805d031623043fc808d086a0b3423581b7003906362258774826707041f1802b04fd041e04b8025007a023c02e8047044d03364728a84811f107c004844b0ec20a5404780cd02be05e40c4806d0496071c3ae8337067a0bf413e8364819b018402d408f8012023c3b8841f09420a4412383b7020e0c942678a7906ae14fc205832b04c5023e20f800908960a542cf81c8807b07b40128097108e0ccc09987e3007a01740c5808d086a0e8c066833a807b107c0c681cb036e023c41a840b007a05e40c4806d021e0ca4394403d8a6606b4022860112ba00e41ea849d076e014c01e408f86ae072c0db8833059a028c047842c83972ebc41a840b039605e40c4806d021e1d9c38441cb831a107c164418d89420a4412381fd076e041c192883d14f20d5c41a840b0e1206b413281b28267211c19980970ebe009415b81c1149a01740c583a3106a15142cb88f1174e206413a813302f206241c741338c32063422b8133028214cc1f5855906d6072a0c6c5370a6210440d6818c8747062c4b0840b08d605e40c4852d00da011408782630e120f845f24333908636e43f1833300ba062c0468439059a0d440db8ef086671f8c71d81b7062710bc16642c98d56016a012c09703da0092100c08d086a0cec23580cd8a5605e40c483cd0199009600f86ad04ce00ac3ba802b1b72009204bc0970592080404b81ed13fa1fe2100c0970032038c15b81c104fe178c44a8269113a2ec4100886e84ff09fc3b240198032211a164c1ed0f75007e00f8844812f025c02e846f032a01e41a882691bb2178a134c46f032a062c0c28312812f061404b82c908f209a411c8b5f066509a620582690a6e06b4022824703fa0edc083870886670ccc3d3879f074318140de81c50c8a18fc25786290e650b2604b87a70f520d5c09281711542167437682c9066702e47ce42c98f4e1e7c2a4873f07dd025e0c283a1012e024623c840b0a6e09a40fe81ad0c021c240878f8b012201b204bc09701720b22069c333076d025e1d1859d0b4a0e940e08541038606ec3f287e7011e0fa40698aab012e18ec30b43a58b962ebc3f343a38a8a070455087e6874308e41d08227847236e44b48039044e1f821d0c0b9191e38ea1cec1c702ce01b21c5c1370603071c0b3830084bb1ab4133418d80da063412e42d381ca0b4a0c0c0e5137100ee0c280bb08de00ec0a2838a82eb06040ba838e872f03942f8438f838e01b21c5c91d146108ce24e852e822b045411942e7831611bc05d82e6871306fc1a281ad04610e0619882f9114201bc2ca8d5885eb34e417a423782320c6401e8311046e0bca146c347128e0a321bfc5290c150cee0468079031610e4235833a86fb08140298136816f000c00380b686e7163462380ec86df115c1a9891919c90d9e1a38177030e08c42ab428d86820d0c1468a2c86c7) (q (ReplayFast.packedGroup 6 0x5440140b1908e20d43ff8419008215cc130876f042e16ec0ea85528157193409581b70b26090203ac0750552088404cc59f012f066c002407580ea024e06287ba80eb0aa440282a90442001403b801f0cea0be4002829700ea1882044c73f000a18cc17483990a92071447440158ae621fc0208015068101f621883c719c901d61a48341030e0c42022c6b5000900fe0b4802f07ee01f201ac6950d25006e09082f2800b001400d834302ee08c41a0401b82aa08c400d40238ada086200ec297035d006e1a08349030e053a00aca030961003e3ad802b0fbd00160f780048017385c70e82bb037a0fbc005400d92ce1d0a004ca6d01620022005c8e913b226da004c357175e1cfc0558a9f037a0fbc33789d90d060b42002c0050012005401582b480130054002800900ba003c0b5802b001a07d400580470fca21fc00d87e118160cdc66e8d9502ba317c702869f0d7a3b3c37889410e3601cc1ed80b701e5006e015821a801700540078005001201740b5802b001a17b42cf801d008e23943f0803902ce0e740e38299003607ec1cb800b0bce1f9c2a281e70ada120200dc6190bda0034007801b1c7607cc0db878a8037167c00587e70a8a15b401f891e80170fd46b981ff0bed001600a800d03ea003c0028775006a107c0058075102a081c07a87f9173e006c43789a1036e090a00dc2a315220cdc19a825302da0594470400b8eea2054103841f1bc202ec3fc801b001621bc4d08473008221040db8e0f02720c22005c81510b60dac0c0800b105d006e10387f90f5a216c0f382d3105e23f447881b700360264049844309c2008c0df827102860a640a24035801e00143ba800d002a3784044400b85561eb415e82bb212a006a002c015001a003c01a809700ea0a6c002800b008a107c07387610b2e26840db815d141618b406b404580ea0014005841f0536378427a80450c761b7c072884a808b002c2cb8de109ea0a6c4cd8a09057606dc06382431039002e20f800b008a1d643b18573010e1d6a022c41f0186002e2eb86450c7e071425684a50c5202cc2a1400580ea0a6c022800501ce1d842d2859702fe1a5c3ae81b7018d00166f0804500ea0a6c0fa84f5016a03641a6800500160d2c400838305be009c3b740b58b2e01d40fa899b14120aec60e81b70a8206f405a815d069a200440d82df061d02d614d81f50d0e3edc06387fd040e0dac108404583923784472841f0c8a1284022854306a204f422e8cdd0c7e184c15e86110bae07142568dcd11ca3fc437686f30d3e1b6405a8093036a110c28984eb067a0cdc128830a808b02ec02287e0812f017404480970b2e392c03a829b0d6e378406bc75d018f0c041244035802a003c0068035018e107c06b80e78eb2036e725812281af167c2eb8dd90c7e2c8447281c50c5618a4256875b0eba02cc5a481fa818f167c04b4035806a030e6f084f4812f371402e40358b3e07d415b8dcb018e2c846ec86050c7e025c25684a50696071431480c308ba02cc3438ae507ea1eb413d85f7006a174c6c781b4803729141f7856a802b003400788470036005402380d681b318ec51940d78fc61aac06d4015801e003402e8dcb03ea007c02e896b002a1f8c725831280371d7c00d805d01ea035c3f1875f0036017406c80da81cb01042b9899681b325ac03a80d9040a0ac45f286610b560c0412240db908e20cc0ce881881b302ec02240d78ebe006c02e88470b3e1d7c472881901ae20d41fa85f70b7607ec3ff40d7817611cc2bd401b908e12ac6e5807500360f2458a883480371f8c4238833142d003600680c50035034e69c80d2818b192461a864a801b006c12a800d001e303406240cd845e193c2cb8bdf02361f8a062c01b01170b5c325400d8036075c356808b001e107c006408f8c92192c18a871481171d7c00d90670ffe022c2cb87e30c9e04ac1cb89031031022e5ef87e2808b05d41c5401b80360114012c0250f490116022801b108e038c14a802b008e1fe2022c01b008a002402e800f008e05ac004805d00561f94062808b0fc232146ca8cdd1d9e317c047408b8056038c1ce808b05aa03941cb80c905e203c408c8151004e00cc1db87e7080a0d8474a8916803b00ac12e401b803a006c3aa8209001e006c3dd8755003a1e7c3d080d7019a1e8a06bc7a70339033607280cd02320bc2066c0bb01ca17c40ba837d184d006e00e801b0eea411c3fc8f811019006e00e8047008a007420f800f018a033400d8758819b003c20f801b0fca033406b87e0819b02ec0728175072e0bc41be811917a9006e0e085d70b3a169448082c30a923654157801b0696174437940c597f21f7c48187fc808b088c007401d8d5a003c0448222801f07b4007801d0646003c062801d902a003c00e80450646003c00e8045018b045c0d68231012102f613180d8808b1bac007401d801e167c00e8117008a024200ec00f003a157a048c0850689019e2618956808b09d411885f9035a04a200ec11f038e28b41c4401186ce2052007c067103e011400e800f0056004401dc5890ff10046022800f0056019c20f801d008e1f943ef80cd0b2e167c2ce8075025e039c3f38377064e1fbc1b58259020207ec4cd87e0801f019c00e803b0eea1d6c09f8759010e00440f0893d1cea0c9c00783910a7500ee022801d0122) (ReplayFast.packedGroup 6 0xafa035c1ed056900f60028079007a003c03b806b0fc61e94419807d12d6020c0c28055034220642d9872880fb00f4002800f00ee01ac3f1817100f301ac002800f00ee00f43f187a50ffe01e40c682070d56104c363407980d6001400780770ffe211c13b831d00f201f440c85b305f60c6480482f080ff26d430a8a5f0a82293203ec03d000a003c03b806b0fc602bc41985a3055630dc62d8e17129e0dcc0de8c4b0c2d01e601e8005001e01dc03587e3015e1ffc18e883302be0154557824b0b6620641558c5b1c2e26d4143810480d701ac042803d00fa01e424886e50e8e1e7a03ec005001e01dc4308079813201ae0498053810a077a020c81504ee021440a864d046e1c5201ec005001e01dc01e89710f4900f6002800f00ee00f4248810910c100f60028d7b01c209dc03f864d0b12034a01cc89503d22042011c297004500c653f873911d21bc423f402f90662e8c53f838d11d220f42bf81d310a9009639d80cb0b8223a2007c041004a062c01c90470bc602ec0c2846f001e001403c81f5083e00bc098806106f6102c086806b033200c201cc161001e00f403c841f020e1f9402080250bc600140f8818b033633d456e8cdd190a165c2d286ef0072122424587e1158e0be418185f107fe0edc029840707ae0d447b08d210fcd01e6012800f00f211bc0ca904706a233fc3f1407980822184007802500fa1f8c00281f1010211ac41a8457107a389c03c81eb12b90206012800f00fa1f8c0c587ea80fb003c0fa80250082210c0c5820080f300cc0028a91152a306c2e481d906b2269c1aa898d09de027a033c3050b9a0252020c099007b003c0128005002e0334423402581d6009401e8067000a062c04280410fea0a7c17b834480eb00142e181f70a89019e04c803d851a00f2020c08506750096007841f038200941bd89a0804b003c012818b038223c403a80a100f2010403e875c8083062c0508085001e01f440e80410146019a03ec30d012101e601286eb00eb36e40074067826e013c45080908083070415f81c10a920d2c5d38c9514ca30741278b6f0511009600781c1004a11ac40f818b008228a44174041903e3e02012c00f03820634012818b010a0b0c051813702620694020804f02a221bc4508abd192900960078085004a010440a40258382028c15f873d05560302007c025001e00140338d7b0f75019e2628d4101a61932024c63512b900f640f8814804b009401e4041898a0d3a01ec0410b1200f2020c005103e04d201ec7f9098a350465a864c806f00142cf86270b86394c0a38bfc804b0264007c025041200dc007879f004a038c01e846b06f601d400287a7083e066c11d82d9134206540c2859d0b4a0abc3d087a30f960d8419c84890be2309a01bc00f006e1e9201ec02f004b003c3aa8037004900e600288e505fe308456e85a502060cda01bc00f0f42124414f8075000a003c3d38e7d0f3e06845828090801f124414d800f08de00dc2b9804104da0e7c1b4835103c615240db8a59042500de007802f830a0b9a007c0ab005e11ac01b87ff00f2003a01bc491005e15cc235840b000a02ac0f8829b00ea00dc01e802b010e1fbc3f2803910fd00f62488075015600bc01b857308d6102c14d8833107a3dec01cc0050c4e0de41ca83510a92150c2cb859d0b4a18242dd80950aa619640cf84ef02fa0b8201bc46b006e392c1b140378ae611ac205800503e20a6c01c802b163200dc018c7e1018600c461040398ae611ac2058005053620cc3f1818b0342206401bc03d05f217c401b80390e0100f60028627012a19742dd84e10a5e01540f2803c806f11ac6fb839509f23d82017c0ab00ea00bc024887f000a07c420f87ff0056011c01b81408093012443f4037800a189c3f287e706d62a442e481010c8100be00280ab00ea1244313802f0a72079c01b806706ea15842dd80950cb20be427082db02a22c64299849f0361019e22b8067076e12dc29e4037892201d4055802f03ce00dc1ba85610bb6015201ec31f018d00de01780050536189c05a853b0e0100be00281f10536189c20f8377007a00dc2c4814100fa00ac419883506d62a54548825b005d01f6002862702821f8c3f287e71cae0dac548802f8b76172408084df0b2e169430583eb070a00bc17180ce806f001422b8067006e113427084f90cb20edc2dd82630a4201f201ec00506ee0a6c31380b5018a02f417c8321063e025432e806d0b76138420880810e1200f40fe849f05d61a02063c22504e503160af8005083e03140618e4b017a0b2c0a680ff02720772062c00503e200ac08740c38fc630c43f040bd8296083205ac00508ae00dc22684e10a5213e432c85bb017a182a055c49106621d1c4304075892222540028017063a1eec44a87471029012622b8048807733a400240158922001403a8619002a227402e87af081221fc250801d00760ddc24380ab112624a4404815f068d02ae5868159089900ee02e84090942106438283eb0a3e057c2c38808802b124400a803b088e1eea01dc491088e00ea00ac0930922001403b8015015602c4002884703e21064057829281570d5c5508597015603e443040ab908e171c4d78a78802b001403b896b0922005405580b186ce2182055c96b09220014423883503e21064057826101560b0a00ac0b101f2)))) (q (q (ReplayFast.packedGroup 6 0x1e3f789170fcd0006000802919c1000e0028627001e004c198801b003e0684016854f000e000c27287f102f5000e002800f001606843d18627066200b431e85a50b2e026c01b8491053e04ec37686f10d861b8c06a84e9000600545b780a5057e06dc0114007800a003c0058627066200b431e85a5013600dc248829f0342097c00e8d2302761bb437888250d861b8c06a84e1000600545b78007014a185c107809d06d203bc22a802701ba16a44ac40038006307410a402d800a189c31f8025801e12b425280050c4e00242ce80d9032e1bb2011c20b0481007e00981491e95006e0098e7d000a003c3cf812d04be1f8461e806719ba006c26f85a5003a250403788a11cc10076007800509ca2cec28d82f902be197a00dc005001e1e7c12f87e119ba019c61e84a5095a0014005800f0012250433d83a900de05a435086c11142197c0bb8f5f019203b436b86fb016e340c1074015800a003c0d0862709be026c2d2818e8027205419888610b3e018447287fc801b05dc0c38231062201b4112801b0489002e1b3875b00160024006880880171d6c00588150e5a0cc4020400d845e060c05d813714d202ec1178494801700743d04009883e00240188013000a01dc419800f002a003467586ab103218cc61e801f035230bc339800b18923aec34883051ca9002e002841f00ee00c4419800f0026002400a86ab103218cc00f81a919d630bc339867f09d2304400580d4803f001420f807700623dea006c013000a107c03b8031108e002411c84191066003c00a81f120ce1f8c0e0804f19f619341c98b1b0256100c214857f0071002e2e489a4801300140078009083e038c005800d005a007c03b87a50b121f8c0578399022217b403f80bf0a8a0a2c01281bd038a206401185b31b3a17142fb8063073617e42888e05005d00b63d388750b121f92012c005001e30f461b81110016107c03b828517e62502011c005001e0e64088800902c6009200fc367001b00142f6841f03a2200400687df0b12002c3d0400d8016002400787a1052e00140578399003e044403f80bf0a8a06dc00687fd0c6630dc61e8c2f0fd1003617a822d17960c54325400b800a004c20f80770016022c423400b801601443f28c031735002e00680510016008c16383c519e5008e3f0830d04550036400855b001700140078009022604446758c37187a00344bc800b037603a420b80a7056620dc1ef839912e9003635d8691005a0a04665400b834625e2004c009000a107c03b800b03e2419c3f1400b86ce002a004c00b000a003c20f807700a2008c41987a503e2171c004883500922064162800c8047002c009802300e21dd2011c00b000a0144007818301f2181c3d387a3022230dc61e8381067e0a7411880fb03aa2cfc3ea400b8e5a00142f6841f03a200140078051007618cc61b8c3d1002044400581b7037a1d6c3d081830cbe0be45df85c10cba008c4f48088801700ec40082c1001e001408886330152002c5fb8b1b04de152201dc051003e00ec02981b70ffa1e8414b822d05ea2f2c18a81190eb6060c32f83190621014e0078bf50732318c5fb80d0807700ec400800b857202a4002800f02220fbc00589d90c5e109201dc0a9007501460e0803b009f0abc05482be8077003c0028b9b02222fdc2a4803986b6049a018c36703de007e40a80138076003a008cadd0009003e007807b0022223c0184011800a003c03b8013003e021400880390d5a0b941b381df0f4201060e08e3b10c100e60088005001e01dc009801f010a0aa44098039061a1ab45088e3b0e2e22fa01ec115046100e60098773105a1ab449f82668063004c4098011002600140078077003e04246bd88be8023001400780770026007c0f680108027003c0098157007200c4007801300ba0214427800503da22740d087ed0b62013c44384df00ea128402088088073003c0098ad30062003c009884f000a208c01c889d034228da01cc05d010a09dc02d4031801e004c3d7805300b900660d087ec8027001400c819b00320014313803d0026003c03b80391066167401881c11fae24041568732806300e4002800f00ee1aac01c8005001e01dc40c87e300321674313803d00260144071883300aa0164250824705222f9429c8baf19d630bc34d803080b3001400c8039001e01dc02880b90b3e08e40c28131175e20d423c840b046501560e18541185e0192028c051000a00e400780770d550146002803d001e00640288b1900b5014601c8005001e01dc00c8819106606843f1842f16ce00e4002800f00ee00f441981f119d60064092815f00b220d402a824b00a208e440c86330b2e16740358c2f07d2150403c8eb511d101e6002863303b231fc61d8735082a316c4ba406b8816159418340598e62029c5324051800a003c03b80391032407400cc039000a003c03b80188073003c01c800500ee02c2027c5af172500e604c8038808302e409b804f0fa900e602080391182064c03c403980a2010401c4051808200f40c6805119860162028c00f000a01040428077118222c44304041810a00f40358cc3031a0144303804080a300f403581c117362fdc042807904ee19341b3859700a232bc6d48e17057e0d6c05180a911d204dc0988489047a04740a9809080f3001401e806b038220bc31982ab1872) (ReplayFast.packedGroup 5 0x16f2001c00f0022001401080010016167c24885a50b3a165c3cf86cf000616ec04a8427139a318406486d6800f0024000805d0086001c00080970015001e000800f000e02b40008009062e352c02e40078002002c00280070027009456e4007800a000400381f1001a37843ef40078002002402e80071a950046000800900ba011c3f1400d8012000402e82090f3d002e0028017108d001e01587fe80070014004800100ba003c36785bb05de39cc27080db000d00060048001109e0d2c001822f13ea150a001c0090002213c1a5885b008e1f940018cff0f4d000e0008009109e000c02387e504be015c40d4003900200061b3808f0016002400780050006227402387f900220704000874d001a044c5ef85490786004c1d3863109ca169c36980d480272f7c713800f000a00542a7821d0b92154c60881db03b2244433e8c1d0ced003600780110016000c004889d008e1fe400281c100021d34009800d074e18c4272842702b63b9c28c86990e46173c2f785448027002444e800f000a152c28c8d2b09c222a448b886f00660d541c3400d801e004400580030012227402387f9000a0704000874d1c4e00542a780130afe073c2a285970b02196c60882f9001a20bc35a830500690056309890080271bc400780050e9a002444e854f01aa250427084e902e622a432d891704a22e9c43740018006002444e80470ff200440058013000a003c0e0854d1c4e002425a87030e0e18bc35385450b02196460884ed0a2600041474013800a003c0018009113a011c3fc801109422cec24682f9008a20bc5f0800d84ae003401e8b1104520912008c01302de000e005800f000a0cc40048627000600443d780150006002451b40118012000c009800504be208c2c4801880070014313800b001e0cc40018011002b070471388f1003618f404d854f0e9a00542d2817b128209e412783fa80370704012854480230044023800b001e0014198801b02261fd414f8627001212942568cdd0ce21a3400e8ac71dce007c0268023016600cc1d5894112da00fa011c00f095a12941d486c5000a189c2a481b7037623a410f85430b2e09044b482290fc20acc034401f801e00a413c83ab01bd00760078513000a003c27684e9001219ec33883a90d521b743608001003a00cc532840f01e10076002800f09d21fbc27080091a061f9c1af8555107215240ed81f91b8d006e002800f0c4e006c590863d0136153c2d2801d0cb23b9c3f88b0a803b001400784e109d2139400386ed00660b74371804b00bd006e66e800f095a129400286270dda1b8c00d8a431f95006e002800f09c213a428883710ab2)) (q (ReplayFast.packedGroup 2 0x40058011001a0044000800900ba001c000800b0006004400286270042395c56e800f000a05ac2d2859d094a1bb46058ffd135a1a9c03985bf1da5000e00880010016000c006c005001e33d46538ffd1359000e0088001001201740018007801a03d427a40038002002c2cf8491000e002402e8003039a) (q (ReplayFast.packedGroup 1 0x2ec400890f203d001e0028001000620cc1a5800900ba008401587e5011a327a001c009000201740218001001600140cd80010016000c00980048007) (ReplayFast.packedGroup 0 0x4800f000a000402e8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h92 h94 h113 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4036 u27 27),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2048,Z2892⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,Z2271,Z3328⟩,⟨(R Z593 u92 92),Z1562,Z2418,Z3703⟩,⟨Z795,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 Z2703 37),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4055,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1047 u5 5) u22 22),Z2122,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z410 u137 137),Z4140,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1224,Z2329,Z3417⟩,⟨Z680,Z1591,Z2463,Z3824⟩,⟨(R u1 Z817 1),(R u37 Z1875 37),(R u50 Z2765 50),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,(R Z1124 u94 94),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4163,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2365,Z3505⟩,⟨(R u7 Z720 7),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u50 Z2560 50),Z3920⟩,⟨(R u50 Z879 50),(R u37 Z1910 37),Z2810,(R (R Z4000 u22 22) u27 27)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2255,Z3257⟩,⟨(R Z541 u73 73),(R (R Z1469 u30 30) u157 157),Z2382,Z3644⟩,⟨Z764,Z1749,(R Z2645 u123 123),Z3946⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z2847,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4041 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z2053,Z2908⟩,⟨⟨(R u71 Z367 71),Z4127,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1206 u22 22),Z2276,Z3357⟩,⟨(R Z597 u92 92),(R Z1574 u27 27),Z2430,Z3746⟩,⟨Z799,Z1848,(R (R Z2722 u49 49) u181 181),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1054,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨⟨Z450,Z4145,Z450,Z450⟩,Z1228,Z2340,Z3427⟩,⟨Z691,Z1597,Z2470,Z3868⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 (R Z1888 u5 5) 37),Z2781,Z3987⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4078,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1128 u94 94),Z2203,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z493,Z4167,Z493,Z493⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2369,Z3545⟩,⟨(R u71 Z733 71),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3930⟩,⟨Z892,(R u101 Z1933 101),Z2817,(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4109,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),Z2259,(R (R Z3261 u125 125) u128 128)⟩,⟨Z551,(R Z1473 u157 157),Z2388,Z3661⟩,⟨Z776,Z1765,Z2681,Z3951⟩,⟨Z954,(R u101 (R u71 Z2000 71) 101),Z2856,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4046 u27 27),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1018 u92 92),Z2057,(R u57 Z2924 57)⟩,⟨⟨Z386,Z4131,Z386,Z386⟩,Z1213,(R u37 Z2285 37),Z3384⟩,⟨(R (R Z620 u5 5) u14 14),Z1582,Z2437,Z3756⟩,⟨Z803,Z1854,(R u113 (R u101 Z2738 101) 113),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,(R Z1075 u69 69),(R (R Z2164 u105 105) u122 122),(R u57 Z3117 57)⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,(R u57 Z1253 57),(R Z2351 u14 14),Z3449⟩,⟨(R Z701 u94 94),Z1606,(R Z2484 u128 128),(R Z3902 u22 22)⟩,⟨(R u65 Z849 65),(R u101 Z1895 101),Z2794,Z3991⟩⟩,⟨⟨⟨Z288,Z4087,Z288,Z288⟩,(R u7 Z1137 7),(R (R Z2219 u105 105) u123 123),Z3211⟩,⟨Z506,(R (R Z1388 u89 89) u92 92),Z2373,Z3551⟩,⟨(R u71 Z742 71),Z1712,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3938⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 Z1938 101),Z2830,(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4113,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1175 71),Z2263,Z3318⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2401,Z3668⟩,⟨(R Z780 u14 14),(R Z1791 u3 3),Z2691,Z3956⟩,⟨Z966,Z2025,Z2863,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4050,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1022 u92 92),(R u57 Z2076 57),Z3052⟩,⟨⟨(R u1 Z396 1),Z4136,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1220,(R u101 Z2304 101),Z3390⟩,⟨Z635,Z1586,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩,⟨Z808,Z1867,(R u50 Z2754 50),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4069,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1114,(R (R Z2168 u105 105) u122 122),Z3158⟩,⟨⟨Z478,Z4159,Z478,Z478⟩,Z1296,Z2358,Z3475⟩,⟨(R u7 Z707 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 (R u113 Z2525 113) 121),Z3910⟩,⟨Z866,Z1905,(R Z2802 u114 114),Z3996⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4097,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1146 7),Z2251,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z526,(R (R Z1392 u92 92) u123 123),Z2377,Z3612⟩,⟨(R u71 Z749 71),(R u50 Z1728 50),(R (R (R Z2620 u49 49) u59 59) u179 179),Z3942⟩,⟨Z921,Z1958,Z2837,(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4117,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,Z2267,Z3323⟩,⟨Z577,Z1553,Z2409,Z3691⟩,⟨Z788,(R Z1817 u97 97),(R Z2695 u114 114),(R Z3960 u14 14)⟩,⟨Z973,Z2031,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u27 27),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2049,Z2904⟩,⟨⟨(R u71 Z363 71),Z4124,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1202,Z2273,Z3351⟩,⟨Z594,Z1563,Z2420,Z3742⟩,⟨Z796,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 Z2710 37),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4056,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,Z2124,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z440,Z4142,Z440,Z440⟩,Z1225,Z2330,Z3420⟩,⟨Z682,Z1592,Z2465,Z3825⟩,⟨(R u1 Z819 1),(R u37 Z1876 37),Z2767,Z3983⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4075,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1125,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4164,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2366,Z3506⟩,⟨(R u7 Z722 7),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3922⟩,⟨(R u50 Z880 50),(R u37 Z1911 37),Z2811,(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4105,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2256,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z546,(R (R Z1470 u30 30) u157 157),Z2383,Z3645⟩,⟨Z765,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2678,Z3948⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z2850,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4042 u27 27),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1009,Z2054,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z368 71),Z4128,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u37 Z2278 37),Z3359⟩,⟨(R Z598 u92 92),(R Z1579 u27 27),Z2432,Z3752⟩,⟨Z800,Z1851,(R u101 Z2729 101),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1056,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z454,Z4146,Z454,Z454⟩,(R u57 Z1242 57),Z2341,Z3430⟩,⟨Z696,Z1598,Z2479,Z3896⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),Z2783,Z3988⟩⟩,⟨⟨⟨Z247,Z4079,Z247,Z247⟩,Z1129,Z2214,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z494,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2370,Z3547⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3932⟩,⟨Z895,(R u101 Z1934 101),Z2821,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4110,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),Z2260,(R (R Z3262 u123 123) u128 128)⟩,⟨Z557,Z1487,Z2389,Z3663⟩,⟨Z777,Z1773,Z2682,Z3952⟩,⟨Z958,Z2011,Z2858,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4047 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z389 1),Z4132,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1215,(R u37 Z2290 37),Z3385⟩,⟨(R (R Z621 u5 5) u14 14),Z1583,Z2439,Z3757⟩,⟨Z804,Z1858,(R u101 Z2742 101),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,Z1105,(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨⟨(R Z461 u14 14),Z4151,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u57 Z1254 57),(R Z2353 u14 14),Z3469⟩,⟨(R Z702 u94 94),Z1614,(R Z2485 u128 128),Z3904⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1896 101),Z2795,Z3992⟩⟩,⟨⟨⟨Z293,Z4089,Z293,Z293⟩,(R u7 Z1139 7),(R (R Z2220 u105 105) u123 123),Z3225⟩,⟨(R (R Z514 u3 3) u27 27),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2374,Z3555⟩,⟨(R u71 Z745 71),Z1723,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),(R Z3939 u14 14)⟩,⟨(R (R Z915 u66 66) u114 114),(R u101 Z1939 101),Z2832,(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1177,Z2264,Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1497 u94 94) u125 125),Z2404,Z3670⟩,⟨(R Z782 u14 14),Z1799,Z2692,Z3957⟩,⟨Z969,Z2026,Z2869,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4051,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1023,(R u57 Z2080 57),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z401 1),Z4137,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1221,(R u101 Z2311 101),Z3412⟩,⟨(R (R Z647 u69 69) u73 73),Z1588,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨Z810,Z1868,Z2755,(R Z3979 u14 14)⟩⟩,⟨⟨⟨Z184,Z4070,Z184,Z184⟩,Z1115,Z2170,Z3166⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2359,Z3500⟩,⟨(R u7 Z710 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 (R u113 Z2529 113) 121),Z3913⟩,⟨(R u50 Z868 50),(R u37 Z1906 37),Z2806,Z3997⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4099,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1148 7),Z2252,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z529,(R (R Z1393 u89 89) u123 123),Z2378,Z3613⟩,⟨(R u71 Z751 71),(R u50 Z1729 50),(R u113 Z2624 113),(R Z3943 u27 27)⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z2839,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4118,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1191,Z2268,Z3324⟩,⟨Z579,Z1555,Z2411,Z3694⟩,⟨Z790,Z1818,(R Z2696 u114 114),(R (R Z3961 u14 14) u22 22)⟩,⟨Z976,Z2033,(R (R Z2882 u52 52) u184 184),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4039 u27 27),(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2050,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4125,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1203 u22 22),Z2274,Z3352⟩,⟨(R Z595 u92 92),Z1568,Z2424,Z3743⟩,⟨Z797,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 Z2714 37),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4057,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2126,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z443,Z4143,Z443,Z443⟩,Z1226,Z2332,Z3424⟩,⟨Z685,Z1594,Z2466,Z3854⟩,⟨(R u1 Z823 1),(R u37 Z1883 37),(R u50 Z2770 50),Z3984⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4076,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1126 u94 94),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4165,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2367,Z3524⟩,⟨(R u7 Z723 7),(R (R Z1656 u94 94) u128 128),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3924⟩,⟨(R u50 Z884 50),(R u37 Z1913 37),Z2813,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4106,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),Z2257,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z547,(R (R Z1471 u30 30) u157 157),Z2385,Z3647⟩,⟨Z768,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2679,Z3949⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z2853,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4043 u27 27),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1012,Z2055,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z369 71),Z4129,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,(R u37 Z2281 37),Z3372⟩,⟨Z599,Z1580,Z2434,Z3753⟩,⟨Z801,Z1852,(R u113 (R u101 Z2732 101) 113),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,Z1058,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨⟨Z455,Z4148,Z455,Z455⟩,(R u57 Z1244 57),Z2343,Z3443⟩,⟨(R Z699 u94 94),Z1600,(R Z2482 u128 128),(R Z3898 u14 14)⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),Z2788,Z3989⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4082,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u7 Z1132 7),(R (R Z2217 u105 105) u123 123),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨Z497,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2371,Z3548⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3934⟩,⟨Z901,(R u101 Z1936 101),Z2824,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4111,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2261,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1494 u89 89) u94 94),Z2392,Z3665⟩,⟨Z778,(R Z1787 u3 3),Z2683,Z3953⟩,⟨Z961,Z2022,Z2859,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4048 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1020 u92 92),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z392 1),Z4133,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1217,(R u37 Z2291 37),Z3386⟩,⟨Z628,Z1584,Z2444,Z3811⟩,⟨Z806,Z1865,(R u113 (R u101 Z2745 101) 113),(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4067,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1108,(R (R Z2166 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨(R Z462 u14 14),Z4152,(R Z462 u14 14),(R Z462 u14 14)⟩,(R Z1256 u27 27),(R Z2354 u14 14),Z3471⟩,⟨(R Z703 u94 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2486 u128 128),(R Z3906 u27 27)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1901 101),Z2799,Z3994⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4093,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1143 7),(R (R Z2222 u105 105) u123 123),Z3227⟩,⟨(R (R Z519 u3 3) u27 27),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2375,Z3609⟩,⟨(R u71 Z746 71),(R u50 Z1724 50),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3940⟩,⟨Z917,(R u101 Z1940 101),Z2834,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2265,Z3321⟩,⟨Z574,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2406,Z3689⟩,⟨Z785,(R Z1813 u97 97),Z2693,Z3958⟩,⟨Z970,Z2028,Z2875,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4053,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1034,Z2086,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z402 1),Z4138,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1222,(R u101 Z2317 101),Z3413⟩,⟨(R (R Z651 u69 69) u73 73),Z1589,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821⟩,⟨Z811,Z1869,(R u50 Z2758 50),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,Z1118,Z2183,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z482,Z4161,Z482,Z482⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2361,Z3501⟩,⟨(R u7 Z713 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 (R u113 Z2532 113) 121),Z3916⟩,⟨(R u50 Z873 50),(R u37 Z1907 37),Z2807,Z3998⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4101,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1149 7),Z2253,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z538,Z1447,Z2380,Z3632⟩,⟨Z754,(R u50 Z1732 50),Z2627,Z3944⟩,⟨(R (R Z938 u3 3) u27 27),(R u37 (R u7 Z1971 7) 37),Z2841,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4119,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1199,Z2269,Z3325⟩,⟨Z581,Z1556,Z2414,Z3696⟩,⟨Z791,Z1822,(R Z2697 u114 114),(R Z3962 u14 14)⟩,⟨Z982,Z2034,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4034 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4040 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z2051,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4126,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u22 22),Z2275,Z3353⟩,⟨(R Z596 u92 92),Z1569,Z2427,Z3745⟩,⟨Z798,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2716 37),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z141,Z4058,Z141,Z141⟩,Z1053,Z2135,(R u57 Z3106 57)⟩,⟨⟨Z444,Z4144,Z444,Z444⟩,Z1227,Z2335,Z3425⟩,⟨Z687,Z1595,Z2468,Z3866⟩,⟨(R u1 Z825 1),(R u37 Z1885 37),(R Z2777 u22 22),Z3985⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4077,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1127 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4166,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2368,Z3525⟩,⟨(R u7 Z725 7),(R (R Z1657 u92 92) u128 128),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3926⟩,⟨Z891,(R u101 Z1932 101),Z2815,(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2258,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z548,(R (R Z1472 u30 30) u157 157),Z2386,Z3651⟩,⟨Z775,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2680,Z3950⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),Z2855,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4045 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1017 u92 92),Z2056,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4130,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1212,(R u37 Z2284 37),Z3382⟩,⟨Z618,Z1581,Z2435,Z3754⟩,⟨Z802,Z1853,(R u101 Z2736 101),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,(R Z1072 u69 69),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨Z456,Z4149,Z456,Z456⟩,(R u57 Z1245 57),Z2346,Z3445⟩,⟨Z700,Z1603,Z2483,Z3900⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1892 101),Z2793,Z3990⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,(R u7 Z1135 7),(R Z2218 u105 105),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z500,Z1384,Z2372,Z3550⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),Z2594,Z3936⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1937 101),Z2829,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z334,Z4112,Z334,Z334⟩,(R u71 Z1174 71),Z2262,Z3317⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2394,Z3666⟩,⟨(R Z779 u14 14),(R Z1788 u3 3),Z2690,Z3955⟩,⟨Z964,Z2023,Z2862,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4049 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1021 u92 92),(R u57 Z2074 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z395 1),Z4135,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1219,(R Z2299 u173 173),Z3388⟩,⟨Z629,Z1585,Z2450,Z3813⟩,⟨Z807,Z1866,Z2753,(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4068,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1112,(R (R Z2167 u105 105) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R Z465 u14 14),Z4158,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1288,Z2356,Z3472⟩,⟨(R Z704 u94 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2487 u128 128),Z3908⟩,⟨Z864,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2800 u114 114),Z3995⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4095,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),Z2250,Z3231⟩,⟨Z525,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2376,Z3610⟩,⟨(R u71 Z748 71),(R u50 Z1726 50),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3941 u22 22)⟩,⟨Z918,Z1957,Z2836,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4116,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1187,Z2266,Z3322⟩,⟨Z576,(R (R Z1499 u89 89) u125 125),Z2408,Z3690⟩,⟨Z787,(R Z1814 u97 97),(R Z2694 u114 114),Z3959⟩,⟨Z971,Z2029,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1046 u5 5) u22 22),Z2117,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z405 1),Z4139,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1223,(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨Z679,Z1590,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u1 Z814 1),Z1870,(R u50 Z2764 50),Z3981⟩⟩,⟨⟨⟨Z186,Z4072,Z186,Z186⟩,(R Z1123 u94 94),Z2188,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z485,Z4162,Z485,Z485⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2362,Z3503⟩,⟨(R u7 Z714 7),(R (R Z1653 u92 92) u94 94),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3919⟩,⟨Z878,(R u37 Z1908 37),Z2808,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4103,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u71 Z1158 71),Z2254,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z540 u73 73),(R (R Z1468 u30 30) u157 157),Z2381,Z3635⟩,⟨Z758,Z1734,(R u113 Z2632 113),Z3945⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 (R u7 Z1973 7) 37),Z2843,(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4122,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1200,Z2270,Z3327⟩,⟨Z583,Z1557,Z2415,Z3701⟩,⟨Z794,Z1831,Z2700,(R (R Z3963 u14 14) u27 27)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2035,(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4035 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
