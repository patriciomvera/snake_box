import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2484983 : Store4 := (node (node (node (node (node (lf 286727) (lf 4362477585) (lf 8255152219) (lf 3326241)) (node (lf 14027202705) (lf 532525) (lf 15101206689) (lf 15033171975)) (node (lf 6241361941) (lf 126457663258823) (lf 8255283307) (lf 13893058618)) (node (lf 1368103) (lf 5839151123) (lf 17114783927) (lf 136354877866086))) (node (node (lf 188423) (lf 12483739827) (lf 12839352759550854397980) (lf 3326271)) (node (lf 117108525703317) (lf 69823216705567) (lf 486445941139456036) (lf 136349643374616)) (node (lf 6375858207) (lf 8560262138234951729288) (lf 15906726061) (lf 15435874368)) (node (lf 1044931881714614408) (lf 121510599237829) (lf 1941725) (lf 1044931881714614408))) (node (node (lf 13490069641) (lf 105015642742935) (lf 1826911) (lf 3211601)) (node (lf 100615985504407) (lf 4362592289) (lf 495453140528185382) (lf 139648446742556)) (node (lf 35736342732825) (lf 14027432133) (lf 140203773485231) (lf 139651399532616)) (node (lf 97318390292645) (lf 9076798002144061571270) (lf 2089185) (lf 97318390292645))) (node (node (lf 1433759) (lf 1531963) (lf 8265145767599913156766) (lf 3342703)) (node (lf 7969714099905612644488) (lf 11953940565911115702338) (lf 7047258185) (lf 12214337590)) (node (lf 123705863938193) (lf 1958095) (lf 811059) (lf 125358553464916)) (node (lf 7449468967) (lf 123709622493385) (lf 3326217) (lf 7449468967)))) (node (node (node (lf 1155209) (lf 97318457409680) (lf 14967070931) (lf 3260711)) (node (lf 1220629) (lf 1564735) (lf 7181475939) (lf 100065759117336)) (node (lf 121506840682645) (lf 40136939708425) (lf 16040960235) (lf 125356808634426)) (node (lf 10846928735012479320070) (lf 14698602707) (lf 2039929) (lf 10846928735012479320070))) (node (node (lf 40133852274697) (lf 466981) (lf 121510733455517) (lf 3227973)) (node (lf 17044108140563) (lf 96114251522628260181950494) (lf 130307766132933) (lf 102265050841116)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 1067481769849749676) (lf 14227767363)) (node (lf 1400875) (lf 990909030104334484) (lf 69827243532351) (lf 1400875))) (node (node (lf 11611021453) (lf 1107986125593821334) (lf 53332690001951) (lf 3195229)) (node (lf 100066162573463) (lf 292768064398032928) (lf 8781695141208057757862) (lf 11543273516)) (node (lf 35736342700049) (lf 15906480325) (lf 7449976913) (lf 14362992726)) (node (lf 130303739125901) (lf 9076798002144061472918) (lf 3187075) (lf 130303739125901))) (node (node (lf 3288473609) (lf 105015911276715) (lf 53332690051153) (lf 3244411)) (node (lf 972865490711117960) (lf 14295834821) (lf 128108608659657) (lf 13893025846)) (node (lf 2617548835) (lf 53331750363153) (lf 2023635) (lf 123159664394326)) (node (lf 16040468655) (lf 119311307448473) (lf 3244303) (lf 16040468655)))) (node (node (node (lf 1220749) (lf 417827) (lf 53332555817045) (lf 3244331)) (node (lf 46731190509587) (lf 35738356211743) (lf 15504023779) (lf 109961363914776)) (node (lf 990878240020267148) (lf 119310502125765) (lf 15772442795) (lf 548928)) (node (lf 15503646887) (lf 46734814781461) (lf 16712016089) (lf 15503646887))) (node (node (lf 10268844169) (lf 1499191) (lf 15101305037) (lf 3342663)) (node (lf 47830836387863) (lf 140200551866543) (lf 1044961022799544484) (lf 10469629980)) (node (lf 14966579351) (lf 128657491869900) (lf 7449960495) (lf 13422420040)) (node (lf 129205167038635) (lf 51682885648454) (lf 69827176415294) (lf 129205167038635))) (node (node (lf 13758734477) (lf 3825655833) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 18143619751945) (lf 811075) (lf 1908841) (lf 116559775957036)) (node (lf 87045020344130017658339344) (lf 1695823) (lf 60480388137008) (lf 15302516836)) (node (lf 1062944631225090188) (lf 136903762043093) (lf 3260675) (lf 1062944631225090188))) (node (node (lf 5436219409) (lf 104466155454634) (lf 53332622934096) (lf 10469212167)) (node (lf 120409073885339) (lf 15369674949) (lf 15638257865) (lf 125356540198966)) (node (lf 3020202019) (lf 123709085556937) (lf 1728691) (lf 139652339056726)) (node (lf 12819226791) (lf 136904298930329) (lf 3178773) (lf 12819226791)))) (node (node (node (lf 1613973) (lf 3691405331) (lf 53332555767837) (lf 3244349)) (node (lf 5704458261) (lf 34638576148527) (lf 1876069) (lf 117657945423896)) (node (lf 4228128799) (lf 128107668906181) (lf 7315742765) (lf 14227767360)) (node (lf 11879637129) (lf 46734747664404) (lf 8523833403) (lf 11879637129))) (node (node (lf 13490135177) (lf 252231819058266134) (lf 121510330736797) (lf 3260747)) (node (lf 47832447049751) (lf 1144019321196232862) (lf 61029808136231) (lf 123155772080156)) (node (lf 35736342749209) (lf 7315529805) (lf 69826438324327) (lf 123158724870216)) (node (lf 1417261) (lf 122610110881991) (lf 17114718431) (lf 1417261))) (node (node (lf 385055) (lf 4362543129) (lf 140202699612375) (lf 3342687)) (node (lf 252219172996677640) (lf 55531042054213) (lf 8121032807) (lf 126455380754476)) (node (lf 123705863954589) (lf 909391) (lf 1007715) (lf 17046683727)) (node (lf 4228259887) (lf 123709622509721) (lf 3350935) (lf 4228259887))) (node (node (lf 11879456905) (lf 855786745484361882) (lf 15101321433) (lf 524295)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 16712016073) (lf 12482773050)) (node (lf 1417381) (lf 5839167571) (lf 16712130775) (lf 139653010145376)) (node (lf 3288719405) (lf 9150593986187843141784) (lf 3326231) (lf 3288719405))))) (node (node (node (node (lf 286739) (lf 11215908654132681342992) (lf 8255168603) (lf 3178789)) (node (lf 7674638256168252833928) (lf 532509) (lf 8302034753247350751392) (lf 17046683655)) (node (lf 88521223397525) (lf 126458200178887) (lf 7449960547) (lf 116560715481146)) (node (lf 30239724199971) (lf 102157552558725185994768402) (lf 16577781975) (lf 139653412798566))) (node (node (lf 319495) (lf 3825623061) (lf 123709890978005) (lf 3350935)) (node (lf 14295441557) (lf 69823216672815) (lf 468429893160960036) (lf 139648178307096)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 15906676941) (lf 16643981376)) (node (lf 127554490237064) (lf 990910679573217476) (lf 1933532) (lf 127554490237064))) (node (node (lf 13490135177) (lf 855784546461073558) (lf 53332690034775) (lf 3244369)) (node (lf 118208171548823) (lf 35738356228145) (lf 131407143526567) (lf 100067101294636)) (node (lf 53328528777241) (lf 14832771277) (lf 140203773452463) (lf 14227767375)) (node (lf 97318390292621) (lf 8191327264458147414166) (lf 2040033) (lf 97318390292621))) (node (node (lf 113261375897744) (lf 4228341803) (lf 9371954918371161129118) (lf 3252619)) (node (lf 972865490711134356) (lf 117111747322053) (lf 66527500738633) (lf 12214362166)) (node (lf 123705863905425) (lf 1712209) (lf 679987) (lf 126458065109076)) (node (lf 7449600047) (lf 136904298930389) (lf 3326221) (lf 7449600047)))) (node (node (node (lf 1220745) (lf 1466419) (lf 14967070875) (lf 3309863)) (node (lf 15944596496403) (lf 35738356244535) (lf 6778806307) (lf 102264782405656)) (node (lf 720662262378037388) (lf 468418346611163204) (lf 15906726115) (lf 126456320278586)) (node (lf 10847144907794593103878) (lf 1744981) (lf 16712130793) (lf 10847144907794593103878))) (node (node (lf 1188963496839159814) (lf 466965) (lf 14832853149) (lf 3211591)) (node (lf 30238247673875) (lf 105015911309487) (lf 1062977070778040516) (lf 10469507100)) (node (lf 12819095707) (lf 1794253) (lf 1957999) (lf 14362001475)) (node (lf 10994520702001000833058) (lf 990910679573102740) (lf 69826438225983) (lf 10994520702001000833058))) (node (node (lf 95118293082253) (lf 1107989974220062870) (lf 69825498701855) (lf 3244381)) (node (lf 117658348617879) (lf 565315) (lf 9076843046387410583718) (lf 109962706092076)) (node (lf 53328528744465) (lf 15906611405) (lf 7449976881) (lf 15033172047)) (node (lf 792728653582860428) (lf 9076798001593970114710) (lf 3195139) (lf 792728653582860428))) (node (node (lf 5435957257) (lf 105015911276699) (lf 53332690051105) (lf 3277179)) (node (lf 10404369013426501156891) (lf 15369576645) (lf 15638257893) (lf 116560447045686)) (node (lf 6644097059) (lf 5436416017) (lf 2023603) (lf 125358687682646)) (node (lf 11745452199) (lf 136903762026649) (lf 3260687) (lf 11745452199)))) (node (node (node (lf 1351821) (lf 417811) (lf 53332555816989) (lf 3178801)) (node (lf 5704425491) (lf 69823350956087) (lf 15772459235) (lf 10201194520)) (node (lf 990879889489035404) (lf 128107668906183) (lf 1071986469458690218) (lf 13422362688)) (node (lf 126456052433063) (lf 51132995510293) (lf 136905708339416) (lf 126456052433063))) (node (node (lf 1187977) (lf 34638307581975) (lf 123709890863261) (lf 3162443)) (node (lf 47832447000599) (lf 140200551866527) (lf 1062975421309026468) (lf 13892812828)) (node (lf 14966841503) (lf 1679437) (lf 8523735143) (lf 13893173320)) (node (lf 129205167055019) (lf 51682885648406) (lf 69826371108926) (lf 129205167055019))) (node (node (lf 112711552966797) (lf 8120639543) (lf 105785658228184424664121374) (lf 3244383)) (node (lf 252219172996694036) (lf 1613893) (lf 7047274597) (lf 117659287601196)) (node (lf 87046200935750735069642768) (lf 663631) (lf 60480387940400) (lf 15436734566)) (node (lf 1062946280693858444) (lf 119311441764505) (lf 3285391) (lf 1062946280693858444))) (node (node (lf 2951695242168969035784) (lf 104466155454618) (lf 53332622934048) (lf 11543085063)) (node (lf 120409073901723) (lf 1026937276964864197) (lf 136904835899593) (lf 126456051843126)) (node (lf 6778298403) (lf 123709085524113) (lf 135255098540210) (lf 125359358771296)) (node (lf 16040452263) (lf 136903761928345) (lf 3211543) (lf 16040452263)))) (node (node (node (lf 1613989) (lf 3959840803) (lf 53332555702301) (lf 3277117)) (node (lf 5704491029) (lf 34638576148511) (lf 55531981545509) (lf 123155503644696)) (node (lf 6375612447) (lf 8560262142083443769540) (lf 7315693645) (lf 14362001472)) (node (lf 15637717129) (lf 414377900465750036) (lf 8255266875) (lf 15637717129))) (node (node (lf 1646729) (lf 279253966913847318) (lf 14832803997) (lf 3293515)) (node (lf 84022336846697872777953286) (lf 1144019320927797406) (lf 495453140528414790) (lf 125354795368476)) (node (lf 53328528793625) (lf 6241755205) (lf 69826438291503) (lf 125357748158536)) (node (lf 3288703013) (lf 122610110881943) (lf 17114718399) (lf 3288703013))) (node (node (lf 9961593105864873607174) (lf 8120705081) (lf 122610245099679) (lf 3211631)) (node (lf 119307817394327) (lf 55531042086981) (lf 7047274569) (lf 136350985551916)) (node (lf 123705863954585) (lf 1712335) (lf 1007699) (lf 17047347326)) (node (lf 7449485359) (lf 136903762043081) (lf 3178761) (lf 7449485359))) (node (node (lf 14026940553) (lf 532539) (lf 15101305049) (lf 1695751)) (node (lf 6241361947) (lf 98531217785703672605851654) (lf 1117020816129425608) (lf 12482797626)) (node (lf 15369347237) (lf 6107603027) (lf 16712130743) (lf 126459138850916)) (node (lf 4362477615) (lf 9150593986187708924056) (lf 3195163) (lf 4362477615))))) (node (node (node (node (lf 548899) (lf 11879702701) (lf 14967087323) (lf 3211559)) (node (lf 1543675923) (lf 368669) (lf 1859683) (lf 85772107743256)) (node (lf 88521223397517) (lf 1646665) (lf 8255299691) (lf 117660227125306)) (node (lf 56628540137507) (lf 14430150867) (lf 16577781943) (lf 139654620758136))) (node (node (lf 581639) (lf 417829) (lf 15101305051) (lf 3178821)) (node (lf 14295474325) (lf 69823216672799) (lf 486445941139210276) (lf 94568469331996)) (node (lf 12819112095) (lf 876621) (lf 15906676909) (lf 17046683712)) (node (lf 127555161342088) (lf 990910679573217428) (lf 2089087) (lf 127555161342088))) (node (node (lf 1207006484530167821) (lf 1107989974220161190) (lf 69825498701915) (lf 3277139)) (node (lf 118209782161559) (lf 4362543153) (lf 9076870068535266394310) (lf 102266124582956)) (node (lf 53328528777233) (lf 15906513101) (lf 1076488969238724782) (lf 14228774996)) (node (lf 130304007577771) (lf 9076798002144061571222) (lf 17047683296) (lf 130304007577771))) (node (node (lf 1187857) (lf 8254906427) (lf 9371954918370892693662) (lf 3187075)) (node (lf 972861642219094152) (lf 13758963909) (lf 8121032777) (lf 109963377180726)) (node (lf 1008894837821505680) (lf 6510223437) (lf 67076786634802) (lf 136353669906516)) (node (lf 11879702695) (lf 123709622493337) (lf 3162383) (lf 11879702695)))) (node (node (node (lf 1351817) (lf 450611) (lf 999920078253867162) (lf 3326247)) (node (lf 1677893651) (lf 69823350956091) (lf 7181492323) (lf 10201071640)) (node (lf 990879889489084564) (lf 468418346611163144) (lf 15906726059) (lf 136351925076026)) (node (lf 12282355879) (lf 51132995625029) (lf 16712130777) (lf 12282355879))) (node (node (lf 1188989885118226438) (lf 303125) (lf 15101305045) (lf 3227975)) (node (lf 47830433718291) (lf 105015911309471) (lf 1062977070778040484) (lf 10469531676)) (node (lf 14966579355) (lf 1925325) (lf 7449960551) (lf 15033172035)) (node (lf 10994736881380318609451) (lf 1761367) (lf 69827176546398) (lf 10994736881380318609451))) (node (node (lf 11611119757) (lf 9076653868811560468630) (lf 69825364451415) (lf 3277149)) (node (lf 117659959279767) (lf 581699) (lf 9076870068535266164902) (lf 11543371820)) (node (lf 53330676293657) (lf 15906480269) (lf 7449747505) (lf 15034081376)) (node (lf 1062946280693907620) (lf 123709622509781) (lf 3227907) (lf 1062946280693907620))) (node (node (lf 3288604689) (lf 105015911211163) (lf 53332689952801) (lf 3309947)) (node (lf 102815008792731) (lf 125908377247941) (lf 136904835915977) (lf 117659958689846)) (node (lf 3615787041520735256611) (lf 6510223377) (lf 1859795) (lf 126458199326806)) (node (lf 12819226795) (lf 136904298930377) (lf 3293455) (lf 12819226795)))) (node (node (node (lf 1613965) (lf 3959873587) (lf 51133398294557) (lf 3326257)) (node (lf 1946361877) (lf 69823350956079) (lf 15772475619) (lf 13892780056)) (node (lf 1302559) (lf 119310502125705) (lf 1941613) (lf 647232)) (node (lf 11879637157) (lf 50583239802948) (lf 8523833451) (lf 11879637157))) (node (node (lf 13490069641) (lf 279253966913945638) (lf 15101304989) (lf 3195211)) (node (lf 30238650327059) (lf 140200551833775) (lf 1062977070777794724) (lf 116558702215196)) (node (lf 1318945) (lf 5436448837) (lf 7449927727) (lf 116561655005256)) (node (lf 128654538801323) (lf 47834259308566) (lf 17114783967) (lf 128654538801323))) (node (node (lf 385041) (lf 66524816023607) (lf 105785658223678075989245982) (lf 3277151)) (node (lf 252215324504653832) (lf 46734412161093) (lf 66527500755045) (lf 123156845821996)) (node (lf 87046201075363972919820304) (lf 647239) (lf 60480119504944) (lf 16643981391)) (node (lf 1433647) (lf 123709622509769) (lf 3293443) (lf 1433647))) (node (node (lf 10805715085) (lf 104466155389082) (lf 53332622835744) (lf 12214255623)) (node (lf 119857371906203) (lf 1630279) (lf 16712016101) (lf 136351656640566)) (node (lf 6778363941) (lf 1008921229322190992) (lf 17114800375) (lf 126458870415456)) (node (lf 16040583343) (lf 9150593986187843240136) (lf 3227927) (lf 16040583343)))) (node (node (node (lf 882795696851353736) (lf 3959840787) (lf 51132995575837) (lf 3326269)) (node (lf 10182981046451145187346) (lf 69823216705591) (lf 59930162274341) (lf 125354526933016)) (node (lf 4228112407) (lf 7969930299079227113608) (lf 7315693613) (lf 15033172032)) (node (lf 96768164659336) (lf 50583239688212) (lf 8255135803) (lf 96768164659336))) (node (node (lf 10268844169) (lf 105015642841255) (lf 14832738461) (lf 3342667)) (node (lf 84023517438318590189256710) (lf 4362592313) (lf 495453140528414758) (lf 126454307012636)) (node (lf 53330676293663) (lf 7315497029) (lf 110621361574202983892762670) (lf 126457259802696)) (node (lf 7315267629) (lf 119311441649815) (lf 1148553160883421374) (lf 7315267629))) (node (node (lf 1302673) (lf 8120639513) (lf 140202699612319) (lf 3285391)) (node (lf 119307280507017) (lf 11953868503918762827842) (lf 66527500755017) (lf 139649520484396)) (node (lf 88521223381137) (lf 1695943) (lf 1007667) (lf 117661971955796)) (node (lf 4228243499) (lf 119311441666201) (lf 3211529) (lf 4228243499))) (node (node (lf 11879587985) (lf 483373) (lf 15101272273) (lf 14227767303)) (node (lf 2214830101) (lf 127008023060679) (lf 1925227) (lf 109963645616186)) (node (lf 1876133) (lf 5704933395) (lf 17114783975) (lf 136354743648356)) (node (lf 4362477613) (lf 1794139) (lf 3178785) (lf 4362477613))))) (node (node (node (node (lf 1161964990027153414) (lf 11879686289) (lf 14832853147) (lf 3227943)) (node (lf 3025491222364862709779) (lf 1423172670513840156) (lf 6913040483) (lf 94568200896536)) (node (lf 121506840682651) (lf 44535120453701) (lf 4501501009324950700074) (lf 123157785346106)) (node (lf 56628540203047) (lf 14698586323) (lf 16577650871) (lf 56628540203047))) (node (node (lf 1122313) (lf 417813) (lf 14832853205) (lf 3195205)) (node (lf 1237015) (lf 96114251527134608856825886) (lf 130307497681093) (lf 100066027552796)) (node (lf 14966595743) (lf 876635) (lf 15906480301) (lf 1695811)) (node (lf 127555161325704) (lf 972894631594852500) (lf 69827243663455) (lf 127555161325704))) (node (node (lf 10537279629) (lf 1107989974220161174) (lf 69825498701911) (lf 3178845)) (node (lf 118209782210711) (lf 4362477601) (lf 9076870068535266394278) (lf 11543248940)) (node (lf 53330676293661) (lf 14832738501) (lf 1144045712696787118) (lf 14362001487)) (node (lf 130303739125925) (lf 9076770979996205891734) (lf 3162371) (lf 130303739125925))) (node (node (lf 2214731785) (lf 8254873627) (lf 1843297) (lf 3219847)) (node (lf 972865490711134344) (lf 125908377215173) (lf 136904835916005) (lf 12214460470)) (node (lf 1008894837821472912) (lf 6510223433) (lf 2023651) (lf 139652204838996)) (node (lf 12819243183) (lf 136903762026697) (lf 3211535) (lf 12819243183)))) (node (node (node (lf 1613961) (lf 483379) (lf 1810525) (lf 3195179)) (node (lf 46730922074131) (lf 35738356211759) (lf 6913024035) (lf 10201096216)) (node (lf 990879889489084556) (lf 468418346611146760) (lf 16040943787) (lf 139650460008506)) (node (lf 15503581351) (lf 51132995624981) (lf 136905775456473) (lf 15503581351))) (node (node (lf 1188989885655097350) (lf 30789681315860) (lf 123709890928797) (lf 3293511)) (node (lf 30238650343447) (lf 140200551866551) (lf 8707908163813707907236) (lf 109961632350236)) (node (lf 12819095703) (lf 1925339) (lf 8523735147) (lf 17046683715)) (node (lf 102816082665643) (lf 52232641372183) (lf 69827176546366) (lf 102816082665643))) (node (node (lf 13758603405) (lf 4362543159) (lf 69825364418591) (lf 3342685)) (node (lf 1253401) (lf 680003) (lf 9076870067985174806694) (lf 13892943916)) (node (lf 53330676293649) (lf 8707854109071898083468) (lf 60480388137040) (lf 15301640271)) (node (lf 1062946280693907596) (lf 119311441764553) (lf 3252619) (lf 1062946280693907596))) (node (node (lf 5436088337) (lf 102816351084699) (lf 53332555735073) (lf 10200743943)) (node (lf 120407194837147) (lf 14295867589) (lf 16712016103) (lf 123157516910646)) (node (lf 1351717) (lf 101553310987325458780586000) (lf 1859763) (lf 136353804124246)) (node (lf 16040452267) (lf 123709622395033) (lf 3326223) (lf 16040452267)))) (node (node (node (lf 1351829) (lf 3691405347) (lf 53332555767885) (lf 3178813)) (node (lf 46731190542357) (lf 69823350956063) (lf 128658297356515) (lf 116558433779736)) (node (lf 2214846487) (lf 128107132035269) (lf 7315742821) (lf 1695808)) (node (lf 11208532105) (lf 50583239802900) (lf 8523833435) (lf 11208532105))) (node (node (lf 1253513) (lf 279253966913945622) (lf 14832804045) (lf 3244363)) (node (lf 47832446984211) (lf 140200551833759) (lf 1892455) (lf 117658213859356)) (node (lf 18144022470681) (lf 6241787981) (lf 8523735087) (lf 117661166649416)) (node (lf 128655344124075) (lf 51682885550102) (lf 17114783935) (lf 128655344124075))) (node (node (lf 647185) (lf 66524279136281) (lf 123710025195735) (lf 3318163)) (node (lf 252219172996694024) (lf 55530505183301) (lf 57731273498697) (lf 125355869110316)) (node (lf 88521357631641) (lf 778319) (lf 59380607877168) (lf 16644694136)) (node (lf 3288719399) (lf 136904298930391) (lf 3326211) (lf 3288719399))) (node (node (lf 10805715081) (lf 102816283967642) (lf 53332488618016) (lf 12482723847)) (node (lf 119859250970779) (lf 56630687899719) (lf 15638241481) (lf 139650191573046)) (node (lf 1315106069726666786) (lf 1728595) (lf 16712130791) (lf 136354475212896)) (node (lf 1450033) (lf 9150593986187843240088) (lf 3277079) (lf 1450033)))) (node (node (node (lf 73735) (lf 12550856883) (lf 12839366271999406604316) (lf 3277119)) (node (lf 10537345173) (lf 69823216705583) (lf 486445941139456068) (lf 126454038577176)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 15906726117) (lf 15301640256)) (node (lf 127555161342116) (lf 121510599237843) (lf 13946306040904549089338) (lf 127555161342116))) (node (node (lf 110511187435657) (lf 100617327796375) (lf 8265136760400524181660) (lf 3178833)) (node (lf 84023517546408279781031942) (lf 4362592305) (lf 468430992672604198) (lf 136349911810076)) (node (lf 18143888220177) (lf 7315628109) (lf 140203773485287) (lf 136352864600136)) (node (lf 7315234853) (lf 122609976533143) (lf 2089209) (lf 7315234853))) (node (node (lf 1433745) (lf 66524816023577) (lf 140202699579551) (lf 3309935)) (node (lf 720660063086346376) (lf 11953940561512800755778) (lf 8121032805) (lf 102266795671606)) (node (lf 123705863938201) (lf 1827023) (lf 811091) (lf 123159530176596)) (node (lf 4228243495) (lf 136903762043033) (lf 3227913) (lf 4228243495))) (node (node (lf 14027071633) (lf 483357) (lf 15101272225) (lf 14362001415)) (node (lf 6241394717) (lf 117661570236615) (lf 7449976939) (lf 12482895930)) (node (lf 15369347237) (lf 6107619411) (lf 17114783959) (lf 139653278580836)) (node (lf 3288702993) (lf 6376104027) (lf 3211553) (lf 3288702993))))))
set_option maxRecDepth 524288 in
private def p2484983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca202dc5ed00b517962f2805a8bab17a402d40078baa001a2e8c5d1000d243e2dd85090a8d225e01088968c6700243194817843e205a413c361104d1e9600f87a4904b160c41244af89d612ba452c3871149214e2908852906b135441a480f843e203a3fdc21f0ff5120603f84809033085440c41898046062205dc0210175062e011818a87070b3c1c142df85960b7a29ec3590a7911561ab845488a30d5c228445386ae114a170c2cb05c10b7616582dc805b007c016402f803e00ba015c01f00550bee01282fa85f3009417c436f86a60dba05fc021017d02f601080bc86870d6c1a1490d855e241a1bac35b06e915161b0854488c70d7c231454786c2151a230c35f08c111961af8464919307bc464482386be208a485c533103d24262c182fd0989226e17e889a8bd717ac02d4831800e20c42f949078b0216f23f1c4eb0fc5241624884ac8b97172c00347cd80660672301c4410b79171e03e87cc82ef001c0bb85c70cca180a481c4a10ac208ba480c2d3072923fe1b9848291fb00dc07348fb8b0e031c12348f982f2067247bc0c5078523d610f88f3836209c2478c099111923be01b80de91db0e441ca48eb888211c22ecc3290bb218022fec5fd00b523a623883070761239e2bf85bc82a3016c0a885fd8bca19942fe48e58b061eba1e4c17b09690f0e1e185690791187e05380e28b93172431242a7854e187c02d45eb8cba17aa1a1c34306e9238e203827291c31c1c38784470e09237e0bc81a691bb0bf41e048db809a05e40e843918abe0e4425144af82f6124425748d986c20d7426647f1848e091406087f091af1364272873c91ab010c07442b7856a0adc03148d3813621da468c3790769233e007819c919b0d9c2ab48cb86f22162111c56304460e62464c50f0369231e0be84ac918b0dfc22183b09187012c0ae8112918319942e380068c53198c31448bf83ae154245ec2530dc1177e33185de9177136c17b830a91730f1c1e4838908c522de16c877e8c7b18f419448b5881e22ce28a85a29163083411c48af87ce2222456c2810db922ae2b483a2915310ec1d248a7870a0f3c1d248a5884e1032451c42f07c20eaa3e5c369061907c6124824703e21f2a450c25d0132036244fc2d9073122761f984f91137010c19048998ab60e5a44bc0af0156173a44ac20d045d224e16c886c91230d9c187488f8a2a12ca446c22f0ac60e5a445c3db111313e42c94887816608da442c4f50961220e17b84be8c27080c309805a9103096439245e78bce016a43fc2f710fb121c25d463f80b618fc33285e490f7149c42b48798322091243bc379072d21d6144824690e7170c3bc487186ce11da31bc637065121be1bc839490db121c24f486b89f20fcc2c9486985b213842524867829a034a430c09b10c1219627c87408f871f0c251486385b21f1a430c41910bf0b641ce485d814e091a42dc27b0e1d216604c83988c73031412345d38652174c31c485780a6074a42ac2eb0961214e0d881d090a305f40d1800f09611e9e0ad87a6909f13ac0cf484d8042008c11c4845884e2112425c5330aa9212620380f4908f016c154861f8bd6197430f45f189ea05f40d1409d800e02742e386650be121161c383a889d3124417384e90961210e0be82f10961210622b8389078120fe0be84b0907b0e1c1d1483b892612aa41cc0a3074d18ce008801501c20efc18e45c98b9218cc19448378a66111c2d94835890e1282419c237046a02dc0c381850b9d20c633385ca905f0804416c36d0aad20ae18184f105fd20a6139840b0b79209e284854703ea07bc138482585fa1f7c2b684ca904704b4205846290430de41d9481f890e12f240ec55d0b61206e0f981e903491206091848090330a7411b480587de201240bc80f1002018a407c1af101d205617384aa902714cc2a7481185fa0f2a31ac6350651203e1558270901b093c3f6868890170ac4159806290130a241394807814210ec1c283a4900b057c0704803843e200607682ad04e517662ec863c8fff111c2d847eb84e609dc09287ea8ffb0abc12347fb831a0aac12147f98b861c723fbc56d07491fd6140827b0d891fce27c87ec8fe3063403147ef85021b2a3f6c57b0b251fae0f680628fd30a0436d47e7892212aa3f2c52509591f8e24884b08fc306440d147df85fa160c1e347dd8b261f6e2bb857906051f662b384ac890312040b247d78fa21c7a3eac2e709611f4e1068253045d1f4624384d509451f3e2b5824a8f9b079c3e5c12500c51f261ad835d06451f1e1bc83988f8b09fc37c45fb8cce17ea3e1c55f0731183e333860e8f831d1403147bf8b821c72304c65d0c111ef609680f48f7714d429687b980b60ca42f386670c691ede1228249025e032a3dac3eb0b251ece1c283c68f6310640a384728f5f124427584c68f5b10ec2d147ab870e15ca3d4c38507811e9e0b180628f4b016c01685e50cca176a3d1c04b03a517be02d85d90bdd1e8616983988b9f001c02d85cb0cce179a2e6c0070b9e17323cfc27b0df91e7605382368f37001c19485cd0cc618da2ebc0070bb2175a3ccc0f104ed184e2f286650c251e5e0b0815900c51e5605983b48f27061c29a84bc8f2302e422482910f1f0ecc2b1823688370d9420d84768f1b1364379478b85ce0e8a3c4c4df09b21dea3c3c4df0de1) (ReplayFast.packedGroup 6 0x1bf41ed870507ce1c0c1f9868b06ca0db433b86fb0dfe288441080b1144a0bec2998837138e0a54508c59514212896318862d0bde250c511c5370b6528861ed83e70e0a1c0c4f8c379076127b63ce85910b8616fc47083df07b60f4434586fd0e06288416c870905a61bfc37d86770b861c1c2df870f0df205344f689f106ce15542a781fd0a2a0f243624a218dfe1bec33b85c30e0e16fc387879d11c20f6c37e83d10e061be41ef868b029a16444f689f106ce1114225830f0aaa009c0fb81fd03f6069c36285e702de05ec4b38708943f05ec49b4a17852a28560fd82c893e30d9c29b852f124e27be20b847693db0d9c0a682010aaa16ac164479d8b861be42df8a010b261e744f649618a2e258240fc36d14391e762df85c30df228042c989ef060a16fc38786f9142a0a243ce86df0b8628042c984d10e0e12dc299830113e2110447083c10ae209140c084f5103e1c224f8c53306ce0a5414b84d10cee1bec37f85ad0b2a165c50e87b9142e27c250ec14f08e928562df85c30df228042c984d10e1e1c1c33b86fb0dfe13bc27c84f50e161bf43848a15040207ec50b8a1894370e141d14a198a6624b42d98595124d285e1b3851b1025285637e8a1386ce212a508c5970f711e762df85c30df228042c984ef0b7e1be42e18a010b2613e42df870f0e161be414985c306021e745054a0f814e0f0a3cec533052624b42d9855d08821e741e14a0d804e07dc0ce4a0b8e1e1c1c41b87049413157c25d4a07892a15ca502c0a3074e003c0724a03884e0e9241cc2e9107124761b6891c94031c3c2bd85770af21b7c3858705052620dc38349ff83ee15524fec0b3110e158c1d949fb85ea0eda4fcc51d0aa127de38189f587d61a2a4f9c41910ed27c627a870893df13bc38549ed89f21bf24f5c793112d278621389e093d3050c06949e78e02279628f85230661278e24884ca93c310dc198496992d2213411c82350ba204742fb80bc93bf15e41e887a883d707ac0da49dd85ee12ea4edc20d052608da4ecc2f90c5a18da4ebc51b0a2e1e6a4eac3a313a700641d249d18aba16ba4e7c37f07021e6a4e6c0b1015a173a4e5c2170432172a4e4c2e7096215b41d349c7888e16b24a2c3b1128a16b24e2c39d12a60b543dc49c381320e5a4adc57912b5140e28185648f77155c2a8836d06ca1eea4e0c37d073126fe08b811f08e5086e10d866a843b08744dec37d0ac926ee24d85649373122424f429b842a02bc14d49b78abe12fa4dac637091617324d9c6710d5a1ee24d8c6370c5a1ee422782f8935f0dec1ca49ad83ee15424d5c52f0b5d26a61a9835708e1269e16782cb07292696426867493470d4c1ac854e9343251c4bd87b8933f02243d0499d829600a406c48118b0620424cdc52d09752666026801c85370a6c11b496792aa259c4cbc51b0c69265628d8517093a18f42eb837d011e0e6231fc5510aae078431f836e932711042d849918e8a0cc24c7c2a50546179a4c6c11d01a505160a28476931725bc1cb87c786761f1a4c4c41108e5261e010801f01ad1efe3df8724930b0d4c1ac855493070cdc19a839c93030d4c1ab847492ff0d9420b847086770e5c19d83988f8f174c326841e8c8f25bc2f285eb0c8e195422883790f8e0e5c19d841e92fb03fc1cb497b859e0b2c1cc49798dba1dfc4bbc5250b4525d6328845092e716644b682a101a525c609c811f01a525be1bd83ff072d20c61bc837d017f20c405f42a18b32047c150496d8232046c2d841558bfa05524b5c35906ae16b24b4c2cf05a2159214fc599053e14dc2d7496792aa129416d863492cb0b4c00e49638a56131a4b0c51b0c6d257e146893292bb16644ac495b89e60f6c2c949598a6616b24abc4750a9a16ca4aac517091212824a9c37b08220e5a4a8c52f0a2e1542150c2a10b61253e0fa8546929b147c2d1494b8e2e0cc24a4c5750af61bda4a3c021003e035249cc939078d251617a852b0989250e14a82970ba9250628d8556927f166414687fe927b14242a24141829a050435c493b8dd20cc249cc0c708c60f0249bc49109ce12b249ac311095524ce2cc892c83e7131426581f30a8d24c620884170c7924be24885570aaa145429584ab098a0b4c17a830a925b14cc2d7492b8baa18b417d4929890e12fa493c44508961ee2492c37d0156021a491c37d072d24862df8724923f1474434491d86ca1ee248dc1290199187e0c0861f047124662f78658922f14fc24a8512922b081c10280629227124c2b949118422084c2e6490f86960d241d4482b843e0abc13847dd8066020a3edc4890ac919b62b582728cd7122c2b246698ae20ea2333c20d046d19961068234899313242b384cc8cbb1d1432e46638e2e19760d883308c670f74319465786ba1f72324c35d105519160fa890e8c470d743ed430386ba0c0a17fc35d05fd0c061ae830085f70d5417d42f986aa0be217dc2cd05f50be616682f88c43188c310461d8c46187230ac6230c291836311860c8c03188c30045f98c4617e22f1c6230bc5178631185e08653195c194405b8cae016a003c657000d18be32b862e8ba319742e846078cc6181a2fac6630be918b6331862c8c6b199c31a45cb8cce172a31dc6670c91189e33386268bcb19942f2459f8cda167a2f6c66b0b3d17a6334859e870719141c143298c76)) (q (ReplayFast.packedGroup 6 0x2a045178a7506f2111c12c84f90aca121424389450e410ef629d857b0779203612c87208a7729c40ca43bd832a0ef412c871c877b13e453b431584b21c7a0cac4f9032a1a6c1f6880d0d1906562df86a3032a1a7453d857b062a1664125821f145e1a6454580090d3d0c5618a869f0af613e451785930d32111c2d6852b14d50c562998a2f138e1a620ccc2950a7616ba0cac4f914d21a241de85bf0d460c542bd819512b61a642c984470332064434f883f8a66271a1dec56f05d620fa0ccc8e10492091429983bd0d3d06564ad857b09f2164c2cc824b043e06540c88249077a09120cac21f0d32111c34f83030a6623840ca819903ca215443a8a9785d612d243ac525094e0824040831e862b0c542bd8a7a862b256c45786970b7e1a8c34c844714d2208434480a712b61a643468315127e1a7c1258837043e21d2534c24f14d12a5601d817d034d0d161a28374952701ac3d24a918a561322547c71b03fa1b4a546c5bf0db92a2e223881f0a6606044704a898e3e07f436b48d9814e208218ac4f90af6164c0c881a5062a2362543c2fd06412a1612886f695070a744994a8184b21c6253dca7b0d1129fe4c785e7089616c253ec48709a6128253dc24f0d1929e629284b494ef0fb42c94a7584b21c6a538c25914e129ce128894894e329a43704a6f890e134c25e4a6984a21a32533c2cf05960e6a094c12901950c4e2638313099d24d605083e907550ef624884cb098e0ef4322893505fd298e2658a67099101e60cf8079034523ee12483bd0f6d00260c884ef0b26002453588fb048a090c2b784cb05fe298c1f981a3034a206c53480ca91f713bc2c98a6b032207d453684cb05fe298c1f981a3034a23ec3db4a6d8322299a535c19109de242c26382ff0ade0fcc3db400989de164c53281910012068c0d2881b0322299c26583bd0492090c47dc21f11f629a60bc805d0411299e2b78495048a16ec2a34a65832213bc48584c7077a15bc124400989de164c0c888d9077a0924121856f098e19142dd81f5001a00cc004819f0a8e082428781d091b3064427788d91216132c2b78249048a04bc0fa803300c5298e18a82fe93ef1acc19847cf8aee27da121c7cf0485298617b8447097615642d64a5f885a27524f2c75713c913362c184f105fa133252ec3770ab6264c2064a5b873229662af849e94af12744ca837b073129562b084a0870718dc1c185950ac9294e105822e936b12244da4a51818a161c1e987b28c4b230431282dc949f0304073412381d2048c0724a4d8c0e1752525c1730b99291e380842b148d065e0cb831e948b092c3868a4509b21c2a522ca4b04961c3426f870909222912525c24b0e1a137c0be8708949301a40358556948f10f41984a4584961c3426884e509620bac37e4a4380d6019c23a4a4181de103251fc3d10b2528f61c283d1074928ee0d2800d033d28e617b83b6946f02cc17b83b50ac608e251ac485093d28ce1c283d10af20322518c0a1075528be2bc888a945b15dc2738592945304c40664a25826a037a511c44908861ee2510c0a70491287e16c86fc941701fc18e49ef8a6e14bc3dc49ed8016005c0d1494f82f201340e981cb0a1a06da485c4ef099923ee2dd81f5057121fe0c084c090fb15ec1f889f6861b136c17b830c9097134c299887c903f134c485479d8a6621fa2a9c4f50b2503261e383c1026203222a6c46d0aa91466496855909750b0e2a6891d0b2a16ba125c6f90496154c12586f90a32170c37c85bf0496207c385884b129e1bf416183010b221c0445c80c50f3922e61e183c7117215c409988fa929f13e4425c5bf103e1c2c12586f90b86164c4a786fd04b21a2c1ef82c389b61c1c1b3870f14160b0c425494f849627b437c48e1848a0a242d9481f84961be440f86fd09da27b42c9481f93de092c2df870f0df2170c38386770df61bfc182836713ee164450f82590d160f7c1f588e10e06288c4bf894f03e613f440f8a290f71253e37c85bf049627dc2c88305143e15bc24a824f0dbe0644264894f0489287e17f83df0f3924de49b801b095528060ba886893ef13bc2c949ef8b7e1c3c37c82970b8627bc4fb85770af2282c38549f78e0e04f4387844b0b2613e437e89f586ce11d24f7c6f90b861c1c09e85bf0e1e112c125847506ce1bf44f6c3f30f3b096434545538af6146612786de849716fc38786f90b861c1c3ce85190aa6092c225813d1449154e3ce85c30df216fc38383650aa623841ef83d10d161c0c0a689ee8aa7170c38383650f3a1be44bf84750e0605344fa45198f3a170c37c85bf0e1e1c1c222851908ea11c40a6841113ed14662228a2084971e742e186f90b7e1c3c383824b0dfa0fcc1ed868b11c20534512424b93da1e742c885c30df216fc500870f0e0e0d9c27084db0e121c2c125852f0a32287c36281fd0aa5287e2928a1e8a33145428c8937143b05ec362424b8e161c24248870706ce1c3c33b86fb0dfe18d450e88e107be1a2c0a6824b1456285c4934a2b829a289e10082c884970a2414986df0322092c1de84ca943b19dc37f8a23143a179a4f6c79d0b861be42df870f0e0e19dc37d86ff13da289409e814d029e1a2c1f983df07d61bf4382870306ce25fc51185e7144e28a431a4a23852a288a514c41108e1289e2ca852f138d289623a8a2186ce) (q (ReplayFast.packedGroup 6 0x175a56bc27b0e2d05161b6814495ab095c443461d8c3a0a1a569c181014e090a568c5d70c612ade04685d693370d741ad84f7156d065e275899b06ba0d6c173819709d12b3e17b83b0959b0644277899a92fb013408840fd81fa25f2565c35f06c2241a564c04d013e044a563c55b12b123de1ae835f07be23da562c48b02d92b0e05383b6957b0d741af83cd157928ee0bc8a3a958305e400881d2853b085414e4abf87a61ea255ec5870f512aee04282388f93010c3e44ab9849e08341498234956f0b9c18d4ab5843202ac11c4ab38322266a558c0a50225120e053835d06b60d7c24183c302be1d240598694955f28fc38f4aad885626da555c2810d9d2aa65548a3f0da92aa651f8aa78da629843654aa585262a620e0c77b03821dca551c5bf0eb52a8614086c292b7256c5348062953f158411a41e983d2151a54ec9a70126172a54dc8c10bb510be2178482953308344434a958e3a1c4c3928a610e412a2e171843907452a1617480a5074d29f61ef83f305fd0a7614e823494f70f9c3c54a578132295c1174a77811e248a53ac4e314e70b6452d4a6781e2043a51dc04d03a528de0d781ca944703c41394a098a1a09c24f7c77f05261bc22fec5fd02a5273e2d7852f12f1273630189f4938b03c408849b781e210324d9c56d09550b0e1a982c28c7f008c31f497992f625e24a4c2cd129124de2bb893690630b3c41849b189de26da442c08f110900262c2800893370d741b084c89317299c4e2463f930a18fa323c3570c8d1eee4c287ba92f30d5c4c5494986ae26c249cc35913dd24761a9891c924f0944333492586ae288a485c0211399232e1ab8926916f05f449c462585961892449c2cf139d20c601088308f3b1ac44d944d389a61e72442c21912491f3610387cc89af135c449483f89ee20fa3e5c4f715291c362bb890a8c471b3c198458f8e020cc22c6c7570661162e125870c8aeb013408944538eb60cc20f2c28112f1003e1bd837d0bae18c431e82f91335002e2ba800b0ece003c04c800f14e6079444a8948869f026411741e5801e15d400587670af21dc40f288cb09f213d445b874083cb003c2ba894904a208340b785790ee202cc11c8575001e002c3b38099129209442bc8771016606040d1802701a9003e2ba86a30c4615e42bd858b001e1d044398467113a0fcc021832306820dd403f834e801f162c2ba86a303ca1dfc007817b1475003e2bb857b001d07962ba85790ee2002c3b385770f060b6417b85c313c61de2007c0370be2069c0f28192801715d40058a730d460fac53a400b8aea1634442877f0af21dc42bb87830eb21a0c39789490016163c1f383eb07c61d04351877905ee135c51b80b30302061c0c281a3004e1f2c33383b7076a048453d400b8aea188c2bc87710aee1e0c4a4857b14ea1a8c059800f0112029400c800b0d82199c229874109f20c82229c0b30d061cbc17b8a37030a0edc1da812106fe0e042e586511412114a007c57514ea1a8c2b483a705d2003c53b874094f70e042e74a778aea15dc3c189490af21dc451b81810b1a162c0d14a758af215ec2b480a3006e281409180cc8b1b15a400d80170b1a0e9a442c17d05e2159c4424a71836209da51dc6dd05022482240c04301d20c8c24080e4828f051c4384a09950a27fe05989e893c70d9c26d830a88130d9c185434f80ba00f406680e683831cec530876a820f121c26b84a0801b012400d800d0382071c1398083069e041c07a41338266102423149e189b60bdc4a2ca0907690c5618a825904ba1c8a49cc4f705d620fc1a284b491bf06442c287a0913f026444f47cd82f21f3241dc4f1098d204e173880d89ee20ea3dbc2f10966168c24989e08f4313ac4f1431594761e8446f8a6109b609641b38305128a119c2d283150e3624e438c809910261454532885e8f43237c26d85330f420d9c27a89fe8f4309644a2880d0b4a119c46f83050f6e24e438c809909ea28ec26d81810a6605f425e84850abe1e84258480d84b21c7c4a281910302207c4064a5782e6295a51dc80d0f6e29c446f894509de06444db852b06ce27fe4ff8a3a8f6f237c1828945019e29d417f87b694eb096446f871b14c220323dbc57b09de0644265856f0f6d29c646f84e114e20c5249bc491098a07cc284893694e3237c26d84d1128a29c40c8880c94e32034535c49110a129a610f818d05560912532c40f0b45298e22389f491bf033c0ca88de947f05d428e8a7c927315ec51f838507a213bc18089df1272101451e801907452516067894494c3136c2998a60947f15e451f492989ae24a24dbc57b14ca164a4b1c369029e11da441c4d7090e220a4aec4470ffe156c1d8495b849204bc122494594e229ea47dc0a711a12386023810a8413067c03c820891bf09643894799840e00cc46f43bd936e0ed20cac195077a16fc440453b836a1e621dec19504b214ec3fc8195077a16641258a2f09f215ec10f859310ea0a2415588e1032223ec53148e194ea20dc4064875843e091c0948272877b06541de8a70907f00ec175831e877b06541de857b09f20964517859314ea111c43a824b043e20fc18a8a8b0e4206442d6852b11f6132241fca75088e238441f880c90eb15ec5178a75088e096427c88750e3e23844ae880c91c3064424889630b5921d6107857b115e) (ReplayFast.packedGroup 6 0xeaa3a2c19711c60cc2399c27d0b151c9e21d835f03621a9238bc2d307551c060be884e8dd3026412c88668d9f13ac5354371832213c41ea82fd1082132c24a83710b191ace1a485a28d2b09ec2c5467b80320054088407b80f602040d2464d871226da1b8c2e506e20c6a313c019063912d614089770db5120e14186b6885f1bac21d86a686c31b444bb8760866f11cc19b847486bf10ec213843713ed0d7610f824886b713bc2bb87b486a32994239419786ba0d840cb875706a21d4c566870d03021ba45518ab90e2d0d460cb8757154614cc393867b06ba0d441af835b0dd2120c3a684b50e92277c51787450e66136c1b385550e2e0a4c217820103f616bc2d9846b1432156c16a8394896b065c3ab8aa309061d341ad86e9106e0a4c38b4483832e170c3ab435b832e1d5c2bd835b11ee1d242e18aa30e9a2984435873286b7065c3ab8aa30e2e15ec29987270cf61a542e1874d029a0d6c2c9842f0e660f6c45781950e921d1450b8447138e20dc41084750b2a165c08e891c885f136c1b3854f07ef22d423b435b829a2a8c393867b09a213d427c87510e660d9c4fa85550a9e08040fd8517063f146c46541978e2e0c7c0cb843b15b9065e18f83f7032e0d6c2d1419789b2137c3a981970ea10d6e28a842f0e9a0fdc182835b063e0e2c38b882f090615442ab81e306ca12d43a88525155512d628a87170512162433d835106be0d842e28acb0b7a1ba42be82910ea6179c243862705ba127a241c2bf0e2d10be1fb835b063e1c5c33d835107c2266c3a885c109be1d6c14982950dd219343a988350a6605cc537855103120804303894287ef1ccc38b831f07ee145421786b30b46103c21681470e9910be21d88b287ef1c5c21786b307ee2aaa217c2830e2d108617b89e287ef1ccc272835b063e1c5c1fb874d06ce0afc2ab43f78b821d6c149828d0dd20fdc380435b863e0e2c38b825b0b120a0436782830d6610ec2d189770a2a1d4426f835b0dd2083411b80a7085e1d2405980b90d2a12d439984210e9a0f9424144b588760fa449a87c905a613c425a442189be20bc33d835106ce155c16381fb10e227d42f38443075e18ec18582d7084110be1ae835f07860e141e683cb0afe17121adc71704b60a04367831f05061acc21d827b0e0225dc3a884df0b4614542c4867b06b60d7c1b0890d0eb617141fb830507c210bc09a82c9142e08043268753125a14cc42584870b2a165c2d9854f093e0cd44a4464d89e22aca1fbcabd0e920d841af890d0eb610ec4bb87510b4614541ae873309a61d4c0c88585099e12142b6849f14be0b4c23f83a900222ac218fc7450e2e096c56b8701063e1d241fb82890c9a1d6c14986e90b0e087c31c869501320b0442e80d28c9b0d7c1b088e68c73161c10f863887ef1c5c12d82810d9e0c7c3a4874515ae1c042c4835d06be0d8414186b307ee1d444bb852512ba05ec207890d0afe1ba41068237014e0f2c2b68377120212ca1fbc717063e1d1412d87270cf60d4426f83f70c9a0e642b1855f06f60df4117849f02e6275a326c745063e0fdc26f874915ae1c0438b825b0e4e0d441af836105b20b6c399864d044a126c0b9849d10221594436875312d21ba4486875b0b2a165c4ec884a92d31c9c1ae835106be08dc05383c307ba0f5434a874d105e27aa436c361099a06040c886650dd1204639987490e4e19ec1a8835f06c20ddc0078753099a20440c08191014e08ec374464d8e8a0b6c26f871704b61c9c33d835106be0d8444a822f12aa1ba42ae8911121a18dc3ad896f0b610fde3a4835d06b60264049822d044e1a541fb82d305b21ccc1ee804306390fde26f87490e2e096c1ae83610fa2128c3a984850ab2122c2c184cf030206444b486e8863f1d1438b87270cf60d441bc83f70c9a024c18f8395081e0a0436789770ea2137c1168955094612942ac848b067e175c2e6863712620ffc3a685b10b821d6a25ac86d0ea50c7e326839305a6026c35980990d2a022456b87010e2e096c2c4835d06b60d7c1b08281044e1b3c25a86e9121a1d6c4ae875105b21ccc021831f063a13c41f78753106e1d324aec977086a171225ac2d30e2e1c9c33d8351046e02e44ae875102f625dc2928435096a12bc3a684f70ea61ccc4b1883292bb08dc05c80a705a61c9c33d835d06a20d6c16c873300860c7c40284f10e9a1d4c419814f144d19361bc8ad70e021c5c12d87270cf60d741a8835b06be0d841cb833b0732103c169828105061b3c4bb875109be0b64399895d0eb62434374820d0fa608dc443849b02e6127405c80b70d2a15942e880430802193418f841f09e220bc419875292bb0de419d839712ba16c43ff89ce92bb1c9c1a885950b2e18d42e9862b0c9a107c41b82fb12b90fde3a28379075a2b5c380871715b20e5c1cc840f07ee0a04367897715b61d4256ec2830d652b6e1bc839905b21ccc26f874d05a6096c1ae835106b60d7c1b0803b063e0c7427883ef0ea61a5416082bf1142034c08e80b30dd224343ad82950a661e94035855487ef162423382830d662aac169874506ba0d6c4bb8751009a05e416c873300760c7400e809f07ed2b661bc87170e4e19ec1a880890132026c04986950d660a0411686cf006e01340bc801d05a60e54207811312ee057c3a8874d09be255425189310916)))) (q (q (ReplayFast.packedGroup 6 0x10c57cc2e709ee0c82561c08910ed2816502877c954f28143bd48a9814222a251cc09f01c9284e0ae809f01d1281627b82eb0641278e1c28a0493330a0c35f4039813e00e24a2caa70db121ce5618872926f0e1c4ea485b86022a5442d871a91b3125459148b78d7a298435748ad94c21d7242dc57b018a1ed240bc427102d172608e83b2876f0de4474886e826704cc139433d81da2c8201cc587018a1ed4072803906010c661af86b485c304d4070423d92ee1c220fac63105f107c60fa81f10e4a1e0c46c877105c21c9414186c1013e0fcc3a082f707d61d9c47d823c857313d43bf82d913c508f601b8b2b0af60fac3b383f30e82037c11e8b3702ae134427a818d05721dfc2e3848705b2067424f81790a3a1b72170c1f10e4a1de40fa88d90ee20c6442d87850f061d9c1f4874105ee231426e80a701ba0edc1da89450892157c25f8181115a1e0c3a082f70f0a13743ac872f0d0606740d181f709f61eec4f1852d09320cf42e482e0915b05e4456485b90b60a0c360485b8ece2cc442d431983e21c940fa88d906061e0c1c5828307ea1b0404f83188ff7081c03143198e4a010c3fd80c1008622dc3bf8319147e1b743cc817900c606340d14319863228fc36e817913311fee06f8b370ff6216a46cc2830d82027c0628b2c83e307c438e8b410b8a07c40fa87750e3a24dc46c8b38926f0f7c3b483f30e720bdc1f588fb0ebd23662e2857b03e20f7c3b483f30e7207d43ba8037047a1d6e27a86b389a61dca0f8c5c507d60f7c0fa81f10d661c6c38c809f11a61aaa359c3eb0b12027c359423f960624da0f8c1f1014e17141f583df03ea08fc58987628be3111c1d9423f83e2029c2e283eb07e608fc22385f114721cd22f8c44711b10b7e16f8394847f037406083f307be16442f8875b047e068c0bc8af88eb71cdc2bd875b0f322be450981a695f305f45a44a1383ee136c50945f1848206940f38063040e17c45a441f18b8a0fcc1ef81f503e21c8438d8a610e2508f606f8b2b15f2055c11e82b8926f298439a46b385062c9435a41f18b8a0fac1ef81f5165a00dc0f887630eda24dc35e41f18b8a29b406f85c50af607d410f824703e2171c03a86b296032c043b046b387d60fcc5a5801d034e13d417983470d652d2e1f983df02fa05e455481c0965b2cb45a34b4995521daa5a3c7f5168b00dc594820502f22d0e0c6819c916f0bac56f88b69683027c59c4b3f85021b5259bcb2b166d2cf62e5860503112cee13d870696730a0c35c48738762156c2af85b110e612fa594c037013e2ca259bc15700c52cd615680629667111c563cac707652cc60508b2d96562cb2597c2830d692cb63fd880300c52cae01e815d01bd2ca606f8aed82ae2bb2593c04f06612c4e589876c92b70a0436942b992b6090a11ec21f047a0ae40f381a493270ddc2ad899307952c9614186bf0d7a0f7c1f986b7160729845814b238362144a590c15702152bce2158af2963f1af458ec2f70d5d2c6e0108025076d2c6614182810d492c5e14186a4962b10ac08640f781ee04ac0854b13888e2082469c41911a52c460c8858505060a044eb86a5043e1f340cb4b0f8b121712317c62f0c150cde2398337082218d2586c44713e124ae1aa892a9617087c584c27301e223d4583caab06612bfe29385a28cff008401288d10cfd02ee10980ba873f109c21b839f15fd013e21e804f022523b616c88ed10bd2c1609e847283eb07d42e241e98996132424a81e883eb06442c28a7d09de07d2581c737126e1aba580c76b0d7624de22387b089cf139c49b4aff940e0cc257ec387136d2bee089801d087a0bca57cc15d03e1281606283d314092bde13d868a95eb149c0e94af3887a0cc2578c4590b792bbe0c88242938f271c35f47e582f61f92403c3d3100d2bb60ae8062922f06c448b4aeb8daa2ba6290833095cf259c2f34ae58112218a56dcadb04852b8e2a18648946310ec51845d98bb2054a570c2b70eb52b7e0be8047003900c601880e895bb00fc0314adb806e23f407285c7002e067256cc0c50f6a1fb456bc4ef09f20c02536c27b049507d626584c90ade09140fa8a6c9523060417a8a90959b1c84141828104f61af436c824b02ba1d42565c72505060a0413d86c10dba1c3c0508abd88762ace46187509557149c551c43d0b4519262678649098d2a2e29f8495099d275e4eb8a87850609ec3544a6b84e61d440788179040e21ec1984a5f8e3227ae13d870293b310ac21e893a93af1be413f86aa939f087c47a875104e6081c07881790b1a149c3d149c7885610f42c649b38a3e12ca188c3a506220ea24cdc4eb108712444214969855e087c126495d89ca137c39d495b831a018a48ac385079e2a2a177c43905dd1ff610f87fc920325dc36348f7843e15ca473c75f113e1dca471c75f086a1ad245cc779086a1b02439c18110db0a24121486b8b7e21ca427c5bf0ecd205e21b894a902311044fa480b8cb211523f8c47707fe11523f5c2e7136629ea3e4c43b13a9065e0cb895a8f6f065c3db47b5832e22e2198c19706611e9e0cb89148b8f065c2e342b7832e0ada3cbc19710151d6e0cb87f083e3065c0f84757832e1e9a3a9c1970fd51d460cb881680c7065c031474d832e1e5a3a4c03b05ca2a1a203c52108a503de0858113080e03da177c0a505de) (q (ReplayFast.packedGroup 6 0x27124f1c4f9034d277e50887b91272122428349db83f608040fb866f0d1e1a4c50c869f09de2b2c08a816700ee069a4e2c135059126ce52e8396858b0a0c34282810d0e09ec125817f0d3a0654162835b0d22168c1b384e10a2a155a46dc5a30a4e148419880f1009a043a0e4c5c5007209ec12588db0d12072444a4957882e2b2a0e4c2810d0e0a0c342808906b604962d185270a420cc407887830222012c0e48167024a09d246dc03905021a1c13d824b05061a1410f857b1002236c20789770b461a742938521066203c41398277038e07140e4810f02ce01dc0ce81a70322090456b84f90b221a7c099869109a61a6246dc88d05061a14140868701120d6c10f88010b4615d4293852102ce0cc402589c4913f16140c887ae858702644a9814d04b2270c582855b058522760a6825912ae0b22054c02d01522a6a3ecc5630422084c44f85cb0bba00b2161c2c30b5d1ace06c8a0d0591192e35c827b0e0e0264340872d0e96225411786ef0aba158c3a8833b00ca24443258943083e0ffc2d843f3843e091a1efc5950c690f0e21e842b1322197429081ce86b710f4215833105e71484167c1b111b5036e16782cb0e522164347407b804219f4374866e807301ec2e2803907d61c9414182810d8222a436e403980f6171401c872505060a0413d86c10dba1c3c0bf83c307e6036a06ec04305ca007203dc2f301ba1c7401c85c507d60d6c1ef81310eea01ec3b4873905021b543ec86b28a3314cc28c42f381ba1c7459d80dd05e61c7459c80dd0e3a2cfc021809f02f20134429801d05ca0cc4078842b02210bce06e871d05060a0413d86b90daa1c1c04f803702f205fc026801d05e60d2455147b3892626ca273c4930a3e231a06ec4e701ba00e43d9871b0b8a0fac1ad83df00f62a52430c38714051ece06e83d30262171232bc25b0de9154e45b86b689cf037401c85c507d60d6c1ef813100f60fac1418281128a22a445b848288c71bcc3768a610dc901ee1f5804309f2227419182e300f504c61ef83850af2277c3d9813108c6109c1e3c9d31435037606e871905060f1a1efcad70cad0f1e06e85c5162a0f7c3e787630e32093c14986b509ce1d74181866714c2029c39a804309f222741e3832289cf037435a85c50f9e1d8c01c85790aa61d8451f83c30da10f7e38c824f0526199c0538b2f07e61cd41ef875d14fa29843b184e7164a0fcc59b44b98e3628bc38940dd897203742e280390f9e218438d8303152a010c27c889d06460d0403dc37500be064c03d486181ba17143e787210af228bc2a987130e3e28fc36389db10c21aaa4edc039078512e606e85c507be0fcc53e871b0e26111c54a836709ce1c7c238840f0b46145450084190d8e1aac06dc09f1696036c59b43c786820dd40ae80e681bb0a0c58a85c501ba17143e78b15078e12e4181824f05261adc35e86671606029c02184f9113a039c191807f06820dd225ccb15049e276c053809f006e03921e3c5c514da171458a85790b262b5c12782930266029c33343c382f22bd2099c3c702660f0a06eca6d049e0fcc1ef829301ba111c14084b916061af427789e2897329f41f98b510526093c33380a7088e29f41f98ab9161a16cc0c0852b09721c345078b37813e2cda5a8c2930d962aa42238b0d0b660bdc295870d0db103761ef83f30d6e256c5a8809f01b603740bc817f0eb52d4604f817f166d2d3e078842b10b514e629c8506969b124c28f84ac960b112c5824b4b806e05e43ad42c3859211dc0ed82c2966f05e401b804d003a2cdc3ad49c1812627025a4c24f13b52cde59b82f3040a21ea5a0c22d12f52cc61ac83570b652cb60bc81a0964b1c64591c2810da12bd63ec8037013e013409180e901ca00740ae80cd00c628bc1028af505e51f662a984f50a4a05ec3ec4b1580721b841418b010d4e1b0c13d86df02f2027c026885313b2044c461815700c628de1028a3696030a043704afb8ae20e1c13882ef03620cc2572c571070e284c39381b10b46149c4fb4a1384e2284c13b4ad98c46253436b48a991522b463d683870a4e2ba2566c56f0e8905962998164959724e450885ae9553060455c4a919422159251cc37906fa02f2491c0931245284e09580f4941f05fc36c49e38cca2c3454885b282ff25dc215843d009a05fc49fc853066123e617a8a0e9113006c190482383c208d2099c8230ae204ca42dc09f12f91f46010802304751ec656882fa867f0b6c437833f09491e0e0788b148bfb01bc2fe475b809a2bea240c6d705b21b2a15cc293051a1b7a0f8c2d90fa100e601c8acb03e200e42e2857b057221942c942b980721d9c0f885c50f9e23e43b887790f0615ec17b82b90b2508fe57280e882cb12f42ac8958807307c42e280390af622243e7885a807307c42e287cf007215ec0b288890e7105963e788f90ed215ec3ba875b0b2500e601b80390b8a07c411f89e30af6154c45781c11642030405180e902ca2b3440f8aa903021f3211fc0390b8a07c447c8303047e13e444e8019090108fe2e2857b03e2154c01c88f9160208fc35b875d10c21cda11fc447047e1d8c3d886bc91f315ec56c4039806e07c42e2857b111207c42e2857b007228e4060855311f2284c03148f98af60634534824b127e1db45a4820511f12c8605180e48fc313ac0be87e09627) (ReplayFast.packedGroup 6 0x10640f6871f02e605d4112809912a60e5c1ce8a7714ae156c2af82db0b9a184431b852f0a0e07740d541ed82de0a241428901078613d414286c703da1f941a38acc834f1c7414482c50d1a1c6404c87110e2a069c38f833b02e605d42d186c70a42149c585804d12961b84078864b054609cc09a8571136e049c0b38065112e034a222c52712950f6e064871900721c7416283db0b8a1064355840f02060a243468099088a1be4107822e888b1a3404c85a3045e225410586e104e228242bd8b0b14d206d21edc0c900721c74162871911e21a3218fc87710be12e20e6c1a70df209f4363817b12ee0f0c18f41a789ea139c0be831f039a168a099c5230b45040e2e280c90e3a00e416281030e321a34099840f07b61be42cc827d0d8e25dc38f8173034d087610e849b1381069e33c87110e2a16bc0d3852f0dc224c449380ab0bad0f6e38e813308321aac2088417081e08940b786790e221c5413085a3039a1c7c0b98175050e186430d85cd0ba60df42ca87da83db13d453c41cd89ea147c291894b01e207342b7867b0961073628f8523129603c44bb8277039a07b4139433b82de0c7c1e1871f02ea0cec36343c389ea2d32099c0390d1a1c7404c8132863f10f4215894a858b0c543464103819200e4346871d02061c62099c9530cf21c4438a839710ee156c38d85b10b5e15e422585370a5e04cc48e871308ee052c4c541cd929a148c29d894a838f0a1c4888618834f1ffc2d7892d0e3614ac4d8872082670e5c43b83770ab61c6c2d8892d07b6110446e87208207026433c871111e208bc44a855d0422084c40e87ff089611ac05f80d28193015c59780570b8a040c064828905260a343758b0b0495032602b8a5f00ae00e434b8a8102661bac0648a990eb9032601c85c500ae040c0998aab0d2e2a042bc81a703ee071c39a83db039a0b142d1852113220e2406482f505fa212c3b142c5809a0f0a0e6c1b90ec20d84292817b085619740e641c780ae00e434b8a81020604cc375875f034e08040fd87430e5219f40bf8761038e249c44a8173112d071e10081fb045a023427081c70b6216bc53f84450a5e152c2e5863509160b5c24f41c789c20d9c2ac81c70a9612820e3c5950b660c7c2a741a78ebe053416441338b8a040c55580570ebe15ec10f8b0b101e20043e0804b040e0f0c2d18521132203c4325827700ee071c0d382c5033a2b5c27c85910ec6090439a81331159040e591805780ae1714081828905260a34377824b05060a0435c8b0b0da9193e198833b809a214a161c52103620732081c5c500ae0a0436a828304f6092c01c869b05861bbc12c89270132225435c8aab0d021cb40558103081e168c4bb85210ee60cc40b983fd01e2297419d841f0bae193a081c04d02050b0e2e2805700720b0c34d464b8856299a161c2810daa0a0c35c827b04961d440258b0b1556026412c8103081e168c4bb85210662192c078816f14ba043c47385c700ee278c39c4103911a0e5c0b783770ab6214c2d8833108822ab203dc89d0c6d015e03d828105060a4c14485c5020609ec125809904b2015c353821f0af62174433405780f60a4c14485c504f6092c02b8675161619ca02bc5c5020609ec125807b051200e406d829301320964161805700ca0db439e8aab1616013449c816f10a6276449d80f104e6043c2b881671287049c4db493992a62234117840f082e082c2ae85611222168c13886370a2a06a444ec52f0a0d1cf6361857b043e09c439e840f0b4628240f582448e7b053423b42c384f6092c144809912a60a5414b829304b20b0c39e8b0b02fe27bc0b986e7052a0a5c4a185e70c1e26540d585cd13be105c53b473d92a62234117840f082e082c2ae85610b4624e4138896b0a2a06a428387b8858709ec12580990d9a1b0c2f7857b043e09c44008a69048e06d406584fd145e24c44c586ca80f71714081828300f60534356867104b21cf43538a2705851cf60a68259144e02644a986ad0d6219c40a6825900121af4299892d0b66156c2ca844b067628543dc420985b60e7203dc103029a01ec12c8a27113a1cf4104489d8042249c33a473d813225ea161c927015e02644a98b31029a096450b89570585082604c89531662053412c8a170586105c565844b113901ee2e2810304f6092c104803900f61cf403287508e7b02644bd873c8ef7105c1b284768e7b02644a98b31029a09ec125821f0af6082412c89b302de1d4402582070f46214c29282c5092e15cc1bb88590676264c4ed877b05b2219c39e80b1145e1db2162c4ef0322067a104c28104b20824361820d110e1b4c2bc8099029a249c0538259041a221c36980af0d9a19cc3648953058a105c5138993942a2b2a162c6cd0ce60e5c2ad8993125a16bc36c85370a5e0bf43658a2b1315082633986c904f6092c04c82590af6087c4008a6900c601944e2816f04121b6436686730d920534162841713b5082627781910411276e50a8a18858b0e5c43b855b0da624b42d782c50db1271604c82591367254c117888d0aba207420b85af089624e2162c52b1361040e2e2803905060a0413d86850d0e092c555810305120a4c344821f11ea072651183308207171401c82830d0a0a04343827b04962aac16281c9045a0d6c2d1812511b61484081833107fa05bc4d9841713b6))) (q (ReplayFast.packedGroup 6 0x2b243f44249822e25b42ae8236847b0044429419985b6146c0cc41a78a66114449640f581ea069c14181cd08ce079c4eb87f504f610d433b86ff0df60b34124820103f608f4385844b0e0a169c227844d0bce191c11689670e120f7e27584b0847b1bec2c586ff0f8e08f2166c58b09a2136426f870b09621c22124c0bb03ce0b2407a827b0df61bfc33b81cd13ae10d40d3828308ce1764385844b0e0a169c227844d0492015429b81530aaa15442d785ff06720f7a124c2cd0491169e0c885850b6614ac32488210ade2882225c0c5168d0b3608d85a70bfa1552124c96d0bfa22cc2ab40f5839a0cec0f381a70506112c1408609166203d410081fb059a09244078619086a200c2d4461996221af2124c1f7043e1b6433986c90b0a06441248197014e031401e8701151e067436b8821089e05bc2268ae6859b2cc42338533125a0b342d9855b0b2a1f1c30c86d70d4a04cc0af843515b225e4044878281eb07340d3828301760cec0f3844b0502182407a82c88c13136426f84e50c321b5c36586d900861f8207ac4671662176407a84351006182440785a98b52018a304c21f0db21b242c281910492065c05380c500ca00f43f086d30dae0de4410844f12a211344bc8153045a259c2ff45d9966214cc49685550aa20b342d985950b2e0ce4037811b0bb103d635280f50d7a203c156806303221f32225c6bf086a18243f441a795ee0cec35081cd0b4a0a0c0d384d909be112a0d3c2830d0a073421a833b0d421a3c349846703ce189c10081fb03fa1a1c40789770d3a1f1c34f81910ffa16542cb87ff0d1e1a4c0d347fd8d0a119c2d785b10a56152c3fe87ff81121d342ba47fd8cde29cc34884cd0d32113c32347c78a66121c49685190b6616542cb81a7045a12840f8851b0f8d003e1bc800e801b0cac0064197843e065a3f9c25d11e11fae2c08ae08f0313c43c047d996622b2a00fc01f0fb1003602e800c8fcb1f44419433793020cda3e3c025129117f61a985fc82630f4409842d185a226d23dac5870f691f060198ade8f030f7444d474989e21d223bec02512551d5e1f488388e7f03e44eb44f389e61faa39ec58111ed1ce621589768cf715fc57846758b0225a232bc5810ff919362be8a8a8c4f1a1405d82810d0e073430dc435059204d446d46198c3210d43044619843e139c218842513ee06c450944b189221f920f3c1cd05260a0c0f384338d121a9c21a815f15922a820f3c28303ce0a3434586a9039a057c21a8ac90fe9079e14181e7051207342d2821f0866136426f844b0c72077418188d707de010c553444b843e1a142258435104e168a219c289039a119c15f82810a76186407a8609043e0a2451181dd0a0e10cc36c895106f2121c25889590aca089c4bc40f5843e077431c853b0d4a1af435b84e710962c7c1f780f48c33087c3428b090d0d18263a885a9813e230a2ccc20710ad14ee21a8431084a1a9447a89f68a0f2b6409986d689cf1aec4bb86a4818f031c03141e785260a34144833b039a1a842c586f5043e07743c082830d7e10d413980f103ce1b6c51f877d13ca168a0f3c21f013e079a07ac043043e203c1398757149e03d40318849081623fa1cdc3c90b6225c41cd44b9813212d616080d288a316cc28c855d0b2e08dc1d78450896314cc14485590b5212f45698ac688f713ac482444b8d3e227c34e44338d0e18e436943ed92e225bc4d043db8292289a0f3ca2304e206bc0d8874d0b1a01340f343c98b2a165c0d3439b8b5e16c429b8646834f156c0d343718a16125a047c2d909c2296c24f808f13690c7e28c88f9046d0b2e1f687f2849f148c311423f8a4e24ea111c49b073507b616582d1093d079e21981128177096405d419994b20e6a05dc0bb0676093c32b40bb84b602ea071caef0b8e039a05dc3c9057a073405d8585032221f40cc873f09e2010c1b881e7103627b407141e78086064427881a50b0a19242b7824513da079c0714199839a21f42c28191060a088c56d80c503da0bfc1bc88df0efa0b640cc85990b16087c53481970eae00f411f4223860a073443e858503220f640f682ff06f2237c3be82d909c206642cc858b043e0d740cb80a710421f342d386db03fa27e20ccc5af0a56192424282230ac902ee1e482bd039a02ec2e187810e7e06642c3830307b624b42cc858b147e1b6c407831e87b7010c1f78a048333010c0e683ef0f0206640628303125a16642c58a69063d066656d80e7031a1d5a05dc3c9039a0cec3c084b50176112c0f682bd096102ee1e481cd07b207b417b83db039a0f241ec81ed08f6121c17b83790462159405d8929033208442fb860903110f6e2ac83db10e512d626d878088f71df423d84b489630bdc28c444b818a2b6c0c6875711f902ee1bc823110e61594468844f0175038e1f7875701c603a40608adc87b7169c25d42cd859a0b4425d43c98676096c350433b8b86073218fc75707de010c52780e900c60dcc313421d84b6162a0f6c25b0edd07762c28878839b16941c5807a826710f409941a78f8e2262081c4f50a4a0f22064c42b0c9901ee1ed81030072032438e85c5034e275c37c868d0e3219e43888715039a1c7c0ee840f082e10442d1851504c605cc2cc821d0b9a26d403d41dd81320c7a0d3c71d058a1a3438c86790e221c5413081a70d56) (q (ReplayFast.packedGroup 6 0x20dc08186f3147e1b0c004828d07ce0cec14482b905061a9c21781c0853b00242e18103024a033c0ca8769154a1bba146c1030676002409280cf032a1bac3ae82930b8610cc22389fc820700242bd88af0596040a0e0cafb13a904c640180ca8207169403d40098012040c093c5a50b89040e34a800900ae1d9421685a305021b6c14e85210a4e11e42c688a501e22662004c5a507e204c41f8828d024a00242e1812709ea210c081844b025302cc493410392b6040c0bd897705da0f0c2138330824f13d417f88df0fda049c140841e824f040c1d0897680130fc414681250b861a5412c82ff001204a409381c10dc9049e277857705de049c0a68a62824f169414186b9050210ec05286d50b462aac29081f3066215b44db8783024e1192177c5a5025213bc2bb86ed05061adc21d85a305de1424413856f03e50bbe554870c825315dc10f81910f9e07741cf870d0c8a168a004c0090252112a0e0ca990e6d04a612c8a990eda0a0429982830da61adc555843b0b4614842d9833108822bf2004c259019e08c42bd8a69043e07041418009087604a42d182ad0b220dc403187ab014a0bbc0238113066204d4290841f03fa0b220e0c57b14d2070422b82830aa60a0440189450f32018a22bc775147e1b5414186b90f321d42228c50d04ed112e23186ee88670cec3af428d824a0a342c585a508660fc4098c5c3026110ce1498289019e10cc372857b10e910ce1498289019e0fc416082830b86002409486ed14c61bba20fc9450da9002635b86a70d72002445b43f18b4a170c03d41298af62c2c10f843b04e6168c1388129141207ac126439b843e23d4511858c86b7123425d433989ee028c4e4429d8a4e148449b858c824b0a7409286a10b4a00e41f2828105061b6c45486be859b14cc26d84ba853b049414bc0570ec90a560158173153500c60518030824b04942d285c3007108761f88038824b0cec34b85c304f60a04141868b0d0e1a141ad812483cf0a0c3424125814a049202bc05900ae026410e828303cd087614e869480af0a7402c85a507160a2414b8295051a0ae410e858b0df619dc37f809900ae0a0c25c84670fea0afc1608a45014e22841e482cd0e160f7c18f841f0e110a7602c8283053a0ce404c81e686730a7402c825f039a0a0c067838b05120a4c14b82950132036c4a38281057e0b0406988a1014e0ce436186e70d4e10d44bb86f10f0e0e6c20fc20b14ae155c5398a92873701340bc8853086a09c41398a23035e03b449d874d00c6149c089820715810ce6233821f0a760c7c19c897711ea1e244c283c9059a29ac35e43398d9a1b641e484d905990c7e2c2819104990b3629989590aaa01ac323429d8506073419d86bf0fd210d4026829d040e0814031874d054303b4087429d82f2013416181cb03a606bc293874d0c9616320f3c05904be251c4bd805904be0f6c59881cd08ce0e6a0d3c511092d054e4e8888681eb115c0644059834e0ce402c827b059a1b1202cc0bb03ce07342338283034e2a1c21a8b310fea25dc07a805500b207ec14f8a170a6e054c37d87090b5e15442ff8951096103d605d81cd03ce069c07a843308ce0834333829d150e1fd421a89771572060459887d104f61bec3858709054208042d4811f017216c42d987050ab214ac2a584cd143e127a150c0bb039a079c0d3843308ce0a0c3e88a87086a107a14ec533126614642d983af08821c141ec831e81eb069c19d83390d421a1c07a84d909be1a7c1ef869c81eb069c34580f50d12085419d86a10176079c0e6846705062a1c19c86870cde10d414e8819053e257c150869f07be1a743048201083f1144164433983721fd20d3c5a7039a0cec141844b09a2057c21a81a709be0a0456485070493027c3c141a789a2073421a85a702be10cc05d833b03ce0a0c225846707161764124820103f6199c55c80a7034e25dc2fe41a78302199c0d3811f017216c42d986d30ab214ac299854b0db2160c26687af0902127c54441a78d92199c1068b310fa2016c2f785a90c16196428381a70f06062c04481690fa5092605d81e7039a119c141843309a22cc416482490c36015429b81530b5e15442aa85ff0c0216542cb83390c7618f420f89a68c37079c0e68467050602ec21987d1086a114645984508bfb057c01b809f02f220143ad45d98fa207f416488b308a214dc2a844d1839a0cec141844b05021a9426884d909be1af41ef86ba89a310cc05d81cd03ce0a0c1408ab90cce0834352846709a207dc10081fb0bb2139c35d8431084a05ec16189f68bb3060435686710d6216a408f80b90b6216cc35b85590a5614cc2a586bd093e133416c86ae89a310cc05d81cd03ce0a0c14086a50d5a1ac423382c90492176435e83df0d76254426884670bb21af4124867108a217f428a85550a56168c218842511b227da2d3c2830d0a10cc05d81cd0676079c225846705021a1c0bf869d09be08343338ab90302169c10081fb0c12047c05c85b10b661a642ac852b0a66152c34f849f099a0b64348460989be1a3c349866f0b53016c2f785eb0c1619642fb81a71472062c001816902d602f419f8a908b4f02ec0e681e705061a14140861b0d0d134602a853702a616bc2a885ff0963165c4cb4451849217f42ab4433839a03d4141843288971a8435f815f086a) (ReplayFast.packedGroup 6 0x2a200fc0990e5e05bc0bd822f003e1dfa09cc2070d82012c3bc81610c9605e451d885303dd02c6047805700161e1414180990e5e1d6434180550dee083405881390292053416388b905520792058c057011e02c437b400b80ae023c14186c105021b7413d870f0132091437b875102fe1dfc005877110c621943cc400b96161d4400582410f99002e005835d03221d442e18a2f06021ed42c88798848b023c02b85c30ef20534058c0550579023e12c80b1150e02c414680b1048a170413d808e81eb117452040db8b02063415a824c811f1fd43838055148a0b240fd877b0132254c45083db01a61bfc37d867700ae036c52385a312ee1454384808f0153240c07a817301510a360a685c11675050610a8ad481b7260427e852107da0d42058c0db0282036c0a680b1043e0abc51185c105021b5447a83310a4e0a3206dc0b10cae029c04c80d2816302c406d81418b82050206dc0b10b820a0c02a82c903f60f6c06d86a68163091402a80b1027205240a682c70b821bbc396874b0d0202641408a99041a225436a876902de107c32781330ee60aa652b84df055102c6122805500ae0b241ed81fb059e0bac04c80b1114103d64c385e507e2176c431802c8163034c2e08aab0dde03d405889bf0dda103c20f85a30a4224ea07ac9530ef61b9c37189870bca0fc42ed80f50a2a1494378808f00590bae2e080db930e01541c580cf078602644938665112a036c05780ab02d2173a167c05515420af604c82bc853b105c208839305390aa62ab8a7513060aa215ec665112a06040b786b2855318fc1b782351396190203ac11100ea0432122c5bf04890a361388273035e03b43fd8a3a848b09ec2c582810db60a0c35f80551556091420f876f02521bd4157839a848b0bcc2c64209882e0822064c2af04890156141805500ae032415e82c105121b0404c828104f603d406986dd0e1e148429380b308a60a3437b40f58b46103c43b40c980aa015c3b887590d060a2406782a90b42220404c80f50b860a0c140827b03ca1b0436e870f0a42149c58584530dee01341fe80c90c960a3c148845b02ce01942ea85e70bf603ac167817311290b3e02b872f0d0622142e640f580aa015c154877104f61c3c14182810d821b742e285210a4e03d422942a980aa015c141828104f6168c36086dd0e1e10f421582cf08a507be293845280ab16fc16080548263136425e4055813209640f7837906860dc402b838b019e0afc141827b0262228406980db10ee029c059840f0552195c3fa8a450dfe25dc38485c100aa1c1a154c09904b221dc20780cf0716036c13d8281057e0de41a1837100ae1b9c36189770de210bc2e086ef00ab0aa402a81e3003e295c2a84131875a096406786bf0b160bac098865685d7026437a80b301a50a2e2e0846083df0b0404c8259051207bc3b7828104f6120c369870501a6029c14586ed0b020fca145c17f0ed601343958747051e1f4c1a2816f02e615c44298897146e2aac032833100c610ac4a1864a83df015c04c825905120e2c067857f05160afc141828104f6261c1e283cb0676228406980db12a6260405381ef0dbe2914231836d06ce211c37e81e30aa21454123856f041608bc52b816f0e120bac25941ef81a6029c0f786570d4d07be2bf841f03de082c10f822f0d8605bc0268aab127d07be14480d3014e09c413980ed03de07541fb81b10cae24ec293806302f216621fbc6570d8507be144827313020cec0f743cb85121bd435f86db139e162a1e2c28b04b2261c13d828105060afc14480570b8215fc04c838b019e0a3c14883c3097212c405388a112a61344279841f09b615c422b87a506da290c1fb84770882137c20783c50796141c4bb83fb05fa1e22279ca4508c6115c1b687a489b70a44147828903de2022268c4570f4a0db423b8463081e137c27341ef84e203b422b87a500ca290c22085bd03de018a25cc27b05061afc2c5841f05021b6c13d858b05061afc0268aab096b0cc40bc8852868b083414782590512202413880ed035e018c032889702e608ba145c28900ae170404c82590d021d2c3bb828b04620a0c140827b0d721b54383875100ca0cec069817f108e029c3b981e303be0d1453787748517170404c86ef05160a0c14086b90daa1f4c0b78aab083e193a22bc9f50052115a258c09904b212d2246c09713e50a2e383828b0ddd11961b6847688c7155423a852b0c050aa6160884705520db4417862108ee145c49843f786da0fdc417445792321152225c50f03de1512219c37b072d10be3c683df0f0d107e22c80c887e317ac32a895301b211544fa87a487871d2c0a6898086e30eb433f4345843e0c7a1a1c1210b910cee08c898c8637102c3de42ef8a562432165c50f03d50ae60d68ac4853b0b442514297822204340258752851b087c5114125824a015c34b82830d6a057c21a828115921b420cac22d14b504962d28039039a1a5a081c235046e061c0c288968013040c2d285c5020606540048283024a1afa0cac103052d049605282e91145040e081857911160022081c10300120a342bb88ae8207002427c8303051a0f9c2e1810305ce2be418d804106860d14279410382060a4c0048125019e065454c8009051a0f9c24182810da62b4454241c195562ba42d14103853a040c37686f10de6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6e1aa835306160b4c16c84af0e9d0d46009875506ae0d4c1a8851514ca11c21a8c4e51345004e2e18012833f067c3aa85ff033e1d5423380138b7e004a0cfc351039a067c243874f06b20d4c26c89a90aaa103c4bb86cd03fa1c5219cc3e906710d461a8836f8b821d621a8c19f0ab225aa0cfc4d9033d0bae14086cc858b0a4c598419f86aa0d6425d407b8a42169a01cc7ad1556101a009cb0f0072004c17580090f0a0a0413d8283151a162c36087ad08762aac290844508a5004e58787230072073403d8725002609f4142858b0d5610ec3d6819f014a27543fb8a3d075615c42b4871b05a6209c174871305fe0d9c45d84ef0989004e0e68725161e1c8c03d8039002610ec162807b03d21eb2009c6c700f62c3c3918725007207344eb80130736109c162c387033e2752009c07b0b4610dc21388170cc6004c587872300f6073401c8725033e168c21384370cc6205c34686ab012a0b141a8822f112a082c3708271055a1e9a1a8c66302de214c00a823d074e15c4509433584ba096c34640f7813e013407b407580ea1d4c08642dd866a0b741a8836e8b2713dc42a44ed89da164a19cc17d067119160fd828f0591190e052842706560f2a312c48b0c49190600d88ce8c7705d426f851d094918be28f8812839b073438e4627854614dc45f8664827f036406a813f112d130e052884489730ea416988b309490e7e1cf830114a107360e682830d722cec59f87ad087612e2188c31105a628d426541c58a8a15cc414827304e2130c2a180f3038a00cc03141a79056069c39e46218302133a30dc1bf037615420e6c1cd0e39180629984d905ee21fc22544b582ea022448141cd8ebe12d40e6877900161a6c14182810d721b545558b3b0daa2d3c1988aeb0b4d0f060c883c0896b1d7c3008773147e1b5425a8b3a8c132ca4301c0c100c512d6005869b05061ae4555804d169e12d2300cb3f02f60a0c35c8b3b15561ce432745ff8b1221ac00487f88bfb27041684519870a14ec2b940bf804202fa25bc09513d1112e17b84dd0a662784053886d0a31069e25b81a683cb12dc22541c183ca070223dc47b03810bce17981c087830f040e045d9896e24f22e7c8e50381038e07181c0863f0c7c0e041dd83ba07022e4c8df03810f7e1ef81c08b5f1f8c0e045ad940e07022d4c7af0381169e48b81c08b3319340e04591933607022c6c7810381161632481c08b071d240e0457d8d9e0702266c4cd03810c4e18981c08af71e840e04579921207022bbc92f038112be25781c089d313a40e04553904a07022a5c7df0381063e0c781c085fb0bf40e045438a86070229fc53f038106460c881c08a8b15f40e0453b8b060702288c577038113ae27581c089df13bc0e044f189e2070227dc585038113b627681c089f312dc2a24193896e064a267c4cf0381132626481c0898f131c0e044cb89960702262c4c50381130e26181c0892f12dc24b4495892a0702248c49103810c0e25b830289eb12dc27d4301896e0c0217dc2fb0c5e062a279c4df0aa902be12b80af0276034a26dc00b024900ce0198b2c89a30c6c13a44b98a4e14841988445814a0af21f9c49b071a1592009c2c30026073a0e0c1c10e420a04141827b0db21af4385842b087a0fcc25a443982ea240a0e0c4390d7a1114390827b05021c2c36c82bd038112c62c4812788ce049a22dc5d509621ee222bc3e91625111622284570ec6116c04f869e8963292c4aa445b80161c8222bc0a5088b1af421cc2830e410fee076827287ef0e141e983a487e7013436c43f18bc2198209bc0af026e034a1f6c04d15610f5e2e185bf00710f2e4a682f1108a0cc21e2c3b3076202b43d842e388720b8c49a40c3818603821e0c04309e2068a1cfc04307a6031459042e787120f04420845900710b3e27b8a96857b03c44be41f3847208d408e80bc83d30e6c363419f88ce169403d83e70e260f2c38d8a610e4215dc17f8591033e1c7c24881f30a3e0bc43f3419f88ce169403d83e707960bfc2c887130e36298439085770d1a0b140cf82e70a2a168c1cf82cf14a5067e53087210b4a0b1434686790e2a05bc0b9819f0dc2083454c80b3054a0a8c11c83c50579067e2bb819103d2067a173ca610e42111c17384e107a3156425042e789c216b429584c5090a1282162c2c51241005e27a80170b7e1fb451685c307a1005e00b856d0926205c53d401785ce20543ea851f002e205c1d543d18e2600e4392871d0e420c045308a330e350f2e1e883d700f50f16014814b01ad0f0e04a89fe873714842224371825a09ca1adc27d0df101ee03d872486a318a4321434580ae1a5a064c58101910d0e296835a85e715f441d42eb80121d9c00586a2859f026404a871908761aaa15eca4d03150aa6195832f0a510a361bc8259089a18dc3cd862d016e0bec1da425986f220841d880b70f6109361d983b101721df2122c0090d8d07be16c84e30f86024c14e88ec83cb063c571413985820542083c11f0ccd02c60b1803881530bdc26e84be811f05ec3d9405580be081c4a7401f82ea041a005c057011e220402b808f04f61c3c14086dd05061b0405887510272053402b808f05060a0436e827b0e1e1b0405887510272002c3c286e9040e019404c872f0eb21a0c02a82c91142007c3d185150a4a1dfc26f8a7503f6) (q (ReplayFast.packedGroup 6 0xc2068c06315ba058c23380e705ea23ea062c19109f600f41d687eb056e15bc12181c10c05030601e83bd01a102c65128472807b03041a58587018a0e7c37c86390cae29a41ae82ad05121c940c0819100c600f405880e7043a1014391439f86960314130827d13ae2d14363434b818a0d2c3fa8b45150d0d2e2c380c50c720ab45348063007a195c05880e7043a10941ec40c18e360a041cf871b04f61c1432b80c1043e1fac15786d311ea1e9c02481790906074c04f8a2315660d2c19843b38f96020441f439f873e1adc3b8871b019e0494050828104f61b4c55e8704873f0a0c38d40d18e261fbc3898407006e0344120c205168503461cf87350e26101c0688741088e137405380c10e6e208403187a708821f34024824103960794483439f806e1c4c20380d10e821c4c1cf87eb043e1e7a1cfc0a30b120e7c178801d0f82012458c439f89ea1e643f740d18e2613642c485a50a66015c39a839f0e6e00dc051895f0dfa13a405880d1032e159c1d9817d02f21cec51f86ca876706740d181f709ea1544178888e81a306040c683b301a113a606f80e9014e2ccc1ac4447888e1c4a26ec713018a111e32b879e880f05e43f742d585aa179a202c4d90a6624b42ac84bc877b0bdc26e83bc8767111c0b24309880a0732152c5730b7a0e1c0e642a3892a142428c8584850f15b4263415b86ae0f941f6415582c603460ad806280df0abc511406b82f2027c0268b4f01ba0cc2034c20d15a9019e35886850166095c03780d709622d2433382a50ce20a8c327808d0612019c35a88b103020a2440c86a90d5a0eb42d284e900d211f428880d1060a173435d82ff030a13ac2bd84c90ad6209c1388407119101a6034806b00521554357852b0b5614cc278869281a314442c185cd0c2e05ac250851d050d01be25886b10d0a02cc12b8b490cce0a9433882a30c9e019c35a88b110321ab4068815500da01bc27485570aaa14ac2d5853309fe0ecc349837f09e213ac35786bb061e0b5c28e861d0b8913a626f84d909ca1aec357817d09d10c2635886850166095c3388667054a0a8c2588b49045a193a033c0b304ae0de442c809911a20354069830900ce11f2359c3e311a91ac625886b10d6a10c41ac86ab05021a944eb83c313a91ac606780590d550e061c080b707651a7e4f886830ef91a6e3418379072a23a41264011821a004408746998aca02dc168459382fa164a34ac58908491a0e34184728d27060411989fb09911a4602183e901d11a0e03784708d03103c4b183568c9f034c32780d48cff0b6c32445c78aaa06f42a7454989ee1f52197c977084a0d5a196c5a3065a0cba1a0c2f7090e0b6425d84d70a920c2a048c4e305b2127c53989b90abe122c04883950bae105420e85c486430c8c1a0832088f713744ee442d82c2018a1b0c5bf0ec90cbe197842c852f0bfc262426981e2288c591810993d611ec340826914e20a5c084804d0b8d042604486eb0d2e09a412a81b905121ca409a8753021201941b0892705921f4c0fd817309d9171e325867f021d09a61348aab009a05e442981cb1322171c3254681813e0a5c134804d10b6042c2d085c7039d0a5e5388297085619fe21e899088f727ac156821f055e0aac53880630b12012c5558331084a05843254041808206821b8c3710b7909b62c487190012213a03bc4fb08f500360d7865d04da018c03f8077001a00741a481d280eb03c403a467788460ec4198466f870e0fbc3c546638e2e129211fc521047d194629584c48c9f019c0aa419f884a057a09fc19f027d17f60cf85fc88b7067c22d428d833e0a32326c19f12c104660cf8118853b067c14e4649833e1e6a081c19f02050f260cf83c885a3067c1684151833e0542007c19f001d191e0cf8a568c27067c3094383833e0e0a31ec19f126118de0cf8a7e8c6b067c44942a7833e0a9a30cc19f131517be0cf890a82ab067c0aa45eb833e263a2f3c19f0f7117960cf89a08653067c19445d3833e174a2eac19f0c6917160cf863c8b87067c2f745c1833e17aa2d3c19f0bcd016e0cf805a8b07067c2f2455b833e18da288c19f0ba913b60cf8896895f067c423447f833e1f9223ec19f0f4911ee0c885a888f309f4345446786e60c72230c68700161b1a229c53503f21552222c19f0ca619443168635078f0be41a141fd8a2213b209cc385078d046608c813883df07f40f7402380462cf221fc2830c310f0e0dc8ae484a309441e144358a3a2802214c42915f910c61ab88e287eb119c1fa416788ce059a216c467087d0fe623383f8884b119c2e2437588ce0dd20e6c46708c1058e0b181cc82b305640e6415b82b60732211c42503990fbe21181cc879b0f340e643e588fe07321ecc3d903990f561ea81cc87c70fbc0e643e188fa07321b9c37303990ec621881cc82bf057c0e6416182c207321cdc43503990dbe23c81cc86b30f940e64357885a07321a9c5c103990bae1f181cc858b0f840e6419f8e2a067c16283df05d50b1616281cd00261d543a7835706b20d4c26f8471116a153a1aac21f03b90b160cf81fd0e6213c41ab835506de1c54162896b0dce156c27d819107621d1c17e83d506a2210424a858306610d4629d82fd099507f638a80130eaa13941a881cd033e268c4c2851503fa1b341cd8743085a168a203c17b08f5) (ReplayFast.packedGroup 6 0x270405b82d30b1a1b4a145c52b135906b60328201029e0db43cb8462819301a402c86c302c60a0c35280c9060a015c36e8673081e10ac21e81470c4606b424a853f054a0954106824f0016199414785c10bee0a2a152c18105e50a2e2a28923041a19940f982890d3e11040c441ad80b21b0c0b18255041a01a4207824f05061a94215843d0c4613f40a3892304f60324364867309b209e42d3860f035a0a1c0c2848f02da06d40b782cf0dad0a1e49185ca84f31e4c0c3828f153d093e4df8245852208da0dac20d1162199408e85a70a22183c2e58a4b0571051e0a78464819301a402b86dd02c6016436186730d96032436b85a306a6103c0a386a5026610ac31184fd04aa21c409e896306ce139402b82c70aaa0b0433281e10b4e170c30c8a9d033f19840c2853c8193058c03484e500ae1b7433982d90192127c2af839506a6054e20b84110bf9032628d851700d20b640b180570dba1b2433989c106a607bc0b985d70c9218f44d740698da201a414184990d4a10ec321850680d31b4402c86c302c6095436b84df033e14542d080690a52054c1a486cb041a0a0c3528915126a1b4c34388870166032414982910dba0b041a980d7105e11f2034c19f0a1216840b1827b0d8a162414186a500d215ac2b887c9014a19a417480150d96044c088813507ca09ac4e6842480d31b2402c86c302c6095436b827b0d8a067c14186a5041a142c28a84df14120a243338665030201a42b982a3070a121c369849f110e02e4169868708fe28c4417835880d30a240b185890ad216dc21287c900b21b0c0b18359079a1a1c03486d2833f1eb458b4197881e23aa042ca3908de11b434d8397010a02f20c4c53f0b790406168838281ff040407f80d282a706240cb86d7033e1b142d18529069206d41a980db0dba054c36941b58692062434380590d86058c12b851509c60c14364867306ce153c2ab852b03b606d41c2890f01121f4c057817304762674309423b84ae0534417821989da034a0dac68700b21b0c0b185890da60fe4258806911560e8c36e82890ada15c41b882a482a7016436186870166058c12b86c90ce61b1c294829307b60ccc3c781530476113422781e10fb1067e13d86c6832f0bc412786a50932130c283418983121b5c0cf85a30486065c422419f83121b5c0b184e5060a059417f86d305a60bb456c85a3036a12c41b386dd06160bdc2a2819e836b0d644308197832e1b1a0cfc5150952129c328854e8313062436e816309ca059436980cf00b21b0c36486730b460d4c28a83670d8e09543c8882f119a153c0fd85110b4e016c2ef865f032e067c16983a9139600ac1bb830d0a7a14143ed419f893e26e4243853c8313058c272830502ca0bfc36980590d8612c41ac84d30d8e09541498189032f028458c418980b21b0c3fb83ab10c20e942d182d3069215a428a849f0c462a7c284862082cb0f4c09c40d184322aea037c55100de153a065c3f314b501de10c89bc807f0de41f1805f007e03444cf80e880df01c4309405980b21a1c03b86d702c61b1c03786cb09c6118436882ad043e162458c87ad0876145406586dd084a209c0b284870a66212c24f83070a9d059627d8191054614a41a480db0b0a15b4052890e81b70f3450d40cb86a605344fa836708820bbc2a7406f80b2118436882ad043e1b1c58c87ad1006036c36e82af00de20ac504862303d62454065867481b7016423086d1055a1b1c34380770dae058c58c825b0f5a137c182851501b60f6c10f85890b4a109441382c502ca121c299849f05ba153a0b2c4fb032213c4143824481b71454401821f05120afc5118a0904e2154431181eb122a032c18f86750a661b72064c6d102c6096c0fd8b190f5a145426f85510a6e078c36e82c9029a0d4a03cc4bb097e07840c4407780b2118436886c700ee0e1c14186a504861eb203bc6c700b21184368807705061a9428f87ac80ef1b1c03c85a50932016423086d1055a032414482ab0a8e01dc29985b308820a0c58c835f136e141a064c05908c21b44156821f04e609c424c86c705062c64099872701e22b6203cc17d00f20ab436e805908c21b442c88581043e244c15782f10182243406481b504f204b418d8063014a1f02064c06101b6032c33d83bb066210dc4ea40c183ca09c203cc2ad00b2118436886dd043e15b41bb83850a921b4c36582ff05e2172425982f7159e11041da890d014e036c2ec405980f2060401e83ad055a067c36b81970606033c363816309b2032436e80590a66059436884c1075e115c06040c980f2060401e83ad055a067c36b81970606087c0b187eb0cae029c1d980c080f30ab40cf86d7032e00f410f816301921b7403c84f708961b2a03cc19f0dae0ab403c856710a1065e27d84eb032201e60cb817d00f1067e15b86cb007a0eb4156821f0d8e2c64401819f10560abc064806f05960a2c483419f8d8e2c6406781630b121b7409280a1033e1a4215bc03d055a087c3638b19056e121c44182f70302032416686dc856f033c10f84fb032229a40648aed0dba049421d80a10f5a0a8c03a8b26855b1fd4363424589f61f244ea86a5086e109c31185ad043e0912127c2830d8d07f61f381fc848b09fc36242438a3e093a10ec4271079058e36d85bf048a1b72073c4950a2500c61f482e91416))) (q (ReplayFast.packedGroup 6 0x41a0e5c1cb008d0c2e01e86e0860f16544d542ff90ee254c1cb8a390bee17d42e0865308aa1a0a178c68501661ada177c37b147217e42e242ed8fe211d2175cb1d0d6d079614385a680d309cc13881e5105201a42de42e385ba1a32146c68d04f61a2c140804705ba1a8c157828316161a120f3c3530d46079c34641ff89be255419f88350942122c14641f583fe07d216ec1e705a312c400441e785022bdc1a28047057614841ab8aff06620d141c3835703ce274c10e41e786de0d1421481e6859f25dc02342cd86ae0aec57f85150a420cc424f82d304390b2e14c81830cc90aee1ab85a283b7155c0ed854e8573002c34e417b82f6011a15bc7970b790ab60c8857c85570ac413842a9890e0b6416d800e849b0dfc2b28403159d07f60fe8476842f258c1b481fd87fe11d20fcc13d029e169a0f5c5c310150566208839481a30e541be837b0c9102761cd897680b30564216401f949200aa00bc01f0e26005c38c843b008e02743d680590e3e137c28a82c502ea02943314059887601640f5409d849a005c2c48719084a07e438c824d0f5a145400b87110cf210ec07c80470e3e14a426f81750a16142428681fd04a628fc3e98545011213c417988a7098a060438d84a105ea03442af848b0f2a02720fec71f0f5a1454370882b0b02085c05081fc842f10ec10b8a3f05a60eac580819106250a960ff882c842f137c10b41fd811207f412e847883fb09f40fe87088547186c3e9424d802e1c6400f804705c61a3412e867906661eb409985150e3e137c0fe8175042e023431284a083fb137c21c4017802e1c8a0fcc0a503f1005e38c801f008e1c4c0fe83e7002e2aba00fc01f0e31090e272836702ea14744818955042e12841e886270aae0b5c24581ff0c6e232c2e585b113ea023408c401f803e10ec18280470486093440380a114621c6c17f83a90cd20d641f5856d06ee15a41b3872309ca094c37082a30e4a1fac59580a7076a0bdc2e481910b0a1c7c295851d0a9d0a8e30085f103222882126c68d066a1c8c2df8725062a029417583aa8487011c16982f10e3e138428e821683f310ec1e5401f814a007c02381f905a61eb428a80130e460d9c2728557042e0bc4544421782ea12920fcc7110cf210ec18280f9108a0ea41d5856d0ad20e143d6871b0a2a004c1b3872307f2139406785570a9e07fc0fc852b03d61c7c0ba88351206129425089550b0a0b5c2458191124a02741c086e083d704cc4a6894a803f10ec02387ad06a617fc39184e503d6253438f851502ea09f400f84a1094a1be42b082d3045e02241d486690ad2282422882a3025606440c782ba83d717fc39184e50f5a145421d8047042e04cc0f584b50e3d085e023894b070e1f241b7842906b507d61b5855683d70d241a683ab07ca044a0e6c64702a7026453a41018ca6050c106841b02a627d4209810108a9058e2218258808f011c3634153828621c2064c40b00d304b40e64059858a19ba023c1530192011c12183fd00d2058c15680590d86095413d86c50a2a015c36e84610d9219cc14186a5083e1b4c3c8819f0922151420f81c115da09220cfc4d90f75054e06480470a3e090c0348163055a0164361825504f61b1402b86dd08c21b24100820d05061a9420f80f10da61e440a982bf033e16ec2db847f0b51067e078841f144619b42b7824915da11fc0e04153830207ac332828904e904162828502808f01a40b182ad0192145402b800b0dae137c417804709ae233416c836703f626e4187854f0a7a0fc40154047808e0ccc15680c90a2a058c36b84df105e016436180690d9219cc08283270912067c2a881530a0a14c403b845a833f1b5c034816309be032428a810512aa1b2c156882f00b21b0c12a84610d9219cc0fd820d02e6067c2e582bf046e02dc05a82a50b8607d41a1419f83f6041436580c9008e0d24156851502c61b5c26f882f00d2118402c86c304aa19cc31585a70f221b4c17c83430b19041636580c9008e0d2419982ad0a2a058c36b84df105e01a402c86c304aa09ec23086c90ce604140fd820d058e067c2d387910522093c3698235046e18f42c680b5030a175a0cfc20d0baa0cdc1bd89530822100c0498a9d0aca05ac0da4105808e0ccc15680c90a2a058c36b84df105e01a402b827b00b21b0c12a86c90ce615441068153033e169c2e181050c621984155853c833f0a3c411415384aa04f414882c8820b078410685d512a610441278a9d0b86067a023c1630dae03241548069055a0164361827b0a2a015c36e86c90ce6188c27e85090a16011c08286d3056e06040a986cb09e215e20a9c4df105e095453a88cd01a207ec0da410589be20bc12a8791020a233416c81fb10de170c31e410589be04144378153093d04161bc84df105e095416d81050c8a0a3c0fd85510aae07842368235042e0962082c9250499011e27e82ad019214540b184df105e01a402c86c304aa1b2433984d704f220d4243816f093e0b4c16d80470da61e4449285110702292a023c6cb00d2015c36e857f0192142428682ad04f61b14230804305061a9404f801d008e1e5c1ba82750b7a041431942b782c61b5c26f859905ea0bf4365848108110ab6034805706a61b72064c06900ae1b741a980c90b450aae24388b1097e29bc17c852d016e06d2152c0590d86) (q (ReplayFast.packedGroup 6 0x121c1228b1d049a10841a182d305ae0ea4340879c80cf0ffc35f86ab04b6018435d805109aa00cc35a86ad011209ec3548383008e0d4c0d386a7112a05bc0b9823d06be168c28a81c2808f00cc35a83ff0d7e018435d8051090e13543608425008e212c1e682c505d501861f9817b00661ad418d87b680a31aac14083b30d760ffc35f86ab04b6018413d86a900a200cc35a838309be019c1178089097210c418c807b0849019e10585610b5a12841af88b280c3019c1ff86bf0d5609ec354806109be1aea033c0db00ce1a9c10f89d680cf0ecc35d817301b615c4105856f0d5600cc35a83ff0d7e08b40b186c100ce1adc2128431079a27520b1c67107fe1afc356827b0d520ecc35d805104b600cc35a807b06a60d7c2d183ed13aa14544fb882f07fa067c342816507d21adc357824505ce0d9c0c0854f0a56161206dc05107fe1afc355825b00661ad435681630d4e2a1c11683b307061aec2d6857302e60d7c24285a307da14544fb849f05a621141d180db06a6070e0cf80a30d09067e0a686450475036e1ff86ab00661ad4360842516920d6406d82f082c710fc355405189f60142030c0330d6a0ffc19782cf00f60c62028c1630d4d00ce355806100661a9c10f805100ae0774360416387fe1afc2a2853b0d82019c35b40bb82c61922019c0510d5600cc35d8281076500ce355800b0d0a018414080510716136c360807b03ca1adc0f886af0066067c4fb403387fe1afc05d80610d56137c1c584db0d8201442a28353035a002c3428261050208340f886af008613c403d81e50d6e0914356867107fa0b9c0c081c505ea27c422083090b7a150c019827504e615c42068179081e0684437887703860b4c172403381e60fac0198062861301843cb8207006507162a284cb099216ec0e242e78cca22c414780b708b60c940da41c5865601ec2b6856f0e8a07142d1429583f6153432241f180c201441c584db0d8201ec0f286b707fe1afc2a286ad0ce2218c04981f083cb01441c584db0d82151400580610d0a0ffc35f86ad0ce2079435782d9138207c61a982d909be002c0d6836703de0a5418741e589e2010c1ee82fd05ce0c844fb412d85a6163205dc3ff0d7e02ec12986a68177018410f805103ba1aac05d86c08173166c3ed40698ab2167433f84a280c32a1c355405193ae1aac1ff86bf0d5a19c4140825b09b2015c360805100ca018414482af0d4e09e4332818500d2145418d86bb09ae02e2034c20d04b6168c1a9840f049e0792030c05100be0194355828100ae1b041ff86bf09b2096c1c586ad0ce2018435b835300d207c42b5858104e21a9c0d4820d04f21e442d3812d0b46103c43b8287045a123c0c2816c825b1aac14080570d820e2c028805f00d207c42c086a700c21adc03283ff0d7e136428a85a109ce0d0405c406987fe1afc1c586ab0502015c360805100c21adc1bc8441159e017403283530b6a0c2403485a309ce087c28a80b90d4d018602f857f03e21164103817900920b0c20281d280a3018409686ab00161a1414080570d821e5c1c5806303e215ac2bf866d04e21adc07981b113ee00dc0bc805107da103c1a3887705cb022400e41f18b7a176427c832d06a50186355800b0d0a098414080570d821e5c1ff86bf09b2096c356867100c2081419f81af0d4e09c413a856b10920d4c01b85a309ce0b3c0d681f10a2a02e605c8834825b1aac14080570d821e5c0968063035e1342096c4410d56002c342828100ae1b0422e812d08be09d435b81b106f22b3c4fb86af033f0b9402883ed006e05e400e840f158502e624383ff0d7e1354355825b0f2608343568671045a05cc1cc82db093a0aa42b28397080210240cf8667081602e405a85cb0c9218ac1e3440b8d5a19c4288879d08fe18b41e3419f857e0a440cf863e88131e4c25e86650a5a0a442f34399890e135452d83990a36003a0f8c48709aa1e4c18281f109ae0b6427a816f0a2e27040d081810369101e2218988807f00fc0314405866627da1ffc5890d5600242df86c087e70a04355411f823e1152045c0ad0116034a0e4c34b0391091605c824487e30ba4162835707450b3637086eb00161a220dcc1b90ec10ae64aa84a50f86128c28d829d091603420dcc2b90e3d011e1668046802f06e400b42418482011a04ec09d008d08fe11f8046801b003402343ed95fe011a035c06b008d056e0ad804682130424023432f865e011a03dc07b008d07160e28046807300e402343eb8f4e011a07bc0f7008d00ce019804687cf23cc02343df87da011a1edc87b008d0af615e804687a328dc023405580aa011a047c08f008d0f2e5838046878710bc02343bd9476011a11ec23d008d0ed6564804687670f7c02343ab9556011a161c2c3008d0e7e5a7804687070f0c023417f82fe011a1bfcab3008d0dc62ba804686d71f3402343698f32011a1aec65d008d0d360dc88c8869723d402343499186011a1a2c853008d0cfe40780468097012c02340498092011a0e1c1c3008d08161028046836306c402343378a42011a026c04d008d07460e88046839f073c023405380a6011a028c051008d0cce293804683a7074c023431b8a4a011a0bcc179008d081e103804680eb10ac03a41dd855e077218ac02711410c4e0098784835f06bc02341e183c2078c33241078242) (ReplayFast.packedGroup 6 0xe1088003000a00040688955053a0e4416d81470aca100c2f3410987860424251895507220b6c2b284030ba617b2085c28300660a04108827b02161b7c1668109002e00440b9848b013a05b4026805d0352053a085c2810b4a08440018005001a09ec22082830066002c083866511620b0415f828f0ef604ac2a284d9091e042c25f852d075e0bbc05e85650bea100c2f4412b8cca0a242de852b021606242a1812b15e604a616787090372005c094412b8006001400084df02e613cc4aa836d036904a638481b9013a048604f83488217123c09841098de205fc36f401d806e015400e40d780ba0fac024817903a50316296853512390276031879707f501f6468803c801b27ac0068b2f01b605fa00ec2410c110036140800c802306bc155400d801a1a5c03e80110b120314375809d013e00dc0bc804d048200743048aed040e0da43ee831709e90316118827b05061c0c019809f006e05e40268195067a00740c983eb0c81004603e800d0d2e00dc06b818f0302004401c80c50dd6095414188b10066029c59440d7802200e40bc819d07d609ec141870300660acc076810b04e503160c8836b018902360bc801c80fb09b43b2400d802200e41b08761001a004403ac353007100364f5825f029a004401c800d05060b2401981f7009a05e40e583db06ba107c134875d043e04a4375400d89be097c084814d001a02340fd864503c60a0c37585510066200c28a8164801b004401c8289029a0454148812106761bac2398089012a087c415833f081e00cc13981c900ea018c1b8805300fa0032046c25f04c20044394867d095e0a0c019804d011a05cc1168218811b19f425784df12aa1f4c04680d68213051c45a882e81af1ca433e84af0a2206d43e985cd0466022424580d7094605e4013896480230a0404e817b0e060b441cd81790022014c1ed83d107d60164150401182f61c0c008810906ba0cc419b812a821305ec38182690011004616881a702f61c0c1cd8011043e0eac2d186eb066e0a4c0268991059204d4325401182f61c0c00481ad02f207dc0e183db132203c40848275035e016400841c3866e168a0d6c2830861069e12d8008825709c413b812b05060fac1de803281cf06c4073419f871223da0bdc26114bd05961f583bc82bf0e1c1ac83ef074904ce51180328227044c0194103885600ca07cc0f909b6054c38940f98e3e136c3b040e994aa0d3c06d40c988460ec44a5404f85b203240814017802e069c1eb810b033e04cc124809f009e0cc407480cf02f6103c10f86e104a619e42b5856f01f210940af81890b7a1364557834d0a8209d42c980ed0e26018c0b2836710e20194083845302a105ee2b585a3021a1094284826b0b79005e10f81a70216067c00b838b0266092404f804f0662033c1cd8353129a168c08980390e3e14540bd801502b61c4433c8175123e1c4c0ff858d0e35069e0cf83d70e45067e140810a81d304cc04f821f006e03a20b2c01706ce10d4238871f081e2532074c0e901be0eec514415f8f2e09ac470410b809a027c099810b04de0cf40a7c3eb02f2072a099c14f15da057c09a85710ade059457985a30a2a067c00b83d7084a069c099859306621c4c40889b6834f1c7c557817510d2150c0c782f30e25067e0a7828102cb0e7c1e5414f95da06cc2b781650a260cdc28f819f02ba057c04f821f0ad603e40678037031e161426784c7100e133427781a7007204940ad814f0e2219e438f871304a6090a0d3c2b707720efc072419f95da06cc2b781650a26147c19b819785022aba0cac17907a105ee28f8337024a2aba0b2caed02be15041eb842482b71b8402b86ea829f0024391412f82be00ca066c91b04ea04bc0664149814200ca01cc0390625040619b833081b304dc028813f0157292423e4039829e1a8c01c800b029100e634a876701b60d5c3df828304f600cc3878039070e26dc1b789d4805b094c106822f0286036425b80ab04a202bc0b9815b1496172c2e8865302021774176836d0059056e0578253041a08bc06ac1cd0c8e05cc028814b09da11f406a414b8296292445040db8502036a0a7c69502920a0c14080331172057c1da41498d2a1efa081c173041a292c2eb85cb0a2218c43028291049e1e44332863d05f20d0c0c540d189be270415c81730bae065428b851b0c7a0342015c4df05b207bc44889c102e6292c2e585dd0056053c10b864d105d036e14280170065032624e8050813b0a0c019403f87c6010c527803e80cf056c4304061813a00ca028c1e10aa2075c0ec8664808f032413940338d560a040198353008d00ce03386a700661ad4030805107fe275c1c181a70849019e01986b500ce1aac13d86a90706011c1a9817b0d0a036c182805107fe1afc03086bb09aa1aac12d82790d5a19c408182f102ca052445880d306da20bc0fe8185156e146c28b85c482f7019c01986b50d5609ec3548383008e0d4c3ab80da82cb0ffc35f86ab04b6083435b82450d0a0bc40a6847d01ad040e06d80330d6a0f3c17483a681b71694338805107fe1afc03086bb09aa1aac356827b0d52096c13c820d00661ad4357830106ce036c35b857f035a040c34283f7032e2afa081c367029a040c4fa81fd052207aa0b1c5c30cb1036e1ff86bf0d5e014403086bb09aa1aac13c80330d6a)))) (q (q (ReplayFast.packedGroup 6 0x1fc1ba415d80ba04ca073c0a101cd012e10f8147013e03b40ae804a821303ac0844161890a121c02d857282bf05cc154415d81e202720aac9bf05fd02f626f813c807f055401f803c813b02f404e806282b30cd40a74157825e027c083414f94aa0d3a0a6c0130e45012e05e809d0096044a042c08500c5051e02e834a827b000c38f40538666014a090c1b7029d00d601a896d01a502ce12b80b3047102f604280bc813b027409040bd817a09ca025c04b00c504e600b83348117022c3244131828611ca095c005014a03bc02685a302120cdc0758330825302941af8112824b013404f8112824306bc1384111879a04e2080c005020100361d483a5002a0f94089400b85ba002c006410f84b622f2086c38b01b500ce02580328033005400c81088217108438d40c180ba030402e8038820700541a240ed81da040a082c0eb020d020e2768667067600d201dc0bd07d600ec026819500c604141b9808280a7014c0e941038206252a06cc09501b100ce0878032821304440194107821a00ca082c161006503de1cd803281eb055c019404b809600ca026c04d0065027e04f8032814b029401940f182ba00ca077c43b0065014e029803281db10f401940eb81e200ca068c0ef006502f60768032816316942a340398b7a00e2050c53f007102761588038810b0acc01c407d88b200e203dc543007101ae2dd803880cf16e401c405d855e00e202dc545007101662bf803880ab160401c404f96360f12007c55f001d00d64a3864e80631394448402b86f60562012c0350061005e12d80168043136c006401d801a1c6200bc2530615004602c8032800b10dc1f640038502004401c80090006162400b82830066001421283ab06620294033401185020a0c019800300220cdc1998331085616fc00b801d070e03d41a983df00aa059a00ec0a50579005e006800b03ce000435040118f5a003400581e7000216fc3504003850600cc13d8281000601740258011002e06c419b83eb039d005e141803315e60a0414180330242000a008c0cf0b16001452383490142000409280748007033c141803304f60a04001858b049600140088039024a0284212815f0f5a0ccc2c7401184f60a0c01980030502162c0028a47059e1c2426f83530002201c05087ad075614542c78387108a03d41698063093e121424385450381001619b87ad001a000402b80748007033c14180330502005c00183e7066e1e5c3d681250071000e14180330502000c07883ca80070a0c01980170502033c13987530f2e00e4092835f07bd00061408011000a00342c484250002096c141801d0042009413d8002804b11cc09e820d134a002c11682c1072e19943338a3902d20a1c2f9402184b600040028011003a003414180330b121094005840f0822105c13d800301d608340b984df134a00ac068849d09360e344178051009e0e0401086650cce02d42e1805b0bce18c4305810505f212ec0c54021857e0a442a881050bcd00765a0800c802300140068589084a000412d82830066002c13d82810006083444a89a5011200744d386fb081e1a3c00b8010803b0034049820d00160074239868308e2093c16086650cce008414385f303f202f40c383b704b100860c181850a2217d4042401d801a162421282830066103c1c980d101d50016006800104b6002c146801d000a103c239888d026a022401e8821014e23ba002c00d050600cc1408589084a002c146827b000a03ac26f897f004225540f7803d1042029c32b86fd008600940448093053a02c2012c953045e24442ad401d800205bc140800d00161624212828d050600cc01e8821014e195c00e4001801a002c000828d00420a0403540218042009403e406b801a0a0c019800b0b121094000828d04f6110403580eb087a01ec04e821f055e0d2c3a2409d88561c2452389e70a1e287402681d080f7160448685bd056a2bb407b406b84b609ec000806b001a01ec2b18227072d01ee006825b04f616242128001001616041468283006601ac04e836508da137c4918147000a1104083807b03f60b2414481e303be16f42a88a6f0a2a14fc1aa8a470b45041e006800b00020a34224803c80f7116c193807a813b0a0c0198581088211dc09a82c709e614ac48680f70b7901ee2d385e70b960dec201866a80d7003414180330b1210940058581051a00142078411082e11ac23480eb09be00f41bc844900d607ec100892508b6145c10981050a9d01ae164828908c500164bd89a70df60224207837e800300342c4842504b609ec1418033001600041408003041a2694002868f12f6269c37d80170112103c008c01106920272002c00d020e162421285a5050600cc03580eb081e10f42158147050e169c00284d9148a01ec19840eb859e1c240dc8017002204a2035c1070506137c068800500d6051c4178393093a1f4a035c20d0a22169c2e085cd0bf60a1c32a837d0126104422a80eb016e021a002c1e10529000e01986df059a005c008839f013a08fc06b400184220014000800d04f60a0c01985a50502042c0b4816b045e04240838185030604c42b2812b09fa0c9428285010766000c26f8a4512ba01ac0dc40038002000c417854f0a2211a41b3862905bd04c61bd8379071e11540a381628257001400084030bda17042e98417028d) (q (ReplayFast.packedGroup 6 0x24dc0f4400d800605341ab81e7000e0cd4013873f014a0aec006838703d1009e1ab87130cf21c44002813d09be001c2d18515020204441c3871b13aa134c1f083e506de103407580f3012a0fac4818173004e1b8419f806300921f72013c09500a204dc09f8029004d00b60268112804f169c28885cb0c0e062c55a4007800e04f40ba891f01b5001e06d8027000e000c38980031602065c016402f84ba053a016c13d02ea007c05e80050a3a00b40ac82e2805b13c40c8830b07820f8c0218889034a0bd447d80e2800f036c09e801f017a05d428e800504a6128424587d300a207b4106884d147e026404981ff000e174430585f7031607ca015c25d069d009e00f80258962001200fc005001300240a64015841e071a002c01f004a00543468005027a05d412e80bd0a3a03a2012c005021a04f4002801502ea1c4433c801f00ea007405e851d123e1c4c0218a3f0c762554250805b09e20b4c16d84850916163438d80250dc206440d2828b098d00963e980930175007e0a6801585020012007c04d02f20d12002c00300ea003c00e801f004e005437080550e7e051c01b80050662125c0cf4015804e04f40a68075004a0052013c13d029a007c243800f003a137c07785a30a2a07a424f82d3014a211200fc14d00ea005409e801f004e1b8412e873f096e087c02e80a7063d009e012814c803f04f403a814d002a007c38d805b019e003c00e84df002603bc2d1851503d20e1c01384f100561b840c880a506220ea2015c14d09be095c09586f9042a0a6c0a080b305120a64015844100ce1a4a013c3f913a9007e0a68075002a003c00e813d003e050c01386e104ba025406980a70e7e087c02e831e804f053400f80258e2219e426f80950059007e06780ef0b4607a419b807d114a03ac068804d0252048402f8166802b003c00e8075027a1a3400a801f075a00bc18180310dc2028c013871307d2010c0918069004a018a013c13d090e0534009830506ce02a418684f50302009c0bc81a2806f015410f805d008e0302018c01d0f8a053426f84870f2608c41d683030e2219e4130800500621c4c1f48043006e145428b851b0b46103c40b81450362249406680a305c211ca01bc487029a20d424f816f05a60c7410e837501020b0c4a54031841a121c126842108f602a416b852d030a0ca431a859f0ac900be346801d0f8a053426f80e7000a028c40b894b0b462114430851505a60fa44dc871306ce00c40ed85570a9e292429e82030c2a198200fc68d002a1c6c3e2800f003a0f4c1c280a302f227541d38103102d0056007801d029a04f426f80ef0292168c28a81e9066e0e1c42282d3093e005400c8161006e03ac068822100d20482007c13d00ea003c00f402b8cf2016c01c852b014201bc07688b2801f0534388867904ba00ac007841911a612dc3f98a77137e05cc05f400f8cf21c440a6802b0dc20264104895304ba137c0208487005e1be4107834f039a05cc00789c30172159431e85d50c92099c306862b010e01e405682f8808319e4388814d00561b8404c820912a6097426f802f0df2083c1a78647039a05bc0b9814b0e26010438d837910ee013c05c84690892076c2f2404189e2064402a84cd06a214ac03d856f0aa207dc020806b018e091a017c21f02ba02740f480d68057026412e84df041a1f4c05780d4803f01d40a6813d0e2219e4346802b0dc20c2c1bc88d3003e1c4c021802f00961be4029804480d305e41204053845608a443b88b51069011604f813d029a137c107813d029a121c2b280b90e2219e41338053008a05cc3eb82d3009a0232029c093010e08bc053816f01be090407880f500c501162ce8068805f05e41e0402b829a137c3888679005600bc20c809b072e0e740af87d2805f1a3404f802b0d1a19e4388814d003e1c4c021802f0df2121c0a6825309be0834388867900a601141bc80b90aca16741328237016e01a63248069045a0822022c14d09be121c3c987130d1a1c4433c871b07ba011409a80e1014e08dc13281190aca0db40368941001d014e243820d02e606140b68263046901163bd84870f26003c05c85650b3a09942228649046e02d448e82ec805f01340bc80dd068a252c0768108805719e4388814d0d1a007c389802b0832234c04d839d025a1c6a015c68d013e1a340b186f90cf21c440a684df04a6083400f871309e2010c0158135005e05e40d081f707d60454022871b06f202e402981e105961554236825880a7137c0a8836d09e6155c295853d0a36132432d82f5118a1752017c1350cf21c440a684df0d1a094c106801f0e26060430f88b1046a0f7408b829904ca1c6c0a88379016e0db403680b90436155c28d80ba805719e4388814d0d1a007c389802f02f200aa017c68d0cf21c440a68253041a007c389804303ee0fac08a80f5005e08dc458829904ca011438d837911a2086c17d404587ba030a017c14d0d1a1dec33c871104a6083400f8713014e03841ee871b06f2101c05b80b90176171416585e30bc2170c48e8045005e01ca015c14d0ef613c40218253041a19e402981a1030222c411a80a704ca00ac38d8379080e1a62015c3dd05fa0c8c03f80e0803f137c16c81ef138200ac01881731496230432685db003d058e04f80e701da168c0f4804d0211039e19b80e680ff) (ReplayFast.packedGroup 6 0x3ac00783030e36001c0088712800f004c00083790cf21c4426c8006802300242d18025013e002408380f106ea00ca007c07d07121032003c2f7159e0d9c21083430892114c16a4005800e00140bc804f0026026c2d1840f019200441ce4007802605e402780070272234c2d1840f01da0044437400780120004009800d0cf21c4426c84b1001e026c20c88d3072e2234491830b0abe001c3c9818502aa22c2007c013001212c40bc804f0b46103c076801f0076003c169839510de0ddc38d803d044200aa009c01d0017002c1c5835701b6012a005c003021a002400080470602004c00c83670096103c40b812708e2017422082d30742002c08540198012011c389400d819e0022005c0590f51002600180130e460cd4005800900e9002e00080130e46136434687110012002c00e800d0286025c246841b083221c44a980d3088a047c098400d801600743468009001a000400987230cf21c4404c895304fa1be400c86e100aa087c0ae80c100d21104207847108e600a409d80c48033000426c809912a600643e980af03761eea006c00b003a1a3404c804b081e00b4076400b8d1a002c14281430096103c40b887100a61c4a005c10d00c5002600582850012002c2c482e3012a003400e804b024e103c33b802d873a0b4c02e400d8012162402781270575002e00080090a6600b42c482e3005e00740058711013200a413e840f0df2005416685a3024e087c03383c9001a04ca017c10d005b00242c48127000900ae02c85728053000426c861b0fe5005600084d905450006009800080230b4c01d4001802a017c0008075000200440264027820a019a008c06102b6007402b80430e260a141ad84e504a6015c38880f70b46145403381f500a203ac008815703cd0046129820d013200ac008817109d900660df87d28003000400c873300990066000804d050a011400c89c7005200b200cc5a3006a03ac0138018805b01040164001824e0184000810f0cf21b8402d8041009a0114021871309ca0d9c01781bd0b8e00fc295829680870104024403f841a0144152854f0a56010c0c082350472047413e82a68033006401f40698b4600c4012833080cf0094014833080c703bc0254061821a013202fc0030e450016030800480bb023c00240538c5e0012027c31b000901361d9800480970b3c0024007800e05da024c5930009011e19c8004808b13ac00240438b9e0012020c491000900fe2d7800480771ecc0024037901a001201ac9e5000900ce41f800480632534002402f8aee0012016c8c7000900a628f8004804f05f400240258a460012011c4ab000900862568004803f124c002401789ee001200ac2ad0009001e24c8005800a00240128006801b0a244964007803e0034003801c80230f2401a4007802e001c07b8011066a04bc0924011800e005c07b80270022079c0978023011200b2008c005001a008401386e1000e005c07b86790e22004401486f9043e0cfc00a80f9007600cc59a8272802b04f400380150c8d00a6002800d0042026409e84df002e1c441e48679041e0a7c4b9834f0c8e00d40b98a5b106226ea008c005001a008404c80270dc204f426f8007002e19e43888135002222840ea833f0df2083c4b98647039a02aa013c01701ee001c0178027024a079a013c005027a137c0068021041a19e438880990c8e296c01482db0866009a017c005027a137c0068021041a19e43888017026a04bc00882e303aa02641a78647114205cc52480828053005c002813d013200bc10683c90195009e09e8a7709be00c43f94017800a00a4013800d003a04f40108007021e005c04d88630e26010c034803e8053009c002800d004219e4388801d027a026c26f8023041a1f4c0148199006e248c0184037800a04f42cb837b04461592014c005001a008409e801d004e137c04d802304fe08343e986790e22001c20a841d01f600a4018837d010e029c05a80b70e360f6429d803701220144389806f09e2152c17e852b0ada131201bc13d093a2702018c13d02e6001452585cb0c921934297830712a2153c03885ea8053083409e84df000a003401086790e2200742438533103e1e4c014837d00ee021c2ca80b5046602dc2ea89750b6500a609e848702e6001c0028a4b0c9218443268595035614e2011c005027a00340108711003a001c370830b10c61c4c021803f040a063412081a502de13c41178023103d009e002800d004219e4388801d027a001c1718097066a137c13f86f90052054c07c890314b605cc24d82db01b21b8419f8027032200dc20a838d0062089407e83d50aca1c6c2ca808a806f19e4388892310ee10cc324871b09fa02c42664031800a0034010813d003a1c4433c82e3066a137c0148153012e240c0b980d90dc2009c0c880f909e2296c16d849b082a0e3411280ff0aca029c2ca86490aa602b438d4027827a003400e800500421c4433c82e3066a137c0148153012e240c0b980d914b603e4299881f004e0aa42a7855107aa270c03881d70e3617bc07f40298a36145c32385630422084c4e184150c91009e09e800509be025c299881f10960bd4011834f0c8e05cc52d854f05520b4c1b180fd062a0c72011c55d0422084c49681df004500360068003000e0d5c2d181e9070e0fc2006c00d00060d5c1ac85a3000e))) (q (ReplayFast.packedGroup 2 0x162414284b104fa1be4003840f01da168400f800d0e3621dc437808905a600ec01b802303361c4c1fa80e505ee23ea006c001001a007c33c84d900b2003c389836710e2114c2e38471023614ac22081510a2600e403281b30109003e00f8017006e006c0104007800213642d180310a2a0094152894b07fa) (q (ReplayFast.packedGroup 1 0x4004800d025e03dc00586e10c021c4c04f86b2801b002409780f7061601d4005c0010a662a0c37c80150b4602240134007800a002c00480010026) (ReplayFast.packedGroup 0 0x1814d0006001c002828500ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484983 : (runProg 6 (evenMask 217) (s2484983,get4 s2484983 0) p2484983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h30 h44 h56 h58 h59 h64 h66 h84 h92 h96 h122 h125 h126 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2484983 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 Z1202 56),(R u37 Z2284 37),Z3475⟩,⟨(R u71 Z370 71),(R u30 (R u26 Z1511 26) 30),(R u128 Z2481 128),Z3925⟩,⟨(R u30 Z671 30),(R (R Z1814 u67 67) u97 97),(R u37 Z2708 37),Z4055⟩,⟨Z917,(R u57 Z2080 57),(R u121 Z3038 121),Z4159⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1282 u73 73) u81 81) u90 90),(R Z2354 u62 62),Z3612⟩,⟨Z479,Z1569,(R (R Z2563 u58 58) u178 178),Z3957⟩,⟨(R u7 Z725 7),Z1868,(R u126 Z2788 126),(R Z4074 u96 96)⟩,⟨(R u84 Z1019 84),Z2154,(R u128 (R u126 Z3198 126) 128),(R u84 Z1019 84)⟩⟩,⟨⟨(R u84 Z186 84),Z1384,Z2382,Z3690⟩,⟨Z525,(R u30 Z1609 30),(R (R Z2619 u59 59) u179 179),Z3979⟩,⟨Z770,(R u101 Z1932 101),Z2847,Z4113⟩,⟨Z1103,Z2217,(R u128 (R u126 Z3293 126) 128),Z1103⟩⟩,⟨⟨(R u71 Z330 71),Z1447,Z2430,Z3825⟩,⟨Z594,(R Z1737 u2 2),(R u56 Z2659 56),(R Z4035 u96 96)⟩,⟨Z799,(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57),Z4134⟩,⟨(R u7 Z1148 7),Z2260,Z3359,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z1232 u96 96) u120 120),(R u101 Z2313 101),Z3503⟩,⟨Z440,Z1553,(R u57 Z2493 57),Z3943⟩,⟨Z691,Z1822,(R u101 Z2729 101),Z4059⟩,⟨(R Z938 u20 20),(R u121 Z2102 121),Z3052,(R Z938 u20 20)⟩⟩,⟨⟨Z159,(R u30 (R u26 Z1299 26) 30),Z2362,Z3635⟩,⟨Z494,Z1579,Z2579,Z3964⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R Z2802 u120 120),Z4085⟩,⟨Z1023,(R Z2168 u122 122),Z3227,Z1023⟩⟩,⟨⟨(R u66 Z285 66),(R Z1391 u92 92),Z2389,Z3743⟩,⟨(R (R Z540 u67 67) u73 73),(R (R Z1631 u64 64) u160 160),Z2643,Z4003⟩,⟨Z775,(R u101 Z1937 101),(R u56 Z2862 56),Z4117⟩,⟨Z1112,Z2221,Z3318,Z1112⟩⟩,⟨⟨(R u7 Z340 7),Z1484,Z2437,Z3869⟩,⟨(R Z598 u92 92),(R u66 Z1753 66),Z2676,Z4040⟩,⟨(R u1 Z814 1),Z2029,(R u121 Z2937 121),Z4140⟩,⟨(R u71 Z1165 71),Z2264,Z3385,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u57 (R u26 Z1244 26) 57),Z2330,Z3521⟩,⟨Z447,Z1559,(R u121 Z2516 121),Z3948⟩,⟨(R Z703 u94 94),Z1846,(R u101 Z2745 101),(R Z4065 u96 96)⟩,⟨(R u84 Z952 84),Z2126,(R u128 Z3095 128),(R u84 Z952 84)⟩⟩,⟨⟨(R u66 Z178 66),Z1341,(R u126 Z2369 126),Z3651⟩,⟨Z500,Z1594,(R Z2591 u122 122),Z3969⟩,⟨(R u71 Z749 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u56 Z2810 56),Z4103⟩,⟨Z1058,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1058⟩⟩,⟨⟨(R u66 Z292 66),(R u26 Z1397 26),Z2404,Z3752⟩,⟨Z557,(R u37 (R u1 Z1678 1) 37),Z2647,Z4008⟩,⟨Z779,Z1958,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4121⟩,⟨(R Z1127 u94 94),Z2252,Z3323,(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1495 u94 94) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3897⟩,⟨Z635,(R u66 Z1758 66),(R u84 Z2683 84),Z4044⟩,⟨(R u26 Z869 26),Z2048,(R u121 Z2944 121),Z4146⟩,⟨(R u71 Z1172 71),Z2268,Z3412,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R u57 Z1251 57),Z2342,Z3601⟩,⟨(R u26 Z456 26),Z1564,Z2541,Z3952⟩,⟨(R u7 Z713 7),Z1858,(R u56 Z2757 56),(R Z4070 u96 96)⟩,⟨(R u84 Z1002 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R u84 Z1002 84)⟩⟩,⟨⟨(R u66 Z182 66),(R (R Z1365 u59 59) u155 155),Z2373,Z3666⟩,⟨Z512,(R Z1603 u96 96),Z2613,Z3973⟩,⟨Z764,(R u37 Z1908 37),Z2817,Z4107⟩,⟨Z1076,Z2201,(R u128 Z3245 128),Z1076⟩⟩,⟨⟨(R u7 Z314 7),(R u26 Z1406 26),Z2420,Z3757⟩,⟨(R (R Z572 u44 44) u140 140),Z1726,(R u56 Z2652 56),Z4012⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57),Z4130⟩,⟨(R u7 Z1137 7),Z2256,Z3328,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1499 u125 125),(R u128 Z2467 128),(R Z3909 u96 96)⟩,⟨Z652,Z1787,(R u84 Z2693 84),(R Z4050 u96 96)⟩,⟨(R u84 (R u66 Z902 66) 84),(R u57 Z2067 57),(R u121 Z3028 121),Z4152⟩,⟨(R u56 Z1186 56),Z2274,Z3430,(R u56 Z1186 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1203 u20 20),(R u37 Z2290 37),Z3488⟩,⟨Z386,(R u30 (R u26 Z1512 26) 30),Z2483,Z3937⟩,⟨Z679,(R (R Z1817 u67 67) u97 97),(R u37 Z2712 37),Z4056⟩,⟨Z928,Z2086,(R u121 Z3039 121),Z4161⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u26 Z1291 26),Z2356,Z3613⟩,⟨(R u66 Z481 66),Z1571,(R (R Z2565 u58 58) u178 178),Z3959⟩,⟨(R u71 Z736 71),Z1869,(R u126 Z2796 126),(R Z4076 u96 96)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z2164 u122 122),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1388 u92 92),Z2383,Z3691⟩,⟨Z526,Z1611,Z2633,Z4000⟩,⟨Z771,(R u101 Z1933 101),Z2850,Z4114⟩,⟨Z1105,Z2218,(R u128 (R u126 Z3302 126) 128),Z1105⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u30 Z1449 30),Z2432,Z3854⟩,⟨(R Z595 u92 92),Z1749,Z2661,Z4036⟩,⟨Z802,Z2011,(R u57 Z2928 57),Z4135⟩,⟨(R u7 Z1149 7),Z2261,Z3380,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1235,(R u101 Z2317 101),Z3505⟩,⟨Z441,Z1554,(R u57 Z2497 57),Z3944⟩,⟨(R Z699 u94 94),(R (R Z1839 u44 44) u164 164),(R u101 Z2732 101),Z4060⟩,⟨(R Z940 u20 20),Z2117,(R u128 Z3083 128),(R Z940 u20 20)⟩⟩,⟨⟨(R (R Z162 u2 2) u20 20),(R u30 (R u26 Z1300 26) 30),(R u126 Z2365 126),Z3644⟩,⟨Z496,Z1590,(R Z2588 u122 122),(R Z3965 u96 96)⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),Z2806,Z4087⟩,⟨(R Z1044 u5 5),(R Z2169 u122 122),Z3231,(R Z1044 u5 5)⟩⟩,⟨⟨Z287,(R Z1392 u92 92),Z2392,Z3745⟩,⟨(R (R Z541 u67 67) u73 73),(R u37 (R u1 Z1666 1) 37),Z2644,Z4005⟩,⟨Z776,(R u101 Z1939 101),(R u56 Z2863 56),Z4118⟩,⟨(R Z1123 u94 94),Z2222,Z3319,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z1485,Z2439,Z3870⟩,⟨(R Z623 u5 5),(R u66 Z1754 66),(R u84 Z2677 84),Z4041⟩,⟨(R u1 Z827 1),(R u56 Z2030 56),(R u121 Z2938 121),Z4141⟩,⟨(R u71 Z1167 71),Z2265,Z3386,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u57 (R u26 Z1245 26) 57),Z2333,Z3545⟩,⟨(R u26 Z450 26),Z1560,(R u121 Z2519 121),Z3949⟩,⟨(R Z704 u94 94),Z1852,(R Z2748 u125 125),(R Z4067 u96 96)⟩,⟨(R (R Z969 u67 67) u81 81),Z2135,(R (R Z3102 u92 92) u122 122),(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u84 (R u66 Z179 66) 84),Z1358,Z2370,Z3661⟩,⟨Z503,Z1595,(R Z2592 u122 122),Z3970⟩,⟨(R u71 Z751 71),Z1905,(R u56 Z2811 56),Z4104⟩,⟨Z1064,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1064⟩⟩,⟨⟨Z293,(R u26 Z1398 26),Z2406,Z3753⟩,⟨(R (R Z569 u44 44) u140 140),Z1712,(R u56 Z2648 56),Z4009⟩,⟨Z780,(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4123⟩,⟨(R Z1128 u94 94),Z2253,Z3324,(R Z1128 u94 94)⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1496 u94 94) u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3901⟩,⟨Z641,(R Z1759 u97 97),Z2687,Z4045⟩,⟨(R u26 Z873 26),Z2055,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4147⟩,⟨(R u71 Z1174 71),Z2269,Z3424,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u57 Z1253 57),Z2344,Z3602⟩,⟨(R u26 Z459 26),Z1565,Z2551,Z3953⟩,⟨(R u7 Z714 7),Z1865,(R u56 Z2765 56),(R Z4071 u96 96)⟩,⟨(R u84 Z1012 84),(R (R Z2142 u58 58) u170 170),(R u57 Z3123 57),(R u84 Z1012 84)⟩⟩,⟨⟨(R u84 (R u66 Z183 66) 84),(R (R Z1366 u59 59) u155 155),(R u126 Z2374 126),Z3668⟩,⟨Z514,(R Z1604 u96 96),(R (R Z2615 u59 59) u179 179),Z3974⟩,⟨Z765,(R u37 Z1910 37),Z2824,Z4108⟩,⟨(R u30 Z1087 30),Z2203,(R u128 Z3246 128),(R u30 Z1087 30)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u26 Z1407 26),Z2421,Z3820⟩,⟨Z579,Z1729,(R u56 Z2653 56),Z4014⟩,⟨Z791,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57),Z4131⟩,⟨(R u7 Z1139 7),Z2257,Z3351,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z367 71),(R u30 (R u26 Z1501 26) 30),(R u128 Z2473 128),Z3918⟩,⟨(R u30 Z662 30),Z1788,(R Z2694 u120 120),Z4051⟩,⟨(R u84 Z903 84),(R u57 Z2070 57),(R u121 Z3029 121),Z4153⟩,⟨(R u56 Z1191 56),Z2275,Z3443,(R u56 Z1191 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u84 Z1209 84),(R u101 Z2304 101),Z3500⟩,⟨(R u1 Z389 1),(R u30 (R u26 Z1517 26) 30),Z2488,Z3939⟩,⟨Z680,Z1818,(R u37 Z2714 37),Z4057⟩,⟨Z932,(R u121 Z2093 121),(R u121 Z3040 121),Z4166⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u30 (R u26 Z1293 26) 30),(R u126 Z2358 126),Z3632⟩,⟨(R u66 Z484 66),Z1572,(R (R Z2567 u58 58) u178 178),Z3961⟩,⟨(R u71 Z739 71),(R u37 Z1876 37),(R u126 Z2797 126),(R Z4078 u96 96)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z2166 u122 122),Z3211,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R Z1389 u92 92),Z2385,Z3703⟩,⟨Z529,(R u30 Z1617 30),Z2641,Z4001⟩,⟨Z773,(R u101 Z1934 101),(R Z2855 u120 120),Z4115⟩,⟨Z1106,Z2219,(R u128 (R (R Z3315 u96 96) u120 120) 128),Z1106⟩⟩,⟨⟨Z334,(R u30 Z1451 30),Z2433,Z3866⟩,⟨(R Z596 u92 92),(R u66 Z1751 66),(R u56 Z2664 56),Z4038⟩,⟨(R Z808 u96 96),(R u56 Z2025 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4137⟩,⟨(R u71 Z1161 71),Z2262,Z3382,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u57 (R u26 Z1239 26) 57),(R Z2325 u125 125),Z3506⟩,⟨(R u26 Z443 26),Z1557,(R u57 Z2499 57),(R Z3945 u96 96)⟩,⟨(R Z701 u94 94),(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101),Z4062⟩,⟨(R u84 Z948 84),Z2122,(R u128 Z3084 128),(R u84 Z948 84)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R u30 (R u26 Z1305 26) 30),(R u126 Z2367 126),Z3645⟩,⟨Z497,Z1591,(R Z2589 u122 122),Z3966⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),(R u56 Z2807 56),Z4089⟩,⟨(R Z1047 u5 5),Z2170,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1047 u5 5)⟩⟩,⟨⟨(R u66 Z290 66),Z1393,Z2394,Z3746⟩,⟨(R (R Z545 u67 67) u73 73),(R u37 (R u1 Z1672 1) 37),Z2645,Z4006⟩,⟨Z777,(R u101 Z1941 101),(R u56 Z2869 56),Z4119⟩,⟨(R Z1124 u94 94),Z2250,Z3321,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),Z1487,Z2444,Z3871⟩,⟨Z628,Z1755,Z2681,Z4042⟩,⟨(R Z833 u145 145),(R u56 Z2031 56),(R u121 Z2942 121),Z4142⟩,⟨(R u71 Z1169 71),Z2266,Z3388,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u57 Z1248 57),Z2336,Z3551⟩,⟨(R u26 Z452 26),Z1562,(R u121 Z2525 121),Z3950⟩,⟨Z705,Z1853,Z2753,(R Z4068 u96 96)⟩,⟨(R u84 Z997 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3116 57),(R u84 Z997 84)⟩⟩,⟨⟨(R u66 Z180 66),(R (R Z1363 u59 59) u155 155),(R u126 Z2371 126),Z3663⟩,⟨Z505,Z1597,(R Z2593 u122 122),Z3971⟩,⟨Z758,(R u37 Z1906 37),(R u56 Z2813 56),Z4105⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u128 Z3243 128),(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z305 7),Z1401,Z2408,Z3754⟩,⟨(R (R Z570 u44 44) u140 140),Z1723,Z2649,Z4010⟩,⟨Z782,(R u37 (R u7 Z1971 7) 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4126⟩,⟨Z1129,Z2254,Z3325,Z1129⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1497 u94 94) u125 125),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3905⟩,⟨(R (R Z647 u69 69) u73 73),Z1765,(R u84 Z2688 84),Z4047⟩,⟨(R u26 Z882 26),(R Z2061 u120 120),(R u121 Z3026 121),Z4148⟩,⟨(R u71 Z1175 71),Z2270,Z3425,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R u57 Z1254 57),Z2347,Z3604⟩,⟨(R Z462 u2 2),Z1566,Z2560,Z3954⟩,⟨(R u7 Z722 7),Z1866,(R u56 Z2766 56),(R Z4072 u96 96)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3124 57),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u84 Z184 84),Z1378,(R u126 Z2375 126),Z3670⟩,⟨Z515,(R u30 Z1607 30),(R (R Z2616 u59 59) u179 179),Z3975⟩,⟨Z768,(R u37 Z1911 37),Z2832,Z4109⟩,⟨(R u30 Z1091 30),Z2205,(R Z3263 u125 125),(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z320 71),(R u26 Z1410 26),Z2424,Z3823⟩,⟨Z581,(R Z1734 u2 2),Z2655,Z4016⟩,⟨Z795,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57),Z4132⟩,⟨(R u7 Z1143 7),Z2258,Z3352,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z368 71),(R u30 (R u26 Z1505 26) 30),(R u128 Z2478 128),Z3921⟩,⟨(R u30 Z664 30),Z1799,Z2700,Z4053⟩,⟨(R u84 (R u66 Z906 66) 84),(R u57 Z2074 57),(R u121 Z3036 121),Z4155⟩,⟨(R u56 Z1197 56),Z2276,Z3469,(R u56 Z1197 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u84 Z1220 84),(R u101 Z2311 101),Z3501⟩,⟨(R Z410 u137 137),(R (R u30 Z1524 30) u62 62),(R u57 Z2490 57),Z3941⟩,⟨Z682,Z1819,(R Z2722 u181 181),Z4058⟩,⟨Z935,(R u121 Z2096 121),(R u121 Z3041 121),Z935⟩⟩,⟨⟨Z141,(R u30 (R u26 Z1294 26) 30),(R u126 Z2361 126),Z3633⟩,⟨Z493,Z1577,Z2573,Z3963⟩,⟨(R u71 Z740 71),(R u37 Z1885 37),(R u126 Z2799 126),Z4082⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z2167 u122 122),Z3225,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u66 Z284 66),(R Z1390 u92 92),Z2388,Z3742⟩,⟨Z538,(R u30 Z1620 30),Z2642,(R Z4002 u96 96)⟩,⟨Z774,(R u101 Z1936 101),(R Z2856 u120 120),Z4116⟩,⟨Z1109,Z2220,Z3317,Z1109⟩⟩,⟨⟨(R u7 Z339 7),(R u30 Z1457 30),Z2435,Z3868⟩,⟨(R Z597 u92 92),Z1752,Z2675,Z4039⟩,⟨(R Z809 u96 96),(R u56 Z2028 56),(R u121 Z2936 121),Z4139⟩,⟨(R u71 Z1163 71),Z2263,Z3384,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u57 (R u26 Z1242 26) 57),Z2329,Z3519⟩,⟨Z444,Z1558,(R u57 Z2503 57),Z3946⟩,⟨(R Z702 u94 94),(R (R Z1844 u44 44) u164 164),(R u101 Z2742 101),Z4064⟩,⟨(R u84 Z950 84),Z2124,Z3086,(R u84 Z950 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R (R (R u26 Z1312 26) u58 58) u154 154),Z2368,Z3649⟩,⟨Z499,Z1592,Z2590,Z3968⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R u56 Z2808 56),Z4101⟩,⟨Z1051,Z2188,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1051⟩⟩,⟨⟨(R u66 Z291 66),(R u26 Z1395 26),Z2401,Z3749⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),Z2646,Z4007⟩,⟨Z778,Z1957,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4120⟩,⟨(R Z1126 u94 94),Z2251,Z3322,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),Z1490,Z2450,Z3895⟩,⟨Z629,(R u66 Z1756 66),(R u84 Z2682 84),Z4043⟩,⟨Z864,Z2033,(R u121 Z2943 121),Z4144⟩,⟨(R u71 Z1171 71),Z2267,Z3390,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u57 Z1250 57),Z2340,Z3598⟩,⟨Z453,Z1563,(R (R Z2537 u81 81) u97 97),Z3951⟩,⟨(R u7 Z710 7),Z1856,(R u56 Z2754 56),(R Z4069 u96 96)⟩,⟨(R u84 Z999 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R u84 Z999 84)⟩⟩,⟨⟨(R u84 (R u66 Z181 66) 84),(R (R Z1364 u59 59) u155 155),(R u126 Z2372 126),Z3665⟩,⟨Z509,Z1598,Z2594,Z3972⟩,⟨Z759,(R u37 Z1907 37),(R u56 Z2815 56),Z4106⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z3244 128),(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R u7 Z306 7),Z1404,Z2409,Z3756⟩,⟨(R (R Z571 u44 44) u140 140),Z1724,Z2650,Z4011⟩,⟨Z785,(R u37 (R u7 Z1973 7) 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4127⟩,⟨(R u7 Z1135 7),Z2255,Z3327,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1498 u94 94) u125 125),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨(R (R Z651 u69 69) u73 73),Z1773,(R u84 Z2689 84),Z4049⟩,⟨(R (R Z887 u2 2) u20 20),Z2064,(R u121 Z3027 121),Z4150⟩,⟨Z1182,Z2272,Z3427,Z1182⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1274 121),(R Z2353 u62 62),Z3610⟩,⟨(R u66 Z477 66),Z1568,(R (R Z2562 u58 58) u178 178),Z3955⟩,⟨(R u7 Z723 7),Z1867,(R u126 Z2784 126),(R Z4073 u96 96)⟩,⟨(R (R u84 Z1018 84) u92 92),Z2144,(R Z3129 u62 62),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨Z185,Z1381,Z2377,Z3689⟩,⟨Z519,(R u30 Z1608 30),(R (R Z2618 u59 59) u179 179),Z3977⟩,⟨Z769,(R u37 Z1913 37),Z2843,Z4111⟩,⟨(R u30 Z1094 30),Z2214,(R u128 (R u126 Z3291 126) 128),(R u30 Z1094 30)⟩⟩,⟨⟨(R u71 Z321 71),Z1413,Z2427,Z3824⟩,⟨(R Z593 u92 92),(R Z1735 u2 2),(R u56 Z2658 56),Z4034⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57),Z4133⟩,⟨(R u7 Z1146 7),Z2259,Z3353,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u30 (R u26 Z1506 26) 30),(R u128 Z2480 128),Z3923⟩,⟨(R u30 Z668 30),(R (R Z1813 u67 67) u97 97),(R u37 Z2703 37),Z4054⟩,⟨(R u66 Z909 66),(R u57 Z2076 57),(R u121 Z3037 121),Z4157⟩,⟨(R u56 Z1198 56),(R u37 Z2278 37),Z3470,(R u56 Z1198 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484983 ok2484983)
