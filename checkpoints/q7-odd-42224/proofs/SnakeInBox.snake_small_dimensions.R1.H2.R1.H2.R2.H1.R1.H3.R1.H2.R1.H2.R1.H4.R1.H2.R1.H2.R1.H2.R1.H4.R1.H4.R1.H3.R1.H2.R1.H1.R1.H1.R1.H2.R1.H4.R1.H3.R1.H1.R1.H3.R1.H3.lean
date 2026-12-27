import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s2420920 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 6510288981) (lf 17249050865)) (node (lf 918828891648401540) (lf 12752142506) (lf 9371954918370892693662) (lf 3293515)) (node (lf 1237015) (lf 8486430125394151096454) (lf 827433) (lf 10201194520)) (node (lf 14966579355) (lf 123709085556937) (lf 508967238280806448) (lf 16912449603))) (node (node (lf 4630814725) (lf 792728653582860428) (lf 119311307448473) (lf 3227913)) (node (lf 5435957261) (lf 17114325151) (lf 7181475939) (lf 3318163)) (node (lf 396334361072549908) (lf 647245) (lf 1941613) (lf 116558702215196)) (node (lf 6644097059) (lf 5839151123) (lf 2023651) (lf 15033172047))) (node (node (lf 1122439) (lf 16040452263) (lf 68725718605909) (lf 3178785)) (node (lf 10134659219) (lf 1630403) (lf 134706081079493) (lf 10469212167)) (node (lf 1270064574955216914) (lf 1053962173398220994) (lf 139104396091597) (lf 125355600674856)) (node (lf 125905424130211) (lf 119311307415701) (lf 8389615707) (lf 138552693194836))) (node (node (lf 110511187435657) (lf 11879653521) (lf 69825498701855) (lf 3277119)) (node (lf 5704458261) (lf 125908377215173) (lf 1108016365720846534) (lf 15033171975)) (node (lf 86321998758028) (lf 663631) (lf 69826438324327) (lf 16912842876)) (node (lf 127005338443943) (lf 8191327264458147414166) (lf 69827176546398) (lf 138553901154406)))) (node (node (node (lf 1335429) (lf 11611234467) (lf 6510288969) (lf 3162371)) (node (lf 9961593105864873607174) (lf 1024029) (lf 53332689952801) (lf 3227987)) (node (lf 5838659603) (lf 4899528773) (lf 7583899689) (lf 123155503644696)) (node (lf 999903581552459926) (lf 123709085524113) (lf 1085498367919390896) (lf 13893173320))) (node (node (lf 10000375941) (lf 1062944631225090188) (lf 977398781112287384) (lf 3244303)) (node (lf 5436088337) (lf 12752191664) (lf 15772459235) (lf 3228009)) (node (lf 101715094462613) (lf 876623) (lf 68727060930637) (lf 126454307012636)) (node (lf 11476983971) (lf 14295916691) (lf 1859763) (lf 15436734566))) (node (node (lf 1122313) (lf 1369155862660448272) (lf 68725987057741) (lf 3211559)) (node (lf 12013723795) (lf 46734412161093) (lf 1062975421309026468) (lf 1409159)) (node (lf 120407060603027) (lf 7315529805) (lf 139104127590573) (lf 139649252048936)) (node (lf 125905424130181) (lf 9002984002601856041108) (lf 8389615725) (lf 131955757547606))) (node (node (lf 7379382255801213173892) (lf 1466531) (lf 123710025195735) (lf 3227973)) (node (lf 86321931657363) (lf 117111747289221) (lf 1108016365720617126) (lf 15436144742)) (node (lf 10537304204) (lf 1712335) (lf 140203907735787) (lf 1695939)) (node (lf 22542605918217) (lf 9076798001593970114710) (lf 141304358887647) (lf 139654889193596)))) (node (node (node (lf 1335443) (lf 15771984035) (lf 123709622509781) (lf 3227907)) (node (lf 1695889) (lf 8523341855) (lf 436899747296051232) (lf 3195229)) (node (lf 118207768879251) (lf 3246987285079943315464) (lf 7449976939) (lf 138548666662936)) (node (lf 53328528777241) (lf 8265082710607389065360) (lf 1007715) (lf 125357748158536))) (node (node (lf 13221666949) (lf 7449600047) (lf 6376104027) (lf 3178773)) (node (lf 11879456905) (lf 140750240546992) (lf 8634112179769926238370) (lf 3244399)) (node (lf 828746454143238280) (lf 1679555) (lf 139104396091627) (lf 11544100904)) (node (lf 1351717) (lf 1744981) (lf 16980549845) (lf 16913129596))) (node (node (lf 40134926082057) (lf 132503030849705) (lf 68725718556701) (lf 3178801)) (node (lf 1220629) (lf 55531042086981) (lf 1892455) (lf 13422878792)) (node (lf 14698111123) (lf 3984911095072614285324) (lf 9298240007368016167084) (lf 1409103)) (node (lf 1368103) (lf 47834326425623) (lf 140754468897004) (lf 131956428636256))) (node (node (lf 95117487743109) (lf 4228177943) (lf 123710025162911) (lf 3227975)) (node (lf 117108525703317) (lf 8412634141899923931268) (lf 925799) (lf 16912539772)) (node (lf 6375612447) (lf 1712209) (lf 140203907735727) (lf 14362894422)) (node (lf 101716168335497) (lf 5973401685) (lf 1153061708313116862) (lf 101716168335497)))) (node (node (node (lf 1089541) (lf 95119232770189) (lf 123709622509721) (lf 3293443)) (node (lf 1695903) (lf 2089151) (lf 140752589668560) (lf 3211615)) (node (lf 963857191810515078) (lf 936859236700815496) (lf 15906726115) (lf 13087506460)) (node (lf 10625756950164884652048) (lf 5839167571) (lf 2023669) (lf 14227767375))) (node (node (lf 73735) (lf 11745452199) (lf 122060489244826) (lf 3162395)) (node (lf 1543675923) (lf 581699) (lf 7315693605) (lf 3252619)) (node (lf 972878684850667656) (lf 1925327) (lf 139104127639725) (lf 13892911144)) (node (lf 6778331173) (lf 414379549934632980) (lf 16577781975) (lf 123159530176596))) (node (node (lf 92919001325701) (lf 132503030833321) (lf 53332690034775) (lf 3277117)) (node (lf 1946361877) (lf 97926681079912863791333380) (lf 61029808365639) (lf 14227767303)) (node (lf 6241394717) (lf 15906480325) (lf 1957999) (lf 15033794656)) (node (lf 6912532515) (lf 423386749323493398) (lf 16980541676) (lf 131956697071716))) (node (node (lf 95118293049477) (lf 12416524441) (lf 140202699612319) (lf 3162443)) (node (lf 954848893111279762) (lf 98531217785703672605851654) (lf 843817) (lf 11543969816)) (node (lf 6375858207) (lf 62128917192777) (lf 9372026984762365821102) (lf 15302418532)) (node (lf 792726454291169416) (lf 53332287348761) (lf 141304358904033) (lf 792726454291169416))))) (node (node (node (node (lf 9518817198302440767492) (lf 58827026554915) (lf 53332287332377) (lf 17249050849)) (node (lf 647185) (lf 12752142490) (lf 9371950412022486253726) (lf 3342667)) (node (lf 1677910035) (lf 8486466157489704943750) (lf 6778593321) (lf 13892780056)) (node (lf 12819095703) (lf 132506252353741) (lf 132507191877809) (lf 16913031292))) (node (node (lf 10000343173) (lf 1062946280693907620) (lf 123709622395033) (lf 3326217)) (node (lf 2214731785) (lf 17248542905) (lf 6778806307) (lf 3228003)) (node (lf 396330512580509704) (lf 745549) (lf 68727060930667) (lf 117658213859356)) (node (lf 441375855776923683) (lf 102157552558725185994768402) (lf 2023635) (lf 15034081376))) (node (node (lf 1237127) (lf 16040583343) (lf 53332555767885) (lf 3244321)) (node (lf 10403094675) (lf 1728707) (lf 130307497435301) (lf 10470088732)) (node (lf 10671595675) (lf 1679437) (lf 139104396091565) (lf 126455112319016)) (node (lf 125905692565667) (lf 1098997070630109380) (lf 8523833451) (lf 123159664394326))) (node (node (lf 110512261177481) (lf 16174686377) (lf 69825364451415) (lf 3350935)) (node (lf 5704491029) (lf 117111478853765) (lf 1108016365720846502) (lf 15033491552)) (node (lf 10537353364) (lf 647239) (lf 69826438324271) (lf 17047060606)) (node (lf 783718705347707014) (lf 9076798002144061571222) (lf 69827176546366) (lf 139653412798566)))) (node (node (node (lf 1597573) (lf 15772000427) (lf 53332287234073) (lf 3187075)) (node (lf 1187975) (lf 21207416860) (lf 436900847076180048) (lf 3277139)) (node (lf 5838725143) (lf 40136939708425) (lf 598057) (lf 125354526933016)) (node (lf 53328528793629) (lf 132505178546321) (lf 9445818464107209818288) (lf 116561655005256))) (node (node (lf 11074117765) (lf 1062946280693858444) (lf 1008925627905540248) (lf 3260687)) (node (lf 5436219409) (lf 140750240546992) (lf 15369789603) (lf 3244397)) (node (lf 101715094446217) (lf 876635) (lf 68726792429645) (lf 131951865233436)) (node (lf 12013854883) (lf 14698602707) (lf 1728691) (lf 16107044943))) (node (node (lf 40133852209157) (lf 97318524526761) (lf 53332555702301) (lf 3227943)) (node (lf 12013756563) (lf 55530505183301) (lf 1099004218327990436) (lf 1597447)) (node (lf 14698127515) (lf 6241755205) (lf 130307497500845) (lf 1409091)) (node (lf 125905692565637) (lf 1098995421161226388) (lf 8389615709) (lf 138552827412566))) (node (node (lf 7379454313395251101828) (lf 1466515) (lf 140202833862875) (lf 3260741)) (node (lf 117108257235091) (lf 125908377182341) (lf 9076870067985174806694) (lf 16107044871)) (node (lf 2214846491) (lf 1695943) (lf 132507192090799) (lf 14227767363)) (node (lf 2751782949) (lf 1777753) (lf 1153061708850118878) (lf 2751782949)))) (node (node (node (lf 1597587) (lf 1053937981860438178) (lf 119311441764553) (lf 3252619)) (node (lf 1302663) (lf 1432213954964602910) (lf 1153045214564909264) (lf 3277149)) (node (lf 118208171548823) (lf 119310502125765) (lf 7315742819) (lf 92369446043676)) (node (lf 53328528777233) (lf 8855378520966094717072) (lf 1007699) (lf 126457259802696))) (node (node (lf 13221798021) (lf 4058562945784431853606) (lf 4501428942933745877018) (lf 3211543)) (node (lf 14026940553) (lf 17181376688) (lf 1876069) (lf 3285391)) (node (lf 972861642219094152) (lf 1794253) (lf 132507057873069) (lf 13087604776)) (node (lf 2751766563) (lf 51132995624981) (lf 16443547861) (lf 17046683727))) (node (node (lf 79791760605864921497911300) (lf 16174686383) (lf 105181121531399715726917660) (lf 3326257)) (node (lf 1677893651) (lf 46734412128261) (lf 7449927751) (lf 1695751)) (node (lf 981871590655615122) (lf 14027432133) (lf 8855504637150434525356) (lf 1695916)) (node (lf 2751782947) (lf 423386749323591750) (lf 140754468897004) (lf 138553498501216))) (node (node (lf 95118293082253) (lf 507942) (lf 140202833862815) (lf 3260743)) (node (lf 117108257235077) (lf 8412670172895966150788) (lf 7584145481) (lf 17046757502)) (node (lf 2080595991) (lf 53331750395977) (lf 140203773485287) (lf 15033172035)) (node (lf 97318121808009) (lf 48934106603545) (lf 1148553160883421374) (lf 97318121808009)))) (node (node (node (lf 1409359877) (lf 130303739125901) (lf 119311441666201) (lf 3326211)) (node (lf 1695919) (lf 17114325167) (lf 140752589619408) (lf 3244383)) (node (lf 1253401) (lf 972888033719779464) (lf 15906726059) (lf 109961632350236)) (node (lf 1335331) (lf 6107603027) (lf 2007267) (lf 14228774996))) (node (node (lf 188423) (lf 12819226795) (lf 53332555817045) (lf 3195163)) (node (lf 1812127763) (lf 680003) (lf 6778560549) (lf 3187075)) (node (lf 972878684850651272) (lf 1794243) (lf 139104396091621) (lf 116559507521576)) (node (lf 6778298373) (lf 396363501956268052) (lf 139654554501334) (lf 125358553464916))) (node (node (lf 110511187370117) (lf 11879686289) (lf 69825498701915) (lf 3326269)) (node (lf 46731190542357) (lf 117111747322053) (lf 61029808365607) (lf 14228185172)) (node (lf 6241361941) (lf 13758931085) (lf 69826572574827) (lf 15302230116)) (node (lf 6912598055) (lf 135804653084887) (lf 2089087) (lf 138553766936676))) (node (node (lf 112710479093893) (lf 12416516248) (lf 140202699579551) (lf 3195211)) (node (lf 954846693886673028) (lf 98531217821735768159698950) (lf 6912811049) (lf 10201096216)) (node (lf 3468267126628559306774) (lf 53331750363153) (lf 9372022478413690945710) (lf 15436636262)) (node (lf 828755251310133384) (lf 5973401673) (lf 17249067249) (lf 828755251310133384))))) (node (node (node (node (lf 1106053) (lf 163834346455083) (lf 5973385289) (lf 17248952545)) (node (lf 647199) (lf 12752076954) (lf 1843297) (lf 3178833)) (node (lf 2080579607) (lf 1646665) (lf 925769) (lf 116558433779736)) (node (lf 14966579351) (lf 132505178579089) (lf 1153054011731837136) (lf 17047249022))) (node (node (lf 11074084997) (lf 8707655931444491223180) (lf 1008925627905638600) (lf 3162383)) (node (lf 5435957257) (lf 17248542897) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 396334361072549896) (lf 876621) (lf 68726792478821) (lf 123155772080156)) (node (lf 11208532131) (lf 14430150867) (lf 2023603) (lf 15301640271))) (node (node (lf 1368199) (lf 8781505959783715651750) (lf 68725987057749) (lf 3277089)) (node (lf 12013707411) (lf 1859779) (lf 1099008066820260036) (lf 11275395112)) (node (lf 120407194837147) (lf 5436448837) (lf 132507057627309) (lf 131952670539816)) (node (lf 95119098552453) (lf 972894631594852500) (lf 8523833435) (lf 125358687682646))) (node (node (lf 110512261243017) (lf 132503030800529) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 5704425477) (lf 125907571875973) (lf 1071983720075411622) (lf 15301640199)) (node (lf 10537353356) (lf 778319) (lf 110620845065368920025317422) (lf 1695811)) (node (lf 1035923583015338118) (lf 9076770979996205891734) (lf 69827176415294) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 11745452195) (lf 6510288921) (lf 3195139)) (node (lf 1302673) (lf 1564735) (lf 436900847076180000) (lf 3342675)) (node (lf 84023517438318590189256710) (lf 5436416071) (lf 13282160192310947151912) (lf 126454038577176)) (node (lf 53328528793625) (lf 132506252353681) (lf 1153054011731607728) (lf 117661166649416))) (node (node (lf 13221601413) (lf 4228243495) (lf 1008925627771322520) (lf 3293455)) (node (lf 9731940489) (lf 17181425848) (lf 15772475619) (lf 3309933)) (node (lf 119309428007061) (lf 12175328519692063703106) (lf 13429734148749317144652) (lf 138548935098396)) (node (lf 15235080355) (lf 14430134419) (lf 1108019663920054450) (lf 16107823216))) (node (node (lf 22541666230281) (lf 11879702701) (lf 68725987057693) (lf 3309863)) (node (lf 14161240211) (lf 55531042054213) (lf 9003074083391570215076) (lf 1105987)) (node (lf 10671579283) (lf 7315497029) (lf 139104127393965) (lf 1597612)) (node (lf 774711505958748292) (lf 1098997070629994644) (lf 8389501021) (lf 125359358771296))) (node (node (lf 1155085) (lf 303125) (lf 123710025195679) (lf 3342661)) (node (lf 117108525670547) (lf 8412670172896167502018) (lf 843877) (lf 16107233392)) (node (lf 2214846487) (lf 1827023) (lf 140203907735783) (lf 14228676692)) (node (lf 216195324652584968) (lf 53332287348821) (lf 1153061708850118846) (lf 216195324652584968)))) (node (node (node (lf 1597603) (lf 97318390292621) (lf 119311441764505) (lf 3260675)) (node (lf 1433735) (lf 1564847) (lf 123709958062288) (lf 3342685)) (node (lf 711652314142883974) (lf 110514274869385) (lf 7449960547) (lf 11544002588)) (node (lf 53328528744465) (lf 8855446076609906966672) (lf 811091) (lf 131954818023496))) (node (node (lf 7231862348606289805445) (lf 11879702695) (lf 14967070875) (lf 3227927)) (node (lf 936845489248239752) (lf 1597507) (lf 6778806309) (lf 3309935)) (node (lf 972878684850667668) (lf 1925325) (lf 139104127639781) (lf 109962437656616)) (node (lf 6778298403) (lf 46734814781461) (lf 17114783975) (lf 17047347326))) (node (node (lf 84122371432581) (lf 11879686313) (lf 105181121517887267174711324) (lf 3178813)) (node (lf 46730922074131) (lf 55531042021381) (lf 7449927719) (lf 1105999)) (node (lf 1286173) (lf 15906513101) (lf 9298240007368015970476) (lf 14228488276)) (node (lf 3154452519) (lf 423386749323591702) (lf 17181942004) (lf 139653010145376))) (node (node (lf 112710479126669) (lf 507926) (lf 140202699612375) (lf 3293511)) (node (lf 117108525670533) (lf 1630279) (lf 7584145449) (lf 85772107743256)) (node (lf 4228112407) (lf 62128917192781) (lf 140203773452463) (lf 15033983072)) (node (lf 6789194545579406164104) (lf 53332287348809) (lf 141304359002353) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 97318390243469) (lf 123709622493385) (lf 3350935)) (node (lf 927837191354318982) (lf 17114325151) (lf 1859683) (lf 3277151)) (node (lf 18143619768341) (lf 972891882211819656) (lf 16040943787) (lf 10469629980)) (node (lf 2617548835) (lf 5704933395) (lf 2007251) (lf 14362001487))) (node (node (lf 319495) (lf 16040452267) (lf 68725987057755) (lf 3244315)) (node (lf 5570224147) (lf 811075) (lf 59930162274341) (lf 3219847)) (node (lf 1269787) (lf 1925315) (lf 132507057823949) (lf 117659019165736)) (node (lf 10773348921001831055364) (lf 414379549934518292) (lf 8523849851) (lf 126458065109076))) (node (node (lf 110512261111941) (lf 16174686381) (lf 69825498701911) (lf 3211583)) (node (lf 1677893637) (lf 125907840344261) (lf 61029808136231) (lf 14362001415)) (node (lf 3394345040695296950284) (lf 15906480269) (lf 69826572574823) (lf 15436447846)) (node (lf 88859811084653856798556166) (lf 122609976533143) (lf 69827243663423) (lf 139653278580836))) (node (node (lf 112711552966797) (lf 12819194011) (lf 8265145767599913156766) (lf 3244363)) (node (lf 954848892909928580) (lf 127008023060679) (lf 925797) (lf 13087473688)) (node (lf 10671579287) (lf 62128917192721) (lf 1974385) (lf 16107044931)) (node (lf 828759099802173576) (lf 5973401625) (lf 17249067233) (lf 828759099802173576))))) (node (node (node (node (lf 1204357) (lf 11745468587) (lf 5973385241) (lf 1157564759124345056)) (node (lf 647215) (lf 11946770586) (lf 53332690051105) (lf 3342673)) (node (lf 5838675991) (lf 44535120453701) (lf 925737) (lf 117657945423896)) (node (lf 14966841503) (lf 132506252353737) (lf 1153054011731837104) (lf 13422420040))) (node (node (lf 13221568645) (lf 1062946280693907596) (lf 1008925627905638552) (lf 3211535)) (node (lf 3288604689) (lf 17248493745) (lf 15504023779) (lf 3342691)) (node (lf 396334361072533512) (lf 745551) (lf 68727060930661) (lf 125354795368476)) (node (lf 11476967587) (lf 14698586323) (lf 1859795) (lf 15302516836))) (node (node (lf 1630343) (lf 1369121227842846736) (lf 53332555767837) (lf 3178789)) (node (lf 10403111059) (lf 1613893) (lf 1099008066820260004) (lf 1409031)) (node (lf 10537361555) (lf 6241787981) (lf 139104127590605) (lf 138549740404776)) (node (lf 125905692598437) (lf 1098997070630109332) (lf 2072701) (lf 126458199326806))) (node (node (lf 6198790635083801870468) (lf 16174686353) (lf 105785658223678075989245982) (lf 3195205)) (node (lf 83418980732527781374738436) (lf 125908377247941) (lf 1108012517094375590) (lf 15301927012)) (node (lf 86321998758028) (lf 909391) (lf 132507192090855) (lf 1597519)) (node (lf 1384489) (lf 9076798002144061472918) (lf 69826371108926) (lf 139654083887216)))) (node (node (node (lf 1335431) (lf 15772016811) (lf 5973286937) (lf 3219847)) (node (lf 1433745) (lf 8523341871) (lf 436900846807679008) (lf 3178845)) (node (lf 87421443301523) (lf 44535120437257) (lf 1925227) (lf 131951596797976)) (node (lf 18143888220177) (lf 8855446076609906966728) (lf 1153054011597390000) (lf 123158724870216))) (node (node (lf 11074183301) (lf 7449468967) (lf 1794139) (lf 3326223)) (node (lf 14026940557) (lf 17181425840) (lf 15504007331) (lf 3211631)) (node (lf 119309428007049) (lf 1695949) (lf 132507057873125) (lf 139648446742556)) (node (lf 8338730055520019054755) (lf 14698569875) (lf 16980549861) (lf 16912449615))) (node (node (lf 40133852274697) (lf 11879702697) (lf 68725718556749) (lf 3195179)) (node (lf 7748434236364146507923) (lf 46734143692805) (lf 1099008066820014244) (lf 1597575)) (node (lf 14698143899) (lf 7315628109) (lf 9298240007368016167116) (lf 13423181896)) (node (lf 1026913085091496068) (lf 1761367) (lf 68727664902236) (lf 126458870415456))) (node (node (lf 86321394720901) (lf 294932) (lf 140202833862871) (lf 3211591)) (node (lf 86321931657349) (lf 7822338331541218279556) (lf 6913040425) (lf 16912449543)) (node (lf 4228128799) (lf 1958095) (lf 132507192058031) (lf 14362001475)) (node (lf 101716705222823) (lf 48934106603593) (lf 1153061708849987774) (lf 101716705222823)))) (node (node (node (lf 873787397950718084) (lf 130304007577771) (lf 123709622509769) (lf 3285391)) (node (lf 1433759) (lf 1564831) (lf 140752589668568) (lf 3162463)) (node (lf 963853893275631750) (lf 972891882211819716) (lf 16040960235) (lf 10469531676)) (node (lf 10625473221738958618640) (lf 1728595) (lf 8188084306) (lf 138551887888456))) (node (node (lf 1105927) (lf 12819243183) (lf 14698569883) (lf 3277079)) (node (lf 1204243) (lf 565315) (lf 59930162520133) (lf 3342703)) (node (lf 7969822186296669536392) (lf 1794255) (lf 130307900350637) (lf 11274936360)) (node (lf 2751766533) (lf 414379549934633028) (lf 17114783959) (lf 117661971955796))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 1826911) (lf 3244349)) (node (lf 5704425491) (lf 97926090784102505085681668) (lf 6912794663) (lf 1695879)) (node (lf 2214830101) (lf 14027432077) (lf 9298240007367613317292) (lf 14362706006)) (node (lf 6912548903) (lf 396364601467912214) (lf 17181941996) (lf 126459138850916))) (node (node (lf 112711552868493) (lf 311318) (lf 122610245099679) (lf 3342663)) (node (lf 702645114753925252) (lf 56630687899719) (lf 843849) (lf 92369177608216)) (node (lf 6375596055) (lf 53331750395921) (lf 8855513644349823500462) (lf 15301640259)) (node (lf 828759099802173604) (lf 6510288983) (lf 17249067261) (lf 828759099802173604)))) (node (node (node (lf 4630585349) (lf 130304007577765) (lf 123709622493337) (lf 3178761)) (node (lf 1187857) (lf 17114325167) (lf 6913040483) (lf 3293535)) (node (lf 18143619751945) (lf 972891882211803272) (lf 1071986469458690218) (lf 13892812828)) (node (lf 6644080675) (lf 6107619411) (lf 2007219) (lf 14362992726))) (node (node (lf 581639) (lf 12819226791) (lf 53332555816989) (lf 3326235)) (node (lf 369309464572100627) (lf 1614019) (lf 486444291670442020) (lf 10201653272)) (node (lf 1270064574955225115) (lf 1925339) (lf 132507057823917) (lf 123156577386536)) (node (lf 95119098552483) (lf 117112149942421) (lf 8389615723) (lf 131955623329876))) (node (node (lf 92919001391241) (lf 132503030833297) (lf 53332690001951) (lf 3244351)) (node (lf 46730922074117) (lf 112713432342661) (lf 495452590436827174) (lf 14362402902)) (node (lf 86322065875085) (lf 1695823) (lf 69826572574767) (lf 16107536496)) (node (lf 127004935774371) (lf 9076798002144061571270) (lf 69826438225983) (lf 131956831289446))) (node (node (lf 918820095555379332) (lf 12013887643) (lf 9371954918371161129118) (lf 3260747)) (node (lf 954848893111279748) (lf 7896134315035445444742) (lf 827465) (lf 109961363914776)) (node (lf 12819095707) (lf 101553901283135817486237712) (lf 7584211025) (lf 16107724912)) (node (lf 828759099802157192) (lf 53332287332425) (lf 141304224686305) (lf 828759099802157192))))))
set_option maxRecDepth 524288 in
private def p2420920 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3844a9889e92bb082c140495b8a4e173a4a9c5290a46254a4acc209002d255e29f84ce92ab145c28d89550bd9162e30282af051a21342f1838d0b15094e129891a92ab1694140495384de0ee40db81b3073a0e6c3fc460f8c1e0222129c29904a617ec44a8143050a0a0c2d2826911ee17b24a8c27905520a34426894f84e6017c0e881fc8c831904044494d89160c1c1e9494b8dbe115c1f04949894e16e4275494783aa23324a2c089032e190631286bb0c81250e29f81c7099d250620382890de924fe2678726927b17f448d493b80860104413493985121cba1f3c2890e550f861f085a307cd24de115851b044124d62dc82fd07cd24ce07083b8926307440eb88a70eb918c61498631011118ae359862a925f09ec154492d84ba2022495c401080e1c22494c1b90eb5243e48783bc924f1174475492590f2089a404c38b1011248e039816092430a3447586f310990bce15f82f2923f0a3415746698732244c2cb83b9069a12dc072852d05b219a4355491d85121c5248dc299055d221e0218041110e1afa48cc56d0b19245e13c82b2922b028c407491387320fc41db491190c60a02487c2c7099d24362c985ce921712dc2cb490982220f8a483c521099d13260e384a7099124160c1809c903716e417e84a709c20f9c2ac881a9023204428584f70e852046408873492071b1428586d0849f0984127490180be02d247fc36f06d21632158c2990561133e267859b099123f61cc83d691f7040422b83e291f3129c254857a91ef147410948f5837e082411048f3841206ba478c1b1037e0714137801701a223be0a3816291db0e7c22c83d291d716f42f248e980e605a2334c6b90cd1239e07080e3032d239603281fc91c7040c09146218d721882470c5b50ada138246fc5b5095e16b246ec59d0ba9236e1f283e7075611fa46cc2550555235e1e583c5074a10aa341c683065923562d384ea879b038409343c5878a16741e648d380ca0c6a468c4450771233e2c983b8919b041408187fe919706e413748c9820e09d2328c25b049a0272123c2470ca20222463c1910921162e2ac858a8817102c46046278c4e0222462c111019d230e1cc83b89177036c45d48c186f2124233ec67d065922fe07188bd888e0ffc16683bc9177064402881269173034445bc1b104dd22d603e8168916703841dd48b181c209ba457c5d70cff0d740b44617865a185c33f48ad80fa08aa455c051081e048a454c2e50995229e25385b905fa139a330c03b007a09da318c62b0d661982073c00301ce182435d8630914b0b9c1e148a3874e0f2a429c4a710a522862d981c905d6132a425c7250e3e1c641f588a310961c8c17e85b911421cac1c38317063a229445383410ace12b427048a785b60b743908727080e140437a80650e25229623483ab07bd22862dc82fd07d61c7c38c86c309fa141c3938713094e139c0ef81e1113a1c8420386f500ca0c7418d838905ca027400b8471075a0f7a425c8a30e321b0c1fe83f10dea1c84450872b09fa141c3938713094e16cc170884b0392132a451c72909e21cac450c3eb0e4a0e1c302849a84a3094404e489f8b7a173a44ec3a50fdf16cc3f7489b8a5e12a4262489981e60f2244bc05b05c60c6a44ac26704a6027233cc38b0139182e30586790659224e2ae845d0bcd224614184350be5090e28b8579048608f4140488f86d20dbc2c4488d857e0b14266488b830210d423f488987320f5243bc25510ed221e211813290f3081c43c423f847e07f2442c2e10989220e2fb85d291030bf41f4487f8cf60cb243ec21b02c906260a1818890f711bc2db85ee90f3050c04e4877837e07d243ac4450779213614a884c90e720d43e0487188ba1792437c269041a0a02436c5a7078d21ae1c38423093521a62fb82ad05430a6c150486783fa06940ff4865851a0a0a431c26b04d2005a430c2890e8d217e25384c490bb1524263485b86b2174242cc56d0bd919ce359867290af0bf42dc83e49097108417085b31096070400b80eb07520f22425c5b3109521562d9885385c2132a428c017109f0afc160831a909b0a5c04e484b85c220b4265424f849e0272424c2990505211e14c85ee908b0e9c1e34843863a0c6c1a982f2908316c42ea482d8b66169c255882d079120fe1cc83ba907b0e1c302858e8c771af431d483b84aa098c3af48398b5e15242e94837838e07e241ac44708020ef2327c6bd0c9d20ce13c825503e91db63b6801690630e1c18e482f8db61e6c04e482d81d6005a414c399105120ae1d480ce90530fc41dd4827884604e2412c2630b0d208e0c081529043022419686270d7a19ea40fc3a507c920760be80c70229206e22b85e0903305fc21c48178a7e097c11580af0b1d1e361fe878c902b0e941ef481381d60ea41e3481189f21e4a407c08900a6189435d861e901b050c141462f80e608aa30ec0890c3a18ba405c44d0919202603980b4900f06a40f2480584ba0aba401c53f098d20061d785ac8fff000c044860d0d7a189a309c0030c2618423fec53b0ba11fee16887f980060cb430886b90cf91fde1c682650b19186e001861d0c350a86150809c8ca3189435d86508c1f189c307860d03a6000a3fac1d704e51fce08383f907ad1fc61ba844b09211fbe17083c28fdb1fac3eb84f10fb11fae27e84ed0fbd) (q (ReplayFast.packedGroup 6 0x1a9425246898d461292340c6a709490e8e34483a28c5b1a341d146298d160e8a196c6810659022631680888c4b189404446198c520222001c6190005185630a800287eb0fd44a6425391e2094a466c03b119922ee1b3896487ff0ffc45d484f87e2230a121c36f048520b6162882c9087213c421480f8072203a43ec3f310f90f3620383cc91e3097443148a3874e10e244bc421112d077601e81dc87470aec1d144a5857a12921bfc36106fd0b6615b82d88acb0d9c2b2446786ca119a232c36508c90b5e15b82d680a700e402942fb807e0bea17cc03f05f1043601d810c91170dbc47c48538b66214a40ec5b111450bbe15f82ee80d7010403540678082019a034c04100d10e4e1b4839287230da41c8439586d20e521c7c369071d04660218118822b010c08a48078472201a2bbc36f0aed078e02281e283cb01140f2447f86da11fa176c2bf05d90bc615f82f08af30dbc2bc44b1858a12c2241c36d090511f61b6847c89030db4240430385820c0a17fc2c105fd15ee1b7857a86030b0418041178086045a334c23d11ed19261b6888a8c23010c40e458b8bfa11bc24b42198432162c144871e8b17162c10c89410432162c14486c10e2e1c7437a80e104de19a4308827b0e260aa40db81b3051a21341398275013e251a308c28904321cbc2de858b0dea184439580e104de06c4324889f077a256c29082c7127d19260f389790b7a038413782890e3a1c5c36084450e4a192414784f10a0a13f4394871b0e4e23c43918417127123c608388290242048c010891491a716e417e84e090fb0e6408383d48cd30a2437a86110e56038413781b1123617f4392844511a20ef42c982c712b6223448387268c23038413781b10512218c39789790c22227c1de8521058e12f449f46118b7a1c7438b86c1088a1c943028611055d162e10c887d0cd2162a425c2fd11a519a620084050512212c38d458b8512162c395895111e1162e4bc82890e3a1c5c36089510e26162c07280d712220abc33486050e4919a62be82890e2e16f4222888d0a021c9c27c850b0e521c6c4a9872308ba19a428885e092a7106c49cc8a712de206a315c62b01112446146884d04e6027c307c1d50c1d162e14485bd04de06c40dc87270a7e162c3928445121d21f610c887d05121cac3978299055209e4478c5070e2521f6431893890d7181443548638bf6246a198c39d0b2d086610c833106da0da41af86d30eca1c0c20380e104de21f43d184990bfa18143da85bd12f2218c13d89530552184614688c904e609d447585e302061842431c33104321c0c20380e10eca0d7c137887d0f460db41b484990bfa1ed44bc86050f5a1da41d881e70c920a34478807910c62444104867b002d24463b4891092c3041c13b48f18f5a05940b4814701f6008c018836b06d2141418c878890fb06c41b5876906da111446883bd072e164c1cc82c7111a1e7c29084bd044608ac3d3820900f2005c0a3816301821a661f485a10b321332324c0e10b7a198413982750bc623ac464819d020608bc2ae81dd0c2219241de86bd004218363068002867b115c475433191e208641d8887d055e0aa4302827b0762086443e85c70d320b1415f833100260cf400586fd01f603840b4816304de01cc0a181b1013a081c111854f12ea132a478c21911e1256602b81f491e30ec443e82a904f624ac1d886990026002c3ba86fd01f61114070816902c622c41dc8073028606c404e82070b26088c290888c8d3323c434c488f8b7a223243ec9611099086610c836d06d221f424a84990c0a1eb421185050f1121f63b4836d06de171c3d1887d111e09e439c85010f4e25f415786070be6259c2d2816902c60a0403c814712b125f61b5836f051a0a6413987f50f6a07443d488eb129211743cf488f85660aa414c860690fb21f439c85010f4e14fc447487d8ed209e447882a9051a09cc0e881f690f315742f1421990f20abc154827910fa181410c497b857a165a4bcc29104ea05dc47549778a02141c3ec4971917205a24b4c0d104dd21f643c82a904f20abc43e85fb043325c44b4821892e325c44b4c77f0a0e1cca446c4450b9d21f643c82a904f20abc2e3860710fa0b1415f800b002a1dd43c28733088a227c2908969111a09bc0688163028602741038223039e13144bac59f050122360d881b904461de4103888d013a167c406496980e623a445c822a92c704b424b487992c6213234cc69912d221e24b0c07312c205a40b2802f028e03ea304c003037a182435d864692e325a44b8497388de0e1c20b8492921b111448688d090f321e40b481650442052c0a3851b01f60d04011835501691a66111822b041201e400b88630cf7051c1414611845e0674220844f08ca1a6c34c86b90d7a1844325867b00060cb40db856103b925c64b3816890fb21f410c496f820225b60e8827692cf03a4077801710c6249610482808433259c4b6892500f208644884925924a05924b6c07311d2089c07480ef12b125ae2b5851e92d301e410d891090f3059443c822090fb15142998341029621f41424967845601cc1158223115a01e410382090416218c04e80170682050c074810f075e033a404c0611011259619685650cf61af4357496380e623a445c896182ca257e13e822092a70d7c36987650f5a1ed43818739080e) (ReplayFast.packedGroup 6 0x213a51bca3704ed295e46785ce94ab116c2464a538cfa18a42e1859694a307440fa49f5894227d2527c5b5149d21660ab815b092119e60c385b510b2225414d867892d325a41e34a4f8aea0a6c2f645d18b621742526c1b50c25292e12c88ac821f043c0984a49894e229c4fd88d2948f129c29f81c70992131c115802d0b660d6c17746799232061c33c4a4588de17e42f548858b6622120c3c56d0b6a17ac0c385ec94870294051848e9483156c2c04a3f84b2161a51ec2f707b128ee083812502de232251cc195024928de0f48122946b061408a4a338246035406f860c9463168c1e44a2f8abe156c4104a2d804600bc0fd480b8322202a515c2f911d928a61bc848e944f0f941ef81850182045207fc0ff098928862e18a20944b0e641e94a23874a0f0a510c5c51041287e25685ac943b17142f04a1b85c622624bfc37d12fd286617a83d881ff00cc17740f981f2001c07f4a1784c20aca50ac0e11195284e25384e6942316ac1e34a0f88420f22504c239141128360dd826e941719ec36d892584d22492504c1a9042509461328250863f0e1c18f4a07878e281601882f08233032408c4a038b4a16a42704a018b660b8426589ff8b36169c1e449fd88ba17824cec3d3133a17824fdc24103c520fe1f9883e91870fcc46149f98a2a165a4fbc08102d11e3e3c782fd0f8518be12d862e82db05b40bb848c93eb19f4251861293e71b0438b88209357097410c46ad8d22273c4d58820865b14b419686ac93e30e6c1db49ef8ac6178a4f6c18d020a04924f5c55b0bc514a622785290b9d27a61b083650915279e25384c693cb1d44363874b1041278e3d287770dca20824f0c3ab0b5922062dc888093bf26fc3fc49dd84e6259c13a49db895613324ecc1910241275e3d880150016004c36d47718f361dc23fec5af0ff915064e9854093ab150c2a6898493a714ec2a389858f5a00540058013002d15063ec87a70a8200540058984938f150c4e349d18ebe14ec3ad49cf85220a3c31349cd82ea0482229c9bf08a5272e21d848c8fab17dc30187d493930d1c1a283bc938f15243ec49c585860b142d649c386c20d9424749c1869a0ef21bac3750886122a4dfc3b906960eea229c6170d26114a347c4310c4a18ac347869d08ca0e6441483b90696114a4dec6030c021f424ddc159077126e62188464936f0aec15b83ba933316e44cc49b58f4217fc3d549b38bee18043f349b18ec61f744d7c5490b5e1762218c39b08620ee2320c6250c4e1994306839d07720eec1a582d882e305bc0b885e4833319040cc49ad86ce0d942f0497b857625ea4d5c55f0bc526a639c800b002a004c35349a78aba17824d2c0c301f5268e1cd843b0771268616e84c4933f14d42ec477180161dc24bcc00b12f1267617a855909c1266e27084e7048215e24ccc2fd094e229c27082410af2078c28b81a5098d265e21d84430d0526561bd83731319264e30c867105f126460bf81870871263e2a185d6931b116c2308820931701340ca812691ab23541f44989873a040c05f49878ea61d7c2a0897d801625f24c2c0130d65260e1ce83b8930318441f1497f86ea20824bec013002a1a924bcc01500261ae23b8c0150ee1259e0ea896692eb1a74232496783a623324b2c5b50ae613823ffc17d018e04620f8c1d104ee040409981f102690ad615a86a10ffd21b62cd886c92bb095413c82a892b70bac019854f0455254e12e8605055d2546135895d002519ee135867a929b09ac1e2894781860a0a4a0c6cb07fa1af249fc6fd081a1b2a3c6c93f0f1a1bfa49fc3fb081e1c1a49cc40d08121bfa48ac3e107c616e4180491184d609a419d490780c20e2c05a48c581d6231247cc359079523de3ba828291e3015c05a424d849a096c3c148c18b4a0a0a43fc45b08ba1a0c30b86290c36128c2cb48078b6613323c2c26b0752043c0a680ce8f07213404e814305091dfe09d8131082a04623bdc59f0b560f2a3bcc71303721c9a272c4e50b4213a23bac15106751dc600986c28edb0a3414c89270f691da62cf85ab04d21d9e15f83ca8e9b081c10486a301391cce016807e84a717ec12947198812230200bc6ed002d1bf637187188db71bc437e46cb8d7e1b2a361c6db0ed91af636f86bc8d771ba435d46b98d861ae2359c6e70d651aa637986a88d4f1b1435346a58d921a921a0c6d706811a8636a86a08cc700dc33142c1808e0b0215ac6cd05691b3e022880686070dac18142ff86d60bfa180c36b06011a8e36b86a285f70d8c17d42f986c60be217dc2b905f50be615c82f886831b3c1a04015802a0d02005c00b0681004e0098340802f1dfc00b47198eea005a37ec783002d1b2e37e80168d7b1dc400b46bb8ef6005a35cc719002d1ace3bc80168d531e1400b46a78e66005a352c74d002d1a8e3b480168d431d9c00b46638d96005a19dc33b002d0b061608016856b0ad400b42c38586005a15fc2bf002d0b1616280168cb7198c32d46538cc6194a31fc6630c7d188e3318622865b1a8419640898d420222001c6a100051a7e350869e8ceb1a8433a46158d661852335c6b30cd51a2635c868887471ae41d146978d721aa2325c6b90c9518d635c86348ce31ae433846918d7a21fa306c6bd0c191a3635e86908ccf1af433346258d76189231cc6bb0c711a2e35d8696894b))) (q (ReplayFast.packedGroup 6 0xa82129c09104a51ea604889208f47024446d479f812222523cdc09110d11e26048884c813b024404e4753894e14fc44242df80ba0b7c535473984d2237a38fc07d044200bc0b442e981ea0ba41e243c3878600c41e3470387860f1c42d8a048daf129c4cf899a8aaf08f42bc436f88261fba1b6c3ab14950da64e887610a7e1f921a3c4ad14fd0ce617083c4822b1f142a48756817312341a3848e813727442ec4099808628ba048c0910f620db41b78099158a1ed204cc099022a1e7c05c828d04ea09cc08081d10135045608a80b901320a343d188930f52155c139409981320da419c87030dae1e7c2dd810704ee155e0e885568daf026405c85b915911a8e32d828a86d709e4156436981221ec41b6836f15850ce604c85a501720ce414083691412155c564436992ba1ce204cc0990f12155c3d4415b8c06175208ac0910f620da41b68ac68137056c564409981321ce419c809b12ba282204dc36b01360dbc14085a904d213840f2409983a21c0c04c89610f3d02661b5836d06de1a8c04c86110dae0fa42d388d281330dac04c836d050616ac135811507d11b5e04887b106d60da41b6861107c20fa41d28ac708591a8e04d81e50d9e06ac140432f814618c2048c091154a1e6a048c0910f121a8c3d44091817215f42e387390dae0ce4197854f05121d4c38f825504321e6c3c487a911e62b2c03c8091159b03b44774aa58e721b5c3a989bb84aa086247fc28d11811a8e39c84a71142155c0e881df0d460a24139871f051a19ea3c4c4f101711ce63c4873891ef0bdc1e948d5805a0f2a3d6c8f70505056e1b5836d06de23520abc15b02ae12323d3c0e311951e2628380b88edb195c145476582ae26ea3a6c3a90585128e25181a28da706a40f1435f82020f6205cc7530f5a02e41b4836f04ba162219bc5b10bb107be0e28aa4837f0714014822a81231b5c04c80910d461d340df8222835b01e407a8168817302e456687ad03de0d7c30286010f461ec419b87a90aae079c1b5809b06de078c0d681ab09c216e4140876d0f3d0d7e1b4836f0b1a09743a9433789da1e9a0f7c7ad0a7e1d4a05cc7ad0ea602e429f87a70aae13b43d440b98f5a1d4c39c80b904b207bc0e88273051a0aaa05cc1d10a421eb419b875313aa2a5c29f87a70bf61ed42de85cf0c0a1e8c222843d065e0ce414489790e722b341398277051a0a3c1428147017212842cb80bd06be2b4c316810711fd0d7e1b5836909da12fc3d484ff058e23cc3c4831900ba1a8a05cc32f066e0ce43d6875313aa2a5c29f87a70a420a244bc8acd050a051c2de85cf0892111421e87390eca1b4c1af868315a613b413787a9117602e447985e10d46006443f4ad38eca1b4c0da81bb0c36040c47fc95d0e0507be0f788fe95a30b8418b4acd866e0ce44c387530f5a1ec4290833706720cbc1048217043623fc2fd86050f6a1e8c2de888d0f360a245664acf820609da566c979159705940b4814701ea1a8a46ac5b911a92b2627887a8958f180c24c4ac585322b0e2fb85f09583285c42682ac957f25dc3a24abd83721f5a55dc399020e0f5a47dc8fb0bc92ae60988ab7820209d2479c1df11e525c64928ab704122ae44b882209573003c104824c8453070c1148ab58a6e2ad255bc00f00e6213255ac54b00292ace16d83c295630b8c07a83c8955f03544c14aad85320a02555c2eb0ef52aa614688ea954f03c413d45698bf615a42f84aa580f208aa551c5e504621782550c295041e0a0254fc52f098d2a761038220920b052c14142378a360a02037c06f02d102c602082b3055a08dc058890492130eb44844a9b836e06cc3094a4f8b6a139427084af149e078a479c269095e06fc4794a9983ae09da54bc5450a66275a54ac14b02cd29fe10585330ace147a525c14b0871291e13c805f026121fe4bd887e9473013451c495b85d2256a517c59b149526de12c8a46931303544c4423b801a08ea4cac045008e13922abc36b06de13922a8c551066a155a43fc36510fd19064db86408d5b26b4356468f86ca1a3a4adc02d12b525fe1b289948cc70d9c517460f86c225fa01ec03d0c1d0ad633182b4931b0d944c64a4b8b4e29fa33cc5f50cf127ce38e89f292b31514525476984d61da212bc25712b129162db8a449343129c4d0488987e22222462c3ad1189261e4ea8986933f16bc4cf49d58a7227524e9c53513a527464e389d0952718044c74965895a25924bec75312f91e1607587848e670d6c3994303808e0c0a180c04706012a460b4816300f2051c3544a858f6a002c5424a8f840e0a02546c20b050d2a2e17083c8951314e42e94a87820e0fe44ec4a858f6a005400986a891ef0a5414381a7042508ee0a8826b0022001c19f88f704760a1a541c0a9014e1602540c26114d125660e2895885ff011c17f4a7f87860f1c01880c1058929f62d583de94f7098402b81fe94f300240118a2d006207fc2658235094e079253bc14702cd29d62de85e094e707140ff4a7180ba0b9418c4a6f8aba27f2536c5bd10f129ae17e831a847708ec109457b8a2e15ea534c06303fd299e07884210789299606e804b024d298e01382f294c307dc05881fa94bf038c06c870494bb129c0e481c10582139a4bcc71f12f113a62dc82fd09d1296e2a4888293c316dc4f043af875e030c21c4a5981c6) (q (ReplayFast.packedGroup 6 0x6620f7c83b03dd2dce2df85250b9d2dc614085770bd92dbe1c5858c96db1ed437c474d894e214c3f788a103821d325b5c45d07b12a3e2cf8295151d2da63da807d00e601e43c487670ed224143d84b678c021ff25b2c789046d2d8e20e8b3296c3036c5434b5f84220a025aec9b31081236e2da88da8a7714ec2ec4b5b8a9614dc0094b5986660cfc2a94b57845a18c25aac4111445042e1ea83d3021600fa5a9c6bb09da1aca588c17704e9256e1d28413162114f629e858e926f041c3e5403580f200d449b895a964714dc5914b51838e0b844ab4b3b95862cea526c1bb14992d3e00e8052969b213426649878b3a166402383e90dbd2036406809c853f0a7c140823d0be514c64ea89870a621d7a02bc057038a00d259ec38b0b1d274e1d58475167915064e985410a621f6223cc4790bdd25ce2fc8972969719fc2ec45778a3a08f42bb49c5868227125a4c39b0771271600989c485a3110c1684b47830210d423e49cd86ca2d020b7c16f13992d1627882f88dbb1e7436e4b4186c62826512879c84a309445a04823886a208a3b7c00f041a027236ec76f0dba2082169c51d1411037e06f82d28867170422084328947115c43e4205840a128a5a1c9ad0b7a1eba5a0c063016929de53b807d02811a3e2f185e5045e1a3a4e4c35b139103fe07f84c695db1ed435d4a018eaa1ed4575816911de2bb24f8c44113e11b2e00680050d95076e139827503b6076446640b38eba1ed40a086ba80cf0b8418d83170166019c0128023140102ee06980bb02412cfe28d8286967b0fa43088438967714f42624b3981da03d437e4b378da60f1259ac39f07a92cce3698168953f12a454f42f18da60bc41ac822496430b8458fc855163e28024cdc0f313352bce01982be955f03b407a86ca9523051c35d49c5801600544e242d385a60ef252dc1d504e505ce0b9827488670e6c21943ed87da2bca4fac5af14b500e601c8aae88a716f4229437786ce0dda381c5b10e050af615e89f494f31ed45484993839229e2425c41b109500fe01f89929437108450d4b0f890a2c8256ec5af15b92b7e2da8ade86d312cc1b44a978a862a5a369c35b161d08e611c86d290bb129c42e4b1396261d6c311c5af0c45114e2e185c50b26114a596c7b516592cc6227852b0b9d1a1e34381dc965f151c4be4b2d82c605a40a38079002d29a61288a6901392cae27582f507ad0fbe1cc83ef11ed22ee28a88ba939300b4177469f8a7e163a343c69f0c99114e22988ce85f70c4427b82fa8c47151c2ec440388060ef42488127014a2724187837f00a6188c34347fb836a1fea594ca4302492c9e1d18596964b14e4105822285a30b441de4b238952131a557c01d01c206e402680510366190237dcaaf153622c215dc5c508b6179215bc2bb056e1dac45986fa964310344958704963f03cc4164add89522b7258ec5b110892c6e30d862c940f281c5114b19833a077258bc0e514192a761b383650bcd092e1258a9c91f723ec13a42e98f6a16ac1d383a905860a04174820b00152c563c0897b8b7a25ea31ec2810c7a0a1a589c97d133e1d6a580c26916010dde307856511761adc1bb861c96232adc42b498385ca133a400c0d7130518f60bf81528abb09ac400415d8aba179a0a0c26b028e2a3400940a1888e038c58883b90c7a18641ce819302821244050815c95f7210c019831a933316bc17e85b9094e26640d28afa94fb169453e4ae781d22b9a588c0e304de0ee41ce8a9a961f00b41784ae784d604445734b0d8a8617624fdc14b02c5069627384e1015706944fd40a7814e02aa585c75b059a1d3a573c3ad15cd2c260328b0785c20c6a582c28d0bc92c0e1cb83d2960316c42d640ab8156123a545c5b31515272e22d89ca8ecf0b0c3b342b985720aec3b7845d07a52bfe2238a5895fb27f426c8596807700ec01f83d895c301045704923801a051c491809c95f714ec2634af98a9a176257bc64902c52bd64d786a48d2b1a5435b84550656159205fc13f017d19d633a864c95e71174512499386c6264a578c72715df26bc38a4aed80f21b0a575c0f101d203bc3614ae9874e292a573c147019d22662d982eb11312b96133858e916b22d4177480785d6072c403485d8b5e071c42e48098016004c00a86b284bf097c4044ae380c204ea570c061013921ee2fe887a8b1710442c54adf8ae612b427542138a9a084a56ec53509992b6e1e3831307952b6656b87d909fe1e5256bc50509fa1e4256acac309952ace1d2841315652b4e07a806e90f70a6443d4acb8016004c00a86bc87ff0ffc3cb4ac98286194410c4ac78bee28ba562c2890e512b0e17582e706822b060098015057d2ad6009801500161aea552c5b114ff17dc2ea4a6b93661752527c2e70a96133a522c5fb05fa15b45274a358ada2912517c5af0ba928164d7875c93370b8c1e245f58bea17524b8c50b0a0e1e524a8c5f50ff924a6021804707c9248625381c70995078e0d281e291b715b4271489592521cc2449c2eb0d7121a613586fc90b728d41ef4803838e129c401436f874a0dba048c091158102c604880b0849f0244127484d81222ad2114c09104511ed604889708cf3024433c425181220942005c0910015004e04880128f6302444a8465181221942126c09104991e0e0488782802b024400a42a18122) (ReplayFast.packedGroup 6 0x11c021815d0b3216741f2415d808e010c1f08457001e001400686fd09aa1b0c22286f10cba24a42db85d50c92180437688ff02b91356023804307c2115c40f85b90b6e0094379864911fe179c26a82728ebb003c002800d020e029409181210146121c1ea8275074209dc116826f003a067415a4729808e010c1d2881f0b320f1a32ec093008e010c2d18a7f0f450ee628085070dce2d9c37640fd801e001400686fd0082010c32e86c3026604e407e83b9088a1bc413c870d801e00140068b7f15ea1b9a1dcc0050cba00340208043026603f40aa80d1027218ec00786c302361bf402386d5006e1c3442783b9119e1b7c1cb83e11702115c2db848b0de602a40b88aa312891c3631d80470086213c4a5848c8cbb003c002800d0082010c386865d0d711c36020804305121bc437180d102651b8e0228041001e0014006826f03621a944d786e7119620cc362465d81e204ca31dc047001e0014021800d07d618ec378865d07621c3437e893f07ee1b7c40f85990dc627ba386c65d0c761bc41f580470082003c0028043001a1c343658941081e0e9440f83e10da2215c2db8457004a1bcc2de89a710621bb2386c65d076218ec37883eb0082003c0028043001a04cc371caeb05121ae232ec3eb008a010400780050086003436183f10802101420386df0dc61b4435f893b04f204cc36280d101fa232c43586e70d4a1bb445384f5171918ee1f58041001e0014021800d0c761b0c2008405080e1b8c36886bf104e09e409986c501a2232c0ad85af0dcd18ee2d8815b07d6003c0028043001a1bf41fb84090dbe1b441d2885706de2d4a2c5c02509e21bb219ec4eb0dd1084e04a800f066e0a04482823704260d02174c6010ba905762dc85b7004a057437940bf8d9a00dc149865f0cba184c31d80d3020602fa059c0470086232436f84110b160f8419e86f2804b00943f082890eba02cc394409184f202420b0c5ed0bde05843348281050a09ac4114161802209a4411828281670584174816902c601f403c80b28c5f098c157416182c21fac3de4161804a1f8438686e90eba0584153821882c300943f082890e520ec437481610c5d009601287cf0c0628bc58f87ec8faf09bc1de8b49100206ec3fd470d8fd61ef4374870d0fc20a24394875d04320584328874382860592386c7df0e1a1fac3de80e10fae1d0c4068abd04dd20363f587bd0dd216bc3f082890e521d7410c825b0d751fae56687e10b621f7e012815b0f9d1f5e3eb87df10822e2a3efc7d7004a1f3c3018b8a8faf00943e786e90f7a1f5c30187de8faf0acc12a875c8c5f05a4317816484bf072c26641618f6a1ba452d4025804a1fb450287e1158a1f5c3de816104be1d723f1c42116111f5e3eb87290fc628143f047e382c21ba43ae8ac902c51f7e3f089bb0eb91f5e3ae82890fad07fe032827903fd058601287df0a0e1d0c3ae87ed02c21ef437489af13761f823ebc9af0fc11db6526876c8f8f293432b4793949a19f20c5c447031518be07c80c30286057c07d8651005e257c157458d85660ab412d878885d303a40778aec82c31d740b0872905121f844d787d7004a1faa0b0c0f501da2bb2012c161004a13fc3c9425f8f6a058c0d68a90804b05842c687430372097c30087e105121ca43ae826f01a20094299854513f62ad2012c1610b1a097c30087e105121ca43ae87b504ba12cc37480250f121aec15482e904f5009631781cf004a24b235dc59f0f122a3c40642e984be18043f0875d04ba1ba4144872904321ef421085fb0fc62b443e38927051a249433d82e914361aea568c2890e521d741d28a1b1719097e12f8ad10f25248e1568b3d0565097e374858d04be248c3c4827b0559248e133827b0565097e49186e904be1d725c7c78910192cf6133878884bf097c3c4880492471ca40b0858d0e8606e414487e104de038c491458d8b1a1ca414487e1163f2a4c3ae458d8dd216341318ad10f260abc129857b0f112b4627f8160924721043de458d8bf61f8c30087e10b7a15f414487290eba1ed42c686bb03de148444681ad0f7916363ae82890e521ba433d8295052e26ec49180ed0f7915ee1c5808f0b1a15ec59e41618fae05845b387e082c31ba414487290eba1ed40b08a5b80e601e43c4867b0d750586374853f04ba1ed411581cb0d76051c0b080ed04321ef24f7c3a5082a0f1a4f6c9ed1472048c13b80dd01a600f2463c2e108422c7a345c5c1087a173a233c28f14b50a7e23e829e861f0e1c20e8ad0814b04140b78274803f111c20380db024e048441a89a3119e1234463830f014a041400f834505b2199434586250c16119c14789ee969b16dc2f6418b83161232463c447118d0efe1d383bf16992e365738aec8167052c0594b8b8fc22b36144875d0e521ed40d68acd0d7520764cf82eb103a002a5c4c0f102d1213642689da969b16cc2d383a9169a0b0a5c3c6010ba52e1616d8a66943f16d450f4b8387e228920fdc06503f52e06096812907c90bce016835b05e52dfe07480ef01a2232c3534b7d875a04441f24b7b84ee09cc0ba810c95830b8c16d8ac096f32c8458488a103820b0258cc1d104e507a60f48b1896ef03d417583c49467036454341d5836220ec0ff404d820e0e641eb887d04ee23240e981d703aa05e401f82f9009a28cc3374b758146)))) (q (q (ReplayFast.packedGroup 6 0x27d437983ed051620e432b86010ce22d1437642b58d9200e410983b90d89084e02280411065047608e86f10b6218ec00d8039082a1b7c21086d1001e001400686fd04261ae4371815710b211741bc8a6a8427022c00280f117120cdc4fd87ce823b006c01c84210da2003c002800d0126010414486b901e21dfc13c811c80db05a40b1807d02960d0201cc63b001e1b2c00d8005001a1bf401c806d0d8610b415a844504250ad60708047008212441de8371058e0c62109c63b01c209bc0908103088e1b2408fc6f10d9a00dc4d7828b0f8e1b9a07ec5b70bee211a036c0fd0dbe006c20986d1074a00e431d800f000a003437e806d066e0cbc37685430d9101b60368039000a003400786fd0de20a2435c80fd0dbe006c20986d1074a18ec352811f0a421a2c1658213065e1bb42a2834115d2115c24680b90b960ad2197c047008628a422b83e905e316e4279802484271b4436f83a5001e001400686fd008e010c299820b0a6e1bb411082f11452115c4c383e911ae16940af8b3e823f003c002800d0dfa1b2c31d80fd0dbe006c20986d10426112421e85cb056a047c165c25512050ad604584130da2011c02286cd0daa00dc574845707b611d43d4848f0de624141bd88eb14ea2a8c2d482910ab2208427585610049084e246840b08ae1bb4574825d023f22b4111820b068101b60078005001a1a9407e86df0036104c368806d038e047628586c480db01b43684039801e1b2c01c811d000a003437e818d032a006c022804104de06c408f842d0426003c365826f020603f436f86d5006e0014006828d056a186414786a905961bb42fd82af055a098c13d42cb808a13f427886e7114e1ba215ac1b1008a010436680371536293436286e703f2229c131858a823f003c3658039023a047a109c27304261b140fc82550d91084e36686d5036e259a08fc01b01fa1b7c209800f04de06c4002800d0d4a240c0228041023d06f646586c5023f09540fc406d89fe1b9a01cc005001a003c37e86cb03221ae40c6819501fa1b7c31d801b0126011c36686d5006e010c13a8277051a08b4315862501121964323864d00721b4421683a5065e1b1415a811f009609bc0d8819d03d20f84379821307d2115c324847f085e0594036828b037a29d42b0882106e61124165852b06a1084e0078005001a16941098281120a1a9412a820b055e0d044ac860687c31b5401b83e0856b18ec0078005001a1bf4365827504ee00e407e822d003610b436f83a503221ae40c68195008e1b5401b80430246034406e80d3056a076437485b907d22bdc1f0c5db0c610cbe36686d500a227b201cc00f000a003437e86cb032a063411680fd0dbe18ec00d830508261b0c36a80370c4a187c315864511ce048c1378039169d03f631d800f0d96001400686fd0daa00dc083875d01fa03440528121032a23245ab827681fb003c36580fd1191057617c867503b903f60078005001a1bf431d86cb020e006c1e7842b084e05741ea84570eba1aa4146832f0dd216d42f9856d0dda011c02280fc865f003c002800d0dfa1b2c083801b079e10ac213815d0fe6135c13b415d8c76003c002800d0dfa1d74354839702ba2d4c2d982e785c20f2a0aec047008a0572149c195165105762da89950ada1bb407eca13017f13f4373401b803603440ae863b001e03f43658005001a1b5401b80fb0526176c05f86df020e0294464827702460484116832e817f16dc05f4293801e03f43658005001a1bf437987a309aa1b7a00dc15d0c76003c07e86cb000a003437e80470086006c36f83e108ae12340c886b9017e16dc57b40bf808e003c0028043001a207c1f286c3072e24ca00dc08b012a024c32e882f001e03f4365810702ba18ec002800d0dfa232413b822d0f460b9c01281d9146602fc1d0801b02f20634246401b8d9a1b5401b86310526065432f8121024a006c30940bf820e09dc0ec88c9045a011c02087f307aa0bdc22f84590da202fc58386e70f7b037450642e7801e001400686fd01fa1b2c0ae87a30d5218ec464810704ee08b4146808b012a024c32e882f0d9a1b5401b85b50f7a15b437682e70b260f5422b845f08b217bc2fb86f10b7e18c4307819509210b9e0078005001a1bf407e86cb02ba1e8c35483cf01160254049865d105e232414687bd0ada1bb42da8047008a2b7c3ef847d068217bc2fb86f10b9e149c37382e707891f7e0078005001a2c741d386f105121ae4482859f078d1ef62da8047008a21b427547a38c761d76083827708ba2dac1ea859313fa156426e89950dd1197600780fd0d96057407088c282bb18ec00780fd0d96001400686fd02ba1b7c3ae80d10f461f7c32e85a3078e1ef23efc8c90dbd19760078005001a1bf407e86cb0c76057436f87a30eba034432e88450f7b0384361465d801e001400686fd01fa1b2c31d815d0dbe1e8c3ae80d1011619743de81690bb21f3e1ae83410a7202023dec00f000a003406c86b88cbb003c002800d0dfa03f4365863b02ba1b7c083875d01a2024c23e828d0f461bc404a80930116011c022800f000a0034222882f10da0f1c2d5839705020f5422e86a90cba17cc27385768f4718ec3ae80d1012a024c045800f000a00342cf80e1105e0f1446480d9051a1ae435289050502082c1a0835b02d119762fd85ee82bb) (q (ReplayFast.packedGroup 6 0x921f0ca1300490f6e52e8024877326dc01243b591a600921c9ca490049061e0c3802486e319e40124351933a00921a6ca0300490d163c7802486832684012433d93ce009218cc96500490c0e26888108603132401242fd9232009217dc81b00490b3e46f80248597238401242c990a6009215ac8a700490a9e42b802483c3078401241df83be0092109c2fd004907962b7802483a715d401241cf8ae600920dec567004905b6257802482bf16d4012411d8b720092086c4d10d9d03ee26881e4817f13ac01240b389ca009204ac4e30049024e273802481171384012406d89a21fb2023c56d0049011626884b0808712b40124041894e009201bc4d10605006e2688300801f13442dd400d85322d32002c01b008a01040078005001a00dc35c811d051209bc37886a50362180c41c81bd0dcd00de00d80950126022c0078005001a010c41780fb0de21a9408686cb01660a344a986ed006e16cc05f40378036022c04a8093008620bc07d86f1001e043436580b3001a0014352828d12a61bb401b82a904aa073a01bc01b011602540498043105e03ec378863b001e043436580b3001a0014352828d023e17f4379828f05220554242827b054e011c20886df020e00dc068806d04160a043bd8b63038e14dc11140378daa00dc0908b750245011e00d808b012a024c021882f01f61bc4006800f000a1a9408686cb01660a3408f85fd0de616f44a986ed02da09bc0d881d30426082c2bc804702ca08ac0a5834106aa0d6424a8b550905011e023804502be01f4460834115d2241422b85a9134e0cf2109c22102be0a120e9c06d078e082c2d58280823f0abc156825504f5043620f80f1021903ee2d8815a8087055431d801b090a010c06886d50d9a047c37984530426074c13783b1001a001407d8037056a0a3413a82730bca067422b8431092e106421186df0da20e644148109059e277a15ac04303a60ec4006800501f6003c15682790d8a1a9440285070dd9047e10981d30c76010c068826f0762003400280fb0036055436686d5006e003c43d82990dbe0ab41cc8829025a09e44df8021092e1b1422b81b311121a94084811f043a1fe2109c1d300860ec4006800501f6006c007850f04261aa414c82ad025a09e424b849b08d60d041c089028427006c0e983b1001a001402180fb01a2055431d8485008e011436686d508a6084c2ac856109ca1ba2109c5e30bc20a3422b89630559074e02180d104de06c41d8800d000a03ec00d800f0c0a1bb43528213039f141c3624043803618ec36686d5006e003c002800d0086038413781b1039e180c2fe86050de21bcc37685bd02c605a43528529027a052c03e89890682143c10581d3044609543628a9b0cfa08762208b48839f18ec02180e104de06c408d801b090a022c3668037001e001400681cf02c605a4352813d029601f44c483410416074c11182550d8a09ec51b8a9b055a041c082869b053226e43d441d38a1e1b3436a80370a4214dc52b86e7089e11043c941cf82aa022c00286f10bae058c0b4835d027a02044c4811e8087006c443804100861afc0988279120505b600780d1000a003408e86b902da1b2c0b1814b02d2022c1e2872906b61b7c1a080811192082c14682810b3e28420b6c41f0219047606880950126022c020804301c6036441786bf083e04ca086c041008604ca01cc3570725006e0b682c7001e0034002811d0d861bf408680390036038c57f828904de1b7c37881b108361a9436888bf05961b9a0b6c00f001a001408e86c30dfa04340718834821b003c0068005023a1b0c01c811b00361bf431d808b0d9a1b5401b81cf0de2111440081d3051a0a6413a82730de61ea40b689270b7a227c22d86df021a178c20d86330c6e08bc28886d10d2219cc315897f0592124405182fa83a70034007800500721ae40e786f10d4a024c37e811d0d86111431d801b008e010c0e98913076e0ef436f83970b26034420d85cf02c605a436888b50a42052c03e84ff06821b9c10584a90a3e0a042cf85a5099a0fa410e847f0bd20aba0e9c039000a003400786b90dfa047436181cf0de218ec352895d0d8a010c16382b50632074c2e0868b13460e6c29080d10b2e058c24e84b7027a1b9c219845708b2261c2624319800a003400786b90dfa047436181cf0de2111431d8047008a0d0c1a2834d0916295c44f845701a21aa40b1814b06822b7c2b4858a856b0b1c006800f000a00e435c81cf0de21a9437e811d0d86111400d804700862dcc2df86e70b9e148428985230b2e1bb41cb8399076a097440286df04de0aa42fd81b1025a2bdc34c41d38c76003c0068005023a1b0c01c86fd039e1bc422288010236006c36686d5006e185c305867d0c6e199454d826f01ca1fe40e98b7b079e1094182850105b1073e002800d001e1ae401c801b039e1b7c20d86d1056a04b413c86c50a061b9c18c81cd13ea2bdc1a8860110710d461a884fb00490d464fa85af012a011c02280430b7225241f485790a3a16ac544832f85460a0218cc0390036106c3688005023a0ad413c86c50a061b9c09686c9116a0b2e2a484ce856b00e402080430262034413781b1056a084c36442b58e1a00e20e7c11d00360f3c212830500720014006800f0b8e1b0c37e804100861b2415a81b104de03440988279039e) (ReplayFast.packedGroup 6 0x272064c0c90eb10d76210865881931f4c064835d0fa226bc2a0435d8b622c320c7c11d0426289a064c7d3031e03221a2c58b0505032606487d30fa217542d7854083e716dc2f7847b049e0aba0c7ca930eb103263e980c90a0e26f2064c73f01921c243dc892b01c21f4c4de87d504de07cc0248123079a04140838103068a0d7414784f101c20d1413786e10f4215442f089b90d3a18ac0c7854e8aa3038413787d30dc21dcc3d0855b0eb2153c27081590fae1f322a7c7d30dc21dcc3ac828b09c2195c52687cc86bb21e42f185e504e6157c4dc819d0d0d0d163b987a10b261d9422941f38e7e03243e989bd03e613c4064870903a209dc08387d306ba1f0c08e89bd0c0217dc1a2845f0a8313f43e6435d8fa613fc1ae41f38f721c24070826f03621cfc0fc82550eb103260f985410eb2032402c826910d1032612a827903ea21dc0d881c504de1bf406880c9026107ce0f9854183a209cc146895d0eb107ce3dc81f30eb2095413c81f500be00d20f9c279036209bc06880e30e4a15040808131148e07cc01a454184ea0a34154828309d7050c127435d8f9a13843ac42cf851a2c6213fc7b5002e03b4596404584c22402019c00d00661f941678055008a16cc2a8854f06660d7410b801704fe15c210bc01104121ed431e40458fca00cc0228017051215ec395404580aa0b3c00883a9042e1f941d4804511f203b41f340458fca15542ba8286801b003401982cf00aa090c3f385530a8212cc2d385b104ae015433f8045042e0a0c14685770f9213ac56c4217802e18ec06182168cff13b40b645418fb2271c2a084ab0476005a2a9c00d0fce00cc02a82430aa62742339c26f020e03441ea83970795154e2d8825700aa154c3e48577051a0154141875f0a62249431d4553874a154c2d6457787ee117413988710bce07442c983d30ae70bd426e80b28aa712cc036811c859f0cfc29882ce8a370e9408e85ac859f1f9402a8b3f0a360cfc13f80170af618f213fc14707cd0156134826b002d00ce33f8055067e14c401942578b6226f42ea40338fca095c1758033005a1544110824d07cd095e3f282570aee1dec037867284af03d41f340558cfe015412b827f01ea15da13fc27f0ef60a0212bc58b0ae62b4c3954055800e16c42ea82cf051a0a8c2c58297054a154c12b870f00aa1dfa12bc09f00321eac3be827313ba1d7c0e882570e89154e014802f04421d7a167c5b10baa26f414082850b560f0c167872b0d7e0a042d582850b620f2c47c82eb006600b44c28553029e18c4110467f8d8a19fa364c0b501391b1636283330a611b1628d85b1130a0e9c362872b01ea235454a46c58a3616c44c283a7078617544de86bf103a0f2c1718ad88d7f171c06880f30e1e0da454387c908262b6233fc57701ea146c13f806f0ef6162c482867f130909fe17583590a9d00d62c582a8801b0a6407e800d0bee17f43f2803504fe0a0c2cf85ab04d209ac00b83e70a3603d447c89850aaa086c54a4005800a26aa048c00501211636002858c8d77001435d4699800a248a33cc005171d19d600288c6877f00141df4025800a0092339c00516c919960028b688cbf0014560465d800a2bca32cc00516f1194600289ba84a300141284649800a2c82323c00514d119160028766849f00141274371800a0dc231dc0050ee918de00289108c630014328461f800a1da215fc005057d0b1600282c48677001419d460b800a2142161c00505850936002824c8bd300143c145bb800a245210cc00504310a8600282a084a7001412945b9800a1e7a2dac0050f35162e0028788853f0014416409d800a027213fc51b053209fc2bb867b120a050c4c28359053e005c2bdc7b50ebd0a7e0028299120a03d4037809d040e15442d983cb0b460e9414f45778e5615ce14487e4806b17dc3f28299155a0a142cf85a50b5609a41358017006a17cc28b83e7059f052c1674035955a09ac134801705320a140c0882301ea1dec00280f505d600cc01385510ca200d2006c0fd053225540068aad050a167c2d285ab04d209ac2f78017104610d4167c0f5042f23e44c2400d853200342f885ef09f6057a006c005053203f42bb8955086a06044c28359001a25341e2882301e2085a006c005053203f42bb8181001a107c10bc2ad0ae60aba006c29901fa15dc13f85db168e16dc1d2800d09ce085c3348b5d059e16cc2a84217842e0aba2bbc29911820a0c2f6859f04d2175433487e50aeb086c2b8c16507cd03f600287bf053203f4395867b0ae21f943af8925002e01e456481648ae30a6433d85710ebd15ce127827a8ae324942b7c9d5002e052c03c816481fb0a640aa80e305121f943af89d10bee03f43e488cb0e8a20ec46c856f088e24f43e840fd8bee0a642db80fd02c211d44ea456f84f21c3c06d88c28adb077c059417188c205c4246456988260f7a2b3c0d913b1144e42d83e48a0715c414d85f089a313442bd44fb89a215da012c74d004913ae4ad802489d3287c01244e789a22dc2272c8db0049138e595802489c3217401241a5834a009226bc999004913564018024899b217c01244c9948a009225bca35004912c64908024895f212c01242df85be0092256c9350049129e39c802488bf1b5c01244598ea600921a3c347004910c64408024884f23cc012440b89d2))) (q (ReplayFast.packedGroup 6 0xc4e1c383128b0b16cc54f8ad48aef099c1574569823a0e942b4455f81460662041c0830c55007e041801e89cb020c3fc41db8106076a229c08308a5137e0418a20857b020c15e44c981062512050c0830141091e0418246889b020c52943f98106265a01ec08300790666041819886cf020c4ee4365810619021b1c083139d0d860418820865b020c196435f8106185a194c0830d210c9e04186828643020c30e43198106189a044c08301110c5e0418624861f020c33e42fd81061862176c08311990b2e041880e839b0e0c24d4011800e00440e640ab8a0a1cd2041c30f010502661c484928107020c3d284df059602643cc80ab07d610042028787030f0e1c24d40ab81061e9405584ff0f0d02ae05580990f3219fc3d783f9070d02ae176818701561e1a176c2fd010602643cc836506c60c5c1768a630da202643cc836506c60c741098a08862f0b2c33f87af06b2161402387b30b7a26b2189c417093502ae17e838701550bf633f87af01320fe43cc40ab81321e641b28b41010f084c20b8316810b0e1c18b40838dc20c4c39b8329064e0c84043808501060bf436e811d04260ad40ef80ab082e1c243d9831908de0f7c1d583ad05860b7c35f43138cfe1bf41948083010e0214190832705fa1b740f384c90da90bf604c86d70f310b2e33f80ab0bfa1bf2055c67f0f5e02643cc84450d89026637082cb05c60bf404c879d07ee02ac2d4867f0f5e0d941b1830f02da010c350865f05121c74076814906be20aa165c0ab0b4e166c187816d0d0e1c042108a1b079203ac3504099882602ac2d3830f02da026415340ab81561e9426f83290106021c0428321064e0bf416583f70dba10243c3830f076a1c2402387b28597157c05587a50d960c3c0c3878705c60bf433f87af06ca0d9c1b08a7509161ecc2268047059613942bb871d076a0c4c0e886a104ee1e74076810703e21c022afc6e10d0e1c0421082fd06520c9c1908087010a020c2af83f70dba0e9418786e88abf1a1c38086730abd1a1e05587a509fa1eac38487b305fa19fc3d78365081a202c34346e9896e0ed410982a704820c6c0898ae08ce70bf433f87af089a299c38e40ab830e1e1c170830f0592010417e8329064e0c840438085010619cc1fb840d0dba1c0425b83b5095e02aa339c1870f0e0c3c16481b105c216cc33f87af05fa0d942af844d06de1c743ce8a670ce61c022afc9e905fb0bf438487b30bf21bb2274c3a509d201042af42fd8de21ba43d581870f0e0e1c18787090f6611cc2dc82fc8e1319fc5a146f18dda1bc4370838709251bf65a187b28de70e9450346f1883a1b82376c7ab0dd30ca41938321010e02140418187061e1e1c20e850709fa1cdc01289e28dcf01044424569842615a2371c3870b1d1b860c387868dbf08e405946d786ca0d8c5c146d58a0e1eaa33fc67f0f562a4c3a846d1882e2822367c423093519fe33f85070e6d007e0c8801e8d9b0a843d4460786662cea0b0c29902c115c6210857084a30234128454188361502281c5fb0a051256210899a890b12143034425890a1092216c485085910ae242842a872312141c84395890a0e521c7c485071d11fe242847e88fb121423e4481890a1202064c4950191126624c80c8892f125c06444938926032224dc49b019111a623480c88823104406444198832032220bc4170191108e21180c8871b0e340644389871203221c3c387019111c623880c888e711cc064446d88da0322235c46b019111be23780c887070e0c0644381870203222fcc5f90191181630280c8883f107c06445ff8bfe03222fec5fd0191180e30180c8883b10740644097812e02342f446cb8a021cda0adc15b01910d062d7854706811b1620089e88cff0c3c33f84e10ea11afe00a801300161a8233fc7a50cfe098c26f467f830e1e1c187867f09fa1e9234ec60104c6245a33fc7ab06e219fc3d944df89fa1eaa25bc11d0426024a0c3c505030d127e2d981c70679061e24f80c90a161cdc182830f0f56137c3d980470bf21fdc25b82ff016607840c3809c89bf1eac24f8b43136a2d0c3fe84de893f142c39b849f0a0a1eac131867f96862a74300891e893f127c20489c306ca0d8424587b302b21a1a26fc4ff0f49127e28287aa87f311144f4431f87f2041c1ec430f861e127c3d2831f0f6613c43d5875104a61c7414489f50f5d0c7e187859113590c3e18784ed0f490c3e18784f10f550c3e27c873706ce0d8c26f84f703a21e1c1878b6716850c3e3d9867f063e1c041878799080e25cc4e6467f819219fc380840d0f661c04064836506c2123c0c8868784a61c7233fc67f04b21d4233fc065106e1d42334c2630aa90c7e2118065063e098c41e84c303fd0c3e187836f006d19661fd88f68c930dcc22484908c571e4c196429f85c2108414f40098022002407b45e58b3228c2064c62b0eb2032414487250f6a1792126c24d044118ae3dc80c90eb218ac392863d8aa20862315c2890191179659c88ef035a1bf22bdc1c70a7e088c11e858682c317ec12981608aef05b40ef84e48aeb08d40f1457185c216cc03286490fc607040e480370c160e9407583c88abf278456144eb855213ac0b142c589560b122aac27911c9154e02084e48aa3093431882150e85153e33480be8a83084c5be447b88260a9a23cc2a108f2) (q (ReplayFast.packedGroup 6 0x784497403f851e0a4422e803f099223b405c80a88403012c1fb845d03d229d42ac85e7079e041c100827707aa0f6418282f703a20e5c17a842b05dd012e1fb81e90512117453a8661001a2c542f380d104de0a4c083804b033a09da149c6f516da2aba025c45d07aa0e84149820102460d8c025860c83d30fdc330800d0bce0a3c148845d079e1c44083887d052609dc1ea83d90f8202240e883970b260bd432689fd0ab2080426e830508560bbc068826f03d2048a177c3c710da166405f42b9828616e2138c51505f219c4187420188ba041c14983d9007f0a3c14884d3007d07c61fb8a2512260c1c24541a390fa111438841318a161c4a084c50b0e7500ee1fb845d0bce00ec1e782b90bba0a3c062843d08920f1c1cb86591176165a062c5e7051e0a4422e83f7113e1234192848b0a2213241b98107166a0d82054c45d062e0c8433183610d0a19dc2b0837f05f2123c5b58107099101562de85e7051e0a4422e8399088a0fb457e83f7144a0c9401f4033864a0e641db83f5021500a62d8803280330aa41278353028601540b1802902c9003622e85e7026200641e7828d0d4209c40d880a9018a09e434e810903460c1456c80410b5e132c19e8547001a1efc21282ef111201644c98101026d068e0d88795032720ec0ff41098bce04c400c828d0d4209c405480c50a0a13f40c985af0211064e0d8879103fe09543ad41098a0a179c146813104e2006435081b1079e02a4062869d0bb609e402084e109960cf42a382c70a4214d408481930cea228456182ff047618dc19d82430ad9064e020878b0ee207ec073823b03be0cea084c3f7079e0ae42f3828f08ba0e6451283751226042c17c843b014e0df43378a41065103160d880c50e8a141427e87350e8201042d7834109960cf433a82e50a6a1cec4d48aff0c6e241438940c58c022d9c402889481531bdc054870f09fa1c2c27086f881532a4c37c409b818a251a00cc2710d4204c42f3828f052211741fb83cf057200ec00c89fd0b22164c2e285c307a602a4192809b05f219bc19480b906960d3c54184bf0211026e1fb832505ea171c1e7830506f613fc282830902120d7c34986bf076220a404d842501a2166c2cc85af01261d040f8870a8213110c04d85af0b621eea054c03f09be0c34225401987ee11742f3803b079e0ae413886a102620a3c14885590bba1b4413b80a90622141400c803f11da183a00cc3f708ba04c42f385dd05220a3c13885590da209dc054831109fa00642cd85990b5e16c41a883990f7500661fb845d0bce0a44147813104e217742ac86d104ee02a4188857f091e064c04f84fd02120f3c146801904020a042d485a50b5609a4135808b06a20bfc160839904de034456d873b0f76039e0e488a880330fdc22e85e702621b4401d83cf05721a841468af10cf60ddc2d485a504d2022c1a882c10b2a0e6400c81a301ce09ba1bbc281120a19e41038b1286230fdc22e803b079e0ae42e385650d621abc35b86710d2e1a3419083770a1a13fc18883d10b2e12741a8859901350c461928a43144a23b4188834b0d7d1436192850d05f228941e988ed0d7e16541a7834b097d0dde35b83210d6219c41bb837b14550c96341848c8153179c1fb845d00761a841478291064a123424580a902ae1322192c5e7051e0fdc22e855b0bba14542cb839902620c9434a815782ae09ba34ac5c70d461a52138c6a10262171c2f3828f052211741fb803b0a0e142c1388363062e022401f810b0d1a1a1435a86a884e30fdc09885e708ba029c52186d513fa164c1ea82710d951b5622e83f71486029c2f381310ab21b44365c6cb03d91b460e88271143202ca365c1b10a0e14044e886c9008216bc26346c98a021b164bb8a930eb5183e2ad86630c1e112e05c848b0896132235fc48b091e064c22a46a9944a23b42c989fd0aca0c94354837f0916056424746a98992115424646a188ba041c1fb83d905ea09dc0e8813107aa164c4fe8559016504c622e83f70262041c1ea83d904ee164c26e89fc826313e409844d988ba165426c83d282631a8427885e7051a117444483ef020213b457f81310e8a2d9c3a041318d521c3c3ca872b04f2019409882a901de01541a946a98c021a743fe870a89b3164426c89fc8d4313c4350873b0e8a16c417446a18d4216c4382869d0f7d1a8635082e90e1d1a8634e86918f7e00ce01985d88d0f0194210813a8bcf11741fb88710bce164c2ac827307a615ce0e885728d0702a4245467f84f2098c15440a788ba029a33ec41f078d19ce30282aa8cbf0a342c588eb0bc609cc04f8511045e26322afc1210abe048a0bbc5bd11d6178c13a855b02ee0d7c4ba46418c0a2092011c2890ec6008c39741b78a7e28fa06ec1b701ba09ba315c26b068a053404e425b84f2253a126c25b00e208aa0a0c58b055d008e3da8023066a0cfc0a086a9041601e4126802f14f1008e2a88a7900462a14313c14b02ca01cc03c86370689008e3da807d02ca051c0a186a9005e1c7c011822b040e0d543644625870e1b3a30ec601131e1d8a1a9c24f04c2050c1a2431b863a0d4c18d44d1852e0aba132c26509a1186614681db813e076a249c38d09250e4604783908a5f16dc23785ee834f018c0fc4011808206f454f889b0a5e147c1a38011034e197230bc43508fd) (ReplayFast.packedGroup 6 0xf5615887310b7a295c227874b043a0f5418786c7119613e41fa43d58562295c22284510e2a0f54196875f0a1e18141298763012e1d5c20c849b092e0e0c234897c87ab0ac452b8445065a1d7c1cec60504f61a62196c5070e610b5622b80c885631194158852508b90ac63a5821d08520cb415885010e610ac615883b107aa08743a58429061e18d43af86f90a4220ec16a83d90cd200cc46881d1073a2dea16ac21d0e9610a422a832c85630ac422287630ebe0f543a586c7043a10a443a88d1109e0c3c19682cd05aa0e743ab86350e9e184c5bd81d103b2011c20542b18e961d8c10e8429065a0f5437c875f0bf2232c398883b04f20ac21eac3d5043a10921eac50f0a4616fc288843b0ebe0b1c23c876310ea1d7c2fd883f07aa1d5a23cc5e107760ef443a8457072e11443028715149612641c1897c884b10a4290874b084a1cc4232875f065a20ec23c83d908a911e6214874b08ca0cb443a84bd04dd10963a58429061e1b1c21244658a4e11763ad852104de17340d8890e88ab13fc3a7444b8bc2178c148846487ab16dc23783d50a060e341c1847912f910ee292875b0a4209bc0d884ce8853113c4e044258b9a1bea1fac26f03662a6c344833087df05a438a43ed87ca0eac23f426584ca1d7a1ecc6050dc50dae1d2841306d5061e302818687ab17ec24c43d385121d821e8c25312390ede1f8875687471044511439f85d21d7a1bfc1c90d490df62fa875e86ef116c2e289cb15460c940b884c886e71004400850f0e961b1c07088b113460ef40d882c715ba1d6c1688a4d061d0dae10982a7102a0da60c2847e86c316f453743518a6a2cba1a7c3a70e050d2e05e8107074509461c582508683143c272433982fa10e218bc0430a3d0c465758720861b0d642ec405980b229ca185c69d0f2d0c26032842302710c1e02f8a5085df1f0407986da85cf22f43ca42b987520b0a138cb4b1389096e29885d682db05b40ef84b6846b040413b420181e6016c099406d8ae201b20f8c499092e0e1c2144097807e181404b83870932115c36785bd0d3209ec58281ec812f06a404b878b000a1d3a04bc3cf05fe06a401f86050d32025c302827b085207b40dcc49b025b0e342c540978c0a1a642de83cf0bb609e409684970936115c1c685e10d9a156440282af0eaa16e41f786df012d04b63028699025a06e40b1808d071a052c24184988373181434c858b025a0abc15c8162830f10740c341a98bb60f3c01f80b98172181434c81a90b72050c55381628353181434c82af0b160e3424d841f04f502e6302826303da13442c5838d0932120c19f814b02c6059407680f500e602b419d86370f5a0a1c0d481f8809700fc02586f5020e0ff413a82910d820a3c2af80b90e2603440d1872104ee074414681ed03721caa0f6c6050c5d06e627e84f10a0a1c9c38d85b305c2107416483c90bca0ea41ed40b984ea0a340f3827b01720ab20d1c3fd020e0e6445980e111fa09bc0918121004228dc18580a30595012e02587130e2a09544ae828d04b6162a054c6030121012e025872d007e180c517810a8097012c38a80050151012e01f8721083e042c27c804b02af142c38d41318b8627e2085c5010e4d03162d8815a81731814054c5070e55029e3018a2e80970b240d8826f01a20ce201fc5e700760034019828d0bb60154054826f01a202e401f87310f6a06b447786a6807f0fdc22e804b001a2c5401d811b14ea0a242f38661014e142c01f40a789f20fdc22e804b14ea156405385e681730fdc22e804b14ea1564144803b023619840068b150bce04c4389803f09f2029e52180a70da207b2054c5e7051a00340258289007600cc2ed8055015202e438a81310e261de438d84f908b102e62ed85e7051a003401d803300960a2402a80a901e205a40b18033007603c40a580b911d21aec33240b9836200cc398889509f201042c240a98bb6121415780810a0e1c4c2a8873081031cac2a8875e80ab09e433f84850559012e00685e7006600ec1fb828d08ba176c02a804b0e5a055c040857d090a0ab413c85070e8d02060d887e50cfe1d1c0dc87db06d216cc19e4055801a179c054803a809700cc01d80f107ee179c330811b02aa05a400683b1162a0a34025809f00aa1e5c2ed81a280ab2e1424a8a0b0101012e22e8291051e012c1b1808909921a3435a80b908aa137c195839f13fa042c514856480970c94264848c806700ec1fb800d0bce0a3c22e804b0f82031401983f7073211745128b15051a176c221843b00aa068e0d187e50cfe07a62858746834715f4284848506d61d1a02ac05505f227f433785c30651031601d800d0bce012c054c28d09e213e43f2867f0e8d01562ee859709b209c2025c03b051202a402a804a81530a2422e8a75007619840068b15018a1114025ca010e4100ee1fb845d03d229d42ac803b00961c1408382770ae60f62025c1e9001a11740d181f100a900ee0f4828908ba29d41e7804b04021bd4054830508560f14282803b0b662cca054c3f703d20a2410086f50bce012c22e8a750b7a19840068b150dfe00fc04f82350152136427685970e160e5c17340a987ee117402582010dfe179c0068b150cc207a453a8289007e1bd404f823505de0a3405442ef85ea2c0c56d42358d761be2054c5590166058c0a1809d046a))))) (q (q (q (ReplayFast.packedGroup 6 0x6a6200800281330264150417b876e000a0bac27704e605d418c82fd0c9e1834526820482e704140b9846102f5068e20f84110df223243ab419b883a00920ccc1c106fd04f614688c8825704ac0cc8605027906660cc812b832e1d5420080030ec2058c09585f7145e1b22095c1970eaa10040018761060a1d8c0b7803302561d5c080827504ee2a6414681d1023a084c53e83df13f60a042d3859d04e2147405f41998c4a04f20cbc19904f21cc40cb80f1001a0f143a782e10a021d6a0ccc0f1032e00341e2874f05c60b6c57189f6832f1084006874e83131d6c465873082ef07d40b0c05f0b1504d6078875501a21cc4465875b026a000c3b08a2f0c0204f6283875e826b034407888cb0eb61d541f884050eae1d3c49882728257079c3a785db007e1d5c20d812b02c204ca095c74f027a058c068812b04de04d40f58276827b00fc3ab841b0bb604f43fa84ad02df060430b413d80b60a3457381430d4a21bc57041358202045c398813d0ec600fc3ab841b026a058606888cb0eb613e426b413d8bee0a64156411784f2019409c841b0eae00fc3b185f7142e16d2072cb730b9e14ac19340d7857a1132052c00f003713fc3ad400f80361d8c007871505122b1c3b0400f80361d8c00785b3014a0e942db83cb01ea03b435280b3895609a42d640a580361d8c00785b3001a1be405283cb01ea03b435284f7094d029603a83970b461d5c083830505fe09dc1eb81d105ee0f8200dc00f0b66003437c807500361c5405983a30eae041c052877b07960e5c1eb82f70b460e5c2d38757020e176c4648277051a074414084e30172155a052c10700ea1b1c06880a50242048c02788c9051e0662059c00f00361c542d9803f0eae0e941e580d101ea03b435288b70956132a00dc5b305121d8429d807a801f003437c82eb1586006c3b180d70b4a02cc282875f001e04743ab88c900760a34302823b05060a042bb86a5029e1dba007c7610b4a003c00686f90ec60c14072811703221c5457484571552241208bc0750ec616f4217864905121c54574845711d62a8c2f0848f052215841bd89e481cb0e9c07240b381ae169400d85b3001a1be4182853b0bb21d7c12184f3016503962088469114618442dd40b3823a1d5c17f810712da02ca06bc2eb074e18dc2d985ad095600e611d86a480370e9c17585b300720f0406b801b019718dc2d6401b874e003437c8075060a0104255801b0d4a289c1d7875708ae041c51e403985d616cc42280cb0072035e27b815e80730e9c23584390c7616cc255803881970e9c17585b3001a0c1421584750b6e10e44e9801b09d2032c35281ab0aa601ea006c00d00f714143af40398c3e16b2006c0390eae0c142be807b0b62035c1be8763001a107c2ff834f04b5035e3fe89510bfe00fc3b1405580aa1d8203dc76100721d5c02ac28907a21c540d4876280730e9420a80390b6622644f7881301e21a9438a80550ebe2d9c1e9405589560e94144876105e22c0201cc415060a01ec3b0803900aa0f12064c267016901ee20a85b114460c343794075860a0fac1fd84090eae01ec03a87610b62288c06486f306b2175a064c5d106a2025e234849680f7102403a86030ec101d61fd8757074a103c37c83eb060a00e41e383c50b660156369828907dd00e6078891c80571014001c0550056066c001875f022e038c38a80d10b7a05a40b1814b028e050c35285b900de01ec2c5809d12fa0abc107856b0c0a0a0444685a90a42147a015c0030ebe045c071871501c2035c07280d10e961b1c30986430d3600ac1a18323089e00e43b185bd113e058c04b8b310a420d240a581430eb625f4254807502e212440cb809f013a083c4b54075828616e422586050ab20abc13e851e805700ac02ac7630073000c3af811701c6094c38a402b8e96045c06b80e50d8e184c0b0860d0c661aac34d80030ebe038c38a80e10df2034401585cf02c605a404b814b028e050c5bd803909ca14b41cd890b13e100e60e885b90bb6171c3a586c70a1e0cac288897d089601ec03a865f00aa1a9404e8731041a075c0f282448057058434d83b3088a11042cb830f0a2a025c2254003822e038c38a80e10df2035c07280d10e961b1c0b787630b7a14a40b18169029600ac3098003076611142208597061e145428785e112fa115c1ab80c9084614143a74003822e035c36380e50e9600ac30d866d0006183406880e10df2038c38a816f0ec6058c09e81690b7a14a42be85cf0a4e148c272839b13e20ddc219859705b2115c23184a5060a1d5c536841906c6032404f80388057045c071871501a2058c0a58169028e066c352807b12fa01bc2c58143013a083c140859f0b5200b401584fd09961d6a0b7c32d022e038c38a80e10df2034414c827909d505862df85c1061d045e158890d07aa0a2438a81f102c21d8c2fe8299055e19ec297824f022e11cc0c4416183e21be415881610ebe295c2e5844f043a0a243a586c702ee05bc147855f034604043ab850509e213f43a7875b082e0bea0bbc8c902ed07c60b0875f04de06c41ea82790a0a1d3c0fd896f061105860b0876307aa04b63028263055e0a344758457025a12620b0c1610eae17e41d883d90df2128c0f843d987aa098c2fc891682c316dc0b043d5865a1d7c1588a5708a21c541ea82530ec5) (q (ReplayFast.packedGroup 6 0x4c426d81a10d01003e00780378006006c3a7400f801a1d8400380030e9e00ac3aa81970b66003c01b80f505d62ddc1e583a5085500360068731000e000c3a7876100561d5402a875f0c0a0f440f6876301720a34475841108ae125a02ac00700061d3c3b0802b0eaa029402a8037051a0a640308762806f001c33d80370d4901862de800700061d3c0158755032e1be40d18879119206ac3ab405581ea058c0b4806f028600b404e877b154100de1348b5e801b000c285874e800f000c3a780070eaa00ac3b0800d004b180403d400d80061d3c003875500561d8438a80e3001a1be4012820f145e1d6a012c0030e9e00ac3b08603014e02440c4400d80061d3c0158761001a16bc00d400d80061d3c015876101c600341078447040a1d7c4e88b86801b000c3a7802b0ec2029c00d40078e2a0a243b080bf00061d3c03a80c5073e0de442c826f000e003437c400780061d3c03a82890ec2031405f839f0e961b1c0c88205000e159c3f88a65087e1d6c08180a5036a0d02003c0030e9e267c007400380061d5c012803f0ec6001c3b082890e2a0a6433d80610eaa01543af850709e213f4398875b03320b22012c0610eaa001c0018757083a07ac3ad803700aa1d7c28380250e6101860038761000605ea003c0030eae001c01f80a70eb6180c27e85010ebe1cc413182af05660a3413c88c90df1001e3b180070b5e07c43ad400794fe1d8a001c00708261d5420d86f9082e0f3c3a586c700061c5401ac0e1003e22c425d88348007001c1f584130eaa000c3b0841b0df2105c01a85f70c021d8c3af80030ec21d2c0aa84fd0eb6188c07089a30516196c030832707f20dd41b9845706da25f2030c50f0b86156c4be85e108ae0db201ac00707d6104c3aa80030ec2106c37c8a2f0eb600d427e836d04b5016e2728327131218fc05d816b027d00d61f580348073139419389890c7e04fa01ac0030ec228bc3ad815500061d843a586c70bae00d421a85d50b3e2194030403580061d8427e8530800f00d401c8755000e1d8400184070df2016c04c87630162047410982a702260a2438a808504f22e04095409980721d540038761035200d404c40b18b7a06a400184070df2125c3128457134e1d7a02dc0390eaa001c3b081a9006a16ac1d58497093611c410e400780721d541e7805b0e2a02c437c811709da04d439883cf006a00e43aa805b0e2a02c437c81170966047410988dd054e144c308800704d60d140318842826b0f3c01c875500b61c5405886f9022e04a606d88ca822f1d2c363875b003e029a058c0350122016c01c8035145e1cc438a875b0f4e1d5202dc03500b617542cf80b1051a2412058cab700b600d451785d716b200e42e3875b01621be431283ab022e0a9c3fa873081630554058875480b7016c37c8129006a28bc3ad80390eaa03844658731051a04d424b82af08e2093a09ac0390eaa101c01a80e1145e1d6c0aa85c70e961b1c09a876305220a2c32b86550c7209bc4d1813f1312293209ac28d006a28bc3ad80390eaa038446581f30e6104a602d86f9006a28bc3ad80390eaa05542e380b18e961b1c030c0e104ea09bc081876c80b700d4058812900b609e408b830880b704d4457813300c2016c4fb4129816200d4517875b051a0ab413c873109de237415340b1806a28bc3ad81010226021413c81290e6222bc4be82750bae0a3428b84ef04260d3411b4085856602c4156824f02760a3409a4039806a210401c8197006a0e94042818d055a09ec1a982ae831b1d8414682990b161d8c2de803503561fd453682650e6100e638a8039017f16c41e940398e2a00d414485d50ec100d601a87630bee1d8448e818d006a1d8c2fb876103521d541d285fb0ebe16dc0cb82990cf6144c2788212806b06342ed80390ebe18043b081a90eaa0e941448715032e021401a82a3017e1664141816f130102fe1d28085120a2ac4559897d0cf60a0410886a4810b167c134826b15621a9201ac0390ebe18043b0818d03521d5405f82890e2a00d419f8ae90296241423b87ad052a191a01ac18d00721d7c300876103521d5405f82890e2a065c37c889d0eb61ef441d85db0e9602141548619006902fe3b081a90eaa1cc4280889d0eb500e605f85db031a15f424284f1023a084c0b680390476117c0c7423b842604741d6823b054e0da41ef418f831a063c0b68213023a1a9428982df00ba169c2d5831d15f612dc1da839505a60cbc540418f82da084c08e84af0a82019413c86a50cba0c6c18e8a7b072900e61098085031e225c01c40bf8afa1cc412187f50bb6084c08e818d017e0a5c13a810107da12b2121c7310bb615f414684f5017f063408e8213017e16a42d5826914fa0a9c0b7810104ee0a140e8854e817f0a04141816f017e14742ab4235846a0a9a05fc11d07be29f42d380bf04720a020c6c6050ebe13c40c6421d87020e244be8aa101390636301860504261d7c3b0850709fa1cc43ad8041056a0ed40f082d305121c542f4838900c60c72095c12b0e61026620b846f013214ba0b9c18d052205ca107c4b3161620d2106c423027508160c88718831f0e940c78b1d010907d621a8181830211f20f8c4ed09fa0dc43af4085823a0daa01bc4f109ee00dc3af874f05c2107404241eb89fa13fc3af81870e9d06ae1d2811d11f5) (ReplayFast.packedGroup 6 0x16f402d8121024e0074044871b0c92013c01f80bd087a295205ec1e70d821c5c05e85970206067c15e8608817b02f431686290ca6186c190835f0492080c0ce828f0ac608ca044c26d05121cac05c86f5081a049c00e81e700b61c8409085bd0d821c5c1298727010606d42e7868b0892012c0818a4d0c2a035a041c2890a5614942e485cd0a4e1b0438b801b006f034c25c826e803710340b880830576116c00d8231006e0c94044860d0d6a05d40ec8564810710340b88329006e020c458887e817302e4144828d053209cc13a802303a204042de804b11d6001439184570e420e9406340b981720a2401282af050a17ec0f9800500461c840258723074a105406180c90d7209ac46240c981e60f1a061c59f050502e614480250172053c0a880c9055e089406185fb0d7200140118721009603cc39189ef082a09741e2809d0cba0932064c0b9086e10d4144828d053209cc13a802303a204042de804b000a1c8c39080c7882a06ac2dd81d70cd21c4a061c289017e1c9c33f85010e2502e614480c30172036c06a897881870a24012882302a60a5c0be82af0bf60014011872100961c8c1d284150b76080411286b881730a2401280c7019a053405c81cb0412070c13e8979013a0abc1548385120e18142fd80c902de008c097804b0b761c8a05cc0c701860a2405c828d0b16291c03b871312f21fd413840b9829a0a2410f807706b6001404e872104ba02e2171c3910b110636030818c85bf06f432042db804618743f442d3870614f204bc6050822025a0fec88b0b1100ee01d81fc8523005c3a2402785221fba001c027000502c60588002814b029400142cd8c4e000a02cc059000506de0db80028563201c001424d849a000a10bc21700050a9e2bd80028543127c001429f8962000a14ac30100050a461df800284ff109c0014271868e000a002c0050005047e08f800284cb1634001425f8772000a12eca8f0005096e5ad800284b31a7c001405780ae000a125c24b0005095e591800284ab250c001425396a2000a122ca8d0005090e270800284772be40014237964a000a117ca4f000508ae26a800284531ed400141bf837e000a113ca97000508964928002844708a40014221900a000a10fc7b1000508764ae8002843718c400142198432000a10ac8f50005084641b800280e701cc001407180e2000a107c21b0005082e10a80028413082c0014207843e000a102c539000507fe29b800280f301e400141f38412000a0f8c255000507ae11280028397089c001407d80fa000a03bc077000507162a580028327153400141598446000a07ec22b0005036e299800281ab15140014087838a000a042c1cb000500a612c800280330354471401783d600a438780170e56079c00c840d032203641378127003a02142d887bf088e100a042c0170e5600a4387801901b22a1c3be86eb006a1a4200cc0170c06021c3e488dd00521c3c00c82570f7e1cac06d8407010a0484080800309c21f642eb853109fe11a42188794810b00a4387801904ae1efc00b872b01b6101c3018159077a000c41d84e1023e1f64146858b059a02143ca408780521c3c12b87bf002e1cac06d8407020e0e643b28120810b00a4387801900c60e2405a82f3010e23243e4402983d6006400b872b005202443df8603010a038c3e4883500060b1c27084af05ce1f6200cc0fd0e1e005c39584f700321e543df80e304de06c40c940fd81fa07ae3f2801707cd03f60f581f10fce2a9407e41f18fce167c2cc89b30532139a0f5c11b002e1cac3be86eb03d616c42d787bf0fb201b458b86030006047c0f7c28d03b6162a0f5c0170e561df4375815b00da1a4207ec0fd110501b601f8034803301b400c41ad8832125a00cc4f70f29005e0d687e500321c3c01487bf01c209bc00181ad0fca05543be86eb135e0a2c3ec8657149a02dc00b41ad838e1efc00181ad04fd016e070826f088a0f3400e8402802f1ed42b78016804303842c985c3077626fc010805a82ef114c34740178f6a07bc00b401984f207ac068826f03620064146827303a205dc14b824e83d713ac0b0c28d02c22ae20e3c6510005070e1038002835308bc118827282f305e458841a38442000a0d0c11d0a82084c032816d112e182a0ccc5c313d504ee396868b089227ca08ac6f5020e1c8a060c139018204ea035c7cb0f8a04542d786030ba5009e035802713fe201a0cbc5b30b4e286c14f418f80061fd41468804831b21340014189851a06060018605100905ee31e800282d70a0c14084fb112206042f941358c06045c38785d50b5e13f4385412b9526000a08bc0c50bfe175a089c549000503162a18002817f14fc00140bb902e000a05cc0cd01860f2a058c1c703fd029e14487270006189c052863d0f7502963da81ad0d6603b453b409988b2000a042c9b3007e180a03dc10707e6048a03ac6050b1e126423685b880df26bc00140618386000a02ac1c7000500ee43380fa806f2a8c19283188067255c001402b84be000a012c25d0005006e22d8a1c801f08bc176400d80761c1a003c0330f6d000e003800d000600943a7400d8006001c3a78a2f0035001e00380030e9e1b1c3b0802b0eaa065c37c800d006e12cc007828d0532162c464827304ea1d8c04f8103020a16f447585e308b608bc190862d0b2e))) (q (ReplayFast.packedGroup 6 0x1c441fb8a33007e041c0af83e105ea23f41eb87c1072e16cc16482e1079603b41ed4053808212dc3e5805300ca1f0401f815f04f2155457f81fb049e0f6c074810e803b14143cb85070e8e13f43ed80a30e2213c428387470a0a1e5c27e87db0afa007438881df03c20744020827704e60404083828d0f960ed410982290db6039c0b78a710b3a145c1aa84310356060c4eb422984d6051c141401d89e2141c3a384fd0fb61e04377801f003a1f0200fcb61003d04de13780d104f20194106803f0f96106c09b810104ee074413286690391085e03980790b16089436d826b028e0d12105cb37025d020e04186d3025d080e27c87468403065c0c7809c816b083c05a41fd82f606820c2c1850671074e05881d30ad1053e0a78496815f0a1c21a8499015e0854043863a83d701cc00441e580e604ba0ecc00904160a120ebc3e503a706140de41cf828e09120b2c14b02c5055603e80fc80ff055403f40f982aa03e2004c1650011059e0b3800882c7058c004407380e6002203cc079001103be077800881eb03d400440e981d20022076c0ed001101f603e80088297052c0044145828a00220a1c143001105260a48008828f051c00441c98bb612120dec5db08fd06b62ed84808357176c2bc400f8be6003a0d4c5eb001d068e2f7800e834317b4007419f8be2003a0cec473001d066e2fe800e8333073c0074197853a003a0c7c29b001d060e23a800e82fb074c007417b8532003a023c047001d05de2fd800e82eb17dc007415f82be003a06ac4f101a90206012808082e316f42f1407184d2085a014c02904b1015e0388056818f12a4063416f8392260a0b5c017157d014e0cb805282d316c411d41618b660cd43034157821a07aa0a9c02900b105461048316829f11bc00740a988420682052c0a90fb60a240e380090f760b34052414d84c6181448b409f813e003a09dc30515ad04c61d3867c825f05a400441198c0a0c4a062c601004a03140a0838b15c9031e0ff82b080eb18142d984cd03ca06f456183a700ea0e342c1809d08da125c20f827b018e19ca08ac57505c6078a085c2390a3d041614487c081ef00fc3e540f38a1625c4078c1170f2d039614480df82f6002206dc2890f2d035e2d988a480570b9401540d58a0e13f428287470fb6066c3cb40cd88d206b2064c1070f6d031e2368818817313b427c8740813f0a6410e4087849e021c0d1409b8ffe0a1c14281830231020e1e2805b81e2002200ec0550591003e0078749003a14043ee40538b660b841ae80eb0752283a025c2290011009e20d811d00a5008e0b082a8803b008c03787e8801f008c3f489b103ce0b6c27e829080130024393800f09fa1caa00cc1f10551003e0048727001e1c8400c872f019200742cc859d004e030c0c0816f01721844025872300b60f8a00ec0190e5e0024393800f0e42012c391801d00b7104c27f871a803b026c00c872f0192016c37a817300121c9c3de800f0e42012c39183a50b7a171c360801d010606542e7868b090e0f0c1e38aa301ee0bf409d80b709422c9a02dc0b90191007604d80190e5e03240b9805b0e26003c390804b0e460e942be801d12d1026e02d871303da009e00c872f0192003c390858b004e115c02587230136181420884928137162c04f80190e5e032401381790d8216f414685e303520bf419082750b8e0024393800f0e2e0aec07280b90b9a1bd409d834b0261016e004810a805f079c13d4019804a218a004c0c7001e1c842d9800900b61cac3028025017e006402a82a7005d006600c805b0e5600243898605031d016e2788018804f0a3414c88eb0e5d00660078721003216ac1d383a901aa085c4494019804e1cbc02080190012003c39085b3016616b413586b900960bac1d18722804f006402d800980121c6c01380bf0a0a1caa013c0270e26002438d800f0e4213dc150402f83e203f412a87330176131c05785fb03f9009e0ab8009801e1c842d982e101aa00241e580d1116e003c39082e1099d0026007872105c2035401385b30796002400787210b660b8406a83cb06de07140ff8979017e009c01786b90c7618dc04d83af10920a5c240402f801e1c841b787230b660b841e5872b005e0b241b0872f053203342d085a902d5033600787210b66039c066871281ab003c39085b30b4e0e9c1d4818d0d720ac40e281ff12f1033608a8a98804f003c39082e108420f140078721084203cc07586b900c2009a03bc26b05020a0c0e18151029a027410f824f00ee03f2063c06f0e5902f605f833c81630e9423d40a383e202c202dc2990bfa17bc02d891a80a701940b685410c15003e0298713001e031a029c50700a5016e239821a80a71cac00780bc8033057c08e872f00961c8a007c00f0a022bc2007c713001e006410e871280331bd4070826f080e1c4c2e387170d82016c3938b1709fe0a2c32b8621149a040c00c81210146014a02dc05b0485003e2e387170d820a3414c858b04e609d4397809f04c2074408080cd04de06c453082790dea003c39581f9015a031407e400f84ea04142038273033a06640bb82bb00421ab42f1844301be003a066c0d101c2291c37a40c982561cb2044c6050c49016e044805b018f071c39640bd800a1cb2044c4f90e25016e57784ed0e4d007613681e705121cac05c86f5081a) (q (ReplayFast.packedGroup 6 0x6201cc0890046006439d8039012215f40e440e3882a00bc10540cd80b6063c04f8163082a052c3e48271159503160448271025e058c03c807d02960052044c023003e0ec4072806d0a020082040c0810431021e2cf825d02b9017e03981eb02aa09f40434045851a162c475838905a9008e00f850100be011439d8089018a008c45c80cc818b017c022873b0112031409d4079825e058c03c81470d8503160f8860502860e3403988f102a9011600f8501008a022406f40458112007c0368291022e18143a384ff008a03c403982508113022402f8105022e04ea044c289011204d400f8129018a01b41488605022e022409a8119023e04f43e540c5803e01b427f80f08113007c3d382890112038c1378a5903620334062873c819b09e40f8821d051a162c18382728113114400f84fd09fe04ec04480f0818b1d1c30180cd018904ae20f812a8287162c110414183720882022c58b008904de097816300e6050c13d858b04360aa202fc05f025b140400f40f181e21e52095c05b013f012c04f40c58282175a04fc12f078a058c03c8147057d025e04b8217025d025e07680f50db5017e02f806d89fa007a02fc291030e017c036839d0521019613d826480bf0194144805e80db0194148812d0031019614881170e8e053408b871100ca01b43e58189119101b6208809f012e01b411382de813f18140e6406d822e025c4eb4065822e1c443c0801f0f7a07bc0c0403b89da007a01cc29100721cec0108279004a0a2409b80b480730394010c291004204ac3e0402783ae0f7a010c02103761d1a010c291003e13fc00f840100322c5c3308027056e00ec070806d02e609bc16889a3036a0a2c01c80210cae12841988a4c80771c4406286fe804f006401f803b04f204ac0a987cb004e1e5a01dc27910760c2c032803b03aa0aac300809e826f162c03981e5042a0c4208dc31905fa183432581dd159d02be1da80af096e09040d540b98ab2177c58c840a805f074c0178568813f006400f84ff026e1e5a029c28f059500be21a816280330064029813a8033006400f84fd023600bc0c5829080a705dc34c4019803e140400c404581020aba00cc14f051202e40cb81a3018605dc02280190ded0116148809f008a014c055409f813e1cea022c21d00b6059c100818f071e01cc02241a3803e13b427f813b014e1bfc13c8734832f053c002813a829f007c28081970382007c0bd81a3029e1d1a021c15f0086066404a41c182ea21020ddc12b0521068e0bb84fd0fc9065e00f819d032e05dc09d41978f82068c3888a1509fa0a440dd84ff032d06ee3e087110f0222c40dd811f051a076c10041a3812214043a340a7808e0094053419d825604ea0c5c025031502c6080810701621f2a0cbc0470e8e1e5c13180a68327057c0bb804703f9062e0bb817b055d059e02d8686807708fc01d40ef84d6073a005c05b02ce03bc005861e82d7057c1d5818304260fa20a2c14502c5059e0a580ef02ce01e431b416980961b6c074826b01dd05060c9814082a306640a8415b8296059a029c04b00b61084029859f0b5609ac50d86a680a72b8c029415583d62694097413b803e13f40b540b9817205ec0aa824f033a04ea0aac19b055d053e0f882ae8277066c09d81a30b4a065a09cc27b027102e605c813f8336057c0bd82af027e086a087c411029d014e08780530139050610289a8826b04d438840ef821e014c077812e814f05dc5b780d4803f007c05387da827f06740d1413b82f607b209cc19b018705ec15640b58552020e041821a8143086410d82a50107050c0ec405f883e016c041401f8142007c30087d90c0605d43bb86e500be10342b38101007e01b43e287bb016a13c405840b5803e180456c40af8a32145c1da402384f2058c0a1824f0045028605787bb066e05a410280a0815f007c301817500be038413781b1081a268c0b985c70eee1b9414586570caa18e409f898915361d040f88237015e20240d080630bb102be0c9815480bf007c3018175007e1c2c3e286010fb21b143a08279043a0a342c5813b04ea017c3c88101083604e2052c079025d02864048063829607ac004858b041e0a1200fc0af01421c2c00f80630eee1b9403685d7040a064c0e08808803f028438580630eee1b940528841003e1eea057c8410f7502962eb820503261754404817b0296030a050c0910141018e2eb8205032620240ad80a1014a062c2ce859f03e2047c0a08991015e0e2403180b48317045c56c40a18d921d0203dc0a102f2062a028c0e1009a014403d41c18baa06862cf825d029607ac0ae419f86ca0bb44554197833e0a040d184fb02bd063e03e812e82bb0d140a1809c821f065c0874053831e014a087c143050503be039809c81ab057c100804702ee0682060c07901de04ba029c1c3050100660bd8018803b13f427885070a0a00063ed80410e8e1e5c00e80530e2200040e881df12c21f2c20b82350b3a0eb407382c280a714143cb84fd0fb6141c3a3801d00ca108c13c820d06120304080896d03f628b40e086da800313c427e87db008214143cb84b70f9600742838711000203543e04001820e0ff4020839901c226fc4148abb05ea0be4049866f02be199c46482d9051e09dc000815c803b14143cb85070e8e13f43ed84f10082007425b87cb00a6) (ReplayFast.packedGroup 6 0x18ec4608439052e06b201bc003008203c2017c0410276027c030855d0cb9009e005800306660104078811d0082084c0d2813a8017015409d400380de000c005813e802302e406289d6801700fc00180370fca057c02180270f2e0de420480110082002c42c826f036200bc0bd822500760ec42ae82ef02f6089401d83a70aba16b409e833a807f000c01f4043807601040698055029e09fc046855d057d00de01d814d013200da005c00b002100fe00882890017016c0c7800b018a0542013c15f002201042108129008606940308085074e0b0407581528023009c008402182ea0362008c011007e02940bb80470286008201fc003004f044c19b40118b8e009c008800300aa04e2013c01100060a240cd812902be010401d80c3021e09ec17f80d3029e019c04981df057d00460018011036209bc030808501a20a24013803f00870214030805502be010401d81a50582045404f80e30332042c021403f857200ec422833b085605240c18438804f021403082b90076013c1e540118006057c020803b017e023405883a70195000e0088003004e107c020803b007e06c4030808504de1b6c15c80d104d61e1406b83c90262146c10d8013016e087c104858b0136072c0568132807f01041d8803f01d60bbc0f98269044a0b3c0d7403f804e00ec098802f80820232013c03f0f960e9408e803b0762009c07580b305dd009e01d89ee8007004400182890255008e4b880ab0521000e00880bd0512016c01f8061010a063c0118003159603bc35e4003810a018415c805500b600ec20a811d005e009c1e482c1016e000a05ec2890082008c046c03b017e040c071402380b60592001c0eb0076105408e81111212211409981bd011a000a004c14b001100460088023014b00743f24023851202f4008810700c2021415c8055004600ec05b83cb01da0292083c0bd00aa0184020803b013e19740768136817b0a2402580bc815725c405540a58076051c1d1878d014a034414980f504de1a9c35e8107146d029601d80a50c89051e13d81c904c902f6020803b020602fc07180b1057e0524076816280cf03b401d814f0206038c0a48162804700ec02781470252053c1038061010a09ec0118067083a072415940238572013c01d82c1051203b41e54011807602640a68011003707a43cb40118076053401180bd00c2010403a809f0cba0264008811d08560a24076884504e2038a008c03b017a01840208075013e19740a680110aba038a00cc2c50031000600d800082e3006c0cf40d781ae0062063c0c7003100ae0158018817b02f400c416f85a60062001c00300310216042801880ab015400c40a381460062035c01b00d5044e089801882cf0a5400c4161856200620aec22f00310556111801880c3018400c406f80de00620a9ca8b0031053e14f8018829b08ac00c40b3816600620a3c6e70031050e0db80188023004400c40e781ce006209ecaab00310106020801882770cf400c412d87c20062094c2c90031049e1c9801882470ad400c409981320062090c18d0031046e12f8018823305bc00c411584b60062014c029003104164ed80188207095c00c40ff84aa0062078c0ff0031019e033801881c72b0c00c40d9945e006206ac855003100ce019801881a7228400c40cd84220062062c1ff003102fe265801881770b9400c40b9838a006205bc4c3003102c617580188153130400c409f898a006204bc4c70031023e2678018811312a400c4075817e0062036c0bb0031014e16e8018809f0b8400c403b8b66006201bc01902be01042d980bf008e02f40b08115012900be00c80410dce026405740238032181405f802500ea161a010c0190082057c023817701aa025404581a9011e099c5b781e305fe060c2c2401f86de006200dc4b30033006c00c80890ed600dc58a401b8112007c00d819d0f81006e144801a803f04b4010819d003e13b400d88610032008c01f801b005e0a243e5402f803e02a427f80db0035008600d802f14be008c00d8289003e232c27e8020805f00bc01bc5b105d204ea017c01b005e0a24388402f803e006c14480d911961d1c0f8801b01b2008c0c8840d00320484081801f0f7a0a24377826f036a18340d8812711961d1c27680490dde02c40fc879703a2013c1b182728037067400d8781003625ec00c401b803e140400f801b09fa06ea00dc01f0a0200ec00d874703e2085c10a8096803704b40178661004601b400d843d0892173400f84ff0032008c3de8173007e16f42068089006e06d413684b50b2e014c58d4037803e006401187bd007e022413780d3057a2c9c25f844d0cd60b5a00dc01f00321ef444f8037003e006401185bd113e2dcc295801a807700ec044802f025a01b43df873b03e21f0406280890e76007c01186d9003209fc3de8173007e1edc2de840d01a209bc0da809f087a112427f84b50f16165c05b828f0236065409081030696185422640b7803205c405c88ea80a7040c090827502460654029405f8b160a5c02f409f803216f404486d90046007c44f8b730a4214ac00d81bf016e1b0a017c03b005d00e602d8421013d00be0ce808900721c141498019004600fc38380890e0a007c01784ff0dfd00be011802f003100e60968019004600fc01c80e30e7a02440e4857d0199038e02d802301c6)))) (q (q (ReplayFast.packedGroup 5 0xa3405a400b8016000c0f8801301720314031800f0021002e18281e70006002c0f880750172031400b800100c6003e10c8770800f001c010802b000e003c3a380150f2e064c28487e4802b000c3e080150f962bfc3a380150f021bbc00187c108021f2c0288711018205a200ac041024e0ed409180610332074413b810102d6004400a803780a6023a007c007001e0a240bd80830431003e003800300561cec007878b0006064c28487be801f00ac00180070512003c1fb802d0f6d003e001873b0512057c01680370e0a000c060800f01d2012c361400f8006058c09781f500fa01cc100800f033205f43b881450139003e0af800e806f000c3db876b0082037406489611472074404982f5063e1fcc0bc83a1007900b602581268057001c015802d023600dc00b401d8512007201bc1c7003900b60f38305014e005c0e380008057000c003802b0f6e0fdc001802d0f1600c608d8505002d00b60f880030f6e1b640f3815f0082028c0538705002e2324064827703a208b4066812d012a012417a83150ab228ec092831f02ce06542448521048e1602015c193002e000c01580b9018a1dc401685050f1500b6091896f02d500ae02a800302ce004c0b680bb0d8605ec03b400d880203840b980dd04de262c0d98171051e0d9a003c06f000e000c015802d000e00340188797002607a2018c01300060394017c1090f1500ae29080b9018a004444f84450ee1004e001805503e200dc0b3400d80e2049c02a81f102ce04640ac8053057e0824009400780561484006800300ea07240178007111e03da017c075006201d41328279004500ae001802b005b001c07280f680570eac08e800d085e0cfc0018041005600b4330802f05121f043c087470f2e1014233807a805f068406080ca801701540f8800b004f03f40398086801b009c001802f161e0034023806280630104057402f87560474013807503920cfc0018041005e167c054825d034202bc0d580f9085a022c01f809d00ca0eac13f8057067618ec21c83dd019d00be1d5811d004e01d40e48003008216b40598637005e09ec093842d007e086c159402f800601040a780e7058e2724018804302b5009e0018b0f004e00bc00681a1008f0a2449b85668087297c1448872805f00bc013403f88ee06141f14033806600de4e480fc805b01041da8123048200b2017c02b0b320cfc001825d034200b414487c10e220ffc3a3402d80820ed410981230356069411c802502b100ae19f8003008201540f8816701fa05644e4802d076a05b411e833b0356015403b862b00da0a8c5404027866601040138037005604ec01780610b46) (q (ReplayFast.packedGroup 4 0x1e00780090e221f2c5198006801f002400387110f021bbc1e7801f006a1f02004c289000f000400380a30406037c00080a3007213e439d40078002001c10b8203000207c402a8215049603ec0fc81a700ba18ac36d400781be001c00a873b004200242cd85a10b52006c007402180aa02e401b401b8296017c141401589f20002004c00103e20154004825d010e012c07d81a68013015408180bf012e014c0134007800e013c01d800900c2048403181048013000400480f501da13e43534009809e0022007c5a901122712004c03b0796168c01d83cb0ef6169c1d382b902c2031c05c89c4800f013c01d805501aa0574081808f0b4216a403189c4800301bc00040038c060362000c003000e00041448747001203ca005c0750065002614487470026141c3f24001800e002400080310f2d00060f383050002004c00b40098512000e0018007027d000e00580090006037c00d40038012002c001802e8013001c0078015042e0304004812f01d21b6c0f98154802b108c06f8003005601140418021002900ae05c80c5004f018c3b840218362018413780d100f10056013813a802718141c3802500ea163a008c6050281003e003800b000609ec00787c10dde1e0409a8747080e0c14016804d00d5003e0018265005a028438287b71192) (ReplayFast.packedGroup 3 0x2c07283b108020adc388800d0e8d002e003801704c6002a009c06f0002004c00383028027004c00087c1000e16f40f8800b0afa21e40e4891e8017015400580168027004c00e80188027004c00c857d0392016c13c8917055a093c0bf81628033004c00b826304f219fc146827303a201540fb4013802600042be81c9000e0064279879680330004536828d023d004e00b8013000200ec0038939051201d407f80550f021e5c38880970162064400c8a6503de01da009c01700130004131800700ea03fc02a80fd01620564039810d00d207e2003c06f0012001c052400f89e20002003c013000e002400080a30405))) (q (ReplayFast.packedGroup 2 0x13dc08b8006801b0a44005839d001318140488008800f001c06d400b801e0034003818b002e008a004c009001500360378001003215f40e4800d00260244101401381ca004a00cc013001a00041d8801904060a2404040198002001c13c801704c6015407f807503ee27240ab400d800213c400986610762) (q (ReplayFast.packedGroup 1 0x3c001829100021d1c1488001000a1cec20f80108003000401280750c0a00a4004827900aa01640b7838d03ee01fc0ab4007801e0004006800b0522) (ReplayFast.packedGroup 0 0xa800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2420920 : (runProg 6 (evenMask 217) (s2420920,get4 s2420920 0) p2420920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h22 h26 h27 h28 h30 h52 h58 h60 h64 h80 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2420920 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,(R u60 Z2235 60),(R u96 Z3305 96)⟩,⟨(R Z296 u69 69),(R (R (R u93 Z1495 93) u94 94) u125 125),Z2433,Z3668⟩,⟨Z493,Z1814,(R u60 (R u52 Z2662 52) 60),Z3949⟩,⟨(R u71 Z746 71),Z2048,(R (R Z2883 u64 64) u184 184),Z4099⟩⟩,⟨⟨(R u1 Z45 1),(R Z1123 u94 94),Z2264,Z3353⟩,⟨(R u7 Z338 7),(R u93 Z1595 93),(R u57 Z2493 57),Z3756⟩,⟨(R (R Z569 u28 28) u140 140),(R u37 Z1873 37),Z2753,Z3971⟩,⟨(R u1 Z827 1),(R u57 Z2080 57),(R u121 Z2936 121),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),Z2335,Z3469⟩,⟨(R u65 Z415 65),(R u101 (R u65 Z1698 65) 101),Z2584,Z3897⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 (R Z1904 u69 69) 101),Z2793,Z3993⟩,⟨Z894,Z2158,(R u57 Z3111 57),Z4138⟩⟩,⟨⟨Z185,(R u96 Z1225 96),Z2392,Z3610⟩,⟨(R u26 Z456 26),Z1752,(R Z2641 u116 116),Z3925⟩,⟨(R (R Z699 u80 80) u94 94),(R u37 (R u7 Z1962 7) 37),Z2817,(R Z4015 u22 22)⟩,⟨Z950,Z2218,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u93 Z1054 93),(R u60 Z2240 60),Z3317⟩,⟨(R u7 (R Z317 u5 5) 7),(R u30 (R u26 Z1519 26) 30),Z2444,Z3701⟩,⟨(R u27 Z509 27),(R u52 Z1821 52),(R u52 Z2666 52),Z3953⟩,⟨(R Z754 u80 80),Z2055,(R Z2908 u116 116),Z4104⟩⟩,⟨⟨(R u65 Z66 65),(R Z1127 u94 94),(R Z2273 u124 124),Z3385⟩,⟨(R u7 Z343 7),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u121 Z2519 121),Z3795⟩,⟨Z575,(R u37 Z1880 37),Z2767,Z3975⟩,⟨(R u65 Z849 65),(R u121 Z2100 121),(R u121 Z2943 121),Z4123⟩⟩,⟨⟨Z141,(R (R Z1208 u22 22) u32 32),Z2343,Z3500⟩,⟨(R u65 Z427 65),Z1723,(R Z2590 u116 116),(R Z3902 u22 22)⟩,⟨Z632,(R u37 Z1908 37),Z2797,Z3998⟩,⟨Z906,Z2167,(R u30 Z3167 30),Z4143⟩⟩,⟨⟨Z189,(R u121 (R u93 Z1279 93) 121),Z2409,Z3635⟩,⟨Z467,Z1756,(R Z2645 u116 116),Z3930⟩,⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R u101 (R u71 Z1988 71) 101),Z2834,Z4084⟩,⟨Z973,Z2222,Z3245,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u93 Z1067 93),Z2250,Z3321⟩,⟨(R u71 Z322 71),(R u27 Z1572 27),(R (R Z2461 u64 64) u176 176),Z3743⟩,⟨Z523,(R Z1840 u164 164),(R u37 Z2703 37),Z3958⟩,⟨Z771,Z2059,(R u57 Z2923 57),Z4108⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1149 7),(R u37 Z2278 37),Z3412⟩,⟨(R u71 Z366 71),(R u96 (R Z1657 u80 80) 96),Z2537,Z3821⟩,⟨(R Z593 u80 80),(R u101 Z1890 101),Z2781,(R Z3980 u22 22)⟩,⟨Z864,Z2117,(R u121 Z2978 121),Z4129⟩⟩,⟨⟨Z161,Z1215,Z2348,Z3545⟩,⟨Z440,Z1729,Z2594,Z3916⟩,⟨(R u93 Z644 93),(R Z1931 u166 166),Z2801,(R Z4006 u22 22)⟩,⟨Z917,Z2185,(R (R Z3205 u110 110) u125 125),Z4149⟩⟩,⟨⟨Z285,(R u27 Z1358 27),Z2415,Z3645⟩,⟨Z479,Z1761,(R u60 (R u52 Z2652 52) 60),Z3936⟩,⟨(R u7 Z714 7),Z2011,Z2841,Z4088⟩,⟨Z1004,(R u60 Z2226 60),(R Z3261 u125 125),Z1004⟩⟩⟩,⟨⟨⟨Z35,Z1108,Z2256,Z3325⟩,⟨(R u71 Z331 71),(R u96 (R u93 Z1583 93) 96),(R (R Z2485 u80 80) u110 110),Z3752⟩,⟨(R Z545 u91 91),(R Z1867 u116 116),(R u101 Z2732 101),Z3967⟩,⟨(R Z782 u32 32),(R u57 Z2067 57),(R u121 Z2930 121),Z4114⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1167 71),(R (R Z2325 u110 110) u125 125),Z3441⟩,⟨(R u1 Z389 1),(R u37 (R u1 Z1672 1) 37),(R u52 Z2554 52),Z3854⟩,⟨(R Z597 u80 80),(R u101 Z1896 101),Z2788,Z3989⟩,⟨(R u26 Z879 26),(R (R Z2140 u58 58) u170 170),(R u121 Z3039 121),Z4133⟩⟩,⟨⟨Z181,Z1221,Z2383,Z3602⟩,⟨(R u26 Z452 26),Z1735,Z2606,Z3921⟩,⟨(R u30 Z668 30),(R u101 Z1937 101),Z2806,(R Z4010 u22 22)⟩,⟨(R u27 Z932 27),(R (R Z2195 u59 59) u171 171),(R (R (R Z3209 u94 94) u110 110) u125 125),Z4154⟩⟩,⟨⟨Z290,(R u96 Z1437 96),Z2424,Z3661⟩,⟨(R Z489 u90 90),Z1788,(R u60 (R u52 Z2656 52) 60),(R Z3941 u22 22)⟩,⟨(R u7 Z725 7),Z2028,Z2856,Z4092⟩,⟨(R Z1019 u116 116),Z2230,Z3298,(R Z1019 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1036,Z2236,(R u96 Z3306 96)⟩,⟨(R u7 Z306 7),(R (R (R u93 Z1496 93) u94 94) u125 125),Z2434,Z3670⟩,⟨(R u27 Z496 27),Z1817,(R u52 Z2663 52),Z3950⟩,⟨(R u71 Z748 71),Z2051,Z2895,Z4100⟩⟩,⟨⟨(R u65 Z63 65),(R Z1124 u94 94),Z2267,Z3359⟩,⟨(R u7 Z339 7),(R u96 Z1639 96),(R u57 Z2497 57),Z3769⟩,⟨(R (R Z570 u28 28) u140 140),(R u37 Z1875 37),Z2755,Z3972⟩,⟨(R (R Z833 u25 25) u145 145),Z2086,(R u121 Z2937 121),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),Z2340,Z3471⟩,⟨(R u65 Z418 65),(R u101 (R u65 Z1703 65) 101),Z2586,Z3898⟩,⟨(R u93 Z628 93),Z1905,Z2794,Z3994⟩,⟨Z897,(R Z2164 u110 110),(R u57 Z3116 57),Z4140⟩⟩,⟨⟨Z186,(R u96 Z1226 96),Z2394,Z3613⟩,⟨(R u26 Z459 26),Z1753,(R Z2642 u116 116),Z3926⟩,⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R u37 (R u7 Z1971 7) 37),Z2821,(R Z4016 u22 22)⟩,⟨(R Z964 u91 91),Z2219,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u93 Z1058 93),Z2241,Z3318⟩,⟨(R u71 Z319 71),(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),(R (R Z2456 u64 64) u176 176),Z3703⟩,⟨(R u27 Z512 27),Z1822,(R u60 (R u52 Z2667 52) 60),Z3954⟩,⟨Z762,Z2056,Z2909,Z4105⟩⟩,⟨⟨(R u65 Z67 65),(R Z1128 u94 94),(R Z2274 u124 124),Z3386⟩,⟨(R u7 Z344 7),(R u96 (R Z1654 u94 94) 96),(R u121 Z2523 121),Z3813⟩,⟨Z586,(R u37 Z1885 37),Z2770,Z3976⟩,⟨(R u65 Z851 65),(R u121 Z2102 121),(R u121 Z2944 121),Z4124⟩⟩,⟨⟨Z156,Z1209,Z2344,Z3501⟩,⟨(R u65 Z430 65),Z1724,(R Z2591 u116 116),Z3912⟩,⟨(R u93 Z635 93),(R u37 Z1910 37),Z2798,(R Z4003 u22 22)⟩,⟨Z909,(R Z2168 u110 110),(R u30 Z3168 30),Z4145⟩⟩,⟨⟨Z190,(R u121 (R u93 Z1280 93) 121),Z2411,Z3637⟩,⟨Z470,Z1758,Z2646,Z3931⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1997 71) 101),Z2836,Z4085⟩,⟨(R u52 Z974 52),Z2223,(R Z3258 u125 125),(R u52 Z974 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1072 u69 69),Z2251,Z3322⟩,⟨(R u71 Z327 71),(R (R Z1577 u29 29) u32 32),(R Z2482 u110 110),Z3746⟩,⟨Z526,Z1846,(R u37 Z2706 37),Z3960⟩,⟨Z773,Z2060,(R u57 Z2924 57),Z4109⟩⟩,⟨⟨(R u65 Z71 65),(R Z1151 u151 151),(R Z2299 u173 173),Z3424⟩,⟨(R u71 Z367 71),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2541,Z3823⟩,⟨(R Z594 u80 80),(R u101 Z1891 101),Z2783,Z3986⟩,⟨(R u26 Z866 26),Z2124,(R u121 Z2980 121),Z4130⟩⟩,⟨⟨Z164,(R u96 Z1217 96),Z2353,Z3551⟩,⟨(R u26 Z443 26),Z1730,(R u52 Z2600 52),Z3918⟩,⟨(R Z647 u69 69),(R u101 Z1932 101),Z2802,(R Z4007 u22 22)⟩,⟨(R u27 Z919 27),(R (R Z2191 u59 59) u171 171),(R (R Z3206 u94 94) u125 125),Z4151⟩⟩,⟨⟨Z287,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2418,Z3647⟩,⟨Z481,Z1763,(R u52 Z2653 52),Z3938⟩,⟨(R u7 Z716 7),Z2022,Z2843,Z4089⟩,⟨Z1008,Z2227,(R Z3263 u125 125),Z1008⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1112,Z2258,Z3327⟩,⟨(R u71 Z332 71),(R u96 Z1588 96),(R (R Z2487 u80 80) u110 110),Z3753⟩,⟨Z546,(R Z1868 u116 116),(R u101 Z2736 101),Z3968⟩,⟨Z811,(R u57 Z2070 57),(R u121 Z2932 121),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1169 71),Z2330,Z3443⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1677 1) 37),(R u52 Z2557 52),Z3866⟩,⟨(R Z598 u80 80),(R u101 Z1898 101),Z2790,Z3990⟩,⟨(R u26 Z884 26),(R (R Z2141 u58 58) u170 170),(R (R Z3050 u91 91) u124 124),Z4134⟩⟩,⟨⟨Z182,(R u96 Z1222 96),Z2385,Z3604⟩,⟨Z453,Z1749,Z2607,Z3922⟩,⟨(R u30 Z671 30),(R u101 Z1938 101),Z2808,(R Z4011 u22 22)⟩,⟨(R u27 Z935 27),Z2202,Z3211,Z4156⟩⟩,⟨⟨Z291,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2427,Z3663⟩,⟨(R Z490 u90 90),Z1791,(R u52 Z2657 52),Z3946⟩,⟨(R Z728 u143 143),Z2029,Z2858,Z4094⟩,⟨(R Z1020 u116 116),(R u60 Z2231 60),(R u96 Z3299 96),(R Z1020 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1047 u5 5) u22 22) u29 29),(R u60 Z2237 60),(R u96 Z3310 96)⟩,⟨(R u7 Z315 7),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2435,Z3689⟩,⟨(R u27 Z499 27),Z1818,(R u60 (R u52 Z2664 52) 60),Z3951⟩,⟨(R u71 Z749 71),Z2053,(R Z2906 u116 116),Z4102⟩⟩,⟨⟨(R u65 Z64 65),Z1125,(R Z2270 u124 124),Z3382⟩,⟨(R u7 Z341 7),(R u96 Z1641 96),Z2511,Z3773⟩,⟨(R (R Z571 u28 28) u140 140),(R u37 Z1876 37),Z2758,Z3973⟩,⟨(R u65 Z840 65),(R u121 Z2093 121),(R u121 Z2938 121),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1177,Z2341,Z3472⟩,⟨(R u65 Z421 65),(R u101 (R u65 Z1704 65) 101),(R Z2588 u116 116),Z3900⟩,⟨Z629,(R u37 Z1906 37),Z2795,Z3995⟩,⟨Z902,(R Z2165 u110 110),(R u57 Z3117 57),Z4141⟩⟩,⟨⟨Z187,Z1227,Z2404,Z3632⟩,⟨(R u26 Z460 26),Z1754,(R Z2643 u116 116),Z3927⟩,⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R u37 (R u7 Z1973 7) 37),Z2829,Z4082⟩,⟨(R Z969 u91 91),Z2220,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1060 93),(R u60 Z2242 60),Z3319⟩,⟨(R u71 Z320 71),Z1553,(R (R Z2458 u64 64) u176 176),Z3706⟩,⟨Z515,(R u52 Z1824 52),(R u52 Z2670 52),Z3955⟩,⟨Z765,Z2057,(R Z2910 u116 116),Z4106⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1146 7),(R Z2275 u124 124),Z3388⟩,⟨(R u71 Z361 71),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u121 Z2525 121),Z3816⟩,⟨Z588,(R u37 (R Z1888 u5 5) 37),(R Z2776 u22 22),Z3978⟩,⟨(R u65 Z853 65),(R u121 Z2106 121),(R (R u121 Z2945 121) u125 125),Z4125⟩⟩,⟨⟨Z158,(R u96 Z1210 96),Z2345,Z3505⟩,⟨(R u65 Z431 65),Z1726,Z2592,Z3913⟩,⟨(R u93 Z637 93),(R u37 Z1911 37),Z2799,(R Z4004 u22 22)⟩,⟨(R Z911 u90 90),(R Z2169 u110 110),(R u30 Z3178 30),Z4147⟩⟩,⟨⟨Z247,(R u30 (R u26 Z1305 26) 30),Z2412,Z3641⟩,⟨Z473,Z1759,(R u60 (R u52 Z2649 52) 60),Z3932⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z1999 71) 101),Z2837,Z4086⟩,⟨(R (R Z991 u28 28) u148 148),Z2224,(R Z3259 u125 125),(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1105,Z2253,Z3323⟩,⟨(R u71 Z328 71),(R u96 (R u93 Z1581 93) 96),(R (R Z2483 u80 80) u110 110),Z3749⟩,⟨(R Z540 u91 91),Z1848,(R u37 Z2712 37),(R Z3961 u22 22)⟩,⟨Z776,Z2061,(R u57 Z2926 57),Z4110⟩⟩,⟨⟨Z87,(R u71 Z1161 71),(R u101 Z2317 101),Z3425⟩,⟨(R Z386 u80 80),Z1659,(R u52 Z2545 52),Z3824⟩,⟨(R Z595 u80 80),(R u101 Z1892 101),Z2784,Z3987⟩,⟨(R u26 Z873 26),Z2126,(R u121 Z3036 121),Z4131⟩⟩,⟨⟨Z178,(R u96 Z1219 96),Z2354,Z3598⟩,⟨Z444,Z1732,(R u52 Z2601 52),Z3919⟩,⟨Z652,(R u101 Z1934 101),Z2803,(R Z4008 u22 22)⟩,⟨(R u27 Z922 27),(R (R Z2193 u59 59) u171 171),(R (R (R Z3207 u94 94) u110 110) u125 125),Z4152⟩⟩,⟨⟨Z288,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2420,Z3649⟩,⟨Z484,Z1765,(R u52 Z2654 52),Z3939⟩,⟨(R u7 Z722 7),Z2025,Z2850,Z4090⟩,⟨Z1017,Z2228,Z3292,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1114,Z2260,Z3328⟩,⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1589 96),Z2488,Z3754⟩,⟨Z547,(R Z1869 u116 116),(R u101 Z2742 101),Z3969⟩,⟨(R u1 Z814 1),(R u57 Z2074 57),(R u121 Z2933 121),Z4116⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1171 71),Z2332,Z3445⟩,⟨(R u1 Z402 1),(R u37 (R u1 Z1678 1) 37),Z2560,Z3868⟩,⟨Z599,(R u101 Z1899 101),Z2791,Z3991⟩,⟨(R Z887 u22 22),(R (R Z2143 u58 58) u170 170),(R u57 Z3106 57),Z4135⟩⟩,⟨⟨Z183,(R u96 Z1223 96),Z2388,Z3608⟩,⟨(R u26 Z454 26),Z1750,Z2613,Z3923⟩,⟨(R Z674 u142 142),(R u101 Z1941 101),Z2811,(R Z4012 u22 22)⟩,⟨Z940,Z2214,Z3226,Z4157⟩⟩,⟨⟨Z293,(R u93 Z1487 93),Z2430,Z3665⟩,⟨(R Z491 u90 90),Z1799,(R u60 (R u52 Z2658 52) 60),Z3947⟩,⟨(R u71 Z742 71),Z2031,Z2859,Z4095⟩,⟨(R Z1021 u116 116),(R u60 Z2233 60),(R u96 Z3300 96),(R Z1021 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u93 Z1051 93),(R u60 Z2239 60),(R Z3311 u124 124)⟩,⟨(R u7 Z316 7),(R (R (R u93 Z1498 93) u94 94) u125 125),Z2439,Z3696⟩,⟨(R u27 Z503 27),Z1819,(R u60 (R u52 Z2665 52) 60),Z3952⟩,⟨(R u71 Z751 71),Z2054,(R Z2907 u116 116),Z4103⟩⟩,⟨⟨(R u65 Z65 65),(R Z1126 u94 94),(R Z2272 u124 124),Z3384⟩,⟨(R u7 Z342 7),(R u96 Z1650 96),(R u121 Z2516 121),Z3774⟩,⟨(R (R Z572 u28 28) u140 140),(R u37 Z1879 37),Z2764,Z3974⟩,⟨(R u65 Z843 65),(R u121 Z2096 121),(R u121 Z2942 121),Z4121⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1203 u22 22) u32 32),Z2342,Z3488⟩,⟨(R u65 Z424 65),Z1712,(R Z2589 u116 116),(R Z3901 u22 22)⟩,⟨(R u93 Z631 93),(R u37 Z1907 37),Z2796,Z3997⟩,⟨Z903,(R Z2166 u110 110),Z3158,Z4142⟩⟩,⟨⟨Z188,(R u96 Z1228 96),Z2408,Z3633⟩,⟨Z462,Z1755,(R Z2644 u116 116),Z3928⟩,⟨(R (R Z703 u94 94) u110 110),(R u37 (R u7 Z1974 7) 37),Z2833,Z4083⟩,⟨Z970,Z2221,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u93 Z1064 93),(R u60 Z2243 60),Z3320⟩,⟨(R u71 Z321 71),(R u27 Z1571 27),(R (R Z2460 u64 64) u176 176),Z3742⟩,⟨Z520,Z1831,Z2700,Z3956⟩,⟨Z769,Z2058,(R Z2911 u116 116),Z4107⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1148 7),Z2276,Z3390⟩,⟨(R u71 Z364 71),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R u121 Z2529 121),Z3820⟩,⟨Z592,(R u101 Z1889 101),Z2780,Z3979⟩,⟨Z859,(R u121 Z2109 121),(R u121 Z2977 121),Z4128⟩⟩,⟨⟨Z159,(R u96 Z1213 96),Z2346,Z3519⟩,⟨Z436,Z1727,(R Z2593 u116 116),Z3914⟩,⟨(R u93 Z641 93),(R u37 Z1913 37),Z2800,(R Z4005 u22 22)⟩,⟨(R Z914 u90 90),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4148⟩⟩,⟨⟨Z284,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2414,Z3644⟩,⟨Z477,Z1760,(R u52 Z2651 52),Z3935⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z2000 71) 101),Z2839,Z4087⟩,⟨Z1001,Z2225,(R Z3260 u125 125),Z1001⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1106,Z2254,Z3324⟩,⟨(R u71 Z330 71),(R u96 (R u93 Z1582 93) 96),(R (R Z2484 u80 80) u110 110),Z3750⟩,⟨(R Z543 u91 91),(R Z1865 u116 116),(R u101 Z2729 101),Z3966⟩,⟨(R Z779 u32 32),Z2064,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4112⟩⟩,⟨⟨Z88,(R u71 Z1163 71),(R u101 Z2320 101),Z3427⟩,⟨Z387,(R u37 (R u1 Z1666 1) 37),Z2547,Z3825⟩,⟨Z596,(R u101 Z1895 101),Z2786,Z3988⟩,⟨(R u26 Z878 26),(R (R Z2138 u58 58) u170 170),(R u121 Z3037 121),Z4132⟩⟩,⟨⟨Z179,Z1220,Z2382,Z3601⟩,⟨(R u26 Z450 26),Z1734,(R u52 Z2604 52),Z3920⟩,⟨(R u30 Z664 30),(R u101 Z1935 101),Z2805,(R Z4009 u22 22)⟩,⟨(R u27 Z926 27),(R (R Z2194 u59 59) u171 171),(R (R (R Z3208 u94 94) u110 110) u125 125),Z4153⟩⟩,⟨⟨Z289,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2421,Z3651⟩,⟨(R Z487 u90 90),Z1773,(R u60 (R u52 Z2655 52) 60),Z3940⟩,⟨(R u7 Z723 7),Z2026,Z2855,Z4091⟩,⟨(R Z1018 u116 116),(R u60 Z2229 60),(R u96 Z3294 96),(R Z1018 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1115,Z2262,Z3351⟩,⟨Z334,(R u93 Z1594 93),(R u57 Z2490 57),Z3755⟩,⟨Z557,(R Z1870 u116 116),(R Z2748 u125 125),Z3970⟩,⟨(R u1 Z821 1),(R u57 Z2076 57),(R u121 Z2934 121),Z4117⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1172 71),Z2333,Z3449⟩,⟨(R (R Z410 u25 25) u137 137),(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3896⟩,⟨(R (R Z623 u5 5) u29 29),(R u101 Z1901 101),Z2792,Z3992⟩,⟨Z891,Z2152,(R u57 Z3110 57),Z4136⟩⟩,⟨⟨Z184,Z1224,Z2389,Z3609⟩,⟨Z455,Z1751,(R (R Z2620 u59 59) u179 179),Z3924⟩,⟨Z683,Z1958,Z2815,(R Z4013 u22 22)⟩,⟨Z947,Z2217,Z3231,Z4158⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1490 93),Z2432,Z3666⟩,⟨(R Z492 u90 90),Z1813,(R u60 (R u52 Z2661 52) 60),Z3948⟩,⟨(R u71 Z745 71),Z2034,(R u52 Z2865 52),Z4096⟩,⟨(R Z1022 u116 116),Z2234,Z3304,(R Z1022 u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2420920 ok2420920)
