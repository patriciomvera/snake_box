import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2287668 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874371) (lf 155653) (lf 155653)) (lf 1062946280693858444) (lf 51132995510293) (lf 2072812)) (node (lf 11879587985) (lf 12349513892) (lf 68725987057741) (lf 3260715)) (node (lf 121506572181645) (lf 106115691405471) (lf 1013431976446263456) (lf 13422878792)) (node (lf 10773132748219717271556) (lf 876621) (lf 62129856929895) (lf 126455112319016))) (node (node (node (lf 319495) (lf 14362992726) (lf 319495) (lf 319495)) (lf 16040583343) (lf 51682885648406) (lf 140203706269886)) (node (lf 99516339658901) (lf 136901614280873) (lf 121510330736797) (lf 3227975)) (node (lf 12819112095) (lf 106115624272048) (lf 60480052314150) (lf 16912539772)) (node (lf 6912532515) (lf 7315628109) (lf 140203773485287) (lf 16107536496))) (node (node (node (lf 900803498022609030) (lf 138552693194836) (lf 900803498022609030) (lf 900803498022609030)) (lf 106114751783081) (lf 136903762043081) (lf 3227913)) (node (lf 119309428007063) (lf 12752216218) (lf 69825364418591) (lf 3162463)) (node (lf 106113677910169) (lf 5704818693) (lf 1117020816129196200) (lf 16107372656)) (node (lf 26391030841352) (lf 1695943) (lf 1085498367919587504) (lf 138550545711156))) (node (node (node (lf 1433759) (lf 139654889193596) (lf 1433759) (lf 1433759)) (lf 8855301943827363070096) (lf 9150593986187708924056) (lf 3195163)) (node (lf 1270046982769172498) (lf 35738356244527) (lf 53332689952801) (lf 1245191)) (node (lf 2886000675) (lf 44535120453641) (lf 8389533805) (lf 15436316774)) (node (lf 102816082665643) (lf 132506252353737) (lf 8523849851) (lf 109964048269376)))) (node (node (node (node (lf 548899) (lf 13422420040) (lf 548899) (lf 548899)) (lf 4228259887) (lf 50583239688212) (lf 2089087)) (node (lf 1543675923) (lf 4228276247) (lf 12839492372788973043788) (lf 3211569)) (node (lf 990879889489035404) (lf 140200551866543) (lf 1925283) (lf 14227767303)) (node (lf 99517413531813) (lf 1794253) (lf 62129856897071) (lf 139649252048936))) (node (node (node (lf 1368199) (lf 15436734566) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 999917878962077846) (lf 3187075)) (node (lf 116558702772373) (lf 136902151184537) (lf 8265136760400524181660) (lf 3195211)) (node (lf 14966579355) (lf 106115221553312) (lf 1071984270166769830) (lf 1409176)) (node (lf 127005338443943) (lf 14832738501) (lf 9372022478413690945710) (lf 102266661453876))) (node (node (node (lf 112711552966797) (lf 131955757547606) (lf 112711552966797) (lf 112711552966797)) (lf 97318390276241) (lf 136904298930389) (lf 3244303)) (node (lf 119307280490633) (lf 4362559541) (lf 140202833862875) (lf 3318163)) (node (lf 123705863938201) (lf 1630279) (lf 8255283307) (lf 11275567144)) (node (lf 128105521160359) (lf 53331750395977) (lf 1085497268139327664) (lf 109963645616186))) (node (node (lf 1187857) (lf 483379) (lf 8255168603) (lf 3211553)) (node (lf 120407194837147) (lf 4362592287) (lf 436900847076114464) (lf 11274616839)) (node (lf 11476967587) (lf 43985364615176) (lf 13429788193594314408012) (lf 17046929534)) (node (lf 102816082649251) (lf 8855378520966094717072) (lf 8523833451) (lf 117660629778496)))) (node (node (node (node (lf 1409359877) (lf 123158724870216) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 118761551593620) (lf 69826438225983)) (node (lf 3422740499) (lf 4161159190) (lf 121510733455517) (lf 3244349)) (node (lf 6375612447) (lf 1144019321196232862) (lf 884772) (lf 15033171975)) (node (lf 1368103) (lf 1925339) (lf 69826438291503) (lf 1409091))) (node (node (node (lf 40134925950981) (lf 16912449615) (lf 40134925950981) (lf 40134925950981)) (lf 62125695639569) (lf 122060220711062) (lf 3252619)) (node (lf 2080563219) (lf 1116998273120665752) (lf 9298167940976408625308) (lf 3342667)) (node (lf 1318945) (lf 1613893) (lf 136904835915977) (lf 1245251)) (node (lf 1384489) (lf 14832738445) (lf 62129722499121) (lf 12080242740))) (node (node (node (lf 385055) (lf 138553498501216) (lf 385055) (lf 385055)) (lf 132503030833297) (lf 136903762026649) (lf 3178773)) (node (lf 119309428007049) (lf 173727132631092) (lf 140202699612375) (lf 3244399)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 16040960235) (lf 12886179904)) (node (lf 8560081976655523119240) (lf 62128917192777) (lf 8187953202) (lf 117660227125306))) (node (node (lf 3288604689) (lf 3959840787) (lf 14832853147) (lf 3227941)) (node (lf 88521223397525) (lf 4228341791) (lf 123710025212065) (lf 12080021511)) (node (lf 1351717) (lf 128107132035209) (lf 139104396091597) (lf 105564391079976)) (node (lf 97318390292621) (lf 5704933395) (lf 8255135803) (lf 136352327729216)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 52232641470487) (lf 69826371108926)) (node (lf 46732801122323) (lf 106115288703145) (lf 139103322218701) (lf 3244351)) (node (lf 6375596055) (lf 4362477601) (lf 61029808136231) (lf 16107044871)) (node (lf 3154452519) (lf 6241787981) (lf 140203907735787) (lf 14228488276))) (node (node (node (lf 92919001391241) (lf 123159530176596) (lf 92919001391241) (lf 92919001391241)) (lf 11216124835161333678096) (lf 119311441764505) (lf 3326211)) (node (lf 118208171548823) (lf 4501284809600976371738) (lf 69825498701911) (lf 3277139)) (node (lf 1297089471455674384) (lf 46734143692805) (lf 136905372803241) (lf 14228324436)) (node (lf 26940786647049) (lf 647239) (lf 62129655382064) (lf 123157382692916))) (node (node (node (lf 1433745) (lf 136355548954736) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 136903761928345) (lf 3211543)) (node (lf 7969822186296669536392) (lf 173731159162932) (lf 9371950412022486253726) (lf 3342703)) (node (lf 8265006124671624773776) (lf 1035945575865442438) (lf 1941613) (lf 1695900)) (node (lf 1342104577880973346) (lf 101553901283135817486237712) (lf 16711876792) (lf 136351925076026))) (node (node (lf 11879456909) (lf 3557072917) (lf 68725987057755) (lf 3309863)) (node (lf 121506572230805) (lf 8523341871) (lf 1013431976714764496) (lf 12885426183)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 1135039063399416012) (lf 13892911144)) (node (lf 792728653582860428) (lf 1744981) (lf 8389615709) (lf 1695811))))) (node (node (node (node (node (lf 286725) (lf 16107044931) (lf 286725) (lf 286725)) (lf 1433647) (lf 50583239802948) (lf 2072796)) (node (lf 14027071633) (lf 12349513876) (lf 68725718556749) (lf 3309867)) (node (lf 720662262378037388) (lf 140200686117051) (lf 1013430876934635680) (lf 1695751)) (node (lf 95119098552483) (lf 876635) (lf 69826572574827) (lf 131952670539816))) (node (node (node (lf 581639) (lf 15033172047) (lf 581639) (lf 581639)) (lf 8781505959783715651750) (lf 47834259308566) (lf 140203706269886)) (node (lf 117108525703317) (lf 136901614280857) (lf 139103053717661) (lf 3260743)) (node (lf 14966595743) (lf 106115624272032) (lf 16040927463) (lf 17046757502)) (node (lf 6912598055) (lf 14027432133) (lf 140203773452463) (lf 16644407416))) (node (node (node (lf 900812294115631238) (lf 139652204838996) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849705) (lf 119311441666201) (lf 3326217)) (node (lf 88520954912905) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3211615)) (node (lf 123708011454623) (lf 117111747322053) (lf 1117024664621220008) (lf 16644243576)) (node (lf 26391030824968) (lf 1827023) (lf 8892402629997261095088) (lf 139650057355316))) (node (node (lf 1695903) (lf 434227) (lf 1794139) (lf 3244315)) (node (lf 1270064574955216914) (lf 35738356244511) (lf 53332555735073) (lf 1245319)) (node (lf 3422904355) (lf 43985364631620) (lf 7584194637) (lf 16107405424)) (node (lf 102815948431523) (lf 123709085524113) (lf 8389615723) (lf 12885549120)))) (node (node (node (node (lf 9518817198302440767492) (lf 13893173320) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 120960776315076) (lf 69827243663455)) (node (lf 1812111379) (lf 3422871575) (lf 139103322218715) (lf 3326257)) (node (lf 1302559) (lf 140200551866527) (lf 15705358498) (lf 14228185172)) (node (lf 94569275629730) (lf 1925325) (lf 69826572574767) (lf 12081004596))) (node (node (node (lf 1630343) (lf 16107044943) (lf 1630343) (lf 1630343)) (lf 62126769446959) (lf 122060287959190) (lf 3195139)) (node (lf 116560313385109) (lf 136901614182553) (lf 9298167940976811344028) (lf 3244363)) (node (lf 12819095703) (lf 565315) (lf 136905372803303) (lf 12080840756)) (node (lf 127005338427555) (lf 15906480325) (lf 1974385) (lf 105565196386356))) (node (node (node (lf 112161729937549) (lf 138552827412566) (lf 112161729937549) (lf 112161729937549)) (lf 132503030833321) (lf 123709622493337) (lf 3260687)) (node (lf 119309428007061) (lf 8389140539) (lf 140202833862871) (lf 3342687)) (node (lf 106113677893777) (lf 56630687899719) (lf 8255299691) (lf 1409180)) (node (lf 128105521225897) (lf 62127843418185) (lf 1007699) (lf 12482895930))) (node (node (lf 2214731785) (lf 417827) (lf 6376087579) (lf 3277089)) (node (lf 120409073885339) (lf 8523358271) (lf 53332622835744) (lf 11275395112)) (node (lf 1351843) (lf 114912455614601) (lf 139104396091627) (lf 11544100904)) (node (lf 129205167022243) (lf 8855446076609906966672) (lf 8523833435) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 120960574849172) (lf 69827176546398)) (node (lf 5570224147) (lf 3355754518) (lf 139103053766813) (lf 3277117)) (node (lf 2080595991) (lf 1581121) (lf 557092) (lf 15033491552)) (node (lf 25841275035683) (lf 128657491869900) (lf 110620845065368920025317422) (lf 13423181896))) (node (node (node (lf 40134926016521) (lf 16913129596) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 123709622509781) (lf 3260675)) (node (lf 5838659603) (lf 1531963) (lf 1826911) (lf 3178833)) (node (lf 53330676293663) (lf 46734412161093) (lf 136904835915945) (lf 13423018056)) (node (lf 26940786663461) (lf 15906480269) (lf 62129789829200) (lf 13893009460))) (node (node (node (lf 9961593105864873607174) (lf 139653010145376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751733905) (lf 136904298930377) (lf 3195157)) (node (lf 6789122479188201341064) (lf 1423205656265441332) (lf 140202699579551) (lf 3260783)) (node (lf 123705863905425) (lf 127008023060679) (lf 1941739) (lf 1278019)) (node (lf 8560118005452542083208) (lf 53331750363153) (lf 2039929) (lf 123157785346106))) (node (node (lf 5436088337) (lf 1482805) (lf 14967070875) (lf 3309861)) (node (lf 88521223397517) (lf 8523341883) (lf 123709890961617) (lf 12080701492)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 139104396091565) (lf 11274838056)) (node (lf 130303739125901) (lf 6107619411) (lf 2072701) (lf 138551351017536)))) (node (node (node (node (lf 1105927) (lf 14227767375) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 47834326425623) (lf 17114710238)) (node (lf 46732801122309) (lf 106115288703129) (lf 123709890863261) (lf 3277119)) (node (lf 6375858207) (lf 35738289045536) (lf 7382818886) (lf 16107233392)) (node (lf 56628003282983) (lf 7315529805) (lf 140203907735783) (lf 14362706006))) (node (node (node (lf 110511187435657) (lf 126458065109076) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526761) (lf 123709622509769) (lf 3350935)) (node (lf 86871620378758) (lf 105015911211163) (lf 53332690001951) (lf 3195229)) (node (lf 88521357631641) (lf 4899512325) (lf 132506789159081) (lf 14362542166)) (node (lf 216195324652584968) (lf 778319) (lf 132507192107241) (lf 126455917625396))) (node (node (node (lf 1695889) (lf 138554572243056) (lf 1695889) (lf 1695889)) (lf 8855301943827497320616) (lf 9150593986187843240136) (lf 3227927)) (node (lf 7969822190145161576584) (lf 173731159212084) (lf 1843297) (lf 3252619)) (node (lf 1335331) (lf 1646665) (lf 7584194667) (lf 14228357204)) (node (lf 1342130966160039970) (lf 132506252353741) (lf 136904768684216) (lf 138550948364346))) (node (node (lf 14026940557) (lf 29140413874196) (lf 68725718605909) (lf 3326247)) (node (lf 121506572230797) (lf 8523341855) (lf 8302034753247350751392) (lf 12886007872)) (node (lf 3557105701) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 116559507521576)) (node (lf 1062946280693907620) (lf 51132995625029) (lf 8389501021) (lf 14227767363))))) (node (node (node (node (node (lf 286727) (lf 16643981379) (lf 286727) (lf 286727)) (lf 3288719403) (lf 50583239802900) (lf 16980476124)) (node (lf 14027202705) (lf 101167217803412) (lf 12839366271999406669900) (lf 3326251)) (node (lf 990879889489084564) (lf 140200686117039) (lf 1925351) (lf 1105999)) (node (lf 99517145063587) (lf 12175328519692063703106) (lf 62129856929839) (lf 136350717116456))) (node (node (node (lf 1122439) (lf 15034081376) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 51682885550102) (lf 140203706269886)) (node (lf 117110136316053) (lf 106115288604825) (lf 139103053652125) (lf 3342663)) (node (lf 10671579287) (lf 106115624206496) (lf 16040911047) (lf 1278104)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 8855513644349823500462) (lf 16912842876))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 136903762043033) (lf 3162383)) (node (lf 101715631349909) (lf 12550750362) (lf 105785658228184424664121374) (lf 3244383)) (node (lf 88521223381137) (lf 13691846853) (lf 1925227) (lf 16912679036)) (node (lf 128104447402149) (lf 1958095) (lf 1085498367919390896) (lf 105565599039546))) (node (node (lf 1695919) (lf 3959857203) (lf 6376104027) (lf 3326235)) (node (lf 1270064576834289691) (lf 69823350956091) (lf 53332622934096) (lf 1277959)) (node (lf 225203073663139875) (lf 40136872591368) (lf 68727060930637) (lf 16644276344)) (node (lf 129204227498147) (lf 132505178546321) (lf 8389615707) (lf 13893107776)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 990910679573102740) (lf 69827243663423)) (node (lf 5570207763) (lf 4228177943) (lf 123709890977949) (lf 3178813)) (node (lf 2214846487) (lf 864796144299262110) (lf 7315431461) (lf 14362001415)) (node (lf 98967322140834) (lf 1794255) (lf 69826438324327) (lf 12483657786))) (node (node (node (lf 1122313) (lf 16107823216) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 118761685827734) (lf 3219847)) (node (lf 116560313417877) (lf 1116998273120764072) (lf 9298167940976811278492) (lf 3260747)) (node (lf 14966579351) (lf 581699) (lf 132506789404873) (lf 12483493946)) (node (lf 783718705347707014) (lf 13758931085) (lf 62129856946225) (lf 12080144436))) (node (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (lf 106114751766673) (lf 136903762026697) (lf 3293455)) (node (lf 101715631349897) (lf 8389091381) (lf 123710025162911) (lf 3309933)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 7449960491) (lf 12080873524)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 1007667) (lf 13893058618))) (node (node (lf 3288473609) (lf 417811) (lf 4501428942933745877018) (lf 3293473)) (node (lf 119857371906203) (lf 69823350956079) (lf 53332488618016) (lf 1409031)) (node (lf 11476983971) (lf 114912455598217) (lf 132507057873069) (lf 98967321215016)) (node (lf 1053937981860438178) (lf 5839167571) (lf 8523833403) (lf 126456722931776)))) (node (node (node (node (lf 2483200005) (lf 131954818023496) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 1761367) (lf 69827176546366)) (node (lf 3025491222364862709779) (lf 4161060886) (lf 139103322218709) (lf 3309885)) (node (lf 6375596059) (lf 4362592305) (lf 7248314404) (lf 15435874311)) (node (lf 2751782947) (lf 1679437) (lf 110621361578709332567638062) (lf 1409103))) (node (node (node (lf 9740061023700435124228) (lf 17047347326) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11215908654132681310224) (lf 119311441764553) (lf 3285391)) (node (lf 5838725143) (lf 8254906427) (lf 53332690034775) (lf 3342673)) (node (lf 53330676293649) (lf 5167980613) (lf 128108608430249) (lf 1245263)) (node (lf 22542605918217) (lf 1695823) (lf 62129789829168) (lf 116560312827956))) (node (node (node (lf 1187975) (lf 131956831289446) (lf 1187975) (lf 1187975)) (lf 132504104607913) (lf 123709622395033) (lf 3227925)) (node (lf 7969714099905612644488) (lf 1423205656265441332) (lf 8265145767599913156766) (lf 3285391)) (node (lf 123708011454617) (lf 963883583378350214) (lf 15906726059) (lf 13423050824)) (node (lf 8560118009301034123400) (lf 62128917192721) (lf 16712007896) (lf 126456320278586))) (node (node (lf 5436219409) (lf 3557187621) (lf 1810525) (lf 3326245)) (node (lf 121506840682651) (lf 69823216705583) (lf 123709890961569) (lf 12482723847)) (node (lf 2751766563) (lf 7969930299079227113608) (lf 132507057627309) (lf 109962437656616)) (node (lf 130304007577741) (lf 5839151123) (lf 68727732019293) (lf 139650862661696)))) (node (node (node (node (lf 73735) (lf 14228774996) (lf 73735) (lf 73735)) (lf 16040452267) (lf 52232641372183) (lf 17114710206)) (node (lf 1243022085866012676) (lf 136902151184565) (lf 139103322218653) (lf 3350935)) (node (lf 3468267126628559306774) (lf 106115691389105) (lf 7382818854) (lf 16644104312)) (node (lf 6912548903) (lf 6241755205) (lf 132507192058031) (lf 15033794656))) (node (node (node (lf 110512261177481) (lf 131955623329876) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 136904298930391) (lf 3178761)) (node (lf 117658348609670) (lf 104466155389082) (lf 69825498701855) (lf 3277149)) (node (lf 106113677910173) (lf 5704884293) (lf 136904835670185) (lf 15033630816)) (node (lf 26391030841380) (lf 909391) (lf 132506789224625) (lf 131953475846196))) (node (node (node (lf 1302663) (lf 139654083887216) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 9150562459341049888920) (lf 3277079)) (node (lf 7969822190145161560200) (lf 1564735) (lf 53332690051153) (lf 3187075)) (node (lf 2617548835) (lf 44535120453701) (lf 68727060930667) (lf 14362574934)) (node (lf 1342130966965370923) (lf 123709085556881) (lf 136904768684216) (lf 139650460008506))) (node (node (lf 10805715081) (lf 101716973625493) (lf 53332555767885) (lf 3162411)) (node (lf 88521223348365) (lf 96114251527134608856825886) (lf 1013431976714764448) (lf 1105987)) (node (lf 2751766533) (lf 8560262142083443753096) (lf 9298240007368015970476) (lf 117659019165736)) (node (lf 1062946280693907596) (lf 51132995624981) (lf 68727664902236) (lf 14362001475))))) (node (node (node (node (node (lf 286739) (lf 16912449603) (lf 286739) (lf 286739)) (lf 3288719399) (lf 46734747664404) (lf 16980476124)) (node (lf 7674638256168252833928) (lf 12148048020) (lf 12839492374438441861196) (lf 3178801)) (node (lf 990879889489084556) (lf 140200686117023) (lf 1892515) (lf 1695879)) (node (lf 99517413499043) (lf 1695949) (lf 69826572574823) (lf 138549740404776))) (node (node (node (lf 1237127) (lf 15435874383) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 122060287959238) (lf 3162371)) (node (lf 117110136348821) (lf 136902151184553) (lf 9298167940976811344076) (lf 3162443)) (node (lf 12819095707) (lf 869299194036617376) (lf 16040911015) (lf 11275534376)) (node (lf 127004935774371) (lf 15906513101) (lf 9372026984762365821102) (lf 17047060606))) (node (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 123709622493385) (lf 3211535)) (node (lf 101715094446217) (lf 104466155389082) (lf 105785658223678075989245982) (lf 3277151)) (node (lf 106113677893785) (lf 14228750533) (lf 7449976939) (lf 17046896766)) (node (lf 101716705222823) (lf 1712209) (lf 1085498367650955440) (lf 12482797626))) (node (node (lf 927837191354318982) (lf 3557187619) (lf 8255152219) (lf 3178785)) (node (lf 102815008792731) (lf 4362592303) (lf 53332622934048) (lf 1278087)) (node (lf 11208532131) (lf 43985364631560) (lf 8389501005) (lf 16912711804)) (node (lf 129205167038635) (lf 132506252353681) (lf 8389615675) (lf 116561118134336)))) (node (node (node (node (lf 1327238) (lf 117661166649416) (lf 1327238) (lf 1327238)) (lf 7449468971) (lf 120960776315028) (lf 69827243532351)) (node (lf 1812127763) (lf 4161159206) (lf 139103053766869) (lf 3195197)) (node (lf 4228128799) (lf 1144019871287591070) (lf 884804) (lf 14362402902)) (node (lf 98967590576290) (lf 1925327) (lf 69826438324271) (lf 12886310976))) (node (node (node (lf 22541129293829) (lf 16644694136) (lf 22541129293829) (lf 22541129293829)) (lf 62126769446953) (lf 999917878962077846) (lf 3227907)) (node (lf 1237015) (lf 1116994424494424216) (lf 9298154428528259072156) (lf 3293515)) (node (lf 14966841503) (lf 680003) (lf 132506789404841) (lf 12886147136)) (node (lf 1035923583015338118) (lf 15906611405) (lf 62129856716849) (lf 109963242962996))) (node (node (node (lf 385041) (lf 131956428636256) (lf 385041) (lf 385041)) (lf 132504104607917) (lf 119311307448473) (lf 3326223)) (node (lf 119309428072601) (lf 8389140533) (lf 140202833862815) (lf 3211631)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 549499634927362090) (lf 12483526714)) (node (lf 8560118009301034123428) (lf 53331750395921) (lf 679987) (lf 116560715481146))) (node (node (lf 5435957257) (lf 3959840803) (lf 14967087323) (lf 3326241)) (node (lf 119859250970779) (lf 4228341807) (lf 123710025212113) (lf 1409159)) (node (lf 1400995) (lf 128107668971721) (lf 139104127639725) (lf 102265856147496)) (node (lf 1053944579064422562) (lf 6107603027) (lf 8255266875) (lf 131954281152576)))) (node (node (node (node (lf 4630683653) (lf 138551887888456) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 52232641470535) (lf 69827176415294)) (node (lf 1220629) (lf 34088216215574) (lf 123709890928797) (lf 3326269)) (node (lf 4228112407) (lf 4362592289) (lf 1892455) (lf 15436144742)) (node (lf 56627600613411) (lf 5436448837) (lf 110621361574202983892762670) (lf 1695916))) (node (node (node (lf 9740205138888510980100) (lf 117661971955796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11216124826914795094032) (lf 136903762043093) (lf 3293443)) (node (lf 10256777031044682629126) (lf 8254873643) (lf 69825498701915) (lf 3227987)) (node (lf 1297071879269629968) (lf 5704851525) (lf 136905372803273) (lf 1695896)) (node (lf 26940786663433) (lf 663631) (lf 62129789599792) (lf 117659824472116))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 136904298930329) (lf 3277077)) (node (lf 7969822190145161576596) (lf 173731159212090) (lf 9371954918371161129118) (lf 3309935)) (node (lf 123708011454609) (lf 1035941177416278150) (lf 1925291) (lf 1278031)) (node (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 16712007864) (lf 131953878499386))) (node (node (lf 9731940489) (lf 3557187605) (lf 53332555817045) (lf 3211559)) (node (lf 86322065875085) (lf 69823216705567) (lf 123709622460577) (lf 12483354682)) (node (lf 3557072931) (lf 8560226109437932765320) (lf 139104127393965) (lf 11274936360)) (node (lf 130303739076749) (lf 102157552558725185994768402) (lf 8389615725) (lf 13422362691)))) (node (node (node (node (lf 188423) (lf 14362001487) (lf 188423) (lf 188423)) (lf 12819226791) (lf 51682885648454) (lf 17114579134)) (node (lf 1243039678052057092) (lf 101716973658265) (lf 139103053717709) (lf 3211591)) (node (lf 10805829787) (lf 869299194036617376) (lf 6912786470) (lf 16912449543)) (node (lf 3154436131) (lf 7315497029) (lf 140203907735727) (lf 15436447846))) (node (node (node (lf 110512261243017) (lf 136353669906516) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 123709622509721) (lf 3211529)) (node (lf 101715094462613) (lf 12752216234) (lf 69825364451415) (lf 3342685)) (node (lf 123705863954589) (lf 46734412128261) (lf 1080992019110232232) (lf 15436284006)) (node (lf 22542538801160) (lf 1712335) (lf 1085498367919587536) (lf 136351522422836))) (node (node (node (lf 1433735) (lf 138555109113976) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 9150593986187843141784) (lf 3326231)) (node (lf 1269787) (lf 4362592315) (lf 53332690051105) (lf 3219847)) (node (lf 2885984291) (lf 40136939708425) (lf 8389501035) (lf 15033663584)) (node (lf 96218878664867) (lf 132505178579089) (lf 136904768684216) (lf 12885450816))) (node (node (lf 14026940553) (lf 101167217803412) (lf 68725987057749) (lf 3195179)) (node (lf 121506840682637) (lf 106115691405487) (lf 1013431976714698912) (lf 13422362631)) (node (lf 3557072901) (lf 745549) (lf 1957999) (lf 123156577386536)) (node (lf 1062944631225090188) (lf 46734814781461) (lf 16980476124) (lf 15033172035))))))
set_option maxRecDepth 524288 in
private def p2287668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c52ac91b081210142868a538b9617f2509c279149e284c528c5f70ba1293e1ff8512949b156423a85fd0b96144413c8404949706440e74a49878a0f042944a478e2e003a464c1d500522322522c5c70b920ebc2a883929487051c0aa84aa9227110c1a98913094e2906237842692270ea41d2837282570c8c194812b122528fe1e283c30ef220a431182dd137528f618182c1064a039c4d44a3b878a0f0c3114a3984a6244a440c38b110128de18182cd0edd28d61e283bf0b8d0c9e181832694670ffc2e84a318b96100a517c3ed084528b61e885b8896300b40dd44ab89620e242554a2b815e10aa514c6f700cd289e0578a25896610aa511c3370a2528860228a1f801e28760c181e303f1286e1f984b5083d28662f08616942f01140a281088c4f1b74313800a942b00fc0ea46418db61902509c9ff142309e428845ff8ae217fa507c2470641030e03e80c30081177e29c85de941b0a6413f4a0b859e1fd2358c6b1070928260bd81c2940f098c1494a0587a60d9a501c337080d280622c853d06f300fc1bc49ff88fe10124fec5cb080927ee0bd891a93f30cdc28749f784f6173c20249f5896610c24f9c301057b039c15e49f18696147a4f7c24d047a019a4f6c41d06cd21f611a887d00a527ae2bf85c48c8f191c02949e98696146a4f3c2a911292796155889493c7029c14149e1825203ba4efc5310ba9277602986b30dba19124dfc577137d276e14e85d693b30fb420249d787a20da24eac3d109d91aae355838493a70fb420149d1866e14524e7c3371211273619b840893970aa44e4c4450bb1271e22b85d8938b051c30283b30211270e29d85c88d5b1af431ac3850c6a1ab24e0c0af123926fe024820085df0664177828e937b067428f49bb833a0a3a4dcc01f00420a4a4dbc19d037926d60ce81be9367123c20949b188e203b234dc64b0daa1a6a4d7c00b013e189c36e8650935b26a418384cf0c45090e12180669357141c00748c9807e23224d4c259048a019a4d3c3050c3926962b589a38ae20e4a353c353084d0866040821900cd18a631486a7070926861fd850e933f161c25c8618933b0a4414780b303460684446499b8dbe18aa4ccc23307aa16e24cbc58710d52656036806b0635264e2a3850e932304a423984d6931f0fb4210498d86ca01bc1b1498b8b9a185a4c4c17b0f7d261e0a381490fd526161798290930711544ae486d90da0afa4c0c1e3057d25860f0896092ff11d4209497d843e07524bdc5870b6525e62ac860692ef0d4c21849758a7a175a4b9c2bd027a07840334971893a1c924b7c6a9070925b6267861e90e71bec439496b8a6a1fb24b4c29f0505259e184830b00cd2596265861e92c70bcc3fa496181ce019a4afc1e3058924de051893692bb052406a463b8c761ac248bc2ff122d256e25c861692b322ac15f423b8476019a4abc29f12ab0284141495388ea180a4a8c00f03d20afa4a7c8af00cd253618482be92970aac48749498a6e17524a3c49d0c052516385887292870f8422a850292830b243c641d7860a0c1c033416783aa059c0eb493d88a224f249fc2cf0e8924f605180d89277078c0fd4939859e1e9249bc4a3081d24d6284839292670c6c16e82c092631efc167885e925f1164496c2a90bb124ae0c382869253061c14049278ab2249623a85fe9247062412581d69243166c30e491f8ae617fa351c6d50d450b1e0f182c6923b0d4c21648c983aa23240eb48bb85321b8c45d491b84c609ea48cc15508ae036a48bc30100cd245610b812100cd244e12080669223061414048eb86060b02439c87311d5243e22c853d0bb524361bd837907460d1a47dc45911f5242e0aa80d492130fb420349078ae61802482c6590cc31b7c33049038e36003a480c6fb10e523fe38e800e91fb11d420748fb8552177a47cc24703120a640e648f783120a1247ac8f5048e092c3f748f58f1e09543d048f38de6003a478c1db0cfe19da477c6ef001d23b60c1800e8cff1b7c33f48eb853e0a02474c29f054a1eaa473c4590bbd23961f0837a91c70aac14f87be91c30aac15287f091bf1c2c40e806691bb1bec00748db8dee003a340c6d50d01236622a815501b5235e14d829f0ee1235615185d891a704a407648d187520d12467c4370bb1233600788cb82d60a02464c167001d231e17986168b1316242c088c580a60e1432386df0d51230e24b840e9183128c30148bf892a103a45ec0a5050522ee43982809173049405d48b78946181a45ac5590c0122ce24d848d072522c615485d6915f039c16048ad814e0a1a455c1e3001d22a6352864f80a618ec32748a7808a021a452c16d035d228e12783249143050c0ab8066913f1dd444ec2a7111d226e16587c891330fb42e848918a72224244bc20103fa05a40f7489588a21762449c3e709fd224615085d6911f14e42eb488d8016014c31586df0c8d18c6005862f8c6218ba445c431111302bc1484887812e0a1a442c33d1107002c1c2862f0db61aaa440c391095d18e6005863b0c7121fe05a829090fb191436e868690f706241404879857607f243bc14f064921d62cf861c90e7061400748718f921f3c437c337080521b60b4800e8c5b191c316862b032a002a435c19d0a3921a624984a50725219e0d185890a39219605a84bb05d2218e21085cf0521) (q (ReplayFast.packedGroup 6 0x148411286210ed60b343c688d9033a1e7c2d485e10f4e0c0c2d0861c91b30a4c14781c1015e0b740168a8c8c431e5c3778253054a00fc09588d88a4317cc1fc8a43059a1e3429085e114d61e9a290c4750b510e962908475018e17cc1fc8a4308aa0e94123894f049a08f43b186e70e922a1c033896d0ed21784519875d0172133454184288a43031c2f983f9148611541d28247129e093411e8225150e29f422a85f307f2290c23a82cd0fae1dbc37b80670a421f7426785010c422a4e1e3857f0b6d148616684550bc228cc3e880b9099a10a41a483530a421f5253ec3a5048e08f41268a8714fa2a2a543c4550be60fe452182dd063a2a1c4a78917059a29a4538c50514e12a1e013802511b10e961d28a8695230b343a74a878be60fe4521832495070d241a987610a4306742c3852094fb299c45980f903ce0b0a53cc2cd0f9928ce1318a3294db20b44b9883494b7161c28e4a3393a628cc4ec49ad94b622ca440c5f307f212bc4408917059a29a21d2c0c7074910be1a9842e874b17cc1fc83a5059a26b42578a6c935b26b45408a66895f0e1c1c684ae935b11d416685f307f20e9422a8a43129e075c48b87d712e61f724a7c3c3077e14021d2c45514860f8c01d84f508de140210eca4d074a1ca453c821d08ea0b342f983f90956229c53e823d14ee253c4d64a7d94f22a0c10ec5f307f212ac2e98273029609340228a87043929e62f983f9114e29f41c5c5f307f212ac02c814b049a0114540810308e2129c1c583af10f2225a1d2c3a514f12a3e057802d01a92a3606a80f905812a263d389738bc216a62b085fc874b29342d483a512e608f45444a8b858e019a544c47514ee11d416685f307f2229c2558067135a0b1e07382c692e711d44b98a7794261c4a539c22904621a6e17e869b00a5192e36a864a92e717cc1fc8a4d0b520e945218a769143107428f45a98be60fe45218475074a228418e85a9004e009406d80d30886025c4ec870e91430e942d48025074a17cc1fc84ab1486229c2d480270e262a0406a84430e1e0b3437b83030e4612e429345a98be60fe44538475122e29ca1d2c5f307f212ac521824d0076011410ec087074a129c23881030be60fe454084aa818f174c1fc85f304e6087425580c70e52093c2d48025114225cc543c14b007a0abc18f48a1843a031c39485a9004a17cc1fc88a71142087406387290b5217cc1fc84ab049e174c139814b007a2a1615783288b53087406385f307f2229c25585a914fa2a124b9c24f12e52a162f983f9095616a41278a838dc625ce2f983f909560b34540872d122712ac453891301ea25ca540c475012e04044fb840502e2172c10085590bf929fe2bf852894fb1b8c450495182e2246a2d4c24f029616a2450c91709e30b3439640c78be60fe410e88a7095613c4012803b007e228453e82cd0f1a031c45789a8818f17cc1fc84ab059a1e3401288c9094e0ec401d8a43114e0c7c063810301ce25440334a7d843a13c4012803b007e22842f983f9148611d4127896114e513c610e84f114f311d4531ca130f3913c61fc821d09e217cc5218a6314f2009c37580d514f7025c4fd4a798be60fe4521824f095616a44508a7792c229d623a8a73859a26b24b0c4ab122603e4163c2c7001d244e4648961075e129a450c5f307f2229c16e8917114229c4296891294e30b343b787d514df098c4dd48a187f217cc45382cd1141298e2f983f9043a12ac521824f0b52229c22182cd11420c92522c5e104c622624d6ca130fa5258645384ab1192129c1d8810312c207f2464c4710581229e1c3838d094d228645083030dee075a450c5271142245c391871309721c3a450c7d30fba12e43e845a987ca229a278c2550a760a94464421d8ba60fe42f9827307c213c44d6824f14c608745228a4308aa2284280803b096616a2522c24f0ba609cc1578a4514c2053c166832114db1b9c48b874e94c3093c1944a558aea1712522c1570651228612783e10be6290c22a8501096611bc27a85a9859a0c94293c2dd14321c8c48b87dc89eb021c1d88045095d087613985d314c6093c1f0853b0b92171c2b685270b5200941f085c709ea2914238846f0a022284110821d059a0b0c53444f589ea0b34192891714d116a612782730ba6298c1f0853b0b920ebc1fc85a908760d1c1bb85c7005614941ac45a9868e0df2293c05902ae00f42d4808703ee149c0e849ad89e21e9c13185e10f2e1bbc1f0874b029e22643cd843b0a0212cc266861713520b7419244f189e226b43a544f18ba609cc5318475059a29541f0824f14c2025c53384f114d229ae181832494d322cc3a74a67804e009437389830dc526b61f087970dde12344598599135a1e5c52285c50a7615643b58a6582f61442531c3e1049e0f0c51a87590a76053c194850108aa0aba530c5990ada1712278c4f102ae22840eb859f0c45297e152832894bb075c033823d06492936526877104e6174c156878f0fca11d44fd80970ea21cbc50987eb130e126c24684550726035c057826305220b3416e87c514b7079c15f4a4d859a1f14526878f14b229743a8872f093600fc52d4a5d859a1f143f2891b02e21d4424d848d0726079c0ff80fb81f60b1252dc2630fca025c3a8848d13060e4c05781e705220b7415f4a5988ea295e3f58a1384c6) (ReplayFast.packedGroup 6 0x2c4cd865892cb178450c8615051e0a444dd84b90a8e066405b85930cbe1a7436c48ed85ba245c14780690c5b066431648ab824200b453587689103244c2db46f787e21742090c6f70e6e04820d4c1a9044518ae315800a82431bdc01680b909e2174c1fc827311020c7c15783f904e623b409048819102245a37bc0b90dee0efc1e184ff1156209237bc02d0dee0c924a8c17b0edd245617d829102322862459c5b30b72160c11888c490ef11fc2fe46f7805a02e416688770dee075c52f82dd0fba1f1c37a876f04c6178414782910a4e065408c817b1236026c04c800b0c561b7c32c8899016d22ae23f8a128def21dc02c8057008a285c1888107012e03bc2398a5f0dee0e2c1948879819613f237bc6f702f628da43bc917008a041c43c8559008a087443b46f788fe27da040c0811229048645581210ded220602286f6805b1d44016872e89eb11fc27a89fe8f9711fc52989fe8def02ac084402d805a1bda11fc251047e019a37bc1f3018d0ff61fe85d083e71bec4ac412183e60afa016c02d0172031c10b86fb0fca04840338249142e29ec3b841218242049c08381f10589198e1f785d08c5f038c005862f0cc51aa61c285930d521b7c36741b788aa0f8427d402d818e2204016814914ad00b6440802d0ee20b7413186fb0fca1f8c3ef80b911660a3c14887cb12ce1fd450c84b309fa115421f87e10fd21bdc0db8a589167295c440c0c708fe261c3f5802d0ee20b7413186fb0fca02e414782910f96259c3fa8a19096613f427f8455087e0f1c3f087e9083a1bdc1b181b50802246a3e5c045142e21dc184c09712a100b605c802d0f96136c18480c68f971f2c52b4877820e0aec0fc402d8f96284c01680c68f9702e423f82cd0f8a00b4184c9870fd60b7437d87e511da1f2c259812f14321fd41848a2100cd1f2e27e84ff08aa032c50b8105021203ac15d804903f60e4c2b683e8805b02e44c387eb05ba098c37d87e5051e0a444768191039a00b401c803f0fc21bdc50c89670fe91bde25984fd09fe10fc1e389ed0fd11886259842689e711bc30f43b1875e0ec40fe44cd8f9a28a2257c03f01b90e962f085fc87170b343e942c7859a1f5a063c2cd0f8902e605c874b018e02e43c9878f071611d40a782c715120b343c687950f220c0c1928323044a25943cd8729054a29643b542c781720b1c166878c858f02e43c7838b0f421e5c0a786ef08ea28f43d385e10bfa156416389a9060222ba163c32505ba245c30a83e713d503ee1818622817302e4063838b14661c9427887330e6e0e943718620817328cc1c580c7059a02e440587010f921d54163880b1166079c07d84f3095707e42ac821d82e2144205cc475059a17cc1fc8a3314860e2c10e87cd0dee29a42a284af044a093c123823d049a1f5c3b7806701721f740eb896c81730b343e587c704c626e42f085fd14b215943e88a75087e133405c809704f212aa257c21d15220b343e68a690be60fe45218329054a21dc16e8a7089570354214802d0692070c2d88366843b11d42f983f91486087425787070dce1c6c459854503ce220411282470dd612ac3918a6386060afa255c0250dfa1c140138263137217842fe8a590aca1c3c53a843f0955220638384750dce22cc2a280250dfa1c1401385f307f2290c54080d301aa0a9421f86eb10ee1c3c18189d30e460ccc2f08a630bf912be10e85f307f2290c44084af0ec629dc3b48303064a09345364a7788ea25ca53ac9f7080a05e40b983f107de220a531c2631372296411482310b5a184c51dc4c1097e2312440c5f307f2290c440824d14c60c0c51d8a6d860625b452e4a639102087423a8a6d058d296613189b907da274c4ec8339013209e40e181bd00660d7c0cc8423016a18b63168052858f093411e8067122e0b1a440c5f307f2290c535821d08ea29b41d2c3a509e722cc0f380fb03f90e9623a8559074a17f210ec2630be60fe4521824f064a0b741818291015e087438380250dce1c8c4598a810bc218542b680d50afe13cc2e2421d8be60fe4521824f064a0c0c16e8475043a22043b483e70bc218542fe857f0ab2171210ec5f307f2290c1278325060611d4540821d0ab217f452c85e1106908761278325043a011448b83c5077e171252cc24f064a245c022810310f215b44594a338716031c23a87e50fc21d4445982cd0f8a079c07d8a3303fe29362ac89f8946705c44fb8337143f293c201438b88ea0e2c531496189661392489c57f0c4918ee1c2863b0cdd0e2e1c58a74914f15fc2d946678cce014a1aec4e506ba107a1c5ca59122611d453b838a8957025c06a438b8be60fe4126823d0956229c1c58a8a922729644b086e30be60fe42558a810ba609cc1c589130296011418f8a1f055d258652c896108ea29da4b0c5f307f212ac521838b12c2232402284a7075e003c0f181fc871717cc1fc88a70716245a4d6c053026e199e32286dd0ccd22ae45581fa874b172c437421d90f2040a063ca4d043a031c39483a50e4923661818964874b0e94371873709e21886126823d00ce245c07382c303ce22ca1d2c6e3029e174c13983a51509148602c805706210e961fc85f30e6e0e9427844f58b9616a21d2c48d029e0e9448b89ac874b0f8c01e84f4818f031c1d287a10e96098c3cb84550be60fe452184751166))) (q (q (ReplayFast.packedGroup 6 0x23a090c7370dc609a45b78ad900d208c42da81210b061d1a56cc3fd15b12dbe1348b4305ee02d42a687470e7616cc2658aae95b31cd4370873115b1023e04780e296db1cdc37182dd05e60c943a38225049a04825b5c213041606f25a8c5e716a129ee10586a89127228c18281d714f6224a177c26905dd2cae1148b2a96d31b943a988c496cf2c1c2894b65849e00b25b1c34102fa144a4b2c08912c92d8639a86e10e621024202839f07e21ac41a08b0f0c712d561348b5496bf0b2c3974b5d85962d6e16687aa96b306740e04b5784d226ea5aac2f305711b361c286cc96a708e40e04b5187de2c325a7c3ef08052d3611285b4969724ac37346ad8b061852242c6ad09092d2624185650bf92d1e1db83bb09c92d16197832b08052d0e08b811305712d061db83bd0b652cfe10e8286922716dc16e8912967b160428d4b3b8c061d1259ccaf511052cde1b48816966b1a1c11c4a5d84d20a42090c12114b92cce1a6851e94f7133c2648067008a29ea598c17d03852cbe2e585ef0be22bd435842b5856a1742596c2f30c292cae2c285b49653158c35b49dd841e0ae21ebc5b50b72084c4ee83d6964f20cc1c94b25903a0e4a591c5730aee20b41c94b2187c213fa58fc78b0aee15bc55c4b1d85ba187258dc22f0f1d2c6617d82f90c8d2c5e2ac8a64962b05d42884aab8b722aac1ea864684e309c437b4b1395ce1014579caf515e52c460de801303812c3e0ad870a961b09a42e84b0b84d22b82584c47709cd2c1e0b88286960b0edc1de85b6960725e42dc4b01845e0c6a57fc00b0d292bf6358863915f709bc2e84af9873e102257bc3cd08fa139257ac405073a101a579c6350d7a121a578cae709852bbe197832b080d2bb611281bc95d71b0c2614ae982b623ca573c3ef08ca1012317c3ef08ee12dc236446b88d618ba17bc5ed02320bda572c10f0222185a317c08f0c5d2b8e1de83bb0c252b8619785d095bb09bc56e4ad995b2191a56fc5ed097a0bda56ec17515b7293c2e84aab8b7216d41e68aaa85eb17b417a858b0c292b6656c85cf04de09c420383410c552b6656d8ac915b2144a56dc17502fa1bdc3154ad9867a1ada56bc77907252b5649586d495a71dac49486d495a3158c3554acf85ca2aca566c7a5030e2292565c5870c2516be27585af0c312b262ad8510958f0fbc23b8404958b16dc27086189587160c2ad85b485ef0bdc30b4ac180c2015c12f4abf8f9e0b243da4abd8afe187255dc7e5072518a61ec86290d652ae63d98392956f17b44ad4ab592f21442559c5ed154d2ac623b847d0d612abe1e384fe955b0f4c1e48a9c9557160c35b4aa986920d8a553c5870c292a9631b86a1069d2a8e5118816954305ec5114a9f9196229254ec4b7097a231254dc92b11fd268e3cb89a30f412a661f88404952f0b243ed4a9590ae141c4524a9380a61b5c2c94a8d8e7e141c3854a8b9252240a544c9290e252a1e057891895070f344624a818a9a29f6005868303b529ee077810694ef14ac2eb4a7582e20a02482c08f01c6241405b4a738ab216e2443c171110d29c649488da94db24a436e4a6b8966139a534c46b0c5d296614e85d891530ee4454835094af14ac2ea425d80ae0972529c1250179290e12382a5063d28de01d83e5010d0eae1d783ab08250af611e824d0579192625b84b90c6a19242e84a338ac21e0a15ec917057a019a514c0dd01a610e405e4a2182f61d22509c263052127b6131828e93d707840f1869d00cd27160fe856d072525be0f188dc8e271c4c00748a58e42003a385c6e3001d1b9e385800e8dbf1c3c00746dd8dce003a36dc723001d1b56375800e8da71c0400746c98e0e0e4a360c6fd001d1aee01488a486b30f041ac435587820d521abc3c106ad1a76383800e86a30ee41a8434f87720d3a1a6c3b906990d461968350869f0cb41a7434d865a0d3234bc69d0d2d1a2e34e868a8d0b1a74342467b8d3a19ea33ac69d0ce919be34e866e8ccb1a74332465f8d3a197a321c69d0c850e16364838480a71b24029400b8d92002a336c6c90cd918ce36a86328d731b5436943f78db60fda338c6db0ce1196e36d865a8cab1b6c32a46a18db61a8235bc6df12dd18ae36f862a8d5f1b7c35d468f8dbe1a3a329c6df0ca5191636e86448cfb1b7433e464d8dba1b021fbc6b707ed192635c83f6870b1abc1c240538c9a014a322c64500a518de3248052801718dc00546338c66002a095c0270255266e1178a728d530ef43544991894a27124c2c155128524661348984922b0aa448c41a5804206921fbc32f07ed16561de859487b30edc1ec4593877a164a2cbc3bd0b2d131e1dd84c689870eec26144c58776131201bc01d006d00d600e803486a3008c1a8434f80460d3a1a6c02306990f5e1db83d6816f007c05b4219878a0862021c02500850106012804087d30efc1f443eb877e0faa05ec027017902ee01380ba914b086c45245a5878a16920d6c029035906be01481ae89af0f0c26b45a7878a169a26cc3c309b113561e184d48187009406140f981f226c2476c3c3132122e601388b88243075c2678623152613fa016c121005a2a42455c431104100b6090875902421c94090802d11da22aa1bcc35306f123b613189150eae1d4c3728a5f0e9227ec04d809911da0c924c3c65d0c97192c029496d816e) (ReplayFast.packedGroup 6 0xd7e1af8512990725245ec842c910f221c2894bd994ae0d5a5c9c5750ada2c9a5c4c2a50072034a324cae10c910f5e01083d696272bbc5894b41865e2e4a130c32d1711096e12d805904c119261dd8648960b12e45ec4afd86562bf2459cb4111650f5e58283d68b132c142c44b1387762c4a630c32b18c12ab61dd8aac976f0e445db4bed877a2fb2541c3b715052fd61dd8bf48c5b00843164a3b877628ea54ec3bb15392e261dd8b8896f70cbc5bd4b698eae2da2317c5eb0c5d22a601188a893472c8c4d14c8181421c2a591c56f164531fe3cb839298fb1f341c9435980560d621abc02b06ad1f662b887d8970711545c14c7b87de0fc431c86a50d6231e61a68b3c98ef079c1624c758ade1802639c1870db502f602b8039017a036a638c835072531be17f82c502d207b25c4c4b9096e2e22636c92509d90d56015835498d712943024c6986420c8c1208c1e98cf0d142094c6587a604d42764c6387a60da2630c3350676220a62fc4b912b6172c20f4c5d8bc2184a62dc32906420c1460f4c5992222292468c8d10821315e04b8c5582e20a12629c7a518a30b343c54c4f85da164430a4c4d8bc22a9a625c097050931260c2870a920324041404c4792221c4a622c1850dbd310e1408c41830a23ba61fc185120530f60c288a490eb0c1443a4c3b9632191c25e86169873059c0d74373870e0efc1e0834706e530de051844f081930d602180da98671d641c949a5905e2692618c53506a614a2617c3c50786186a616c9fd0bf90816131891b05ae026404d86910d2618c43408ac9032a05940de820503b930ae2f485d098530f442724baf975e181a4d3c5610a21168e2d189a6984f06440e84c2582ee18c2611c17b0a2917fe25285fe983f052c60f41cf84aa0a640e74c218f9a21a260fc13d00cd30762b5860080df01b403785b89837051c52f4bb788de13cc5db861a9833166c30d812f0c39305e037806b09d5305612585c0982727e43e44c11853a0a02607c52b181130361988bfa981711fc2734c098b3624842948507043e06b2603c19d0529301621b80ba9807157c0ba88829803178430a4bfb8ac2143a5fcc22f145921c62e689ba8ae31cb443887c908b215c44a487d68ae32fec3e288710f921cb42b887db17f22f9c5cb4bff814610325fec17b136d2fe65fd87c50ae21f6c5fc876f045e21c43e4872d0a621f544db817b0f520a8c5384bfb8e5a21c449787c897f321c43e4894b0e592fde15585d8936b14cc2ed48718e5a15c43ed887105520a8c5cb87c486bf06744da835f0a3d21c6396887113921f42438c5d908ae1f4c22887cf0ae21f6c1ad887097eb12ec25a88c496df12cc5b7487188fe21c2226c44d12912fce2b08a6497e305ec0de4bef8662104a5f6c58b0b0623125f5c3d112f52fa6299852893d3161c4f44be78546239a2a5c54b0ba12f96052828497c70cc42874be187a213aa05dc42d0176109a5efc5770c0d2f7627085b6817704b405d4bdb8b0e146a5ecc31b0c32256c09981350b16160c2f588c515562a0c1d084e497af08cc18d4bcd8bd22f325eac3ed083d2f4e4c5828e97a30bb4115831a95a3156c5684bcf924e16e25e6c5eb11892f2e19a83629793191c34782d8945728ac1484bc7815e10a25e2c48f081d2ea62f5861295070f54541457197521f5c3e686010c0615ac2b885730726124c3a54bc3869210925d9c33717652f0629985d6977f123c3014bbd889a277a5d4c74f0c02154c5de87cd0c0615dc5d44bbd8c022eee2a985ab0af62ee61d78602976f0c142d24bb5866e0f445d9c34b06c52ec62e58b60975f15642874bad82962eae12983289753124c1c94ba7916a27e25d2c56f0e952e8e2b7839290e30fb41fc8870974306741494b9f869626f25cec2a3138d2346468840e96df2dbc30d4b9b892a180a5ccc44f08212e5e16782cb0f5129c61658a70972b10dc2134b9387da0fc428f862b0d3e0d325c8c17f04f5095e4c088a48487095c1214b8f84c60bac1484b8d85d60c6a5c5c22f136d2e261a68b878d421aaa5c2c5630ab6220a5c1c3e106f92e06051840e96ff0d142054b7d8b9a18525bdc3f307ea220a52ac26b04da18aa1efc25107be29525bcc0a5050d2dde2fe85e30bca1ac25bac56113f12c760ce851d0afe2c741474b738bc22dc6175861694e30b3c3d48a710f192dbe2bf851a96db061c3734b618972184a229c4530a0516262dc85b507aa0f342c44b5f85e62ada5a1c18711b92c862da81b30a392c3e3d785310f752b66134896585e626ea1b7c4ff06de13f2449c3f1080d023e047872c8ccb158443b412186460ca412681d6811f2cec5af87370e6a1b8439c86e30bce174c394872504d20bbc0478741049e0c9416e8291137604842fd855f0cca1cf444987470c2e185417b84b30b262c8427e86d10db21ccc22e86a10c9e10541a883371319199639482690e82093c19282dd0522179c34286630cc91a16086811909cd199639482690e82093c19282dd05220bbc39a86e10cca1d1c4b28b608ccb1cdc39a86e10e621b8c0eb80690ace2312090c7370dc609a4127832505ba0a442f385fd10ee11ec39e88930e8e185c17b85d104e20fb405b84c30cbe1b2a047c5610bce1ca45a482ef04d21cd439885fd161e21dc23d873d16da0a4409086b10cca1a140ed82b91686)) (q (ReplayFast.packedGroup 6 0x20b41b981b10ab20e345918b930a2205c44c28829185e0dbc41a49858a2205c42968ca081f70e341c789a3038a20b42ac80c306e620cc51a80fa915702bc45540fb8362150453285110f6605c407d88350bc20e341c78387130a17f4412847f19a503ee07d8a3f04d21f324c2c5e10bfa11d44c2873686e720b41b983bf078a171c5cac24f0f2d0dce4e2882d071a1e5c5918b930fca15641c783870bc20b3c3d98c330a2205c465288ad104a20744fc880b06e6115439b497f82aa253a0fcc0651492141c0d641c5818620b466f85590389071e0bd81be838b29943d981c5101614dc5f38736838b0f041e189f9103a2e545cf8820818720b464f87790f2e0e345918b93038a092c2ac838f077e0e1c1e2851102e207e428783310b8e14ec40589f9103a071c3f280c30f660b3463e8c3301f620d4658897f074932c607b82c4838f20b412583c5077e331c2e341c5905a1e5c1c68b2317261de42ac8ce10f66092c1e283bf0b8e07140e3819113da0b7465883210fc9338612583c5077e171c0e281c70501337e4148a358a0e1a720e4c0890525071e0e481c71469337613182eb051d327e032838f193e33660b781ec99a730cc456881c993f32b464f4cc7996220b207dc3c3078a03ea65ec2cf0f650dbe2f08517071a0e3c1e183870a8230cc2fe8ca508ea20941b78cbb82921cda658c53b1943202c4fc8ca0995b078c34e4ca590ee328640e838d071e0e1c16787b3115a30ca64fc065071e05bc0f748f984d23282061c1cf0532283447c853b018629825bbc14f093a13fa49ac299122122362d5888d126a2ddc1c3838f0fca0a9c30086030af6078c12382c501ea0ca25bbc00d16ee08ec3c74b77854e0e9a49ac88d126a2ddc03280630c120c4c18789810f2d2dde653850916ed31a64fc8792975b27e43d74b77872603ac560c16f058924d64e2823b126927161e283c30c3620d249ac88d0b56329c30085090af52236419823b0f490e9e5d6891718d10e5615089108477141c040c00d03c632c404082bd0955020649a800d03c632c44c08cbb01020e540c1823b03fe039c65e4395801a260465881e314c624d41d38cbb0102257c3bd8771072a15d40ff818708a70b3c3b643958ee232ec10b839503c6056c519825f010a05ac0ff83af02120b3c3b680a105020ac43b987770a22143c4fc80190eea060422986750efe11fc5bb43a7874e22344c043a7874e24d453181e3196207f40fc8575030e331c3f7488d874e06c449a800d03c632c41128081111a27140ff83af0aea042442a80a1199626da4e2c225074e05c44e28cdc911b00340408225074e24d44af81e3196222340ff8171030e02ac66e810301ce08fa446c5750e810e9e0d8893514c6257c00681e31962056c2d58c9f030e07e40ff8225158215641d783a7050e0a0415f82c5012e03c40508cad12ce0ac4034872f0a22223441d850f066e204c22987cb109922360be82dd06360674287832b13760a54435886704da007c08683bd1119327e531800d03c632c464f8cd919a605ec65287c319b70bac6264ca5801a078c6588c9f14c633640d8822f0be6056c15f896700d23292664c3490a3d327e5318cc9045e0b3c66d4935993e24d266ec9b710a9336e4db87ba99b305c40fc82bd02f61eaa66bc47f12e53356050827e99a705ec3dd4cd182fa0d046554ccf812e30b2666c10d1189330619b8816997b0ebc0834cb997b62b2c1a48620996f289c30b4cb3968a02643154ac5958a0c6a531cc9f14c632cc5d18b9310b532ce0f18cb11981298e0068cb703c60afc4b38cb1061608ec16e8a6312be327c6598ba3198132ce03481e3108220c440387f30f0e08bc18d8cb303fe05c40c381bd19721f02659c8070e3e0acc0ad85590a2205ec0be82d90d2218c413689bb196532de0f18cb1095608940b58cb69973246c509809b013204343164cb7993e078c65881ff0ab22e8c43085b50b0e32ce2838856943b0224316495f8a0e257c4c0423b801a2874124823a895712ac0fe495f9962078c65c8cb7001a078c6588cb3195e056c1128217057a257c09389c500ce01a40b581ff0ab232f42884cb79962003450e8249042e32dc4af4cbd9996329665e82dd02f61bc43d687c10f561eec626831b137621ac433819d04da160414a810d1949332e3c1817b0f7933265f987aa998f0b3c3de4cc58f7a08bc3b649c583c60afc16281271962003464f823f1389330e3bf822f109d33060b581fe997f17844ad4cbd8eda1e1c16787709977078c65cc16b03f132c664f8cb0996f049c0334cb58fde1f843fa89e90fd932ce64f84a30c0e2e8e2bb8ba29963012449a49c583fa15d44e24caf830e22b23c4c7750efa1e243c04cad842e0af41874cab8ac21452654c44508b20d52653cbb90c0132961de864700a618ac36b8b11045e1652651c03314091e263c189e90f113286179828e993f03ac4af4c9d85fe0b0a64dc2610a35326623f8408992f11bc30d4c9585360a0a649c617042a184a602c329064609640eb4bd9854e324221bc437180a11345ec4c9184aa0ca2647c4930c0532360538412991705e40b98630991314a428385a30359321e32186a48ccf199c09c4c8595421f02641c98b13752e862ea85370a560d5c5d087c10bb20a8c05d4ba18baa14ac42b85390f0e320c05782631741) (ReplayFast.packedGroup 6 0x1cde3018ca70c02251c2458ba518651c1e02d876904761b6a381c5070dcd19ce167884a8afb0b243ec457980fe02140ea441985921dba1e2c2cf0f0d0f0e166876507830ed43ec43bf859a1f621dac05b047623fa1ccc50712050e36550880e870f2e8442d436f8722123c0fc42778a0a215a13ac4e7073213aa0fcc8410ece12842488b2681f7128c247849f186503de0ee81648187249c27640658b0e018e2f68b2c80b7016c07b8ca480b71e5c02d87b301f606240fc80630f9a030c40e84750fca0a1c04b89d905be09a44c2406381f6019403183c3078a1e5c0c4828701f20b0430d830e818703dc41984a30eb1016e3ac805b01ee2304419405b8e0e018c02d836f0f9a030c16e8b94818709dc40e80c30ff21c0c1da838704ea101c2e783ef07e209ec5c8850f02ee2e1213ac81d04ee0e1c41083371016246c13a83c107860a44057842908861cda1c3c82101f60f041df82790e6e144c19883371016110c01f837484ef20741c3838d04ee0e3e13c851284ef0e343ac87370136025c13b81f90fca0a4405a80af066203ec06187f90e060f041da83bf066e202c01f8377130614d44128829133a04d45eb438d87da03dc0fc87e501f6030c3fc870307820ed41df840515ea101c19883370682202c131891b052205dc28680b501661cdc2e88633007e119c35e8377090e14d44cc899d10510e1e16e836f193e1f321b7c1f905921f9215dc69705ad09f631c86a484bf051c5214205848e00b207bc0f70fca07e607d87970eb2091c60d87368017002c339818081ef030c2d5838f070e17cc2bc82cb059e1f343d987970eb203ec0c4870700c6016c14389eb058a03dc0ff40fb81f61de2020c04103990716035836881f71e5c07d87e5040a07141c6838f070e0b2c15d8c7c81f70e3c07d806519b207e207dc0fb0e0e018c02d89eb03f303ec10282c481f709f43d981c503f220bc0618205071a0e3c1c387cd0bce1e5c61980fb0ac217f423a88ad103a21dc12f882484fb071453c8263038a106416e830306de284c41a827d1041106610282c0857732b4162425f829e023c0508104840b0e3403180ed071e0e341c38a3f18fa071410287b304c6097c16e8a13059e0dbc3f28821060620d413ec5e10c2e10642e8425f8f2e0e3c1c68387147e222a102c27d038a030c39b80a1071e0e341c38a3f18fa17cc2d582bb050e271407d857d018606c42d5806500b6097c102427d8e6e02841c7838d070e28fc63e828704fa0afa51fc38d00c60acc077427d80ca0e3c0b480fb03d908163cb80fb03f507161c6838f070e09f43f282050f66071463e8737138b0e34031838f0536255414080ed01f625fe63782c0838b25fc0e288248d3b0a6c45e42058d3a20cc4e288c1103a030c13e87f90e0605ec10249c5871e0e341c38c3292ff09f43f28833071a0e3c1df83c3070e2dda34ec26304fa1f94419838d071e0efc1e18387185e20d417985ed06de185c41084b916ee20921e5c147063d0cfe24e897884fb0c4c419806500c625fc3d98c2f106a0c3c13e882505d6030c11787f90e060ed41e5881d160204d40998ac5160a162c2c188210c06191c1b784750b9e262c52a8403067e2a721e5c38d071e0e1c4608c3284fb0bac0fc80c3045e0c4c0d883bf0786265c18d8829026209f440e849509f6112c22382b1147e0a0213ec2eb018608bc18d8131077e0f0c1fc89c509f609f4410869d08aa202c4bc80c3045e1fe438183b50b7216d403983cb0b16160c51d8b71131e17ac6664a3f83f2030c11781b10b5605c40de81910a86292234ec13103f220bc18981b10562023c15f828102d21a7213ec27d0e6d27161c6838f070e1274619497f938a0c4c1c6806500c60e3c1c3860905920c3c64f8c7c929f172c56541f9870e0e341c78c33129e20944e281f90fca0bac4bf8821018608bc3fc8703076a2c124bfca3f088a1cda4a7ccbb129e115c39b41f98e6e07e43d9829d03f21ecc1c6838f070e1e5c61980fb19a907e64e281f90fca1cdc4e58821018625fc41282a91962202c4738531132e20a20d6c225064105b60b681ac99630aa425c80c307a2225440e84e508ea11fc652c60310652dde5bb8c32994322d42da4b17962e180264fc70700c6016c5cac2bf13d61e5a0fcc1b1071a0e3c1c389c5172a20a40fc8531101605ec167883318662304300881d181715644e84b9585d629ba4bfc45712fd2e4e1f684b9171b0d2c20f4ab781420a1a51fc3c10786109a51ac49d0c0926161b78820911731f44c0869c81fb100428940c381fa20cc0618600905b00dc320863681fb222c07e8cbc84fb0f041e1843f084d03f641688251116030c383838d00c6016c1c783bf07860e1c165879718fa30cc4c28a3504fa27ac0ff810101fa13fa51ac0fb050d2616494869c905b20b44e248ab826a193a416c88b018620b41df83c50b8a08943cb824b0ef222ac09a8b8c91570e3c1c6838718661e5c11285e10ff21c0c455831b05da03ec4568ca5103a159c2af8a9d181522ae2f087f90e060ed418b8a1912b6185425b84df09c20e942b3855f153a1aac6278b6b04261a84320835102fa14340e08363006d222e3f280c3105a0efc1e28b950b890dce20d851e86df0f041e1888a838b27141e083c305e6246455b88aa81f7061c34e40c38f2e071406180fb0fca)))) (q (q (ReplayFast.packedGroup 6 0x2e9c642438d871a1eda060c2ad018235ba6a8c0711aa1361625c895b131618642f485eb051e1adc0cc8af70b2535be065818b8f1e2d0c14340c18182145c0c5877b05d635bc20a8b8706b6116a6b7c18b0efa110c3ba82ad019635ba6c0c4030d5600541f886550139062e175818b082a116c6c080c08767042430383b30095360e1478291016618b238ac7150809360628b835b170e206c3fd870909722dc42e685cb1a360a3c20f8619107a06441a4857f0a5a14a25c3c4151a02341c4ad83b9069e17a42f58b870d3e11f435b48ff830e23fa0c5c0c103160ab2549cb71131618642f489b9077a2a4a0c5c0cb031635fe143879b1afb061c36f4d75863606f40e18133026a066431b864116c600da0c5c0cb0886062a5b6c23b0da5062e1438d7516da062a6bac2870316061c36981711445062e283818a943b2d143158a5507e20a440448404904f0cdc3c94715968e262c273828f052204cc09a8a1c8183030420a84b908b60d6c6ba87151002209c3c087ed10760bac5b88b871af7346c2e685e90bd611f430c828f1af306643544d75818212e46ba87710fce06741f68c83131e0a246bbc5d10c1a14726bac0c11ae20bac4764d7189721dec1758b710b9a0a3c6838d398a321862476c4b91905030606080cf019635c43f688471076110c175835710260cdc69c840308ea23b40824d719ae235cc3f084430fd135ce6b984431ada1df26b9cd6d0ee935c615680cb1ae22d9c3f34d719ada35be3bd8b67866e2d9a6b6c2eb1ad135ae4fa898a9ad306744dd8c0710d6147c136898b003e0ef42c8832d097a02dc32c865d14aa359e325822d162135961f784c69ac7056406d4c45814231126b0c6010aee15bc301848f0725253e4a7842081b3009406c4d5f85ba185a544ca890f39343668687ea9a1f0b246874d5d982e07026adc8f3047633ea6abcd570f7535661f6835d13a5355e16487d481031e7c0408a469aab0fe428280fb081d344e68987ba9aa7257c37343b5876a1e8a6a8c07509d503ee07d875a9a9f12dc5844d4d87ea02242114d4b8eaa27a43b14d33897234ca622cc45050935265d287b49a8f00e40a280d28ce719cc3db4d398b9634e26a2c615189e163454e4d438c1614726a0c56b13dd34fe5c987b49a7b0fb45c64d3388fe34ca69dc2cf102d327e2b58c9e9a7327d430b4d379926139c2728ae51a6b01cc4d64d33943234c618b84e69a5f245c36f4d2d982e070a695c32d065e1ff425c841e9a532f342e84d278bda09942e84d2589761092691c06b0ccd31c62528c709a43007c01184249a3f0ee418d82751a3a089c1a586a89a3b0c6c13a84eb045a18a2652c0251949346e1178b0491db23b42184d198e9a1d6c55087549a2f124c08247cd8f9a049c0814d158c2a18642f084b91095344e28388f29a2302244d746bf8d7e1b6424483830b25343e3ce8d099a121f4a686c2c90fa61d7c685c79d1a1308ec3894d0789722f52552c3b91549341639187dd10421e9a681c7cf19fa1e62680c32d18be1ff267fc01f004628bc3864b878972256c62f89d309ca17a42f5834f072e2e1a666c603091e333267ec23b0dcd33ee49c878a878b0f143b64cf992821e2a5d0cba111e533de19b8a1f139933d619c840299e704cc2734cf1972e2a5c3e04651813a2b74313c6270ca133be20c876c99db22f441f4ceb99261aa43094ce98f5e1f0453b8cc50f7a0f445e784e498171f9c25c87e114ee1fbc1e8817b09ca11d4605860699cf0b242b84ce590161e92671c493094a331a670c365131a00d2269c4d30c3d337e16487d0990f0d8c1b48351190e00d266cc48d09360e4a669c95f0e25333624f8cc78a0a0e4a65ec95f0dbd134e269806699771e8c1da8764996305440a08066982b14bc60a4cad8a8e165a51cc74914721daa5ffc4a317fd16fe2df80850b8118ee31d8138994b00ec0334c9f892631c264bc5330a7a0d5a53fc191069229fa63ec7ed18df141c46e4c6b859e202a3f2c603194e18043b487e50f4d316e49f872e985f0b3c16487250e521cb460fc95f0e152d762bb8c6a952f09cc54b8b5d059e1f1254bca970fe52e563f882cf172930163a882c90e9d2e565ca87f097af210416687ce974b1f9c5d1c2cf10812e8616488da972b0b243b287a30fb22e164af88fe96ef03ac1c941f987f203ec0fc4b2d86622eba1e1c3c30f452c961ec84e494f31d943ec8a790f452b163cb82cf059224e43ed8917114929e648b88fe94c7254c273444194c611045d04a638f0e205c5508840949320e424e875a90a7214c24e8768947f180c2b78493164916ee2d586010c0616ec2b58c97134528f648387929473124c2b78ad69417203c3c749ef89260e4a4f5c17b0ed521a611d86d480b7016c43443a780b60e9a11dc05b0475020602d8080938b016c51c49a980b62e8a4c2c05b18b5259e02d8c0492bf016c531491780b6257a445c05b183d048602d81208487016c121483580b627ba15ec05b05790e4e02d83929067016c4b341d780b6075a095c05b025520be02d8a3c8a4f016c293423f80b608fa414c05b1351209602d891680cf016c033482180b608ec007481d8a0a31fa407c05b04762372405c05b047622923fcc2cf11b91f96249856f18e11f36081810908e203ba3d9c9390f1d1e5e3b38779859e1d423acca0b10c1) (q (ReplayFast.packedGroup 6 0x2e9c3c0891d1993288c3ba4ba78be6161c2b443b5876a1f621e0c7a305960f0241cc19d180e02bc66484288793106441c83c910821e641658cfd0f9d0f2620a8ba7014203041e44a2b8bda32dc48c43c990361c24175828702e20f242598621101a12dc25982eb14561734135826d0a221854289854718c10f263fd898b052202bc288891d0ab22034303847507912e9e6b6883a908f07045888036907310640608847107118861a98621085d211e17584151ada02844e088468c4302bc31048478f3e24ac5234839907202843c9892b0da520e60508b668e072134632828b0c8e0a4452a85cf19e9106617584190e061ddc3b986e90ef61df43b684b91ae22e1c5b885e90bd627b46ac8619042611f455886a911562f823fbc131045a0c6a381c4190e060bac4268d01103620dc3da84b910ca317c4ad88ed1a3627b430c85e90bd61bfa381c2eb0832213468087030fee2a843db87b1108a12e44ad88ed1af51c36109828e8e070bac1ad870d102635b4423441988320f1420c8703082a35b417580c110720bac42687f715421eb469d480990162a5a20cc419082a0bac0608d6d101220e641c89c186a62704310c2910c42262a404c8090e0710546b68703107520265d387f785d621343fb88091ace1eba41cc0811aad1b3635488ab160115a62888513067a1b342b4438d8c2e18642e585e90bd616442c38d1d026620e2060c0c10ebe03043a8838d089e10e406087490dca1d5c3a9875d0eaa0bac25c8b9f1a36219462f895b131618642f485eb0dfe0a3a494c929001d0e361c680c10ebd34be19b88878c0611d44438408871b03041c6875096870a045a1878e9a3f0a8c14143c98c2e320c4c5861909ca30a42f485eb051e0f246bc438d81821d24060838d08b2111437287570ea61d743aa82eb173e1d8468c82a314ee346c3b148ab826622aa1c6c0c1071a1e5c37287530eb61d9c23f8d330eba110c3c4c8450ea90e3606082eb0f1203041c6875c9a1f28c430a484d803e008414a438d88860e343aa875b0ea61b94139884c871b0bac1c68789882a116c1ad88130eb50e363ae84431a31030606087890fd60e34428879d1a1e0b2c3e94d0f922e1c4a3c4c0c108721e243b887e9071a343c3d588dd195e1e3a687c7f30fc612e437c85e11a6e05ec2fd85108f13030421c838d0f1233a63be8787181712e45b947898872302c25c82eb1a0222846908865197e256c62f898b0c3220c42f485eb0f120a3a605c43910961e6c1658d2f0fa11e2668d86ff83322a4c09a8d1e871b2304060c38d018225543dc8d0f0fd50e3637f8459088a03041c6877105d61e243ba877d05d632fc3c38a770f060f4450ec4b912a613923c4c77d197e1e243c3438d8dfe1114060838d0fc61be43f387e9097228743f985e108fe34da50ec6ff08b203041c684451b0e1f843f487e7143a2e4c3f64a1d98161fa21c6c459088a0e344aa86731a920bac50e8cbf0f810e3622c844512aa0bac1c687090ff6206c41b880d173e20ec53b8d1b10790e362f9838d097236343d78b9f19d21eea6c6c2eb04c626e45d387f710121e4c4838d1b102936163c382cb10d3207c3b746ff8182255437f877108331db420c881f90d21daa37fc0c1103e1bfc6c28d8792aa1eaa6c2c2f905f61f9c37c87e30ffe110c3f484b91a6a05ec6bac0fd13f534d62738d3509c935ce40787b2903f0bac37fc0c112aa1bfc3f187df0f561f9c53787ff06b6110c3f48d07069e1a7c35086d11b091ffe3f38aa10fc11bfe3ff85170dfe0d6c221881f0f6a1c243fd881b106e12e45b88d1b0bd217ac4f688651a3a06646b4c1351525207e221870c84fb09f41a7470d86b6145c5c387b7103e1c343fe8d6793da06640ca8d668dff1bfc6c34d6782f627ec6ba8099013608b411783190c5618b46a78c3b097a17a468e46ff8dfe287437887ad0f5e34ee3e08ce388fe211250ecaa11a751bfe5d387af0dfe1fdc4048a1313da05ec4fd86031aea026404d8475045a1a14316484d92a6211619b8cf7139a100c0ba817d07e22046319865701391ffe3ff835b0886204440988ed107520e609a864f179a2ac42728823872e100a409c8ed170d20466b988468fff116c20a87ff1ad220ea3ffc45b082a35a43dd8aa110250a2e63286850c8e18dc50e865b000202da060c0c10fd60a2c22c82a30f7220e4408877f066e0b3c42887118c021564611428b8196030441c82ad1ace110c42288230efe1fac38887ff19c621442f0884f05d618542bf83ed109a0d24517828b0ba1213617588a1109a1c443ff85290322213e1438171109d338e2218ce31089362e19e89d31a2f0e8428a484f85d60a3c427898a99c71dfc67187ea998703ac68b484f85d60a3c0de85cd0a22144c11682270c2a151c19e8a3a90471dfc3f582eb1142213438888230a5a330c427831b19c621442f085610c2a2b942dc858b0ccf01cc3334ce385d622844268ce30c0522860ce8c831142301a6b3c81116ce20e2642c2eb033a26ec6418c0710d609ac13681190b2202dc32c865d1ace18aa060c0c1088a11641518c850f561f9c3f08aa10ee13216642877b0eda0b3c3c38ba70ee91e263c48d898c06329c30084930ad62b5a642cc851b0f1ed43cc8d6f974a28fe3008577147d3216175838d190a1ebc164857116db2db43c94c85997e) (ReplayFast.packedGroup 6 0x246a381c09b17210a2e060828b0e0630ee4a287b48e070a2c0608703120323a448087aa8e0730ec14580c10e06116c1ad8b87190a1eda381cc3b01823214145874d08860a2c3d787ad082a30ec511870319a7323c3d44703866e0bac1dd884d0bda23e456f8b710c2a057410989930e062ab45588369132a193a647c5f312be23ca622c29f18892e1e17584b9170e341c30c898b0a320a3a61dc28b01821e2c14f8c42970b0a7c488c9110db91a8e1dd86a3080a172c5e386150cba084c32546a38776022405b86590cba194c325809d0426005c687428b8be60a2c35187e705921f3c6a9875a8d470a2c2f980c10d4630ec22d87e91a0e1d443ca82f3170930ee37c87df0fc617cc20a84430fc2288c19b817702fe1d444498a0512322e163e2895f11b9224e04c8892940b18e4319862b0cba02dc028804d0d0a30ec2f48ab08d471a8c22d835b05d6098c4dc828b1a020eec5c2891b02fe28125c2c2eb077634041ad82631372026c502ca0513822e1c4328135133928162f9875d197a337a4b5cb850ec91a8e2218415051603044b5817f0d460b2450246a399ba2e3c0d88c870d4602641f88a02990f09e457746a385d60eec351496b85d60eec66e8b8f0886105413182c904f6026c04c896b14090eee1de83bb0c3128162f987550f92257c369496b83621a8c40ec32b0a251a8e175884d0d46014402684bd02661a145b88be1063617a411b868b15611a8e05b86590cba196c31586a3033e06841a88637132a2812145c28b0f311e5625c89ed0c321e5428c896a8f2b12e44f686190f1214643f6428b81821e3c1758cdd0f2a110c3c9878f05d633743ca874b171e209c511817702fe323c145479588b61e6c1ad84b91a0e34e45c3428b882a1e54376878f03620a2c3cf881d0f42180c1e8847518ca321a40ec5ff10390a2e0d189f9124e0a2a05ec1450179321614f887a90e30bac43847d38be61fac3ce82c90fa6334c3af48a18f3a0b2c68440c1818222843dc8c85196f02843af4c8581821e74513c92b0e2523f62f68919144e2dc2450c0c11a1921b617588a119090ea665b8a1281830ea4060875083e707cc3c743c991ba30143c7860303c6123c07640c187521be43f183c90182028c49b87f30bc221b43f484b911fa34da436c7f301461dc437d8ce90f56344416e82f30f8a21b41434d118146286425988391a5e1fb2674c7f319d20bcc3e28917922e1eca674c2630959245e48b88dc999b201c2f08ae098170eb402540ed857e03b416246ff814a347a1d4c3c90dfe0ea46668ce91816344469982eb09722dc42e685e11a020a3c4dc883110ca06644e08d1b1ad134ce3cd8d7d16f1302e3e08c0b0f6d270625c82eb16e217342e585e90bd60a3c432841f0c3213ac1098519079f2a0c2c986a90db20f3c32743a98dfe0f241d4876d13821d22562c2cb0edd2706456816b0da90ea666683c90dfe03041d444ad8522289c50c43c187821d921d4cd1105d62b14052840f08220ea44e084ad0ec211bc697c62111a1270668880a505d623444e08a47195e1e7a68ac7a505961e32562c74d0f8233ec5cb891711e50c3e02c830e8dff2b146668ce905d6344416788070e3e20c442584b916e2284c2e585e90bd602d468d8cdd083e1bfc68a4ccd8792333468ec8c10e9133361e48d111a3a33343b04d1d91820f22688c2eb114235b2562c3c91a222b1268cc0a30f2d34461e480c1126e1d241e480c1126e10545108d6d0ec2246c04b8d5499fb1fbc483878e99eb1c243a84b4385462d0a664cbed179a185264dc19119b92f9e30c86170b162bdc5e645af8b5e0c6a5e3c3ed07e202da54cc09915312a2e54587a081db049c076487190e22a9a5d3ca6d0e952df638a881a94ff0654688493b8f4223b611d8902910f14c45f3481b8f16204e11d88f28fff17fc3018601092615ac55c478993da341c53f86188eef15ac4d147158142347a353c349178d0f261e487e70ee21be43ef87e301821c5417d82f90eee34d425984b90c22183c3f48781108a1f8443586a70fd91e06131817b15b627ea3bbc47508fe180c3f947158fce1be43ef8715096612e43f488390fda18843f08aa1108a0cdc3d5847f110e1fca38ac7e70df21f7c3f18617131617a4147829116c606640ca8715016602d431c8ab11a691c563f38a190fe6262c14880af19061fb43f4891d0ffe1f8469787aa8e1335cc54b46cd96fa0a3a20cc18712750f2606082eb07921d2437287530eb610643cb876708fe32fc50c875d1ada12cc3b086210f1110661e4875b0e9210643ae84b90d99106606083c90e9210643ad82eb082a35b43b087090966188469787548e131d4c1758b710b962d8c4a9871488331d6c175874d14de2e3c3b080af1a320d6c48e88130eb90f2617583c908321dec3be84b91ae233a45c389531ab110661e4841901420bac3bb87090ff6206c41b84b912b618642f485eb050e23b40b88d1b0a22144c5b5839f0d511dde1e4841901421b3425c8d7e8d9b0bac4268d010c2e320c4c586190b9617a42f5828f077a06645b18715156211f436643c988320f243bd8d850ee61ddc05082eb018217cc5d384b3050e05c42b487810c4233222b4c4b70a260cdc19e8c9b0c2a2a9c2c68568993717a43058c9a974f1dcc3bb82eb0c2e262c30c85e90bd60a44057828702e2))) (q (q (ReplayFast.packedGroup 6 0x1ca42f0847f10ee156450c8615190a1a8c5c8857f123a1d0460a8567071926d617589b4940b261c3b74a018abe17f24e0c5670bf926d600082e50e6a1cc437087450e4e178423f88770d4618546428b91123a151c67b856716d625124d0caf313f9267e6c48748930f207c3a4496995aa1daa4afc76b120e1e0a47bc33d080515a62f685e90bd60b6434b86b0871b351439f42e5800216bc39e82e5071a0bac39388f7012e1cc439a85f3080a173c2e583ed0c2e185439d8cf70ad215fc399873f18620644147438d80021c9c3958c4912b10b96000838d05ba0b9439682bf02de1c2a1c6c96900021cf42d7872b0dc21cc439a85f30e4a3204511838d12bd25a600085af0e5625a416e82e50e5a0a1c15f81690e1525a6000873d0dc21cc439a85f314462a341c6c5690719257e283873e92b30a1c39549458c9e2a7435a8b24923b15945f645778aee2aea108c2110a39245e132827a91ef11d455a488d934217422d7c5af00021cba404c47d1011038e1f783f101c521ce4c086dc90130cf420447ed88fa0f3427647e38bfe180c6a086008b5f16bc0008c5a8b5f16bc3eec0010e791f4e3e987288b5f254c00087310dc22e441758cdd171e321439c8a990b5e098c5a38703130d1f4e2f98c1e8f1317ac25b86168e0f0e7468b46a38bd612dc698861680b331cc140400180021fd402c8861059619ee3ee87070f4d12b65288b14879300cc31640598fca000600080590fd60f24060449f84c617421e4c8510ebe0b3c3dc829f014223dc3ce41838306069c0e840598002030402c87b9053e311a02cc7d30003030402c8873000201643d583c90fe61bec24f8cbf05ba0bcc3e289590f65127e24f84ad05e61f1448b8750895b098c3f984ad0fd1127e68c87f30bc21be43f18439089e1fa43f084b91a6e32fc62e8c9308ea120423c82fb093e104c37c87df0fc60cc44c983cf118a19ce0e284ea879301641e48000893f0d2c212828d0a3d0f2646083c880b3000406083a300b2127c2efc7c10af31d346ad8b96893f0164167879710121eca02cc0c1000201641d1878b0c06123c24f8c7515710e8e052896880b3016400089371ac21d2a02cc0010872016425c82eb04c626e46808cdd077627044328c5f0c3204d418c851904262c14549405991821d72000c059018230ec02c87e700022e8a063c7b3101e031a05ec16711e5016600080c1074601641758d010b5e1d74622867280b31054175884d010a016405e829f031209fc04b857913fe11fc2e786a280b301643cb408599f602144aa874a8af31d9c0508c3d04fd0e8e67a890085170a7c0f9c18919a902f63e0874d10262e5a042c29f19f501666358a968003016406080010eb61f9c4a287b519ce0aac04285f3111a1b9a042c88f107901660f980bd0182000415585df136a0a2c3f48359196a00fc29e8a0106f60e8c1f58059010a30e42bc428b817a00043c7875101820aac2ef89b50fda1fbc3c480650f8907ce05e80c100020aac22284590fd2223c6378cb4817b000406080bd072a289205ec2eb0182000415581f30bbe26d405e87bb0e9a1ef4145899f0f6d0a2e15585df0f7a1e2c3c48acf0ae102f606080010556177c4da891d051602f4673428b86b20bac155875d0ec2284c6a580af007e14f450080db06f6020c1d183ea817b030400082ab0bbe26d41ac828b007e14f4500837b074602f41f5428b86aa0bac2f98cdd03222814145895f0da612e46838619069615fc33d4a058556177c2f98849111a1b7a48ec0c100020aac2ed8c9705d610b43ffc0af14251e2615585db192e10b401385f312be003a0f9c44508b207cc3a687b709721ebc3ff87bd07a20cdc2728475175d07ce6738ca908b20bac0f984b9051624744838d4b0ec214cc3c4491d9952116414585f312be0bac25c8ca919ba341c30c81910afe146433dcbe9148d0a2e1758793193612e46838619069615fc5f4879e83e711143ae879b0be632f2000c0c100021f9c4a285f30f6a0b243e7875b1aa61e62000c0c100022404000828b0cf60bcc3e282dd03e51e561a6851b034919ee37c87df0fc603040d889ed1426247425c8d0712b602d430c87950a3217a410987e11a6a2ac433d8a2302ba069248eca13015e27b43f4891d04c61be43ef87e30be61c0c50283f1153217442f685e905ae1a5c558491d82ba068451187ed123a1f82000c0010f620302512c9570db908de175884d046e1a8a3d8c957170908de2d7832b13a5000614585f3018206c45c387ad0b5e1e2c5e9874d000209a466940018f6e1ec43d686f105d60a3c14880af144a2ac432f867516e202dc5e38007000202240c08407066e1ebc11b84b30ad22f9a11bc4770c32084c11b4b7188ee014425e8236944b17a45128b7097a71eb437888110d470bac6428b910d4516be17584b90b5e2f4a5f3c6210f75204613688108d470a3c35182909023173c135840508060d044084b91897a33ca4c3ca05016e067c4c34b8785d617cc66e8b911a0216bc66f879b197a1d722d7c2eb0776213425c89c1170e21946838619026a0d2c1098be7152508de30c83bb156216bc34588ab0b0e0c6c6a882368b5f11f430c83bb15621aa445585ae972310545c8895305d60eec66e8b8f109a2d1454c8685016e281432e819f0c96321609a831b00ea13b25c8c09b02fe) (ReplayFast.packedGroup 6 0xa8c20e8738890f26a4303441d85461ca43928caf0e150f0645f885e876f0f041db81f719d90f061db86090626271c00043b783ee0ece1d987388183182422580c08767278c392433f8046008428f41f792720f0442f893903fe013c4ac885883d7159c28741398aae05bc285411195e60a0a027c2eb03fe136c08883bb03d6013c028822b05ea2f442c581390f8e18542da866915860eda0f5c1ff05d6044424384db03d60ecc1318a13083a19bc66e81910776213416487c70faa07dc119863b023202d430c87d10afe16b46188c1283ef07fc2d582eb022220ac26d81eb109a0cfc24e81f6883b161c5598bdb0c32107425986a70fa10ece2d582eb022220ac0f581ff09b60cfc243866f12ae0eec426849d0f521eb413488f912320bd417b83b30c7519be0f58111067e121c3b58cef01422b52243c1110e5a09a42d5882b05d607ac0ff84db067e1b8424e88f912320bd417b86cb076708cc0fbc1f706350cfe18987250e9205a65c28c04822316ac415811103fe1f4c30482eb03d6136c189884d07760cfc119822b02d2098c5098cdd0322207c1d9823b0d8218ec08c80b50c321b7c2bf85870b5a143c523833718621b4a1d9c19114260ecc08c80b50c321e6c2bf85870b5a1e7c6188c6887671e4450982630776213431d41698766255c0b4433f8b5620ac17581ff09b604441dd85f306360c3c19f804f0b1604e430a85b50b6e19a433785e90bd60e6c35786b1090e2d1219fc5ab05d607fc26d882b109a12740fbc979067d05a624e81490eda02840fb8169050d04460ff82eb03d61d243e987b10e9a3374509826309b60444119822b03221d243a986e50eae18ec08c80b50c321d742bf85870b5a1d842878c31066e1d52088c1ff0b5620ac17587530eae136c18d830f158621c426d81110ec21b9419f855918811b2e39887350dc218ee029864f0c9619e4365865d0c762f1c0d2800702ba02dc6c58d288fa716ac41587d30e4921c6027858b027218542da8669076f17ac594433f861e0edc2dc41eb83fe136c2d582eb10560fe4189822f03d621c454d86cd109a0eec18d8131061e0edc5ef85b9038615640b8897118860cfc602cc050e99310e55b87611883181c24c848b0a0a30ca4b8c971011d2a6e0f589390e861d943ec87a305921efc0508a9a83d708bc0ff84db0b560bac41586cd109a0c6c18783b70b7215640f543b38e9a323c3c541eb8c0e127424c848b186603b40f586dc861f043457285cd052107de050860702120a1c08281f701ce0c3c1d94115822a044c4c58290982b29542e848ff87de11b2366c1990b161b3231dc587182a2a9a088c3bb0b0e2a9c2db85b511fe18642f485eb073601cc088863a98771e7c28388ee987328943924c1f87da31ea5a3c09b19650de629a8378928b2d1c4a2499d87763322418c84d1339199e2f08830879f0ef41e745698bc215a21dbc3b70ccd28e61d78a3886f3110c1bc4aa580462a925c4c15117112a5605088f28dd30c4c678436f87f20dba1d6c29b19a9086e1d6834482db086c0b6401d803a0084374822f038120ae415885b05d61d140ff8c1f15292a3622a8a8c983f161c5ed86150c3217342598291083a212c353c43f0d4d305630c8bdb0b9a17ac148841d09852ad65e385d090570b3c4158ab5182a0c4c1658cf11a2a0a2c3a74c158f6226d255acab5166f0b2c3964ab590561c943958aaf8e52062455a4a8d807e2a32415c82b155e2cda418c5e90bd620c259bc7670592268667287da9063172c4d0482b955e1e1c42d882b10ae0bac1178831100e2cdc60a85630ad130562dc850f072e15a259bc22f063604c43a288310e3e07fc26d86150c2e2b942c584b317be199c0e185b90a1a2cdc22a862109fa212c23a89d2955f2e8c5578be985962812040c0810fa92f9e4da87a897bf00746914aaf8bc208bc0ff82eb0c2e0c6c25981310ac20e942dc8475155d0f0649c83c097a70bac5534ba38f421d8c16588ed91da1f5a4e0c483138120ae415878710e2216a415ccdb0f061c64415880310d92e4605080d6923b247439542a185560a8439546a797b61a9c1484395872a240a49cc9390e6e07fa5c7c49917bd2e1e3008603194e15ac2458392810302043b04b7d99ca1d9a49cca5106261d145be827312721e5c4058cf096fb29443e082a3153d2dc60b081a496770cac2874a5194a20b3c165857116fa1d34536c74b054629b2528c2cb0e5229443924b258b5e0a02582c7410e2a1d8a1c6ccfb059e0e32546c149014203724d2c04f027125663018601091626920f9c75503e61e4a472c53b11c923fe196851a82d31b540b482be8fbb00fc29d8b82850b0a142d7c5af0d47062462045af951a1daa172c8ff0f45016e02d8b3a83ff07fc30483130fb908de0cc859283ff0b940b8860906260fe42d7800112b20c4c30480010d461d141fc85af012e254c20285cf046d079600c840880b70404249805b135207940ff4af387f202a22bcc5f30af11a8e23f82e50c120c4c1fc85af00021cc439a83a50d4614342af8567159f36042044ab5847632041434a9398961022546c1870da921ee43d8c42927724ec3b142e58c120c4c1fc82e4923b1c945388283123a1ca2528c571144b08ec38549b58f160e36409874c85cb000417289b505d60e3248ec23b19010e3639886e10e8a)) (q (ReplayFast.packedGroup 6 0x11cc4f048b1812e27ec36a483b86520c840a88824906f247449889e70ef622c43da88d50552239c4068a77107611145cf8836927314ac2cd8c8891631dec13188b10a5626ec41d48e78a6e239a498c9e7107924764f2891c92470fd41f98b7b18c207aa48ec83d0552223a47fc293051e045c05b48fd87861efa476c6fb0de60b3c39048e58e9a2a443b348d38aee1e3a461c0330462070245fc34f016628ba2bbc56f0aed221650587508c1b18342e8487382520b02407c80f0f562d0c397480f99fa2a5c3cb880f19fa1eca114c23104522312438c5e3140121561f285c683a712e4212418f83a60754125818e876f1ca41db8724909f029c084481f915a1c92409c88b03c232722d6c5ad136d0e261c483910af5202e1f6827d097e1aac44186a101660d3c211427d87da263c20f80b304f92006210841f016a2a923fec39d06d1036601380d88fef0b7c5ab47e5862e26b23eec11914251f561ce850e8fa71804301848f16451f4651f875a88232f8c20847cd82fe30923c0c7e510c117fe2ff8603193e18023bbc74b120e1d8a374c603092615ac30046cb8936123436446c1801a23ba2b5cb23134615ac3d046b98c02329c353405980b21e9a353c5530725177e3c5874d0bce177a03cc0790f9917be2f785d08cdf0f542764189850e062414140c387aa030c4cc464d85ba0b7c31087da8c770fbc202462184ae1e922efc8130f5110ae2f9838c8487090c21545cd8582187c23988d28b1f21cc3a545698bca11ec47f450982b623ba215c03d010d107663f850911dd0eee43685131806143a13bcac50f0d08de028875b06261e6411b8d6f0f6908de02882278f321d6c39c80a1169506de14f853b0d4d01463608051128e1b04028804f05d619bc0db8237044e1ec413b874b171e1f4c3e883470fb909de3a6841d0f1508de11387630f42255c3de82c911d9089e3c1876b083a1d220f9c0070349014617581b70cde1b04028878703a31d9c3d2828b10161ba2028c2cf0596178441584db077618540e8805110e228142ef803f0a760a7c54689230e9507462f089c1059e0b2c2c68227140a07cc22a853b007e23945c183490662147c289819102e2074c0e8829f04961e2a0f9c7af053e07ca113c33713f2288c43685fb168a2b3a0dbc66f009e1b0426d83bb036e17cc4268237044e185430c85cd0bd217ac2f68291051e2d8c0ca827705b205ec4fd85130132221213bc1190d221a34318864d0166130a113c6c1009e19bc0db8237077621343ea85f3044e17342f485eb0bda0a3c0cc86a90b260cf436785130d1e05ec16c423790061d4c20e8790844f1e0430b84b30afe1b0426d866f036e0eec42687d50be6013c113827710aa18ec3de82370ec6115405084150292127427d884f020a0644529898306d60dc42944227844e0eec42687d5009e0cdc21589930ad1089e426819905de089c5b5828f16220b640ba826d15fd15a62c986d10d9e1b64350868f06a20b644c6891905ee193a13bca3d08aa0f8428084f90262122c18d82250eed08de42a863b1092115431041b7877620ac42687d50b1e1d9c0a48237102e15a430c84b3036e123424d8277164d15a6415858f046e205c2ab83bb109a1f5402785690c2e262c2f485ed051e0b640cc86930d72164a2b4c4550ece052440388571056136c2598621036e212c23a848d0936274c593833d0a8a207a11bc82b0aae163c40383bb066e08dc2b48614846f0cdc41585570b1e201c1dd82370c2e15a62e585690a1e0e84201423789b60cdc4c9882b0aae163c40383bb109a1f5402784b30c1608dc215884a8aaf1b2c2ab442b866e18544c98617077621343ea881f13a60e842874237887e23f421582d9015e1a4c14a86b9046d163e1dd884d0faa136c50c82cb0966014443884550b1e0cac4008b3b0c4217ec4e987fc8b1f136c1dd884d0faa0b2c028887108aa286425980810c42163c3ae81490a0a33640db458f89b60eec42687d5059601444388a190966178430a89c107da130440f855f0b1e17f45b185d108ea29540db87f70c8d21c63aa8b6d0f9101462f086151382286419b899310da01445a285fb1675014630a804f103e0142436c47b169d207e1dd804f097e130431a8a7b0d5219ac4d2831a8fab21b419689bc8cdf1f54360804f0e822e1c3a282cf0e4a1c9c39582cb155e1cb2028c66f00a21aa23eac04f0e82030436085d3062606c41588b870e8a0b3c48e47d3866e27e42ac860508ea10242018279149d1f463aa841d0f251dde3bb85c48eaf0b2439ac93b0fad1b2e1678b7c8d831824189800103fe1ce2353c03f124519be57186b715d633aa0c4c18905610eae20983ab068915562aa82c48cd3241c3cc463b901a013c40a457d96fa1ba22abc2730dd1142e308851c83ef029c468408d935e02342e840c183ee03043df857d0a1607dc2f9896b0f45142e06081f7126110762b98a34879300c41e441f78aae10740fb83130c12000428587370ece028c4614557818210740fb82cf0aad0e661cc88548aaf182418980010af22e6c3e040bf817e10b21c6c38d172d07de20e81f712720c4c3048001059e1cdc42041f7818207dc3da450b88ae000220ec0c1185e1caa1e0cc390e510ede512872c818307dc1db841d0e860a7c41f8313018218241898001014a0f041658a78883b) (ReplayFast.packedGroup 6 0x53c19982b3001a151436583970db62364181870f064a0c8c11280cb09fa140c25984c9078e263c36480b307b60ab438d855d0b710e5e00085450d9605641fc81c50156025c37d814f09b61bf43828667072e160c2a3871b128627e438043978c2a184c16e84b310f20c8a1c7c47b0c750716377800114ce1bec0a78025004e1b8c06982a50dd607143878701071e228c38d81590de627e40bd8337195615644e989250e410e3e0ac86f304c61bf438282dd142627b405980b507921c0c19b8a090c5a01d41b44333801a1b740ac86f30002003446d82cd128e1c82145c91d020907fe012802712b90566000805f00ba0154012800d004e056446f86e30896029406a81490db9072e00686dc838b0094013843f1215056600686dd190200040ac8b670e01056600686dd0dc6009400680271902260a061c69305a1000600680010dce03c4061871300be017402a86fd0e0a006c36e838f0e4211fc0e5842915320b34266815905ba0c0c50989ed0e46149c3428cbf0bc20e9425b870f016e185422186590cba084c2a387010d6e192c5568333038a13b20acc00d01e21b740e58429071e1c8438980010dce11fc061815913a6102438782790886288c3804159839603c400686dd08520004373838f0e4223bc12f86eb04c607fc14581590bca198a145c00d00020cf437341ff801a03c436e81cb071e1c84477871300021b9c23f81470bc617f42ae88a30e35056600680010dce03c436e81cb08521c4c1c7872108fe2a6413180c30ba61bf4382801b0c6a1aac32e8c8b1236026c441819511fe105422d835b02b1072e00680010dce0e3c39088dd01e21a7438b871303960ffc3fc82e905ce07fc23f86dd01861bf4382801b11da0b3c36083170e7e0a2c27684e70dd60e5c4388845095a1c04221870f096a220c35586b71506353435086cf0b2a21ac1a741cb801a1c4c00086e708fe00ac01389d903951fe6006871300021b9c390847f10211c5e006871300021b9c23f802b004e274c0e5c70f062e072a34ec00d0e2623741c7872100021b9c23f80f1190a1a7439f8291051e1c5c34287f91023005c40847178e2e0034389838f0e420004373847f01e2030c4e9870f088633dc3804811868210223fcc6f30e42003436e86fd0e0a20444ff83f10ff12046379800d0dba1bf438280890ff318b4375828b0d811cfe37e801b10211c5e00686dd071e1c8434e86f301e22a54583469d801a1fe2214c147004a003401386f3152a0a6c069438f8dde00344f086dc82b31bf400d86410c6206540de81bf00da00da000c00102b21c82000c38f00021bcc06180f108721c3c2278701001a017c02e8055004a0b3436e84cd11de028c0a38a29054a1bac5cf87170a0a10a40848105009203ac364438f800223b40acc603001a128c36e400181e2017402a8025004e02941c78001053e034c4aa815880030e3c006871301e2000405280c308721c3c227870100be017402a86eb173e1c5c282869d099a0a0c06786dd0852042408280eb0d920124360469d8e2e141400688dd00be017415982cb061a1c840fc89210c0e1c6c2ac8bf88853124425086c8871f1a7407842ad8dfa006c4d241cb93ea139a07ac299050503c6006870a818b144400c850e81870034385800d0e26009401380f50dce030c37980c501aa036c04b80ad158e072c23a847f0e4203c400688b0839703d40128027018a035404b80db001a1b9c01589d9017e1c3a062c00d01ea1b9c389802b004a009c09880c509ce13b425983c708521c3c4e9833106ea0cdc38040c5818a036406186f3001a03d437387130ba611d423f84770dba1c840a382ad01e210041c740f1801a03d437380c30de601540158025123605c4477891f0e3603c4380890d039626fc1a383eb06e903c637e870500360cdc4fc88930f9a2b42062c131001a03d406186f30052009404b80ad018a246c078814702e223745d088b1039a089449940c3801a009401380c305361cfc06d40c384e6003401280270186035454a86dc8187003438980f50dce017402a813102b21bbc0068273152a036414f86eb11ba1c1400d89370e42241c38d80c316020b7c17382e9179124de0068273152a036414f86eb0056009437e801b004e11fc67184e709da1c0425983c706ea10a419889d30e1d03d602f805d00aa00940068027126e029406c80d5053623740ac840f0946128424880f50e421b0436482cb18ee1332500c13114c524de00686dd004a009c051893701aa051c47649e196ba180c63a84930d911eee04b80d30e7f051c36e4253854a20ec191825310490a0612a832481031cfc3dd82810101271e1d7860089eb158450884f493532fbc1b449a585ae1f34348430f821e0c3a4d1c32906460934412496b92fe052c445882512d525fe191832904b220924bcc2a911cd25c6152883a90af180c300848f0ad5134e0eb84d281e7222c40981e101e607f23cfc6030ec3329c300848f0d4d1cfe3b0873f10ae1e7a463c5e508f217f2366c2f90d9915562f688c68503180c3008ca70ec2124c1c9856f0f3d03e61418281060203e42aa897e92d709141904959868218c239fcab70e7d215e0c38a468103215c16680809293204c083493b88b22522498c3d309c91c263c7872f11ba1c243d580a112550d0e2508343186d02fe06580be923b))))) (q (q (q (ReplayFast.packedGroup 6 0x13f41c544f989f20e2a27bc5030715054e0a9838a82af055c1c5413f827e0e2a0a1c14307151236246838a8917122c1c5415582aa0e2a219c433071510fe21f838a887710ec1c5445588aa0e2a277c4f707150f761ee838a87cf0f9c1c543e387c60e2a1f0c3e10715133e277838a8997133c1c544c989920e2a24ec4cb07150f6e1ed838a8937126c1c5449989320e2a24bc497071505260a4838a829b05341c54495893a0e2a225c44b0715115e24a838a8893115c1c5443d887a0e2a223c4490715053e0a7838a82e7111c1c5406780ce21d40b9459d84aa1b021dec2550b390ee61dc83bd0a351cf616780c78ef217cc06347239256003a38ac43911a10e2e39e875f07161ee4391871511421faa1c5c38b0ebd1fe60cb869f16651dfe127829b0f751736155888e87171c54685838a834f21d43bf85cc830b06140d3852d039d1eee0c783210f3b0544056477f82e6019a39fc2a507951c1618f8705020916761528a1481e303c40ac81f101ce16722a9c5530c011cde0a080548e470a6c54447158e2a1ee43ce8a270e7a1c5465b87b882d705ac0074721872e186a38ec139057d1c6e11582e7063502ee1a980ba8e2f0e5c29687168e2b1c5468647178c3a186c2e085bf025e036410b830c8e2b1cf438a877f0e2e091c3ce471798361d7a38acb1710a11c4e132809b013229f453482b88e1f0c7c160870581ce0862364c4590d911c06153859a8dfb0aac3a046ef92060b3437787d68df70674131829314de045c4db81c7041201b441646f38dce145c0a0815881db078c11d80ec8ddf1d8c11d87a08dd72604007400180022d92129c00104a51b9e00089a28dbf00044b546d5800225fa360c00112e1134e00084d281e70004079459d80022522295c0011025145e000883a840b000410242438002090a226c00110410fae0008928874f0004466434780021b0215ec001196108fe00083a6843300044e241d7800226120c7c00112cd05ce000888a824300040904159800220d2078c001057900b6000802c81b3000441940ad8002075a033c001105d017e000823e80bb000410c4055800220a2014c0011049009e0008066804b158441e401b897a2b94273400f8002003a006c59f060a188a000c00d0e16003400d8713004a00a400080270a7a1b4c1e880ad00be017402a80d9088a114436f8bb311bd03660128bf70001009e012800d004d02b6012800d000214ac013c1590e150096006870b001a000400d802513ce063c15188f311ba009c36986d50b3a1134481802b82f62e2a013c00d004a000406c835b004e22941a280f108a22ffc36e40278be60034452802711ba00940b98000804f0c4c2f9800d000223b436e87150e15009600d800101b201540158025001a1c2c01386d308b20d1c1f5402780aa017c02e88df001a1c2c0008027054623cc55086d4804f0034385805500be017446f85170da6009c00688dd015a23cc00689550db902b600686d5066e0b3c38888a4804f0034385800d00aa017c02e88df0a2e1b4c00080ad088a1b7c012800d004e1eec4e740ad815a000228bc00101b211641a3851687d70fac48645178036000406c8055005600942ee83eb86ea14dc1f5400180021c72014c0290e3504e628b81388103331c04046e3910e0202365c93901011b264ef80808307060c04046c19356020235dca7701010de61bc8080885f10bc040469d92ee0202333cc310101168e2d180808c77145c5db45a5981202022d0c921010116765de80808b372f0404045419832020229fcc0f010114d652b8080835306a404041ab835602020d3c1a701010d4e1a980808a67167404045318b420202292c5250101141e28380808a5f145c29f452d8a5e0202295c533010114a629a80808a47145c2a045058a620202266c52d010112b628b86ba8853145c2d241af8a2e06ba204c52901010e5e2cd808086b3148c04043578a0a0202199c51706b10ab628b835683ff14ac040418f80021c7402e8055004a009c228893d1ac50566000871d0556175a06cc6e301b20564000871d001a1c5436e40d980021c74371818f08b211140ff8700815b009401380db01b229640a380ac83ff000438e8027004a2454387800d0e26279c37381ff194e1c820ffc3ed08fe21ba0e5c3030c39063e000892d0e3905ce4f3870a82b3329c476402980021c740148025001a224429c86e30556063a00dc01b00021c743718b9d0e6e23b200dc0010e3a00940068027122a1c2a000c00102b2006c0e58313128e23b200dc00d0dba000402a805f00ba006c46f800d02e61c2a0e2c3250646091c15741738896028c0ff401b82b21bcc000801b01721274390401b82b21bcc00084db038a025c38286fd055a1c8c333839712360fe405586fb029e006c0b982dd142627b430b815d09662b9c27e843f08aa1c3c38083ed121202cc19c8b3882e70564379800109b6071404b87050dfa0ab43918667072e246c1fc80ab0df6053c00d800d064a0c8c11280cb054a140c37583c702e605e4477860311461c8438d838f1692220c2dc85fb15310ab61cb81590de6071404b891b07f202ac00086fb029e0ccc15986fd0e0a006c46c83030e1e0c8c1f689d91212032c1528af508ea006427e86eb096605cc4c780b3055a0e3c441439782b21bcc0e2809712360fe405580010df6) (q (ReplayFast.packedGroup 6 0x235c39782990e4d0f263b787c5104a1f5a039c07309cd0e860c8828d17861022018c4151a560b542f9804d05f20bec17584b9006205e44b8823107aa0a342db84e50b72263c210854707420fcc1b0c6350d7a0f220bcc4b91a4210546958179154a200450d8bb105a72fb443e827482f312e4690887d17c100c601884b91a42105469582d50be6013417c82f305d60d844b88c17051a06544c78421084a172c1fa8b6102f21a7c367834f0b2624c463183810d7e006431c41798d1e18ac0bc82d28793122427243618972348420a8d2b05f20bec17982eb1066191434383c9079e108420f828d04720d840e043cf8d1e18dc1fa8c8b05a50f2617d82f90c8a1a1c31e82eb154a074c1468239108d00c625c804d0512348416a85f305f20bec175873f1066014c35786d707920a4c0df80b300622a944008bd51436172c5b0859307020f3a018c4b91a42014c36b84151a5600c43158863083e172c5b081650a9a164a431c4b91a420d861b087fd90fa13aa1e4c04d05f20bec25c8d210e7e105469582d5051a108421283f507922a9239fc4b912da34b21e4c04d05f20bec17583c9038625b43228b34879f21f424484e685ab013425c82d5073b06741b982898b9e0a24210437385260dcc6bb4339809a12e419c42d5809a0bcc17582dd09720b5419cc94f051a296a16ac71d0ede1cb43e287d704aa1cfc3a740dd807e113c06e404d897210544268d2b10c6256c30c898b016a02cc2e585eb0bd20a3c20f82130a320f3c272804d0c8a014c40088910c7a19e41ce8369079200d400181a4809b12e44ad85eb109a105469586190bd2218c05a898b051e084c2e5841f0a320f3c27284eb016632fc5af804d182e04d41b4839d0d6218d435586970d7a122420083390c62057448d82d480e701cc272404d809a12e420a8d2b12b618644b685cb0bd617a420f83cf069e139434f86a10d6e1b441d085b90b2500be25c86e50ea62e7c3fe895b10c618644c585eb0bd202d4059828f042606541e483cf09ca0da41ce889111061aa400c802e8ffb1b943a98b5f09720bac17d82f912ee10842e785cb07ea0fcc1498b61032a0f243fe83d312da0da40e180190c621a440bd82d08ffb1d4c1e486e50c8a18b4343897f07a230a43fe8bec92ff08e4598497785d60be417d86e50ea62e7c5af84b901660a24146897110fa192c32280530c6e2f8413a86930d0e1b5c4488b610b2615345a980310c62059464582d092e312e46ae896d897235424b5c44b081d259e1168b588cf70acc047437785ba00a450c8615051e01a42a382131539083631a86c683bb168c15e407b859a19ea03bc07b00ee0dda0b1c87112ce159c1c286ab11061a0c4b58163032a0774106828e92d718c40ba826b032a05924b3c871162a143c5b1895d867a220a184c2a50072284c4f680af03222e2418481cc929300a41924947995e003a0e3c263038e2a3c149494387c224f60a4845509ed24e62498c70926f2cb420548218a760f841be481398aa1442017c231005e070a27cc227157d10ee25983c709f1003621d800c86031324390413d827a0c04192400d87c21274409800d10420e2a0c7c29b031d24ce53a85109253122c2308a40924b22ac5fa8b8c8af70c1c056821902ae0ca20ebc29906420c8c0a1821880f30a6c0a380a103ae0c8c03c80ac8953180c3008ca70af60e4425449238496270a490c14302ae05640568320922b05c4655490b85ba0c04014861507ce15fc47649038916180a476c05f0b8923960a18157004d0dee1f0837a815323b405446698cd22102421c14f064902a635d80a905ba1e641278320815302a444e877a815329bc05487cf120614e43bd87b5053a1aec4728ad9108502a63da829d0dbe1b54141890b00aa0504054490b8a2e1ce2481c9db0f69239647288ed85521ce2472c799049e1eec39c47eb8a761faa46fc49d0c3d1f465d287d10f312366052829b01ad135e23984d6919b055c12c8324918b029449548b18892235237dc26313761b221dcc3b90df522ae1dc892290170ee440548a187722b42114c3b90451149e1dc85268c530ee431443bb87720eea441c3b911050f261dc83c891230ee45e6488b8772360a443c3b9115521f61dc89ac90f30ee460f486f877221f2428c3b918c121161dc8ab08c5b0ee4316469b87721a6a41dc3b9165d20d61dc8aaa90670ee458c483187722312417c3b915f912161dc8484870b0ee41c24635877218d235bc3b90d6d1ac61dc86b08c9f0ee4327464b8772192a323c3b90c8d014e1dc80528c8b0ee432246ab87721aaa31bc3b90c6d20b61dc899a90530ee441843db91f224645af819512d909761ed84f680c3018412e405b80b60284397405b81421ca438581871052016c3a2482981421c2c11d8b36904b095419048218286009a409c3e302ae0e2a041c4fd010613e221ec43d0bb11ee660e87b8902311242ec47eb87c217221dcc3b9068d1f9622587e482db05b420447e588ae103a3dcc6030ef3329c24583928ebf115c301400186260002293c10f0fc9081618982048a0702b429341a78606069a121c05704850ef629d83bc8a030acc47244db88ae292222dc4db08b5118626d84608953136c25444a789b6129a22fc4db08bd135e26d84d689ab136c26a438b8a020e2a27dc4fb071513fe27f838a89fb) (ReplayFast.packedGroup 6 0xca4082812700a9095e017814f082a174c36f829b08ba13f427b84b307ce140c451872882db10541aa813d005e053c2e98239048a1b7c0b682af08ba0a0427b81f787ce00a20b6c6df0bc2053c20a8609054a07dc27e84f709660f9c30985030afe228c421879900aa16f469e816d13e507de36f814f019607dc082805707ce03ac26c84fe848b1f3c3d480010f1907de0a786df0052032c42181f7020908e62f08269059a22643da41c382e60f8427b413d8c1200bc2e98415027a09140e984970472070c3018c528387074c017814f0ba6182420a813d0386091411c8497123e1cac16687448473251c24b814f109e302c11c42458a42233211cc4971919074e2e98609082a00bc09e814f0e5a070e24b844b01460a2c27e413d83861b7c24b814f027a01540738105014e028c157413d8dbe125c0a7813d064a00a41f384ff09ee136422580eb055e029c08241c3892e053c12a8281027a00a41f384ff09b203ac560800e8097012c39241bb85761ac2025c1bb0ea2012c3a681c30e461d2a0e1c0a5046d06ee025874d05362e9a0d4c749013f24d436e404d88aa12ba025c02f00961d2402687670f2e2a440aa874b048e290c16e8309005101360258749005e01343b1809f023f05541528c90813f1d4411b87d30e950136017804d0eb6136c2258936809b012c3a4802f07da013c3a8815504a6349c3a7404b809a27b40ca8a6f013e1d9c025860307da1b943a9802f08ea126424589d9080630cc04d8545066e0cf4405404d813e1d9c026802f05ba0bac3a88155064a089465087630c0600bc24c848b183a30ca04fca45009700bc025875a809b098c026819d06e626ea026c1b104c61b943a9802f1442012c3ad83ed0e060a243b38c2b011a013438388f6811b0654306828e809b202c19b89d1124e274a025c9fb012e012c0aa81b11442098c372875307f2112c0e381950ebe1d9c2f08a910e96013400b808c809b17846118cab0ab21d8c48588a280971d443cb87e5046d00be25c804d05d60bec17c803103a6098c66689b90766012c212848108f2027c09884eb04ae1c240a38763023e2884017411f83a6012c02682f30766027c38481470e9e12e41318031199a317417582fb05f226e4212848108f21d2c15e81e1026213ac12b8763048a15fc16e841f0351027e0e98031009a0bac67a84b9009a0bac17d82f903a6098c4dc83b3009610940188ccd08f217ec23a82f305ba1a3c1a185ab07e600bc43481d3123612e413a826305aa0fe402682eb05f60be44dc873f106619143298687013e08e400881c2805f074c25c804b18ba15fc13189b900623334026802f0e920e743aa811f182e25b426683a103750fce02682dd03a60ecc3478a21009a0b741d9868f07e6074c02682f312a10fce22689eb03a50d0e1928225106a0ce63b187a101e21f5a13ac3f501661082025c04b0062013417587f30766051c3b3425789720f54169889116c1012e018825700961d9a12bc031009a0bac3f983390765012e16a83b3014612e402682eb05f60be40e982631372109423a810905e600c43ed83f9199a0b7413a8069182e012c40b83d31351012e1a18257009509d625c82eb05f60be4212883300a621f435786d704ea1224448838307e62d844008be10b250b561d981d304c626e4018804d05f20bec17584b905aa1fcc420898f0ece0a340a3845f06ba0fb461584b917aa333416e847d08ee12c441886b310b6116c4b887868d67230c3c3868f854a0c8a258c60d069e2d8434f85e90d6d117e1d98031009a0bac16a87f30ece051c19cc2dd0672047c42d878708b70a9435f42d5809a0bcc16a83c99a061d6a1d9c04d05e60eda1cec2f905f60bac25c845b10fa286c13a83c8851317842e841d38972074c02686bd05d600c416e8bd5131e0a24057828d0fe61d9c3a283ad028e0f2c050829b187a05c4069822509621e1a0e9c6bd03a60ecc4aa88bd0eb507de073805483a712e402682eb05f600c435e81f708be0be420a8d2b1a42317414481d314360a341e7839d090225c41e4441b903e1ce2144c4b918ba013414485e10d7a07dc17982eb0d1e106c2e8468f852614641a7868f0d3d117e3f987671082278c14d874488b712e414482f905f62a9428c837283ef07dc22d8911005d116e0fb89e306b610542e9845b03ee1c2401884b908be21044c78745015e051c5c8445f8972348402682f30d6611fc68141f78e1200c402682f909720a6c14c802f03ee1ce469e874508fe0d72017c02f0e9107de2e9835b082a1c2414d845f03ed1c26026803105d61b3e38487508d7f095418f43cb85360f2a35ec04d0e9a0bcc40d87a88d1f1a3c16846b3809a0be417d82eb09721096273807310f9090612082bc883f12e4026828906e60a3428c8424879312e43228bed0d660f643fe439d90e20e9403985610ace251216ac5e1009a12e41f681798512174208fc04d09720e72018c04d05e60bac16e84b9006205e416a83c90ee21dbc3c1811f0eda107c48d80970e9226440a38cc3183a2b5a08fc7710c06235c16089551362047c36a43c9809a0bac0bc8cfd0972013416e82eb05e600c40bc82d5054a0f242ce873486bb01cc1f6840306ba200216ac72f0e4e1d0412a8a01064905e616a804d05f20bec17584b902f225b403983d5179d107e48389ea879f))) (q (q (ReplayFast.packedGroup 6 0xa140ce800d009a1e2c04c879101361bb40fb876b00c218241668285032a18c43688199012e1ca43a582cf0f1e051c05c810501be0a341c08483169215942cb85cb104616ca146c7910dda18c434c82cd0f1a0b3c3c783030c12098c0f582bb14260bf408d898f05190aee3c886ed0c6207ac3158659156a046405a828d8ad21e6c441855d10ee237a142c9ed140e06f408b882c83ef0184026878b001a1d2c3948097059a1e342f987b319f6051c18182a501721c120f5c5e30bca1aaa0e4c3f1037f07ac1dd41ab802200540df408584da0722026c04d001a025c141829b0e510136026876b001a1e4437680850802120c2878b630bea063c1dd4085809a1dac3c787910dda0b2c042886d08060fc45b18162810b003413980970f221bb459f805187fe005c2fb818f0ba202741358626809b0034394829f0362025c142400d801a1f2c3a58729010a06ac0fb8309053201443d080a1009a209c5fd425b8b6a0aec2d941f78f16003461685f904c62232042c1ab0be61ca4042878e80a30fe412d87a703ee01443c741f784b61e9c0d5800d061209542f983a508ea0c9419482dd0532286462984b30f1a07dc27f425b84b61e6c0068729185a11d4484874b1286209a12dc00d093a1ca421f8c2d08ea13f40a4874a84530b343d980670f1906ae0068c2d08fe1d2c394847503561e844a18c6883571ca4006876b185a1d2c23f848308ea0e3c2f987910dda05244fc8cd117f6299458a879307f61e2c22a80a103561aac441837304521e34165878f0536041406b80df015e0252114c791070a1b5c35586a10e961e2c05087930b561bb408280df01ce025405780b10166035c06a8229069a0a6c65285b5137a1e3c101882b0b2d06ae050876b0b5617cc2a285e3159217440b88269021204141d6878d01ce03ac3c7825b163631fc41585b5008e1e9c2bf858111de009c06c81ab03d2088a006c5610abe00320c7c26d0ded00363d0872907f21e44376800d0bc20e3c18882370f1e063c3b58b63051a055416a8793104e280c1f883ba85ab1aac350835b07c211541c584f7096611d467589d9069a26f2146cb63071e17843c886ed08fe27fc00d83f107b6058a0c7c00d07f201841c78791062208dc3c786ed0d560dcc32d87a10e52156447a818f0fd60ef416a89ff03220fc447f418f801a0fe411b878f0e520a9447a882719320554194400d801a11fc3d387a10f221bb41c78311193227fc4ec86ab066e0d042e783f10f36196c3c9863111fe06440ca81a10ed60e5c333400d801a17d44fe400d8dda1e443d3838f06221aac1b986350d8e0e1436b86b10f421ca4006878d064e1e2c0c7878f0e960e84057828d051e0e6c06c806907ca1dac5b18199032a220c058864e87cb028414f8d468737237c1cd428d85ba0b9c14685a10b2a14721d0c7a705220b7417488df098a263c3cd43738b9e09ac1368959080d063e0aa818e864f27ec167876b0f1e23d41528155064d003639487910dda00343c9882706e6280c289878b07e21f32006c2690f420b2c3c7800d073717441f6879a86e7209c28982cb02e21e3c1d6874a8687184c30a82fb09850c462418af88613053c3a5414386460c840a1805485db0e7c1cd8368857701d4437419b8b22066c1768c4f1a861862145c799042f1e2c0b5c16b1159077625b85eb1a9e324c039801b10f903e61d0879880f30f4445a897a80c31ca43d1807905461e2c1b9879906861dac1f280610f4e180c65386010ab21d2c2498c7f0aa218744f582dd0df6209c28a407980f20f9420587a30e520d0c3b585d908b21e4c07c87a107a22c6c539860081f31ca43d189c90f36176422c83430ed60a2c35d40798f461ca41a1876b055201e415d86ba80f30dcc3cc87290f460f9415480610f4e175c497840b06861dac413852f03ba12a438883230f160c0c03c406188161e8c1f283730e520d0c060878f13961e6c154876b00c212a435d88e70515018615486090ed6051c1918329044a085c3018601092615ac2d58061062203e43c5871117fa0c2220fcb6f1a79102e1f283f58c0612543a543f3889224b21f2c7a507ca0dcc3cc87290f462dd43c9845907e6141437185dd0f160aa43d943f38f461ca41f287a506e61e645ba879308b20fcc15482a319f61e3a1f9c7a506861dac3d188d50f162ff416682251636145c3ec43e58f461ca41f28459088a1e6c65487a106861dac145872906861e8c29f87a701821e3c15486ba87cb1e8c394892d0f1e235467d437386e61e941d0c8c10e950e76247840a86e71ca43d1837313ce1e3a1b9c5f30e520dcc3d1437b81461d2a1b9c6ff19f50d0e3d182ab0b36252c3c989e50f320aac44789c90bb21e843cd8bb508910c2636482a9112a209c3cc42bb9392239c3cd828b973e1e4a121c3e504850a26166885e850314ec01f845506f5095e16487b7188a1d72122c2cf0eaa1e4c40b84a3123d036e01f845501b508e62258497170105e61fc823682a7054c1f1838a82db1254301413d827a00bc0a7816d07c213fc2598239044e0fb42f081790c2d08e6017814f02da0f8427f84b3127a178409e85d30472091436f82af1abe0a020b6c13d005e053c0b6880d0e660a243d780010f2505b609e802f029e0c4c0b6828904ae0acc0478729079e298212bc2570e590a2614d80a10646) (ReplayFast.packedGroup 6 0x193c5e586b087fb1bac00641d78af6075a1fac5530ef10256059809487d7003430086030ade1de21efc3df00190fa624e862287cb0cf451889c087b7082c148418983120032142c3bd0e8a0a1411b43d3923e00321dec2cb076d03c605c887701e21564079802c85db0d44454869f00660bb435b43bb897a0bec3428115061e047205dc435017502a6054883c8767113400643a190ba030440741af901a11fc40b416782ce06ba1cdc19d13e21cea193c34913790c2614e83ea85431154395420d871e08345784223886632e20afcc9300e6191a07dc5d306221f0c06087ab02be1ef407d82230d7503ee39583110f8603ec2e980c10f560c9c4e582a108a234fc3db415f81f60e84184815f088e0e6a1d0c3a10ba60c443e180c10f561cac15480fb112a0e6a1d0c5d306221f0c06087ab0e5603ec1e887c1139628743db439b96ea1ed207dc0fb0e550dde5b181c886231cac07d83770f7a0a841cd84510f6e0c443da40fb8f5e116407d431196ea0c421bbc3770e550e6e222872a849f093c006437b920e00321bbc5d306ee1db4471888e86ef06c4150845908a2111465487af0f6a1edc29f83738696107a193c44905410c461f68337062211d420143118c061f02184c7c10c061f0424a874c82bf0a8439541418bc217f42d9861308ea10ea096c15f0301015e02b8141025a30d2150c0fb06b60c443e083090f8617542ec82a905421eac2dd852f198a1ef407d832706bb22d4516432786ae329c301848b15710c262e980c106110c462bc8309925a1eaa07dc0fb0f5e174c18487ab01821f0c19387c106ba1db418883658afe21aa188c61b001a18043018ca70ade0c421aec53d0542176a193c5d306121eac16589b50fb10c462378ab886131764111c2a90e5503ee58785d480cb019407d8765054e244207dc0650eca0a9c2d583090ece1c0418883270ed217641ae80fb119e18043018ca7095215bc31d8c3281f71d9415387010bb20d741e885ab0eba2ecc3ad86010c0635841c480fb0aa2088a1aec4490e490c9e2f68326868700346b0875a864f1c042c382a7001a283c16e861486230a9c4ba875486130b343a64247866e0cf443c406580ca027c280406580ca1da4392812b854a00341238a0f0f3a0ca2032c06500961d7417986090b560acc2aa8ab3096604ac39241a986520586123800c82570a940aa843f09fa0c8c1c584990a420fa4095842e80cb0bcc02585ed04d206c40d4874d00ca24644f6855515be0bd403184b70b06241415c816111e22dc217ec6a111410b5625b8ba8857731941e9846509d50a3609981350c8d02460488422851711dc201428591821c92129c40307e20fbc4414211842a0842030c541072e14b438b82190b81004e3a383b30e7500360308799001a1e3c3a580130e51088e30d861d060e1352030c06104461d2a120c29b074d08a6360824104a5088e3018493094a154c63f412988e604a426a40f98b5623d429d85c0801b03e43d2800d0f321d2c0b58cfa842f0b9c38641f797ea200207cc601177603e20f2ca990c562d1c0f2891a83a71a141748290822f098c50389ed022e191c31b867f0c561f3407b4139826a19ba07cc7a101f20fe411b87a703a61e3430186010ad611c423782c502721c820e9c2b31a2a1d2c0e983f503ee0b7c13486ed0f320a44147820712a6082e64286850c6e195432d8bc70806101400b8089059202720fbc2cb0f4a0b7c159831b19f225043a5821705be09a437687990e52255c3b582370f4e05b4099813505de0a443fb88870c6e1b6432d81e903ee1e84301872108ea25820fbc5b9195a16da0f4cbc709c613841ae8405011202da0e9c3f9056625041454061801a1e92009c0130146103c24884a10839004e0a3844f089610e43c980130946124425087a518fe07a40fb80610f3600bc3d382cd0f1a074c181870e83ef10e42278793002612442508c7f03d2278c3c541e9854a074e3cd876b173e0d5a0dcc7ff01a5054609484d6809b21c42fe85670d61011e14c887a8027004c3d086030f4a0dec023844b181a1032023c04d0f36004c3d086030f4a0dec5fd8335067615841e885b3145a082c376851102e2011c0dc8be11aa2054418c80b510f906e63c886ed082e06e4119823100e21e3c3b584ed141a17e424f878a837312ec5fa86470bc630520a8c6ed17c210846a885cf0a4e0a42023c3d10b66082c1b3806f037200d431e8645016a3492009c5ab10ae01343cd8013008e1e92009c78b014a1e94026879b0f221bb40a88c3b13e20d2c0d181a10a36104c19885130a1e0d944c689930ace004c4924151814a25aa023c06104e6011c62987b30e96074c3d3413d82a20964043404d88720dec207400d8a12003402687a70bc22702006c00d0f4e01360fb87a1009a1e2c023c74b0be608a2006c791001a01343c5809901361bb431881eb0c56196436281f70f4201843a5872904c6025c2f9828d059a17f43d98cfb0f1a051c05c8105021204f407580e711fe0a140c88055028e1e4437685450706151c63f8343008e0ddc34788ef004e1dac0f4819d0a66088a146c1eb04c60ff20fbc04d0f16003413181f70f4e17841fe800d009a1e2c04c86ed01361e4428481f70f4e17845a482630bfa1574142c663110507de026878b001a09e4376804d0f1607dc3b582cd0c12)) (q (ReplayFast.packedGroup 6 0x674042405b8612102c02d8a6d0e49102e19a800e87ff0a1c0b889a687d31d7c3f941e383c6003a1e5c997068d02361658750801b0234006407780ee00320f9c1f3001903c6078800c86130c2400643bb924200321d8c8ed00190eb6491800c87431bcc00640ed81da00321ccc77f0019060e0c1800c81e703cc0064001800200320e2c1c500190e56373800c871314ac0064383890e00320dbc1b7001908ee11d800c8703283c006436792de00320acc15900190d861d8800c805b00b4006405f80be00321acca1700190cd6495800c808b011400641df83be00320fac1f5001907c60f8800c84a30944006423d847a00320f3c1e700190cb62b7800c83c7078c006430f912e00320fec1fd00190126024800c83f707ec00642018402003217dc56d00190be62ba800c830f061c006424984920032125c24b00190936126800c85e30bb4582885885db0884142c285047e1fba16ccccf10250b4e1498c5719310a4e23f8a1f19310a165d1885a84bf21944454221873200c43c1883d16c601ac110423f8e820a6c54542218fae17cc13980310f06200c38c822105ba1c72110c9bb04d609b4318869105b1073642d86e90ec505b620c800c825710e41d440c9844210a2018c7630e8200c414f82a5056900c611f8859050a02843de80a3107a1d5c3f7814704c605b4102885b012e04ac42e8031109209ec0b8825f05ba27b40c88293039a00e4064802914561f5a149c75711e9097e14280a10f7a1d5c12f87ee82db0a1405087bd047e21643ab87ef028e028c41e816d040a216a142c293050a1fba102c2050019097e12f800c856b1fbc3ab87bc85271d5c3de8c3f04fd08fe11f85d307421d0437e88950b36252c4e4883d102a0dcc424423f847e0e543de423f8ec608fc374885a847f174c1df86fd047d0a1647a8c1a83c307840064215842608544f6428382361f7205dc2631372067405d89fa846b0f542db807109d103861f784b70bd6184c2c5862f0036057c563828b00e618dc3308017011618c457d80e082b717a4356408d814a1c8a035c28300d501de46288a480d7067447c806b0ed1016614d805880d7067447c828510c209a44dd823505da0b4c16282f105ba26e414982ef0fee21ac04685ff00d61f0c42e858100ee1fb416a82b480ef1b6c0ad807713f50a1613489bb046a0bb40ce82dd11f20a12176c19d11f20a0c3a3406b90fa01ac03881c085a70cb428f42c580fe067447c828310c2214c301428384d22c72090c2dd157a21aa03fc19d0fee04841418269052602bc0d882cd058a1f9c3a8814900fd0b1608e8155089601fc46c874c80ff112c24b80a309ee103406a836d00fe010a141c19d11f221ac1418746852b228c006428384d226ec16e87f70afe003414a872e824309a44dd82dd033a23e43fb886b0afe06c42e98121059a00343a3829505621d443d5805b05050a5631184cb02b2210c392412184d226ec16e87f710d615fc14a82c505a60554090800c85a721ac13487f713760b742f382d305290b561f78bc70cbe1ac2169c57f07d222643f442c596b6055431184cb18a20564192429584d226ec16e819d11f208d4142c769011a0b343e1423585be258a090c29b024107ce3008603091615da0f7c15503db0a6c0b7ca610019047611387b4817705ec0d583b8811b0eb41e5817115d901de0d58085135d01b632786b480271ae4301806d0e5a123c39c846f0722180405d85590e86004c20e87470e4213cc30d85a3071202b412689f90e66141c1ac852503de143c255833100ed01b62388391119223ac16282ff02de1d1c0f680bb120e1d043a1808d00d9004e30086030176004c3a081158ae60032009c743091e0fac2d5863b0e8e004c04682ad125102ee3008559043a3042046c35b050a1cbc0f9860907d616ac04680130e4e14a420e872d050a1cbc304811506a6182416e82ff06ae169c2048191052a0a3c0578d6a811b0a14397860907d61b843988013083a1cb405d8739011a045616088b902a21a72046c6cd05ba00a4034808d0ac61f543f683bb10f902363c486cd133a12f408a830f0c2e18644c5811d0b9617a404680b116c6220a0f9c99707d600c4189873100df161c5ed886705aa0d3435286a10d1622842d985b507aa08d2036c3eb06261cc439983d100da265c2c38beb05aa16dc43385590ab6158c35b8689046a01c4636406d87d61ccc2e983d10b5600c418986e10e6201b40d886cd0a8601bc25e830f09d501be1e8806f03e60e042ad88b283e70f441ff83d1194608c417685b880df0dfc1c182d5081615fc65188c306920644204406d87d60f4401883130be61b84398806f05f60be4036837f070612dc20584e51aa22f3a036c3d100da160c30881f30ce60b4a037c3eb07a200c42f987310f1201bc2f4806d0c1607cc1b1850f05fb0bf41a841f3866a0cdc1b0406d8b6616dc45086a10c820d441b18367067601b401a406f87d61e241e880310e62185c30a84bd0b06162c0f9836306d20d4445482fd00dd07ce1f586170f121c9c3988335066e1adc33b88bb0e56098c4f681f30c9110760068d61001a0bcc2f683eb0c12004c2e986e10e62241c3a08aa70aaa0bd456f86150f1212cc2c18a83083a2a1c34e441d8e721ccc23083371552109a20bc2850e5d102e3258a9d0cd604dc5f043ff9152) (ReplayFast.packedGroup 6 0x1d9c0d685610ec615640c38ba700561d4416582b10e9e092c0b6800e835b14440b881ad0e49075e2ac81fa8383061c01b875b068e02940d68b8502e21d24289835f06622e643aa41ad830e00dc5bc875a830f1d443a682cf0ece05a601b834282cb025c200891504fd058e03d879682231a1431640b584562f7438d407f8be22574289405195ba065415b8164806f0d1c03f8725006e05a401b80510ece1c943d8874d06f61d8c08880690c0215644fc80b50a210446088807f0ea201443b3837b0ec6013c3b480d90c3d044603f875100a21d9c1bd8763009e1da406c8873004e078415f40b580fe1d4443382630e061d4c372827902ee044419e850d048e1744202846702c6061c50981ad016a02c431588830d3e31e20d6c7530dca18dc5b488290d4231e20c3c31505d216241eb416390ce14744f6858105d220c2088c50f080e158c43c403780fe1d443a480510ece1d4c3728111006e08bc3bb4037833a2c440e089bb14aa196431f826d180e0c6c4ca810d006e2e7c05b411190d615fc03f875105ba0bac30e8768811b12d4584405180fe1d44167805100fe1c943a986e50e9a044423f808d10ee172c2f28c2d0806005c16c829f06121d22088c72502221d341998163053e1d240ce886b00a21d4c37289f90a1e031458a875506620cf40c385e50bc617e44fe80851105061e392845500a21d4c37285fd031e11d423d88830b021d8c1f084f7019a0dd20b1c05112661d32088c07f0ea21c9421f874d02c604443d8874882c712cc24e8b730ed10446435857f10720b7417586250ed1014603f87510e4a0b3c3a687b10e9202343a986e50bf617dc5b1818f02c606fc028838e80ff06b40eb807e817f0b4434b86b080ff1c9408880bf0ece01fc2f0887702aa05bc3b18587154e0b745a6831e822302fc3b381110ac21d8a088c1ad0e9a04442ac81ad0e9a093c36e818703f6077c15e816e80ff1c94114876900fe02fc3b3847f035a1d341cc82850ac20b62114c1ad03af1d340e5c29b0e4901fe0d6874d017e1d9c015876503ae0a643a4807f10d61d3c2bf81ca83af06b43a6822903ae1d22114c02b0eca0b143a783bb072906b6392822902c206b4360874e84531d2405f87670e4a01ec5f98762835b02fc1668766817f1ddc05f874900ca1d24095c74f04521c9205fc7530dca0674435858116c602fc0ba86010c0615645dc832d08ea27e42878c3316820cf42318883010a101205fc86b0b5a1442015c02b0bb202fc3aa84590e4902fe02b802b0bae04ac05f835b0a5d02fe05f81ad0ece00ac2eb85050eaa09643ad833702561c443a4425984b206b605f85f30f2e1c940d6802b8e4a0aa43a880570ec604ac3a4822f055a0be401586c906ba1d52015c725054603ec09580570ec61d24154802b0ea10be639282a905461e5c07d42ad8e4a0aa415180fb07d61e5a12cc79f0ecd04ae09582ab0e4904ae2cd812b112a1c92095c12b0e4a1d6c12c890f0ea9096602b876307a227245d9875c82572044392407b9522163c02b87651522096416e830300f6178402580010eba04ac3ad425995220af417f83fc81e7093c16682590002051c079872d05f60be45bb838884b3015c1da40f3828e03cc39641ad87422a42011c0231379048603d87c280fb0ac41d3406783c207ea02bc0670ba616ac02b880f01821da42d58057101e019c2e980c10bfe06b202bc12100ae096403e405780ae1c9214ec37b0ecd096614e80fb0ba60ecc1df41ff933e1e1a03ec5ab00fa203c35d805b01f6093c19082dd14de07fc447874883ff16ac03e880f0242174c0ff42458052055c36a41ff8dbe075612287d88243015c212407d94a2019c2e980c106f6218202bc5cd1276019c2e985ab00ae075415481ff00fa1f64122881702422184179883717261aea122c2cd017d01f60ea82a900fa145c12c802883ff07544f385ab03aa02a415486bb00ce016c07d826312be2a8440c8965074215c20eac37b0b56203c03381ad8ba603043ac80bf80b603ea02bc057116203ec2d5880f00ce174c060837b0eb1015e22482a902aa1774194815500aa16f402b838a80fb0c8c39b851680cf0dec0ea85ab00ce203c03e81ad024101f603e841506aa07fc05f85ab00ce203c0d68373102d07fe0ea86bb03fe0aac2d24121909611141c340bf83aa0d9437f831100fa16ac033880f048a0d941cd81d50dfe0c4405f84510a6a048453740bf80fa07542288535055a22544f2877d017e23421cdc36503aa114429a89f103aa279437f85ab00ce203c1cd885707890e6e0ea8451033a14d21b2c067023b1f4408e41d58b56019c407837b0e8a06b616781ac815b0fdc355407d86f616ac033893b00b60c4449f880e80cf01f4056889f0a6e175c4bc8066815b02b41b28396815b1874056830700aa075429b885483ab187403e8733060e015420f407d80fa06b602d831080fb01f4214835b06aa06c436581d5033a098c0bd89bb037a0b740d641d586b601f41aa842903621b2c154839a80fb108c12a82a70a721aec43a84d302ce01f45ec416782ce0752214c89d0e4e093c20f44239396108a033c29d0622174c03384248847174c02d83110846019e3928067077d10963a287e30e49108e188843706f61102210c1710401107e15487ba883300c43c14335866a325446e430982c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2042029c7b904421ef201ac03312cd00861078a80803f132402c40178e86015c3a040098aae00ac164827302561f640048c210c05002619688b7000612543024005803e00845034003800a091c00b8003001200d4273813304c626e413c8317080a27b45098bc702ba079432c4035802e000c00380050012091c189847508ee11f41e9829d04c605dc0bd817f137200d409a850d07f6266401b816d04ea01844f68a130162193c02988310d4a19e42a5879480c30c5417485b50a9620c2004cc87048d00161238017000e0014001802b0592098c48d89b9012e01845a287c708ea00243984061848e026404d826300c2139c03984e503a60c5c4f68a1300ca079432c828d016e068c6ac827c80cb067c0d086370cb607a2030c247062611d420083d3026a0a72003c42b0af9000e00b802b08560b244d08247002e0014164802b0626000c1bd829d04c626e4003873115de2d143e3809708ea00260f0835901b1001e12380050c12098c14181350e06001c004813913321004286891a8013098c31b86470c9618c433081e50d8e0fc404c8477098e039404a4007842a02d2002c17900b1000e133824706260dec14e800302ba09ec141819f04ce00240028135159203f4527833d02721744234883080070c4c1bd829d059212cc4f6831505ce27b416e86250afe001c0018009000a05dc2db8ac907aa045a027c2df051d005e215824706261f044da87a9002e027416f8269051e0a4402782070e36085c5ee404f82321bc43d6820b08ee11f426f831b0466192c418865d178e17ba00bc42b0f8226d43d48247009e0b7c134828f052206c437887ad06260194030829d002e08ac105808b06321bc439582df04d21eb4148822b0416354457b84eb17c216c43d7850f06620fec1bc85ef03ee095a045c2df04d20a3c0d0831909d616c4288850f018a060420083fb0cea20ec2e8406185be04541e9806108ea068c105401785be0c6c13482910de21eb457b80170113221c17f820a802f0b7c18d82e304d20a3c14886f10f5a085c0cf85b70b6a138c2ad82d5080a100c00b80890a1a01fc2e8404f936a1ea4123842b0f820c4c027837b053a33143e0876d01c6139c18b84e507a201cc57b86f10f5a022c2da82e50b0a084c17088470d56064c31f42e584162972045c4e507a201cc2738af705c61bc43d6855b01160a3441881938ca60be2045c6f10f5a022c17088a081170fbc2f88ac705f2100c23680170cae14340458633032606f2170c6410332211a071c76d08ea0b7c58084e31605013e21587c10eda0c4c259804f09be137411b805906f60a7466289131601013e21587c1009e0dec662404f936a1ea43b6824708561f04189804f013b0dec14e404f85c61bc43d6804f02720b8416e8b0109c216dc2dc854701c60b9432588310d8e195c2f88ac70602005c138809c85cb151c3d68b6b05ca1b1c286830193a6359420142e58c6a0fbc286840281c704e402782e5073e1b0c36384030cc2192c2e785cb01c62772170c04f00b20b8418442e382660b8c18d42e189660b841808b0086131bc413482df07b50c06270888085ff138c42285b70a8e16e217cc3ef0be22b1c201846d002e022c04e42e588fa0dfc1178af7079a131c2dc839f13a50b160f0805881b3009c06c88ae83c307844a64247848e00aa089c1131209091e68183130566091a15fc49d00b103c618985e101e10af6035834681c311dc07040f181e200aa15dc2e502c72adc0154109821200aa079c5f301e6058a15bc29b11950ab616683388547124c015429d85da0ad2149c7b9102d0a16248802a84db015c2e485c50a4614ca12dc15514bd096619e8341105d091e27c87e6848b03ec3df41a585da1ef43ab824482db0d0419b816d034909163de885b017220f211dc413050e0cc448a423980ae1062050c0a1005508a6180805884230e14341420991a618020c1c2a90741003e0c1800e8293052401541df93de00aa0e5c8fb132e14120e4c2110236096a0e0ca9707661e5a0dcc331035b11d420680a3814600aa02cc0590f01069e11d802a807300e40dc41a582ee098c3e686390c5618dc352867705d2074c43289ed108a0d3459e81a4826b098c38188930a2605dc31c850f0ab6158c4228252806b0cdc51189d7112605dc3e6862b0c7e00d409a82bb114226620b6c50d006d05ae24b802a824308e4015405980b204820b4c171115a00aa0a8c47f0526100c0be81c8814f029c015405982a201643fa414f829e00aa02cc0590e8d0546015815110c20b2c68241518c06154c49c412b876600aa04fc16b005501ee5f1839c80cb1f0c2aa87a880970c4c15288d70ed900ae0d68169009600ac3b18a21134e1d9a025c02b0ec605b4032812a806f08542da8207041227b2015c02b0e92027c3a6829d0be60542015c1a70ed20a742f0802b0eca05b401b875b00961d740e0807b05ba1c9421c829b07521d320e0c29d0be62e9c3a6815182c61c9203dc347006e1d6c0158765034e1da4025875d137a0d2403d81c1117210c42168151086507060e082c10e9d01ee14e816d053601ec3a641c183820a7204fc09f02d9070616681ad8e9a05b40e58ba6834f06b43a681a7038106b613981ac83831d3c166829c835b05b43a683990e49069e0d3816c828709140a1418789c60da20b6c1c102d2) (ReplayFast.packedGroup 6 0x85a01ec0a701b1007e1f58217003e08ec01e811c8477007c10b81d183a205363d8842a807b04fc004872b0d4600f401882cb04961cb40d1814d008a090c1008a4d0e6500f609f8561059627e4396873303460534124803c842f085c03c423391ae2f92114c3371525085e00f816d03621a8c39781758142235c13f416d818e1eaa0b1c77100b6002407d415f865a2b5a09fc3eb0e89007e00f813f07d60ef43a2413f803e1cba072c0a704750186053840f043605cc277813f029a0eac136401f80c2007c1f587c101420b8a030c01f001201e202fc0610fe1007e00f811d08960824123833100be2fec15a405f889608240b5814904a5007e10b814900be039422a801f1466058a00fc3e1071613dc0f0801f041e0a2c1c9815f0761058e22981630a21039602f82e9042e174c2f9877501ca27e42ac834d04ed039619b83f917f60a7202fc21705d205241a180e508aa0f8427b838b0516078402f83b102da3294119802681cb0d2c0be81750452143415d82d50ace157c67f85fb01c908a62e982bb0596304c11481a30a460f9c12885c6869714442ac834a869b08a40d1852307ce09442e4434b8ba60aec1a58a2311350d2e11481a30a4616fa114c15306ae068c11483df07250d0e17483f9053a0d0c1a5416382e2058a1a5c42b042d0d0e05083fe83470b140d1802684fb052417342178ee2052406387ab0436047410b87ef04fa11541f084f707160a2c0f082bb076109f63f089f90fc20cdc3b887df0df20ddc20185f50a2605f40c781be81ab13f406a82bf14a5085e0a487ab043604745ba8216843f04240cec2c50346067210bc5610f56028458a8cd10fbe1be40a480bf08ea11ec24185f902120414022821710d6063c2c08882842f1f8422a82170fc211543ef86f90fd2294c13e80d5096613ec1e3837106d616cc2bf81e50812049c10f8026817f143c2fe8871067a17942f380be85d30ba4045824485d32e54004806084cf099c174403985ba00e415141e397a60d1a075c14502760b14013402b808a042401580eb094e078c1b041ab828e06ac18f4341828e0aa419dc32906730c8c199c19f02b10c6604b8104862b247427d431181ce07c2173c16b0896028c173430b82d60f741f18b7e835706ac0ac430982f20c1e0fb832503c20562182c01f07250c0e0bc81e886030a8c19240558536051c1918329033e015217fc4ff0516171215dc57f0575086e053824702d6104c0b9821a85830b140d18159004e052c19242a1840e0124084425d832a220a010c02104b908f61908323047a23920abc157175509b6013805f04d9068e0d181aa83bf18043018ca7065a077a0d5c0e7058106760228026832f0b7450c84b309fa112c39540918122065c3e086f10f5a06ac3d7834b197e300430b858d0b220bfc4c68331066e1ed42258208832f02443b6895b0f720672048c95b0de21eb455387bd0f721f0460086170b1a164425984bf05fe0a843d7834b13e226340cb833b10a222ac04885d085431ee43e08c010afe0f8415087ab049e1714145814f09fd0a8611b82a102d613ec0a4872a85ff130425f8a3b0c9e159c3ea804c85f305541c541ab882a0ccc3b6895b050206765538030810b067404281ab16661a7c3528a550cbe23fa174c2a305d10b7e16f87da85d3054c0f4429f808a00a4310407780ee0a7c2be42e784360822172c44b08ae028c5e2838280ef01dc14fc79f046d038e2c3834680ef08dc03b829f0626038a123c0a7048d0b8e56682868437086c084429f846e21ec14f80a706260362170c5c10517083414542d5857e0162164c00904890b0e2bf82370e4e0aee43581528573028413f42ab829e0ca2151c19f0326009a145c3af0d4d0a0e1528147065109d6077802a84df084c4c986a884cf133442a425d8bda0ae4235861684af1fbc3dc87f2820f011408340af896602bc34e421786a6085a0f8c10703e20b0a129c25d03860d12123c16b081d0826051816b0819018602d87ab038208240308bbf023908864e3822083e715fc0f240c985ba07a2030c0610ee2016c3d5880f14ca2fcc06441178f561be41318703022d032645a87f280f307cc3f940618ba60184470872e80c3091c3f0880f04a62dd43f9859b00c2015c03c860111a60cb40c480c880f32dd403c87f284a710f4030c7e9048e1f84397880f00c22ed42cd424792961cba01ec03d07c608ce0228086845703ac07688dc8193016406481f684430a8c55d4217857e109a10ac2a30411020e27e8083027e009a081c2fb076100ae081802a820f041c0154105820a00aa09fc13f005505360a6802a841f126c015420d891a00aa09dc13b00550116022802a81ff03fc0154101820200aa0a5c14b005505160a2802a828f051c0154049809200aa103c4a1005503ae075802a81d303a401540e781ce00aa02cc61b00b107de30f805883d3187402c41e58c4601620f0c4cb00b1074e298805883470c2c02c419f860e01620c9c30500b10626268805882f30c0c02c416d8b3e01620afc59900b1054e1cb805880a309bc028413595de083208cc01b02bd045e0bd83b881cb2d1412940e380b601f206cc05b0311031624183e4809f09a402740b7865e0b5205ac3ef051502c6127833881531ee4110409d88aa054a04ac0311995022e02d82ba80cb02a408e40618556)) (q (ReplayFast.packedGroup 6 0x98c0028147010a144401380a502f602ec13d8097059a000c18985590bee2b840408325044a056412780b1037a282408588150172066400880330d3600e2040c00302f20a8c0c9831d010201141c8830e810b021437740bb804e000c12280bb00ba0efa05dc245004e02ec16683c10fb102ee122800305520f0c01340a58006029401380bb019b1cac064c2cd076d02ee0138003054a012c055c2cd14090296034807d02c21c9a013c02703be000c3a2808385362a7a034c07d028e0ce2013c0690f3e009c3a2403993da29fc509402780d21e7c3e08003014600e43c38147013e029405181470542020c19281f9164e009c0ac40a585460114084836f0101027e0bd835f017500e60a382a500721a3a046c85f13ce1d12034c003003e077c42087c10e8a201c0a380890f0e05ec511881713f602ec5b1809901fa01a442d808582a6093c1334069810a0b7415189ed142601a4088408982c20a0a042c1e903ee0c942bf84b3044a056411a8bf1021618b2040c00302f2067c151804504e901fe3c3829918b101f6190832902960a8a038cc270a3d01760bc830303ee0c8c190812300b901061898174806f028c06e403192fa059a001c1df0005009e0748104800f051409d8026800700c43a2800303a2001a018c007000605341de401d88fe0b62006c20103f601142568040800f007c00181b10e5e001c08e800d0d4608ca006c01d0f561cbc003811d152e23d4018800d040e0a1455d836705f606740fe400d8146003200ec72f000e04743f987ab0ac21cbc16687c501461be403e87e1145a00740388263006e21f4087810d052101f6051844f082100764ea84750019001e0d887f308fe001c018801d0d46235c036c1b704521f8200ec7f3000e23d402f87ab005a03ac54b400788fe158427a87ab11d20b62001c01d000e3474036801d0ee2007c3938003014225a2036c01d02c61e1202ccbb902bd01463008a390c05013e10a8602803b001c00e879f0239007600e805b00fa0074050840a803b0fe400e801f00060b2200ec72f000e0074050818a803b1cbc3d5801d023a1d8405186070ab2234c4d98331184500763d5817b14461cbc08b801d14ca1eaa00ecb630df205ec4fd8099149e025c13187df0ba215241ab8221001a1f14028807e801b03ac10f40078d9e001c00e8745001a15f200ec007013e0072024c0a5081e113c20988bd019e0a841a2401d871a1b3a003c049000e1c9c3b88787059603ac3b740078092007c367801d000e016c08e8131100e1c7c3a2806d057603ac16f87db063609a43fb804f05de08b41488191041601640d784cd08120d4c4258b6304bd01b642f874502620a7458080eb05bd007636780490262047400f847f00da174c001801d05e203145a282cb10e213b41e380810e5a1b8415882c30346054416c806904a20cdc2ac86290e66170c0468ac7010a1332040c13108fe13b41e382cb168a05140d186f502a20cc419b87c914e2033c066837d06ea0c9c266406d8012085c1224059866e144c0d981b5030e0c6a024c01f01561b3c04482f100921e1c16580d50edd0126178806d0576032415d871f0e8a047406a80a10fb609a43fb82ef0522082c23a81050212012402c812903120202036c2f1023a01b416e847f05760c5c53581e480db047417880d508fe32145a280c5109a0aec0a8833703d20164259812f09ce1394186813307b2080c03640d58346069c128802b01421c2a044c01f0d9e02244c3827681131b3c08e801d0c9a0474403871f045e2c0409587db04d20bbc0448290803b08bc23f8b750ac2031400e8b4510e221dc46381390b6a07ac35b8641108e084c418828d09ce046c58040ab8382001c3d5403b8156042200fc3eb0206036400f80d50075036600f80d900760a943a240d981b2040e01d801f010e08640f081f681b3007c151803b033e05e40ab82990432096c278872a81ab055c15140cb82d2144204ec5d31509021e0a783248077032c01d813e8107074c0f4403b8f0e007c06c87c102f6055406a8841060e05540cf82a301060564022803b013a2a8a01dc475057e133c4258087007633044e940d982aa0a6c19d40cb81b2007c189814f01aa032c08183cf06720aaa081c1c5044e09cc0a78313020608f4192829b049e1cc408382ec820707141138273029e0c4c0cf82a302b20aac14d8731020e0bb415d83e707be040c18282fe820f15840478475017d032e00f80d501b2053c18980cb0ef61db439380b9060e020e0a78179033e0a8c0c9815901060ca2065c14f03e6032c192824f0f7a069416680b08197053c2e98179033e0a8c0c9815906520abc041820d041e069415d83e702060e4a041c0450212041c065891d010507ce0a7856104120c9411281590b6a07840f942098ac22cec0a785d306260b740bc819f0546064c0ac806906520abc121802d017e082423a82bf087e020a121cbd70f6908262b08b3b005a33443d487b704d221fc44541c582f20b14472830681ab007c0a7821b0486035415781c506660ca206ac16b003e053c22580a305ce082427b810506da0352121c01f029e05ac22384fd09ee07840ac830b060108ee0bc82c081b3036410bc05b01161d0a06cc01f029e03643a287430612075206cc245003e053c1a0885f003e0c241df401f803e1d7c11d8745077a) (ReplayFast.packedGroup 6 0x53c09f82a50351011e0018047001608dc3b887b1082d011e001814f008e016420c824f00fa0c943b982dd018a300450c857f09660bfc1e383e107ce1dd402683370ede21b41b188f90a3209ba02cc003001608dc02c85af02e90166001800b046e011c2b083a5079e09cc00185e10ac211ec241801905a20acc02c40199676000c34886930ce218d4564850f0b06153c00c812c80b3000c2b089f90e4e1b84396873302c21a8c02188f90a52292a023c07f07ea240c302804700b10186001899700c222843558b150bd2063c02440618d4222fc1f680030d4218c41a7826b032a01a45ea405582ee000c3e6862b110622842c1815b158616cc03a88328093000c441862b02b62b0c1188832807b27641c788830d6e1fe2005c03d02d601840248055001617cc0958cf080c3000c01e8416801700f402a816d001606c401e80710fde05ac0304055807a000c03b83e8807b048401e404d80520a5201ec03d00aa0914026806c807b00f40338071000605ac0a780550f7a093c0cb832480f7000c2c38b210a2101c600183cb0015019e01e806700ab053c10d403d801601b40d8816b059a00f4058814f04e6027201ecbf30015003e14988148017000c005800f007a1dc403b85f30ac20e941e2847501c900f6007803d0f0e053c10d80ab0ed900f622b8bbf00b21812007c00b001e00f402a8071000617841d181e30f5501c601e873d00ab000c01e807705ca1fca01fc0c100bd003e007800b007e000c2b0817301c6050201fc003007e003c0b980770fe6115c303855900f6234a026c12b077d00fe01f800b00da0c4c02386f1009900fe005806d06260152007c27d001d00f60b0825a801f002c001803f062601dc004803d001d00fe01f806d8ebe1d12033c7c108ae2efc58f8604807f00fc005804700d900fe033803e80db1be40218c7c80cf002c02ac005009b0d1c021c0030ac217842c38c4d03922b2a01fc00b001f344c3d780030bc227a411187b68017003c0b9800b007e1dc400482470ed900fe20c8081001f09f4007401597d21dc2007c72700171064125800b0896005429d803f050220841a48331001e144c0b88070802b09f4005400d8f6e0bac048400b8006105c20c811f0016011c395400b819210643dc800300ee095c3c3811f0f721d12003c00b0e4e002c003800d0eda012c592400d8832001c07980208017001c010847f010a000c2f0800b0082003419b8cf7168a273405a8097002a013407a867515d20602006c0850042001c00580410832093c23f800300861ebc3518299074a156400680548087010420c853b049e1cac35181cf0086000c2f084ad03ae21da020c003059a03c4396400b800e008423f80030bc2106415280f300ce010419b8cf710ee0b4c2af85670de21eb400d89d3139a100c05a818f002a173c05b804d0d6e002c321869f0232057467082970a160d42020c0f30f5e1a8c0204067854a093c0db853b007e02f2003c021010a000c20c82370ee223d420b847f000e1eac47486a300d9001e23f80030bc217cc01680a50fc233dc43b8a9702e215640338006814b04c423f8003074a13b42ac83c70759008620c86690832000c11b802103fe1064052837b008e1f02052c8f508321fcc3d581150d46080414381010c0d008601080508063000c2f485ed03750086001823711ea021420c8021144605c44fc855900620294100804500061d141e980ff083a252439640a5811200c651187f30c0a11d413c89cc804310941a3826300061c0c002802f046e029401885ed11f2018c1798b0b04e2246456f81a1004100c615288f5014e00fc29d8030814f16743e440a5800608dc3f987e10fd2045401f853b088603e42bf851b06922432042c0a70472021400f80a50e71007e00f805180a21e1a00fc003046e017c05382a70b36029c11c8003046e017c153838105ba000c0b0801f15661f62053c0850e85029666b8002810b000c11b805f010a1e140c189cb0fb22d7c3be4085800608dc044805e806300c41904037854a00da037c06f068d00de0a380368103053c0b581c280fb0a6412a82aa80d31744307828e80cb17b4586405d8142029c39c4055830a1b4a021c727030a1c2a019c555015e2462013c2f305de018c3c486a8803f0ca4190814b00510076001802f1096025c403807714462d8c04c8a4f01fa205c0ee840308860cf412e81c68023019441f4003803e009c0088003062600742b08033008611d423f80e50e71010e398856104e6269c0b880bf083500ce14d821d057100760088217003a000c11f805504760af4396401d803e009c008800306260f3c01984190ac2007401cc0390e4e1ce405380f4807316bc0204011804e000c00f80a50022017439581b100d2051c23a847f00721ed402280a30546041418f8159024a035c069844f008501a601980810f790176166806900ba1cb2019c24f00f9004601380cd004e007c0018147002200cc3de8561010211d423f80390f6a011405182a3020a143c19881ad089e10e43d7812907a2229c0f240818ac2177c2fe40338022000c0a38027003e093c192817905461ea402285e7007217f40198559084100e623a847f0212028c3da40338022000c0a3824f064a0a8c0228a370f5e144467b85590f6a028c0404011804e02940bd89a7014a009c001809f02f6))) (q (q (ReplayFast.packedGroup 6 0x3e4f388fc80170234420400780060fe411b8013082e001c3d580a10669001e00183f9046e004c0058001005e1fa4003800f00421be43ef8aa113f6027c3f08033002d004e00083f9000e003c010801300460d1a009c013001e001c1bd81cc802f000c0058001005e0fe4003800f004208dc5b1809905ae1a4432d801b0c61004e0038745008e051c007800700060fe40058001004205ec13189fb149e30ac00e400f80060fe411b80170032003c3b88901082d003e00c80030016000400b800f002617b417a8adf1616018c2aa82f3154e160c25b841d0006002c000802f0096009c378801f15060092013c7b115a5009619b89f905fa0d8a00fc0030016000401783f9046e01ba00cc01700320004001800b05ea17b400383f9046e00bc47c80630aaa24640ca8583096e044c5aa81db05b619f43464019801e000c1fc8237009e004e00b800f0032004a00dc19504d623fa00cc01911b60adc3d44019834e0904479401380261caa00bc003000a005c2f68b0b0032006c0018005002e17b458589170033000400180e10bda026413c8ac9149e09642894017800a005c00c801b82fe00040018ac710122bbc00383f9046e0154018818e803300040018ac710122bbc00383f9046e2b240dd4017800a09e40008003103a0384564800707f208dc289833d0375003e003800307f208dc3f98745008e001c000800b00060fe411b87f301121e1c0a3871f02f627ec564801c8017001c0058057039a077c005805b01f600041fc8007003e000c11b805f0e8a2a840e588168017085c12283f90002001c00f89891aea085c122826300020fe4003801f13122014001823713ee144c527833d0ba217ac0184007800e016c07d8057000211fc01d86ee800f17cc00183f9046e1b3c0058017000e0004020800e802f1d0c005c007000617cc1fc823700161b3a003c0030bc20fe40008665000d002e00580010006178433283f9046e051c00780b9059a02c4016400f8002000c2f0847f00362d141d285670abe19941fc8237001e0b4456c8026801f000423f800307f208dc34986950c6a19b425b8d4f00e604da005c00108fe000c2f0808b048a03cc2d488588003000c00582370002017c00783f3000232ec000800f01161f6412283eb0511003e001800b046e04fc00c800100be016c01e800f08ea00ec00b400f829e00940078028804b053c0128086807b000400c81d5027d00ee4b98002804b0c440ac40198e8600060058001079200640058001023a053c3fd800307d6210416687b5053607bc02c82b9004a05c41d28ac90e0e12142328554803300040058738801f011401d40018006003c0248149000200640058237007a0e9423a8a650f56028408280df04561f1400183a508f62c542f089c1000617843ef82ef00c62d542a6821103b500f600780030be6002c11b800119ea0004001800b046e22140008003001608dc3e287ab001e157c2f0801913821be43ef804d00a211d4107820d15760d5c5118b6304e2194401e40518006003c000800b046e01240508561053a05240828a230fc211541f08314809b05f42868271037d01260018001082d003e0008003001608dc03c4001829e000c0058237001e17cc024800100a201340d28053055a00b2026c003029e050c14a804d05ba0f9c022813d1432034425982f880a30004024800f00a21d02029c2ed0f790146001814f049e0c9402682dd07ce300450c857f09660bfa000c049001e053c0288001058d0146005814f0092014402c800f0006178400c89c100a61eb43de824f11f22b6403185550afe12cc17f83e10f5e0cdc436826e80b30a6c0b782ec80a71ea40f687d680a3012400780030bc200644e085f3029e06c42e9800b011e11d40d2828b10e2093c04382dd180215fc17085c507c2148c5a2872d05de2d443544049801e000c2f080191382053c00582370ac20e9459d8b1508ea11ec53280510cf6000c00582370032003c2f089c10ac22cec58a83a508f62994028807b19a2014c3788049123202cc3db80331759014e001800b046e006400785e11382158459d8b15074a11ec532805119a20a6c15c816513f205c417989190aaa2b2442682f700c204d2028c0c300061a0431a85830a9e2cac0ec400f829e0064028813f001e216c02c824f008e0a7c026817b146e2a8a007c13f00a2053c00c800b0f7202a402983f50c0a02542ac856b13a2003c22a84fd13f611cc18c40518032000c005823700a205ec40e8ac900ca0acc002817b000627ec36682630132026c16b86910d2618c4340819501ed019600c805102f62074564814f00b20fd43028559000a098c58a8c230e0609ec19e80970132220c084810508c607d40778127010d0166001801900a205ec3ed85ed04ca2b6c13d4051827e0fac023c0830f8100660238003001608dc00c87ab018e000c00582370032095c44287c512320144001800b046e006412b82f302b60bdc2aa82f50bda011c3d586f90fbe143c19e80b715f61c4c58940518ab6158c001891905ee02dc032401980a2053c02380190832093c000832900961caa00cc00300a2053c023800b046e15841d2847500321db401682cd049a05643b780e7005207c200cc0510ac2000c1d2848308f617840a78047001608dc102872b003227e415282d10f5e2a1c06d405180a2) (ReplayFast.packedGroup 4 0x47400682cf074a105c01787e90a1e10e40dc400d802a0d1c0018005001e1784003811d0032105c00887b1001a10e40094019800a001c08e80cb0f5500561a38005001e157c2b380150d9e0cfc00bc0030336000417589bd19062a7401a8260802b00140e08003000a105c00785670abe0d1c2f08001002200543d886f105d628646278a9d0bf6321200ac0050d9d004e1d28be3035900460028014801f000c03b87f2800b001c00287fb0656003c3b08bae801f001440380030bc2001400387fb06560cbc2e882630017144c0b487ac800b077c00380050e8a002c01c80cc801700141a38745001601ac1db400b842e03241224005868e004400180070002051c051800b001e00e40178017000a098c3c3884b054a1a3c21c82dd1112035a002c0030bc2051c05182a10626098c2e88005059a010c20c801318ce00dc5024013849e0004001802f028e028c150800708ea0a141d288710ab2159c009868f05ba0a443c480930159004e3b7801315ad003e005834700220d1c0518313013e01ac19a8be680170d1c0088007042e003c005401383ce03b40c681fa8023001c00080030e72051c0088013132e027c035883d0f6a1f3c127805d053606ac01580288023001c00080030022265c042401781461db43db80370e29004e00380890ef5)) (q (ReplayFast.packedGroup 1 0x1f7c1958007023a00240054001800e001408e879f0002000c002800f068e005400686cf074a120419f886b0b1a005a006c015000a003c0008003000e) (ReplayFast.packedGroup 0 0xc002803f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287668 : (runProg 6 (evenMask 217) (s2287668,get4 s2287668 0) p2287668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2287668 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1128 u94 94),Z2135,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u71 Z368 71),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2343,Z3522⟩,⟨Z696,Z1582,(R Z2486 u128 128),Z3916⟩,⟨(R Z885 u22 22),(R u37 Z1876 37),Z2807,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3261 u125 125) u128 128)⟩,⟨Z478,Z1435,Z2373,Z3645⟩,⟨(R u71 Z739 71),(R (R Z1654 u94 94) u128 128),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3936⟩,⟨(R u27 Z932 27),(R u37 Z1913 37),Z2843,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4138,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1213,Z2257,Z3353⟩,⟨Z582,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2401,Z3750⟩,⟨Z790,(R u50 Z1732 50),(R Z2697 u114 114),(R Z3956 u12 12)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),(R Z2907 u128 128),Z4032⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4167,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1234,Z2275,Z3443⟩,⟨(R (R Z620 u5 5) u14 14),Z1555,Z2444,(R Z3895 u12 12)⟩,⟨(R u1 Z823 1),Z1825,(R u50 Z2764 50),(R Z3975 u14 14)⟩,⟨Z1051,Z2054,(R u57 Z3106 57),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4103,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1137 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨(R u1 Z389 1),(R u27 Z1353 27),(R Z2354 u14 14),Z3546⟩,⟨(R Z704 u94 94),Z1594,(R u121 (R u113 Z2532 113) 121),Z3921⟩,⟨Z901,(R u101 Z1891 101),Z2813,Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4123,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1189,(R Z2218 u105 105),Z3318⟩,⟨(R (R Z488 u66 66) u73 73),Z1439,Z2377,Z3663⟩,⟨(R u71 Z746 71),(R (R Z1658 u94 94) u128 128),(R Z2645 u123 123),(R (R Z3941 u12 12) u22 22)⟩,⟨Z950,(R u101 Z1936 101),Z2858,Z4018⟩⟩,⟨⟨⟨Z293,Z4143,Z293,Z293⟩,Z1220,Z2261,Z3385⟩,⟨Z587,(R u30 Z1501 30),Z2411,Z3756⟩,⟨Z797,Z1765,(R u37 Z2708 37),(R Z3960 u14 14)⟩,⟨Z1005,Z2022,(R Z2911 u128 128),Z4053⟩⟩,⟨⟨Z334,(R u57 (R u27 Z1248 27) 57),(R u37 Z2290 37),Z3470⟩,⟨Z629,(R u27 Z1559 27),(R (R Z2459 u64 64) u176 176),Z3899⟩,⟨(R u65 Z843 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2777 u22 22),(R Z3979 u14 14)⟩,⟨Z1060,Z2060,(R u57 Z3116 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4107,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1146 7),(R (R Z2167 u105 105) u122 122),Z3231⟩,⟨(R u1 Z401 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2362,Z3601⟩,⟨(R u7 Z714 7),(R Z1605 u91 91),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3925⟩,⟨Z917,(R u101 Z1901 101),Z2824,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z157,Z4128,Z157,Z157⟩,Z1201,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨(R u27 Z505 27),(R Z1445 u91 91),Z2381,Z3670⟩,⟨Z758,Z1712,Z2681,(R Z3946 u12 12)⟩,⟨Z970,(R u101 Z1940 101),Z2875,Z4023⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4151,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1224,Z2265,Z3412⟩,⟨Z592,(R u30 (R (R Z1521 u14 14) u22 22) 30),Z2420,Z3821⟩,⟨Z801,Z1791,(R u101 Z2729 101),(R Z3965 u14 14)⟩,⟨Z1019,Z2028,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4057⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1254 57),(R u101 Z2311 101),Z3491⟩,⟨Z679,(R u27 Z1565 27),Z2465,Z3903⟩,⟨Z864,Z1863,Z2793,Z3984⟩,⟨Z1105,(R u57 Z2074 57),(R u57 Z3124 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1165 71),Z2183,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z450,Z1431,Z2369,Z3609⟩,⟨(R u7 Z723 7),(R u30 Z1620 30),Z2613,Z3931⟩,⟨(R u27 Z922 27),(R u37 Z1907 37),Z2834,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z184,Z4133,Z184,Z184⟩,(R Z1206 u22 22),Z2253,Z3327⟩,⟨Z526,(R Z1473 u157 157),Z2388,Z3703⟩,⟨(R (R Z780 u12 12) u14 14),Z1727,Z2691,(R Z3951 u12 12)⟩,⟨Z982,(R u37 (R u7 Z1971 7) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4027⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4162,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,Z2269,Z3424⟩,⟨Z596,(R u30 (R (R Z1525 u14 14) u22 22) 30),Z2434,Z3825⟩,⟨Z808,(R Z1817 u97 97),Z2753,(R Z3970 u14 14)⟩,⟨(R (R Z1044 u5 5) u22 22),Z2034,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u71 Z363 71),(R u30 Z1305 30),Z2332,Z3505⟩,⟨Z685,(R u27 Z1571 27),(R Z2482 u128 128),Z3909⟩,⟨Z878,Z1868,(R Z2800 u114 114),Z3989⟩,⟨(R Z1123 u94 94),Z2117,(R u30 Z3168 30),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4095,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u71 Z369 71),(R (R (R Z1337 u89 89) u94 94) u122 122),Z2346,Z3524⟩,⟨(R Z699 u94 94),Z1583,(R Z2487 u128 128),Z3918⟩,⟨Z891,(R u37 Z1885 37),Z2808,Z3995⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4118,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1177,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3262 u123 123) u128 128)⟩,⟨Z479,Z1436,Z2374,Z3647⟩,⟨(R u71 Z740 71),(R (R Z1655 u94 94) u128 128),(R u113 Z2621 113),Z3938⟩,⟨(R u27 Z935 27),(R u101 Z1932 101),Z2850,(R Z4014 u22 22)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4139,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1215,Z2258,Z3359⟩,⟨Z583,(R (R Z1497 u94 94) u125 125),Z2404,Z3752⟩,⟨Z794,Z1749,(R Z2699 u114 114),(R Z3957 u12 12)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z2908,Z4033⟩⟩,⟨⟨(R u71 Z331 71),(R u57 (R u27 Z1239 27) 57),Z2276,Z3445⟩,⟨(R (R Z621 u5 5) u14 14),Z1556,Z2450,(R Z3896 u12 12)⟩,⟨(R u1 Z828 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u50 Z2765 50),(R Z3976 u14 14)⟩,⟨Z1054,Z2055,(R u57 Z3110 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4104,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R (R Z2164 u105 105) u122 122),Z3225⟩,⟨(R u1 Z392 1),(R u27 Z1355 27),Z2358,Z3551⟩,⟨Z705,Z1595,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3922⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1892 101),Z2815,(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4124,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1191,(R (R Z2219 u105 105) u123 123),Z3319⟩,⟨(R (R Z490 u66 66) u73 73),Z1440,Z2378,Z3665⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2678,(R Z3942 u12 12)⟩,⟨Z956,(R u101 Z1937 101),Z2859,Z4019⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4145,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1221,Z2262,Z3386⟩,⟨Z588,(R u30 Z1504 30),Z2414,Z3757⟩,⟨Z798,Z1773,(R u37 Z2714 37),(R (R Z3961 u14 14) u22 22)⟩,⟨Z1014,Z2023,(R u57 Z2924 57),Z4054⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u27 Z1250 27) 57),(R u37 Z2291 37),Z3472⟩,⟨Z635,(R u27 Z1560 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3900⟩,⟨(R u113 (R u65 Z847 65) 113),Z1851,Z2781,(R Z3980 u22 22)⟩,⟨Z1067,Z2061,(R u57 Z3117 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4109,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),(R (R Z2168 u105 105) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z402 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2365,Z3602⟩,⟨(R u7 Z716 7),Z1606,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3926⟩,⟨Z918,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2829,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z160,Z4129,Z160,Z160⟩,Z1202,Z2250,Z3323⟩,⟨(R u27 Z509 27),Z1447,Z2382,Z3689⟩,⟨Z768,Z1723,Z2682,(R Z3948 u12 12)⟩,⟨Z971,(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4024⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4152,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1225,Z2266,Z3413⟩,⟨Z593,(R u30 (R Z1522 u22 22) 30),Z2427,Z3822⟩,⟨Z802,Z1799,(R u113 (R u101 Z2732 101) 113),(R Z3966 u14 14)⟩,⟨Z1020,Z2029,Z3052,Z4058⟩⟩,⟨⟨(R u7 Z343 7),Z1288,(R u101 Z2317 101),Z3495⟩,⟨Z680,(R u27 Z1566 27),Z2472,Z3904⟩,⟨Z866,Z1865,Z2794,Z3985⟩,⟨Z1112,(R u57 Z2076 57),Z3158,Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4114,Z88,Z88⟩,(R u71 Z1167 71),Z2185,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z460,Z1432,Z2370,Z3610⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3932⟩,⟨Z924,(R u37 Z1908 37),Z2837,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,Z1209,Z2254,Z3328⟩,⟨(R (R Z540 u73 73) u91 91),Z1487,Z2389,Z3743⟩,⟨Z785,(R u50 Z1728 50),Z2692,(R Z3952 u12 12)⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2886,Z4029⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4163,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1230,Z2270,Z3425⟩,⟨Z597,(R u30 (R (R Z1526 u14 14) u22 22) 30),Z2435,Z3854⟩,⟨Z811,Z1818,(R u50 Z2754 50),(R Z3971 u14 14)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2051,(R (R Z3102 u122 122) u123 123),Z4063⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3506⟩,⟨Z687,(R u27 Z1572 27),Z2483,Z3910⟩,⟨(R u50 Z879 50),Z1869,(R Z2802 u114 114),Z3990⟩,⟨(R Z1124 u94 94),Z2122,(R u30 Z3178 30),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4097,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1132 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u71 Z370 71),(R (R Z1338 u89 89) u122 122),(R Z2351 u14 14),Z3525⟩,⟨(R Z701 u94 94),Z1588,(R u121 (R u113 Z2525 113) 121),Z3919⟩,⟨Z892,(R u37 (R Z1888 u5 5) 37),Z2810,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4119,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3263 u123 123) u125 125)⟩,⟨Z482,Z1437,Z2375,Z3651⟩,⟨(R u71 Z742 71),(R (R Z1656 u94 94) u128 128),(R u113 Z2632 113),(R (R Z3939 u12 12) u14 14)⟩,⟨Z940,(R u101 Z1933 101),Z2855,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1217,Z2259,Z3382⟩,⟨Z584,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2406,Z3753⟩,⟨Z795,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2700,(R Z3958 u12 12)⟩,⟨Z1000,(R u101 (R u71 Z2000 71) 101),(R Z2909 u128 128),Z4050⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1242 57),(R u37 Z2278 37),Z3449⟩,⟨(R (R Z623 u5 5) u14 14),Z1557,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3897 u14 14)⟩,⟨(R (R Z833 u49 49) u145 145),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,(R Z3977 u14 14)⟩,⟨Z1056,Z2056,(R u57 Z3111 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1143 7),(R Z2165 u105 105),Z3226⟩,⟨(R u1 Z396 1),(R u27 Z1358 27),Z2359,Z3598⟩,⟨(R u7 Z710 7),(R Z1600 u91 91),(R u50 Z2560 50),Z3923⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 Z1895 101),Z2817,(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z141,Z4125,Z141,Z141⟩,Z1199,(R (R Z2220 u105 105) u123 123),Z3320⟩,⟨(R (R Z491 u66 66) u73 73),(R Z1442 u91 91),Z2379,Z3666⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2679,(R Z3944 u12 12)⟩,⟨(R Z964 u91 91),(R u101 Z1938 101),Z2863,Z4020⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4148,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1222,Z2263,Z3388⟩,⟨Z589,(R u30 Z1507 30),Z2415,Z3816⟩,⟨Z799,Z1787,(R u37 Z2716 37),(R Z3962 u14 14)⟩,⟨Z1017,Z2025,(R u57 Z2925 57),Z4055⟩⟩,⟨⟨(R u7 Z340 7),(R u57 (R u27 Z1251 27) 57),(R Z2299 u173 173),Z3473⟩,⟨(R (R Z647 u69 69) u73 73),Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3901 u22 22)⟩,⟨(R u65 Z849 65),Z1857,Z2783,Z3981⟩,⟨(R Z1072 u69 69),(R u57 Z2067 57),(R u57 Z3118 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4110,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1149 7),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z410 u137 137),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2367,Z3603⟩,⟨(R u7 Z720 7),(R u30 Z1608 30),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3929⟩,⟨(R u27 Z919 27),Z1905,Z2830,(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4131,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1203 u22 22),Z2251,Z3324⟩,⟨(R u27 Z512 27),(R u30 Z1451 30),Z2383,Z3696⟩,⟨Z778,(R u50 Z1724 50),Z2683,(R Z3949 u12 12)⟩,⟨Z973,Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4025⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4158,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1226,Z2267,Z3415⟩,⟨Z594,(R u30 (R Z1523 u14 14) 30),Z2430,Z3823⟩,⟨Z803,(R Z1813 u97 97),(R u101 Z2736 101),(R Z3968 u14 14)⟩,⟨Z1021,Z2031,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1293 30),Z2329,Z3496⟩,⟨Z682,Z1568,Z2474,Z3907⟩,⟨(R u50 Z868 50),Z1866,Z2795,Z3987⟩,⟨Z1118,(R u57 Z2080 57),Z3166,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4115,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),Z2188,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R Z461 u12 12) u14 14),Z1433,Z2371,Z3613⟩,⟨(R Z728 u143 143),Z1637,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3934⟩,⟨(R u27 Z926 27),(R u37 Z1910 37),Z2839,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,Z1210,Z2255,Z3351⟩,⟨(R (R Z545 u73 73) u91 91),(R (R Z1494 u89 89) u94 94),Z2392,Z3746⟩,⟨Z787,(R u50 Z1729 50),Z2693,(R Z3953 u12 12)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z2904,Z4030⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4164,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1231,Z2273,Z3427⟩,⟨Z598,Z1553,Z2437,Z3866⟩,⟨(R u1 Z814 1),Z1819,Z2755,(R Z3972 u14 14)⟩,⟨(R (R Z1047 u5 5) u22 22),Z2052,(R (R Z3103 u123 123) u128 128),Z4064⟩⟩,⟨⟨(R u71 Z365 71),Z1328,Z2340,Z3517⟩,⟨Z689,Z1577,(R Z2484 u128 128),Z3913⟩,⟨(R u50 Z880 50),Z1870,Z2803,Z3991⟩,⟨(R Z1126 u94 94),Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1135 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z386,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2353 u14 14),Z3545⟩,⟨(R Z702 u94 94),Z1589,(R u121 (R u113 Z2529 113) 121),Z3920⟩,⟨Z895,(R u101 Z1889 101),Z2811,Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4122,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1187,(R (R Z2217 u105 105) u123 123),Z3317⟩,⟨Z485,Z1438,Z2376,Z3661⟩,⟨(R u71 Z745 71),(R Z1657 u128 128),(R u113 Z2633 113),(R Z3940 u12 12)⟩,⟨Z947,(R u101 Z1934 101),Z2856,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,Z1219,Z2260,Z3384⟩,⟨Z586,(R (R Z1499 u89 89) u125 125),Z2408,Z3754⟩,⟨Z796,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2703 37),(R Z3959 u12 12)⟩,⟨Z1001,Z2011,(R Z2910 u128 128),Z4051⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1244 57),(R u37 Z2284 37),Z3469⟩,⟨Z628,(R u27 Z1558 27),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3898 u14 14)⟩,⟨(R u65 Z840 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u50 Z2770 50),(R Z3978 u14 14)⟩,⟨Z1058,Z2057,(R u57 Z3112 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4106,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u7 Z1145 7),(R (R Z2166 u105 105) u122 122),Z3227⟩,⟨(R u1 Z398 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2361,Z3599⟩,⟨(R u7 Z713 7),(R Z1604 u91 91),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3924⟩,⟨(R (R Z915 u66 66) u114 114),(R u101 Z1896 101),Z2821,(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z153,Z4127,Z153,Z153⟩,Z1200,(R Z2221 u123 123),Z3321⟩,⟨Z493,(R Z1444 u91 91),Z2380,Z3668⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2680,(R Z3945 u12 12)⟩,⟨(R Z969 u91 91),(R u101 Z1939 101),Z2869,Z4022⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4149,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1223,Z2264,Z3390⟩,⟨Z591,(R u30 Z1513 30),Z2418,Z3820⟩,⟨Z800,Z1788,(R (R Z2722 u49 49) u181 181),(R Z3964 u14 14)⟩,⟨Z1018,Z2026,(R u57 Z2928 57),Z4056⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1253 57),(R u101 Z2304 101),Z3475⟩,⟨(R (R Z651 u69 69) u73 73),(R u27 Z1564 27),Z2463,(R Z3902 u22 22)⟩,⟨(R u113 (R u65 Z856 65) 113),Z1861,Z2788,Z3983⟩,⟨(R Z1075 u69 69),(R u57 Z2070 57),(R u57 Z3123 57),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1163 71),Z2181,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z440,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2368,Z3604⟩,⟨(R u7 Z722 7),(R u30 Z1609 30),Z2594,Z3930⟩,⟨Z921,(R u37 Z1906 37),Z2832,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4132,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1205 u22 22),Z2252,Z3325⟩,⟨(R Z515 u12 12),(R u30 Z1456 30),Z2385,Z3701⟩,⟨(R (R Z779 u12 12) u14 14),(R u50 Z1726 50),Z2690,(R Z3950 u12 12)⟩,⟨Z976,(R u37 (R u7 Z1962 7) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4026⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4160,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2268,Z3417⟩,⟨Z595,(R u30 (R (R Z1524 u14 14) u22 22) 30),Z2432,Z3824⟩,⟨Z804,(R Z1814 u97 97),(R u113 (R u101 Z2745 101) 113),(R Z3969 u14 14)⟩,⟨Z1022,Z2033,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u71 Z361 71),(R u30 Z1294 30),Z2330,Z3500⟩,⟨Z683,Z1569,Z2479,Z3908⟩,⟨(R u50 Z873 50),Z1867,Z2799,Z3988⟩,⟨Z1121,Z2086,(R u30 Z3167 30),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4116,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R (R Z462 u12 12) u14 14),Z1434,Z2372,Z3644⟩,⟨(R u71 Z733 71),(R Z1653 u94 94),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3935⟩,⟨(R u27 Z928 27),(R u37 Z1911 37),Z2841,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z187,Z4137,Z187,Z187⟩,Z1212,Z2256,Z3352⟩,⟨Z575,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2394,Z3749⟩,⟨Z788,Z1730,(R Z2696 u114 114),(R Z3955 u12 12)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),(R Z2906 u128 128),Z4031⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4165,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1233,Z2274,Z3430⟩,⟨Z599,(R u27 Z1554 27),Z2439,Z3868⟩,⟨(R u1 Z817 1),Z1822,(R u50 Z2758 50),(R Z3973 u14 14)⟩,⟨Z1050,Z2053,(R (R Z3104 u122 122) u128 128),Z4065⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1335 u89 89) u94 94),Z2341,Z3519⟩,⟨Z693,Z1581,(R Z2485 u128 128),Z3915⟩,⟨(R u50 Z884 50),(R u37 Z1875 37),Z2806,Z3992⟩,⟨(R Z1127 u94 94),Z2126,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287668 ok2287668)
