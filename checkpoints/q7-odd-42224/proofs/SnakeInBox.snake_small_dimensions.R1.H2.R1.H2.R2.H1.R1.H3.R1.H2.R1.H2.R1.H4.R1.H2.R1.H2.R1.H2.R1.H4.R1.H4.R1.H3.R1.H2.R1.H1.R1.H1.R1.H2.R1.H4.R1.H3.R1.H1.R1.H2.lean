import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (lf 286739) (lf 15772016811) (lf 69825364418591) (lf 3277079)) (node (lf 1433745) (lf 105015777091735) (lf 9076870067985174806694) (lf 16107044871)) (node (lf 118209782210711) (lf 7822338331541218279556) (lf 8855504637150434525356) (lf 14228488276)) (node (lf 11208532131) (lf 123709085524113) (lf 8523800663) (lf 14228774996))) (node (node (lf 10000343173) (lf 4228259887) (lf 436900847076114464) (lf 3195205)) (node (lf 11879456905) (lf 12752076954) (lf 57731139051561) (lf 116558433779736)) (node (lf 14698127515) (lf 1044945627757707400) (lf 140203773452463) (lf 125356540198966)) (node (lf 95119098552453) (lf 134154714497220) (lf 140754468897004) (lf 125358553464916))) (node (node (lf 1630343) (lf 62126769446953) (lf 15369789603) (lf 3211615)) (node (lf 1677893651) (lf 12819292319) (lf 1080992019110232232) (lf 13892812828)) (node (lf 6375612447) (lf 1925339) (lf 9445818464107209818288) (lf 16912449600)) (node (lf 88859811120685952352403462) (lf 9076798001593970114710) (lf 1153061708850118846) (lf 126459138850916))) (node (node (lf 7379454313395251101828) (lf 3691405331) (lf 9003056068993060733092) (lf 524295)) (node (lf 954848892909928580) (lf 1613893) (lf 139104396091627) (lf 13892911144)) (node (lf 1318945) (lf 909391) (lf 2023635) (lf 16107044931)) (node (lf 468400752277356552) (lf 14967070875) (lf 3252619) (lf 468400752277356552)))) (node (node (node (lf 1335429) (lf 130304007577771) (lf 123710025195679) (lf 3244321)) (node (lf 1695919) (lf 9076653869361651925142) (lf 57731273498697) (lf 17046683655)) (node (lf 18143619768341) (lf 56630687899719) (lf 62129856897071) (lf 15436447846)) (node (lf 15235113123) (lf 6107603027) (lf 7986667575) (lf 15034081376))) (node (node (lf 13221601413) (lf 12819243183) (lf 140752589668512) (lf 3293511)) (node (lf 14027202705) (lf 8389140509) (lf 7047028777) (lf 126454038577176)) (node (lf 981871590655615122) (lf 745549) (lf 1974385) (lf 139650191573046)) (node (lf 774711505958748292) (lf 1098995421161226388) (lf 16980541676) (lf 139652204838996))) (node (node (lf 40134926082057) (lf 97318524526761) (lf 1876069) (lf 3252619)) (node (lf 5704491029) (lf 140200551833775) (lf 16040960235) (lf 125354795368476)) (node (lf 6375596055) (lf 6241755205) (lf 974947) (lf 1695811)) (node (lf 100617059377319) (lf 712777) (lf 141304359002353) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 1466531) (lf 4353927054535982596166) (lf 647175)) (node (lf 47832447000599) (lf 97926090784102505085681668) (lf 139104127639725) (lf 125355600674856)) (node (lf 53330676293649) (lf 1958095) (lf 1728691) (lf 17046683715)) (node (lf 6789194545579406164104) (lf 51133398294557) (lf 3350935) (lf 6789194545579406164104)))) (node (node (node (lf 1335443) (lf 130304007577765) (lf 140202699612375) (lf 3309863)) (node (lf 3288473609) (lf 101717107875993) (lf 62129454243881) (lf 11543969816)) (node (lf 6789122479188201341064) (lf 8486430125394151096454) (lf 132507192090855) (lf 12214337590)) (node (lf 6778298403) (lf 14295916691) (lf 16577781975) (lf 16107044943))) (node (node (lf 7231862348606289805445) (lf 16040452267) (lf 1859683) (lf 3244363)) (node (lf 10134659219) (lf 35738356211759) (lf 132506789404873) (lf 92369446043676)) (node (lf 88521223397517) (lf 1695949) (lf 508967238012370992) (lf 647232)) (node (lf 1368103) (lf 52232641372183) (lf 572024230804963390) (lf 131955757547606))) (node (node (lf 110510650499205) (lf 132503030833321) (lf 486445941139456036) (lf 10201653272)) (node (lf 117108257235091) (lf 35738289045536) (lf 1071986469458690218) (lf 139648446742556)) (node (lf 12819112095) (lf 15906480325) (lf 811091) (lf 14228676692)) (node (lf 127005875298467) (lf 696345) (lf 141304291885296) (lf 139654083887216))) (node (node (lf 918820095555379332) (lf 1499191) (lf 4353927053985891008550) (lf 14227767303)) (node (lf 84023517438318590189256710) (lf 125908377215173) (lf 139104396091597) (lf 139649252048936)) (node (lf 123705863954585) (lf 62128917192721) (lf 16443547861) (lf 116561655005256)) (node (lf 8560118009301034123400) (lf 68725987057693) (lf 3162383) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 1062946280693907596) (lf 9371950412022486253726) (lf 3277117)) (node (lf 9731940489) (lf 12819259563) (lf 62129454227529) (lf 13087473688)) (node (lf 828750302635278472) (lf 3837283095438648967176) (lf 140203907735727) (lf 13893025846)) (node (lf 6778298373) (lf 8043744303020015894674) (lf 8523833451) (lf 17046683727))) (node (node (lf 581639) (lf 8781505959783715651750) (lf 7181492323) (lf 3211601)) (node (lf 10403111059) (lf 69823350956063) (lf 132506789388457) (lf 10469531676)) (node (lf 86321998758028) (lf 1794255) (lf 141303419314353) (lf 15033172032)) (node (lf 56628540153895) (lf 999917328870719638) (lf 141304358887647) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 450611) (lf 134706081112293) (lf 11275395112)) (node (lf 117108257235077) (lf 1614019) (lf 68727060930661) (lf 11274838056)) (node (lf 14966579355) (lf 1695823) (lf 2007267) (lf 15033983072)) (node (lf 1384489) (lf 598041) (lf 3162371) (lf 1384489))) (node (node (lf 647199) (lf 531458844581576726) (lf 9076870068535266394278) (lf 15033491552)) (node (lf 100615985504407) (lf 117111747289221) (lf 139104127590573) (lf 1597612)) (node (lf 123705863905425) (lf 132506252353741) (lf 974951) (lf 131954818023496)) (node (lf 11611234467) (lf 69825498701915) (lf 3293455) (lf 11611234467))))) (node (node (node (node (lf 9518817198302440767492) (lf 15771984035) (lf 105784551419033653416149022) (lf 3326231)) (node (lf 1695889) (lf 135802102669463) (lf 1908841) (lf 16107233392)) (node (lf 6715326495144419672198) (lf 8412634141899923931268) (lf 1957999) (lf 14362706006)) (node (lf 15235063971) (lf 132505178546321) (lf 8523800631) (lf 14362001487))) (node (node (lf 11074084997) (lf 4228243495) (lf 141302345490641) (lf 3227973)) (node (lf 14026940553) (lf 11946770586) (lf 7584161865) (lf 117657945423896)) (node (lf 10671579283) (lf 1044949476249747592) (lf 8855513644349823500462) (lf 126456051843126)) (node (lf 125905692598437) (lf 117112082825364) (lf 140754468897004) (lf 126458065109076))) (node (node (lf 1122313) (lf 62125695639569) (lf 15772475619) (lf 3318163)) (node (lf 5704425491) (lf 17114325175) (lf 1080992018976014504) (lf 116558702215196)) (node (lf 2080595991) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 17046683712)) (node (lf 96218610196643) (lf 712789) (lf 1153061708849987774) (lf 131956697071716))) (node (node (lf 86321394720901) (lf 1499315) (lf 9003074083391570215076) (lf 1105984)) (node (lf 1237015) (lf 55531042054213) (lf 132507057873069) (lf 116559507521576)) (node (lf 53330676293663) (lf 1712335) (lf 2023603) (lf 16107724912)) (node (lf 92919941079177) (lf 14698569883) (lf 3285391) (lf 92919941079177)))) (node (node (node (lf 1597573) (lf 95119232770189) (lf 140202833862871) (lf 3277089)) (node (lf 927837191354318982) (lf 9076626847213796245654) (lf 57731273498665) (lf 17046757502)) (node (lf 18143619751945) (lf 98530627489893313900199942) (lf 69826572574767) (lf 16107536496)) (node (lf 8338730055520019054755) (lf 5704933395) (lf 17114783975) (lf 15301640271))) (node (node (lf 11074183301) (lf 16040468655) (lf 1153045214564843680) (lf 3342663)) (node (lf 7674638256168252833928) (lf 1024029) (lf 132506789404901) (lf 131951596797976)) (node (lf 1286173) (lf 745551) (lf 62129856946225) (lf 548928)) (node (lf 1026915284316102818) (lf 134154714382484) (lf 2089087) (lf 123159664394326))) (node (node (lf 79791760533807327459983364) (lf 132503030849709) (lf 55531981545509) (lf 3187075)) (node (lf 5704425477) (lf 140200551833759) (lf 15906726115) (lf 126454307012636)) (node (lf 6375858207) (lf 7315497029) (lf 974899) (lf 1597519)) (node (lf 127005338443943) (lf 712729) (lf 141304359002337) (lf 138553901154406))) (node (node (lf 95118293049477) (lf 1466515) (lf 4353927054535982596134) (lf 1695751)) (node (lf 30238650327059) (lf 117111747322053) (lf 139104396091621) (lf 126455112319016)) (node (lf 87046200935750735069642768) (lf 1712209) (lf 1108019663920054450) (lf 17047249022)) (node (lf 8560118009301034123428) (lf 68725987057749) (lf 3211529) (lf 8560118009301034123428)))) (node (node (node (lf 1597587) (lf 130303739076749) (lf 140202699579551) (lf 3326247)) (node (lf 5435957257) (lf 12416630952) (lf 7047274569) (lf 100065759117336)) (node (lf 720660063086346376) (lf 8486466157489704943750) (lf 132507192090799) (lf 13087719478)) (node (lf 2751766533) (lf 14698602707) (lf 16577781943) (lf 16107823216))) (node (node (lf 73735) (lf 12819226791) (lf 6913040483) (lf 3260747)) (node (lf 10403094675) (lf 35738356211743) (lf 132506789404841) (lf 11544002588)) (node (lf 720662262378037388) (lf 1679555) (lf 508966138500743216) (lf 1695808)) (node (lf 25841275035683) (lf 122609976631495) (lf 572024230268092478) (lf 138552827412566))) (node (node (lf 92919001325701) (lf 132503030833297) (lf 468429893160960036) (lf 10469212167)) (node (lf 117108525670547) (lf 565315) (lf 1941613) (lf 11544100904)) (node (lf 14966595743) (lf 13758931085) (lf 811059) (lf 14362001475)) (node (lf 127005875364007) (lf 794697) (lf 141304291885280) (lf 139654889193596))) (node (node (lf 918828891648401540) (lf 34638307581975) (lf 131407277777095) (lf 14228185172)) (node (lf 87421443301523) (lf 117111478853765) (lf 139104396091565) (lf 12215222326)) (node (lf 88521223381137) (lf 101553310987325458780586000) (lf 138554908639444) (lf 117661166649416)) (node (lf 8560118009301034107016) (lf 51132995575837) (lf 3211535) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 1062944631225090188) (lf 1843297) (lf 3309885)) (node (lf 10805715085) (lf 12819194011) (lf 62129454227497) (lf 109961363914776)) (node (lf 828750302635262088) (lf 1044949476249747652) (lf 140203773485287) (lf 116560447045686)) (node (lf 95119098552483) (lf 1744981) (lf 8523833435) (lf 17047347326))) (node (node (lf 1122439) (lf 1450033) (lf 6913024035) (lf 3244369)) (node (lf 14161240211) (lf 69823216672815) (lf 128108474212521) (lf 13087506460)) (node (lf 87971467526284) (lf 1925327) (lf 9445818464107210014928) (lf 15301640256)) (node (lf 56628540203047) (lf 1108007568553951382) (lf 141304358887615) (lf 131956428636256))) (node (node (lf 110511187435657) (lf 417827) (lf 9003074085041039229124) (lf 1409159)) (node (lf 117108525670533) (lf 1630403) (lf 62129722662989) (lf 13087604776)) (node (lf 12819095703) (lf 663631) (lf 2007251) (lf 15301640259)) (node (lf 468400752277372964) (lf 1794139) (lf 3187075) (lf 468400752277372964))) (node (node (lf 647215) (lf 531454995955236886) (lf 8781695141208057757862) (lf 15301640199)) (node (lf 118208171548823) (lf 125907840311429) (lf 130307497500845) (lf 13423181896)) (node (lf 1008894837821472912) (lf 123709085556881) (lf 974935) (lf 138551887888456)) (node (lf 129204227498147) (lf 69825498701911) (lf 3326223) (lf 129204227498147))))) (node (node (node (node (lf 1106053) (lf 1053937981860438178) (lf 123710025195735) (lf 3178785)) (node (lf 1433759) (lf 7010591510958326464662) (lf 62129454243941) (lf 16912449543)) (node (lf 7895918115861830975622) (lf 8412670170696942895236) (lf 69826572574827) (lf 15033794656)) (node (lf 11476983971) (lf 132506252353681) (lf 7986798679) (lf 14362992726))) (node (node (lf 13221568645) (lf 7449468967) (lf 140752589668560) (lf 3211591)) (node (lf 11879587985) (lf 532509) (lf 7584161833) (lf 123155503644696)) (node (lf 120407194820755) (lf 1044949476249731208) (lf 9372026984762365821102) (lf 131953610063926)) (node (lf 125905424130181) (lf 134154714497172) (lf 17181942004) (lf 131955623329876))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 15504007331) (lf 3342687)) (node (lf 1677893637) (lf 17114325167) (lf 1925227) (lf 117658213859356)) (node (lf 6375596059) (lf 5436448837) (lf 9445818463007429755056) (lf 13423370312)) (node (lf 100616656707747) (lf 6510272585) (lf 1153061708313116862) (lf 138553766936676))) (node (node (lf 95117487743109) (lf 12282388643) (lf 9003074085041038983332) (lf 1597575)) (node (lf 30238247673875) (lf 55531042086981) (lf 139104127639781) (lf 117659019165736)) (node (lf 35736342700049) (lf 1695943) (lf 1859795) (lf 16912449603)) (node (lf 97318121824393) (lf 122060489244826) (lf 3293443) (lf 97318121824393)))) (node (node (node (lf 1204359) (lf 130303739125925) (lf 123710025162911) (lf 3326241)) (node (lf 1187857) (lf 9076653869361651826838) (lf 7584161895) (lf 85772107743256)) (node (lf 101715094462613) (lf 127008023060679) (lf 69826438324327) (lf 16912842876)) (node (lf 1351717) (lf 14430150867) (lf 17114783959) (lf 15302516836))) (node (node (lf 13221666949) (lf 11745452199) (lf 1153045214564843680) (lf 3162443)) (node (lf 1543675923) (lf 173731159212060) (lf 128108608659657) (lf 138548666662936)) (node (lf 6241361947) (lf 876623) (lf 508967238281003088) (lf 1597504)) (node (lf 1026913085091496068) (lf 1761367) (lf 572024230805094494) (lf 125358687682646))) (node (node (lf 84122371432581) (lf 132503030849705) (lf 59930162274341) (lf 3219847)) (node (lf 83418980732527781374738436) (lf 1144019320927797406) (lf 15906726059) (lf 131951865233436)) (node (lf 10805829787) (lf 14027432133) (lf 1007715) (lf 1695939)) (node (lf 127005875314855) (lf 794709) (lf 141304358904033) (lf 139653412798566))) (node (node (lf 112710479093893) (lf 303125) (lf 4353900032388126785574) (lf 1105999)) (node (lf 47832446984211) (lf 125907840344261) (lf 132507057823949) (lf 131952670539816)) (node (lf 88521357631641) (lf 62128917192781) (lf 16980549861) (lf 13422420040)) (node (lf 8560081976655523119240) (lf 68725987057741) (lf 3227913) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 792728653582860428) (lf 8265145767599913156766) (lf 3244331)) (node (lf 5436088337) (lf 12416630936) (lf 7047274537) (lf 10201071640)) (node (lf 828750302635278484) (lf 1646665) (lf 140203907735783) (lf 109963377180726)) (node (lf 6778331173) (lf 14430134419) (lf 16577650871) (lf 16912449615))) (node (node (lf 188423) (lf 16040452263) (lf 7181475939) (lf 3342667)) (node (lf 12013707411) (lf 69823350956087) (lf 128108608430249) (lf 100066027552796)) (node (lf 87971467575444) (lf 1794253) (lf 132507192107217) (lf 14227767360)) (node (lf 30239321546787) (lf 122609976533143) (lf 572022031244836926) (lf 139652339056726))) (node (node (lf 110511187370117) (lf 132503030800529) (lf 486445941139210276) (lf 10470088732)) (node (lf 86321931657349) (lf 581699) (lf 62129722712165) (lf 100066832859176)) (node (lf 10671579287) (lf 15906480269) (lf 549504032302579762) (lf 14362894422)) (node (lf 6715398561535624495238) (lf 6510157849) (lf 141304291786976) (lf 6715398561535624495238))) (node (node (lf 385041) (lf 279253416822489110) (lf 131407143297191) (lf 14362001415)) (node (lf 100615582834835) (lf 125907571875973) (lf 132507057627309) (lf 1409088)) (node (lf 123705863938201) (lf 123709085556937) (lf 2023543) (lf 123158724870216)) (node (lf 163830319898658) (lf 105180088500219139439820828) (lf 3244303) (lf 163830319898658)))) (node (node (node (lf 2483101701) (lf 1062946280693858444) (lf 6510338141) (lf 3350935)) (node (lf 11879456909) (lf 12752142506) (lf 7047258185) (lf 10201194520)) (node (lf 10671595675) (lf 936859236700815496) (lf 131407411994799) (lf 117659958689846)) (node (lf 125905424130211) (lf 414377900465750036) (lf 2072701) (lf 117661971955796))) (node (node (lf 1237127) (lf 62126769446959) (lf 15504023779) (lf 3260753)) (node (lf 7748434236364146507923) (lf 69823216672799) (lf 132506789159081) (lf 109961632350236)) (node (lf 2214846487) (lf 1794243) (lf 9445818464107210014896) (lf 15435874368)) (node (lf 88858040197222780681601030) (lf 1108003719927611542) (lf 141304358756543) (lf 138553498501216))) (node (node (lf 110512261177481) (lf 417811) (lf 9003074085041039229092) (lf 12214255623)) (node (lf 702645114753925252) (lf 1728707) (lf 68726792429645) (lf 109962437656616)) (node (lf 14966579351) (lf 647239) (lf 2007219) (lf 15302418532)) (node (lf 468396903785332744) (lf 6376104027) (lf 3195139) (lf 468396903785332744))) (node (node (lf 9961593105864873607174) (lf 531458844581478422) (lf 9076843046387410583718) (lf 15301927012)) (node (lf 118209782161559) (lf 125908377182341) (lf 139104127393965) (lf 1409103)) (node (lf 1335331) (lf 132505178579089) (lf 974903) (lf 139651399532616)) (node (lf 15772000427) (lf 69825498701855) (lf 3178773) (lf 15772000427))))) (node (node (node (node (lf 1204357) (lf 97318390292621) (lf 140202833862875) (lf 3211553)) (node (lf 1695903) (lf 9076653869361651925158) (lf 7047274597) (lf 16912539772)) (node (lf 1253401) (lf 1630279) (lf 69826572574823) (lf 15302230116)) (node (lf 15235080355) (lf 8855446076609906966672) (lf 7986798647) (lf 15033172047))) (node (node (lf 10000375941) (lf 7449600047) (lf 123709957996704) (lf 3227975)) (node (lf 14027071633) (lf 1024065) (lf 62129453998121) (lf 125354526933016)) (node (lf 14698111123) (lf 647245) (lf 9372026984762097385646) (lf 138550679928886)) (node (lf 125905692565637) (lf 1098995421161226388) (lf 17181941996) (lf 138552693194836))) (node (node (lf 22541666230281) (lf 11215908654132681310224) (lf 15772442787) (lf 3285391)) (node (lf 5704458261) (lf 17114325151) (lf 4501501009324950700074) (lf 123155772080156)) (node (lf 4228112407) (lf 7315529805) (lf 1007735) (lf 647235)) (node (lf 127004935774371) (lf 794711) (lf 1148553160883421374) (lf 139653278580836))) (node (node (lf 95118293082253) (lf 12282388627) (lf 1892455) (lf 13422878792)) (node (lf 30238650343447) (lf 55531042021381) (lf 130307900350637) (lf 123156577386536)) (node (lf 53330676293657) (lf 1827023) (lf 1859763) (lf 16913031292)) (node (lf 101716168335497) (lf 68725987057755) (lf 3326211) (lf 101716168335497)))) (node (node (node (lf 1335431) (lf 130303739125901) (lf 140202833862815) (lf 3227943)) (node (lf 2214731785) (lf 9076653868811560468630) (lf 62129454243913) (lf 92369177608216)) (node (lf 101715631349911) (lf 7896134315035445444742) (lf 69826438291503) (lf 17047060606)) (node (lf 55528088969251) (lf 14698586323) (lf 17114783927) (lf 15436734566))) (node (node (lf 13221798021) (lf 12819226795) (lf 140752589553824) (lf 3195211)) (node (lf 3025491222364862709779) (lf 1564735) (lf 128108608659625) (lf 139648178307096)) (node (lf 88521223397525) (lf 12175328519692063703106) (lf 508967238281003056) (lf 13422362688)) (node (lf 1026915284316102788) (lf 6376054855) (lf 572024230805094462) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 486445941139456068) (lf 10200743943)) (node (lf 86321931657363) (lf 4362592305) (lf 16040943787) (lf 138548935098396)) (node (lf 10805829783) (lf 15906513101) (lf 1007667) (lf 14227767363)) (node (lf 100617059360931) (lf 696393) (lf 141304224686305) (lf 138554572243056))) (node (node (lf 112711552966797) (lf 3355738132) (lf 4353927054535982366758) (lf 1695879)) (node (lf 47832447049751) (lf 112713432342661) (lf 132507057823917) (lf 138549740404776)) (node (lf 123705863954589) (lf 62128917192777) (lf 16980549845) (lf 13893173320)) (node (lf 8560118005452542083208) (lf 53332555702301) (lf 3326217) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 1062946280693907620) (lf 9371954918371161129118) (lf 3178801)) (node (lf 5436219409) (lf 12416516248) (lf 7584161893) (lf 10201096216)) (node (lf 828746454143238280) (lf 44535120437257) (lf 132507192058031) (lf 12214460470)) (node (lf 55528088969221) (lf 14698569875) (lf 8523849851) (lf 16913129596))) (node (node (lf 319495) (lf 16040583343) (lf 6778806307) (lf 3178833)) (node (lf 14161191059) (lf 69823350956079) (lf 132506789388489) (lf 10469507100)) (node (lf 87971467575436) (lf 1925325) (lf 141303419347177) (lf 14362001472)) (node (lf 30239724216359) (lf 1108007568553951430) (lf 141304358953151) (lf 125359358771296))) (node (node (lf 110512261111941) (lf 1080961229026295952) (lf 125909316706469) (lf 11274616839)) (node (lf 117108525703317) (lf 811075) (lf 68726792478821) (lf 11274813480)) (node (lf 12819095707) (lf 1062963875027648652) (lf 2023669) (lf 15033172035)) (node (lf 8486285992611741450374) (lf 794649) (lf 141304157569248) (lf 8486285992611741450374))) (node (node (lf 647185) (lf 531458844581576742) (lf 9076870068535266394310) (lf 14362402902)) (node (lf 118207768879251) (lf 125908377247941) (lf 139104127590605) (lf 1409091)) (node (lf 123705863938193) (lf 114912724066449) (lf 1040503) (lf 125357748158536)) (node (lf 11745468587) (lf 1826911) (lf 3260687) (lf 11745468587)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 53332689952801) (lf 3178821)) (node (lf 10805715081) (lf 12752142490) (lf 7047258153) (lf 13892780056)) (node (lf 10537361555) (lf 8560226109437932765320) (lf 140203773485231) (lf 123157516910646)) (node (lf 125905692565667) (lf 117112149942421) (lf 68727664902236) (lf 123159530176596))) (node (node (lf 1368199) (lf 35737416572945) (lf 15772459235) (lf 3277149)) (node (lf 1220629) (lf 12819292335) (lf 1080992019110461640) (lf 10469629980)) (node (lf 4228128799) (lf 1925315) (lf 8892402629997261095088) (lf 16107044928)) (node (lf 88859811084653856798556166) (lf 1108007568553853078) (lf 1153061708850118878) (lf 139653010145376))) (node (node (lf 110512261243017) (lf 3691405347) (lf 8707908163813707907236) (lf 12214919222)) (node (lf 954846693886673028) (lf 1859779) (lf 132507057873125) (lf 11274936360)) (node (lf 14966841503) (lf 778319) (lf 2023651) (lf 15436636262)) (node (lf 468400752277372936) (lf 14967070931) (lf 3227907) (lf 468400752277372936))) (node (node (lf 1302673) (lf 105015777091751) (lf 9076870068535266164902) (lf 15436144742)) (node (lf 118209782145171) (lf 8412670172896167502018) (lf 9298240007368016167116) (lf 1695916)) (node (lf 2617548835) (lf 132506252353737) (lf 8523800679) (lf 14227767375)) (node (lf 11745452195) (lf 69825364451415) (lf 3211543) (lf 11745452195))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16c24b7c6630e6616742e98945928a1f824b6c381084d25ae1bf842692cf259c4b4c3cd1129259e157857d12ca0f0c214873707ee102c48a8742928b019c4898963017e25124b2c3cd0e71258e09b829b042925861e183d10d45257e2ca81010511257601e803f0d16163c147495b801a00f4002803b01c204424acc0fd0771255e045895584c600f401f828492a7098c4a8c1fd0539253e1318892929b1a3c0ca86a6929706543e1460d83f2005a2f4c4ef08bd0cbe19785e90c19192e281852c8be317c403e4605879e0f343ba45f18be2192c30243bf86ce0d8c21643b9877215841df4949843a133410a49478b220c341df45f78c8e17da4a2c18d0fd11ca62bb872892870f341e886a492830654383493f84b21fd249ec3cd07861eaa49dc883043124e62bd857d0e391fde1c187f6926f019c0994877807a00ec32a88770ca1150e25885150a8524d60ca88a49267215c14e493185561ada497c8570545217e144828701f2217a496c5030b5d238e2bb88e292570da41b387190dc21e3c2e282af0fe924a62be872285970b24165808a88cb0e04216445f88ca156422f492786de14ca492c4b708b5233602b88cc922310f4488492381c60fdc1dd49218336247e0fc8214923b07e40c5491b823e04d248cc5570ab2072c28b8478915f155c2ac88ae922f155c2ac8515096211e248ac5970b61244e0338912912f15744498897122705cc09d45d98c96176400146238c92188a2f6c6490bd924462c5851508ed243e2ad85a4921b0ef41df8393082d242e15387428c6b18d41974909832a126c0f0490789a616a2482c25904f5240e2b083a083cf0a240f3828e90670a2c144823310650eae2b2848087470e8c2ad83aa9203017c19040e781ce03942f048ff832a1fa247ec4d308c523ee0ca87c68b1303a42c482788c2f0c242364247848e185c03e45f38be601f247cc30911ef10cc23448f580de086a479c07d0c6e192c2f848f189fa2352477c1cd050d23b6255845c91d703fc14547298afa1ca2318c631065d23a6219844e91cf03f41de449985c6126422a48e58362076a471c5790f99238607e82910511237e257845c91bb02fc09d48db818e09ba1aac3550275151625e854491b30714143463f85ee118a319c63f0bc70cbc2f1863291af06c423648d580de0872469c1fd0435234646181a503de11742308351004a0c023ffc1710ffd233e21e8591061a12b423e47f58b0e1fd20d7c48b0372076a0d5c1ab001206ba466c1a503dd232e0a985fd814a022a066c003019a176432585fc9193069c0cf8016918f0e3c1d448c5887a0bc42568460918715c40d282fd08c1230620288bf87260eda45ec25904f122ee1c783a091730ad42d8424d849a022a45bc6cf116b0a9c35b48b38b2e167a3eac5710fa922c626f843f08b522be0e6847c915b03641d348ab80aa0bcc190462d814a08ac04545db8bb618b419748a981fa0c341de48a78a0e0fec2a348a588661142451c24506e214ca450c313096a0c3a44fc29f07c2171a44ec4c90a4a08dc118829c91370c34421856508f916d6048808f05a105660ac83e1082d16ce10581f7027605cc0b6808a8a8f16d42a385b29133152c2a785b0912f15740338892912b05d439c4893911621c4045488b83ee222a441c1f711052246178845a911f141c296488d823e205a317c62f065d222e15f829c9113083c09b47e1858a1f82443c5cb110b102c2c685c2910704740454881833607a243fc1f9054521f606b887b8ade21e61c683a490ef05d4089487582420d0a439c26310e30474160829e8bd317a431a486f87f616c242ac29f0546054442a486d8492022a435c2c3051121a60e482bf0509219e2b283a490cb05d440d48638b9620aa430c1f1030207ca42fc1c90115217615386ac90b70a9c386485984a2068c0f9485784d609a400b4855845e022a429c19d03dd21461c6858d0779213e21e845a909b13e422e484b84a213cc2a24849839a07ba423c5150b81211614f855d0b49210e1868591077911d623a85c6908315c41788460907f0714132828a907b005c16c82db064120ee2be883984b209da146c563051920de0e28265050920d6114883382a2022a418c36306ca0c8a417c4f30b4520b61c783a4905715bc2d248198ae215942208819074d20a62c683ba904f1bd4128873e904b15b427c85a29047068c25d81ec9043034408b47518ea2005a40fc37f06452076219848708a5206e1bf842e9033034400b4817872202f240ac5cb0e71204e36e877709721de2408c1590251203e03e832f0be61934317480d871a0ef2405c43d095e11e2404c15707c9201e0dc846a900b0f2c3b94803871a0eda400c0d107220e923ffc17901151ff608e829e8ff7161c235855304f51fe6033821c8bf701f42f485fa8fef019c05547f5837209da284c5870a111fce12a805903e11fc602180aa8fdf134c2d347ed872e15aa2f0c00300fa177432685f28bbf000c2f085de8fd7038c13c47e984b209ba3f3c4eb0b411f96001832f0bbe192431847e3870a09542a145e7800617a42f347e1858e022a30bc5f10c96185a3efc29b04311f760bb816f01151f6e25981cd03e10cfe19f80168a1306e4235855304ed06ee0dd850908d51f663ec83c707a61dca3ecc7ab07921dd23ebc79d078e1e7a3eac2f10741) (ReplayFast.packedGroup 6 0x32c3f249ad85c6114a4d5c5030a5d21be2c0886e8c1b15fc30649a989e6169a4d3c049094e07821d5c3ab0781269637f870b09e22676005899c9347004c32649a1802a004c00586ba8b730ee41de85b90aca11da4cfc3b9077601041c98395002a0b724cec013002a190a4cdc565076d266600a80130ca91d5600a8754932f06dc0da80e6932b118422e83510601264e2c5851b08ed26460338214931f146c22184d090cf156443345bd885e16f42134957849e09244ab498d84c607e40cd81c50316157c145828701f20afc0458059049e07a24c5c0d101ea03cc088886900b2022a27fc2fd005e13fc10e498984d6254400949878f120f5c34f496784d6259a4c0c9810f11261634c83cb0cd9260e1eb87be93030f1c3c248059302201434d498187920f64351477593021a941ec877493030f5c1e9869a92ff0ee41dd8591062125f61358269067925ee3ae829e92f3047416082a092ef098c161829c92eb013c05548a18ae2118a079c26b072203cc09180bc8ed709a415147678aba15a41d447638d620654364475f84d60a8a23dc47b0abe11fa3aec12706791d663c081f903fa002c3aac0130ce51d462ae856904d21d3616c83a88e9707dc0fc862f01151d1610c821509c613bc00a800b03591cb639981fd00161ccc0fc81fd00261aea00bc683002d1c4e33c874a8df31a1c3a246998ca21a6236dc65f0e251aee331872c8ce719cc3a8466d8cee1be232dc67f0db5195632a86ba8c9b19f432646498d161922323c6590c8d190e32d86428c7b199c31e466586ca22821a1c66f06851876336861c85b7010416d431386ca0c4a187c365061d0c461b283108c5f19bc317430b86ba0b5418543438cca0d0a00ac0150685002e00583428027004c1a140178ec6005a3a5c759002d1d163b380168d331a6400b47138e26005a396c72d002d1be63aa80168db71d7c00b46bb8d76005a326c75d002d19263b580168c8f1b6c00b46438df2005a31ec745002d18be3a680168c3b1d2c00b433d867a005a16dc2db002d0b7616e801686670ccc00b42d985b2005a16fc2df002d184e30e86128c07187430145ef8c3a17ba03ec64300f9000e32180028c53190c31446278c8e18f2307c6490c1d188632486268bf3193431745dd8c9a17722fac64d0c4101f62fc807c8bcb17d403e40038bca000a22cc43d08b1217e148885e81cf00d407348d18016234244ec3691139206616f88189137164444d41bb8b0e06ea469c4e911a5229624388a491430b6c450488b84c6222a434c26310d1216625c8858838300dc0e041bd806e06f20dfc037037d100e1af840285d30b4c174404b8066012a185c03906150dce1ad837281e300d407849198966246249ec2c3126118b61b4862c918b15c446248cb86ce232a463c56f118d0c0616c830080c300ec030438786c60e1a082c03d0209040e01e810283af00fc0eb452386d2148a0eac03f03a91f5e49e87d6882f0d9c20b439985ba0e6217fc2d905fd0c0e16c8302860b0b64182452586d21492293c3690a4d10661b38418882b0d9c20a431385b60c4a187c2db061d0c4616d831082b30d9c0ac483586ce0d8c41a49738702022a4b8c50712c710cc23549338b220c3423b4901861a24022fbc5f700f924c62c785c691930e2c2aa4875863e1dba2eec5dd0005215e02781e887d7165c1f54835884e1e22306c5070b5d11662c9847908b215aa2cfc49f094a1f0a1f5c3eb0b3d16ce24f820985c61152103c207126102960528834840f183410380a50b66198c399894e840f24c439685b310ea254c39986630c1a081c09b81210686047c09d82630736215c06f802d129e02a41ab82090539215e331860d0e5a21d41038856912711040c548758c1a16cc33187330b3a0b0449d88749107154c228460d8c1a24ba23ac475051d183630685b31262098c331873302e6224a306c60d126121d61e687390cc61ccc16182bf05821744499808a8c1b198c399872d110621d439f85b30cc61ccc39682bf0582022c033860d1226258c26980bf019e0634464873b092e25be22888898aa609ba441c88312de215a43ac5b30cc61ccc396893111120afc160808b00ce183409b84f509c621d22d9c9310b6624ba4b5c0a906ad25a6127808a92cf047c14f492f87a21a522d9c711125e1cb433185b3040e25a44b34207840e25aa4b3c6630e5a215e42b813a9277094c125808a911322244414933879e10bc1c0872e8b6725a42d94857819e035400b8857123f07e414e488392ce1834441806b041624ca441c93b026d183603389130432033c06a860c8b67096433187330e5a247c441818d0b6609ba48fc6630e5a247a441c967110625be035820f1265220e09b88830429247e0338913017e033c06a87e9002e063448f488989ea138c1a1812111120a824b3c21d00ce259a2d9c0bf027616cc4b5c06b1265259e10e821711aa01ac0fb81f903fa215c045801706860474067894581e60e5c05e47f780b61fda497c945125e1c420fdc1fb031524be11486630e661cb4497808b00ce02941278913026e1b5c05f812105361fa40c6819504361cec27d84e7068524be0a88157026e081c035892e928b1c444b386630e6616744a2817502e61f842e949458e22259c331873312de251415787110afa16743a185d10b2e0f3c397896b07ee)) (q (ReplayFast.packedGroup 6 0x25ce1b08a468bc300dc2f043bf877e25ca4c5c29113150e1e0d2838687f30d7c1fc4935892224d22ecc2d30bb116e62c585b8931b16544da48d185222632419ca951065233646688d0933312bc4cc48f9890a23e2530c4f514c1297e2568a5e8ea309ac3a84857849e215a082c4bb0209299625d8a9294b3163452c48e78b2a239a476c43d11d9285e1348a16938310f44e042ed89da0bb24d2c9eb134923ae2ca88ea926712c449949ed89d629924dfc56d137d27ae27489ec93cf13944f549db93b6279a4c9c4431325267637f899c81e70344079466580821992189c04106250c460208310956f04ec09a806b023e1922554c79b00162aa24eac2a713aa1f4a55ac491156709040ed4ab183ee0a72244c433091226b24cac5570abe2652557c1fd05452ab600d80cc95570bc41d34aa98f3600540098648954f13a42d3497b80ca00bc1068356840b057c1ef8416824f049c1358011000e0d044bd820505450e1e25d82f5020a0e1c22f4a2d839a164c51648578342215a520c4d3148118862ca80b887f30fec1fc8620919b12ec4664aa58976116a516c4af14590c3e020830e9547098c0e482bf050d160624785070b012a8608f81388c2f1224219861682b70a2c0ad8286953f1ab41538694953b165c2d64a9b8586170254cc02503d12a5e1cc856a952b00f401f828a83e307ac01181f091b3093c02781a103e50c7e13288d8820b015c17a831e817302e40824a9380ae06940f94387869e0e1a548c5970c192a3e1868320840b08bc1024a8d8a321702545c433090a11424b8c57f12e12a261b483670b7d2a1e219848508d5055602f81f2820b05540824a85880e170a541c26503a20a2a540c1150042046253fc00903ad29f613282da94f7001c00881ac94f307ac05081ee92d308a44b44a7785560a943a048eb84ce23aa4ccc43d034a067416d847c851b1b044cc4285851a0a122c0c3090b020fec234854d0b5922e62bb88b894eb15bc50f45fd829a17f223fc591096a0c3423f4233845e08cc0c54a73872e02cc1f240c1832a0974060826e8aa315442274a7181ea2082537c90708a122261d083a50c3f0b8405f888908a517662ec861f05d12126148884894270c345094a6d852203e408c4a6b8236053c08b4a69851615a441448478b92162c423484b8b9e212a533c1910bbd2996255843d0ada116a278c4f10b5124ce28884431265298e288844308f1298612888d483c7078c18f4a5f887a233c11a893294bb00a42b8835306012446255891094b70c3450c4a59881617342df48918ae2224252bc5150b1616fc0af85c094ab09642c445e1836e06d42f0410388160edc1dc83950206056c2e145b9861a16e2529c2b50b0620e2528c0d7074524d626c8934949f065422a4a4d8482292e24d8a49832a076a523c50b0a0a203a522c021005607ba521c4850afe141c47b4971890a25c247cc5810a0e23e2520c2e1089d28fe132859303a20a3a51ec3bd076e05740588102947718342a6846894730ee41de890d0ad2057c4af49cb856e08f416844d589aa272a51bc38d074128d607183b894670bcc45649bb832a26ea253c36f094e14c2518c16705a1000e00182ac934f09044d34a2f833e069c19f4a2d887a11f2515c0e307ee25fa514c5690749289e08c811702e6038212ac22d04a928960cc826e9447259c37c891f84d2247a318c5830c6109560c28204849b0954126463184b20ad413c4621861618843184a2181ae0e9250fc3a1143b0e94016830292e710a4217840f12e5286e2a785ae9433165407e880c942f080c0c54a1584ca099c16c425f84be09842ee4a118ae20bc450884609427102c4014a118ab215941d34a0f8a3e1702506c1b903bd08d611a81d4941703fc1ca8842941315dc3df881b0ef9281e033813a940b1de43d888cf0f91280e0ed81b1050d10063188621101e10041854a018b2611140e8847893ff0fdc21349fd87b21dc2319c5050b5d0fd631983f48c6f18dc1b9443786b60d84296418f886e063a33dc78b0eb619ec40749fb84ee265c13c49f98882118a022c045032e07824e6c435139a27de26d85f891e714bc299822511e60dca4fac50309a127ce3cb80150016004c37c49f187ee0dac21347558f021d523f3c56d0fcd268e4f589a293df2684278873e93db13cc27e89e893d713ac27b89e98f2600540058013002d268e3e1878d09e2005400589a293b713cc4ed49e78e1613ac38349e5832a09ba4f1c2410de9278615e82bb0be5277e0ca896e831f063c228401d83b600740ef4815902a1d0a3ddc7bb0fa2173c3df47bb8b9617243dd49dd86b60d8429849db89f21f0a4ecc24105a1186e16e82df0ad5000e001861a9363164425689b093af1e1c2e7879093ab1c3c3e389d389f227462b685a88c831904201413f827e05042d849cf86c20d7c2d649cd886a115417285f893931b844e449cb89b618c24e4c00b002a004c32349c78c1e07024e2c5070afe16b221ac4d5086a11424e1c531083e151a492c50509aa14ba176c2ed1249270617684ad08b526fe27285a88eab002c3aa49a18e6626824ccc00b133126d64da83bc937b0adc15c85e4937710cc24584509373132429149b78e32005400580130db526d60808417076d26ce11981d693630c3421e88cf08ee08d429281d50992060422e49af8186) (q (ReplayFast.packedGroup 6 0x6340cd821101be1f143e3829d055e02941148257015204ec2d380bf0baa09bc4ff889881bf0d24252801f001e002443f81f9042608ec15682110336060c0c6852904d2037c3d48577053a0abc052822904ae02a4084801509a2140c2d7854f11ba09ba06fc349003e003c004887f03f2084c575823b055a08440cd8183031a14a4134817d07ba1f4c14e82a3014a08a40ab82570922023405480df002a134428186890ed21294294852f0a62136c553813b0baa02fc20d826f0aa6097422982e705c6177431c837281bf002400885a902760d5c2ad80df05c20c141e187b5115220743e643dd87ba0abc48f43dd8692129411d82ad031a08cc0f082110336060c29482d10b6a05841ee850307e9107e3f488bd083b032c061813d0bc10fd610981f9001e002443f8269053a08a412b80a909a2042400a43dd93ba10d42bb852f157216bc4e184db0a9a166c22982d305c6176c31b4349803e003c004887f03f2084c575823b055a08440cd8183031a14a4134817d0dbe1b6432b86e90dc61bc424b8577053a0abc052822904ae10d40548109002a1344281852f0b5e136c2a7859b135e09ba156c233001e002443f81f904262bac134821b09a62b843e287d3055a1bbc3e4811d05450ab62bb84970eca1e5434285330a5e142c28387cb088a062c0d881d103be00743938093056a09dc13e82d104be04f42f942338a52003c004887f03f2084c57582690e821d0c39d829d05460abc0ab87c90dae2b8410c823b014a08a412b80a9092e15dc39587310256065421a8109002a08cc22389f4846714bc2d784db0b36178c30c82ac82130d5c30f813a803f003c004887f03f2084c575826902fa04ac1cd8969090a11144a5886d123e0abc524818b031a08cc10c874509a6007c3e287cf093e04243e985770b7a293c2a68741062f16c412082d1149607842998095027e0c5c1a2841f11e5042624f87650d0a25dc3a08727048215f43f482d1117a078405681091559007e007800910fe07e41098485129608cc3a28aed001e002443f81f904262bac242894b10da08cc3a2891f0432134c2cf82af073604ac00f85970aee0a9c4598915139e16bc28283dd0432134c395873b149e0d2420e83f4803f12144a5821310da003c13481f9001221fc575891f088a29240c5818d04661d1410c84d30b3e0abc1cd817d0256242c4bb87e1011a149c15386610e621cac388857d04b21fa445e8a4f015a007c4fd80cc846709a40fc84851492247c4a5821310da003c004887f15d602943b58157127608cc2cf813b088a062c0c680bf0a4e25bc26c8aec8467003c48f8229042602943b58157011602a449d81f904760abc4b4874115ca25dc2e8813b01ae08cc21787bc95cb25a40fc800f123e084c052848504d21114524818b031a1c9c46e87e89493247c242894b042621b44b4800f001221fc0fc8aeb0362060410a823b0ed6055c49d8a490f8a292c3e74a498a4e127c5244ae3854e1c42109c213123d252e0e3891c90db25a457b47c9801e2484127886c890b121448f45bd84320854269818d08a1121610989691296003c004887f03f22bac2428219042a1d14269818d0f911216242800f12d20294114876b02ae264404580a90bae16f42e849698ade2b8a4a5c213001e2484127822915ca1daa242c213001e1dac0ab848512d22482242c2131056003c004887f03f22bac2428af7032a2b9a49ac94b0dd91216109882b1322003c004887f03f22bac49a848515da1f3a242c00f001221fc0fc821315d61214573c7c50a4f0a9c39d4485801e002443f81f904262bac3b5899109a608640ab8229011602a410d8183090a0abc26c86ef0f9610cc49f84530e4e0b844bb852709a20d5c00a493590561f2615787c9058624d437486ed15161baa49acae715d224d439f4ae795ce1bba3e4caf915f61f0c45287c895f72bcc548890a95f31f3c3e28a8b0f952bde3778af5854e1b5a579c2a70e792bc648587d295df27643e74aed854e1cfa49ac73d126a1cea573c7410f9e09045734aeb833e1f0410d4ae995d20a9c37782410f9d2ba61538ae78dde1c9c3e281af0f95264613481f9053a0a8c0ab8213001e002443f893b13221d1231fc19f09f618fa437c59710dd08ce11982d08ed707e43b547c189ce1f02119c16710b9084e0fc800f001221fc134806f00ce00543f084470ed6055c4a782cd046608dc10984d0932307e4007800910fe09a40cd8921132201bc00a84470ed608cc572c15701152b8e007800910fe16a4570c4fd09d200523a2c21909ea1d123e0c4fb0029124611482cc890b121456f87c109221f0a56fc48b09361f22242c6e90dda12143754add85d60e8256dc1350272026c039487f824225f443f4ad985fa1d9a56bc2af12292b56090813695a7047409a4ad180d60872567c4df08b92b360fb82149597048414f4ac9899a0a72563c06302752b163e382b50e412b0e27684df13e52b0620584288be317c40b5491d84d211140cd891c957f13d427189f2957b048409c451183fa138c28884d0957704841f24ab9892e14c2479c03711e5100616a840089ff0be427f498b801a262a1fcc2d507f1234600788d0915316544544127801a049a50bc447142d2a4e01f804108f5291e1b2836908f523ce4ee88f288030d7c20049b584b2236a27fc02909fd) (ReplayFast.packedGroup 6 0x1e3c452850703222a1c29781bd048a183c4de433187661e5c21a856f120e1bfc1e0876f09460d9421a873306621e241b782cf0a650cc61d9879706c60d9c21285cb0f360ad4198871886cb0ecc3cb84350ade1ccc1e086ff054a1b042d489d309a61e3424b84990e32096413c80e306ca1e14074869f07560f243b743ab8756294424882e1096a10b21b2c36506ce0ee224cc3c107661e5c39986ff086a274c3c684970ade16a4269882b0a5219ac1b1836706d224f43cd85d506620c54213816105a2272c122834b0f1e18342838a43086616642cd85470a5a113c1a2840086970eac25a834a866312643c2836906ce24f43cd83b30f2e0cc44e9878d07560f041b2876f11f21e3c0e685930902159453a44c58b2a098c47044358e660a94360878107a20f3441a869f02ea1e22216c8e90f1d0fd612282d087bb0eac1b28363097610b20f1c3ab095e291c1b2836305e2078c46243ab80361b821a5c01b0dc20734523401b8766006a19dc06b02710ce61708454810f0d9c1b485770afa0fd43cd4083850e1884142401b8e66006c38c834b098a0abc293869f04c60a7419c833b06621bfc2f6866f010e020c0ba896703821d2a1a5c01b0e32149c1e089d902c20d8c1b3842681130d9c1b48930803709c43cb81d904b2006c3c480890f36172c1ee4089878215f412c827104820ce4044808706760cc42d582b5059a0eac16882a50d3e058437f828d123e259c31781c180d6035409d401b8f2e0d2c1e0857d04821d241ac819511fe292c48481af00361e3c2b9879b0b1610d44ec81c1117915ce1e088ff0482242400d8a4b0e920d6415a863105a207062da80ad02c617820c7c18f038107560c281d487570eac2c487848a7306540f043c187820ecc3cb443586ce0da421a441f81ea0a2a1e0c3c10ae61e4c1b183690a7e08ec1b286ff04a21b842d485590aae15b42b784770f1a1e043c7849f032a20740f082e105c6010c43a43c187661e5c1e085730f26173c2d343c18f261ccc1d98797083e1c642dd8539078116ee1b38369055e0ad43cd85c90b890f0634f82590f2616ec2b988bd0b12038c3c283c10b5118662b785a88a730ecc3cb85730b4e0cc419c833b0e661e4c1d98797054a0a3437f841f0e3215cc04480870a7217243cd82cd0c62038c4b3891f0c5e01ac06a821d0342008c1498116883f1e4c3cb8573083e26042d483650672156c4c645ed854a0a3220fc58f083d179602585ed0bc9149e293898689330d941b3849887bb0f7449545e3933612020b4c1690bf5176e0dc82328b7b068456843c186ca0d9c2ab855b07810eae1b2836706d21fd413b82790f1e06c407183aa898b0d941b383cb07a21312293c36506ce149a2b9c6ff0e661e4c19c85728b7715d42bb841f0f35040e2c681028ae727ac1538abe8a4f25644c041dd832a0772262c7850f0212662ca88028923017c4184485855e21ba21ac2af0b8d10b6178831a883f1724544441d8b560b321fac93d0e31039613080e504f50f762c58a8887670a9c39943ab8b220eaa1a5c78d0ada16a41a4c4f90dfd0c5e0ad8aa301150c160b082d084fb047409b427583722ad2119c27d0a9609d2108c0a1054e007c05082070e69037e4a580a115ea07e4007800910fe084c57580a10a4e07e44bc800f060a24ec0508aed0142167400f800f001221fc0fc821315d609a422281d10316164c18282110ae60c5c4bc893b047625dc008823301be12041868a96862f07e44bc800f060a24ec134844503a2062c108823b003e002443f821315d606342c98977129602842ce85d10ae6130c500847d0456037c316830f04ae02a42b583b3085a0d2457684d904660c5a1a4c7a1079a1eda182c26903f225dc4a5800f001221fc1098aeb04321d1418284c3113a280218bc6e90dc61bb424c86dc860b003c004887f03f209a422281d11296084c3a282190b2625dc050859d003e2bac2b98305061a2274240430584d211142c9801f001e002443f8011152d0ab6371849f0f4108ce24d84d9135613420bec5530a9209da084c9230b61037e11585248143003c004887f01be02845708abf0f9d028606f823303f2003c10982190436066c0c1818d003e002443f8aeb04d205f414e8991055e029411486ed0f221a043b087a504ae167c05080a9055a25dc3e885770212005426284d10a0616bc2a7854d0b3609bc22884530196030c1a587e4855b1c94149857d0fd202fc06383050d5508ce007800910fe07e41098aeb13221f0a06fc01f001e002443f81f904262bac13480df12ee0a7415782c70fc21f2404682330f8a1ba43c5875b0e761e843908ae1048215f410d818d117a20e4168841d0fd108ce00780df04d207e414e87e104260b1c3e482af12ee007c004887f04662b8410d8219031a060c05280a905590c1608880e311790ab624b8109002a13442dd85a68467125c04681f90f4e1e543b287410dde1c9c120857d05a2058411982ad0436063420f81da855b07e413484d3042206540ed8451036210c40c5423384320854269818d0a6607841b587f081bf003c004887f03f2084c575817d0466037c4908219042a134c570818d0d0a1e543e287d30dde125c2bb824103c2076c2de8a8b149e14cc297854d062e024c28582b5138e26f206fc529001e002443f81f904262bac134823b055a)))) (q (q (ReplayFast.packedGroup 6 0x1a624c1c173011526060058013002a19324bcc1fd131d25d638284e911451f6e12687da8fef073414882cb0116159c290810084a7094c0b987f68a7714ec054853c865f0cbc0b5466f83a211f2165ca95059619ba429c1c510a524a60d280630061220602d878090bf016c045478182e6046a3b7c241094d07c60298291039a0a1414581f1148a0294088466580a62a0408b80a5005607a2250c549094115ce06786ba89430b8c250845288e71c3c0b9861e86f7244c30f410387a227f2080c4810cca11e205cc0b9020215e449441018172238c4a087810af2078c2dd40b9820202e42be854a8173040439487810206041c2ba85cb0afa02e4388840b054a16fc35a86f30a3616942d3855b09fa2aec4db41018f02040c2bb81070aea217c57880b90586098c4ae849b06ee04044ab840b0b8e146c29085f506f60a9c103437b86ee126c1318a230c3e0a7c035804f049e0484055837b13e504061c6876f0816200c1c68573039a25fc07f810108e6171c16482cb050217d41278857084e0b6c051888088e71484239808b0bea093c213802101460b6c0cd81ec90bf1e040818577020e25d42e5885f017125d63458743054a1b44387894b0c3e05dc1278067026e048408f8649034225d4469837b15511e062be85790f02040c2bb83d70f721c7c39c82a5054e1b1c3de87050586098c4b3894b053e254c4ae871312d3187c09081a1049e23c400549578e6a253e15387a6928315e42bd87ae83e3159c0e6847d03e223422b9c1cd071a1244505830d096a1dbc1db847d132610442b384450c3615cc005493b876a24f205cc57b0af202e2491c38d0e4e1ad4379856f0b5213f42748923136d24c61618263051d02e62ba89390f5e0734161826301720a7a495c1c90115249e17b84609247104455d414f826a04e40a7809b02f502e605c828e921b149424048fb871a2b72470c3950ad523762b588d184ce29f245bc4fd0b4d0f062b7838d078122be0058013002a19b2451c0130016005438948978952127c3bb4885801606a243fc51100150bde17e82f710eb0d0c437c013002a0b62436c013002a002c32d436d85e227b418b87b083c7172c42f41038af615e40f1836d0aea0f441ec81030e7a1cdc39a8a130e5d040e0f1836d054e0f641e881030ee2218c3bd410387a215ec2bc81070aea0a9443685cb10de040c43187a290df20ac3ce486d8f4e1f2c50987b290d7098c435485f8586221242ac2a50d9520d6390883393a61bca1dfc51514b1040e2e5888508160c344a38803020600f416483bf0d8520c62b685a48fff02c406e41e383c60f5c39c87dd0f3e031c37387f107661eda3f8c9d30e091e4e4e986f487ab06c452641e383c60f5457b46ef854e1bba1eac54907aa1fc439d8195093e1e4a3f8c1e307ae1f7615387bc8f930bcc1d143d583c60f543c7c7bd054e1ce21eac5710afa15ec2bc857507aa1cf439b8711087a1e3a1eac5790b761f242b8857d0af615d421e83d5071a1f723f0c0db07511f763c6854a8f9315ec15383170f651f0617980db07451dd6161884683c7078c3ba479b8e7e13844f747978b9216923c9c3b30ed2114a3bac1070ee91e3e1c6878d84c615aa3c4c5a913a6134c49386fa8f0b12a4252877887ab0f543b941e383c60f5c37341e383c60e342b7831707ae1edc0ca83c083c715bc2a485790af61ebc0f187ad032a127c53741e3889212b421e81e311210db62bb87430de20db43c287a886db15dc57885770af61ed41c688e30e521a2c2ba856f10f628dc21680bf142a15ac1b6843d11f51e162bb80c7076627523c0c57713051dbe01e804107790efe2fa83be8ed713241a14769817e10d23b0c43d034611823adc51508f11d2e1c789c88e9325043694317871a1f5200dc01b062d084600d821081bf006c06f474580362b82399c01b0f811c6600d87448143006c050401f8036007a109c01b042517f600d85fc8dff006c51c424d80360932005c01b0015004e00d80128dc3006c4c546d98036255a360c01b11a11a7e00d899e802b006c00a40a580360292165c01b05951a2600d87e08cdf006c42f466b803624ea31cc01b106518de00d890c8c5f006c44b462d80361ffa310c01b10a9187e00d894e8117006c04545f580361f722f6c43d09de22422ddcaf30f9515ce02b82ef151d152e57187268a4f05641dd437790b61bd2028c05105de0ddc192451181b60be41d1449b94ee22da24cc01b12a62624005861a804306840f6802500420e8a248c4b5061a22ba21ac2e1074510b61d0802d07490f76483844e8783152c1d280bf04dd0ece2a589e487570e4c55d436d8a9609ba1b4c49b08a10d9e2b883a486cb12c41bf831a86c7276c38684ef0f9d0d662ea85a68697110c2884349808220f2198c70113a61e820f1c7ad09f21c0a044c9db0b51021e131828a8037021c21a833101120ecc3cb856f003616a2044c3c1091a125c3c781e30f19006e269801b0f120cc418a836507661e5c21a856f07361ccc1e088a3069614bc299822706da02241a4878c8113134c39982af07820ecc3cb85290cd60d641b383690b4a175404485c70e32162c159878f0be6229421985f503320ba4227434b859e1cca00dc33106ca10d439983c107661e5c00d866b06b20d8c1b383dd084a1e342e584970f360ad415b87190696) (ReplayFast.packedGroup 6 0x18a63148610917f187c00680050cd922b615286c3111b1fdc359476f8ede1692419c6c913a61aca242c0d70766098c00f89130c3e00f4002803f0d0e19b4242828e905301ac33947f78ade1dd6415876f8b5213cc2ea472381ae104a372c593150519be036813a8b8f0a9c37c457593da13ac180802f11d915262c98263152a187a293c0cf01aa1be2250c0cf01aa19b2209c0cf01aa19ca1d9c26301ea223217dc173158d0b260f188710115078e2c981d3057e0a3a05cc267072a03fc29380bc80c711143374043808625042bc857d0e4602e435480fd11c615d4031829110d5018e02185790e7a010c2bc89410afa1c8c05c86a901fa238c2bb8575054a1b2c16182631262257438482110c3e02040eb40438afa010c05c86930766078c2a540438766010c2ba8063039a0b2420582fb01fa0a4453442fb81721a542a48a9e8593010c1d9857b05f61cda031c3b300c6010c2be857b017215d434786e501fa102c16484a108261b5a2dcc11f01790ece2be85c70eea1dbc1d980fd0b72262a1d9c3b301722a7a3bac3b300c62bda3b7c57b07661ecc36ac2a70e6d0ece1d9857d0b8f15d4021893900c61b5405c86930b8e1c541e9871e8b8f0c3402f84b51202264c191834d136e104445f45b98586010a1d9c043058616e42e380fd00c615dc4c58a3f0dae0a9435886d304c6259c4ae83b30c8d171e2dc8043058615ec03186e5039a0a4402185751316255418f80f501f219b43fb88570e0516e605c86950a93010c16180b900c61a3c2bb82a50d1a1a44131894b12a6259c4ae829f12d21a62261c1c10db511d6035813a8783002c00a89868767187c06a891285f715ec15383b30f65018e021857d0af615d403182fb07821cdc388840b01fa20a41dc8569058611d21e0c063008615f41e0841309850b2629082c90b8d104e209854a898715ec23944a18816172c1dc80410c5a2b021e0c06305f6078e02185cb0afa15d41d9840b0b7e14840f1865f0c5a10a21d9c5cb0af615d449c8703154e0b0c2d38a8509fa22ba17dc063008615f42bd857707661cdc38880fd05f61c4424d83770586098c108895d12ce22b435d42fb85f60ecc39d81950e720f041eac3cd0e690f062bd83c10e6d0ece2be83b30a960ecc1ea80630086104e07e82a711b90ece20983d505f6018c0ec80430afa152426187210cbe0a4c24f8195076602fc06486b508a2128426987150de6220434485a90aba0a7414f81f7023a022a261c0fd008616742bb857509860f3438282c304c602844ae8967115a1c4a261c2a503b21b243b182c31262127c42381b115661b3224cc0d50e51104e031857d08260a9c4ab854b09360ddc34380d706f5104e2ce83d505f6018c021857d054a126420989230e3512663cf887d0d8d104e03182a50086104c24c87750d99126607e8575106600fc49844138aea15dc0218063054a104c24c80fd03b214a4120876f0986140c54988330d9216e4525483390fa1e8438083b3017e0dea24cc77110fa1af2209c59d061a22a450c85690ab60e4c36187010b520b0c05084fd12ba12621eac2fb00c6010c2bd857712721eb4209879d076602fc06486c507aa1c0a239c2a70f65104e49c80430af615dc15286c50e06035c1eac2c304c625741bd42fb87aa25942be82fb1066152a028c0fd061a22a450584ad119e251c4c98393007e074c0e8841305ba022c028800a85f7018c17d80fd00860a9c23988dd89360ddc34382c3144622b630f878981aa0134394c173022511ce1538449008615b43f884730e520d8c2d447298ada090425287888b7306c449844738ada03f425685b90b490bee2bd82fb0e6d0f56031857d0af615d41ea87370e221ca439a43d588920f54239833112ad11ce21e80430afa15d42b884728e530e343948571087a237450c47298ae222b2239c38d054e0a942b5826312450f562bd82fb854e1ecc4e9870280c702e403186a7017215f434981d9052e1a540218575153e0b0c1318847050e0f5435541f18b962092031c0b90d2a076414b80b90afa1a4c2bd86a3008615d403186ab0a2a244449d886a80c702e42be86930af61a8c02185770aea090425282a50d1a0b0c131886b12ba0a1c4af80ff0362074c0e881db01161a640c680630d22254c14f8121001613ec17d896b11a9010e2bb874300861a2c05c86af0e520a9423986d0808715dc2bd87b501721abc394857500861f440f888e10de107c607e868b0522073425981f1132123862bb8af10aee23843e3819500861f444c4857b0f6a0f043d484a10b9e106c50449898aee02e4357857b0f6a1ca407e868b0aea26243788291039a12cc0f8898e931315dc3a18af10aee1f1c0ca868b01721abc39489890f520ecc06486d109421df4387825384a6187a4c4c5770af61ed405c86af10fa0a9436848e18aee010c3e885770af61ed43948575131a13ac2b688e111da067c38748e1887a1a2c27589ed0ada23b40178649142a2382021c5770e8602e4357857b0f6a1ca407e85751312010c3788291039a2a044c8c8eb0516099432440438aee1f1c1208042931f1bfc468828a931b15dc578498b8522073414240438aee02e4357857b0f6a1ca407e83b3017e044c0218908915b0bf44564989889215dc4ea87428a870e0c2a148a185fa069c450484d8ada068c42649878026)) (q (ReplayFast.packedGroup 6 0xbc425d832081bf038427880de81c3037c2b08a210b2a1f5a06fc0e10766001c14880e101fa021c0d880df00120c1c0c1c07f10a90386003818300be0a4410281e305021f5c06b888114d6267a06fc0070522081406f818301c20c4c05b805f052212ec429832306420bd441e8a1501ea0464053863881c30a443948085016f0a9436440858522017c07e8119040a021405280b714ca20840c340858522017c07e811905120a142b4808503920eec4658a64816f12ec148805f01fa046413184c50c7202940538a6503e60c940708457016e15aa0c1c00705220c4400487d881bf001c14882050306017c0f181cf01be0a0614880fd0e52002441f80d505b5073e148805f03c612ec429883d039e03541898a6b070d081601e803f010d078e07a80cf022d073e394800901aa033c1a44183800e0a44188800912d6037e1e387ac80b70e0c191400981fa1bfa003c05b000e002436b80df0e7a060c35b81cf03af0aac3a041cf890a15bc1318593071a296c109872f087a12a439d81951111060e39e85930306238c52d818987a61cba0c1c0d704c6164c331856f14a223842d488710b4a0e940b98351011617541c789a103a614dc53140df800e0f5204cc3e30731001e003809901730a944d782a711cd026605c80070132035c1d940b9800e00242ca80fd0132035c06c80d1101a0e3404282db0426111442a40998b3a001c1e682a50d86104c0508700800f0a941e380070d8a126c43d806080d3081414f4061879a1b0a003c263001201a42ce800710e201843d78593152a0a0c07a870304c6018430f81890f0101a6239859501fa02e42dd826303c6216c15380df0d0e1be403587890116013608e8986800f01343d787030b3a037c003803d01ea187c17d866c800f222c06f826310e2001c336800d126e05cc164400784c6001c00282c903121262026c26310e216742ca80fd0172075c31b81e30082022c0b981130132013409982db02b228fc05083bb0ab601a2004c00900b71ce402d82a50d8e26dc108870480b70a9436387050cf20dea004c183090a0a040c1805b08ce165407e86ff062203f42ca866308ce098c043898d0512004400481cf0582022c42f811902e603840c3849a8e53165407e86ff00c2045c39483108503060c02d826300c212120c1c74b0306035c24d81830e960364068805b030e0e6c14041878ade098c2ca80fd071a021c54a861b030e084a457c2f1096e0c6a0c1c05b0306098c0308185878e11ca0c1c74b115e060c0c248af80b6098c030874b092a0f1c4af856f14a225ac2d482e10f5a229e2698a4e8e97119c02d87d704c6165407e86ff152a263404382890622004400481cf0582022c42f8a268e530154468428384c6045c08a893b013e022a0c4c61f0142013433640618b2a03f408b8115013e18e202dc3cd00b61cd4030810d01ae036406886bb093615bc0c487370dea247c15788a70b5213cc39f418984ca16541c683bb042605640c482a280c3016c1418a7708ce1adc0308485878e1cda030c0fd00c10a0e02d86d7079a1cd42b785a912d6134c4dd873a842715bc2b541838ade294441585a9074a175427083510e95016e1e6805b021a060c24d818304260a060c1895f054a0fec49186c30ade03640688655123e0abc4d9421384c6165415286b30d860364068838d0caa0eec0fc81590545060e06b841304221c0202dc3cd00b603f414082830766084c0c1885a8427098c14f829d02420f1c3eb87d914a215bc17585a9099a22ba02dc05b0936016c1e6821307670f1c4af4213854a21ec361405b879a119c02d846710b601844ab81830aae15841d24183890a255a030c59500c2060c2ca82c10e52010431b405b878e075c3eb88bf0fb20ecc528811305e60bac09d805b0cda084c03941d784c621c42ca80610c6e075c020872891cf149c108885a8307098c0c1472985820afc045885f0e5122fe0b98703042222fa042c56911a2239a03fc433090e11b2030c0fd0b2a0c444738637077215a4042807f02da0814089828f14fe01824eac19b03d2272e124824f0115271e06a80cf0cb5270e0e481e8870f0bd44948387049a29924dbc0d5019e1c4a4d9c5470a0e0a942d486cd09e61aca3a6c2dd0e99044602c8173022126be15386ce930705b44c149ad854e1a1a4d5c29f053a04840ff8201115e19bc336499f9546022a278c4f11245266e3608702925725544958284932310cc4d6498f89de19ac10e498d84c6021c4d9828883af098c0eb49898d0e1c34108852706f511d623a86f8930f05b4099496b8ada16a42d284eb0ba925a63878211156d080e15286c6811f023c2f841d78406075a0c1c18303ad22b61cd88ac92cb1b2c18486bc92bf0a94362495d855e0a7c090899c89e3155c3b74203853e060c14e81210aae080c00a85a509e217524a0c00d000a191a49dc2bf050a08b414e485f8076217a49bc00d023e24dc045427f89d612dc22e4185854a1ac20c1c28f030a0a72034c871001e165413f82bf0116060c50b8135024201a409d41838356060c2b58393027626fc034c069002924e627e85a892470a9435941d7851e0a7411681d6923b08dc0804911852207342c982a50d66098c043891d152a006c07a88570ca9238e242837691c315bc41581350baa16a4090879b8a521e6a46ec7f70e09) (q (ReplayFast.packedGroup 6 0x1c0e7434992f61fe2177c937027601ac34c41cf87ae250c3504109855e0b3c5014007800e0424578415981b22062088c05f05de00c2084c109000e1fdc3874109800e1efc00fc3cd0f51001e00f80070f1d021e2838a3a80c3066c0e381ec800f007c46e801f010e1ce4101801f000e0184382805f070e08444db8713034201ac469803105de2af44514087800e007c39c8061054a1b1c3828387042226dc38980530342274c035803105fe0d445308358803f001c0438711022205641e38737003e0abc3a082ab0d6e14442ae85370de9007e39b838d0e82165c00f85570211007e12c87410e6e0e340e78a3306ee007c28741cf8cc6073a0c2c56f1059056604382fb0221021e1a481850222001c1a480610a960e34153849b06ee1a1c06b8211010e1be402981a100d600c4179863101c625fc0ac81388a1b1c9438e85810e29104e50e8a3686930444152888d10fa0f1c2b787750e05044608883cd12ad044e090833a8223018408883cd0e6a0f1c3ce82b50b3a18c415280e30d860d2438080a10ce6104c0028053034201ac3c4811302c205b4168808b04762b32263c50d098d15ce24388f685cf032c512418386c20d7c2a34111800e1c4432f859d00c20a9435a86f301420e1c36d81a101aa01ac09d891302da022c034c2491599018603087390fba01a403088dc80d3018439c87dd00c21b9c003871f0e0a01a405f89d311fe1eda034c061000e1c7c3738739056a1e7c49f87b905261d5c3c381830f6e06543f480cb0c62044407187ab00d218120c1c0610fe1021606880848213042445e40cd888e0b9a030c0cd03060184287c1d70d6d018603080cd05f5060e00380cd00c2143c24286d70e220e343a08183055e14442ae83770a6f0a7414f801f03fa048443f4511871a28820c1c2590cc6073c49f81830e79007e1a4801f0d75143e2b78a21071e15bc2d285a90f361752278c01f0ad20e3c1c882dd053a14440fe800a893315a41c78391076607f42d484fd05190ece14e83b305450ff64ce89bf0e0d0d9e22282e784d2084a0e7c279145624520c1c843061a073a066c0cd030a01840c187f70da5060e03088ad00c20334173896b14a21fdc17087070e061d2424f83fb03050b9e00382e6819b001c03083fd0dde0e342a58367054e0a94367839b020e1d94342870d0f8a06543f48349003e18c452986f9015a06d400c80cc86cf0d9c22bc0d709350ff6030887d11590026283800887c7151c2d8859b12e50ece0ab8128873309ac3f64387819e09ac08f8967054607dc0a88134846709ac08f8aaf0025018603083d4832f06e424a846f0ff60c1c51a41878372258a05cca1b04ed018615280b900c1012e0cb8186803b007402541cf81c608ca088c259056a18c407180ef022a073c0b0823f05a102e63eb81110dde04441c3800701720f341cc40b985260ad415386310d0e1c340718211069202e437c811500d6069c0b0816d131e2bba088c111079a1b8a088c387000e0eb408383cd07a61dc408887a3073209fe2b6827e8467164411982790362153c44c85af07ee140c2f14069928e210c0ac856900d10cee06a833a87330ad418181070e9e1e843188839069223fc0da8701015a033410880190ce50e1e00383cd0e3509fe1868591095a10f44d8823504fd0d26067808682d306340d7416382c605a2181c035006e08ca17dc56f0ede1bd217ac02906050b9e2b7876f0de50b2606a80cf0c8d0a0e06a8572810f09ac07b808682a30544166425f824204d211ac47d08ee060411a41f3812a17c20e7c27704f203b42f0418785ce114a0c1c4530a9a22e20bec70705c61bea088c495056a06e43fa85db0a1205f42368261113200d41b0850f05aa0ff407885ff0c02097c2fb823f0039021e1ca85b8800f001c38780870fee2bc2043c007010e1ea206fc5eb0095021e00383cd0f7d0026235854d1389001e0038009022219e406f81870e7224440e685930cf20a44043818301f226dc4ea8704830f07342c986790522014c02c818701ea03e4389808b03e60c7a0c3c5930dca0a2c1338712830719e41488a6b0505044600487390fba002408886c7054a1ce2088c0090cf2001c14881830fae1f642b780d700be22045108a6b0116158455140878cf20a4408b8119136e05cc0b68837057e022a004c0070012044433180870936001c24281838b2a061a088c0070522060c2c9820501be073c3eb85930522035c08880f90fb222044cf41838012060c0c24283823605cc4cf411181ae0a4408b81150222014c31c855d0ad228541d34183800e16540c3849a816f208406c82da8013001c05b86630012021e06f84848013001c0048484810b036435d407f8ade2882004c73d052216543948009030e0c4403f856f07a901fe148859501fa021c0d88009060e021403f873a816f060c0e780b6850307342c984af133221220f9c4451239073e48880068307001c05b82910b26081406f81830522164c10280df039a15642ae810102b60a1c11b808b00b21f6c44e8358830707342c982910fae035c51088670ad204040ad8287046e022c02c878081bf07342c9829101fa0024475898b107e199416d40b781be15b42b785570aba001c14881cf016e1f5c07e800905160c1c0d88182839f037c2b78557000e1f5c0c3c2910e52033c14040e180be) (ReplayFast.packedGroup 6 0x1c1a094c69113a62532087c13d027e153c13c410d88ea0a9401980370cba129406f88348173142c0db80b8821305140a1889904f1028617284db0aa1021e28383b10c19020e2578128806714a423a803701060a94019829103b216ac0a080a1048a08f404381090d82222c0868873021e164c0e68549040a033c06a82df05b60cfc486410d92221b2a043c2710a0e021c2a3830704da0fdc4ac810d0c590286287847501060a9401980370282028416841418522123424b84a3021a1c1c37d86b30e12017c0f18280814305841318291083614a42d5839b012a028443981090422222c0878593039a1524102828b0036215c06780fd05be0cfc2928100821f19fc04589c71225042613182910e12164c0e68639051502560c185070c1a14c429785ff0a8e16642cd8347012a050419740a184c60a44359810f12b61b2c4a5888b0582022c2c981cd10ae0a2c07a865480670a94041852908ea143c1318033094a123424b84a306021ac432c86eb0dd21b7416082bf02ea164c2b6843d011626fc0c7856b070227241ef8426810714a423a85ab0142123424b8109010502862948475054a1a342878271006e16ac15b81d9014208ec122823d0d22222c4e986a704da1aa40e683af05de153c1378961079e063434d82170a4a11fa1d7c5af0a060eba177c0bf05de21dc2fa43af879e1a6c23f896084db141c219860d010e25c42a385990b360ebc13684510912136c20043af8a9e09bc0c883af079e06f4314830a832f161c0cb42ef84220bba104c49d0411006e131801a830f161c0c342cb8b1e0b2a2d9c4b512010bd62b882f4869f0d3c2d34401807210020f9c35b03e500262bf8008810f15fc043401b952a006a245c0050bd5061e24581868b0b003c4ea45758ada15d2165c2910595144602789288923010c482446582f2119222cc5850c2d11062c7878c87eb12bc3b04363895617b217ac4410c7d0b5e02188bc839f106c0e742d38b1e24c2167c58f10d5018e2c98062859311241b142b989e62afa116c4eb158507561a982f4836708b40ea40a18d1a1a4428782d102c214dc05086a9079e12444b040a18a0e14c44f8854680670a9423a80370b3a0adc01981b3021a037c35880a11282187c1648912821b167441980a113a6043430f8913019e1a1a086c00d0219037e0ca80df05a60b5c22941b38a1e11d401b82a5056e00cc13185ab0d661b4c37b81750482037c19487070682097c0938acb024215b406a82bf054616a4321852504aa134c22082b90a5d037e12082d10306143c20d8195149624242da82cf04de0b9c06181b3027e15342cd8453139a0b8c06f42cf8a9e154c12e813f009606ca15cc5070e12164c5008459090212b41c9830e856f1674287841b0c9e1a74346868f04820b440b08691111602844e982ef0d4e253405f890904de16d42a785af027e142c2f84129887a2132041c4a50d1d00de28782af056a0a9401b86930d6a05d43798967123e130a01bc037054a020c23a410984c61444353889d13a1020e15782630a1e020c14884c512aa0e5c087896710e204a436c810882530abc1e183f4821f098c148839712aa131435986cb0d8a20cc52185df12c9020e131868d0d22259c565891f12a61a641e08005034213f4041861e821305d436089d30c3e016448980670156035425083810cb6193447c863c8107093c46a4037854a0abc23a8263006e1a3c35886d31596259c3044037855e098c1808033053e0b3c0418037011a04244198acb12ce0ca448f89d30c3e0436002864c821302341678263055e06544848a4b012606c429984d30b52155c084828f007a03f407c80f5021e04341e1808b1356257a01bc2cf13ba0ae415b89bd0be6183c13182af025220cc56589670652247c4a989d30c9a00dc4c0432987fa1c1c0c7c56d0bb504a616789dd04c60ae415b82b5055e143c20d8195149606c40948329031e134c2d4855702120a3c01e810d0c5d063e4dd818e865306c422489dd0dee273419485b309a616a42ab828f0c7303f4316c3c30e0516ce2d988f28253098c14f86b90d6627344a983db051a13f42d48557051e03e407a812881070a5c348808313a606c452586a68603129424b86b10dd20a7c2b685db137e0c02304c91f12a6191c4e48037800a03543178938806700cc01b86570482077e25281de8bbf017c148826311160a7c316863914da02cc094808b07c225b223ac3d108070a9c28786ad10b6126c0ba80a10a4e246c23a43b18a8e021c2a7859b04f20ec420145118d52144435343f58d221314381416582ca0fd2177cad305dd06ce047816b0366177c304468584221a1406a80cf002d1a161088684811f00cc04746db856a1832343c0d50c99112e225839c8d0b04d409d811f00d6005a332cacb13e5095e0fb82568aa315441ce465f8b9e1f9a2a4c9130a9118e63168115023603e442f463789a62292302c4bd103d17fe16a82d708d10e5e2c988ee829f047c0a78aa1017a01bc1cb82328a1f16ac287430182422722014c029060117ae0d3898e8923124434d4049809212a40f045b38b661c1a2f1c22308d5178627e89a08bb713dc2d445b995961d5210bc4e903fa085a2c0c43f08b914de2ce80a10b5213f427483c1024204dc035820f0ebe1a62288c593039a202a1acc3590f3e143e003894286b3))))) (q (q (q (ReplayFast.packedGroup 6 0x127638785a909fa13a40a0439f893a1bd20d6c41b071e1f5441588150f76172c3e384970d1615bc1d082e111120654378870f0b52134c22784330f9a0a944a5813f0da105061a180150016004c16c82dd074100963318377093606b41088141027e0e441cf86bb017201ac0128401014a04ea0d6c66306ee126c108813f07460e440d644b98a2a2a6a24ec4e90bc1100e108814f041a100c35d44898c4618ea1c1c2110d21054e1bf85cf103610940a98382870f07cc2d5838683e707cc35043878d221fdc54f43478b1e0d1a106c211029e06b606d86ba835700ac10685710ade0e1c0d5852503590e1e106856f00560e1c35d80d309350e1e0cd8376841b12e424e802b041a06ac0d68a7b070e14942d580430912001c10880dc870f12e4106802b035a06ac24e873f0e860e1c292c2110935142e2c5875a89ff0e3c3ea44b9893a1cfc25c84cf89d616a2261c4fb09ce004a24ec49d041b1bd4015819b0d7602cc05a80d309360a8c10685a8893b12743c9849d097300ac24d837701a6067c35d449d8dae00ac0c6873b035606b410880bf0d6e09bc2a98a77120e0da2247c33506821402244c1c30e7d11fe06d80d30d75053e069814e88eb196c243864c883305e4003441581361882201c1a100d616f45308abd09c6002a0a7c26b029d10060358031129213fa1efc569071e0b921d8c4e70b010ebe0ce81ea80e7163c13182c3031e26fc565896700e506660cc8a66813704e404d8134875727ac4d284e10e150e1e2e4882e87070f7c20c435981161a2454643558e4e15b43904353870615121a4c9e7134613843e1434785860a1a197c5c913510c662e085cb08290c0e14f811d053a07dc0458acb057219ac1be834885130a5c144430186aa16a2177c93905c908c626782310a450b961a1801300e50b8e20883aa85bf2b2c00542818f060a0215bc3e110210a2e2c7893d113e2042140c7530cea203a12ac4cf04a909b64e785970f29070e2e785a48317070c0c5425f80d6086a122c139026a019c3104205800a272c2de40298dde216c25c84ef0346094410e85e906a600a20f0c2110de50706108865a827b070409e86a1054a1b0c0ba870104221c8c09d891b105104f603e81c103c204f43e185cf13521c1a09ec1f303c207041028245054a0f3c12f837f03c61ac409e86b2848b173c152824504be078c4d486b284bf173c4d486fa848b0654104c7ef041108160e0807d03e60a94366870b02ea1a120f9c1e100fa070435585cf13521a420f1c5cf10c907862bb8402838315dc2d580070a1e1a820dfc2a70f8906de21683a105d621d20bec709042208cc32d416b899a0a8a0acc04306b1052606d813a828313c40a0414581a6036c3894143835a00bc3f04141842204fe1d283a1085a034c16c413d897a212a094c43f159d049e17884bb10820564508410f81b21f22086c2fd01b20e8a077c507091e11a206fc43d095623b422d8063017300bc16c409984c6254c56583c0812b034c06d8698811f1d142d440878b260734147407d87a2000203ac0bb013101ce00580150c3500de2bb8474800315dc000403390be0c72000c07d0b56143c23a80330172021c0ba80010906123424b84a3011e04fc38487070df60ca40c7805f04be2b5409380d50c8606740e38073013a07b2000c475010e143c03e817501be16ac01b80330172106c181818300ea091411e82d714a606c40478095070e08444e981410c9a00040a480ef0b62151c336854d0a06141c295844f0cb60b8c23f863c812b06c416b8095029203bc2d885470e06153428185070a561c242c8847f101605f42278706812b0b5c0c183030001023e3698387042207043234075806e143c20d82a501be021c168810f011e01d4285816b0a5e14c430583470c4e0f3c1b9408f806e143c20d82a50b5611d401980b9012a037c0878183060601f40ba810d03e6023c26985310b52140c2ac85570ada0b5c52980e3036204a409e83870422050416d84810cb505060ba81c0827b1c24080848108fe0c1c37d817d063104a63698293070e08445408646810f11d415280b90d621acc043848d092e1b2c04186c8810f037c2878475006e0a9405c8a5305ae106c0438245047a20cc0d886b10ca61afc000814901de16c42a386c50a9a140c283852b0d96113c23f82e30d79021e06f850f08ea00dc15280b90d62294c0d886b30d721afc20d82d1021e025436580830d92249409e841b012a1b2c04186c9021e194c35f810d03e6023c26985310a0616a42ac855709020404183830d0d7a0b8c18c407d81721a3c06f850f08ea00dc20d869113a61a9c24b82d714a606c40948245047a01f40a480ef0b62151c351854d0a06141c29586a9089e11fc171869a80fb125c34e864f000301f42fd85f70c2219143008087037e00041e180f08253037c2878475006e0a9405c868d0d22274c353868f14a606c424b86970d3a106c168892502c2043c04a85370d5215642ab8129027b01d4285816b0b5e14bc303859b13ed04a632781f30a62140c23c84b5079e1a6a086c10f03e614ca06fc5ab0a1e00cc15286b50d2605d437983870422130a05cc24103b20a94019850f083600dc23a85ab021a129405c830303060b440b0810f03e6023c29981e109a604a406f813d106604fe1c3821113a60704326413d93a2) (ReplayFast.packedGroup 6 0x1a940d782038aba1c141018231842226dc48982450be6047414e81f7011506be3de879f0086143c3dd87bf0b9206bc38241ff81f2022a0d7c7bd0086143c3df81af0e3e163c13182c312ee254c118889f05dd06be3de83d10d4a0a943638939042226dc0d78713023e09ac12241af80d6044c00588d3031a068413a86e68197112449a89b5089224d43f486ed0b76112449a899101961bb42dd8449126a1e4434081b904b2010c13d893f028e06bc0ee8221012217920c5c26903fe062a008c01103f208441d9454f871a11f42b54005800a153a2a2c0050a89185e00289828173001405c452b800a14aa181c005060501ce002807286b300141ac4245800a091209fc005027d049e002812681bf001406f44f1800a13c2308c0050e99094e002825286f700141bd45fd800a17f2307c005142918360028a2e849b0014126460b800a1d72304c00512f9181e002875085b3001416c433d800a0cf2302c00510790cfe002833e85bb001416e4333800a0cca2fac00512fd029600280a48be7001434445f1800a19aa2f6c0050c41171e002861e86af001440c408b800a022a17cc2f906ad07860f086b4838700141cd86550e461d320a0c00506660cf419f81c30ade05020e1c4b90d3215dc2d580070ce604f403e856d0386005a25cc3d10ce6171c2b784678d760a9400283d10ce60b7409f86548463119c118417d897205f208bc11702f9142e285817c8bd7119c4dc4087810e05f206fc0df02f90e5e1cb817c8bd328b40be4083810605f2030c06102f90d9e1b3817c846b08d40be427f84fe05f22bac57502f90146028817c86db0db40be45e192f205f22a1c54302f9177e427817c877f0efc0be43f587ea05f2031c06302f916ce2d9817c820304040be45db928e05f21b1c36302f916ee2338ade86970d2c0be45b5929605f22c9c8a902f916464cc817c8b17297c0be4587926605f22a4c8ed02f914de423817c8a4727b40be452194ae05f228eca0b02f9146e4e0817c8a2f264c0be4515923205f226fc91702f91306462817c897f226c0be44b5919e05f2259c84302f9074e0e9817c8397072c0be41c7838e05f20e8c1d102f90c36186817c8963145c0be44af8a4205f2256c51b02f912ae28e817c888b11140be41cd839a05f2240c58b02f911f62c8817c88f712cc0be4479895e05f223bc4b502f911d62c9817c888712b40be443d896205f220ac4670a450f76240817c86eb11ec0be436588f205f21a1c47d02f90c7623b817c862714540be4311888605f20e0c43d02f9054e23383128083119c25f403f88ce0c4201ec4ab02f900ee23384c0801f1574514400d854e1aea002c5370082003c002803d001a00ec33983c3079a19dc33c83b908161a2c0e086628077003c002800d0076199c1e483d90cee194443e8414807711d401d867d007e137c24f86588077010401d82f10faa0c741c78375137e0d0a01fc4750ade003c002800d07ba26140a9867f0b5215bc0078005001a134c1b282e105d6113c218803f00fe105620a8654807f010401f8561071e1dac2404365808200fc01d854907420d9418e85650d060dac325848082a70f740d685ab0ade010401d84330b52134c22782e107420c740a9836b111e1a0a1eec56f007a0e3451b884305c20f740be44758ade003c002803d001a1c4c1e383d30cee199c1c6884302fa28dc18b82e10cfa11d41eec43307b9137e241804100760c8417886050cfa125c3414415801e003400282a50d7507060078005001a19cc1e8807d027a197c341417d8e7a2154384841509be1ee40ba81c1027604d4037806b02f910562c384150f4513b624f87ef12dd1056579841489bf137c1e383cd0f5e1e8c43d85ba882b13b436584df0cfe1f2c2b787090a9e186449c84148b03134c30c44038806048456d44df8b02137c3d187090382161e1e886a88383033c06a81c089bf137c38445818d9613b6152873c89bf1cf442a80db01a607021d7c1c5075d11fe25b8890886b0dfc457441589d221b219cc4d3067105f6090817c829301ac0a44403937e0bf4463800a87ab137c276800a86fb1ccc4fc414386ee0944201402582861cec0128739079a1cd42b883d7078e0f4c34a87370e5e035c1c68aaa804b0094141c2070e81009639a80250e7e0ddc141821108fd0a0e0a1873b09de198c2c3858102de17d433581f7043201ac09887510c4100960a1873b0e6a15c4294802484bf16d41bb41438e821bd410881430d2a0f4439a847f0b0e1bd410883d10e6a11fc1e887350dea0844331825f0ea21aec08f841484bf127c0ca83d10e6a1bd40ec806b0272053412f843508a9097e090806b0cc6134c26c873f0cd61c6410e81f70e5a022c1be897a8287010c24f86f50422198c14185b502ea22544c18007058a07dc4b382a1053a1aec09083d50ad21574108844903b21d9c0a182e105f2229c12f45b584220a0c2c3c211027604d4035811f0d751606108847f02ee281a12fc21104661cb412f86ba822f10f446f40b780be0a442ca80fd143220fc05b81168aa316741bb42078b3a081c1bb43bd80860e4c1db88c10822001a07bc39501ee0ef22a7c12102720914035897c84ef09ec13b814701e115262ab89028a8b0bcc175886e8a6f26b4331452b824e12ec07088c3033a0b6a292c1b1107506b60d688630ade)) (q (ReplayFast.packedGroup 6 0x73c3aa84fd0b4e04dc003840b02ed073e0838ad5039e05da213c0670f52169449c8007022e102c0bb8ad4884b060c2d2442386f20c8a20dc58d05f6170a02ec05d03d9027e04f808a882f029455885fc87731cd41dc894e8827048404d43b983e226a438042ed83e21f9a0e9c4a50f4a074c17681e30f4d0bb6153873483a70764156856d12ad01ee07e84b5061a0ee40e9807a816307042b882f109fe13041b182ed116202c2094c5710252249a03cc38d08fa0c341db843d00f1100e003882a86c31204201427b85c209ea1adc007081605d2015c02b09a90cb601587e482c700ac0b142478056091a195c02b13c10c9e01585f8850300ac31a4275805617ea136c02b0bed06a6015899681cf00ac073417b84da0e1a0acc0070fcd045e4d08013002a002c0a040dd82560372058c0151109029e1e8869080f70d7c045885f06fe0c8a015c73100560a9c3ca407986f20e1418685870a8a0c6a03bc38d0825018e1f180a7077d00ae0ac802b022e1db2015c32d06560c9c03d807900ee1cc4031802b07360f441e1869d050211f4186850f077a02c42d5813d00fa11242b6827f0f220d2406f40b180560f4434e832d00ee01ec03c832706560f0c140847d061a0ef43cc81a90cf6110c0bd8517016106a639880630dbe00ac1e8869d065a01dc03d8079064e0cac1e182810f3211f418683bd06c20d6c37e81a913d61e440038274881f0bec2df428b85860a2a1d9c9d3076504262c1810881df15fc077440d8836174a205c41b0ba9102620d85d6880f106c20b4145884e0512202c42b02890f8e2148144877f10940a24387885e05120bcc179028905be0b7814482e305c40a24385880a05121c0c38502890dfe1c0814486f30dfc0a2435f881a05121aec42302890d162078144868710240a2431f880e051217dc40b028909b61bc8144841b17340a2417582ea05120bbc177028907c62e781448307172c0a2402b8efe045c3b6815903e21e2c0e08443030600aa0f8c77f0e6215bc03186df06c20d6c0d4879103c71694003c5c90b9e001a0d4c2411571060e2728890805715bc03181170eda05640e0817b09820bc444880b1031a231c27c838f017e00ac0d482ef0fd21c5a0bdc56d09ee146a031c15900c6020c37e40b1802a004c005861c80c7045c3b68063028a0f5c34e8159000e120437e814f078e0f343c1877f061a16cc1de854480c7056408b876d08ee05ec34e83d107961dfc3c1856f08fa0c341c6887b101a10b42e280b100c618720bdc73102f60564083813d03c611d40c1871683c7045c3b6841b021e15bc400861d0e621d1c193807900ee19a41af80431056275c1f18183055e1c5c148831e835b11f4186834282f7045c3b681ad0efe0f0c3c181170eda06b43bf83d10d3a1e642e5840b110e11942f9411783e2128c0bd86df02b210dc26986fd079e1dfc08b81e30f15045e2b881a3022d07c61e9814502f61b7c18a81590f2211ec0f88799062617343f183bf061e0dd40e58521011507c61ec83c9079e1a743c1877f008609b4398838d00fe0a9435f41e389b218643ca417b80860f6434e84a9062a05641e983c9079e05143c1877f08fa0e340bd879904da15bc400842d06ce18720bdc1590f060e3423e840b0bea038c07e871705ae0abc0bd879113ba0904398417b881617341a2415983c605140ac83d30ed905660ac877f03c60f340a2415982f61e640ac84330f1610c41b0835d06b6010c2b882f103e21e44246846f0a5a134c55284630dbe06e437e8717034e067c30e8391088107c623f84ef0df9078e0bd879902b210cc3c587310dfa0a9c0f8879482f7010c0ac854d139d0566021817b0f16121c0ac417b808605ec3c8848d02b105ee0bd86df06c20d74021815908e2124c0d8876d05f6078c106869c85f7051417d83d70d390bee17d82510df90bee02f88230df9078e39882a7054a1e540f186be83070ad40c1420d87a21dfc21a831702a505ee021849502b30d741b08468829f13a42f04143842213c409f404f84d21aea003c007009e1d0417d8158800f05141eb8043000e0e1c357404f854e010c00385430b3a00940ac86d70dea050c108814f041a1aec03581a100d2052409c811d0bfa05ec02784008a87167424d435785e20d5a0a2c1450e71093e127824901150d4e1a986370a85171623e830d147916ee08f809b813617b409a4549852212de07a82ce82ab12f40aa441f84ce107a244c1fd09ce086a0a2c2a702890dce25b8840868b0edc2e2803f06250ba61a282e909120dca29dc263068d049e178857100be049c070819d034a054c302838d01a20e9a01ec03d0382142a292c1c10ad5143e18680f689d713ac2a44403862616fa1d9c335080506de2b781b6872f139430c4145828a1ce2177c44508ea09942b5427b817e231a0d7c55314dd02de05b803f143105160d787bd0e0a0a9430c86c709d213f4108814504f506be3de81af0b4e1e7c39c83d10d4a0a943638705042226dc3de84e909fa09ee00288a284eb10f418985c10a7617ca0d7c1af0e7108c6157852484070a441cb41af8f3e06bc10187bd0086143c3df83d10d4a0a943638705127208c4382821104d61c4c089800b12ea1782118c0430a1e1c1415286c70f7e0f4411886a48407010c28787bf07a2080c35241af8f3e010c28787bf07a2) (q (ReplayFast.packedGroup 6 0xa4380401b87a21c0400d870b0053100c1bb401b8dea0f44380800103b2041c14b849f04c606544f189a710b614e452580450ade011c0d883470c3207ac26981a88003000405387010d221bd41eb83cb0e060e342ca801b070a2aec1dd86b3025215bc154870c8037006c000869107961c0c2ca80a70e020e3437a82a70e1a15bc066813f1245006e00080a70e021a441e58703071a0f6437d81b706ed00261cb837680030004077870702b20dda000c6d3016e0eb4077870703de054c08386f50e16006c38780010e020384004401b8da6006c0e280b7075a03bc38381ef02a60a4413184b70596190c054800880371b4c0778707016e006c25d83c90df5006e07787070da60a4400d855f0aae23340d2802901f203d40458643033a062a014c86900520a120d2c6d3052203bc383801b0aae157c4668263068e1c3c08380430dea016420c87f310a61c2c32180010dc21c0200dc291083e006c02c8a7910a6069432141ef852211d423c81cd083e006c2c88a7881df03bc37d84490da602dc1d6829104c61bd41bb892310e607bc2c7897705860d1c2148255063224f20f7c6f512460ddc083870f027a035c415835b064103be22486d3016e0a4408382630dea0ddc49181ef0866116418481b1068e1c3c09e80ef10560996003870a83df0a44083826308ea073455183470c2e1c3c09e834d01ae186412b8413060107ae294833083cf0744222843d0359071e23b81c683cb0bbc09f81718d660a9437a415b8ada14920aac30d0966200c0ae8406825310b43ff83a4824700bc54c40bd897a02f208cc25102a9041618f8404801302dc1e4800881b3184c14040bd80be108a05bc0b70b2a0a4407e84c505822a8c0458059059e010c20c8118816f1cdc4cd870312be12841bd40a994ca02a4082409d8ada01ca014c2c1011500262bc80090df60a44014809d096e1df204ec26701a203d440b82910b561b8420c812310d2022a014c72f0522041c0ec87710a921df409e807d08921de4409802910b1010612489c2801301043b880090efa056c1e18772808300243be80b7013a010205bc05300b218f413282ca813b04a41fd404180121df439781e5052202740e2863d0082098c165404181b2010417e80310a22019449140418082236437d409d80121df4148809d0c7a09941a3409d83ca0a440f7804103d200243be858f01b20bf4018809d0035002639781e50ef202f42bc82910b56141c03e8771016e1dcc0f3863d00a6036408d84190012006c2af81290aae07a40f7823b008214bc17e88fc801306c40e4800902e1079e36086fa83cb1cbc15386fb0ef6001c4d4415b852203f4167412983421bea05ec493091a1de424387770522120c01488590df500a601481a30df500a602983af0c7a1cbc0ec80bd02b200a205ec0f504ce016414880d1102e02f40f3892b0abe049409440bd80b20a4405e815703d6072404540bd81ea099c0298291049a07940ad81570ac2265406880bc875f0a440e283af049a03e4160828487f718f40cd86fa80130fec0044257862213242a78100802f005c12b87a481970a9c3e780170f4a0a9436680cb0e4a20ac30c8263075610a4205417982f205c60b8808a81130e4416e4017884e0f4435580890fa20a94366870b01961c941b585c704220b0c131895302e6005c21489e901aa19ba180c30105c902261e8839b027a0d34224808888570eac2d3442985862b2a1c1c3d1073604f41a6844913b6168a17cc17906fe1012065c0cb0e16274c21342578e160a9415386cd07061f3a051c2fd00d600c455e8489001613ec17c88f511aa028c12b40cb8196109e15387ce81971f0c38582a50d9a08441c187a507a21aac09e87d106d6005c06a811300d6032c00589390cde15740b986170be62ac21c1c2110ade18641d5800501ae034c04a80db08cd032e0a788d30342032a1b5c0cf12ce17cc16282c702e624da0e3c445038e06b21a6c56f0ada04f2176c379070d0436086868d01d218c435b410d8936041c08686b712461b3400388250d9a001c415813c821b043435882ed0d8615bc40086b313a6186424c86c909a610b41d0849703860b8447485b485db041c1a6410d821a1b2447f80bf020e1adc24d8923027a15bc24c83a4821b041c1e3810d09360dac17686cc86d71b0c1a6c0010d6d08c600385a0821b0d340c686b30ae20434400865504d207e448f823111250d3635985710fd202fc0868801105a181c0088610812b1a341c18094804b009435b4027826a009c09b43238ade0c8a198c40b0b490c963f386a686470b5c2d2432180be046a0c9c23f141903160c980c50fd10ba60ba838685af001c2054299897a0de4192424583e2168211ec0d5019e19220e7c323069a0c820d4c45505d214ca0b2c3f706d60efa0afc1770115054617d83b681cf17c42a0408d82422b2c00cc7010422073c38d8957084e1a8400c82a3048a07dc046813700d6019c037867301161d640af8a72811b02fc38d86a100320a8c0fb8259055e1d3c0b085ed02a20234198832f05ae1e9416887e9047a28940c880e680330844157874f0aba09ac14c85a5127219cc003801900d61e9416b883b02ca06a437181a111a608543aa80a515a9109e1088723048a09ac19d8672839f0b0413182c3057e2abc04580670f52255c213856d027a) (ReplayFast.packedGroup 6 0x20b1c19b000105760d3800082b309440004147846e10520a1c44703f5049e11c80e983ee0002070c225044e20ea062c4bb024d02b610a8000813311f4287830d00be11dc0e388ab0c09024e38880b70dad016e2cc86328077050c00040358ae215945198356803b0f3400e857d092a06e423783070ff6038c01a80e10a9a065c1fb85ad0e6a21443a1403986fa000201ac1b9092a1fec1e380e10aa615f401a810707a611bc185862b0c0609dc056805b028e00e42188187079a1eb43ce87730fd206341b9800100761ec202dc4950a11007624a8509037212542be846f07a60f1c185862b056600e41588275092a064c049823f02c60f4c1e381b9092a076c0c683cd006a041c0708187086210e400e805b08420fdc0cb87ad0f621e741b9877280b70c2c31282d501320c9c1f783ed018a03a42b684cf00b603943d882e30d9903a63d9877b062e1e9a04cc3db07ce0262072c3490b5103163d087ad0f8a21f436440998002032c15c80990f4218643e2409982b21dec23f87a6807712540ec801d0476088412182750c560c2c18a836f007614b4269821d08ba297422f401d894e14c418583710c5617bc00e40738e820aac012403580e600d40dc849501d21fea01ac073037212542be80e50ff617fc070846f006a10ec1ec830b0c4a03142ee4073953e061c0de86a68087010c34a405d916e0002021c0430d56017400080950d5e0b0c48f82a50d1a21cc4b380990d3213f410286a7092e0254357868f052e253412088e50a75017604a86af0ada0a94039868c8087025435785c9064a025435782c30b82140c2e1817d04c6010c0ef848708661a6c23581b105a60d1c0ae8297049a0d6425e8353031a01720f9c1f303061abc111c0950d2907ce34a85a50ab6025435782a50d1a000455385a709fa0f0418f8aba83cb15bc45d40f781ee07c42d341df87a6163c0ef82c30b82106c28186a3061201520efc58f02f906b610682fb06c106962d58322812b025442e40fb89f2000204ac1f300020d342d484e91272045c0c282a5012903de279800080b720c4267840a80ab15e42b9403d893e015439d849f00aa016c3e381d901ee00f42b781be807b00f424f8055078e167c15380010f8a13cc12240f782520ab202dc055112e167c24f81b90362137c39d82a70f2e1f1202ac4a500aa005c252873f00ab06e402a805a81eb0d8c000405b837207040d884830a16016c01e83ad09520c3c3be83750a061cbc2cb857d056a16ba02dc03d0952016c3c280f50ef5016e252805b0163005c39f407f87a21e9a02dc1b900ab120c01e81d9078e02c41e183b8807b129425481b9036200f402a8a0500fe07ac0ac87b280ab127c241859f112e1a9c3d681df08fa06b41ba80f7097e1114258864d01f6015402d808a80ff0a9c39b81b9095206c425a872e807b06c40dc84a90afa09c403f803d034a1cbc25a8736834b06e40d88271054e01fa01ec4a9093e129401e81a50b2e120c39d81df158a24b41ba407f820e127c252803d03b207942cf88970f5a1f141e882ad00fe01e20f2c4a9094a28140f281eb896a05643bd41e58ee61ecc1e8836d03a5077e24f8897061a1eb20dec9d30001067e0cf8000836f0054005801305b500f62548483007a1ddc3d6859f061a0c4c1ba41a58f6a1f1c25a877c807b00f450241a3834600020b2c5970a5a05942d6419d8be21c620c7c2c50539002600485c283170b142e08503030e12ba0b8c2270bc5057e11181bc82ab05bc0af4105871a1cda000c0010de901fe1c685c5030a01fa054c2f10886177a053c529104e12f429e407f88fa00a2000c00110b5002617c85f2800300041e6800100fe002403e870f0a52060c418848f014e267426484250aae16fc17d862c814f0004004807d0e1e060c053834f054a0ba4359407f8002002403e870f00fe060c2d3401d803a077a004c70b00020e6c1e88009027a1c3c2e480a700fe0414491407f879a0002004c70b0b3a0022000c70110560994380800108920ca403f838f0faa1bea000c5290e0215bc30c80010a0201fc1a886fb054a1acc47d8a510e060f2c34840019246055436982410c32133426980010de61c1c24b8171055e0b4447f89090152042c348417192ce0a741348643149e036c170876682ab15bc15286b302aa059e2b48269027d055600086f30e0e186415286b304b2132c26984970ade2b240b582af02ae20ec0d881550426095c1c684330e06113c2c482e114a21a420aac82b0ade00042b085b7059a222409f818d031504a61e8813c820b10940ba85a70aae0eac18f81050a6a16fa07ac7e7078e07c203fc3c90e060e341ec86910aa21c3403f817081df1634207401b8a5e006c29640e18afa1254403409d84c22322014c38d02a9006e04b82468003000400d87070dea0a9c385870d00130b242b682308003006c38380010dea12944f183771246098c0c7809d0d22029c014870105a200244ae409d86ee1bd4491801b0e0e063c131809d0e1e0ff403e808d01ae0eca014c707031e15b41e881670e02109430c870f07fa134c1c7852f0a0e079200dc0010dea00a44f18a4b0362216c00d86910892248c0548701027a1c3c31c82d28153127c30c84d3149e0b8452840298e1600a400d86f508920e6c152813d0d661c3c385826306ee10a4003842a8053)))) (q (q (ReplayFast.packedGroup 6 0x1cba03bc103020e2014089856f037a01da089c72f020e2014081838d054e1dec2b7819d0c31028e44188da810f0d0c404407d88ea021c144403f8e7604a43d0400d85ba0b6c1e181510cd9002e134826b001600fc00f800d00db0ccc19f833d022e1be201fc26904d6002c01f855d0d760a9c21286f8807f09ac134800b0aba04ac1e681c30ce5002e03580d5001604ea00ec24f02fa02b2005c61700fa007401f855d02260954005403f8256052c0b6803f00da01ac128406d807e007430b806d003e00dc06a806b01d2057412680a3037204840d0875480db00fc00e861700d603a40ae830103720684005403f82ea185c01f8161027d00fe01f83010c2e05b400e800b00da056e0748000807f03542b4855d020e007c1d2813c803b00fc1598617003a01f60358114803b01f430b82010ace0074268817502c2077c09fc2630a961024095814b027e2b9a0a5c0250dad04fe2b180cb0dde09040c582d1056a007a03ec6170402159c00e81f709a100fe30b82010ace007426881f70c2e08040b9803f003e17cc0ba8563003a283c2b3807d09a104560be806880fb064c204403f8c2e08042b3801d09a205d4083803f03ee134c03e81df027901f63a083eb0e6900fe1a0816d02ea16ac20386170402159c00e84d104c615a42b1855d146600fc401807d10561384205407d832616ac28683c70e6e0be436d87b0803b185c0ba855d0a06144c264822b0956147c00f840b0b4a0454131801d0e221c6c03e8724803b0074058813f04ae1b5a09fc07d129d04562ae816680730bc427f8038821b07c441540f182ea000a070c1710296006a01dc03b0935031e17083f101870e8c05fc0d7000500ee108803b027e022406d806b02920e8c0aa802f0451024606d8276810707dc174401f81221abc1e88af1003e1ea42b785a5102a0a940418003093a0e3c09f40bb8ae20bc429580d107220e9a048c01f0e86020c152800302ea08f44b44083854a01d61088002803f007c48583230fa50166152800280a305e408d811500b207fa004c0e10a5e087c110883a8007014436480090866121c00186c3116a1b3c2b782530175014635b82a7037a1b3a004c0030d86014403a86c90012000c36188b50d9e100c12986cd092e06bc13780bf0b520ce41d4400980121adc00186c3054e1b3c0de84030d92125c366400980061b0c00480518ade126a004c0090ad2014400186c304d610b432a400981221ac400480030d86020c364849b04a6084c21880bb8b52134c22782e10741002623a80088107020c24d409183b21d8c03ac1bd0935014600186c3093615bc129805105de0022028c0030d8615bc12983668013043435a400389361adc00186b504c600241e8868d01221b4416185370d9a014410186c90d62090452581b105a603f413c405180120f4434680030d6a07bc35880910da20b0c29b86cd048211d4131815b0ada0e6c2d28183053e01d405d828b00a2140c25386bc812301f41c180070d99000e1cd8833089206b436881290786073c24f859d0d72194c12c88ff05ce031c06181b505760af40488003092102460ca827301e207740ed8601012209b20dac83b000706d400141ad87861b14004810d04121b341e681ac821b120423e86d1021a1b12104c20904f30f0c362420984120f341464209839e20cc47f80c70d1a0654004827904121af213cc90f04b215f4186850f09660edc07182b704f20abc422428d83061adc03e86d0839f002435881cf01061b220e7c6b707a21ac434680090736112409486d10902053c1e183cf0d8a1af423b805f061a0ef40e7828c81df0e540ad40098d6e22d4367800903c61b3403e86d105f602042d485eb07860f34362818301dd0bee35b88b50d9e00240f186cd00fa1b442f983cd0786060c1894009916a1b3c35b83d1069a1b442ab868d079a0f0c1e781830d8a1af417d80088627106c362430984de1da452743038aba0a7a01cc19f00710c0609082cd0422093419e407f80fe1ab217cc7b30b2e1ed2174c01505d10bd617983a085d3004c00584b90d3108a6117822901590b8e1cf85a685ab1fac34f419d86a20e82000c19d0001010602080008233046400042cf882e0002073c0e700010b361b580008597228400040a3814600020a7c14f000100460088000849f093c00042c987ea0002160c951000101860308000857316d400042b3869600020a4c14900010ac64788000800b001400042ad89860002047c08f0001050e0a1800085030c0c000427788020002034c069000109d61d8800084cf0cbc0004265955e0002130c9a90001095e2de80008107020c00042559272000210bc2170001044e089800084a71264000425189160002126c33b0001092e2c28000846708cc000424984a60002108c211000100860108000848f0ae40004245954e0002121c91f000108fe17a80008473183400042378eb20002118c72d0001089e3608000844b2484000421d92a6000210dc913000108664698000842b222c000420f8b8e0002033c0670001019603280008417083c0004205841600020fec24b000107ee124800083f307f400041f789d200020efc4e7000101ae0358000838f07e400041b9843600020d3c219000101be0378000834313ec000419b89fa00020cbc7df0001064e2718000830f13d4000417d8342) (ReplayFast.packedGroup 6 0x19c001406b80d6000a06ac0d50005036e06d800281bf04bc00140d782e6000a067c0cf0005034e069800280df01bc00140cb8242000a060c11d000502ee09880028153047c001409f8b56103204dc5ab0ba1007e2df801e812b170c00f40918b82007a046c345003d020e256801e80ff0b1400f4077858e007a036c411003d01a628c801e80cb0b0c00f405d8902007a02cc58d003d014e0ca830880a3097c24d404d85220142023c5970b5d011615e8108808715bc17a40398ae200e2008c269002100be21f802e807f15bc400403d88fa143a01ac3d900ed005e09480168063005c39a40298ac2155c50f4023806a02ea00cc0b70bd20eb4187400d82aa000a005c31f003d00162b7825480030a940018001001600342b78619000a095404140058422001406980db0679003600b83d1005207ca005c001054a000c083800b00ce05cc1088ad5001a0cdc0fb82190466186411c833f027a035400c801e801b0a94001800b02e6019c0008ad5020e008c1528003001a035c00c400d802e0a940018001059a084400c80d5005210942ab800c803b060c00f400b820e000415280030016007416081f70be6186400f81bd02790076152800300160004083801d02420474045803d0047007c1a68255022d00761528003001600041088107053e0a8c2f685f301d2007c0de808b069a04f40798149038500061528003054e08440188527001600040118727008600fc022809b0422047c08e86f9011601ac074801c808b0844293821a8087002c1088527055e0ad4332801f00de00f430b813a807f1bbc153803f0f9e090400082a5000600c400582110a4e104c4f9806f060a04ea01fc00100620a9400182a70016084429384130436026c4f9811d00de056c04540239312000a000c2a5000600c415382110a4e086c152800304220a9c19b834104661be40fc80310016099408e806b003a1bbc00087cf04820b0415785270116083c114802305260b440b0811a80630a9c0188043153d00c61528003054e084403f803f10f2084401f80450df201ac09c8149157a15741678047048e065c0184047842200fc02286f900d604e40a4814d008e02b404880e9013d011e05c83a2808b09ac2dd403f81b6034c37c403185020b0416f401980160062014c3cd002d006601e821b0031009e14d860b00ca007200cc08b0be61ff200bc017037a253a00bc7a10032009c01480b1054a000c4ab86e304821a8400b801f059a084400586730e46104c035803d0c2e19bc018403d81d2063a018c2370eaa25dc0a7821902d21c6a014c017003e0a9c13387a6804f1e8400c86a1004e00a42198487054a000c10886730e46014c0be806b009a00c4520803e804f0064350802900321a8401382a50572000c339872300d6014c0be804d006200fc1a882fe8053005c00f82a50079009e00b801f054a000c15c8723059a19cc035817d022a01340888617003a04cc090823680330a9c3d38017003e0f5c0c180190be60a94001805d048a05dc0338ad50ea9006600b801f00b2060c212805d048a15742dc4017854e01643d38045002e1b8c04a801900de0ac4034824f02aa09f200cc7a70032023410880170dc608dc08b81f70051006602287a7003208442ae826304d609542d4871b00da07dc15a806b0eaa0b440b08ad480331e9c00b86e3012a08ec02382b10eaa048400c808d054218240748155004d02560b1817d028209ac1528003023e0a8c074820502aa04da023c1f703f2085c2d481630aba00a2022c09507ae04f2014c29d0546055c152824f0006095c08f8140802f16ac04a813d020e1e840ec87a7052e0654054855d0aae005c16b80290482098405840298b5600a40ed8a310362032a00bc5ab005203040ca867101ee005c12089a71212292c0228047036206a426d80cb05a2042c137855304b6176422940cb855e0ad4143871a815302542d580290f42065409e87a703c6005c12089a7121201142d2804705ae241c0d44095837a1e9a03dc20d003d010e1e587b2807f093c12b403d859a000a01bc13b000500be0ef82ca805b06cc2684029805212a424a84a5005e00b439f80f50e5d00b601784a50052076439f8037007a00b43a0403d8b3a0aac0a540378e6a1cfc07b8282805f127c39d8029803e127c2528029007e1f0c15387c5064603da014c4a50162007c01482a7005e1254254803d0ef600b401b403d8ae2070423a80a9045a0e3c3c6402f894a127c24a84a903a602c4017877b0ada0392017c3d1012a02c41248058805300a401782a7094a1c9424f8355099e1c9a017c02f003d00de254878501ee1dea014c029094a127c3e183c701ee06fa014c01f0052040c017c03d14a500a60148473093e00a43d684a50f6203dc016c2d70fcd00a624a8475094a127c25480370b3a00a42b6802d0f0a07ac29184eb030200bc05c860f01dd00b624a8475094a120c1b681d307a2010c06f80cb00f500a623a801f007e1ddc3e1856f071a04340f380290a3a0e9445d802d067900de00f8495094a127c2548037007e1ddc3e187c503ce1474154864d0f82000a01bc01f006e12542b881c104c6153a01bc03703a5037e23a830d03ce143c2c982dd0ab60e4c1ea80de8207127c24a84a903b21c5438e87210b1609fc39382a903c103962ba833501c901de03b877b054e)) (q (ReplayFast.packedGroup 6 0x25c40dd802707160274057859901d609cc07683270c82151a013c0c1086606440028199065a1854015859903ea131a010c0050006005c0468030802300740028003002e198439580310182127c06482ab032a0f3c05a87410e5e1fa4388821504de154c12d825d0096114422985e709a60b8431583c30e6e0c2c07e8a430966176c186801106ba0d7c019401d800a000c009c031001f0f441114007800a030421985070376006a001c0010026003c0608003000e1cfc2ce849f0076157403a80ab074600dc170800d01ca293c0fe80e90bda134c05d81a680270aac0074007800e003e00180010e8215bc03480c0800f000c060849f032a13640298368800701240078003000e0a9c02f8013052202941138a71009a1aec0be80408027001c153859d008d001e0008741007e043c35d808f0ade00142d4804f038e090c113819b0546055c127841d044a020403840038026001c2ce800f054e19841558021007600f40014007801e00043a0856f0b520e7c1c7818503ca010c003805701660372007c00f003a00043a086190ade0e7c1c78026801f000400780350051003e00982ab0cc2008415c80ab006e003407281fb039600f414a800f0746048c16c80a90bd900de01b80f300d601ba01ec1cd0b3a098c23a80050a52026c15580c1092e15dc26c803b02ca1564281821502020f7403183b507ee2b5c03e4021818200142bb849709b2165c2198507152203844e24013816203dc01080130ddd008636b80138162001406081590aee008402c803d06f212f402f80bd05320c1c17082eb05e6019c03082d901a20acc0db882d001e14540098179083a05141f0829e80cf10cc243881d031a235c0f6403d804200f400ec2ab0039016601080b102b20a4402c84bd00be0464538807705310166010800101a602da010c03d016203dc02c80210002011e155806680430004058803d00b201e413884bd06f205643958737008e073413182b9055601b401082af00fd011e00285770b2e0304219848702a60c6c170881d089e134c26b84dd0a7e140c023846b0b5a05fc1ff80d902bd01e60608079090e10cc2ca84bd06f200142bb81590556098c03682af043a01ec183846d03620a3c01080ff010e0b6a036c0050aee165c02385b10a060fdc0a2800d039201b203dc80306360e142a2406d857e049a02cc005006a088a01ec0010169007e00b82068023156c2d1400b80ba0c440418364800b000400583d700160f1c34a803d03b21cdc049803d012200c41c6801f0ade10b40028259071a01640ec807b10f602140088243019a01b415782d481230f34005408d8786024a00fc00100160f5c00f408b840e00c203bc8610171007e14180310e820aac34a80bf00ee157400f40778d2a02fc1e38105074900f601e804880d316a4269839f093e293c13d89de807b002c1eb80010d2a0194060800b079a00c42c08195079a00c4452805d07a61cbc242856f071a28cc0ca88a506ce00f435d401f803e037a032c00100c9007e06b801e80cb01cc36b4027833a287a005c0010015007e03b81030115007607880c2801701943a0801d004e16942d3801f0aae0e7c005809480cb0aac034802701221a542ce806507b21cbc033c0030075019603a821500ca098c03b829f011602a403380e501b61aea03fc0f50d7501ee2bd857d012501a61558031012224ba028c0f100a1009e03480270dad01a60348027854a009a034c02701820aac3a0801d00d220ac0184069803a03240ca84ec804f009c024c0010dad009e0008026805307cc35640278182127c0848695004e00742d3882b09a600c40ca80a2804f1d0403f81090d2a03040ca83d1006201a43978049047600a407780e5004e02b2014c07b005101a603d82ed06f203bc07283bf0116002c034810701ce061c4d0407f82121a5439f80c109b2127c0ca83d108a200c4029c55300a500a61c383e302f60e04046802900fe022a084c109000203c43a0801d0b4e0e7c00583e28213000404840df80ee040c0848036812303c42ce805080ff01fc04840ad8116090c0748103054209ac05d80df0ece02e405640c3817e030a060c0010e7501de03b80c0820701fc08140c181820a7a084c0670115036e06d8036820703a414e40f980021d0207ac0a9053d030e07a80c2811f15bc05f8185011d03d60ea80368027004c0928944814b06ac0ec827101260a4404280a501a70f2439740b58e7e03dc3a040a5838a017c12581e901f229b40528284804f03dc3a0807700fe022c15580e4803f0074171807700fe022c00580f7068216942ab855b003e0f9415c8026800f0bcc02782f10e760b840b58545009e0a8c06981c7000e1a54042818514ed001e00381d6809f181c05a804e81a70a8c043820b0d76034c07a40078ade16a42d284d3000e1cfc24b844f073e10c421986090a9e0f2c39b40d5817e21e2065c0db011102ae06980db0d75021e0e3801101960a8a037c0a90d75000e2ad855d00ae0c0c151822f010e08c403781030005021e1f28087083a002a02bc0c10152032c12780110d76015c0358115011603941bf80aa803f007c0a38094819f035406786ba80c70f8c03180ef0115041e0c980e6812301a4048410381ca17b2038c12b00e1000e09b800281eb04e400140f3826a000a077c16f000503960bb800280cf) (q (ReplayFast.packedGroup 5 0x2ac0018037001e0034027810280230f5c34a4007800e0aac02480f8800f004c11180070069000e0558002800b001401d4007800a001c01c83a301960e82001c0050752158400283a90ece15941c78089009a000c00882e48013012407c800101160124004805d00ca001401e803f003a015402382b9002e0e6416c400981f2002401780150032016200ac00900460192004c009002a004400d800908ea00141ef800908ea001401e878c802b00f40268475000a098c2b5838f0112007c0e8804b02860052004c0090017014c30c4009801600bc0048001006a1a52004c033008a0022005c02b006a2a7a004c0570096015402e803d000a08d416d802900120094041802d001500be07c800500760104017405985560162020c2ab078e010202cc0010295010600280d50da900be11183d7044600043a080010e220aac0178075015500be000800510f21cdc03a8a55006e0abc00680e9053a01040274027800a21e200bc005002e009c0124003805e000a00cc0190005008e0118002807300e4001405782ba000a02ac1a30005014e07d8002809b0b2c001404b833e000a024c1bd0005011e1648002808b13fc0014043818a000a020cad9000500fe23c8002807b070400140338886000a015c4c1000500a61568002804f09d4001402585ee000a010c8310005007e11f8002803b230c001401b83be000a00bc461000500460d08002801f0bf4001400988b6000a003c2f1000500162b88003800e00c40048003000a069453b4009800e00c40018005034a0044060800f090e10cc07c8003000a001c01880091166088c063844e802303e406084d9001e0014001809f016200040a583d30182137426b84d3000a15dc001872f014e140c02a83f91539003e00780010049003e07c8003000a001c018800904462bd415383c70e6e02640c4400987ae000a003c3cd0007000c0188005000e000c00f4007800a000c00b800700120f440148075019e00da004c005000e03c40074007803a001400180170cc21cac01885770182004436b80c9055602d424b802104b21fa451280090786028439b803300560e2c00d839d004e11340228006806700142bb80c10b360e24225855480370e2c1ce83cf05c216cc3974009800a000c00b80c10062007400882ab016a125c064802104b228943f487410dae1984395857707d20fcc096802700560e2c05780e301d603b439b847d00660f3c004872f003611dc259830d0a06159418e403389a616a42ad83cf09661cba015c0c1032200140cc85dd065a00ac282805b124a14b404b832a804f09640608497000a000c00b86610e5600c42bb84330a0e) (ReplayFast.packedGroup 2 0x2012400183cd0009000e0018a7700a100160188049000a0004003800b0e81001e2ce800708ae000a003c59d000e000403940078002001c01383c50e6d001e00180090dae010c39740038002000c008800705561d0440a80208007001c008800300620124141400380ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h26 h28 h30 h44 h58 h60 h64 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u93 Z1064 93),Z2401,Z3427⟩,⟨(R u71 Z321 71),Z1373,Z2646,Z3931⟩,⟨Z538,Z1760,Z2802,(R Z4008 u22 22)⟩,⟨(R u65 Z840 65),Z2055,(R u57 Z3011 57),Z4115⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1137 7),(R (R Z2459 u64 64) u176 176),Z3633⟩,⟨(R u71 Z366 71),(R (R (R u93 Z1497 93) u94 94) u125 125),Z2663,Z3951⟩,⟨(R u93 Z635 93),(R Z1868 u108 108),Z2850,Z4044⟩,⟨Z902,(R (R Z2164 u108 108) u110 110),(R (R Z3205 u110 110) u125 125),Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1200,(R u121 Z2523 121),Z3752⟩,⟨(R u26 Z443 26),(R u93 Z1591 93),(R Z2698 u124 124),Z3970⟩,⟨(R u7 Z714 7),(R u101 Z1901 101),Z2909,(R Z4077 u96 96)⟩,⟨Z943,Z2222,(R Z3259 u125 125),Z4153⟩⟩,⟨⟨Z190,(R u57 Z1251 57),Z2591,(R Z3909 u96 96)⟩,⟨(R Z491 u90 90),Z1712,Z2781,Z3989⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),(R u121 Z2937 121),Z4095⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2317 101),Z3322,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1106,Z2412,Z3471⟩,⟨(R u71 Z332 71),Z1390,Z2650,Z3937⟩,⟨Z547,Z1773,Z2813,(R Z4012 u22 22)⟩,⟨(R u65 Z856 65),(R u57 Z2070 57),(R u57 Z3015 57),Z4119⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1163 71),(R (R Z2484 u108 108) u110 110),Z3649⟩,⟨(R u71 Z370 71),(R u30 Z1516 30),(R u60 Z2667 60),Z3955⟩,⟨(R Z647 u69 69),(R u37 Z1875 37),Z2859,Z4049⟩,⟨(R Z911 u90 90),(R Z2168 u110 110),(R (R (R Z3209 u94 94) u110 110) u125 125),Z4139⟩⟩,⟨⟨Z161,Z1209,Z2541,Z3854⟩,⟨(R u26 Z459 26),Z1597,(R u101 Z2729 101),Z3974⟩,⟨(R u7 Z723 7),(R u37 Z1910 37),(R u57 Z2920 57),Z4082⟩,⟨Z948,(R u60 (R u44 Z2231 44) 60),Z3292,Z4158⟩⟩,⟨⟨Z288,(R u121 (R u93 Z1279 93) 121),(R Z2615 u179 179),Z3917⟩,⟨Z503,Z1734,Z2788,Z3993⟩,⟨Z778,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z4101⟩,⟨Z1017,Z2336,Z3328,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1115,Z2420,Z3505⟩,⟨(R u7 Z340 7),Z1428,Z2654,(R Z3941 u22 22)⟩,⟨Z593,Z1814,Z2833,(R Z4035 u96 96)⟩,⟨(R u26 Z873 26),(R u121 Z2100 121),(R u121 Z3039 121),Z4124⟩⟩,⟨⟨Z87,(R u71 Z1171 71),Z2488,Z3665⟩,⟨(R u65 Z415 65),Z1558,Z2679,Z3960⟩,⟨Z680,(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),(R Z4068 u96 96)⟩,⟨Z917,Z2188,(R (R Z3234 u64 64) u191 191),Z4143⟩⟩,⟨⟨Z180,Z1221,(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨Z470,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2748 u125 125),Z3979⟩,⟨(R u71 Z739 71),(R u101 Z1937 101),(R u57 Z2926 57),Z4086⟩,⟨Z958,(R u60 (R u44 Z2239 44) 60),(R (R Z3312 u96 96) u124 124),Z4164⟩⟩,⟨⟨(R Z295 u69 69),Z1341,(R Z2620 u179 179),Z3921⟩,⟨Z515,Z1752,Z2793,Z3998⟩,⟨Z791,Z2031,(R u121 Z2980 121),Z4105⟩,⟨Z1021,Z2345,Z3382,Z1021⟩⟩⟩,⟨⟨⟨Z35,(R Z1126 u94 94),Z2434,Z3602⟩,⟨(R u71 Z361 71),(R u93 Z1484 93),Z2659,Z3947⟩,⟨(R Z597 u108 108),(R Z1841 u164 164),Z2841,Z4040⟩,⟨(R u26 Z884 26),Z2112,(R u57 Z3116 57),Z4130⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1177,(R u57 Z2499 57),Z3690⟩,⟨(R u65 Z424 65),Z1563,Z2686,Z3966⟩,⟨(R (R Z703 u94 94) u110 110),(R u101 Z1895 101),Z2903,(R Z4072 u96 96)⟩,⟨Z926,(R Z2218 u108 108),Z3245,Z4148⟩⟩,⟨⟨Z184,(R u57 (R u26 Z1239 26) 57),Z2578,Z3900⟩,⟨Z481,(R u101 (R u65 Z1692 65) 101),Z2764,Z3985⟩,⟨(R u71 Z746 71),Z1958,(R u121 Z2932 121),Z4090⟩,⟨Z970,(R u60 (R u44 Z2243 44) 60),Z3317,Z970⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1364 u28 28) u155 155),Z2642,Z3926⟩,⟨Z525,Z1756,Z2797,(R Z4004 u22 22)⟩,⟨Z802,Z2051,(R u60 (R u57 Z3001 57) 60),Z4110⟩,⟨(R u93 Z1054 93),Z2385,Z3388,(R u93 Z1054 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u93 Z1067 93),Z2404,Z3430⟩,⟨(R u71 Z322 71),Z1377,Z2647,Z3932⟩,⟨Z540,Z1761,Z2806,(R Z4009 u22 22)⟩,⟨(R u65 Z847 65),Z2056,(R u57 Z3012 57),Z4116⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1146 7),Z2469,Z3635⟩,⟨(R u71 Z367 71),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u60 Z2664 60),Z3952⟩,⟨(R u93 Z637 93),(R Z1869 u108 108),Z2855,Z4045⟩,⟨Z903,(R (R Z2165 u108 108) u110 110),(R (R Z3206 u94 94) u125 125),Z4135⟩⟩,⟨⟨Z141,Z1201,(R u121 Z2525 121),Z3756⟩,⟨(R u26 Z450 26),(R u93 Z1592 93),(R Z2699 u124 124),Z3971⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z2910,(R Z4078 u96 96)⟩,⟨Z944,(R u60 (R u44 Z2226 44) 60),(R Z3260 u125 125),Z4154⟩⟩,⟨⟨Z284,(R u121 (R u93 Z1274 93) 121),Z2592,(R Z3910 u96 96)⟩,⟨Z493,Z1726,Z2783,Z3990⟩,⟨Z768,(R u101 (R u71 Z1988 71) 101),(R u121 Z2938 121),Z4096⟩,⟨Z999,(R u101 Z2320 101),Z3324,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1108,Z2414,Z3472⟩,⟨(R u71 (R Z333 u69 69) 71),Z1391,Z2651,Z3938⟩,⟨Z557,Z1787,Z2815,(R Z4013 u22 22)⟩,⟨Z859,(R u57 Z2074 57),(R u121 Z3036 121),Z4120⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),(R Z2485 u110 110),Z3651⟩,⟨Z386,(R u30 (R u26 Z1519 26) 30),Z2674,Z3956⟩,⟨Z652,(R u37 Z1879 37),Z2863,(R Z4065 u96 96)⟩,⟨(R Z912 u90 90),(R (R Z2169 u108 108) u110 110),Z3211,Z4140⟩⟩,⟨⟨Z163,Z1212,Z2551,Z3866⟩,⟨(R u26 Z460 26),Z1598,(R u101 Z2732 101),Z3975⟩,⟨(R u7 Z725 7),(R u37 Z1911 37),(R u57 Z2922 57),Z4083⟩,⟨Z950,(R u60 (R u44 Z2233 44) 60),Z3293,Z4160⟩⟩,⟨⟨Z290,(R u121 (R u93 Z1280 93) 121),(R Z2616 u179 179),Z3918⟩,⟨Z505,Z1749,Z2790,Z3994⟩,⟨Z780,Z2011,(R (R u121 Z2945 121) u125 125),Z4102⟩,⟨Z1018,Z2341,Z3352,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1121,Z2427,Z3506⟩,⟨(R u7 Z341 7),(R (R (R Z1442 u90 90) u96 96) u124 124),(R u60 Z2655 60),Z3943⟩,⟨(R Z594 u108 108),Z1817,Z2836,Z4037⟩,⟨(R u26 Z878 26),(R u121 Z2102 121),(R u121 Z3040 121),Z4125⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),(R u57 Z2490 57),Z3666⟩,⟨(R u65 Z418 65),Z1559,Z2680,(R Z3961 u22 22)⟩,⟨(R Z699 u94 94),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),(R Z4069 u96 96)⟩,⟨Z918,Z2207,(R (R Z3235 u64 64) u191 191),Z4145⟩⟩,⟨⟨Z181,Z1224,(R (R Z2565 u58 58) u178 178),Z3897⟩,⟨Z473,(R u37 (R u1 Z1666 1) 37),Z2753,(R Z3980 u22 22)⟩,⟨(R u71 Z740 71),(R u101 Z1938 101),(R u57 Z2927 57),Z4087⟩,⟨Z961,(R u60 (R u44 Z2240 44) 60),(R (R Z3313 u96 96) u124 124),Z4167⟩⟩,⟨⟨(R Z296 u69 69),Z1358,Z2626,Z3922⟩,⟨Z520,Z1753,Z2794,(R Z4000 u22 22)⟩,⟨Z795,Z2033,(R (R Z2998 u90 90) u124 124),Z4106⟩,⟨Z1022,Z2347,Z3384,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1127 u94 94),Z2435,Z3603⟩,⟨(R u71 Z362 71),(R u93 Z1487 93),Z2660,Z3948⟩,⟨(R Z598 u108 108),(R Z1865 u108 108),Z2843,Z4041⟩,⟨Z891,Z2117,(R u57 Z3117 57),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1182,(R u57 Z2503 57),Z3691⟩,⟨(R u65 Z431 65),Z1571,Z2689,Z3967⟩,⟨(R (R Z704 u94 94) u110 110),(R u101 Z1896 101),Z2906,(R Z4073 u96 96)⟩,⟨Z935,(R Z2219 u108 108),Z3246,Z4149⟩⟩,⟨⟨Z185,(R u57 (R u26 Z1244 26) 57),Z2588,(R Z3902 u22 22)⟩,⟨Z484,(R u101 (R u65 Z1698 65) 101),Z2765,Z3986⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),(R u121 Z2933 121),Z4091⟩,⟨(R (R Z992 u28 28) u148 148),Z2276,Z3318,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1365 u28 28) u155 155),Z2643,Z3927⟩,⟨Z526,Z1757,Z2798,(R Z4005 u22 22)⟩,⟨(R Z809 u96 96),Z2052,(R u60 (R u57 Z3002 57) 60),Z4112⟩,⟨Z1056,Z2388,Z3390,Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1072 u69 69),Z2409,Z3469⟩,⟨(R u71 Z330 71),Z1388,Z2648,Z3935⟩,⟨Z541,Z1762,Z2808,(R Z4010 u22 22)⟩,⟨(R u65 Z849 65),Z2057,(R u57 Z3013 57),Z4117⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1148 7),(R (R Z2482 u108 108) u110 110),Z3644⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1512 26) 30),(R u60 Z2665 60),Z3953⟩,⟨Z638,(R Z1870 u108 108),Z2856,Z4046⟩,⟨Z906,(R (R Z2166 u108 108) u110 110),(R (R (R Z3207 u94 94) u110 110) u125 125),Z4136⟩⟩,⟨⟨Z155,Z1202,(R u121 Z2529 121),Z3757⟩,⟨(R u26 Z454 26),(R u93 Z1594 93),Z2700,Z3972⟩,⟨(R u7 Z720 7),(R u37 Z1906 37),Z2911,Z4080⟩,⟨Z945,(R u44 Z2228 44),(R Z3261 u125 125),Z4156⟩⟩,⟨⟨Z285,(R u121 Z1276 121),Z2593,Z3914⟩,⟨Z496,Z1729,Z2784,Z3991⟩,⟨Z775,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z4099⟩,⟨Z1002,(R (R Z2325 u110 110) u125 125),Z3325,Z1002⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1109,Z2415,Z3475⟩,⟨Z334,Z1392,(R u60 Z2652 60),Z3939⟩,⟨Z575,Z1799,Z2817,(R Z4015 u22 22)⟩,⟨Z864,(R u121 Z2093 121),(R u121 Z3037 121),Z4121⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1167 71),(R Z2486 u108 108),Z3661⟩,⟨(R u1 Z389 1),(R u30 (R (R Z1524 u22 22) u29 29) 30),Z2676,Z3958⟩,⟨(R u30 Z662 30),(R u37 Z1880 37),(R (R Z2880 u64 64) u184 184),(R Z4066 u96 96)⟩,⟨(R Z914 u90 90),Z2170,(R (R Z3232 u64 64) u191 191),Z4141⟩⟩,⟨⟨Z178,Z1215,Z2560,Z3868⟩,⟨Z462,(R Z1604 u96 96),(R u101 Z2736 101),Z3976⟩,⟨(R u71 Z733 71),(R u101 Z1932 101),(R u57 Z2923 57),Z4084⟩,⟨Z952,(R u60 (R u44 Z2235 44) 60),Z3298,Z4161⟩⟩,⟨⟨Z291,(R u30 (R u26 Z1305 26) 30),(R Z2618 u179 179),Z3919⟩,⟨Z509,Z1750,Z2791,Z3995⟩,⟨Z785,Z2025,(R u121 Z2977 121),Z4103⟩,⟨Z1019,Z2343,Z3353,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1123 u94 94),Z2430,Z3521⟩,⟨(R u7 Z343 7),(R (R (R Z1443 u90 90) u96 96) u124 124),(R u60 Z2656 60),(R Z3945 u96 96)⟩,⟨(R Z595 u108 108),Z1818,Z2837,Z4038⟩,⟨(R u26 Z879 26),(R u121 Z2106 121),(R u121 Z3041 121),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R u57 Z2493 57),Z3670⟩,⟨(R u65 Z421 65),Z1560,Z2683,Z3963⟩,⟨(R (R Z701 u94 94) u110 110),(R u101 Z1891 101),Z2888,(R Z4070 u96 96)⟩,⟨Z919,Z2214,(R (R Z3236 u64 64) u191 191),Z4146⟩⟩,⟨⟨Z182,Z1227,(R (R Z2567 u58 58) u178 178),Z3898⟩,⟨Z477,(R u37 (R u1 Z1672 1) 37),Z2754,Z3982⟩,⟨(R u71 Z742 71),(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4088⟩,⟨Z964,(R u44 Z2241 44),(R (R Z3315 u96 96) u124 124),Z964⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1362 u28 28) u155 155),Z2639,Z3923⟩,⟨Z522,Z1754,Z2795,(R (R Z4002 u22 22) u96 96)⟩,⟨Z797,Z2048,Z2999,Z4107⟩,⟨(R (R (R Z1044 u5 5) u22 22) u29 29),Z2351,Z3385,(R (R (R Z1044 u5 5) u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1128 u94 94),(R u44 Z2436 44),Z3613⟩,⟨(R u71 Z363 71),(R (R (R u93 Z1495 93) u94 94) u125 125),(R u60 Z2661 60),Z3949⟩,⟨(R u93 Z628 93),(R Z1866 u108 108),Z2845,Z4042⟩,⟨Z894,(R (R Z2142 u58 58) u170 170),Z3158,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1191,(R u121 Z2516 121),Z3692⟩,⟨Z436,Z1572,Z2692,Z3968⟩,⟨(R u7 Z710 7),(R u101 Z1898 101),Z2907,(R Z4074 u96 96)⟩,⟨Z938,(R Z2220 u108 108),Z3247,Z4151⟩⟩,⟨⟨Z186,(R u57 (R u26 Z1245 26) 57),Z2589,Z3905⟩,⟨(R Z487 u90 90),(R u101 (R u65 Z1703 65) 101),Z2770,Z3987⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z2934 121),Z4092⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z2278 37),Z3319,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1366 u28 28) u155 155),Z2644,Z3928⟩,⟨Z529,Z1758,Z2799,(R Z4006 u22 22)⟩,⟨Z811,Z2053,(R u60 (R u57 Z3003 57) 60),Z4113⟩,⟨(R u93 Z1058 93),Z2392,Z3412,(R u93 Z1058 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1105,Z2411,Z3470⟩,⟨(R u71 Z331 71),Z1389,(R u60 Z2649 60),Z3936⟩,⟨Z546,Z1765,Z2811,(R Z4011 u22 22)⟩,⟨(R u65 Z853 65),Z2061,(R u57 Z3014 57),Z4118⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),(R (R Z2483 u108 108) u110 110),Z3645⟩,⟨(R u71 Z369 71),(R u30 (R u26 Z1513 26) 30),Z2666,Z3954⟩,⟨(R u93 Z644 93),(R u37 Z1873 37),Z2857,Z4048⟩,⟨Z909,(R Z2167 u108 108),(R (R (R Z3208 u94 94) u110 110) u125 125),Z4138⟩⟩,⟨⟨Z158,(R Z1203 u22 22),(R u121 Z2532 121),Z3823⟩,⟨(R u26 Z456 26),(R u93 Z1595 93),(R Z2722 u181 181),Z3973⟩,⟨(R u7 Z722 7),(R u37 Z1908 37),(R u57 Z2919 57),Z4081⟩,⟨Z947,(R u60 (R u44 Z2229 44) 60),(R Z3263 u125 125),Z4157⟩⟩,⟨⟨Z287,(R u121 Z1277 121),Z2594,Z3916⟩,⟨Z499,Z1732,Z2786,Z3992⟩,⟨Z777,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z4100⟩,⟨Z1004,Z2332,Z3327,Z1004⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1112,Z2418,Z3501⟩,⟨(R u7 Z339 7),Z1393,Z2653,Z3940⟩,⟨Z578,Z1813,Z2824,(R Z4016 u22 22)⟩,⟨Z868,(R u121 Z2096 121),(R u121 Z3038 121),Z4123⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1169 71),(R (R Z2487 u108 108) u110 110),Z3663⟩,⟨(R Z410 u137 137),Z1553,Z2677,Z3959⟩,⟨Z679,(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),(R Z4067 u96 96)⟩,⟨(R Z916 u90 90),(R u44 Z2175 44),(R (R Z3233 u64 64) u191 191),Z4142⟩⟩,⟨⟨Z179,Z1220,(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨Z467,(R u30 Z1608 30),(R u101 Z2742 101),Z3978⟩,⟨(R u71 Z736 71),(R u101 Z1934 101),(R u57 Z2925 57),Z4085⟩,⟨Z954,(R u60 (R u44 Z2237 44) 60),Z3304,Z4163⟩⟩,⟨⟨Z293,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2619 u179 179),Z3920⟩,⟨Z512,Z1751,Z2792,Z3997⟩,⟨Z788,Z2028,(R u121 Z2978 121),Z4104⟩,⟨Z1020,Z2344,Z3359,Z1020⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1124 u94 94),Z2432,Z3545⟩,⟨(R u7 Z344 7),(R (R (R Z1446 u90 90) u96 96) u124 124),(R u60 Z2658 60),Z3946⟩,⟨(R Z596 u108 108),Z1831,Z2839,Z4039⟩,⟨Z880,(R u121 Z2109 121),(R u57 Z3106 57),Z4129⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),(R u57 Z2497 57),Z3689⟩,⟨(R u65 Z422 65),Z1562,Z2685,(R Z3965 u96 96)⟩,⟨(R (R Z702 u94 94) u110 110),(R u101 Z1892 101),Z2896,(R Z4071 u96 96)⟩,⟨Z922,(R Z2217 u108 108),Z3244,Z4147⟩⟩,⟨⟨Z183,(R Z1233 u96 96),Z2577,Z3899⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),Z2758,(R Z3984 u96 96)⟩,⟨(R u71 Z745 71),(R Z1957 u110 110),(R u121 Z2930 121),Z4089⟩,⟨Z966,(R u60 (R u44 Z2242 44) 60),(R (R Z3316 u96 96) u124 124),Z966⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1363 u28 28) u155 155),Z2641,Z3924⟩,⟨Z523,Z1755,Z2796,(R Z4003 u22 22)⟩,⟨Z799,Z2050,(R u60 (R u57 Z3000 57) 60),Z4108⟩,⟨(R u93 Z1051 93),Z2382,Z3386,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2444,Z3632⟩,⟨(R u71 Z365 71),(R (R (R u93 Z1496 93) u94 94) u125 125),(R u60 Z2662 60),Z3950⟩,⟨(R u93 Z631 93),Z1867,Z2847,Z4043⟩,⟨Z897,Z2152,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1199,(R u121 Z2519 121),Z3746⟩,⟨Z440,(R u93 Z1590 93),(R Z2694 u124 124),Z3969⟩,⟨(R u7 Z713 7),(R u101 Z1899 101),Z2908,(R Z4075 u96 96)⟩,⟨Z940,(R Z2221 u108 108),(R Z3258 u125 125),Z4152⟩⟩,⟨⟨Z187,(R u57 Z1250 57),Z2590,Z3906⟩,⟨(R Z490 u90 90),(R u101 (R u65 Z1704 65) 101),Z2780,Z3988⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z2936 121),Z4094⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2313 101),Z3321,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z320 71),Z1372,Z2645,Z3930⟩,⟨Z535,Z1759,Z2800,(R Z4007 u22 22)⟩,⟨(R u1 Z814 1),Z2054,(R u57 Z3010 57),Z4114⟩,⟨(R u93 Z1060 93),Z2394,Z3424,(R u93 Z1060 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
