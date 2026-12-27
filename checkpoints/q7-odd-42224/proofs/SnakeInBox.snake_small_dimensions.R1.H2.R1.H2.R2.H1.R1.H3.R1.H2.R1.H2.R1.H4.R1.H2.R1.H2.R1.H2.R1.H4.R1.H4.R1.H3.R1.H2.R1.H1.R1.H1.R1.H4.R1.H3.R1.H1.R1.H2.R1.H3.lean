import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s505342 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1071984270166999206) (lf 1106053) (lf 1106053)) (node (lf 10805813401) (lf 17114710238) (lf 10805813401) (lf 10805813401)) (node (lf 12685107373) (lf 138548935098396) (lf 12685107373) (lf 12685107373)) (lf 972895731106496662)) (node (node (lf 1630343) (lf 139104127590605) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 3391797) (lf 100616656707747) (lf 100616656707747)) (node (lf 117111747289221) (lf 14228570196) (lf 117111747289221) (lf 117111747289221)) (lf 121510733455517)) (node (node (lf 5704491029) (lf 2056437) (lf 5704491029) (lf 5704491029)) (node (lf 3288719399) (lf 3457381) (lf 3288719399) (lf 3288719399)) (node (lf 14027432133) (lf 2080963) (lf 14027432133) (lf 14027432133)) (lf 1826911)) (node (node (lf 1261025489527668744) (lf 16980598971) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 828762948696850582) (lf 2080903) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14698602707) (lf 15302574180) (lf 14698602707) (lf 14698602707)) (lf 1013431976446263456))) (node (node (node (lf 1597587) (lf 128108608659625) (lf 1597587) (lf 1597587)) (node (lf 15100813465) (lf 3482023) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 125355600674856) (lf 16980091053) (lf 16980091053)) (lf 119311441764505)) (node (node (lf 756683911430455428) (lf 16040943847) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 127005875364007) (lf 3522869) (lf 127005875364007) (lf 127005875364007)) (node (lf 963883583311200390) (lf 1884342) (lf 963883583311200390) (lf 963883583311200390)) (lf 123709890928797)) (node (node (lf 117108525670533) (lf 2056419) (lf 117108525670533) (lf 117108525670533)) (node (lf 26941055115281) (lf 3416479) (lf 26941055115281) (lf 26941055115281)) (node (lf 15906480325) (lf 2080840) (lf 15906480325) (lf 15906480325)) (lf 140202833862815)) (node (node (lf 120407194837147) (lf 16846250171) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 13892780056) (lf 12416639129) (lf 12416639129)) (node (lf 186923151433748) (lf 125359358771296) (lf 186923151433748) (lf 186923151433748)) (lf 15504007331))) (node (node (node (lf 11074084997) (lf 15906726117) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 3293455) (lf 55528357437477) (lf 55528357437477)) (node (lf 12617973920) (lf 12215222316) (lf 12617973920) (lf 12617973920)) (lf 9224371956933029675162)) (node (node (lf 3288604689) (lf 140203773485287) (lf 3288604689) (lf 3288604689)) (node (lf 1333091880732491784) (lf 3539273) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1477224663142154248) (lf 15436562490) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 139103053717709)) (node (node (lf 118209782145171) (lf 1728691) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388627) (lf 1695879) (lf 12282388627) (lf 12282388627)) (node (lf 1695943) (lf 2080847) (lf 1695943) (lf 1695943)) (lf 9371950412022486253726)) (node (node (lf 2214846487) (lf 1139548161054703836) (lf 2214846487) (lf 2214846487)) (node (lf 1126003273486450842) (lf 138548666662936) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9003002018649834406036) (lf 15436906596) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9003074085041039229124))) (node (node (node (lf 13221798021) (lf 16980484325) (lf 13221798021) (lf 13221798021)) (node (lf 125905692565667) (lf 3178785) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 15436447788) (lf 1630403) (lf 1630403)) (lf 68725718556701)) (node (node (lf 1220629) (lf 15973843176) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3539285) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794253) (lf 1753283) (lf 1794253) (lf 1794253)) (lf 9298167940976811344076)) (node (node (lf 1253401) (lf 16443547861) (lf 1253401) (lf 1253401)) (node (lf 169328817504276) (lf 15033491552) (lf 169328817504276) (lf 169328817504276)) (node (lf 15101206733) (lf 15436775508) (lf 15101206733) (lf 15101206733)) (lf 123710025212065)) (node (node (lf 10625756950164884652048) (lf 1139544861982818492) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8389107771) (lf 102265050841116) (lf 8389107771) (lf 8389107771)) (node (lf 119311441748167) (lf 2080998) (lf 119311441748167) (lf 119311441748167)) (lf 9003074083391570215076)))) (node (node (node (node (lf 1335429) (lf 1044962122311188646) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 1024097) (lf 10805813393) (lf 10805813393)) (node (lf 12685107357) (lf 17046929436) (lf 12685107357) (lf 12685107357)) (lf 999917878962077846)) (node (node (lf 1122313) (lf 139104127590573) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 3424565) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377182341) (lf 1753270) (lf 125908377182341) (lf 125908377182341)) (lf 139103053766813)) (node (node (lf 86321931657363) (lf 2007267) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 3506533) (lf 16040452263) (lf 16040452263)) (node (lf 14832771277) (lf 15033172040) (lf 14832771277) (lf 14832771277)) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 17114816747) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101167352037526) (lf 85772107743256) (lf 101167352037526) (lf 101167352037526)) (node (lf 14430134419) (lf 1884374) (lf 14430134419) (lf 14430134419)) (lf 1013430876934635680))) (node (node (node (lf 1597603) (lf 15638257833) (lf 1597603) (lf 1597603)) (node (lf 15100813457) (lf 3514795) (lf 15100813457) (lf 15100813457)) (node (lf 16980091037) (lf 15436415016) (lf 16980091037) (lf 16980091037)) (lf 123709622509721)) (node (node (lf 9961593105864873607174) (lf 17114718443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 3408201) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035941177349128326) (lf 16912924796) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139103322218701)) (node (node (lf 702645114753925252) (lf 2056403) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1369121227842879504) (lf 3441021) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15906611405) (lf 14228774996) (lf 15906611405) (lf 15906611405)) (lf 140202699612375)) (node (node (lf 120409073885339) (lf 16846119099) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107875993) (lf 14362542104) (lf 101717107875993) (lf 101717107875993)) (node (lf 186922681532436) (lf 15436873824) (lf 186922681532436) (lf 186922681532436)) (lf 195720318328900))) (node (node (node (lf 11074117765) (lf 16980484331) (lf 11074117765) (lf 11074117765)) (node (lf 6778331173) (lf 3408153) (lf 6778331173) (lf 6778331173)) (node (lf 1540256) (lf 13087637548) (lf 1540256) (lf 1540256)) (lf 1810525)) (node (node (lf 10805715081) (lf 140203773452463) (lf 10805715081) (lf 10805715081)) (node (lf 1044936279962468516) (lf 3391829) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1477224663142137864) (lf 138550948364346) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 121510330736797)) (node (node (lf 118209782210711) (lf 1126034062429536434) (lf 118209782210711) (lf 118209782210711)) (node (lf 20670021668) (lf 14228185172) (lf 20670021668) (lf 20670021668)) (node (lf 1827023) (lf 2080975) (lf 1827023) (lf 1827023)) (lf 1843297)) (node (node (lf 14966595743) (lf 1139548161054703804) (lf 14966595743) (lf 14966595743)) (node (lf 1548349) (lf 17046896664) (lf 1548349) (lf 1548349)) (node (lf 9002984002601856041108) (lf 138553766936676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9003074085041039229092))) (node (node (node (lf 1122439) (lf 15906676941) (lf 1122439) (lf 1122439)) (node (lf 125905424130181) (lf 3408169) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 138550008840236) (lf 1613893) (lf 1613893)) (lf 123709890978005)) (node (node (lf 1946361877) (lf 15973843152) (lf 1946361877) (lf 1946361877)) (node (lf 1053944578930204834) (lf 3318163) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1794255) (lf 15033983072) (lf 1794255) (lf 1794255)) (lf 9298167940976811344028)) (node (node (lf 1261025489527685140) (lf 17114833147) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101717107957927) (lf 1884295) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556881) (lf 138552693194836) (lf 123709085556881) (lf 123709085556881)) (lf 1013431976714764496)) (node (node (lf 10805829789) (lf 140204511707358) (lf 10805829789) (lf 10805829789)) (node (lf 4094009373) (lf 14362574876) (lf 4094009373) (lf 4094009373)) (node (lf 122610110881991) (lf 17047715964) (lf 122610110881991) (lf 122610110881991)) (lf 9003074085041038983332)))) (node (node (node (node (lf 1597573) (lf 1071983720075411622) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 3416479) (lf 15100813469) (lf 15100813469)) (node (lf 103916399599773) (lf 14362673192) (lf 103916399599773) (lf 103916399599773)) (lf 999917328870719638)) (node (node (lf 40134926082057) (lf 130307497500845) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875314855) (lf 3473717) (lf 127005875314855) (lf 127005875314855)) (node (lf 954875284410613892) (lf 15033876576) (lf 954875284410613892) (lf 954875284410613892)) (lf 123709890928845)) (node (node (lf 117108257235091) (lf 2007251) (lf 117108257235091) (lf 117108257235091)) (node (lf 130853629149350) (lf 3482023) (lf 130853629149350) (lf 130853629149350)) (node (lf 15906513101) (lf 1884232) (lf 15906513101) (lf 15906513101)) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 17114816731) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100617260679318) (lf 12215058456) (lf 100617260679318) (lf 100617260679318)) (node (lf 1744981) (lf 16913186940) (lf 1744981) (lf 1744981)) (lf 15504023779))) (node (node (node (lf 873787397950718084) (lf 1941613) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3547567) (lf 1351717) (lf 1351717)) (node (lf 1135011022429847708) (lf 138549740404776) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16846135515)) (node (node (lf 1433745) (lf 17114718439) (lf 1433745) (lf 1433745)) (node (lf 1384489) (lf 3457353) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 2080950) (lf 44535120437257) (lf 44535120437257)) (lf 123709890863261)) (node (node (lf 1237015) (lf 2056371) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 10201653272) (lf 12550856883) (lf 12550856883)) (node (lf 14832738445) (lf 15033172047) (lf 14832738445) (lf 14832738445)) (lf 140202699579551)) (node (node (lf 1286173) (lf 2072701) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 123155503644696) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 138553498501216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 195720318328868))) (node (node (node (lf 11074183301) (lf 139104127639781) (lf 11074183301) (lf 11074183301)) (node (lf 6778363941) (lf 3473689) (lf 6778363941) (lf 6778363941)) (node (lf 1507488) (lf 13892943916) (lf 1507488) (lf 1507488)) (lf 68725987057749)) (node (node (lf 14026940553) (lf 16040960209) (lf 14026940553) (lf 14026940553)) (node (lf 1044936279962468488) (lf 3473749) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1695949) (lf 17047175226) (lf 1695949) (lf 1695949)) (lf 139103053717661)) (node (node (lf 6715326495144419672198) (lf 16980549861) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 20670021652) (lf 1753223) (lf 20670021652) (lf 20670021652)) (node (lf 1958095) (lf 14363033684) (lf 1958095) (lf 1958095)) (lf 6510321745)) (node (node (lf 1318945) (lf 1139548161054572732) (lf 1318945) (lf 1318945)) (node (lf 4094124077) (lf 94568469331996) (lf 4094124077) (lf 4094124077)) (node (lf 9003002017000365523092) (lf 17047519332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8707908163813707907236))) (node (node (node (lf 1237127) (lf 16980484301) (lf 1237127) (lf 1237127)) (node (lf 774711505958748292) (lf 3457321) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 55531042054213) (lf 17047060524) (lf 55531042054213) (lf 55531042054213)) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 15973810384) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 3490145) (lf 1417261) (lf 1417261)) (node (lf 1794243) (lf 1884355) (lf 1794243) (lf 1794243)) (lf 9298154428528259072156)) (node (node (lf 1261021641035644936) (lf 16980599019) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101167352135846) (lf 16912539772) (lf 101167352135846) (lf 101167352135846)) (node (lf 15101206673) (lf 17047388244) (lf 15101206673) (lf 15101206673)) (lf 1013431976714764448)) (node (node (lf 10805829785) (lf 17114808558) (lf 10805829785) (lf 10805829785)) (node (lf 8389107757) (lf 123155772080156) (lf 8389107757) (lf 8389107757)) (lf 999917878962176198) (lf 131407277777063)))) (node (node (node (node (lf 1204359) (lf 15638257893) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 3449251) (lf 10805780625) (lf 10805780625)) (node (lf 12684992669) (lf 123156577386536) (lf 12684992669) (lf 12684992669)) (lf 123709622509781)) (node (node (lf 684626317392527492) (lf 139104127393965) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875298467) (lf 3506485) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 15302312036) (lf 1630279) (lf 1630279)) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 2007219) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941189365801) (lf 3187075) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832738501) (lf 16912449608) (lf 14832738501) (lf 14832738501)) (lf 140202833862871)) (node (node (lf 7969822190145161576584) (lf 17114816699) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416639145) (lf 13087473688) (lf 12416639145) (lf 12416639145)) (node (lf 186923151433796) (lf 2080982) (lf 186923151433796) (lf 186923151433796)) (lf 15772475619))) (node (node (node (lf 10000343173) (lf 68726792429613) (lf 10000343173) (lf 10000343173)) (node (lf 3020234789) (lf 3162383) (lf 3020234789) (lf 3020234789)) (node (lf 1540280) (lf 17047027752) (lf 1540280) (lf 1540280)) (lf 14832853147)) (node (node (lf 927837191354318982) (lf 17114718383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1333088032240467976) (lf 3490121) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1477220814650114056) (lf 123157785346106) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 139103322218653)) (node (node (lf 118209782161559) (lf 1859763) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388643) (lf 1597575) (lf 12282388643) (lf 12282388643)) (node (lf 8707854109071898083468) (lf 16913129596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9371954918371161129118)) (node (node (lf 103914654638229) (lf 1711436585126035516) (lf 103914654638229) (lf 103914654638229)) (node (lf 1126003273486450858) (lf 15436283928) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8117540287063797563540) (lf 17047486560) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 195719848296484))) (node (node (node (lf 13221666949) (lf 139104127639725) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130211) (lf 3490073) (lf 125905424130211) (lf 125905424130211)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (lf 53332555767837)) (node (node (lf 10134659219) (lf 130857723298000) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 3490133) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679555) (lf 14228676692) (lf 1679555) (lf 1679555)) (lf 139103053652125)) (node (node (lf 7895918115861830975622) (lf 16980549845) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 20669825044) (lf 15033171975) (lf 20669825044) (lf 20669825044)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (lf 12986944728738600452128)) (node (node (lf 53328528777241) (lf 1139548160517701820) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094124061) (lf 12215091228) (lf 4094124061) (lf 4094124061)) (node (lf 9003002018649834291348) (lf 16913318012) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 9003056068993060733092))) (node (node (node (lf 1368199) (lf 16980484269) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 3309873) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1491016) (lf 125908377247941) (lf 125908377247941)) (lf 139103053766869)) (node (node (lf 5704458261) (lf 15839592656) (lf 5704458261) (lf 5704458261)) (node (lf 1062952877763674252) (lf 3514795) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053962173398220994) (lf 16913031292) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 9298167940976408625308)) (node (node (lf 1261025489527685128) (lf 16980599003) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101167352135830) (lf 2080775) (lf 101167352135830) (lf 101167352135830)) (node (lf 14430150867) (lf 15034138720) (lf 14430150867) (lf 14430150867)) (lf 1013431976714698912)) (node (node (lf 15100813471) (lf 17114808542) (lf 15100813471) (lf 15100813471)) (node (lf 8389107741) (lf 15436316700) (lf 8389107741) (lf 8389107741)) (lf 999917878962176150) (lf 1071984270166999238)))))
set_option maxRecDepth 524288 in
private def p505342 : Prog := (q (q (ReplayFast.packedGroup 6 0x46409440bd823204aa05bc1c703b9010605e8041016e076417a40b7816e044c042818c816f0c54189826d05060c7418b81bf026e0672020c1f501da0102040c05301bd01061368165010202dc0c981b9008200fc13040418372010417140b7822204e408080cd022603c409d808b037a02dc0a5814d017d04ee00e801f01c9041612680dc810309b40b2808107a50106020826081df083409d40ed86fa03b205cc0cd020a09a405c80ee826f08ac13e40ed83f6041c136816501da04dc089808300f60f64017822f04fa0dfc0a1814b047507ee14182d883eb02f4188815506fa0bdc0ecc0ff008206ee0c98260837303fc07c82f8831f083411d418d85060c5a0aac283064904ee1168238826b00ac14782c70531044609a813b037903c60c6818f01e103b609a813b037102f611f80bd03260bcc07e828306de02241308367065a00e41ed80e9009e0192040c081011204e205ec1bb017a03b4088415382aa054c140411181fa064c194810d02220c9c107828701a5044604a808f06110436116820703ca08040ff801f0232054411e8159079902f60dd83d5037608fc05e826d05ce0b34174810d050209fc0df822f0116044a086c1c705d503b60dd823f017a09b407681f505ce0b3417480e703b209fc126826706fe03740d680a3021a022c08841d983b204520fac0eb01120452076c1bb047e0b9404480ec837f099c1bf81ad021906ee14181ba8207033408180f0827b07ec12181f4826f04dc09e81b8837708fc17681bb01d20c920ddc26d02ca04e40408114827306fc09c81ba847f00fc0c9823f05090a4e116827a851307940ff428581fa035206cc0f901b107fe11681fe839f039c1d441838302060c0b081ce84c3035411fc39502d1089e01d821380c20b2406a417781ee03520b7c16f048a05da0e8c19502d1068e07c80d482430e9414e40f581260dd2039c25b06a609741a0828b06ba0e1c12081a306de01cc1ba83e1079d01ce12d81a306de0d4c12e834105160d741c3824b048201cc1f0817080e7096c170828b06ba00e41d983530682092c113824104260e8c1db825d070e068c1b783df00de05b4090804b006e097c0a081db00e607440c0812b02360d24130833501ea0bcc1c580d505420a94142828905260b040308025061e07bc04a831d041608fa1d9c25b03460dbc14583e106b908761c082aa8347096c11382f306a609741a083b704820ecc0a4821d0076068c18143b384b60d4c12e834105160d741c3824b048205d401c821d8716096c11382f304c20cd4120825d06820d4c1db80f501aa0a84142829300c2008c1bc832d043a068c181834907ae0c3c07381b6844f096c1a9825d06820a2c1ae8387076e089c1ba811f0765089e12d824106820d4c1db828b06ba089c18e825d070e098419a80f5012a0f8a1d9c24b04820f940b64227844e0eca1f1c24b0482034c1528289058207bc1b3811b031205b21c5c25b06820d4c1db828b06ba09741c383e305e60f9c01c824104c20cd407a824b07ca05b40a483a302120c741c583cf06e90e2e04a83e9071603621f4c11b03dd0f9e12d828b06ba0f8c179824104ba0d041a98387049605c41f2c18906cd0f8e12d825d06820d4c1db828b06ba0e1c1f283e706de01d41f143e780ea01dc1ddc3bb06050f9612d835304ba0d04145835d070e0edc1258241065a03a417983e502da0f841b78077060608740d143e584b601d41a9825d06820a2c1ae8387076e09040a481a3060601dc1b783e387be0f860c3836687bf092c12081e3028205b21eec28905390ad610381f284f307bc15a816a80a3014407041a38346042c13c43d780ee0ed601280608517096c1a0835304ba0a2c0d1810b04b609041a0835307690ade01f816a8517096c130833506820d4c1db824904820c0c07b804101aa0a9c14582b706f20d240b5811b023a0dd411083d68427096c1a08353042503d61a9834101e603dc07a8303063a068c11382788143028406e42a3823e07e214bc2bf052d0a1e1518287059609ba1edc18b07b30a0c1b7439381ea0e4a1ebc20703e10f5604483d381d204521e8c08701db03b408a43cf849605b412e825f023e04fa1e6c22d06fe07fc13d81c7025108f6116823c84e3095410c8270879708c413e43c9838605840be43c7849209f217dc30305fe0bec17e828306020f1612d83ac85f70bec17f83030787071c1168280876b09dc13a8213842608741da43c1807e03521dfc1ef0716034a13bc277048209e21dec08502290eee08581108773071c13f43b784ba0ed612f813e836b06d40858274876704241d143b183ca07c211fc21f047d051e0a4814704e10ebe12d8270875b08b413e43ab81ae0e2c0f742b585820b1415a43a98146038a1d3c0a301690e9614482a4874709cc13c825d070d088e12a822304e50cde19b800c874302240f1439f836a09d21cec25b04e50e6e0d38170857b0afc15e42a982be06020cec1ad033a04fa146c28d05510e660af817c872f0174164c2a105920a4a1cac38f054d0e4e04780d2872303cc089408b80fe022c017438f85160ada1c6c15d03bd0e2e1528389858a0b021c3c19f036204fa159c2c905650e160d3827087070a1c151438185920a821bfc26304ca04fa1bec107010a044a0dbc20b014a02d20b3c11d02cd068e0d181b7027d) (q (ReplayFast.packedGroup 6 0x9941bb8347004a081c0c0406f80be011c036c3ad007e01bc1bb405f808e00fc1bd810b00620dd404980d7054e0a941c78389043e08fc0b44031808e0a2c0b2825504ea088c0c98030808f067c09c825b008e0d5c141835a808f067c09c826704b6011c04c806d00be06e417d828300760d3416b8369065e068c04982a7054a0d0c14b83dd07120094048807b820200ae05780c10055017e0cf813904b6011c133805e80db067c09c826304ca045c023826704b60904126824900be0a0c19282fd065e00ec0bb82a7054a0a5c1ee8343004a017402680e5040e027c0fb808d015d017e1b68333060203dc1138025068d011e0cf813904b60264023819f0272099c126806d05060c941b4832f012603e409d80d3054e0a9414b838901220c5c083834300ea01ec012805f015206f2036c04700da067c09c826304ce096c125824104920cac1b282dd066606841b98093068e08741168025050205ec102809f015202bc03d829b020e0e041c9831a808f067c09c825b008e02660d98376808f067c09c826304ca045c133825b04960904124804705060d7c19780f9040e07640fb81f1028608ac046820d0072064c06c4049800a0272023c11700da0cac199813f034205d41a380390092011c0128137013208bc18d804d072e0e4a09cc19f02720eb41ac41b385060daa08fc283023d04e60cf81b3023f0eb41b541178246047c09c80090016045a0d9c283033e09a411e81b3078a0daa0d9c257036a0f141a2822505fe009401d8077036509a60cf8269047a09cc0d8825906d60d7c19281e502be09f4129827f0462034406781cb000a0032139c259075a0d1417f80250432089c079839c836309640d8826b84420eba134c259036a08f61d68376833f0dbc1ae819f00e608ea0cfc36f033e08ee141837a833f0dbc12b8349004a054c11381b50605054e12b80f3073e09d40a58273033e054a11bc25b0525060611e8291004101be12d8255043207fc1358272802f095c00b404b845a0d6200bc25b038e057c0c381a704ee05fc00b827503ba00dc037804a826302fc11d8362804308b4103823b046e049c0ab8130803b0074010818082fb02f40be41fb861a07ec1a34217842e0d220fdc37303f60d6a00fc01d003e038a018c30f06ba0c740478030842f0c3c1ba81fb06b9054e181802d01f6085c18e40a382a6028a104c15304d102060a9808082bb054c0ae407b82a601ea002c153000900260a980088017054c005408b82a6022a017c153005d05c618e80fd06f5025e04b83c080c308240304097872a0a5200bc16d002e05c2030c097016500c601f829d02d100ae02e806100e200c4015421d82da05c401c811b075504be02e812f009a049c15441f383e207cc08d808d02660874069423d807e08f214fc1d106e508f615882ab051a0acc11e41d1812600fc0fd80d7068e0d0c153838f03a10a761ca80d68473081c108823882030404058429982e2005c08941b380c20b2406b41a186b60c040d981a1027d08f615b80d7023608f214ac11d056d089e03b822682a7054c1a9422581260dc204cc099044a0a8a0a5c273029609d20b4c03f02d106be0d7828b04e905560aa832a81b30a1c06c42918436084409f428f81d2037a10fc20d043e07b404a831c84ef057c13b428981ce043a0ecc20703b1025e10480968023039c008427784ae09da0a6c1e5056904860a6832c8107086404140bd804202f2016c353000a00b2080c12101a503b6098810100bd028e0cd81a5001500b61a9800b00120492008c0ed014600b400880b2817f008405f402d805a009c07641098212043a02bc0d100ad0a1605180dc84f302cc00880b48143033c0504277830e0e6a0e2c1c504ca09fa007c065001e019a138c0cf023101460688050812f079404d80970232080a135c0f3037509a600480050095094602781890551090e106823f832609da114c11d04f1080612b83848107081c0f2825503e101ee041807a83cf08a40f38200847308a411c407b80f600ba11dc2070511057611d828102ba0724017423d811a07da0fdc11d03f508be06780a701c9060e11683c7040902060c0818304a20202115c15f02d907ee01f81fa802b00540fb41ff80e609c2061c0c304f9033606680de83f7024c1d541f5834a05640f141e9833607140ee4177807605da089c0cf01a2045a083c10702250766144822d03b10246107809083b305ec14040cb83d2029c100402b80560a7c06541bf838e077a09fc34f001600140048136826b0d2c09f4079826a01e209fc005027d06f602680e4833b0e5401e4091812207b20c6c04d00b900f601e819702d1054608e81ee8203040414a413f801604fa081c241049605c2035c06b04d6040a0a4c14b029205d20a6c379014e04920a1c241049605ca09fc009027d003616c800c826f0b7409b413f85a60cda095c2d5025504a616d8128824b0b84092413985a204e208cc021023102fe0a880be817b054405e4139859e04fa005c00b027d0016002813e8013002409f400d8676003209bc33f001904ae19c800c82530cf400641258682003208cc1190019045e08b800c80570aec0154111857e0aba080c2c5055900ae148802a81e306941ef40ed81ce0e9a014c1170249006e00d8028804f006c0134057803a015a02ac01d00a902ae00f80aa817f) (ReplayFast.packedGroup 6 0x2dc01b807f00a9007605280e7020a09fa003c3b904b2098c132805f00b900160058005003a0d64194836b007e039c00a8261032a065c1bb82ff0216043a000c007000204a200ac0f30511001600a801d06d600141b8809900160ca4073825b04ae06d4084827f05fe0c640e0803b00ee03ec04a80d504260a9c15282bd07120d140f781ed025a08340eb8193075d001600e836b0652005404c82590016039c050836304b606d408481b104fe0bfc18c81cb007601dc07d80d5054e0a5c02d804d01be093c06881290246026c002821503f1007600a800b0042007419240218506005401083c5065500860058015003b029407380dd049a0eb200ac00b065a0de4052836701ce01441a4801506ba00fc10580b300c202341148374802b0dbc11d807306f20cb400580e7014a01641b7820b016a09e40a98023004e00cc11383ba8027058c129400d81a209c2005c00b061e0c2c18283c300160c1c141800b061e0c2c1e2830c801700340108013004a002c00a40098012098c118827a801701040e2800b038e0ee41408263009600260d281870146001400481190731002e0058354802b00340128013003a005401f803106b1005600680210026009400e802b0772099c1258015006300340128013003a0f0c015c36106aa00fc024401d838a016400581c70772057c0c3828104c602dc00e8103010a00c4104400b838a0c8c1b183610056002c0248039017e0eb41268241049608b40c1813b029202a40ae4049838a0d8c015800b0126035c152822d02b20e240c781ec8063092c0e38187013e05f4119808a8057098c1e540258026008400682df06a20dd40498031005606a40c98303007603fc06b82a7054a0a1c14b83dd041e0d24012807a8063004c10b402b86ce057c0c3802b0062070c1e4817f024e01341a4802503ba076c03a815701d900c61b38187005a00c401c803b02de0c0c0a0808503c500c61b381870126035c15381f5052e01d41da83488057024c1a882df0062035c15382a5052e0f741c483490122009401580b080630cb401c803b02de0c0c08d806f077d004e009803104ca098c12582410042003402c804900a6010402f83c306b1017e0d281a9030e045c104817280a700340098049038e0a04018826504c6099c1258241049a0084029803f045a00560e3833103460a9c05e8345052e0052029c05d038e0a041ac8321026a08cc09d80530116077a02ec187022e08aa024c131002500c600680130772017a00ac025031a0612009c02104da00340e982df06a2004c00a835d007e00c41818085069200940838171063a0f04109808f054e040414b80c7019201740388078802b09040248015060501261bc8367069200940c3803b01fe03541538297022204bc109811b00ea07d41158239033600b200ac367030e090404281a9013e02ba009c379065a0084006801506ba00fc0208031060602141c8806b0782091c12282a7052e0e3c15b811b00920d24012805d009a081c083821b02b208bc0a7813d00260272024c01506ba00fc018830306ce0de419682e10692009405c805d005a01340e1819101ca0e34034804880d7003400a835d06f20214035839107820a9c1c7820704360adc08d83b080d700340428021002a0d74020836706f2079419682e10692009405c802d038601ac0b0819103be0cd4129806902ae03e40678207020e0e3405d83bd03e600bc06d8235018902e611c8378815f0d9c1bc81e5065a078c0ee8157038600b41a4802500de081c10881f280df09b407c817101720cd2024c0a9005d00561b3837903ca0cb412c815f030e094c06880cf040e0494091801502e500860068021009201bc1bb836505ba071c1dc81c50502098c119813f011607ec04fc18701e101be12d83b904b6017e1d6836280930034010837b06ea024c1b38217034e095c0af8187043900860108049007e017c126824104b6099c131826506560ddc1b282dd066604fc0e382810466022c02981bf032606b413080f70601014e0ad8145028200bc1d8805303fa039202fc05f00db01b41dc836304fa0714118800a80db09540d5826a80930124120824b04b6098c132835b06ca04fc08b8187034a05b2024c04900bf0ee41b2404987720d540d88201042a0714005c0050012002c095402185c20cb41bc836706f607940398255008e0d7401f802106060124130819303fd012603980f301f6088c18e4047834e057c0c38253053208aa010c10b035d0036023803f0042003414182fd0063066407f8260801b00c4006836b078a0db2006c04700420034024803102ca0f140fd4049807e089417f819d01ad00360188047007e01241b5835f06da096c12a827d04fe08c40e5800d0296088407981bb075d0036004800500160032024c0310042011c01f806d04b6099c1808333007b065c07b826080630084023803f06de0dec1818197007a098415c80f3051a00c407a80d68043011c02f826d0042074414183688043011c02f83d9007e01bc124824104ce098c132828306d60c941a1832f004a03e40d18213054e01d4088838f056e08b410381070042046c065821b009207da037c11f07b1017e023805f00de027c12d829e813f011c02f806f075a00fc1bb8371044a042c06b82a7054a0e3c1c48169048607b2037c05f008e01bc124824104b6))) (q (ReplayFast.packedGroup 4 0xd400183a100820dea006c367065a013c1288045001a04840704013807200041798367065a013c07480cd066a0dbc040800d01c20484022804306ba00f4181400583ca081c12a8013019e029c12981790405000e0f282e1000a020c12a80730026051c001802880270794170821901060954039814d003204940898012802b03ac05280e280230734017400b82220e3c099816b004600e40314007810e01f4017400584aa069c023822b04ba097c08b400180160014008800706c60ca40e380e704fe028412680010061001e00280110016016400a81c7003a0c7c013800706420f04153838f052a04341934007801600440028059002a071c00e80170656009c0af8025000e0bdc193803b01aa008410580ee802f016400580050022005401381c7003a0c7c12d801700da0c8404b8326804f071c00e8027065603f407f831106fa0bda013c1c7046d0056015832280230014005805905c20cb41bc8367014a00541ae81870416079c008808b004e07d40e1802c804f082c008808b01ce02940db8279004e00d40f0401580160cb41bc8367002a00cc1ba8097069100ce07380a500a20182018c28501160452015c0a501ce007407180dd0392015a012c187010a06a405b4021838e061c0af817f054a0e0c1c482cb03d609bc08d819302de) (q (ReplayFast.packedGroup 3 0x2dc020832103d20022002c00702aa001c0068001001603a400f804f000a0452006c35f05060d92005c2ed05060bc2003c3c500070cb400082f305c20d9c0278003000b03a400380a901c5000e00082f306ce0cb4027800d00020bcc1b3800303160dbc1a4818906ba0cb4074804f000a0dd4049811d02a20b0c1c7800b03aa059a002c00105e60d9c196800303120d740c5836f05060dec145800480070cb400082f306ce013c001800d802a0c3a001c00105e60cb40748367009e003c032800d06ba00e400183750126035c152838902a20d22001c32d00020bcc1b3804f01d2003c0328013015a00341ae80670036) (ReplayFast.packedGroup 2 0xc1b1832900020bbc027837901d20a3c00f824d000e073c002400780060ca400082ef06c6013c1bc828f01d2033c12680e3018602aa002c3d1002209fa001c0030002001400383d507860baa003c00700060014000832305ca0cac0e3818b0112))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok505342 : (runProg 5 (evenMask 217) (s505342,get4 s505342 0) p505342).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h44 h58 h59 h60 h64 h88 h90 h95 h96 h100 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u52 := (R u64 (R u60 (R u59 Z3057 59) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s505342 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z2642 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z796 96),(R (R (R Z3262 u95 95) u123 123) u128 128),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u96 Z1528 96),Z3978,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2796,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z945,Z3564,Z945,Z945⟩,⟨Z1756,(R Z4041 u27 27),Z1756,Z1756⟩,Z2362⟩,⟨⟨(R u26 Z459 26),(R u121 Z2931 121),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u7 Z1135 7),Z3780,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u101 Z1932 101),(R Z4102 u63 63),(R u101 Z1932 101),(R u101 Z1932 101)⟩,Z2382⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R u121 Z3138 121),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1391 u123 123),(R Z3938 u63 63),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u121 Z2102 121),(R Z4141 u43 43),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2486 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z803 96),Z3335,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1541 96),Z3993,(R u96 Z1541 96),(R u96 Z1541 96)⟩,Z2253⟩,⟨⟨(R Z190 u100 100),(R u120 Z2833 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z961,Z3570,Z961,Z961⟩,⟨(R Z1813 u100 100),(R (R Z4045 u27 27) u51 51),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2368⟩,⟨⟨Z484,(R u121 Z2939 121),Z484,Z484⟩,⟨Z1194,Z3875,Z1194,Z1194⟩,⟨(R u101 Z1937 101),(R (R Z4113 u63 63) u100 100),(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2418⟩,⟨⟨Z629,(R u121 Z3149 121),Z629,Z629⟩,⟨(R u96 Z1426 96),Z3950,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2140 u41 41) u44 44) u58 58),Z4147,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,(R u121 Z2529 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z2780 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z877,Z3388,Z877,Z877⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z4000 u27 27),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,Z2325⟩,⟨⟨(R u7 Z342 7),Z2843,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z996 u28 28) u52 52),Z3660,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z4060 u51 51),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,Z2372⟩,⟨⟨Z535,(R u121 Z2944 121),Z535,Z535⟩,⟨(R u121 Z1277 121),Z3920,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z4130 u63 63),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,Z2434⟩,⟨⟨(R u7 Z710 7),(R Z3205 u128 128),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u95 95),Z3958,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2166,(R Z4153 u51 51),Z2166,Z2166⟩,Z2588⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z2790 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z897,Z3469,Z897,Z897⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4012 u51 51),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2348⟩,⟨⟨Z440,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z440,Z440⟩,⟨Z1058,Z3715,Z1058,Z1058⟩,⟨(R u101 Z1891 101),(R Z4088 u43 43),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2376⟩,⟨⟨Z546,(R u121 Z2980 121),Z546,Z546⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),Z3926,(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩,⟨(R u120 Z2051 120),(R Z4135 u51 51),(R u120 Z2051 120),(R u120 Z2051 120)⟩,Z2465⟩,⟨⟨(R Z782 u32 32),(R Z3210 u128 128),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u26 Z1507 26),Z3964,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2198,(R (R Z4161 u51 51) u63 63),Z2198,Z2198⟩,Z2592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2644 u123 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z798 96),(R u64 (R u60 Z3276 60) 64),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u96 Z1529 96),(R Z3979 u63 63),(R u96 Z1529 96),(R u96 Z1529 96)⟩,(R Z2221 u123 123)⟩,⟨⟨Z141,Z2797,Z141,Z141⟩,⟨Z948,Z3566,Z948,Z948⟩,⟨Z1758,(R (R Z4042 u27 27) u43 43),Z1758,Z1758⟩,Z2365⟩,⟨⟨Z467,(R u121 Z2932 121),Z467,Z467⟩,⟨(R u71 Z1174 71),Z3782,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 Z1933 101),(R Z4107 u100 100),(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2409⟩,⟨⟨Z593,(R u121 Z3142 121),Z593,Z593⟩,⟨(R (R Z1392 u95 95) u123 123),Z3939,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u121 Z2106 121),(R (R Z4142 u43 43) u51 51),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2487 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2680 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z804 96),Z3337,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1542 96),(R Z3994 u51 51),(R u96 Z1542 96),(R u96 Z1542 96)⟩,Z2256⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z2834 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z966,Z3653,Z966,Z966⟩,⟨(R Z1814 u100 100),(R Z4048 u27 27),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2369⟩,⟨⟨(R Z487 u90 90),(R u121 Z2940 121),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R (R Z1206 u32 32) u56 56),Z3876,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u101 Z1939 101),Z4115,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2420⟩,⟨⟨Z635,(R u121 Z3150 121),Z635,Z635⟩,⟨Z1428,(R Z3952 u43 43),Z1428,Z1428⟩,⟨(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z4148 u51 51),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z2781 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u26 Z879 26),Z3433,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),Z4004,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,Z2329⟩,⟨⟨(R u71 Z365 71),Z2850,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1018 u88 88),Z3708,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z1844 u44 44) u52 52),Z4063,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2373⟩,⟨⟨Z538,(R (R u121 Z2945 121) u123 123),Z538,Z538⟩,⟨(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z3922,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z4131 u63 63),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,Z2435⟩,⟨⟨(R u71 Z740 71),(R Z3206 u128 128),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1500,(R Z3959 u63 63),Z1500,Z1500⟩,⟨Z2167,Z4156,Z2167,Z2167⟩,Z2589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2791 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z906,Z3509,Z906,Z906⟩,⟨Z1712,Z4015,Z1712,Z1712⟩,Z2356⟩,⟨⟨(R u26 Z452 26),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1074 u69 69),Z3756,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u101 Z1895 101),Z4090,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2378⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R u121 Z3132 121),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1369,(R Z3930 u51 51),Z1369,Z1369⟩,⟨Z2052,Z4138,Z2052,Z2052⟩,(R Z2482 u128 128)⟩,⟨⟨(R u96 Z787 96),(R (R Z3258 u123 123) u128 128),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u26 Z1517 26),(R Z3972 u43 43),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2201,(R Z4167 u63 63),Z2201,Z2201⟩,Z2593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2646 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z800 96),Z3331,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1534,(R Z3991 u43 43),Z1534,Z1534⟩,(R Z2222 u123 123)⟩,⟨⟨Z161,Z2798,Z161,Z161⟩,⟨Z952,Z3568,Z952,Z952⟩,⟨(R Z1760 u100 100),(R Z4043 u27 27),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2366⟩,⟨⟨Z470,(R u121 Z2933 121),Z470,Z470⟩,⟨(R (R Z1177 u88 88) u95 95),Z3830,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u101 Z1934 101),(R (R Z4109 u51 51) u100 100),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2411⟩,⟨⟨Z595,(R u121 Z3143 121),Z595,Z595⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z3943 u27 27),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2117,(R Z4145 u43 43),Z2117,Z2117⟩,(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2753,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,Z3339,Z864,Z864⟩,⟨(R Z1551 u90 90),Z3997,(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u101 Z2310 101)⟩,⟨⟨(R u71 Z321 71),(R u120 Z2837 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z970,Z3656,Z970,Z970⟩,⟨Z1831,(R (R Z4049 u27 27) u63 63),Z1831,Z1831⟩,Z2370⟩,⟨⟨Z493,(R u121 Z2941 121),Z493,Z493⟩,⟨(R u121 Z1274 121),Z3896,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u101 Z1940 101),Z4118,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2427⟩,⟨⟨Z652,Z3158,Z652,Z652⟩,⟨(R u96 Z1437 96),Z3953,(R u96 Z1437 96),(R u96 Z1437 96)⟩,⟨Z2164,Z4151,Z2164,Z2164⟩,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2784,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u26 Z882 26),Z3436,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),Z4007,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,Z2341⟩,⟨⟨(R u71 Z367 71),(R u120 Z2888 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1021 u88 88),Z3712,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u101 Z1889 101),(R Z4064 u63 63),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2374⟩,⟨⟨Z540,(R u121 Z2977 121),Z540,Z540⟩,⟨(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R Z3924 u43 43),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58)⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z4132 u43 43),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u64 Z2449 64)⟩,⟨⟨Z758,(R Z3207 u128 128),Z758,Z758⟩,⟨(R u26 Z1505 26),Z3961,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2168,(R Z4157 u63 63),Z2168,Z2168⟩,Z2590⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2793 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z911 u90 90),Z3512,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1726,(R Z4016 u63 63),Z1726,Z1726⟩,Z2359⟩,⟨⟨Z453,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z453,Z453⟩,⟨Z1076,Z3762,Z1076,Z1076⟩,⟨(R u101 Z1898 101),(R Z4094 u51 51),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2380⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R u121 Z3136 121),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3936,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u120 Z2057 120),(R Z4139 u63 63),(R u120 Z2057 120),(R u120 Z2057 120)⟩,(R Z2484 u128 128)⟩,⟨⟨(R u96 Z790 96),(R (R (R Z3259 u95 95) u123 123) u128 128),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u26 Z1518 26),Z3973,(R u26 Z1518 26),(R u26 Z1518 26)⟩,(R Z2217 u123 123),Z2627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2674 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z801 96),Z3333,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u96 Z1540 96),Z3992,(R u96 Z1540 96),(R u96 Z1540 96)⟩,Z2250⟩,⟨⟨(R Z189 u100 100),Z2799,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z958,Z3569,Z958,Z958⟩,⟨Z1765,(R Z4044 u27 27),Z1765,Z1765⟩,Z2367⟩,⟨⟨Z473,(R u121 Z2934 121),Z473,Z473⟩,⟨Z1183,Z3866,Z1183,Z1183⟩,⟨(R u101 Z1936 101),(R Z4112 u100 100),(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2414⟩,⟨⟨Z597,(R u121 Z3144 121),Z597,Z597⟩,⟨(R u96 Z1425 96),Z3947,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z4146 u43 43) u63 63),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,(R u121 Z2525 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u26 Z875 26),Z3382,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z3998 u63 63),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,(R u101 Z2311 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u120 Z2841 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z3658,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1842 u44 44) u52 52),Z4058,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2371⟩,⟨⟨Z529,(R u121 Z2943 121),Z529,Z529⟩,⟨(R u121 Z1276 121),Z3914,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1957,Z4129,Z1957,Z1957⟩,Z2432⟩,⟨⟨Z690,(R (R Z3183 u58 58) u61 61),Z690,Z690⟩,⟨(R Z1495 u95 95),(R Z3955 u51 51),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2165,(R Z4152 u63 63),Z2165,Z2165⟩,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2788,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z894,Z3437,Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4010,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2342⟩,⟨⟨(R u65 Z415 65),(R (R u120 Z2906 120) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1051,Z3713,Z1051,Z1051⟩,⟨(R u101 Z1890 101),Z4086,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2375⟩,⟨⟨Z541,(R u121 Z2978 121),Z541,Z541⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z3925,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2011,Z4133,Z2011,Z2011⟩,(R Z2457 u44 44)⟩,⟨⟨Z771,(R Z3208 u128 128),Z771,Z771⟩,⟨(R u26 Z1506 26),(R Z3963 u27 27),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2169,(R Z4160 u51 51),Z2169,Z2169⟩,Z2591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2794 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z3550,Z917,Z917⟩,⟨Z1755,(R (R Z4038 u27 27) u100 100),Z1755,Z1755⟩,Z2361⟩,⟨⟨(R u26 Z456 26),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1126 u88 88),Z3763,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4100,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2381⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u121 Z3137 121),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z3937 u63 63),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u121 Z2093 121),(R Z4140 u43 43),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z2485 u128 128)⟩,⟨⟨(R u96 Z794 96),(R (R (R Z3260 u95 95) u123 123) u128 128),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u26 Z1519 26),(R Z3975 u51 51),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R Z2219 u123 123),(R Z2641 u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p505342 ok505342)
