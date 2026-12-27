import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2295020 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543085063) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 680003) (lf 495453140528414790)) (node (node (lf 918828892453707908) (lf 131951865233436) (lf 918828892453707908) (lf 918828892453707908)) (lf 127555161342088) (lf 1925315) (lf 130307833036972)) (node (node (lf 10537312389) (lf 12885917760) (lf 10537312389) (lf 10537312389)) (lf 62126769446959) (lf 51682885648454) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 14362280022) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389140509) (lf 53332690001951) (lf 3227941))) (node (node (node (lf 2483200005) (lf 1106004) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 109964384813188) (lf 57731273498697)) (node (node (lf 1695903) (lf 126455380754476) (lf 1695903) (lf 1695903)) (lf 129205167022243) (lf 14832738445) (lf 132507192090855)) (node (node (lf 118208171548823) (lf 16107044931) (lf 118208171548823) (lf 118208171548823)) (lf 106114751766673) (lf 123709622395033) (lf 141304358887647)) (node (node (lf 990879889489084556) (lf 15436054630) (lf 990879889489084556) (lf 990879889489084556)) (lf 34638576148511) (lf 9371954918371161129118) (lf 3277117))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (lf 1417381) (lf 44535120437257) (lf 7315742763)) (node (node (lf 11879456909) (lf 126456051843126) (lf 11879456909) (lf 11879456909)) (lf 130303739125925) (lf 62127843418129) (lf 508967238281003056)) (node (node (lf 13745371906056) (lf 13422788680) (lf 13745371906056) (lf 13745371906056)) (lf 34638307680279) (lf 14967070875) (lf 3162371)) (node (lf 14966595743) (lf 140200686117039) (lf 141302345490593) (lf 3260747))) (node (node (node (lf 10268844169) (lf 10201563160) (lf 10268844169) (lf 10268844169)) (lf 15503646887) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 7449600047) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 972865490711134344) (lf 1015887) (lf 972865490711134344) (lf 972865490711134344)) (lf 8254906427) (lf 51132995575837) (lf 3260687)) (node (lf 53328528777241) (lf 4362592305) (lf 7181492323) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 1613893) (lf 495452590436827174)) (node (node (lf 253959) (lf 100067101294636) (lf 253959) (lf 253959)) (lf 32438613270563) (lf 5436448837) (lf 69826572574827)) (node (node (lf 47830433718291) (lf 1597519) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446929) (lf 122610110881943) (lf 8389615709)) (node (node (lf 6241361941) (lf 126458870415456) (lf 6241361941) (lf 6241361941)) (lf 1423205655862673436) (lf 69825364418591) (lf 3260711))) (node (node (node (lf 10000343173) (lf 15033491552) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 98530627489893313900199942) (lf 66528037642341)) (node (node (lf 1140957193) (lf 139649520484396) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 647239) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 1597564) (lf 118209782210711) (lf 118209782210711)) (lf 16174817457) (lf 123159866572952) (lf 140754603065534)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 69823216672815) (lf 53332689952801) (lf 3277119))) (node (node (node (lf 1237127) (lf 10201096216) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 468418346611163144) (lf 4501501009324950700074)) (node (node (lf 14026940553) (lf 139650191573046) (lf 14026940553) (lf 14026940553)) (lf 1062946280693907620) (lf 62128917192721) (lf 132507192107241)) (node (node (lf 84122774184073) (lf 14362001487) (lf 84122774184073) (lf 84122774184073)) (lf 30239925518358) (lf 68725987057755) (lf 3252619)) (node (lf 12819095703) (lf 140200551866551) (lf 141302345441489) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 102265050841116) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486322024707295297670) (lf 876621) (lf 68727060930605)) (node (node (lf 46730922074131) (lf 12885450816) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 51132995625029) (lf 1007699)) (node (node (lf 10404368998033204142098) (lf 14362001492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752216218) (lf 105181121517887267174711324) (lf 3227925)) (node (lf 53328528744465) (lf 141300197744817) (lf 59930162274341) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 1597447) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 46734143692805) (lf 130857454854310)) (node (node (lf 9961593105864873607174) (lf 13087637548) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 7315497029) (lf 69826572574767)) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783085) (lf 999917878962077846) (lf 69827243663455)) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (lf 35738356244511) (lf 105785658223678075989245982) (lf 3178801))) (node (node (node (lf 11074117765) (lf 15436144742) (lf 11074117765) (lf 11074117765)) (lf 1351717) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 3288703013) (lf 1695943) (lf 9372026984762365821102)) (node (node (lf 7896026205551422750854) (lf 13893173320) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691405347) (lf 8255152219) (lf 141304358904033)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 53332622934048) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 13892780056) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012479320070) (lf 119310502125705) (lf 130857723322538)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 123709085556937) (lf 141303419363561)) (node (node (lf 119307280507017) (lf 819279) (lf 119307280507017) (lf 119307280507017)) (lf 104465886920854) (lf 68725718605853) (lf 3326211)) (node (lf 1318945) (lf 140200551833759) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (lf 11879637129) (lf 12175328519692063703106) (lf 59930162339885)) (node (node (lf 46731190509573) (lf 13893107776) (lf 46731190509573) (lf 46731190509573)) (lf 16040452267) (lf 50583239802948) (lf 679987)) (node (node (lf 102815008792731) (lf 16107044948) (lf 102815008792731) (lf 102815008792731)) (lf 4362559533) (lf 123160135155868) (lf 3277079)) (node (lf 87046200935750735069642768) (lf 140750441922736) (lf 486444291670442020) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 13422878792) (lf 1089541) (lf 1089541)) (lf 8265006124671624741008) (lf 97926090784102505085681668) (lf 130857387475110)) (node (node (lf 1695889) (lf 11543412780) (lf 1695889) (lf 1695889)) (lf 129204227498147) (lf 14832738501) (lf 69826438291503)) (node (node (lf 87421443301523) (lf 819267) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 122060220711062) (lf 69827176546398)) (node (node (lf 121506840682645) (lf 1015908) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956087) (lf 140202833862815) (lf 3326257))) (node (node (node (lf 13221798021) (lf 1106044) (lf 13221798021) (lf 13221798021)) (lf 10773348923200854310916) (lf 44535120453701) (lf 131957033582792)) (node (node (lf 5436219409) (lf 12214501430) (lf 5436219409) (lf 5436219409)) (lf 3984712917445207425036) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 18143619768329) (lf 13422592072) (lf 18143619768329) (lf 18143619768329)) (lf 1351829) (lf 6107586587) (lf 141304291786976)) (node (lf 3468267126628559306774) (lf 140200686117051) (lf 141302345490653) (lf 3342663))) (node (node (node (lf 9731907717) (lf 10201366552) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 8560262142083443769540) (lf 62129722712109)) (node (node (lf 5570224147) (lf 117660227125306) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 123709085524113) (lf 141303419314385)) (node (node (lf 720660063086346376) (lf 16107044943) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 68725987057741) (lf 3326217)) (node (lf 53328528793625) (lf 9371810785588751483038) (lf 9445746396616225063072) (lf 3277149))) (node (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (lf 96768164659336) (lf 1925325) (lf 132507057873069)) (node (node (lf 10537312403) (lf 12885721152) (lf 10537312403) (lf 10537312403)) (lf 8781505959783715651750) (lf 50583239688212) (lf 8389615707)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 8389091373) (lf 53332690034775) (lf 3326235)) (node (lf 123705863954589) (lf 140750441808032) (lf 61029808365639) (lf 10200743943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677893785) (lf 811075) (lf 495453140528414758)) (node (node (lf 253969) (lf 10469965852) (lf 253969) (lf 253969)) (lf 127555161325704) (lf 1925339) (lf 131957301805228)) (node (node (lf 702645114753925252) (lf 139650862661696) (lf 702645114753925252) (lf 702645114753925252)) (lf 35737416605713) (lf 51682885648406) (lf 8255266875)) (node (node (lf 981886983952621714) (lf 14362312790) (lf 981886983952621714) (lf 981886983952621714)) (lf 8388976669) (lf 69825498701855) (lf 3309861))) (node (node (node (lf 4630683653) (lf 14362001415) (lf 4630683653) (lf 4630683653)) (lf 3422871587) (lf 112163408068740) (lf 66528037642343)) (node (node (lf 1695919) (lf 131952938975276) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 15906480269) (lf 140203907735787)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607917) (lf 123159866687688) (lf 141304358887615)) (node (node (lf 990878240020267148) (lf 139653412798566) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3309885))) (node (node (node (lf 319495) (lf 100065759117336) (lf 319495) (lf 319495)) (lf 11611185285) (lf 57729796874249) (lf 7449960547)) (node (node (lf 14026940557) (lf 131953610063926) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 62128917192777) (lf 508967238280806448)) (node (node (lf 17593863946248) (lf 139651399532616) (lf 17593863946248) (lf 17593863946248)) (lf 34638307581975) (lf 122060556427418) (lf 3187075)) (node (lf 10671579287) (lf 140200686117023) (lf 141302345474265) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 139648178307096) (lf 110511187435657) (lf 110511187435657)) (lf 100617059360931) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 84672462880915) (lf 12483231802) (lf 84672462880915) (lf 84672462880915)) (lf 4058562945784431853606) (lf 5704933395) (lf 9445818464106941382832)) (node (node (lf 972865490711117960) (lf 1695868) (lf 972865490711117960) (lf 972865490711117960)) (lf 4501284809600976371738) (lf 68725718556701) (lf 3293455)) (node (lf 53328528777233) (lf 4362592289) (lf 6913024035) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 123708011454621) (lf 46734412161093) (lf 131407277777095)) (node (node (lf 385055) (lf 102266124582956) (lf 385055) (lf 385055)) (lf 58826892337187) (lf 6241787981) (lf 62129856929839)) (node (node (lf 30238650343447) (lf 1695939) (lf 30238650343447) (lf 30238650343447)) (lf 11215908654132681342992) (lf 119311441649815) (lf 8389501021)) (node (node (lf 3394345040695296950284) (lf 131956428636256) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 1564735) (lf 105784551419033653416149022) (lf 3309863))) (node (node (node (lf 11074084997) (lf 819207) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 98531217785703672605851654) (lf 62129454227529)) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (lf 3288703019) (lf 778319) (lf 140203907735727)) (node (node (lf 6715326495144419672198) (lf 17046683715) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16174686353) (lf 1794139) (lf 140754602934462)) (node (node (lf 4228128799) (lf 1015928) (lf 4228128799) (lf 4228128799)) (lf 69823216672799) (lf 53332555735073) (lf 3350935))) (node (node (node (lf 1368199) (lf 13087473688) (lf 1368199) (lf 1368199)) (lf 30239724199971) (lf 468418346611146760) (lf 16040960235)) (node (node (lf 11879587985) (lf 105565599039546) (lf 11879587985) (lf 11879587985)) (lf 1062946280693907596) (lf 101553310987325458780586000) (lf 141303419363565)) (node (node (lf 119307280507029) (lf 14362992726) (lf 119307280507029) (lf 119307280507029)) (lf 34088551759894) (lf 53332555816989) (lf 3260675)) (node (lf 14966579351) (lf 140200551866543) (lf 123709622460577) (lf 3244369))) (node (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 11879637157) (lf 745551) (lf 62129722466349)) (node (node (lf 46731190509587) (lf 13087801408) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 51132995624981) (lf 1007667)) (node (node (lf 10404369013426501156891) (lf 15033172052) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104466155389082) (lf 123709890977949) (lf 3277077)) (node (lf 53330676293657) (lf 141300197744801) (lf 486445941139456068) (lf 3244399)))) (node (node (node (node (lf 1597587) (lf 1105987) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 1187975) (lf 109962706092076) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 7315628109) (lf 69826438324327)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030849709) (lf 122060287959190) (lf 69827243663423)) (node (node (lf 121506572230805) (lf 15435874404) (lf 121506572230805) (lf 121506572230805)) (lf 69823350956091) (lf 140202833862875) (lf 3211569))) (node (node (node (lf 13221601413) (lf 16107233392) (lf 13221601413) (lf 13221601413)) (lf 55528357404707) (lf 8486430125394151096454) (lf 16175145191)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 7315267629) (lf 1827023) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 13422461000) (lf 1253401) (lf 1253401)) (lf 3691405331) (lf 6376087635) (lf 141304358904001)) (node (lf 4228112407) (lf 106115691405495) (lf 53332622835744) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 10201235480) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 128106595147913) (lf 1941613)) (node (node (lf 1812111379) (lf 12482895930) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 132506252353741) (lf 141303419363537)) (node (node (lf 88520954912905) (lf 1695844) (lf 88520954912905) (lf 88520954912905)) (lf 12752183462) (lf 53332555767885) (lf 3350935)) (node (lf 18144022470681) (lf 7084410014100092207262) (lf 9445746397716005191840) (lf 3178845))) (node (node (node (lf 112711552868493) (lf 10469629980) (lf 112711552868493) (lf 112711552868493)) (lf 15637733513) (lf 1695949) (lf 68726792233005)) (node (node (lf 10182728842672787832836) (lf 12885590080) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226791) (lf 50583239802900) (lf 67076786634802)) (node (node (lf 120407194837147) (lf 983124) (lf 120407194837147) (lf 120407194837147)) (lf 4362559517) (lf 121510666272924) (lf 3195163)) (node (lf 87046201075363972919820304) (lf 140750441922720) (lf 486445941139210276) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 1105999) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 97926681079912863791333380) (lf 1908841)) (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 129205167038635) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 100615582834835) (lf 1597540) (lf 100615582834835) (lf 100615582834835)) (lf 12953460909) (lf 123709622509769) (lf 69827176546366)) (node (node (lf 121506572181645) (lf 17046683748) (lf 121506572181645) (lf 121506572181645)) (lf 69823350956079) (lf 122610245099679) (lf 3178813))) (node (node (node (lf 7231862348606289805445) (lf 17046683655) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185315) (lf 40136939708425) (lf 1925227)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318390292645) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 18143619751945) (lf 126457259802696) (lf 18143619751945) (lf 18143619751945)) (lf 1343636) (lf 4501428942933745877018) (lf 141304291786944)) (node (lf 10805829787) (lf 106115691372719) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 110510650499205) (lf 126454038577176) (lf 110510650499205) (lf 110510650499205)) (lf 15503515811) (lf 7969930299079227113608) (lf 68726792478821)) (node (node (lf 3025491222364862709779) (lf 123157785346106) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243499) (lf 132505178546321) (lf 9445818464107210014928)) (node (node (lf 7969714099905612644488) (lf 16107823216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 53332555702301) (lf 3162383)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 6913040483) (lf 3162463))) (node (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 127555161342116) (lf 1794255) (lf 132507057627309)) (node (node (lf 86321931657349) (lf 126456722931776) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 1761367) (lf 8389615675)) (node (node (lf 102815008776339) (lf 14362116182) (lf 102815008776339) (lf 102815008776339)) (lf 8389091357) (lf 69825498701915) (lf 3178785)) (node (lf 106113677910169) (lf 1597507) (lf 61029808365607) (lf 10201653272))))) (node (node (node (node (node (lf 1106053) (lf 12214255623) (lf 1106053) (lf 1106053)) (lf 123705863938201) (lf 1614019) (lf 468430992672604198)) (node (node (lf 385041) (lf 10469998620) (lf 385041) (lf 385041)) (lf 1400875) (lf 1053962173398220994) (lf 1957999)) (node (node (lf 1237015) (lf 13422362691) (lf 1237015) (lf 1237015)) (lf 62126769446957) (lf 47834259308566) (lf 8255135803)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 1423172670513840156) (lf 69825364451415) (lf 3211559))) (node (node (node (lf 4630814725) (lf 14362402902) (lf 4630814725) (lf 4630814725)) (lf 6644097059) (lf 1630279) (lf 62129454243913)) (node (node (lf 927837191354318982) (lf 11543707692) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 8707854109071898083468) (lf 132507192090799)) (node (node (lf 100615985488019) (lf 1597560) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833297) (lf 123159866687640) (lf 141304358756543)) (node (node (lf 990879889489035404) (lf 16107110512) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823216705583) (lf 1843297) (lf 3326269))) (node (node (node (lf 581639) (lf 102264782405656) (lf 581639) (lf 581639)) (lf 1351813) (lf 468418346611163204) (lf 8255299691)) (node (node (lf 10805715081) (lf 12214796342) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 53331750363153) (lf 508967238012370992)) (node (node (lf 17593863929864) (lf 688207) (lf 17593863929864) (lf 17593863929864)) (lf 34088551858214) (lf 1810525) (lf 3195139)) (node (lf 12819095707) (lf 105015911309487) (lf 123709890896033) (lf 3342667))) (node (node (node (lf 13490069641) (lf 94568469331996) (lf 13490069641) (lf 13490069641)) (lf 127005875298467) (lf 647245) (lf 62129722662957)) (node (node (lf 1220629) (lf 12483264570) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 1269787) (lf 17046683727) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 68725718491165) (lf 3326223)) (node (lf 53330676293661) (lf 4362477601) (lf 59930162520133) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 12885426183) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 58827831877675) (lf 7315529805) (lf 69826572574823)) (node (node (lf 47832447000599) (lf 688195) (lf 47832447000599) (lf 47832447000599)) (lf 11216124826914795126800) (lf 122609976533143) (lf 68727664902236)) (node (node (lf 88521223397525) (lf 15033368672) (lf 88521223397525) (lf 88521223397525)) (lf 35738356244535) (lf 105785658228184424664121374) (lf 3326247))) (node (node (node (lf 13221568645) (lf 1106020) (lf 13221568645) (lf 13221568645)) (lf 11476983971) (lf 98531217821735768159698950) (lf 66527500738633)) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 3020251173) (lf 909391) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132504104607889) (lf 6376104027) (lf 1153061708313116862)) (node (node (lf 6375612447) (lf 17046683768) (lf 6375612447) (lf 6375612447)) (lf 96111964126363120197550110) (lf 53332622934096) (lf 3178821))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 119310502125765) (lf 15906726059)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062944631225090188) (lf 101553901283135817486237712) (lf 132507192107217)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 279253416822489110) (lf 68725718605909) (lf 3285391)) (node (lf 14966841503) (lf 140200551866527) (lf 141302345441441) (lf 3260753))) (node (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 11208532105) (lf 876623) (lf 68726792429645)) (node (node (lf 46731190542357) (lf 109964048269376) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 46734814781461) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 819284) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550750362) (lf 123709890863261) (lf 3211543)) (node (lf 53330676293649) (lf 141300197630113) (lf 486445941139456036) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 1597575) (lf 1597603) (lf 1597603)) (lf 8264866511433774596240) (lf 55531042086981) (lf 127558852591782)) (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 102816082665643) (lf 14027432133) (lf 61030076833839)) (node (node (lf 84023517438318590189256710) (lf 15033172035) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460911) (lf 118761685827734) (lf 69827243532351)) (node (node (lf 121506572230797) (lf 16107044964) (lf 121506572230797) (lf 121506572230797)) (lf 35738356211759) (lf 140202833862871) (lf 3260721))) (node (node (node (lf 11074183301) (lf 1106040) (lf 11074183301) (lf 11074183301)) (lf 55528357404677) (lf 8486466157489704943750) (lf 15638257865)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 3020201997) (lf 1958095) (lf 1974385)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 3959840803) (lf 8255168603) (lf 141304358772929)) (node (lf 6375596055) (lf 106115691405487) (lf 53332488618016) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 117657945423896) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10847144912193109417990) (lf 128107668971721) (lf 62129722712165)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 123709085556881) (lf 141303419363505)) (node (node (lf 119307280490633) (lf 15435874383) (lf 119307280490633) (lf 119307280490633)) (lf 12752183446) (lf 68725987057749) (lf 3178761)) (node (lf 53328528793629) (lf 9371810785588751548590) (lf 9445746397716005126304) (lf 3195229))) (node (node (node (lf 95118293049477) (lf 13892812828) (lf 95118293049477) (lf 95118293049477)) (lf 11879620745) (lf 1679555) (lf 110016382146554406048989228)) (node (node (lf 86321931657363) (lf 117660629778496) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 46734747664404) (lf 8523849851)) (node (node (lf 102814874558611) (lf 1015892) (lf 102814874558611) (lf 102814874558611)) (lf 8389140539) (lf 123160135041180) (lf 3244315)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 1892455) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 1695879) (lf 2483101701) (lf 2483101701)) (lf 2617548835) (lf 112713432342661) (lf 62129454243941)) (node (node (lf 1433735) (lf 123156845821996) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 118207768879251) (lf 15435874371) (lf 118207768879251) (lf 118207768879251)) (lf 11879686289) (lf 123709622509721) (lf 69827176415294)) (node (node (lf 720662262378037388) (lf 131956831289446) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956063) (lf 140202699579551) (lf 3195197))) (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 1351843) (lf 44535120453641) (lf 7449976939)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 130304007577771) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 144128933447761928) (lf 131954818023496) (lf 144128933447761928) (lf 144128933447761928)) (lf 1499191) (lf 14967087323) (lf 141304291655872)) (node (lf 10805829783) (lf 106115691372703) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 10268778629) (lf 131951596797976) (lf 10268778629) (lf 10268778629)) (lf 12282355879) (lf 8560226109437932765320) (lf 59930565189677)) (node (node (lf 10134659219) (lf 12483067962) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 132506252353681) (lf 9445818464107210014896)) (node (node (lf 972865490711134356) (lf 983119) (lf 972865490711134356) (lf 972865490711134356)) (lf 1531963) (lf 68725987057693) (lf 3211535)) (node (lf 18143888220177) (lf 9371806279240076607646) (lf 7181475939) (lf 3211615))) (node (node (node (lf 918820095555379332) (lf 10469802012) (lf 918820095555379332) (lf 918820095555379332)) (lf 1044931881714614408) (lf 1925327) (lf 131957302051020)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 35737416622125) (lf 47834326425623) (lf 8523833451)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 4362444829) (lf 53332690034719) (lf 3277089)) (node (lf 123705863954585) (lf 565315) (lf 56631493189671) (lf 10469212167))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 106113677893777) (lf 1630403) (lf 495453140528185382)) (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 58827026571307) (lf 1679437) (lf 62129856929895)) (node (node (lf 30238247673875) (lf 13423370312) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672337) (lf 51682885550102) (lf 68727732019293)) (node (node (lf 18143888236565) (lf 15033204832) (lf 18143888236565) (lf 18143888236565)) (lf 1423205656265441308) (lf 69825364451359) (lf 3227943))) (node (node (node (lf 9463472261) (lf 15033171975) (lf 9463472261) (lf 9463472261)) (lf 3615787041520735256611) (lf 56630687899719) (lf 66527500755017)) (node (node (lf 1187857) (lf 11543740460) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 663631) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 1015875) (lf 118209782145171) (lf 118209782145171)) (lf 12953460881) (lf 119311374549144) (lf 140754603065566)) (node (node (lf 1302559) (lf 16107143280) (lf 1302559) (lf 1302559)) (lf 69823216705567) (lf 53332690051105) (lf 3244351))) (node (node (node (lf 1122439) (lf 105563317338136) (lf 1122439) (lf 1122439)) (lf 11611185285) (lf 468414498119122952) (lf 7449960491)) (node (node (lf 11879456905) (lf 12214829110) (lf 11879456905) (lf 11879456905)) (lf 792728653582860428) (lf 62127843385361) (lf 508966138500743216)) (node (node (lf 88520954929301) (lf 1695828) (lf 88520954929301) (lf 88520954929301)) (lf 34088551858198) (lf 53332555817045) (lf 3227907)) (node (lf 14966579355) (lf 105015911309471) (lf 141302345474209) (lf 3178833))) (node (node (node (lf 13490135177) (lf 100066027552796) (lf 13490135177) (lf 13490135177)) (lf 127005875364007) (lf 745549) (lf 68727060930637)) (node (node (lf 15944596496403) (lf 139650460008506) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 5839151123) (lf 1007715)) (node (node (lf 10404224882845128286226) (lf 17047347326) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12752216234) (lf 105181121531399715726917660) (lf 3195157)) (node (lf 35736342700049) (lf 35738289045536) (lf 59930430971973) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 12886007872) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 55531042054213) (lf 130857454854342)) (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 58827831861283) (lf 6241755205) (lf 62129856897071)) (node (node (lf 47832446984211) (lf 1597524) (lf 47832446984211) (lf 47832446984211)) (lf 11879702701) (lf 122060287959238) (lf 2089087)) (node (node (lf 88521223397517) (lf 15033401440) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244527) (lf 105785658228184424395685918) (lf 3309867))) (node (node (node (lf 10000375941) (lf 15435874311) (lf 10000375941) (lf 10000375941)) (lf 93469629776035) (lf 127008023060679) (lf 66528037642313)) (node (node (lf 2214731785) (lf 12214362166) (lf 2214731785) (lf 2214731785)) (lf 7315234859) (lf 1712335) (lf 8855513644349823500462)) (node (node (lf 7896026205551489900678) (lf 13422420040) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3959873587) (lf 6241869907) (lf 140203706269886)) (node (node (lf 2080595991) (lf 17046683772) (lf 2080595991) (lf 2080595991)) (lf 96114251527134608856825886) (lf 436900847076114464) (lf 3195205))) (node (node (node (lf 1122313) (lf 10201194520) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 128107668906183) (lf 16040943787)) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (lf 1062946280693858444) (lf 101553901350691461298487312) (lf 132507192107185)) (node (node (lf 119307817394327) (lf 15034081376) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 51133398294557) (lf 3293443)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 9445746397716005191888) (lf 3293521))) (node (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (lf 15637733541) (lf 876635) (lf 68726792429613)) (node (node (lf 46730922074117) (lf 12885549120) (lf 46730922074117) (lf 46730922074117)) (lf 12819226795) (lf 51132995510293) (lf 811059)) (node (node (lf 87421711769747) (lf 15435874388) (lf 87421711769747) (lf 87421711769747)) (lf 104466155389082) (lf 123160135155916) (lf 3227927)) (node (lf 87045020344130017658339344) (lf 106115624206496) (lf 468429893160960036) (lf 3309935)))) (node (node (node (node (lf 873787397950718084) (lf 13422362631) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624773776) (lf 55531042021381) (lf 1071984270166769830)) (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 102815948431523) (lf 14832771277) (lf 69826438324271)) (node (node (lf 84023517546408279781031942) (lf 15033983072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174686383) (lf 999917878962077846) (lf 69826438225983)) (node (node (lf 88521223348365) (lf 983140) (lf 88521223348365) (lf 88521223348365)) (lf 35738356211743) (lf 123710025162911) (lf 3309873))) (node (node (node (lf 13221666949) (lf 1015815) (lf 13221666949) (lf 13221666949)) (lf 1315075282931302404) (lf 1646665) (lf 16175145161)) (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 7315234853) (lf 1712209) (lf 62129856946257)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 6376087579) (lf 141303419248833)) (node (lf 6375858207) (lf 106115691405471) (lf 123710025212113) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 123155503644696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745419427) (lf 128107668906121) (lf 68727060930667)) (node (node (lf 3422740499) (lf 12482936890) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 132506252353737) (lf 141303419347177)) (node (node (lf 119307817394313) (lf 15436734566) (lf 119307817394313) (lf 119307817394313)) (lf 12282282134) (lf 53332555767837) (lf 3211529)) (node (lf 35736342749209) (lf 9371810785588751548574) (lf 9445746397715736690848) (lf 3244381))) (node (node (node (lf 112710479093893) (lf 10469670940) (lf 112710479093893) (lf 112710479093893)) (lf 15637815461) (lf 1794253) (lf 110016824881924623630434348)) (node (node (lf 10268876947) (lf 123158187999296) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 414377900465750036) (lf 8389615723)) (node (node (lf 120407060603027) (lf 17046683732) (lf 120407060603027) (lf 120407060603027)) (lf 3959791645) (lf 1826911) (lf 3277083)) (node (lf 106113677910173) (lf 1153027620231053472) (lf 61029942616135) (lf 3219847)))) (node (node (node (node (lf 4630585349) (lf 688135) (lf 4630585349) (lf 4630585349)) (lf 2885984291) (lf 112163609419970) (lf 66527500755045)) (node (node (lf 1433759) (lf 11543543852) (lf 1433759) (lf 1433759)) (lf 129205167055019) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 100615985504407) (lf 15436636262) (lf 100615985504407) (lf 100615985504407)) (lf 16174686381) (lf 119311441666201) (lf 69826371108926)) (node (node (lf 990879889489084564) (lf 15436021862) (lf 990879889489084564) (lf 990879889489084564)) (lf 34638576148527) (lf 8265145767599913156766) (lf 3244349))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 11611185315) (lf 57729259986953) (lf 7315742819)) (node (node (lf 10805715085) (lf 12214632502) (lf 10805715085) (lf 10805715085)) (lf 95119232770189) (lf 53331750395921) (lf 508967238281003088)) (node (node (lf 17593863946260) (lf 13422755912) (lf 17593863946260) (lf 17593863946260)) (lf 34638307680295) (lf 14832853147) (lf 141303352131776)) (node (lf 12819112095) (lf 140200686117047) (lf 123710025113761) (lf 3244363))) (node (node (node (lf 13490004101) (lf 10201530392) (lf 13490004101) (lf 13490004101)) (lf 15503581351) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 972861642219094152) (lf 1695864) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228341811) (lf 68725718556749) (lf 3244303)) (node (lf 35736342732825) (lf 1581121) (lf 6778806307) (lf 3244383))) (node (node (node (lf 918828891648401540) (lf 126454307012636) (lf 918828891648401540) (lf 918828891648401540)) (lf 127554490237064) (lf 1794243) (lf 131957302050988)) (node (node (lf 10268876933) (lf 12885884992) (lf 10268876933) (lf 10268876933)) (lf 62125695688749) (lf 52232641372183) (lf 8523833435)) (node (node (lf 120409073868947) (lf 131955757547606) (lf 120409073868947) (lf 120409073868947)) (lf 8389140525) (lf 69825498701911) (lf 3178789)) (node (lf 123708011454623) (lf 581699) (lf 61029808136231) (lf 10470088732))))))
set_option maxRecDepth 524288 in
private def p2295020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec37c86f7149217b448184710d761eec15887bf0f7a1f0430187f30fee1fb43da876f0eba1e842158b29070a14142bb858101da03ac089872b07160d12594c4df0b621404547842b03521874301809105a61b0258ec8fd11f2198447b88ff0e7e18a435f8685163a16b42aa88f2964b04340a04b2180ce0a0258ec5770afe1c9c4814a9f820a1412524c8fd0cc223dc47788e9101a23fc39f88f30c52105c20784df0aaa105438686c70d821bac37a86fb0df21bdc26486851206232c23887270e521efc2bb838b07921fcc54785010b6222b43da81a9153e10aa4e3c6a70c1d09ce13989ac8f8b0c6c1f845bf818a00a40a9806884e716fc062883d04e6240c0fd806900522c72139c27302a607d4443833b06fa090445445bf80ce16fa2e0c7c508e116fe4d6827396422c745908273018a07440278863107a01a40a28143020a218c41e8967164a232408689850b7e20f44968967164e25dc07688870676082c54889c68b7f20f40628967020a218c59288c9021a261459480a505a2074441d892b12ca240c10c851b164e1454524899b12ee17042df84251346176c30f80ef0c021814342824d06862c3c1f382fb06121b8c4d44b2983822c9e28984510a312c960628b1f963e09741ab4b2384ba0d4a590c1d1009e2c6c4314b1f814a06fc1aa427383a2013c4318273163703940a2427390c62c7c229845703a2013c1398143020a0d5c28a8b1a963f20f40628069163b00ac19d4b1b930a04344644afb8ca619bc57d4b1980ce117a58bc5e10bc6275258ac55509e52c4e217860e96231ba42794b0f8216041c4ec4b0d84920d5a56fc40f15bd2c2e261844a961315dc28c4b07821a0d1a582c4270c092c0e12c8a0896030c8418880a48f230c2c3c8809095ff07842da4afd821a04fa57dc2cf11512be63ae809095ef176c3004af5838e060a579c0910f8e1fd43ad4af185ca0a92577c26106a52bb617983dc95d7137c2794ae9898616d2573c249084a1852572c12706ad2b8e3df847095c3137c2784adf8bb617aa56ec1230a29169e2d3813e95b7103c31585f295b307ac09f4ad7881e2b5651385ee95a7103c5154ad18aae2b3e20784f8959b0e2c1a94acb80f60692564c12306a92b1e1c582fb07dd05360a68278958b09641a9474d88e21d343e04ac38bb609243024ac180f60b3a55fc2ed045a0a9a4fac1fd13e92af6091835695770104021834895730ecc1b44ab781be14fc0c04ab5841a0c9c1fb4ab381220ec43d4c7610fda1ea2558c0cb01492abe09085128c1b183413e4aad839a0292555c6a10c1d2aa608f80a4862f0c5c0524aa78c6e1b92552c32d06320292551c0cb05d602923ddc70d0dee1be455187438e861eec2384aa38efe1c3437385ed0bd608741588025046d2a862ed85ec953f0d1c1a2810f049e09344ec4a9d86122a6e26486c6953310d431a8430952f0da42a0872e952b02c405783e6952718f432185ea9523071c2a085a0951f137c2814a8d888e02cc2224a8b8bb6180a544c6eb0e392a1e0378a7e950b080c10288f695070c6c5334a8187460d1a53fca71014a29f60b883c706d129c614a8a7094f70bcc1404a798d1a1afa53bc42f0a3129d60ba80e294e71ef42384a71878a0d9a537c37111c929b64c7837f113929ae1e583cd014929a62ca872a94cf08ec13c4a65852e0db251cc3b51471298e2bf871c94c306ec527c36906da06fc5274a5f87920d5252ec3c10786029252dc28104520a0a52cc5550b69295e1d9835494ab0a5c1644a53862e0a02528c38b06d1293e17780a4949b090418f82829497098413f47b78fda1eda524c42f0a29291e306872e948b0c6c1208282948709641ab4a418bb6187c2f74a3f802e28f6202840708bd28ee16382c9094601f251cc3b7014928d612e8a34946f0ba40df80a4946b0eec1a84a33895e12c42304a31862a0292517c3b906d1271e4e3833901c528b61c1837711c91256230845f092a108a515c4df09e928a621786148ee71fdc3b94a278dda13d2512c31b048209e2511ca2306360c7c47e4a23911a0ca44514a218aae13e250fc241113d243e4878016943b135c2304a1b9042251c0524a19919e202c00b4a178a422856108816094270ca437147898fda1e22508c1c70301283e1d1871c8d1f1a3c3438a0d812211c43ae8a0b8fee1ef2504c35306ae07240964a0782360d52502c55703ca16c2501c1c301c204aa500c57f0a0527fe2bb871893fb098430a49fb8a8607141e949f98ada15ac24249f786fe23b24fac20f014927ce26f89f18ac613ca4f7c09100ae1d6c3fa875493db05c41b449eb8c061bbc1a449e980de0b3a3b2c7b90ea702443a9876493cf15742d849e5845a09a24f1c24904f927860ff82130149277e20484f493bb0b3c165822b054d276e26e85d493b3000c04887450fee1d723a4c0030e8f1d243a349d7820a0d1a4eac00308e21d1c3f987be8ea3000c3a9875093a70c7c36e49d181220c343c8c75b0fea1e424e7c36505952736398872a939708240fc80a493931aac39449c7847a091400b49c58c66098414049c3881e13c24e0c22b054612062408016937f180c4dec6ef068926ee08685049373093c3478602936f04442c08397136b140c37883468ab712f42ad85b4936726cc4c98623132926ce314861f133926c645f86291185) (ReplayFast.packedGroup 6 0x23625f3c66515b52f9604887ef0d352f8e08081a497c312f45064bdf834a068407c818297bb004c00a87ec97b700540098a1897b3005400987f6922f005448b4bd78fc2162a5eacb07177a0e2c2bb872a97a7005400988b097a3104427c476589521d942164bcf860a1b1a5e6c1c301c204c25e5c06f058d2f26180865714192f1e3a987e493b30fec3ea89d8978b176439285d097130c6c1f74b5996fe004a54cc0df06d10dbe1e4836e94e70b0c160803a947b247c1b449e580b20332496c31106422492494c5df0de5249651c80a502e20daa491c53f06d9247e0bf847e9237251c14b829b0016245e009882092270a5414b87db014908e63a087490efe2b8c3368238921f1ccc5c44909813628f200bc833002d241e414890891d720e4483484b8ff6212a458c83511d5224640388b090df203c44848219042243a408c82510dd1ffe41888108fef1ffc3fb47f5905a1fd23f9c83d0fe51fb640187ec8fc720643f1490b89622a62242c81d09091f5640d87d48f5700f43d54407809a101a1fdc81307f5205602589e4886b12c421a4431896210c2219c4b108651f6e40e87da885b12a4216442b895210aa214c4a9085110b61ff842c88570ffc215442987fe10a2242c8150909005600a84848017002c24240138026121200bc923002d242648b8016920f24a400b484b9096005a475c925002d22c64588016912323ac00b486f9226005a408c91f002d1fde43780168feb246c00b47f3925a005a3f6c891002d1f8e48380168fb7242c00b47d59212005a3d5c811002d11fe23f8016880f101c00b43fb87f6005a23ac475002d101620280168f4b1eac3d247998f561e623c6c7ab0f191de63d587788eb31eac3ac44718fc611c2048c7e30121000e3f180028f9f1f8c3e7474b8fda1d2a3e6c7ed0f991e1e3f987868f031fcc3c0476f8fe61dba3b4c7f30ed11ed63f987b48f871fdc53947458fee1d123d7c7f70fa91e763fb87ae8ecf1fdc3ce47638fee1d9a3adc7f50eb51d7e3fa87da88e31f0c23840918ec602423adc75b01211d3e3af809080071d3c001474b8e96000a58bc04916b12c3e0208b0e8f7b12b43de4a6188062c5a51ec0a114c1125651e849493df00fc4f74b1d8c6e2c72467c8d5119d2a8630f8aa09533101c54c4a81865e2a02128c04304a1044e020811284a7010c12942558086095234ec4ad0d39133625384cc88370ff420d469b895a1a6a34fc4ad0d3d164625585908b1712ac2c5458d8956163220cc3fd0831015e01f805680ab00fc02a442d808a10b2215c045085510a602284288997129c26544cf894e133a2c7c4ab0b1d045e0208116822b010408a4b298c662ca25e1c3c90e5d2a8e25a8aa280d3011c034412d809204b2098c049026104ae024812a825f012409749e585da2792357c4b50d5d09a602582688b4312cc2d0441f880a107a210c40508411ac625a86b08b4712cc2d1459f8966167a21ac407086910c620384308d6712d43594433880e10ca597c2f1165d16fe02385be956f064c55b4a9189662a42501c04914052ebe25984af175d2f061df873307ed2efe3468a8a977b137c5ddc10d0a052c662178b1897731cdc43d47618ec202423d4c6850e5d0eb63d483ac976f097c17c4a0b8b1611c450587dc8e8b1d140014bb580b209e25d9c6f517492ec632982c8975f17444a74bad881e111a5d5c68d0e352ea614c82c8974f1a143014ba58aaa1c3251bc0cb146d2e8e0938354948f291c1ad4ba18aaa2db458a4b9f82ea0da2189c325062602925cec29506cd2e6e14b83668eeb0a641174747863a02921ebc16900061d1c3ba43d587ae027c1ea47bd88e21a6c3de87f70fd12e660948354972f127c25082ca972b01240258350966323545984b938dea1c325a8cb510e5a297419684dd0dc12e265c489f8972301840ac4b8f83020da25c6c5890b0a28325c5cb6b09e12e261dc89ed15492e1e39986a70db91dee3bd8090970b16b421c8500970720942bb85108f2b1fb43ca41ef812207bc3bdc75b0fea1dea5c0c097012a0f725bfc29b06cd145e217851696fb04140ae43af875e1ea63d480908ec31fb43b04b7b8afe1efa5bcc49f0add2dde46d88e70afe23625bac38b0f7e20f451c88e68847101421149f987720fd2467c8cf13f221a25b9c6310d4e1b8a2b9c1850ae52dc603280cc96df07240714b6d8dd21c325b5c6ed09da17ba5b4c11d0a252d9e124827a96cb12d4258861696c71a1438d4b61839202925afc1050a0527fe34289fe96bb04141ac4b5b80ce058a5acc3f307f207245184b5785420db25aac3bd077602925a9c40908b12d4639a85b70b322a943704b4f864e28c25a6c1230a252d2e1e783d101492d2626c85d6968f048c0b04b45884e2cf25a1c06101992cd61e88b34968312d425786e2967f1ba42784b3d89be141259dc66f0cd2265259cc4830add15d626186c68ae315d423b8570966f0d4c12e80a5166b047c1aa4b3384c20d5a598c80b01492cbe32782a2965b08ec12d8297045d2cae0ba819e9653097c3548610963b0cac524c065050123be1a782808f8313942bc85008f7f1bd438e47bb94fe2a1c10081a48ebb1d7447947418fea1d0400147b18fe61ec23aec8fd11ee23e458e88ff0c521cfc26484bd0986198447788e9101a137c2aa8b150e1a13c437586e70dea)) (q (ReplayFast.packedGroup 6 0xb0619488d510162ddc6b288db058212dc26d8d6911ce2edc58988d89ad31ccc52e8728976f1bd42bf8d6903a216ca160c3291aca236c46a880b0dc61b7c399865311ce2e4c37a855d10d22c4c46c8a63071635a40fb8207014a2edc12f82c104f535a66178a6296ef0ca434286a10d521a9c47386f50e321c6c2bb838b1ad235ac39b86cb16ee277421783ef11aa202c05f80a5037a14626b5c8e711aa202c37283f50ca627845c988db0aaa235a6b4c5770d4e1aa446a880b0da6135c26d83f516ee02940de8a769acf067c0ce84a100fd359639b84d70dc5358e47188d10c5a23726b0c0b101661b1a6afc20307f135762ca87310e4d356e3538727039a1ca26acc0b3015e16ca6abc6370dc53556032845c97930c243338bc89aa71f742c64d5183d6353e2aa85b09a9b1bc42824d4b821a2d126a4c1411a8f03a407787449a8b0e2c0e883ee9a8716042bc8a0c9a8319843634d2b840e07dc5aa8d2a9a7f34b42f54d3d87360e745064d3b8d221a245064d39805200d413f4d37848601d416782c71a6b19341534d3383c2279a698c72305ee0f62303c2490c0d044e06881129a5f18743468af6977f18745df4d2d8dce1c32695cb0107e134a628a850f039603740954d2797561b9c3004d258d762f8437e871a9a470d4c1c5871e9a43130c2d94d158dfa345268fc7b90f6a1d4c60a86910e3d347626f85009a372a241a24d1987360c041f34c338caa30ca68bc68d17561c7c37e8bf49a2b1bfc5064d13820a1442688c04f05f609e2687c6ed0c01343637f871897c313245f04d0b821a2c1c37885029a131b9436d82eb0d65341e33286c099ab03b45684a319a0a33545aa81f714620fc2682c2071a070c9c1fc4d0193722c3a67fc1e1027d33f6122848099f722ac37d88c699ef0bb467b4cf9973e2e6c4754cf7845a0a8a18bc32b062d33d638088e499e709245664cf1885233be3da8ae299db06f40954ceb89ae118a554c6eb0e35099e5aa835306aa099c55444e589ca139c4ea4ce9854208ba673c33106661d12672c4190f3a1d5a671c6f519c30e6438e4cdf8afe1c6266ec32307f1336e2f586ed09e1333643f81011999336643381011121296626481e914b1335e32186f28d1f1b1c36084c9097a1a3a66acb5507e5334e2ea84550ba5333e03f8cce99a326444a1898509ae146c2ec4ccf81f20692666c87f01f21ffa665c1eb0aaa16d427884890999332619089e8998f01bc0d24be98aee16545f44cc587e60fe41908a5c998706a40da85b09983040407c882092530cd44944337866e32fe27186f2997b0b5c3de4cbb8bba17aa1d0c32f02160e8265cc6a30e4d32de1248352996b03e408087d499672b8c2ef8748987b1f0c63b8c3d141932c6085813e995f1cdc3998bb391b62ecc4734cad84ca1842644cc8907dd2ee65dc888099570e8c38d4ca987460d8a33ac6750fcf11c43f34ca789c213c2652c6970e35328e0ec810b02853286344871a993f0fbc5cc8b00993b21ec07c8101120d326e2af8c998cce1c3264bc4a7095616b264ac40107fa13c255dcabb1009324e25384ad0d7d324660b8c4b1419225644a8801111e28324efc0e513bd323e4a8891910562832646c22906a531c654a8c7099171a1c3004c8993d22d521d0c3a1068d30e66148c390cc61f0a643cb0f068d32161df835495e71b0436382df15e6132a641c963002a002c00988ea990315dc38e4917928e245a63fc4d30ba931f626b85d498f704141aa4c7998ee2c3c57c858303b206e263bc3ab07522be263ac0f902022862639c1b3027d31c60f3814498df078c2da4c6d847e2b0400a4c6b988a13cc2b3cc510acd31a607c81011095319e3a2874915f21a2c5714c6585ae1c6a631c5470b6100fe020803f0285318625384ad0d89317e245848909f1317626586c698b717043a187510f5a316619a89290835315e25384ab0b65315624884f898a712f42a985ac98a313cc24784f48acf1d343ec85668fa731143ad87610fa61f842c584df145613cc2478566989f1d143c24c4d988a162a625c40107fa13d2624c7dd0b150e9e3808c43074e04fa623c1d7036a04fa622c4e10a5a13ca29bc4e10a8e15ec29d40d58a6e03521d3c701036a0e9a621c1ab035a1c720f9c77b03e5035606a83d6988312b42558718987f1c042c183a6874b1c041d28c3d8d221c6a61dc4f5082e1d1261ccc290be610543e14c378d0a184261ac247067530ce3318ae298630e4c5ff4c2f87160fba616c68d0e311f3e26587cf0f1530ae2d986bb0e3d30a632a85dd0bd9309e082813e984b13842a384f298471a2432a86c0874f0e9c38e4c218812129260fc5770a85245e0058916983b0fe41f983bd1601306e60c897c97db23c45f64c1989be30125ecc00b17b1305e020803f028130561cd839d0e9d304e26687430f8d3046380839314c5303e0828140981b0d4c1ab81c9181703740964c0983d6077c43d4c07916e00540058013112130160768c038aae13ca600c70114c52ffe3808baa97fb103c2f74bfb8a8e154c2e04bf98e9e2fde3da842a97b7176c3024bd380162f6a3c7c00b17a50a4604887610f1e1ddc148816906c52fd62bd858314192fce0f4814497e30a242f1822681b7138c08380da97bb002c5ee4bef89c613ca5f6c0150026002c4374beb820203e44584be9977a) (ReplayFast.packedGroup 6 0xfd419183ef058a0fd41918199100e22dc51c806f0342273c0bc867b0cf2301a162c3f50646066440388b7155a384c49183ef1702071416280a50322387c717c2ef058d2ab61fa81990646201c45b81a1033e00bc03d806f01f2387c4488ba9180e0fbc6bf8aad0a850b1640388b7034a067c19d807b00ea071415f823f058a029444882f702ee19446034e25912208f419d43f59c4a0cb44448807116e231c49183f911921cdc45e86f511720fd45d24e2d8c5a38ae2078d769c530de44444e278aaa13e2712c807116e38944558a391c4538964448379118d388e19483ee9c43082c39b83f88333201c45b81991192248e3998dd1059607dc5524199918e06642a2833b12462e4a5a8c075059d248e120892295e31c741708718924722fc3378888921f02443f743f58cde22fa165c3f907e60cb452e419992460b2c44481990a8a201c45b88c707ea232437a88bf0cde1c321fac733121e0fd423c84830c9a193c5a8856e87eb0a9457882ef07e9248e16588890326231c1bc89229c3b0ca41fc492386da22aa165c923059633ec70e4e1f81f208fc4484e1d893e19e4603856b117a22e44638e1b8ca62e92165c1010646066c16582cf0456386a491c1010646066c4918e1d0595248e24f8679180e248c70ec2971c3703e44484e1982f20da270bc2450675385632683669c27231c0048007030a22ac1bc8889048e336419d4b61808e0fe41f982e9018e2d82708c0f7040a2caa6edcdd706a608bc17783d88ef71dec0f84c37849230da6a1c67b0cf2320a69dc29b0cf21a843284d2582f2150a635c4a71a492bce0218af298c3312c6354bb587fe2ed206dc0e901b528f60068a3c8d07012c02686128cff19fc23c868298b70ff462d4c3d988230f235dc4a70d752bce6308af28fa712ac3e9468f98c21a3a635c4ab18d5319e2568c66995f18cc6574d3787fa376a678c4ad1a752f862538be097eb12ac6a14b8d89562e324ecc7ab13b12fc62558bf4976b12ac6784125801a04923a0c3fd0e812dde0048d3689cb10042724b1f9b962c7a139c0c504e52c0e0078b0295bf19ec5bb4335866a2fc206dc33301b528ce18e8bb48c43188456f402d805a28ca4e4c733139114de37f85368ecb01143b24909812a2422634c0fd18d12f7644b8bdc97a723545e9478f92be1e3a485c04d121510d60268434886701342194e0392ce002c7014e0f8a4233aa645c4e109c61d443dc85c10852322a706c0e502bd382e14d836c9c130724097427384e6085a67fc10d19fd381e18f86de9c0b0254030813102c1380e4b3801500261fca700c939156225ea35dc6bd0d751426286850908b5367e1da836d04560a8a51ec17f0022001c2418a3d1b3e0db2312c625084e343e68785049bff0c9c6c74dfd87660d4a6fdc38b0e392ed61218bb49bf3146422785129bef08ec4584df584c228a631a8a2899e315fc2bd8cf085ff199417f86c09be715145674a099b962822218c04d086137c65aa8b99014937be12e83c506a537b61938059050537ae1f883f3062a202a558c6250d1a2ac26f4c25b0c212f6e3108bda960700445814de7990214626f2c6f50e35378e093851897fb18842ed8bfc9bc313140f685b49bbf05d40d14ddd8c422c162ed8b049bb7103420989d49bb315fc53186e90a01375e1ab81c906a537560e685189ba71bd438c4dab90fa04046d54dd187f20fc41e0880a9b9f15ac2a14dcd8a9e28326e5c04900960d5a6e4c25d079e0d4a6e3c31d00b2371612182829b8703741aa4dc187660d5455c8d8d81c23632698c2610c220d4c1ab81c91a6136fe1d9835506a609746d08327014a070c55c4dbd8d1a198430e86c093ff10bc58989ff0a1d36ee2ed86f5141a1d3c32d86930c921e1c304822104a136e61cd86990e3536de2ab85b09b6b1bd45d54db38aaa15fc37a870d0b5a1adc66f4db1847a09143f94daf874630026d6cb2f0e5d36ae3fa80f910f936a63e38cca9b4f126c2114da58d0a184a6d1c57f177e1a341248d229b43202c1f74d9f85de0a8a6cec3b307e127261e089c89b3319846cc4d9b98ee2be42c1871c9b33176c30e85ec9b2f19845c9412596aa04940524d958c961aca6c9c5db0c3a180a016c473095e12c40168458824b04941aa4d9180ce0a0a6c7c06505051aee5f086bb0c9136360e1812c9b17184422786189b1301440a24d878b261caa6c2c26506ad00b601684228ebb23d43ae89009b0709ec063827e97b321d45ec4ab1884e15fc30086e70e3106ee0dd8ab08c2f18d421786169b03239c1bd88869aff0bbc179822e9afb004c00a84071022165428c850f0a3a04aa5d4c679175135ee588870c9af31ccc1df83f09aef13d46bac6ed0bd535ce37785ec8a97152c2bd85b09ae3046c1ab4d6f898616b2659c5dd196535b6193831516aa02941acc11f06b135a63998b730d4e136c6b447418e821eb420c46ad8d5a0f043944d6b823e05826b2c6a70c21358e0b181bd02bd32be130828102c6057c0de8316976f103c27a480b840e202a5d9c32904f52dde18f8ac08583239447182c111c218a446e480b83ee0292160c2c111960dfc445831f06fe222c120838110d2186c471827b067631d446e825b0c3e237a160cd630c36238c46a880b11ba187c46f83290582222c337838310d2235c65783f107f234141058a5d1765))) (q (q (ReplayFast.packedGroup 6 0x3902636c02d1c7d2d860168b60969f00b45a74c1d805a3742165c02d05952ebe0168c8885d300b41744b75805a36820ddc02d03752d760168d6c96b300b46f54b55805a35f25a5c02d1ad12cde0168dbe824b00b40924b1f805a37c2518c02d14612c5e0168d2a960300b4657480b805a202a552c02d1989099e0168266862f00b418b4a87805a31b253fc02d193d29ae0168c1c801700b40054013805a004a52ec02d16b1293e0168b00925b00b44964925805a249200ac02d002928e60168b54946f00b451b49f5805a2d2a4f0c02d14d5272e0168a5c92cf00b458b4963805a2dd24afc02d166d0c4e016831292af00b458f47bb805a1eea4a9c02d1549253e0168a86928f00b44fa4931805a2782478c02d149d23560168a7e916f00b451c40a5805a029243ac02d13951f6e59483d88f070bec14144b38ad63492257c1d1027d122e212844688fb16c424585b288f71dbc08b4473803e27ba016c02d12c5028e2648c6e814309245ae40998ea21ee2016c9470132259c05088f108f61bec016837b10ea028c23e870c814702644b380a111e212bc25985450aaa253c39a80a28133254c05088f1005a257c31486610d6a1c3c3c187390b4a1bd438689470a8a158c43a820b175e235404c833b01ca03e40808d770fb6103c27489310a3638d45818957116e1a342ed8bab1b260cfc3794099813211cc11e8241048a333c3ed48d5813211cc07e8e3d1c920694122807e8f07251c0168783129e254c37a88978cc22e923c1c0a111e21e0c37a802d095e12cc10583f90baa0c6c2a288970cd21c323c1c94710ea158c0168b9308fb19844a9400380061e0c11b40a1805a1ad423e84730cfa0dd41bf838111aa225c43a824101420cea72ac06904f139462138500896b040403a81a288f711f423d847317a612cc25a83b90e5d367e6cf83689c8f080c1f74e078afe2a3a505c6fd0dfe1234505495b8dd230b2258c5df044d0b360828506805b258c25a84af005a256c16686df1c0e12c419488f09c0f256c166802d095e12d470349c78a8a067a166c2cd12c5207612082c88dc30f8c38e45c7821a0d2a166ce51129e391c23d847d08e60dfc1ba8381112e2f4c5ec802d12b612bc25a80a10676091c11f87db02ea0db415d82bf0dc206742e381a281432074050809901f2040448987db047e271c1664e519ca2391a729c1ed0ea539464ad863712a624c41bf88970482251c2aa8e4f959e3936072833a9c8f257c016895b095e12d447886330c6e0ca44a9895712621b8439b894f12c6391c4a34b5184862d42725c243005e0b3a724c2410675391e2aa840f159e387c5204d4589fa18125a0c57f14c635142d8494b881e17ca152c231154100b64ad82a512a6194c016831f096a12bc3718637126218cc4a58956805b256c152847b1a8600b418f86531682235437d870d06ea23c439b894f0aaa251a5a0c24108f6028404c82c7168228ec003818106d92d06120836d03220cea4e3c19106d92146068834889630dfc44b42a588fa11cc340402d88fa11cc01686808147082c2ea402d854a256c4b18653057a271c5a0802d0e661cdc4b38e47129d00b615e8b410586028c14b895f128e254c2ed8653096212bc30f86210bd624c4204802d08ba019c4a389630ca611ec23e847310a21cc42e685c312ce39245c9856317b12146428894712c6194c23d80a1013211f4239894f16f208645d28e490dd230145ec49c792a60a9432989c712b52d9619981070691271e31b8931129718844a342a592b6255c152863304c22d92152c8b712c6255c4ad80a30ca611f42398681052e0af41618633096a12bc37182a512ce1bd45b2824912960e644788737138e253a4a5c6f50e1a151423d847d08e6391c4a7873711e20e045ec8e490b9a252c1a54e49834206940ba81010fb5252e08284b1095e12cc2e88511040a252c08688509c8f1bd44e3cba5128d0a9625889c684570b7c4de40a392c6028c23e82a7054a08ac1168e471c9223c2718c32f1c6139265d9833b144a18dc36b85bf19b9391e1ba88d49c8b18844494e01932638044c34e439a0a28e46f54e419bae37bc0524e3f85d2003c00480a502e2359a71ec0fd067538ee13283529c73137c4dd42e985d22e6a3a3c997134a19844d542e9801e38e41748a65038a1d1a71cc297001e08ec5e5836d1afe07140524e378cc217ca719c19f034602fc03f4e3187460d1259cc47916712fbe0748bee99f71adc34885b50b5a07a45f84ac7917206644618185118a231c45f89b10cc238a445e820b19f638c4464870d19361534719833b01ca03e466c8d77081e22cc71a88c10d1a2eac56386c09c6b096c31a822f04f6184418a864f0d6138ce45a8805115e08c411e82450bda30a42f988910bbe170420b80cf0ea138c646288c7117e06644d888c30cc238a445e820b100e22dc39a83f31a0a297267dc8c5118e22fc0cc89b11186198471488bd100e22dc67d86f511921cd41dc8dea9c531554712cd2d1af617b470fc0e51c2708c419d4aad87720d9a491c3b506d50fd65da8600858b0a4c1634199858a22ac0cc88b7100e202c0c288c707ea248c19d80f919b20a4c714492386f2090444443f58332201c45b81f7154a22ac71482410676065c16342c583320b141038807116e293a162c199031a05d470b8e248333) (ReplayFast.packedGroup 6 0x290c0a48ec28973052c6fd84b91b96208c31a89fd149608f41228406904709841a98dfb1b0a208c4b5893712f23b244c38279146e058c0728ad2904709846c28357020a0d4c6fd8acd12d224d475e897b04f228dc0b180e501fa2b4443c44b98972052c6fd8dcb1c1a10d44888823130e262c4c689891d92188c3468d931862092446d827918de0bec18e86c10cca2272411c8231cda25bc582899c9cdb15fc6918e6d1b4625c2736cda31522269a691c997132a26cc3468d23049235ae30186e71859244631b8d6b092a09141414823886a10dc6fd89811292208c488897d12d225ec2ed861f1dc23b0c43c80e501fe07942ab8495102213e431b821b09e616d42448417191625fa706c1231d0a2b745218ece960b36cc4d04ab181fa281443844b98866052c6fd8add097226244b5893712f2109c59e81051cda057a25cc14b08662b746e58b0509723b8c2bf8ab112de24ec4ce84c30b5a15544d04ab19562368c49e4ab18afe2ac476d89a4960b37ec5828d6b0506296c1228ebd1d021ffc3fa8ed70fc537ee07b811b02bd35ae18b832b023e255c6b54b05960a264c4be896f127615fc2078a8f145604147064b058c363b7c771857f1bf62c144388a0512652c1677380f7160a047c6ee83171dc92c161ab824916093b9e6b1815f062e046c6ee8ee5849209e41188bfd1d8937ee07e8dfb02be3b1e0828ec69dc73b04770c0fd1bf63b0a76fc99712f63b5449c4edd92ae05724adc95b0a053b6e313842705992b362bf85030dd22b3276cc04702bd3b563138ed49c032a3c7004ed78c3e3b56213857f059937ee08d80f502bd304660888e2998b15dc6fd42cd859a3312769cadd11e936160918e850a2a3614768c0f71d9f03fc2034e85824637560af815d018a255a601c0b90b6505462bd8c628297052c0a889031baa26144c8897709be3a1407280fd1806221a742c14b1d0a046c766cdb106753a160a5815112063754291806702b2052c4818e851d97221c1c089ae9d7308ec13c830f1d6f0c740524dd59322048c28f8977086637544438eb196122812700ceb712652a462bf8eb0897338044ca414b89722a4408d814b1d920cea548c4b9152203dc736c0ff1486241a548c4b902a223dc5488e6d1d7221ea764c23d048a241a75cc381131d39b60338e6c952310cc2918a43152203dc07f890695232a4470b89069b6f1d143c28250897312e46db8105024623d42bf8eb911e53afe11e824510dd36de25c8ec911ea148c47984df1b6e039407e8c0310d536de47980670afe05640e88ebf1b6e21aa75fc0671d7d3b260a8851f06aa23cc21988ed0716375443585571bce13c420788f8897312e408281230236052c763cec31c0e0cec762c23d048a2082761c33b1d7b08f412288108f773a0419d44b99d7a12e43dd857f00ce3afc760c8790702260a3ddc0671d7e3b043dd8a051d622212760c969140a21e275fc0fd1cd93af625c85229d7709246ee44b982a2147c1aa84331baa2c241c58ebb12de24cc43b890d103e251425c855d12e93aee75d871d0dea268275dc71f095a1efc4938837128222142ab84b89bab03f46ea4eb9951e23d2662c5010dd21bb438e8cc50c093ade21385069d07018410081589cdb3a0c0ac41f583ea39b26f3c6e91bcd3ad638d8db90d262fc2759c6e70e22180a6eac1231b960d541ab8e8505e605640308dd501491eee608857f12ea235c5bd8ead07020dfc1c5854510ee22645ca80fd0f753ac62aa8eac9d5f0c4c1674ead8f7e3aae1f185b09d530ffc20089110afe140225ccde10b6216b438e871f03b612e434c8d149d4f381c44d4ea5884e21c2751c041008a141a72ec0471cb93a363b78c1499fb0d6c116836682a3372c130835706a6375c091811b02a2399c48582f70d623a3411e8cfc9d1b09841ab815102463a32750c2f712153a7e07b80ff10dd3a764c18e0712e92d7e47a857f04c22b343748b5f06ad3a6e51b8278959b09845668a629d3315fc68e4bf989522fe274bc3ff1bb2244274ac041008a2cf44114cef8afe298c6ec8ae10b5a1bf437f842b091233ba749c07510413a462078b8b159d3a3e0ed85b09d1b292c31a85229d1703dc07f88b09d13098431986149d0f2bc43de87189d0b053c741c20112ad2a4609380e31522378a740c23d048a22c26edc261047a376a132c01104c92ad655a8e629cff047453a4e7d888e2a3402a4e7b80e20692737c00b002a39ba5aec26116b939e61068a3906a939de02e8162893312642b74e75841a07ec05249d38c66274a739c8a50cf619e43c74e71823a057a737c013109539b610080a49cd7002c00980150fe92d560058b549cd315ac6414e67862e2712533ca33063a299c4584e65814a27d45cc4e639b9627d44af4e6188662b7272fc38b0d0a15dc3964e5d80c6029272dc73514d1242e30c890b0c21396626a8c829caf27b40524b37966e012c6fe4e439c7e2654316893c9c830f241ad4e3f8c5e18a449c4d658c66359271ac19f034606f405f82189be3002c0098015102137ae009800b002a241a6e8c4cd0b5936fe07281409b431a9c6ae4a098e62269a132c265141135f635386310db535b600a87e29ad3012402685149a571aac0524ccf8866143a58bcb1714d533161248caf87160d4264fcd8d06d132263f28590805b00b47214c6f805a)) (q (ReplayFast.packedGroup 6 0x1dbc3a48143044e093408b4c659dfe31944e84eff8e021bf437f83891dfb1e942e04efb899a1f243e387c30eb61bf46524ef9873a0e640f58d190b6216d45f78ae90afe132460a876f022e050c09f801b13dd30ae1f38309185519de2ab8a21028a007c77943f582a22a841fa82b30b661c7c31e86769d6b3ad442d4dd18ea62fc43e88dd09def199c6784ef585ba180a779c4f90b6a05140598c5f0882133402b87590fa13bc66ac81429ddf0e0443d4eed882a13e2729c553097a16d2615cd1907ce394c2c18c2a9dd7137c3794ee98d26094a773c7970e353b9637486fd18c134460a28d1107cd3b8e03a884a9dbb1bfc2bd871c9d571bfc2bd8eab0e3903ce0798903135e3b5e1c0837f110e3b4c454476b819e05d43b589d701c53b3e07b80ff0fe53a5e74b8b3c9d83107401d4e978f6610aa079c0f311ee3a464c7838110f603f47248a6c9a4f1a346934e1598a2345261bc62d15252b3616f8d148ebb385460340f381e623cc4ba838110ee14fe1bf8ed31131052e61b871a81e7052c07989011dae14fc1c1888c8a7f090419d80f701fe21bc0f2837b1195079614b8b9b06da35fc0e283da81e71d747488edd1d2203cc1cc8e970a7e3b044c180fd06760dfc120889a81e713ec748839902662df476380f305520904767833b00ce03947718b151896155437881e481e70e645be8133159a019c7718555192a03cc1bf83330ed6227a771c88501fa0cec0af823d048a04744754e91915a300e463897992f20e0443349799d22231a3aec97918063b744808ee311da147c033875d0c6e0e0c526888c9dc723e41c1888d04823b8619d80e515a13b7676e8557026603cc37882411c9a13ca76ec38106fa229a601cc03115925e64bc8ed7920221ac37a80fd067623e4120888d1d3319bc5d249799d323b5c291843712f23b7276fced3110525e64bc8ed31d813b764bc8edb93060dfc44d4ed78a3e3b3c5664ed3848238f2767c2410676039407e888510e21554567887c959b2b34766c88506fe2192566c0fd0676091411e8231159a26ac750c37f11492b361cc8acd06fe39fc60887ec959b3b1c4938941159a266274cc8ad118e219c748c0fd06760904747c37f11112f3e315866509862f3a57bc61f15ed346e3168e9098a7087412940f387323b1c5be8c53192a368c5f280f306fa0792629c53f07fa2b820f2c39917ca368c1a280f303ca152c1f38c530b6914fe1cc857f0a7e346a079c34501e60d1a3b5c6f1066213cc27884170ed5368e2c18e8e8f2f0f9c2da82d70f2d314e16987968a7f0e647638b7d0afe3a844bc89b71d321c7c0f6842705be314c29f4d858aa61c7c7638bfb0f7a30046d14be583da0f9c05c85b492f30e642bf89791d321c7c54485ff06891d8e15b85ea81e73b1c07984f30dd2361438d877105be1d82079cec701a204543b687710ec61d8407982df00462f92763c4ad09561c7a566c40f15993b0e13f8615009e122a566c62d15993af62bf8d6e9a470d9c691836c9d4315fc1cc8ce10dd61ba437e86ff068a26dc280871f0b660b7c2ff84bf97c21a6c3de87f1097e1d4a73fc8a706ea222a33bc48d0ced35ae3468d6a9cdb103c2224e5399e2345438d4e0d8e3e1c7437f8cf098a71c7c38e869118a634526d1cc2b07cd361626f84e30229348e0e281809a2703fc61a4c6b82ea382c0094a55884a344a3cbc0b9012231ac3cb830c8fcf08fc52a43f58bb6187c2bd8a41081e10541fa871b17563ad434987e719eb07b4181c30307cd0fd637e871107e900e624a803908bd33be1cc87bf19ea3382618c76d02291f9e5508a41082a19de3f38676982303d473f4c038702231a600c1db1ca52f9659f871a96fb0104021834a959b29045664099813210aa5afc6f5193633c23b5c74b0ed603ca5a6c48909e12c1605a8c028ed313c4571802109c61da40794acd881e17cc74885ef0926151c37385dd0bbe26f4571871b05be1e1c1294ab185be094a525c6850492184a4bcc4fb1d2e3a6453184a908561bf437f8cef0f66154c3e1453f99c22a2438f86fd157612b45f2449980ea06940ce803b0a7e1262488c89f081e224a411c6f30e26180a25cc399072622aa229c40f1481052e25c814b12ed09ce2298432829712e44818991107a052c488888703ca155c4bc805d00c2019c1398943104616c42bb8b4d130a137c21384f3167a03945be49798972052c6fd89911222221c2ab8e0d130a137c4bc80e509e525e625c814b1bf63b32488c83d067a04cc0c280fd1d0a26bc4c285551222017403080671286044c411c9a304c231bc1ab8ddb1045044e26f84270a0a140427984f1036a0344011811301e61d8c3b6491181fa20f46fd81631ac636c410080a504ba09e451b83529047046c3f944b9897223dc0a588231b0a2d7a411c4b911fe23dc0a588fb1046019c47684331daa3b4a411c14b1bf612e447d88ff11ee203c706843511ea15fc76d88ed1222348c6d188fc8973052c25c804700c2208c6c2826112be375c75080a4904712e4030814b104603dc08d8edc9047052c25c806708662b740278823131a26244b5893712f2261c30f84271759208e033806100ba011c4118a4b182222c412c8c6e949715fc525896f1db624ca525c95f0716292c3ff825918de300446f4a4b8afe3b6c3f18ab11d8e290a411c05d1022) (ReplayFast.packedGroup 6 0x1bd411383810e361a443df857719360dfc5d58c4118f6198478b8b930a8a15345b189791e4a103c6d1852100ce174c6ba81d110ca21fc1f382410c6a1e0a1fac3f506ea21121fac38106fe0fd279bcea110bd3b7e1ba88e29d433b7c7504f3387160e4c1cc83811e653cd60338d749e670dfc4bc8f319e5a2114797c8691da639fa796c3f50f6f1edc3b843f5907e210412083f492f325e4421495f972a257a795c6fd0dfe159a794c71b0e3a1a443e945678dd2159a793c88505d22dfc3208f0f159715b45654f098abe3c2254fc331000507c62138a9f03e13966207862b1aee17ac07480ef19652b9e26f810d06962b9c2824a719072235418e8a7110ea253c67c8b7f1c3239644f24a559a4e29541a34f258bd632ec2ef89bd0f861e141294f238d1233c43e1810b1e431e1479083468887075c2214d6d8026002c6b64f2186960cc41294f1f8aee1efa78ec20911e13c6e16f87bc9e332c4c4a04641910a03e43204f1787fa100c2f54f15852a3c4e43a81a09e2305d4783819e9e1f38646414f0d80de23c2783c56b0ada31aa77fc0f919b12d160828123168a260a77cc00b1def15b40d24eef8c6e0c5c6c7825d04f5363e31b83171b1e0292773c25904f53b4628e84311d113aee2908067143a057c09184349aeb081407e816289ef35d427b4eb5886a2872683c06102c52c361828d068e23098448542cd8dce1c4416641f1961a2f6a042c08503e12d262908b489bef091c6fb4b63844e2b7437a8ead04c22d8c4854ead87023aae43f8e9b86fe3b4c4504e8584621e5c781866515412a4638085f50e1e2b7421a883913322504472852100ce28744d3868d177e1c7c12485771522058c1078c6e9bf708f44754a918a42019c50e873b1bf620e407280ff162212544758545047a334c74d8a9095bb14740918e8515ba290c7684e9d844e17d421a89410a42019c50e8bab134d2b7628e8adc9b77260c26f84270a0a04146dd47118e2218026ddc3571d7626626d1c87106fe3b4c4494a1d8c6e28726c2c97b081e29041188e3c9a1321f44368879081e188421385850b1219b45468dba98f721f4769889e98cb137c7284c2b99ee2e3e2418b8e952303fc07b8ac511d514e6014803719d505b629c84e302d91ede5038797848208f412287ec8ee3281c5ca833b01fa03fc1aa835306d20d9c08f822d08fe0602113c771044e0dfc4c74771844e263c113877106ea236a3c4c49b00751dc6113889d04820e0477782e90ed3327419d444383ce2be20a5c14b1c6110f63aa8056844f1da421e8227088607ac01f8231124e25841f382b11c9a07ac0a883e7028a2a543b885570aa63bfc615871d0b0631923b8cb111b451da6221870f07be03cc43046418f2e221221ec3df0e1e03cc2218399071610f4430463f97d6220a246c76909f1110e2aa86f5044e110c0f5803f091a0dfc6d142ab914a0aac441448d846207ac38783df07160e641bf838106760394246836901be11a41aa810515b112361c584b908f731ec09f446999b207944444443844e08c41ef870f01e6274c420838106ea20fc1fa8844844f1c3c1ef822685570ba45f5422781e61cf4155838b0732089c4e9837f087b231c12a8c7b1d3909561aa8ac5020a049c56c88eb01ca385a113c39308d207ac01f8d850aaa1bd40f5839b073a0e645d28c411d5a2a4464a8bef1df21c5c113855508f5089e0f585b5091a12dc0a88bef192a194c1cd839d073219d431d863f0c8210f40598de1028a050c07781170eda1dc43ce8d470f121edc20d842909e21bc411382550bea180430d8d09132910f65f78c9503d60e6c1ce8399182a1d6c57c876f0f0e1f1c08b84cd02862b642208443087a351c27886010de209541134d858726229c6c288e50482155c442833b05d203e43cbc10111d511a64308841108a0e04120883f07eb0cec1748c6885571e5c4e981eb06fe00fc4938961135633d41f38151060a0bf415982ab13320fd423442ab8556346c4cc49d386fe21823cbc9d303d600fc3cb86f50aaa368e38e857b09563254773479783d600fc4938961114e1e5c12085570aa6151c783871d07ce30ac2c18c65016239340a249d390921fe443088410dea15545d286530f7e1c6c5f28eab1b461a1477b885d10b2274c3368eb488f705442da8f0d0cda196c0598ae308f6050a6c2c1eb007e3612786c5550dea05447848a0d1e17196c3864f098cda1c32783c6f5124e1e5c2a98efe9dcf368c7734acd8dd61ba4772834518a22b3438f45678ace2c42782ca950fa53c0e122823d002d3c0607c8f0098cb3b1c63243fb90da03e408083fa9e03040400b4efb86120f9a746c145003e13e26c2c39d073207ac5f78c570b6216d42bf8d8501da04fc0a2811701663a326c2c1eb0b6215fc2da8bef073a0e4c1cc8d850166050c08b83890ece1db26c2c1eb18ae0e6c1ce83930ec21e841c44b4d85ae27423cbc1eb02a23b1c64a85b50f2e12f46154469969a1bf42ee871d0bda160c3168468969b154c5f88d848f2f07ac0a88ec7192a1e5c6d185b517ca03b45108c5f028a110477d479783d616d46d18c9502a23b1c7738c950dd22d3477f44698be213bc20b89ef02890aae5f281eb07ce16c42bf85b51b4605447638bef192a3bec234848918be13c407786f10dd21bb438d82d70f2e1d3c25f89ef0556)))) (q (q (q (ReplayFast.packedGroup 6 0xe041bf839307163cc26b5c399071625d446381131a9931be433820501fa38441748c6e9a9b2bbc4d04d43868a0d1c127824d161d347e2ff834a9a1715fc685475d87160e643ae84b89a331a4c38d4d098c9a0db2339c6730cbe17023e3cedf1355133e3ad87c7099d33ee2f08600949704345254cef9c323c3c6a18ac0949735345834947821a2aa4525834a91df0f1c1e28317128e029403088ef02c132ce290806715922bbc75a4c8b8ad615b40054b0196fe3864737449587be1c3c24a82271b9618cc3bd8b33160201746ed89fd0236101a5a2c3df0e1e12546e585398ef6098458080610e29125607e80f701fe1fdc31982611bb608f46c18714859b03dc3ff411399161c4411383f5059a32cc089888515ba03f41028a55130625042138627168a05640278447081e2662089c3f5022625e20f8c6270c3e24e2089cc8b07ea089c38882cd1966322c11385f51b72310456e84351d2a12546d186270a7203f46c2833b09be044c122823d03e2151470887f48a7321e46848c64859b17d437a8add086a260c24a89410c4e109c16644959d76148431b8539092932ce677838111ca0e4c6594cef870232cc1c58771140e331e1228dfa9967089c56e8dbb1d3932c602280430c090fd61fa8860991726ac42f83811d4131be0d28075112111ce09f81411aee38ac0f384728a2f146c28b4aa995522c1a5fcc51b08652eb643a8cc696931ad40504b198cc2270c2af8e58959b049c53a41b1836206bc54483469523138429d44f7882a198c27b4a7f89be322a24ac067092929c6316894a92f30dfc4bc44bb8c6a12ea530cc971ba1282e3448cfa937f1bd479544bf895a12fa4d8cb9514fd25e61c089788ef714847684403880632ca38acdcb18dd13fe0078eb88977147c58c42cb8e660b2a234c04517f10e761068b908277177c20785eb0d7a112a094c04902520292050c4690e22269c4b08927106e028477d839d118e1c5427f80ef0276043458389b50dd6339c2c4871b0d222be209dc837124e2584050871509fe03bc77d82270b4a04ec085813507ce34641828af9161e1d843b38ce70fc20e241a2835d0e02089467786f309c2162a09dc837124e25844d58efb09761c5427f80ef06960d1c124833119ce04ec3c2830104a51cee67383468e2b3bec11385a503be03b41cd8d19021a042c3b087e1189a1c747068561162113fe77d82270b4a13fc0eb8cb089ff2b3479444bb8d1a188c5d589bf0dd61ba4127824d068e2c3c08580ef1c290e7623489a70e220284099839d134209841ab8105073613fc09d84fb167a3034212833b13fa2664120861b1216229c3428b0c827726ac1f381d713423bec4b08927106e089c4c187150e3a1c7c7068d1f0dd21a14628842d0c2e04ec4a08e3f0976112238ac9831342258449385a51452250431787150e361b0450586c48e2b18bc41b86910eca1f4c4cc813b175913fe17d8305114e090413c833b009e36fa1cec469134e1c4405089ab12c220dc11385a50d1a188c5d5871f1a4e1bfc759842504920e744c184ff1dca039419d899904822c34453439d8aee378c1ab810507363b94072833b1d0a26621cdc1df01da04fa050c9ab12c220dc11385a507160e4c1cc839b073a23944638aef13421a34311871501421c642c284ff110a29c44d888a689ff137c0ef80ed145604fc0a28c51021213fc00f8a610c011c5657789a10d1a20e44b08927106e260c5cc8def06a6029412480a70c0635ac3b08af90bc61f846a38c4c8e2311a44d3871510c226ac1138711118e1cec4d0877b110a03f419d82310482266445386290cca252c4a08a558a423cd23bdc37d06e62bf4472473b8d1a188c693871b0e3e1bac2bb834709fe260c28e8a548e2311a44d388610e2a20e44d58961106e1c3c1ef873b044e169456e89830e221c6c38f87010aee16244728a911342098457e8def18de0c141be8947014e2d241f3877b1332390c17f4a9195ba1c4438d89ab1306188c166842715212bf64538241165a0cec4adc0ff01ee23aa388c6850d1a1c444d0471590c226ac1c58393073223944638aef1342188c57e40a18d1a0e2c37387150c0602844ad4afd95de268434687b713632c344cc446988d20e04440837f06ea228c470880584820ba4780833a8f071bd438686930c3e176c2f5858709de2bf235cc2c915820a5414d848510e9161e784870d0bd6153427787c3188e3122234c46906fe3b7c3c186f517561efc64d871b0d121a4477d8c411e5e039479e86850b0e186c31489b31c7e26c45738b1312f5161e37a8c410f7e326c38d86890d223bec79780ef01d22eac4028b7d1e7e2464791854d0b0e1c3457c86b919ce0f9c09a83469e7f2df434886611e2e2e4c2a68f22900b22bc40288bf0cc22e4c2a684ef196617aa79ec33b04821e5c4508801111e09845c68ae511353cbe6238c4519213bee0f38efa9dbf3cbc76f446987160e4c1c0837f08d212e4434888b04820cec5628c749e77041459e44698f060dfc1c083990716089c38783df07c63cdc4448867100e09041748e1906ce2e7c14a829b08d2224443a8f39980e01d477b4f3786aa0da408280e1027e1e5c7264f3384820cec5628daa9e5f0e041bf8b63914a0aac72447838e1e0f7c39d8f330f060fd24bcc3751e5d1e0e1bf83811e6e1e0c3148c7a8f07) (ReplayFast.packedGroup 6 0x1a5c4a7cc710fa51a5e38d869905be1a5c1a5810d18911ae65ab8f0f198a1ae2189c94f062626624a7cd0909461a02189c7c7044e0cec11e88eb147a08c441c80a1129e15b40388312929f01fc64184dd01820db432781130dbe2504319845313410b0e05882c30ca62e4c2a28d090d02128c0d0894f0202068a4a7c22704120dfc4a780f90fda003c47842c38586040470b475d89ae18dc3ae8cea85870dfc05887c701421bd411382c3129e039407c877b0fda003c5ab81e507161c6c3428113146e06842b5856d17b9253e0d1819d0ad615b41048bdd16ae23c400687ec85870dfc05887c701421bd411383df0586039407c819703361fb40078b5706d20e2c3df871b0aee1a1435c84d3093a17443bd81130c6e23bc18b83c7111123be28d889b0eba013c592477b913e244444984f90c5a1c2c715475d8a36117444d842514951ae62a1801485871c3c19d8797001a0da41c5871b0d0a0b0c03f856d062723c40cf42c3812e0254104832b07b6067c0898acd0a8a2444570889a83cb2d5c0078e1906d6005414e856d1e2502c60508227169204cc15480b1110a21cc3fe86f503ca19e433d8bd9058605fc0be86b9000a091c189875d01ca00bc163829506ca029405384dd13ca07443bd87bf0e360f9c427cc4716991dee1cc8f3710cd1d7633c867b17b20b0c099817f186a1ae63fb8103047e0cea161c6790cf62f643298b930a8a0da41c58c1f0f7d0796058888501421c3c1ef8241063e0b3c164829505360b0c03c81e5001a05ec0bf80a500e62f6203cc00500da01e4052817d17b10b0e18f824105920a6c14a82cf0dea21f411386b9058600343ae84d300e602943bd80e506d20e2c38d868502261b7c438861b11dd1dee5b783688ebb0034120807d17b202541b4838b0f7e15dc6c7833b0a8621c40728df28d730c7c1208e4b067507963fb800f047e1f9c18981e50386071467e42c394ca1fda058c2a90f8e028411382e90d72194c33c867b143a1bd45c98545016205e40b88175001639ac24283130f2e0b0c16382950ef6244c43a80e509ba03340328e2d0fc50b0e0ba82e902f2002c2428171058601bc4a78c070eba338438d83670aee2942058c6531726151437a8c4105d20aa41138b49096a29bc42787ab07161efc38d8add0342068c0e880e507ce051462382d70162274256ec2c306d9294624286850716101c09980a502560bcc28c86191be21ffc525810d1a3d287617488390c82320c2b581790fb5213e70c836b090a0b0c78a46b981421ae41138f0705521e5c18f82cf03360cea35cc2a90142213c35c817902e205d43b5879715be0c7c16489e90536121448946b98dea0ba415487c7044e12d452887bf0e3615dc3428a6f0f2e287418f80e5033e349435c4a6f801a03e46ef8f0d1e2128763fa831f02261f8c31688ef881e38ac38584f8909f0ba441c86410fb605c40ba876b11d51f6e0d18f0d033d1df66ef807b18d51dee14a8bad12251dae0028075048e3aba388c2ef1e2514fe73f853986fe29ba24acc17044e16941c9870106ea1c744d08c471b721f4a246c085091a21dc429853f12e91236042838112e908ae31b8d6a8227135c31b86de810b0214089899910b20dfc63d4113810a0e044cc40858a722c04089822b1b0a1dec0428885091a3b4c453448d910a20dc493837111ca03f419d8245047a23ac70885450ed502163e3871106fe0dd4042861f0c5a12541bf877c810b0dd41bf86f50e221694763871b091a021424a877d80ce18dc52a8a4d10c912363e386f51e12176c349848d1b46148431b8067143a383c21284090c0a2904124823104fd1236207862108a60fd43858c9509191dee38783df07020df4453837311ca090419d80ff01ee079447545399602044c601822a892b21c446888931276081407e82e91e2234ec3f1807519160692042c6f50e363c243df840f15260fd40428c950e163c5a042c71b1692021429c43f58a9a329a042cec7169216142c4874d197a1ef43be808507cd08ae6c2884310c21f1c1c0883f0dea2d2442e85a506ea0dfc1fa87bf0e36211442085770d0a0c7c115884d09ae18dc36f86530cf21c3473785451a4908ae120885d063e1bd4784871b0f7e213c424862d081e2a4c11584950e1a18842a685399892022c3de4495907e0ba463488490ff2194c38582cf0ed63b8a115c40f0c5a1614570870b0c4217ac1158f2487eb0dfc420824115bd044e3bd83f5160214e4388833d1b0a044c24a88e5110a26843808add14aa0984319871b0862369224ac4951d5914e63bd83f5067a36140898711168a20e444289a101fa14e23bdc3f51b0a1dec388833d0e1e0f7c089838113422ccc577811f0fb51dee388833d02260e0441c89a10c661dec4778aee98df0034002884a96030e6458088b90726235c4ba838b1b752c066c28c6f07322c0446384b907320e2c1c0886706fe15ac2b6888916fe301a580cb01196636fc4cc4cb3960232cc1c988e51b7f0e641c5811315de3ab2659c711160236141c58cb3160236146378545071636ec4a0840f15c22b244c14dbb86fe0e047964b45968a3ab2580cd8518de0e2c1c9884510c20e0441f837f0ada2c044204d858e1e0f7c079822710a535ae0338a4c989331043e18c491d0d31be1cc8d6b06fe0e046c28843097231bc4444d859ad6)) (q (ReplayFast.packedGroup 6 0x5c4063818d031e1264086858717360a6c14a865107160da4063813301620cf41bf8a03093204342c38367052a0a6c5cd84df173e38641cb839502ca0e041f183e116c621d45478005007a204c242882d01b604fc0a180ef0b7202cc3cb8adf002e18a46a0458786fe0da4501849902e20d9c5368209151e15dc6d6800f053a029224cc369031e06340b88b9f1c320d9c1ef849917360a6c14a85870ca320a44838deb043206ec12380c50f1227a22c3c875000a0134408859514d21734288449994da226c2ca872f05e22cbc0078874818f0e2c1b48171173e38641cb839506ce0e041f184990b0e2e6c14a86511052327448380a500ea031a328c38b06ce0f8c1ca83970932161c14a829b021a137c27d836902e238640b280b1151e036c74a8505027e0ffc07280ef0b72029c0528acb090916e63b0874f15f21f843a48ce70b1a0be437c86f28b0f04341b4816506ce0dfc400888f151e15dc06d813f01ca03bc6d6821b053a31b43a480a70e9d12661b48171173e3864099833d140605941b3837f0702036c2c38b9b05360a542398829193a241c052824700b21262239cb550ada01ec23981a50b2a040420385188b0f00fc536888f1136165439782f10c9e2cbc5ee800f043615b405280a709aa1d3c57c85d10e92351c28d814500a2224a25ccbc3152e284224ac8bd19b23ce4448439386d205c45cf8367113a22245ca8e4119fa029418183930fd90f6e1b383691c322e7c0b883d517360a6c1ed8b9511aa01bc24a8c9d120e031e0d2824716f2126406389e8892b38645cf836902e22e6c1b3829b07b62e5446a806f087a11ce4088df102023bda21ec59514d22f0c3988aef0d5d0f6e45e8b5519b22b2a1eac89d113622242ca872f078b0c0c1a9439397861ca4080806b0b720692189c56d00f62f8a181c64f19ed0be6112834885871be42a68a9083cb221c43d888110fe368443c41cf91522274451889b165e35720cacc410dea2582058c0b107020df44cc8961073604140768c4b03be051401f8b49032a0f9c54a81cf0dd21bf437f84f518a21d0c20784170879073e38d884f0e3906561c5839902270d5446340b18162044c434817386ea2212089c0b10a7e09040ca8113031a0cea089c195016214fc0508adf02260c7c1ef822711ca0e4c380871d039e2ea464181730ad605942bb8839058603940c882cf058e0a141498363014a0cbc05389db118e125436b8d30832b02c408988e5072620e429f8227048206540e888750676039432082571a210656058853f0142090456f831f0226239438083930e3a1c6c41b82270b4a04cc0e78ba9190615ac0cf81a101ca01bc6238195118e38c416f894e839f190419d4113816214fc050822706ea237416081cf04820c7c089800f1752233c17c818f03c90be61208adf063e2ea400a8173058603940c882cf058e194c1498e2b1662234426e8b708587003c12081a500de0294149829f84ae08ba0e7c0b106ea14fc05082270226003c11f831f1752233c19d81cf032e07961628874839f14fc11f80a115be0c7c5d4801506760394295800f0dea0dd446e8f09119a0b0411385a516921c3c1ef8133034201bc0ca84b911560f543df871b0aee311c342869703ca04140e780a50526095c17c41e58f7e311c37a8c41068e11cc378870b09e50656004825904f209ec31b806882270dd4058853f18ea3922058c0b11d9a02c43e380a1044e16945a481e502e205d40898961124e20dc4cc8839114e0c5c663819501ca19040c68191137e0a7c463839919c2311c16180a505a21f4c0f38302858731142d2892712c226fc41b80a709ba03343e980650d2e25043388e2c853f09641a98365045d0656663833a804f20e418b806b00ee009c0528c830d4a0a7c594865106ce268432982f30c4209f431b8940822705d40b887c7044e1bd41bf819501ca040455b818d0ef61fb426b800f0f2e0c5c31b8eef11120e64670871b0aee1a142e881131b4e23ba0cac37f02ea05e4113819505862f742b681a50626385c3f64313844e003c1898874858706541bf889f111e1bd40ba81710f8e089c5a482c30fda0f6c1c583650e361a141e281a50a8a1c343298650878b1f1c37a8171032a0dfc0ba8b49044e223c44f82c30fda0f6c1c5871b0d0a1efc1b28005188216940e88875078a222459486511142194c3c143db800a089c1b3829f10ea029426e831713c90b0e31d86f51e12310400782a106ce0e2c38d86850ca2194c5c985450a9a06943e188750fd20b446bf82a50d3506561bf817502e205e40ca818f058601c403b87ed18da0c4e14e836705e608f411742c38dea0dfc44f8f09111e089c5a48bdd0c760b0c002806b0066009c05282d10d4a0a7c32883670ca60e2c1e28b930e3622242a6875d1c8a1ef2161c63b0f8e1bd4784888f1002310411385a50e1e0f7c3f6807f0542029c04b836707b60e2c3df871b0aee1a144ed86510dae194c65688a10bb6187c6dc8b8d0b0d079611385a505862584493883710720c4c35c80e50c8226fc5ab81e507161c7462387110ada06840e88875028a0b4478247119072320c1b6856b0e211ae678e819c86270c4c080803106750c4e05882c3107220dc4938961044e16945a4831301ca19040cd89bf0d72121c038836907161c746238c4506da0bbc05283c7118e) (ReplayFast.packedGroup 6 0x1c4c18609071e26640c2892712c220e441b83e307160f7c09988c7071a0e541cb88e506ce0da40b281711406036c013872105e20294053875b15f21e6c1c482a9165e086c3a28d47046a105c0a28a4100a2268453b8940804f231c1c5836902ca036c0b88b9f06ce2664099872f0aee16544c7873f08fa16c42a285470722009c4938961107220dc10d8297053a229c05280a7141a2be42ee865d0e8a08d42f6402790720c5c6638e19133206144938961106e19044758027034a08640538097141a18ec67782a28723186c30f862d1e3226821c7c1850c12001c4c1892712c220dc1f183e1071629a43958729131e15dc2ce868513321aec35289a70c5216c42d98b0d0d82151c32a8bfb0f4a0e241c7839117c11a9600388c707161a9c4d0861f196e1a9235dc685000e249c4b08839106e0f8c1c5838d072a0e5c472836706d20a141788165014a036c23e85b1014e151c57c8a0d0ece17741c482a90cba2cbc324821b0dd2351c3a28145003e13d235cc64f05e21aba352c6850d4e2a2c4d0469789c213ca328caef13420d4c1248d931331182600389aa8b731d843f08c25028a312c2c885b31a4227bc00f84f50dd21bb435d403f904e07ac01f4587941229a44c1457186d236341aa44c7835631ca260c0ed13e510fe3048603087e10a2255c4ab0e550be66a38ce705f21bca255c57717790d6e0078a1880f721d42b689da800f001c03d80b106ea239a03dc37500f50c4e562811784821da203dc07b067a001c1c580b107be2024469811711b607ac2aa82c10b6a35442bb81b70e561cbc39f86850d4e237c46e85db0c06092416e835b156604140598142822f01ec1c58b95000e0c4c08b82d105c20b541c082c10a7e21a41d8817f11c10ec639884210e52361c03783250d46277433d8bd28627001c1c581b3036e2a3c46c8a690b2a1cc439788e10d0a0c4a08bc00711a6202403d838b01622e5419e8ab30762029c0f387a70f621dbc21088e106120b0408b88d909561cbc34286c50d82130405984c70e1619840a28ae101de106a255c5770b322a3c052810504ba0d6a08bc4fb0b2a1cbc34286c50d8202cc385814317de045a210c7310e561ca42cc8d2a80f70dd4210800707160f7c45588db03d615542da8d510aee0e04160843d00f61cfc395443d896e04cc29288d909be043457089bb0286102421c8425009e116c468407b90d214fc2bb8397119a20241c580b109f61cac39786cb0daa1a1435386ab0d46237c4ee88dd00f6176c5e986030a560d0c126859115b2351c3ee442186ea10f4003838b115623645de857709561ea421044ab977a15dc4e6443d871629a42ca87310e5e1a141ba8421800e2384189c3e1058205fe360866111b901e618b8b70800f001c1c58079018f25340f58c5680f302c44b284a9095634744a4846d08d61194047808d010e12b4253859514d21cbc398895900f22254063838110e5031e40d8e19173e0da41b3817105e2193c0528875173601bc65a8ef90fa901e618286690d8501ce2a08a1080b70a74150801510ea02942b68e7a800f031c2aa837f07020f8c1c580b106d20d9c003883d1152221c5cd829b052a38645cf81710fe6380c052810100ea091c21e89a915d2016c4a1400787160d9c1b480c70b4a0dfc1c083e307be0c4c4328b9b05360a5400388671a9e15dc5e1872b0e7e1b2c36a80730fee037c7244073848e01e41674007872e0e541c5836707020dfc1898865052a031c2d285710ffa0da42aa83e307be161c003800d02f605fc52e80a5090e01cc05387530fa2353c2da8577096e1cbc395873f0d6a1b2c26684a5086e10822c3c38b06ce0e041bf8865052a0a6c5cd83690b4a0f8c1ef87f7048e01e46a785770e5e1cac39f86cb0daa0b3a24cc0e519b212566138a5e80b7016c760443d8cf61daa189c38b0626031c2d2837f07c60f7c6a783938aee0e4a1eac0e502022bac408439386ce0a5414d836902e22e7c70c872f0e561cfc36586d50f2e27a4560848501490c4e1c58367018e0dfc1c98889062608b41a9431386ce2cbc1898bc287270e2c1b4817102ca0d9c063837f07c60e541cb83d5087a2cbc1c9443d911e20042aa800f043602940538af9083b351c06d8e8d0e890f561b382f107271cbc189c5771aa1031e1bf8381071602c41b380c7107a2644454888717360a6c14a8e19173e1fcc70188750625031e1c5836706d20dfc1c08133018e0e4c432886710f60a6c14a843d08390e4e1bf8381173e0e4c44e8b9b193a30d44834393973e38641b3836906fe0e04099839317360a6c14a83d507b613ec20ecd8d14bd0f6e5ca887507b50f56403887509290e4e1b3836911122e541ea84fb1b1a3904176887507250f561ea8366818f0e2c1b3836906fe0e041f183e1016204cc19e8395072e280c063886d0ffa219443d829b052a126443c84df021a107400680cf02f6029405387610fc22a3c2c683f50b72007c0a1441d8702031c1c583e102660da419e8a0306fe219443d836705360a5424c8879021a137c5cd87fd10da0e5c1ca816507c602c43fb80050032091c03c8a8f01b616e409f8143014e03940278053014a00ec438817d083a2f6224cc59514d21cbc44187310d0a1abc440851710e218bc360818f8cc221f2063c13307160da419e8a0306ce0dfc1ef8e19173e))) (q (q (ReplayFast.packedGroup 6 0xf9c06381330d4a04ac0c98019020201ac02c803b0812095449388a713320ac415982fd0be21bbc2ef8c8684ab102453681330aaa354457085771db6144c2268528839f1f1c02d8a6d03d6001c1f380c7007e19445cf83671c320da40b2817101b6073c10d82a1053a00540528487014e0954182c8a713320ac41598305154229c44d389a1128218d43538de884ab036c0f5800707ce0dfc2aa86c5111e227c2da841d01de1b443e48003161e346c18084cc839f0d9c53681eb0326135459780190aee167c6a885b108fa229c4cc83910a8e100c15882b30bd9016e2d281850266016c1548255039e0cf452f8dc9079229f409684fb07b5073e02d8241039e0cea20fc59508c10fee2b6856b0909073e120825505d216940c2800701ca04046d5864107f633643d5841f07960f340e78047009609e4688827f05f60c7c0eb81e70c363c043308d7b1c5635dc363855f08e72bcc20b84cb068a339c3e441cf85d211fc05281cf063a2f2a20fc25505d2061466c86411b56040407282410b4a001c099836906ce38640b8818d14060a6c0e780470096121413c8d1104fe121c56f82fb03ae079c30d8f0108e619840868ad315e60d2a0e7c29b052a0ba423a891316aa0c7456989e90fc6044e6c7867c80b704cc02d8a5f079229f45cf8ac5025a165426a405b8ca216943e38007016204cc35d8b7d094a1a8c43a805b002203e40ba8b9f01c60db40cf83cd13c204140978b2f0a8a029c1a384fb0e4e325437586f1066213cc2788d470f92044c45389990722282420a840f060a199462e411386fe1c3444f8661039d016e32886bb094a1a8c43a800702661a94089841f18da0254095860909663b6c086834b049208bc1b2805b0ad6068a259c4b308c2016c12d822e8c130d9c70c805a883f1a9432886a310ea064c30484d5079a2784095806b00b2069401d85450ada102420f8ae1089a260a304c6a310ea0dfc26a83cd13c204ac0358059034a00ec2a2856d0812107c570844d113513566d68366894b15dc2ca8bbd1db5064e3f6837f11d5044e35281850202182407287c70d7619442d2800702661294453899903260f344f0812b014e13540eb83e50daa260c08984df021a2b4c4d38c51069618a43328af28dab165428984610a3636844a089a70da7199471644d5800e0f9c68882b10566096c55089a083271aec25280e50ca204cc1b38e1906d208b4150829d002a05c40c981911406029426a8d830c16260c0898a2b0cfe3082305c5950a321cbc3058460894b1f1c07286510b4a001c1bf877b113e10dc25283cb079a278443a8d8f014e136445186610c5235ec2a2855f178a146c76d810d177a04fc1a58c4707ca2bca252c89f01ca0d9c70c8369045a0a8414e801502e2064c0c884d1014a363c6c1867f1146186c2528661081235da368c34b068e1cec16986eb0f262e9435e830c8d8b15542da84f91af6051400f86bd1de51b0e59c82a28347068c05f819e8d773a3c46346a5998e0dfc3cb46098c121902351c3cb06ce0bc43974651801a001400788390c130dfc3f6444d8a26113428c459d85d22e7c1b3836908ea0a540b88eb716a1159e1348280895f0c044f7424380b2090c01d44ab8a52333a1b0cbf715c5044e4c1873109be231c08684ab095e03bc1b089a10d4e044c3934361821a20e44938961106e001c583834b0e76352c197824f0eae239422189e106c2050a257c10d0e6204cc5de857715d6151425780768213100c57181090f6a10ac59e407b90721cc42ca8da11aba159c65c89a10d0a1aac26e85db0c3e18042128519020a0e6c442820900f639a42ea458789b62a9a2b8c5171281159e4fa842088c3118428c447b8a3237e421943e187c211865fc8512871b0e340a243e1800e1bc44eb851887a71c0c3828566878b154c776438f8a36144a1c6c05300a2350a1b0c0a700ad09560ba8f0714dd08666a38c3a80e311dc2b6807117bd044e2bb850280ef31f429385d2804f29a42ca88390e4e0bdc35183d310ea07140138dcf1905009e2b68c7e800f009c0588007135d009e01384df09f6001c1f1838b07be26ac03b898f180a22144cc8113118e0d841c58e1914fa167c39582550e5d044e27d81330a4a137c0868bbd1376050c2bb8425009e1cac397873f0d4e1b4436989a108c2352c4a04077800e0e2c03b888507360414086811280ef001c26f84fb07c60e2c099899900ee231c10c836191ca0d841af86f30bb6353210cc571118d01de003883907160e340868bbd11ca04fc2bb836706d22e7c70c80e50e5e05c402d82f10c9e23ac43a8f0f00ee3bda013c00707c60e2c013888501da08644c7838f08f6231a1c7c55701da001c4b0883701620e541cb838f02890866003899913061824013888504320df4453837311ca0e2c1b38295053603b44938961106e0f8c1f085870b2a1cc4314872f0d5e04fc34281050366145c28c81450d8a1b044a08a470166317c32a840f118e13e41ca8dcc871f309450285b50b2202cc5e34219800e0e2c534872b131e15dc50240278c12001c4c1883907160f7c1c7802704321a1412a853f078a1cfc36586d50d561a8c4ee806f1cc90f163288a0884ab0cf4003899907160f7c1b382550d4a1cfa12ac2f1030a20e443a8f2707890866013800713060e2c3978595131e001c1c58254804f) (ReplayFast.packedGroup 6 0xf245778f3314be0d4c43f80e10492187c2ed8ba70971009e3e3838106fe21943fe886d000e04cc4338241004e302443d83e70aaa354417d86c517ca16d42bb80ef0da221f4082810d10f2146428984250a522c9c53b8df910fe09f430f8ac2804f16943e3838110ce0dfc43987fd10da001c0588027007603a407781350e760d2c1a3887d0886093c02c803f8cc218a401f405990fe22040f2863315cd00ee1c08867004e079c0eb88730ffa21b41bf8007007601641a5834702821bac37786f106660cc464d84f309ea1534385801f13aa1cec633844305b2192202cc3e503ce075c1c085a50f8e1ff44368007020a043443c859500b2063c0bf887c8077219412088670ffa21b4440831f00760d2c1a3814104921bc4199804f09e613d413e870b003e186c01f887c807722040388866804f0e041bf87c710e61ff4436835d000e0f9c01380e901de21f403d830906021984314803f160e0d1c6a18879020a04dc587887f0b2a04ec01d407b87ce1ff4436888100e20d2c0a1873b05a62a543c9830c80e30414086887900b7368420f40278f8e0e0400383e70b4a21cc3fe886d06fe02c40a2813f152a04140858107021a21e42ca802706021d843f087770b1e059c1618bc900b601441c7887080b721cc4f78e2d10f90166311862f10fe00ee28b8870804f21cc3fe886d03ca274416b82d3137a0d1421f86f10f6613d400f8ce68033006401d80270a7e061402c898f03d6090419d80e50c82309c5214059807620e400c80270a7e06143e38133048226646e4833b10ea190412c8b03045e375c732807b053201c4037831d0cfa277201dc019004e14fc1ba82410676039463a82591486375c08284ff009e0502013c0190a7e0f7c0c287c7000e02c401d8961124e20dc47288c7065e009c4c781eb07422c1c1a2834707ce041c09c88e5065e0d14169883712c20e8457c82fb068e04144c78927055209044e886b50e7e064c02c80e51a8e086c110821d00b623ac071899902ca30e4382836280b7031c02d872880b3394c197834505a60e84048878b0e9e2be45838c250b722834147864700b1064e3148998827307ac00383e701622f9454a8b050aa6151c0a2859101de1f7c3ee87490ee61f0c11081690e060d8a013c0190a7e0f7c01d88e5118e0cbc3e38007160e0d1c4c181050b2a064c09c802700d6073c2ca838f1281009e4d38a09004d073e4cc8519081e122a0c9c0190a7e00ec00387c7118e23941978b07130616541a38105068a169441b892712c20aa40c283e705a6266423085191b42145c21289a71c86250477d840f088a064c35e8225043a17b20c9c3a101221e2c3a78af9065e0d1c08383451a8e094c02c83d30d0e17ec37984e1052101ae311862f0ae2268202cc7b5068e041c1a28b071a8e1d241298145071a188c00f8429144e180201dc37511560b0446688090552001c09982410076236c0f585551aa20f9c5f285b50aee0bec362843d01de1b4408288dd0a2614642948425085e113c22888df158609f201dc375115600ec3e382c1000e0f7c02c81d703ce0f944558be90b4a09044668809055201ac46e88e10cc205fc07480ef026a00fc1a3417f8d8e38b46bb8c5f08e5031e03a8e2f16ed01663e383751156001c1f3803b17d2090416088d305520f7c46e806b11c23bec180866100b238b46bb813f028a007c08589ee80d706143988adf19721c9c5e988cf0d5627ea01dc37517d20b04395872f0e621a14470803b07ca05fa01dc24106ea001c1f382fb00b600ec006835a80b701d45bb82f1058d00ee12083750552001c1f382fb11ba00ec02c88e10762025c210405981de03a41ba82c111a6233440480071df60c04330803f160e0d141a38d4311b2092409b8b0f11be28a409d88d0807f0cc40018d72807704fc0a28105021a013c46c85950c16107c28c860d0e5d006602d8019007e0f240c2803b062500fe536803b83d60f245cf833d030a1a9456284990675006600c82e90552016c1ae8185000e02c4120803b07960f3401f8839118e263c1c48641014a07ac3d0879b014e0c744f48bcb0f2a1d7c32683650fb60f9c2a28b79093e16c4295867d0d6a0c3404582d30b8e164201fc3cd07960904174803f117a201c45788b5117e155405280a7063a27a45e586530c9a0d9402c81a316f2127c295867d0d6a1c3437486f709e2105420787431b5101660c28efe807f0f341e5824105d20aa40c28007007e031c02c806b03d615546a883e717ca32542da857705f61b1407786d1020a043409580a500de27a45e5865306ca2e940d180e30dd22de4278847f0812090a095c04d0a322092035c3cd0796245441480a5014e0c744f48bcb0ca619341b281a30a8a127c6bd870d0cfa03bc3758d43068a26241248d6480b3001c0728c9d03d61b141f3403b85d206141b483671c3205c414a829b00d600ec41c8cf90c820164641406b86ce0a6c14a836902e238645cf82e9030a20a464e89071bd6016605280750486126c2ce403b85520f7c1c98d5080331f1c02d8a6d03d6001c35d83e7018e00fc32881cf07960f344f080a70032086c18281eb000e0f9c1bf85550d8a223c44f85b517de03bc6a386d1161e000c3e4830105a6346c66586f1068900661ef8133003203e40ba80e306da1b0c71a4019814e29b40f580070d76)) (q (ReplayFast.packedGroup 6 0xcc4199832f0432237c3c283b913462ac438d442187162474417834b068a042c083810d06620cbc10c88df0fba0ee42c58a8913450b4e11388c1059a107443f81530716108c072833b04622dac169834b068a04141978d7311be19bc53a879685a713c421180ef07c20e2c48e882f05a6268c5c9871b051e19842f282df0d361bcc67387e885a7103c20a83e10716255448e883107720f044e588df1016029c19783a112520b2c3798347161e267421085e505a62bca211c3e1071624744188aeb09e613e44be86f109c210542078347068a24ec08282490846268c1e189cb169e3414032872508f60a02211cb930e360a3c3308f1a883b0b340768563044e23040a9838b083a13cc27c86f1081e0d1449d824900ca2894226441b974a179c27c42cd82a620c442d8993134225bc16683e1083621fc21e8989087e0e24211443d8422113c1fc441d906222dc211441b859a216c10180fd1c7a0fe413a8d0512ce05621f0c6fb0dea237c1dc89a2859b089c42d899302a620c41f482cd13121cdc1f088df116e0ed420d887f1c7a018452a823d0c72159a20dc48b12dd0f864d0885b087a3b4c20e42cd82a60fac4b789a1132620c416689a307720b2c46f86fb08410b361f0887f13421bd44b7815307d2216c4c98ba50ca619bc1bd88a111be39243f380ff05990f864d086f512de216c4c98ed31d3222820a9c153132508562ab80ed028a04fc5108c25162216c41f084410166042c00f848908361eb43af875b0e8616441d48ca482a720c4221821507da2d6443f896f169e07fc4c4855702a6216c076831b11420ca44ce86651af6268210ac44310620854405887f08e6110c1138e49028e20c410a880b10fe25bc49889890aae054c42d80ed03a2306c0a28cd50b62013c49d85771bf2291210ac3f102a625bc2218097013e11f419d84611142121443f821509171cdc39a89a1133a268c243c5631b2d12160c28197058a3332230c47d067603944b7844308c2082c4c489a10cde2e8223ec241048a08f445087ff08c22e7c4d0837911bd1186230887e82a7110c1138831040639d443f831502a611ce4508461870626820a9c20d0406090472480ff02a628ec40a8a2486330c641f8444387de2684221844f863611361c188a088870fbc4d0887f10620c6c5a788a106f227b446f443f8652108644b899c87cb07542d843e18aae2bfa1c6c4170e91089e11383e111be0ecc1c68ab9084209641aa8d8d02360f943b84421844e0f846fe88de87c30f844d0441f87f20fcc1de8b4e87c3107c1f08421087b0dec43f4421871a38f458143e186f610f21c6c42117460f841c6443d999a0cea1c6c22708422e8c1a989a1071a20c4562825d0ffe0cec6668101005e044c211c37b11bd044e1aa812917322d3c1f78213158a2e8c55c8367171e060403982a308ee12ac08982ce8843108419d822713420efc4d183b311be1bec1c5843d1902108a21ec2270766237c1bd89a0884720c411383bd169e108451c838d10fe3334518825904f609e403284ab0e6e18e2210c9a1044e0ecc46f841f848210761bc88a087c332341f2438d844e0e344d18ac90716048c1f0851f0866268478f851887c3089c4188ac914720834091816100c63982113c8fb044e26241f0896f000e216c20e8123083d107647d89a1132625bc003885b044e26244be84df083a148449d840f09e2158c755441d92de23ec4d0800710b60f8411389891cc601846ba838110fd0f864d188fb12de02160038084844f23ec2d283e1044e25ba1f0c9a311f60f84200c85b000e25ba1f0c40110fe03f41f0833a880326841ffc38111f50f8607e83e1047a0f9612287fe87c3046c7418e628583189c21382c087b73bf41c243b19a5a17b21cdc0670c6a09fa1c9c62d11fd04262ee85db02110e462a08af4806700cc24e8422871f047428a438d877e2b221c4c3f907e2083445b41b3841a0fe208ac349068a06cc08a4147828e0374676435b913e290445043138e0232aa186c5630e190c262af84f0860b014c0f4814285b303bc5e842c1821a292c6878e5f0a0d0a862bf8bbc851f1bdc785427d8f621f2a12accc110ed090e2bf8506844b0ed45ce42218d0e33ea0f3c80b052a248a0f2c6291c6d077e0768cfe8233046407b8158821f137c04c858515c627543da810f0856141204cc4df151e1404087809883af140c280811108d1073e5df8cf3175505fe38c871f05aa345202ccb9f02ea016209dc0491db104e629f8901111a04de1bc88ca825b06f409640c7841e39d407940b1895a243c34e407b973e3b22038c3ff08021412035c66112d9016e56287ec80b30f2c151836c807725cc003c007016200ec4738375135d00ee00380b11d9602c400389af0162001c1bf88a905d2392400cc10101f21fca003c019000e009c47283731109009e1c0837510d1001e00c8027110a077c07684950032009c463888501da077c4b080070076263c2ab83e7073605145108be50b6a042c00f8441095e3bca01dc019004e22143e388c701da077c41b892712c2001c01d8efb07ce0e6c0a28301020a042c083810d15f2260c2ca806b00b2339c3a289ef068a087456b899880b303b4028801f128213d428b83e08077006401388c7110a0e6c00c8027134e0414086805b1305009e3e3838106fe219401383c906d2) (ReplayFast.packedGroup 6 0xfc002800d001e04d43fb84b904fe31bc08683fb10721bd4105849500ee1cdc4198c9b177a161426f850500fe0f6c02540778972003c6378bbd0b0a1bd42bb84df021a141427d803f0ba601dc2ea85271066115421b8c9b00950d8625c8bbd0a5a15dc40c84b31066043426f800f000a00342af804b0fe61cd42ea84b706c21afc34286830e5a054c1c58d1e86c31984416404b906612e4086809d009a012c409881b0e1e1bd41b08aa907aa20c421586130f661ac431d87c287b712e45de852d0aee0014006800f0fee082c40c84b31066137c086850519a61cd441c883d0abe1bd41b08aa907aa18d441843d593d60cfc2fe86f286c3204c40d86890d1a0d8203fc03f07f612e40078005001a04d43fb827f18de2ef42bb820b103212cc419810d07be13ec409881b07aa069403f8cd30e6a20e441e86f5172616145408c9b0cd2195c1ed407f800a2b842048819007e024c026804708ba1344522807e87f720b401f8135001e001400687f704fe31bc24a854507f62b8441c84c7106613ec1ea8661099b384c1d844c78812131c266863710310be63a482f8899b103c41644c78972013402584cd1032352c2638830899b013402384d708b9131e3508612892b186c025804705020ca42634135892a1fec09a882c892b130441c4135807e011c024821102b2285c0728ad3103100fe0078005001a241c41084950aae04d401f84cd01ca2bac412851f10322b4441644cd801e00140068907026a13342048821092a155c0268047103600f402481590676074411888390b6a16c441684b7091215dc207841702562064575857908ba03ac201861b0bda19bc3cb44cd801e00340028821120e12542ab804d009213344378ae11d622092266c839001e003400284950096011c1c184f6892b003c0068005026a1fdc13f800f000a003443787f7026a3b4c328427f8406011c02480fd02b104d60078005001a241c04e809b012604d4378827f14362c5441c427f8136024c04e84b9026a0cbc598800f000a003413f87f30a2e209463789071042001c4078a2f02ca12e419980ef0de2301400386eb009a012428c8577099a14ec24a883884ff026c049809d097204d419983310de21bac0078c6f000a0034483827f15e21c741d5834109d627642b380ef1435159e04e809b0126050400f84f5143514fe0268049161109fe024851704fd04d60078005001a241c41081350a2e012441c8d4f04ff15dc0954135826a14a401f4135801e31bc29f81350972041c002800d120e07ac40781d91042012c023800d04fe09e414086350c6e20b4742815284ff011c0258a251006309440d803d05f60ca441985670ae209fc118882d0cca2b542f686c70912105c2014571902600f431a8153105a199434745678c5220b229fc4b9068e0d240078005001a241c6378821107207ac407804b008e003c002800d0a7e0de427b453f8aaa2fbc0ec881b03d200f416e87610f421ddc3a981e103d6204c1d78167172614dc33983848a2f00fc27d852489ef28943f644eb83d23bc226acaa1004a17aa01fc03f1ad220920efc1e90b6900fe049809d013600fc50d413b86f61fda01fc00f027631bc2758005001a241c0078005001a12e45de857f0fe6077c57580070af203a40778839007e2f5424ac4b91026206c01e86eb06620cbc38687490ea219cc17cc79f070900fe003880f09722bac0078005001a2ef42bf87f3107215e42c0857701d203bc26f810d1026206c01e87331066296401f8b070dd60cc43868c9b092900fe003880f001e001400687f30e6620cc41c80e901de12e404e809b0126204c40d803d07160be459883af05ba13541a4882d055200fa1cfc0030bd90be607784b91026206c01e839f0df60be457c44eb801e00140068907013a026c0498a1b099b155441c4217977a04342d3415b8216076409f413b801e00340028821120e011c024815b02c204ec0e8820301ca1fdc2ab804d00922bac5c185b082b7003c00680051042241c0268047009221bc10b815b01ca03f43fb8a050aae15dc57585111049085e04d8093042e03f409d44c7905a18a441944b99b96201a259c73718f912be1c483f3064e22da255c7290e5612ac597836689570044252c07306d1127627486f2889f019c0918e79089d1126057844889330ecc1b344958cae2752245c55309ed121610180670a3e058a23ec55508e719846bd44619cea053c51a43e58aae0f920bfccf102fe1b02227c51f168d11361fc83f3064222da221c3b31589110645b82251cad0c6621f8207101622dc18c443f87e60fe419688b6887b0ca46bc442389b6025c31b86e31b2a161a200c7331569054e0a989a087ff1d643f8415388020ffc43f81531d3623ea210c66f14e110060a9840111f50ffe0a983fe883b0e2c1a3441b8df2152438643e180560332169c701141d0b3634d87f10af6160c25f87bd0ab216d40f48752844f042c09f84c7035a26d20e9c10b03a604fa10cc3b91cb5054e4c9899f134225bc0a983e1083a21fc10c89b3065238844c48555174a106c33780e51c92228210cc41d10fe0b3411388c102a60b4c2aa89890416086427584e91aee19bc33088a1133a1cdc66e42198a9a157c1f0838b12aa247441782190de60d1c2ef85dd020e275420b80ef09e908662aa854d08420f841c5891d105e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c16246a59da601ea0d1c1a30c66067a263c4c71d22215a0b2c6371b2101ee03d885702ca23dc263c00712d5059635284c702ca263c44e880b07063272352c4c701ca25ac0b2898f131a22744c388110cde187c2ed88db070638ac2f6887b193a24dc11886371bfe2ecc11682570d49204644e8379131d203e1248bb2898f0cec764898d130e20443168937101e059424a8329131e227433783790706236c263887b13221ae40ba89c7172520460b28329101e26344c7889d130e19bc4b5894d104e0cec1188ec914e217cc2f680cf126e105c20a84030a9a2e4c2638990901f26344c7889d130e19bc7098aa0901708f412d83db1765183e12d860e82cb05944b5427d8912106413e84ca82cb05944c7889d00f6215c00388f706f20e0c46d887b1d9200b40ba8a2f0e71202637385ec82cb05944c7898b113a19a403d885712d61fee07687698ac635ea0b2c769131e26344c5889d0cd200440b289370c5e3b244b5833b01ca38ac4c3416580223b244c3898d131618a43fd887b10160f542ed821b131e263444e866900f6215c4a68915104e2a8411a82b106f229b436386c111b623dc2f584890d1a1a1c4b5833b13220394517800d166e059440489d490171fec43d889d131e0de453688db11ee37fc3188369053a05c4052480981b622f2403c0090022040c19d4803841a341a3ffc2cb07e2083432840f386520e2203dc0f3113a263c1bc838314da236c43d88f7077201ec71e40f3913a263c07983df0ff621ec5428e3d01fa3b241bc88db02ea367c59c819e8ff722741c1898e8a2f0f5428b47f1985612623edc39d0d420d523eac261163a1f4e35085a68fa301dc39441fb83f618d21c7c42f071d1f2e180839507cd1ef61ed812a8f5b28f41ee47ab9c622a041298107189d1ea6130803f06ae013c60747a78c620da23cdc61b0c3e12923cac3b306ce2ae40028d9d05ca06ea3c4c5a700c21a823c1c6a107ed1dee4e486ef059510061df84008ee3092461783448ed70adc15886c08c230fa41ac86188c0f1a3431184270c0e18423b0c3ef06d205c430c42e79676269a14fc3f305ce06f406580a4853b0a7414f475f864e2d0a3aec011052e0ba4691467f855219fa3acc61907dd1c962a28b92883f18c4052890907dd0016002841e895f0014257444f800a113a230c00508c11136002844c8e43001458b4441800a110218cc005063110fe002843e8227001408940c7800a031a0f3c00503cd07d600281f4871300141c44079800a01e2388c0051b1d1c160028eee8b7300142dc4703800a3992377c0051ce91676002859c805b001401646d5800a3072165c00505951b460028bae8d8b00145ba41bb800a06ea361c00516b1131e00284c68d7b001458f46bb800a28c235cc00510151ace0028aa484cf00141334317800a0c5a357c00514d51ab6002891e8d5700145274405800a101223fc00508fd1aa60028a3e8903001424046a7800a24b223ac00508e91a9600289248d43001451c4683800a28da339c00513c1194600289ca8c7300145514635800a254a319c00511e118c600288b6814b00140524625800a270230cc005169d01ae0358970833322b443381991185185e2c18c430b6104f6027813c8c2b001c41046138c6e136c6aa4611884e189c3468625020a32bc69345f58d560f04396403d8aaa19845b6803c884717d421141138bea044a1cdc5f50d71054e1cd81528c1f35940a9435b8bea0d6a23dc5f508f5052e0a581528c1b2aac0a9460b928e054a304cafd02a517f66f481528bf73b0c0a945c79d12054a139c5f504e516ee6ed81528b732d740a9426584ca054a2d3caef02a5167673381528b1f35f40a944bb8976054a2c3cb3302a515c648581528acf38ec0a9453f9bea054a29dca7702a5149e59681528a2f27fc0a944f78c2e054a275cd8b02a513463568152898f2d2c0a944b99626054a259cd5b02a5099e1338152894b2e1c0a944959652054a22acb7302a510d64fe815284bf097c0a9425b84b6054a217c42f02a510ce354815287f71a840a9426184c2054a1edc63302a50f5631a815286c318c40a9427f8bea2052134c5f50d5d08662fa8268826b18640a9412b8c26054a04ec61102a5026e30a81528127183c0a9407f8bea26ca03bc6a702a501362fa8434809717d435940498bea18e2023c5f5086500fe4e28152807b15544e14005800a20d2007c3b90e5100362a68696800b024c04e809b143600fc25c804d009200f44128005000e1fec28e85110aee165441e83990f7e20e2002c03d104a00fc049800f000a0124006880f008e1fdc105804b0e1e01dc1ae812b1ad220e42bb85bb12c60fca03bc4b9001e00140068a190a7e0b4a025c825001e0014024800d0fe616540954047801e00fc01e8825008e31bc04e809b01260124006818500962cc410c883d01da04ac03b838b094901de02680491bce27c441c4047808e012428e8a1480970dec41c403d9072003c0068005007a21bc00387fb007e011c02483810fee31a41028158807b137c27d803f0972003c002800d026a1fdc105827f18de04345de85050aee12541fd8839007a1fcc39a85d30baa149c22a843706c201fa01ec03f000a003400781350fee12e413f8c6f07f620e424a8bbd0416137c409881b007a161403b87371066012c58c882c8097) (ReplayFast.packedGroup 6 0x21c4df47ff810e3452201c08708051f7e0438c00875b021c1d641ef810e07ba3e1c08714fd1e4604387908eb7021c69b4753810e366a3a7c0871a2d139604384e4875f021c1d7474d810e34020f9c08703e51d0e0438c788e07021c60a46d1810e31da343c087141919d60438c5a8bc7021c33a45c1810e30e22ddc087192111c604384708b37021c3a14543810e1d32295c0870f8512ce04385c0895b021c3a944a9810e2be2048c0870121122e043875a88db021c5714465810e1d3a148c087052108e6043823888b7021c587443d810e27ba1f6cc4b09be31445c643d389b2116a162c6b906220b12094c2e90da20fbc1de86a100de0b1c14c867d08ee127c094439f87da0b12094c1830341042609480fd011e04241cf865301f20404437823f120223e43308a2311fa2ea454382cf05920644037819b0526150c2cd80a4873f042409480fd011e03e4080886f05d2232c4748847030a039447a88f9160622b4043832f09be2bac27a85e50de6085c1e9410981fa04a4423808f01f2040443780e511f2240447f843d05d2232c37d821b11d22034314846b11fe10f4314890105d2232c10d825b010e1bec474880d001a35dc7158f09082e23b41ea809b11ea042419b839e887b0ba446589010df623fc11f821b11d2288c47e8ba915be2fb429588f908da240c23285bb115a2e9421e4465843623a4406846488db23e417488cb0df623fc10d88e9101a183c232c46508d7176c5508d77066e009400144658c3e23e221ec087065e0e8c5c9855f074238c4583831305a60b7c62687df0fba1e1c77487c2825303f404780fd000e040407c884b05d221141ba8860811f2104003888c80e3023c21e8071011f0efc1dc8ac710ce0dec4554071811e04a404384df09f615546428dc906a60964082824900fe3a545478071162a13c42bb857901ca008c19d824504d61cbc1f7868504d20744301863b090216d42f180cf0912275221ec73306520fc20cac591010e1f7c3ee87b50f8610a4110408f811e231c094cac710ce0dec4558a2f155a09fc1c188891c9228945cd80df00522242047cc851b92023c1938619063604a40e1889b145e23641bc8982811f021c21e808f06a6092412c8dc9032a155464a8465132a25fc2ed828f0e062e8c30280171e0637b4024843708521ecc726800d1af613e424887c288cb11944bd847d1c3e3662232c555174611943fa82451c9a35ec3298b3b0676392c44f44659d0a393423e4195810e10f40478353049209646e489271306269c4cc87031746364c2ed8e8511d61a1c3028e4d1bda3094024843708521ecc24587c2811f186c311861f12f60d4c12c8dc90e062e8c19389951782031414182450fe902360ff80a4810f11b42358465011e02340438c8f12ba1ffc0ca44a789b2084c03d4455847a09645628dd70d4218640328278832b25744a8882512a225744a284a9094e065440a892e832b06544a289611026135a0cac811125e0654256845509660c5a413c42f0a361162256c95d1052209c4ac846d010e023c046846508d612b4647482992c2204c4a2481192ba2514236846b08ca023c04680871022323a413c7310329209625689588fff187c3ff44ad92c212b425386610c521afa0cac19512c909c6371827102551ffe2ed87fe9037091407f833a9033135c37248118952129c40a475f84b6026a0bfcc9302fd08560f0821487a71bec1e94043808636da03cc09500f11cfe31b8810871f147c1c74739841a1d7a2fac7330be9031e04b80c68b4b169439c473d8b4a1cf2291c5a50a4514a62d285288a4b1694292456f8b4a15ba2ebc5a50e7d16862d285a08b3f16942cf407b8bae01ea2e8c5d100f517562ea807a8ba7174c03d45cf8b9e01ea2ecc5d900f5083e107807a8427084c03d41f983f201ea0fec1fd00f507fe0ff807a8ad715ac03d4211842201ea2dec5bd00f517362e6807a8a3b147403d451b8a3601ea290c52100f517162e2807a8b97172c03d44dd89ba01ea2e4c5c900f5136626c807a89af135c03d45b78b6e01ea2cbc59700f516662cc807a8b27164c03d45958b2a01ea269c4d300f515b62b6807a8e631cc403d4205840a01ea104c20900f51cde39b807a8b87170c03d47358e6a01ea105c20b00f5026e217809a902b18b473648138aaa325a408c32916411ffe25484ad0c01052e1d1814a8d4f1c5c2d846a585761a9a263c44d03ee1ae435583b507e10f5e191830f8e661ffa0a6c31d061e0292096c6ef04ba053451a403f8f1200fa08bc26104ba0c6c06e834f02060fbc725802f025a0b1c0898d3480f7263c03d88db022e0dec43d407b898e23dc03d811710f60c6c4c782411c9203944b58225130e158c20f809507ae0fe41f783b90e721c44567893687af131c47b807b06360904112841f012a263c08b887b12d6158c72480c5017e291416782c70ca60a6c5c98991145e0ee406f83f103021b5c23b867c835310bc694411780f606140d488db05d2045c03d41a9931e1bec352885700f6131c47b81850636245441382411c92039464e896b0436261c16283ef07162044142822d144a09ec027861b028a050400681a9020a290c45e832f020e0d8c1eb841709f21c2c6bb481180f6131c47b831b048239240c28c9d058a0fbc163822f00de092412c8651117a38c44c842c58d72)) (q (ReplayFast.packedGroup 6 0x108e0638863000e240c23e89a90652108c34286e31742135a23ec0c710c6001c481842108fa221c105802d07f2239c18d846b86f222a21cfc0c710c6001c481892b1076186c31b83d5135219842108aa1110e08c4016833b11ce039400c86fb06f2086c235412f935e031c43188c90612103c4a189ad000e240c2108887094e0e7c454837911ce1eb43a882311b620ce455083d5025d1eb630c832702e21e9a097c175173e367c1b680e3076e193c25c812e8ea3031c431800712060cec07280191af6155410583ef1afe0de4473841f0323019426c80cd04f20644116836c873f031c43180071206103c4a18421110e105c20a883b04820c6c72480e500320e7c0068d7b05d20fbc27488e707161bec19783470de6041c20144a79206194c33786611152288c4d482410592392431b8bb3003209fc12d4421818e218c003890301da158c1bd8d7b11ce19bc33088a9144626a41208225083e18dc6ff4309818e218c2108309094e221a184c0c710c6001c481883b135a26bc1fa875101ca03bc074833b1c9208c4454866f0be21bb418484028ea313e451585450aaa082c35b89a90e6e334235bc6290cc235da210c0c710c6129c44384211359129e07688d309f110860638863000e240c4d784a701ca0cec7248231084222a2253c62d1c5613e433786610aaa22a44d4820b08c71cdc66e4153884e176c2078c65167a37743008621151a11140da82df15261adc05840c79182250c03389770ea21eb40a9888711a6031a0a9c0fd094d031e460894300ce054c20487510f5a118c4d480c712ee266c20b8415125620ec46680e51d9e235457584f3043617744c287c30975233646089430ea2031c46689ae88c718dc26b84628f5b23044a18751018e25dc4cd8153082e10543d688870aae26bc14788d5099a19bc72488a891ab24ac41d80e51d9e1a5c279821b09c620923a8c8c1128625dc290851f130a1d443d688870aae2bac07289af12ee1eb44438557119b266c266866f0cc222a411589a88f5b25dc4cd80fd11b626bc5d28e1310111d4646089430a3e148403389ad1336186c314861f135208ac2ce88df0ea2221c07e81f5135e05645e688cd03ea03f419d8329033e06741f78db1094207243d6856e8ea308ac4548383135d054e460894312ee1d4406388d5135d031e033861b133626b430f86291352237c0a9825b1d9e358c0b180c70149054e4d6899b0c5226a430f861b00ce054c1408db1062e03dc6b148df84be294a46ac5210a3e155457089848b3b09846eb859c8ea323543a8888701fa266c70985f28ea323544cd8977125620ec2f587511aed235646d88d5110d236e4cd8ed3115219bc4d748d5933625dc46a84f109f203947098b6a916f19c432e88b691ab25dc469c563135d230646089ae919f18b420785eb1c561d462f98cbb0dda177c01080eb09e21d442a785610965233676b8902918326b44bb899b0c5a103c46088a90cde38ac70f85f2918325dc7698e49110e03942b184f8917b13c427c84e109c603c45b588b7846620923edc0f702361f6a07dc0fb01ea1fca313c627084e180245ac2090149023628d808c915f15142ea480f8c620d9a253c20502c5023626b8595094e17d4046807a8847187c2ed8603154208c4407432b8656108a2dec6a107e1051e1fc833b1a52051c2de8518902b029c40a48ab86f2235a390c235082617ba0d1c1a311321c8446b88ab109e23ca455c1a3113200b443b88a1870625d244ec3f107e6242430c4895877221d243fc3c30ca2186410983f890f71a84109800490eb0fc41f981ff0c311c860d1889906f225d236ac43300ee0f62263c24104c20f6c18f827a85df0c7c55342bd83fe084c355865107e1068e0d188d712ea0af426342c5859e0b2405f81be857b25d40d188d7057a0dec43b82410f8a0c6c68282c907f206fe0df82ee857b25d40d188d7057a0dec43b42bd857a21d447986b30daa07dc35542bd90ea23cc0d188d712ee0dec43b8721117238c412482410676330411782c5057a0fe243ac1a306ea235a42bc477090619f2263c37511e5068e0d1897710ae23cc4ba84c7064621d443b887b093615745c9487b90ae23cc26383230ca621ce12087c5089a0b3c05f8630898f215c4798975098e01ac439887690eb215c26388f290e7068c4bb89751726157442b88f30f8a215c47983b70d56126a42bc87312e9068e0d1872b077223cc43a885710ed21d60d1872b12ea0ee41c088f2834725d40d188f310e70e0441a8876834725d40d187c490b707fc10980a48347068c517897707163c7a0d1c1c70a82392455b80df0346060242bc857106b216c174883490b7235c1ba897490af2264427c37f12e920f631b86dc8f0719bc55045cb89ba172c3c142ef85de029240cc637103120e62ca872a8efb0c5c37144b5863609047248a4504f600a41768a3a893711341f882130c61068e1748cc1034620e43be8821048e12d403a8171107a213c16782c709360a5453980c50149213e3418b9d037520f648b891b16fe1a0c163483985d2067c0d281751d2520d66608e48834705e40d1483388321ec63d8846c9063339402b482f8d0a024a166c0af03e5021e04382cc842b021c10a410f810e043a416c087186520a60438c12904b021c4ea44cf810e133a40ac0871a85204e0438d3c9023) (ReplayFast.packedGroup 6 0x4ee2308355023e1d6207dc461007e04ec28e87350e6e14842e482b907de0e2c35083b300c22d0c13c828304b20d3c30d815901ca00bc12982bb01f6099c49989710c0e25da07dc0fb01ea1bd45d5801684cf27cc13388871a4e220215dc97f130a2ffc46c426793e63a9209dc2bb02760c9c1cf85228277099c23083291c461a841d9806104f20a0c12c834f0db205645a1802f0fb638f409d88ea85770aec19481648577099c15cc32707d2257a133c46107de0efc2d24253934e26bc4a08607130504ee09d8a18807f09842dc803f0f1209e201fc5b9007e098413380970b4e1f6c11e8245157a0efc24086b10ae1090e30284ba83fb083c0fe80a48223083c087c4d900f502be23b84d30baa07342d14083805620fc43b8bbd0b0a001c44286f510fa3c243fe8001021e21943378b930106039427780ef01d20cec20182310be1020e43586f5021a04fc05781d101062202087c86b021a2a044348e490636039424d80af177102b62908b5a80572214015886b015704cc246402b8dea00041088083110200ac1d1837906262ffc432868910ee326c0558e4880570004108808311021bd427d833d10d221dc64d80ad07160fbc17d802b01ca2bac385887d0c52308c360868d015500ae1f78877067608c41b4836710fa2f3415d86291c6e103c0ac802b00c621c2056c0010422020c44086f510d221dc64d83df0ffa21b427d833d0f7e1c6c5d585890b0a1a245af84b3014e1e941c282a9015618c401583ee81571ff443680e501fe03dc51587f7043621f45698417021d00ae19d87a706ce2f34172815908d600ac312408387be1cdc66e808306f22192041c86b087e21a202ac4d70db500062bf8083177a00041d180ad0716347402a88e5110a21845cf8cc71c79020e056800107460e641c5870f12ea020c429810d00aa090a041c87711ae23cc0d18e470b4a0da40b8863480ab15fc6e98001022213ec75486f5015a0e1c1d483a30732020c0f180ab09fe15642a4825309fa1bcc02a864308561ed42364253869217fc21587b30f721d9c295878d0c8e18f41c28c53057102b6129844e810715fc08883a9075611a405685f70bfe020a129c57f0002044475184fb1d520ea41d584df0aae347412984f103c616b402a84890ffe1bca1c3c3870afe122c2ab8d1d15c210e42d6448b870e113e0008399071615fc38788f312ea068c2d28e2303a2279a1c3c48f070e221443e844f10ed0e1e2478001070e122c3898437071615fc711832904061ae45a0849310a60434700849489272ef42aa8860891f00041cc890111e623e42aa840f15c1122e00083a307320e2c2bf8cdf1ba61ba448088e5110a0da40b886351c8e2eec43043878e1e169400083a3070e238438785a5070e00041cc88fd071622721c3cebd0afe34840e8800107460e641c5838707e6232a1c3c00107320e2c1c3889d12010e1e2aa81a286830c54377425383c6137c2788b8503ad078e24985b082231bc41a085028107020c1a440ad8afe1bb402a85008107351441140558dce17e466f40019a1615fc27d8b7d1d5226d4531871f1512044437486ff0dfa1a141a2850104920b7c21285ff025612fc30d85ad0106122c04881d70ffe1d543c5848f089601540008252810715fc53186ff16fa13ec754871f0dfa26d40888a89068a0b7c37485010bfe12fc2d685b304921a14212812b0c362dec6d780831ab2078c0f6844b091e12cc3d28386815702ac05685b2892702dc2d64083810615fc27d8ea914c61c7c27f86e90dfe1bf428084bf085616b43d987b50a561fac24986c70d35218e39b821107ed13fe2bf8b04896b32dc5df42a786520a9c39b83f0889f1bd41ef8ba50aaa36cc3378a2316810a9e39b887a822f3924072887d110a21dc2278149022e037415341499c92090440382591486052408f84fe822f392412087f701fe045a153c3570b0e32141aa8249110e21ec5df8bb8822f0c6c014802f1c9609e4163825d022e193452b82a6889f15546bd8aeb159e12d443c8871089e20fa25ac4b5107719bc43e44b590fa194c3308881107621c431b84b49077155456744b590ca001c4358881064604cc43882411c92201c7258dff096a0b24167807d08f2107c15347f3871618c43df871b068a029c31e82df17e10af615e86b2859b04fc1668140815f1ff4436810d044e04fc0a080af03e633c41d4871a8ea31bd43df871b068e1a240da854317ad0e866bd855f0a9a0e8c58383a10f7e0c4c62686890b97150c3f044a7958e219a23ec2611bf911ae3d3817b0149108e190806d059d108622d8d490951031e26b82050a42176200cc0c710c600640038976803304bc0638903084225dc35d8b37135e266c47386fb08460cec00c80f916062b1412c839f07d20fac13c80bd15f62e9439b812908d5108e481812f08422cdc47389af048211aa210c903135e360409783b30b4e031c55c844306a6097452b8d8d01c236c43f98113005e0cea1cfc6a116461af2184c7370b9504be4bb899b0612103c09789af1286108c23e89a9073e031c43180071206129c2108886894f0ca41fc84950d71108e0638863000e240c07280ed1c92221c454802d06f2239a1cfc309081e250c09789af018e218c00389ad073e129c5508e1f0845129e48186530cde198425388a91446221c439837b11cd))) (q (q (ReplayFast.packedGroup 6 0x3bcc41281e103d20e143a9824b1c61051e45481471146083e330889e828f03ec447846d0266023c32986b50652178c0a383db0949051e452805b111204cc04783290f361ccc10786371126244402382c108a6389c44d8231028d083e2ed88a500b62224099808f06521e043da86dd0dca1a1425b86030c020934107840f08a6112c00e8236841f016c44488930852135c10b8aea82931c6438d83ab0b15048e32d889e81f7157c62a405b8246224c02d88a501f618b450f40fb8292048c449805b0462226407d82a7143e228c453840f1c6d05260918893113203ec0a488a9077e0d4c64288a7053e227c399803d114505260a4810500b622643cb81271d4d052607d812306ae083c44d803502920982107c8a50246224c76a82608247048c1aa88990656226c26f88a50246083c07d833d020a169c4538071140222a2195c3bb024703ec091832b0451048e07d83bf11520ecc4458701114a1a841c5805b086a2eac45184db143e0d441b780650c6e2c742ed803308ba0924091420f8736083a21ac22901f50cae07d83bf11520ecc44587010d420e2c5d5832b1145083e10783bb80b62e8c3cb439b877603ea107c39b01f6083c1ddc3bb077a216c22788a30e6e10d2227c0fb077e22a41d9888b08031c041c58bab0451083e44d884101f60f4c4518401041e22a2200c89901f61cd445383f30982082c43243d38e6e0fcc1e983f0841f229c44d8841113203ec260886504160fbc17d889f1b7a169a031c4df0a42025c031820f13be058a02dc05b080203ec1d9888b0d42081c432837b114d100607d8401000a03ec02d83bf1132169445385550676039444f80fb077a22643828acf1125100607d805b08020ecc44588a51132113c39b88a711460cec072889f06f6219408086b70fda1154488444f800a03ea21ac63507f1100607d805b0766222c453833b01f20dec432405b80b60fa66e1833a853f0a7c1f843d383fe18d21cdc03501f5016e19d839b10ca040402d439b914e0cec072889907a6226c26f839a87a703ec453818506a62e643f8839f86f6222a1cdc9f111310e1e04a806886a3186c35082291bfe187c50f422984c20f5411442bb8e6e2062137c0b90f21097625a85a684770924545826083df176c3468d2f0bd610e435f41c38c02181416f825081f703ec44c415187aa1d7a07dc88d011e05443cb8085140e03ec4544151911a0cec08488a70702219207dc3c9027103262bd86ff02a22bc40f1861703dd013605386a08077032412088a506a203ec12e804d10b600ec11d81c2819303ec12c82bb10be26ac0648981073e0e6c47140c9935625cc19d84c10c7d013607d825906a2032415d8387135601341cd8dc111c501364c0804d049209b413789971bba24fc2928038870f26ac1cf88e301f609641cd8241070d0e7e1a8839f01f6097401d80c905760ecc3628ba307de3a0405f811287370dec31f833a870f08ec45243718e6e216c1fb436f8d420fac03cc4db00f10d661f783f10b4a216a0e1c3ef0766238a0a4c0470a52145207dc35101f609044528dfd069103ee01d82bb04f203ec19d8beb0052040c5728c0c81f70d4401d82bb001209e44d5827b08aa37f403488e3018a02f407d8379114903ee00881491a0a0b3c36b812880770aec42f803b01920dc44d6861913560c6c4528329190a0ef40e581c301f60dbc1ac437193560ca44d282fb1b7a265a1acc37911c50d4615d803b10bd032615d885f019200ee01d88fe869f09841ea85a704530ef435086191491032615d82290192229423e834991c608ee1bc89aa81931f4c35a831b04c2025c519835706a60efc1a48ae51162299c11d8775018a02f406486b1026a143428582cf16c219f42d2849f0ba10d261308c0d1c9108a64d283db04c2375c18b827b1d022b9413b83db0faa08a2184c31f02c90aee1a482778f8e23fa107c0a51cba083c1e98161084a3cea133cc51188a14ac6a94123884a181208fc11f0246290c01a826712023a7c724833b111a04e475f8383159a21aa133c1231486099c1b9837506e2229c3208e4884cf048c099848d0032297c4bc88e4823f00d447a811f06fe260a08fc11f006a23d413388d907921eda133c37306e221e4769889a845310c421a411f806a23d4055898481f70e6c39740af80ba371201ac267006900fe2ab8555110900d6057803f1ae200d201fc23d01f500d60578349006a00fc07d82290fea08c474284530e7e1f8a057c0fb04ba09ac377811f05760ce407d4035806a02bc11487db104108a612280fa815f03ec1148a5b0c320ef41ac4035806a18dc4b8896d01f608c401f8d9912e900d607d826f04ee0d2401f8933069e02bc01a803100920aec200812312ee25a476a821110c6058c3508309168502be07d834904de09dc01f882104762af40248969080225dc76a821110c61cdc35086bb09ba02bc39c434f869200fc08d8ae506a232144b4838b076625dc46b8ed50e020a9c5d58970869303ec3ed8e80857728d4377815885731a841f740af81021284057412d80ce14840b040fb81f600141a0812c85070c9c1f7411f869e0fba07dc0fb05060974377811f04ce058208fc28304ba1bbc08f834f0eb10a0e308827904cf0184350895e84a71cdc4d2413b870626aa07dc0fb02761a841f4806104f209641a78e8b0739) (ReplayFast.packedGroup 6 0xccc25441c38c5a0d042ed80910c0210e4021840d081e0ff465881c304461e1c3c6833f096603640ed81ed08c9036606c85b4867f176c1a142238c5a176c658834107fa103c20680430122180421c81c30c06104c11186f3067e14ac1a1c65d0c920ab455041c38f5e070c29586f70dfa15a42da85ad03b61f7c644433f8a6614bc2d642238446339c12841c38a6a14c42d640b18af63432048cbcf0c5a176c658809108de070c0ed81ed016215ec37f86e083870d045e781c3071a0f9a0e1c62d067e11bc2ed8cb106861e1c1a880b10e2e1c4c1cc85b10b6614bc21c86f317b6088c0e143518c5a176c2be83330b6216cc298852f08721bcc1118bda86871fac381869c867f378426280d98a5a16ca048cbcf0c5a0d041fe840d06fe103c2ed8cb1071a024429585430fd206e43ec869d07ce15a41a840918682103c021862d081a0dfc1c684130bb632c432e8693154208cc15a80d90f0a1f740dc83e7066612a42c88090866706dc1cb85b30872070a0dcc1db03da12a206cc69307fa32c43d787450ad237840dc83e303b61f7c23287e50f0e164406c85ac837316c41f381b7095a322206cc4390386339c39d80d9037102462628d590175010e1bf862d179e176c658834107fa103c20684270c021f046ee82df072a1974550823308260e340218581067e1ebc3a2856909ce37840dc833301210cfe16f8785095209446f081ed0ad20f9c3eb833f07121d22021c4271ca2141c2738745008626dc1a18cf509510e56295854309661fa43ec87df0d3a15a43538dd8871b0acc1588aa08713139c0dc4091884e180416f8cb10386010c3c584e701220d6e28281b51ca10d466f088128683176c31687630bdd0cae2a384f086330b8477a430f8ce21974316840f192a22f2180c4e10a9e13c217cc1f9116904563b6811485970c1c54d42c18d1a10a43dc87b5058229e436080b9097a12b41d5874e858319643358bb51a1a11b215dc6650d7d09d601d88c484df1c040a5424b984a209202cc059113108861c48341095d083e12f8b2080b30164453417b83b20eac0bd41f58aba2bfa0e3c541038e167a0f2c6b5144620f20ebc6230d1d06e63228cd68133137c3148a9d082a105c0dc87cb072a0c0436086c705be16a41a28331013106e65fa81d683630884412417b821606c42c181b882af1064011801f0289048e1dc8760818f1afc16b879080a318b40008bf1075215ec38d846d05be1a643da8b65068a10b419887490eb60144223408f8d3e11c43f7408d8bd632ec2ed869e80b70ccc4284059811a016c4468381011e223400380e510ca0cec2468797047a091445480c7027201640ba8a3d18222e7c23c889b079638cc57081f50ade02b448840c781ca15142aa820506ea2cac445405b811a0394452889f00b6198431484cd09de384c0f2405b913e0f7c04680e5114a016c44488a31446031c432833b04621e5c091831907f2222c35c832f0df612542ed835b09da1bca091c0cf10ca0f7c04680e5114a016c444888f10021cdc399855511521bd4000889b1a36224c31b8485108203bc5c9866d0cb6048c0ab888b1c62052c169824d0af620920abc6f50fe62e7a091c05b1112223c400832f06620be2063c3df1446228c04680e500b622240768841018e22a41cf838906761cdc3cb8001147a226c08e839d01c618c420f817b1c460d9c24a85a104fe11ec5b481570501031e04680ed10820f7c511830f114502360468ba1011a1da4107826f11521bd41ef88a5018e228c046805b1112223c40088650246210414f8b93070a157c2a6879f0f42150c44f85dd0d6e092c24e4123811a083c13788a90246229406388a31c7a03f450f80ad12221ada08cc61904ea046214fc32f074109be39a889510ea222c328837b1a0a2192121c6c104de1afa107c08d111a0e040478865040a22940848c7b015a38b444940c7818e22a410780851119083e06388a9011a048c39b8e1c8247082c43285631725031e02d88890246226c26f80c7041e216c10885f5108215dc5dd420f818e0ca439883f8818f048c44d8731011a023c6bd85450ac628ac43280c71221048e398808d0b2a048c047851d1af615142b185d3040a2192091c5950bea216c165408d841e048c0464147866632fa046c08d028e016c444800d111e03ec2f1848d111a2004236824b0ede228c42086531446090c15d873f00022c5412484e30229090e0468147091a22344208a231146244471382178e6e08441fc408d811a155445488a3028e21044478801001a03ec7138b1515d611b42f18409081e105c2f385e509c6226c3da88930e9210a4121805b11120924126807709ed0236046870716210236400888f00b62224454800d01f611b42f1824b0a861f844518731028e2104046888b042e22341c08865053e0414160867301fa3a0a160c73110721f4444d85db1dd50a7e454805b11120d1c1c5839710721634547889a84971bc41988333071a13d210bc211059502360a388410ca6085c02d8889065e228c39884d70b1e176c1ba888d011a1bcc26f889a842f229444989110c5a2b5427c82310ac638f4432414782460034099808f000e194c10788a31446051c39b82bb122213e42b1886504160fe20a3c0fb111e083c2f1805b1112051c37a84710f4614ac00388011c4e2c542aa841709c6)) (q (ReplayFast.packedGroup 6 0x18c4109843e89572184003897485032134003893284330864140439f802a0e7a24ec61f0c52122c01640eb89c603ac279449b8f2e0cea249c31b07f1123e45688b9000e210a19fc33f12d9035e20b80d681df105c0778ad4873f004c005861510950cfe19f88f882130dec084886a80b30e7c02c434386860162057c0af00b10c26184805885df0bbc02c442388460162246c83500b1122e2638058858b0b1402c44859a26016223fc75d00b105360a6805887af0f5c02c44778d4a0162237c52700b111062208058889b113402c42a9855212aa112c22500b111b61548d6683cf079c02c4139855204e2235ce0b00b10c0e1548302845708ac02c44679bee0162174c2e900b11196724805888c7392c02c44619736016222ec2a91b3d115e1548a3c88a72ea402c444f9b8e0162225c7c500b111261548cf688731acc02c443599ba0162213c9b100b110665c4805888271aac02c4407972e01621f3c2a9165d0f8e54180588777291402c43a1949a0162199ca2500b101be037805880db01b402c42bf857e0162149c29300b10c96192805886230c4402c40818552020214dc29b00b10a6614c805886430aa4340407580ea016214bc29700b10c6e18d805885470aa4151431f93ba0162164c2c900b10b3e1678058863b273c02c42e78cf20162134c67b00b108fe11f8058848f091c02c4241863a0162089c31f00b103ee120805880e70c8402c405d80ba387c713405d8aaa2e2c713402d924200b4440805d00e6044c42e89a704d20b9c47e847d118625c407685631af6074c4f980fb001a2c44160899513520a3c6244269805a22044d3811310ba15740f0899512e203b41348e2685cf044c1dd417d9496109430541138226269a039c9a700e62174089c05d02fa01641208d1302260cec42b80f70eba005a0bec02d07062202089c05d0482344c19d80f7002e0a5c3ae87e706da0c740be4073874201744ca89a7026600b4440892106660cec08980e5118625c42b18aeb12fe13cc27c86f1082e0b9c1b38369153209fc5018073020611ec69c4333805a2204120838300b1044e1d9833b07d2040c52b8def157200bc0898d8c85e31f9c02c42e78716205431842c78bb6189a02ec05d11c109a620b8ef283230bdc134412981da2baa02ec02d11020dec4d3402d80ba21741d082c7135225c44d386f50322169401686c31a0a23840948683037e0b9c02c8ba504822ec20c8c2c71352269c37a820b0252201402c8b3b0e1a15140c8833b16563c0a0c8c9a7041604a44028059167626944b887ad07de18c44ca80e51e020ce47168191127904a616383df1352017442e88e105ce01645118e4904820fbc78080f902020e2c6bf812907ba230c5c081c9039a0cbc5838e31066625fc1248df900d22892173c379134d0b1e02e885d12e2001c47e82c70582269c09188e10df60bc43288ba50ca60b9c02c824119910bc6163805d10ba25c400388fd024623844d383ef06f2288a163c9a703a20f8c47e86b90416081c18a89711a9e15dc35182c711c20bc437d8ba506f2194c40e805887430e8447e43e380ba0eee42e83a1800e25c202ec0fd134e0e8447e820300ba3b4c71e80591e0604647238d5f07c6170c59583ba87c716941dc83bb86f2238202ec995077608140b1806100ba0574769833b1ace038478143bb92e226941dd816300ce390c49e840f1da601644d385550cde34fa1ddc20311fa0e86769805906fe269a14ac29500b10e7e07b8e48873709e413d806700910b1e39787270ca2175a0f1c2c700b1061e08f88ac81a713842bd86ff08ce1c6434885370c2e0a7c612832b1ade078c2d884650f3a1dcc011818701a61d2462c816687331bf46504397979a04c404a87a682c3058406e8162872b08441c4c46300b10d6e356818085831cd41ad40b18bb61a3469789b9016210a416087b90f6a1e6441686bf0d821324185435b90fe21d21a8c48d108d0d2e20a8b3f1e1105f60be829d01490b5e36382d70d7d0a1e34a82870c910d160868d471d2d01ee29e807a868737dc19d8df70fce0b3c01788b0868300540058013080d0cfe003885886671dc413d421994b60862191c47508fe15ba17ec6690d8102de05b8448857b156464c42b5801a172c626429f95e2078c25442238d5e0162074c0ef01d2100a10fc0e90abe100a0f6c6610ae907ae191805883b7087c11b408d811a1b020e1c3cb06cd06e60f18af114c104be26b8361104d045e22b8068805700ac44140d78bb6103c20a87c2805721f4442802b10ce045c06b402b8df61984436802b107e0de402c8e4910ee03945d2829f110e1cd415e402b90ee1bec330835d174a00ac72480d786f20162015c0e501ee03fc3fb823d005621c420786b68057084419e8067025a035c04a812112ce21e439a802b025d035e30c83f904f20fbc39a8aec8123176c04885db0c5a17bc213862d151a3774213862d0bb6180416f82330086035c33285ea81af109c2ed862d196218042f58445186e19c4272835b099d02ee32e86710a550246316872080870df431683410086024417e85db06320f9c0f5808b08260ff4658837f10c2047c463824f06960d1406b8ce7186102461a0840d081e0ff42ed862d1962024430084390876070c3c281b90b6a03641bf85690fb2150c32e8aa104660e3415a83e70176) (ReplayFast.packedGroup 6 0x22e2144c289051a2092102c235116d079e47c808512d903d628e8597155d03062078415082e19d2057c5dd0cba17b200bc01702ea03d4102846d033a067c05e80af0b860582057c01702ea03d4102819d08da03046af4017861e21bc05780fd1042081471e802b0462005c3fa8be7015a1f8a057c0fd061e21bc23a84811c7a02bc1ca82250882079c23b867d06b201bc18e430f86fe03f424d42e9862a0fba15fc0470a310146262805083cf079c0ce806f057e18c41b542e5861e233a160c0e501fa2b44001403f81ca03f401f8aea8553093425842a78d0a17f2139c2050005082e217882e831f0b94052406180c205847024173863206dc12141699ac210f206fc43d028102e60f48d61028902861748002810f147c06f40838416000e001887680ff0bd413c402b8e6e12bc1e9400f8bda17ac11a82330e81000e00786b500060284435802b0106003c35a800301422214436835d055221f437a8c9b0cc2225c38683850a9a1e843e6854319761a24611840f0d7e02e42654003910e020c043886b000e20fc0b488690006121407d846f00fd05a6043817310d502be39a82110871021e041808710d202bc39a800308721cd4268885a815f221400786fb031e2e92043c083110a003c1548aad052a021c2aa84c6810f0ee439a885b0e56021c4fc4083910a0de44348169000e21ac1398083054e221a041c88506f221a40b4800710d60aa40018083015d0aa600788830c5221f2041c8830106221400786691726153437a8c9b04e621b43fe82a905620c1c43e85c11ae61b443a842a99106020c43c8885001e19a45c9827300061b1c25b887d022e052c43886b70a3610bc1ea8b52854f0ee439a82a884e7221400786690aaa2e946bd80e51106003c19d823110fa18a44044169910a20fc0b4888706fe21ac4428883001e0de4434866907720aa443e87350c5238a20b4c8851106003c1bc88690cd21ad43fe80a10dea21ac64d8ba50e1a08442a6887d0c52045c43881690be617b420b8403019e02b400788830d6a0284435800301fe1fdc25f88670106054443c41699106003c43e86290422000c118876b06761a1407b847d07aa04b425c839682970394277833b046238da08bc62915b6387c71540df87aa019c0a8838f0d5102be23e8866810f1664209400f801e21ac0428887001e21ac003883f110a000c44083db0c1e0dfc08980af01f601fe3fb80f70675003e001888107b62214194807f110e01dc39984a5001e1b8c32988690fa21bec3288ba509b901fe4408329010e20fc03f8216815703fc73b407f800601fc43388850dea22041ed8ba501be052c434408780fe219c44286f5000621b43fe80ab174a037c4348e3106260b4c16f863d010d037e32988810652000c1ed888510fa19bc07d83a1092a0b3c05e841e8157220403f8867110a0ca400183db022e037c0558868822f1bd434284330e360e2c1b840df8e6e1b8c26e863107a502ae44280030dea22041ed814a80ff2204194800307b609843ea887104f60a9c1188883110a155468d887c8007000c44240718af2318a031c1131031009e03180a48007037c44180030aaa09ca001c07110d60dfc441800310f2009c43380df09be21b43fe887d0c3e176c5508e2509aa1c243798147153d009e038886b000e20fc1bf80270156045c443400381be000c438862110f9000e038886b000e20fc28e84fb01be220c43687fd023e219c1ba886906fe05a41608c7b04562da403f84850bb62a8426a87f7028e086c00142c18aee1654671888682d3147437586f5110e16543518b6903fa121409687f7020a107423040df80e221ac003883f06fe009c32980de822f0f241b48a0708c2121459a835a81bf31ec07d833b0cc2121407b88810fee044c17840c9870a1e9425940718192221403886f5110621b43fe80df10ce2e4c08b887d0c3e176c55085eb028e1354274800306621bca08bc885110601c4064837910d221f408b8aa10c420e2c1da83b7046221c46da87111101045e064888500e21bd4441861f174a0f4c440868d0ed6366206fc0df10d20ecc064888500e21bd46fe887d04922e941e98bbf1101037e44180c9110a01c437a87fd10fa187c2ed83370c4217ac3868f09082e13a42a686f30cea0d7c68c40c9910a03240c78880819321f40648653110a19bc32d866d08ca2214038886d01ca003423885430f461ddc07d80e5001a07ac37a82c9059e0a140178103019e037406f8117058a02fc4ab83d306d2219c2aa861710d20cbc0b48ca8822f00340f586f507be0e241f785550c2e2c541c5838502d21bc41b140c98ca6221403886f511060f7c43687fd026621f430f85db0cde196c336848503d6119407b87f7043608fc17882c910d20a4c37783890aaa017419b8417019101c6442888700e220fc1eb81170cd20b0208bc071107e221c08b82c18ef6220208bc883110e0b0444285550c46045a1ebc071107e220c44382c1110a15541eb802d0c46131e0c781179c4a21f2038c883110e0b0444280711106221c16088850aaa045c41d827390fa187c7124117910a221c160833d0266155418d80fb08ca201c0728aeb1af621e432982c9059e118c13f87f704f209ec06e8273017a045c28a402b805621a2227c1eb07e21b5c22740c98192209225fc3b30acd12d619487a8895f)))) (q (q (q (ReplayFast.packedGroup 6 0x7c448080f7198e03fc47580fd02ca00b410780818a3a0844033812d02a2048430c839b04ae029426c8739010200cc25085090ba105960f8890106520592107c97512820394369899883e303dc0d7ccc702bd059607b8cc712ea03f40728927106e05944a0899905ca103c316854f15aa13d427182051c59053e0a7820112ad057e1be815981fa0cea038c9750c3e019c49388370462331c07d8aa1148202bc06780f70ce2105c0388825055e0cc41544071835e05640af81d10a3e01c44c141af820a04744c18579151d059e1f380188017002c33f406d80da127c24b83e1059d034610786ee80f712241b54013847a3b9a005c00b002a004c011c0851201004e21a8012802b002c32987248027002c329854517260bd4329854509c9002e03d812309ce008c26b81230016004c3718015065a18d41e083d707f90056173802309ae048c18b83d707fa0f3409c40138c6e008a005c0230246127c1908637002a004c00584050682135c371845903d614841cf402380f6008c4b68939024610e44bd830f18ca15dc26a402382460bd401181f109b5008e24f84ff090615cc173863b05ea13f4091807b087224d42a2893315c22bac32984e500462a841d089f6804710540118123087224d426f8817120a08cc26a85770a060344412874b05861ddc0d7837902cd13fe27e8123093e01ec2738d6c89fb048c27e840f034513f6329854519b6068a272c941133225d4316840f19b510e6069843889b701dc26d430f8246136a17ac9ab05ea39cc187837f11fd0c3e17a830f093e139217ac4fd04ee10d417a44fd8a7a0c3c03d843885eb1cdc0d183a10ca615145c982f513310e861ed83a089db21844d58999128203b4716443580f613721d0c73700f6127c19484e10dc615cc2e28483064210d20aac351000e055203dc49f0c960c8403d42f58c42250203dc6cf0c961b2c364849f0ca6151403d83a104920bd427b839f08ea068c19f84ed070212aa276c4ed0d0a24045c980770bb6187c30144ed90be001c47f407b8d9e192c364849f00f60bd41d0c4ed04f507f604281559726240203dc1fd0d9a192c36586c9093e13b41d0833b01fa055403d857289ef216c1c444ed864203ea273c53d08711396194857309c3020c1fc43c187860f0405244dd8c6e135c39b8a1289b70f6c21c841d0b6e07343be44d5824610e21cfc39f17d9134e4cc84d186f22372267c40d0d0d0d8e3148b0c81ab1c041b180d50e39133647c88ff0cc2045a263c0770f79131603781a086c315dc082853a80ab0d8402a446b8536120c2358367038a060225fc3b5083912e61da8018896b05d423540cd885a2a32032c06509b201bc06644af820203e443741918872064421144a5884a10bc71c88f4879f257c1e780a4893703f4232448d82e20da218bc3171aad0b1e1ed8092833b1a141638076830b2c7438a4103830a040a040c185010101f60c2807c830306140c04003833a000a0d0c1a10005067e0cf800283f307e400142098412000a23bc56d000511d62b5800283ef07dc001406f80de000a0cdc19b000501d603a800282030404001418d831a000a0cbc1970005081e10380028403080400142038406000a07cc0f9000503f607e800282f305e4001417182e2000a0b7c16f000505de0bb800282eb05d400144718e1e1692236c70f0e790f6638783d887bb1c3c1ee444f8e1e1682025c70f0095110638786b080331cbc00c44398e4e0062211c72b00311076394801887fb1cb400c43d78b3200621e8c73500310f2e1e58018879b0f3400c43c3878600621e0c3c100310f3e1e7801887930f4400c43b9877200621dfc3bf003101de03b8018876f1c8c00c43b5879200621cbc7330031009e0fe8026856b312c15a429f8c2e0a7a1c8c6ed0f85099e6258266859b305c166438f8bb613521b8cb7d0e750d2e2af834a84e30f6c138436f8c5e2c2a1b5c3fd10650a1e2f0828683db18ac0f6432b89c20caa1afc01f1061078e07d81e28223148408842c587b6237a0d2c6830589021604281a486b7069447942f985f2000a0fac5930031070e0e1801883cf19cc00c41a5909e06920e1c295038506964ba8381091a000a091c7310031034e2ca8018802f034c4cc8465002e0e0c1bc800311ba080c11081230b49034e07e800313320e0c06940179332034c1c183790006237471e823d048a005a069c48500b231ec3fa837b063a2372061c0f71ce1025e2a380d2800b079c196897b0266025c45f835b11ba0de41bd8003000a01bc232848b07de0dbc0d080f9008e14a41c8850e812f079c196809712f61bd44158919042a000c362838b0e3a15dc06186f50aaa185c5d2865303ce0cb404b80a7026620ac48c86c507161c6c34286df0c6e0f6c49c8529008e1a6416c85110952041439d40c3826612dc26d80c303ea14a400181a1034a03942898a030a1e011c25a435b83ce0d661d9832d012a025c1a98ba30d8a0d9c5c78449045a1fd4123844f0845085e194821683c70c6c0f1423f80b2121411f8467116238f400189ab07020dec47f88e3063b11fc18d885705e108fe4cb831d047e26ac71e800306b203944b9835b045624fa1adc563159d0d6618e823f06750c7674584648633069400142f389b61b7a095c43305e604aa18ac33306362afc0f1430f8e6e09da146c969021a) (ReplayFast.packedGroup 6 0x8d466d8e2d07ea18842f5855f07b6100c2fd824900b5005600a890080c7393c476401586b6005409181b9005900561ad81970ac600140ea88fd022a23b426b8063045600541738269108e2fb407681f515d6173c28d88f4822b158c20780f1108e03b427c40f191fe18b42b1840f15c223a44068133030e06b427884f9060203ac32d866d0de203c45b582390a56087408a41d586b606e60cb81b9000906ee0768472837323fc0d9c629031d03a631486610d6e03a42f541ad881e18b466d83f50abe00820cbc35b0213119425781090142232a0c9c27301fa02b20c4c40f15a60624570418f8ac6062e3308e248043103c3168e2d0be617ac65d80210bbe166c3bf82368283070c0dc80a4819334fc386828f082a1be437d80c8827b0bdc1e680a480fb0ecc03e8418815337bc0b68207050501b60b88618800701bc18c800302f205d42b7840700da0a5c19140178c6a06ca002c999032623e400288590152005a070c32909c102a60c988f9000a216410b80a9032623e40028859006a22fc000897b01c203f463d833b03aa0474071817509a103860c988f9065202a400288590aba0e0c24280590fea2e4c1bd865305e22372054c00510b2064c47c839701e623741bd8073872e080c1f983f9078618d2017c6f50a9215ec0b24011859a310c09f40098dea12b45af87e5029100160c988f900e6001445f80090e6e2654017896d0ac60044334837b11ba0ecc260897b084e01f66f7885a805f01cc00288bf001200bc0c988f900fa0f4439b89950dea0e2c5d580a909f61efc1cc80fb08ca09842c3821301ca0ccc08281ad027902a609982651b56119203ec02f032623e40048083083100be4cb819311f2002404180730e6e26541e88005117e00bc1f782fb0b4e00c6311868d05f900be0c988f907661342008c19311f201cc0048b9307a1002600288bf00e6064c47c8009002211c419d802f1b5600c41bc844311b900c619d81eb00620b3c0cb806f057100c636b8012805f0024008896d0aaa001445f807308e20cec072819311f20e0c1bd8aeb11ba25ec11283590d790046004833b000a22fc0c988f9077e2b1400288bf032623e41df835501ba03940398397132a00246d587f50aba00bc4b68d7b0ca619a418d82ce801303ec004823d070636aa004c23d000a22fc099800908c900361df85a68013064c47c838306f2237424c8dfd14ae2ae422482ed1b1a03840bc847909021af42b78031040e0c62002c005047a001410d8009002201cc054819311f201f446e8133123220ac19d80e512da040c05085551c4e00345888bef1af62bac24882b30cbe2cec157897b0a5620941cb829f003e0b640bd85770282051449c810503d214ec2dd86d1049e1a64171400581522464415800503160cea002c0a9000a2464415818b81ca36ac67f821512d90016054807d11ba01cc232819311f200141dc8369070605d40ea400580020e0c0ea847112da064c47c845702ea0da43d3845d07d611e42b780048153064c47c807d11ba01cc39b83d10dea02a4041818b067608f40c78b3b0e1a151418c819f006205d43fa418f832623e4112824702da1fd403781750005062e039807d11ba064c47c80a912da020c1e88737132a246441580e51b5603e400681d5053a05b4053832707de0e2c6f287bf16be06d40d6813e82db1e9c0b880a48153064c47c807307a21cdc4ca807d123220ac4b686f50ac603b45c986570cce074c00684f3187a12cc0ee8779028a05b4054818a80fb0dec0c988f900e601f439b89950df60f441d18bab06ba0cf4099808309a2064c47c80fb08ca0c6c6d5810107de096c6bf833304f6032e1ee83d5070d01f6039819311f20dec03e819311f21bec238837901f6119418d896d174a194c167819700de0f041f7407d872e0de412b4073832623e448c882b00fa01cc06586f5031e0e2c0dd88dd076618c445f80a70706081c0bd843f1dba37944ca82bd19e106ee1bc8072831f01cc2688193113a23e2065c073032623e40dd83f107e6032c1bc88dd1212063c40741bb832623e41dc84d080e7064c47c82b503760ee41e088dd00e60dec10383f88377064c47c83f107e60c4420981bb03ee0dec1b488dc856b064c47c82b5117e1e5446e837b0447088c0fb8207082616f215ac07d032623e4000825711ba11340c988f9123220ac112896d12120854154c2070149095e48c882b07460c4c76e80fb067603944b68ba11c4e1554248863d1416178a03ec19311f2095c154807d0925084e19d80e512da326c15a407d832623e40418213037e03ec23281e3034a00bc251807c85530fc41f9831110b5095e0c988f910ea064c47c820f0c62134a107c2131a0507c61da83548327064c4cc41d5848a08f43fa414f86aa37541e4814f17220f3a0c9c37f0325072e1da84b906ce0c0c1a9419393320e041ef819283730f34246419398f60cfa0b2c617037104860f085b081ff03fc0b289a681ff07c448080f701fe23ac4ba80fd01ca0754090898309be2bac27a8545081204c44a08ad3133104c64c18211032600d42908067025a04140988b3d039610942e885d308be12dc1e883d50d1a0aec4cc41d58326086c49388370aae28845758983184a13cc07580a303aa25040a880d7133107562ab8ae90986102c20881d5104a319c32c86be8243)) (q (ReplayFast.packedGroup 6 0xe5c03980f31459024600280150006007c048802d127e26ac01e8972812304ec0394017802e0fc40fd83f2802f0f0c00b83c0803f10dc0028003002a00d40498091005a0264450861d0cca176c2ab8aa1070608cc11a8837124e231c66d89b901d6105405187450f6612a41f2801f0afa10a40d84099800a0054001813b012502460018067006a0ca41cb863701220fc2049c067006a080c049802d0cca026404ec2a502b102660ab834881270ca41cb863701220fda02bc55705c9003e2ed86290cca078455082330bd6156c1658057001e0d7c073814480af035c602401b8eae1f7402b8591016616ba001c0930036054c001409380360df4001409194f6086203bc45b00ed023621e842080ff26e43a6807780e2351c3ab84a900ae328a038c15b01bd010e04683ff00ad006e001807f0312027400280150006050404c802d00fe0d6c00d811b118d006e07e801b128218dc29c815f048a331c038808702ea01dc04981831305006e49381330c5a103c0218091065613ec09b80bb0f661d5c15b842d15aa111c00d8e7c826f29c4118815e813b000c1bf807f813200b40a08003002a001404e835b1202211c09c8137115a01fc1da8ba3158a3afc257833a826f155433788e9101a2e940dc86e911da04dc31b84f10c3e102425284c70c1a184c12f8449014a0d9c0e2836c813b00540a08099005a0014001835b120219bc2aa8e250c36187c1c9809d11d9060e2128f3b01c5027603382c500ee17f407e813906763afc0ba809d06d20db413583cd0546029432682f28133000c04c818303130dfc25541838132050400a80031202211c474880d000a18a41ad814f8aaa04da088c3d50135026600a81410006001408886b50bae0d6c0c183630d0a026446384bf0a71046e07e833b198e046c0a740998c522f3c4a08927106e03f4332833b0462091403880af0be6021c04c898283070d6c31486651c5104460028901022223ca0abc0fd06763a0411e845702ea0da41b683cd07960a8c0528479040215bc02d414191fe000c1bf89aa8043103c1958cdb0aa60082089c9b902b61e440eb4053881e1884195836f0caa198c029868681ef18a420784c306560dbc2228053085a1d943da882d05ad007e6618581151d006620a8cda8007007c001800706b5000e0018861002a00141ad80fb02b20064016822b1dc2250200cc35b002a000c430801f01f6056435a85d7140a15dc1b980fb02b22394304833b01ee11ac0c84003803e005400281570006194c07d802d02260dd41c0849b108a0b3c0378140800701941ad814d0c5a1554016801910920dd45d2884507021be437b814100060d2c05381d1105216d20abc015000a01943148661029b38a41ad411f859e0b24037807504fe395200fc901000a005400f811e827b198420d86291a7e0ec4147802506d601ec25e81e903b2031e06386c68247130c330841b0c5216d469f828f03d20764267401f802a0d6c091819703c203b42aa81451de6007c71341238aaa00140dd866111fe18a447480c8823f211c47989010aaa0444016806381f608ac031411191fe1554314818a821f065429d407b883616d4147807b1a7d034e20d83b10be617b42ac85dd0f62055a001c14101420c9400180f9020203f44254015802a0f4410783c107a2034c20e40ff827a0012069c3f307e207fc31c40798306215c1674065847e217a013c24d1049005600a806506b6009c00389d280cb009c1ad801500f2034c28e8b6900ca06ba03cc005002a01e403280ff01222504056837d04e502464c18437081e10c4048810f005a0674163410f8cca045a03cc9ab00cb0dfc00a405b8676067c0ba8e80804f009c00a80650009009e0028015004e0d6c11f801900f2048c24d80d30a3a2da400a837300b61214472885708fe23aa03cc0d30a3a2da424d80791282044408f837311c901e641b8927119e194c02dc373090a239407a88eb029a0bc2013c35b000e016c00c898301f6126c1b9818906761214472894101ee070c01388eb079a1182032c35b000e016e430805b0702001c430884901f601940168375022621140a0820900de01e416782810ca606b2032c00710c221243308375035a2114140814104120904032405b800e217a00cc3810935005602d8019002a043c06981cb0271043e09c807f876a327c0f84019800a005402d884706b6240433787fb000a0054337805b108e23fc456835b03aa23b4406810f02460de401688cb0c5238941a585450a9a052c07484e9003223d40868bbd044e099c0ee82cc8033034c28d80190ba207440fc82090c6605140528175009e3afc03f41dd8d160bfa00cc0d3096e136435f868503ce006209bc34b0cde2fbc66d83b1051e1c3420b82330df22092087c005002a016c42388ad06b607544768901021e23d43378379177a232c2bb842307160f2c1e68b07014a1bac10484d9115e1c32087c0d30a36043c08f8136821f082408741d591fe203448081b9881e18b433783f514e238b466d85eb046a087a0a9c383120104f6314802c80ff0f2c00c82eb00fd047e0698439027a108a02dc90106b6016c08f8015030e23fc27d8005101a23b4218862d099a23f40a9819d04c21ef20c3c3830325016e456835b120200541c1805b032623b202dc0050cde23fc406862d099a103c53888fd0462) (ReplayFast.packedGroup 6 0x176c0118cb1002a007c04280ef17fa02bc4a0802703320cec663800d11ca05d455c400d803a000c002861f148202bc5fe89270bb632c400a8701001a033c493882501820cd426f824915ca260a013c927067a009c472833b198e05d41b687a704fe2c7201fc927003a001430f80030bb6008c658801f010a03943208c25007e08c411a832900a6066422a89410c422edc271820480a7086c49380050c3e000c2ed8cb1002a05ec02988e500ca0a7432e86fd050e107c31080a700ed00fe320821b000a0074001861f01ca309449385db196202145fe8941007e11540cc403f800a000c00a817b007d01c616983611501009e38083a3066e38c476e802680cb150c412877702d6036a029c701065e0e8c19b8a810512035201fc003000a02bc0778543104a1ddc06d81470e0205aa011c861003e000c07e833b040600d446380010046260c7118cc7023a038c0ae81c502ee147c22782be80470cec4c18e23198e0474071839d092a0714052401f8046000a00ec9ab00061bd4002866f174a25ca00cc0050cde000c5c985590a920de437a8ba50bb61e0c1c785eb04660ab400b85430a560dac412877716ca041c0b5824f060a1d0a00bc6930c9100562a98671003100362bd854702c9000e00f8003001a005c00a8005007e0074048802d03660f7c40f808a803b00540018017003e00fc006800507be014c07f802d0cc238a478b841b103e007403f8d3f051e130c0f68ae9081a14ac16b80b50f260c2a00ec3df103e01ec23280e501f20404410801d094e051405c804f0666096c2ed811280a70e5c04c403f8006003400b8015063611940298973072e1d1c01f837b11c60ee41b48a9908320d0c4848857030100fe2aa8b6311c61bec386401f802e0054038800d00ca0014001809101fe00b433080bb007e0dec00f403f8cc238a200fc03f003e235a048c39700a501c600a8017001a0194001800500e203fc01686611c52023e24d8852811707842ae8ae9037604f203dc1d900f501fe3308629019204f203dc1e90b56031a038c39703d601fa01fc8d70772106200bc00d1356000c00a800508ca03944ba801710c200fc0298397134e03fc66a89410aae0784493813f1832048408281b5130615dc1e28c25021d014e07d831b08960fe41dc83c1034a02fc06281e30c9a0c5201fc01710c2003400184651356005400280990c820e5c4d380ff003a006c463401d877e2b1200dc9ab08ca25d410d80e501f60c6c493883702b6006c12d833304f6013c1ea8b2501ee250200dc15b184a0f142ed89b900a6006c1c780ef0caa00745f985ba802f005400689ab000611944ba80e501f60c6c0028927106e126c24280590aae23ac10d8017072e2b444d380ff128200fc5108417082a0e4427940439ae617b455d8402807f0f546c8401f83861bba00dc01b03d2116c038401b827e041c22d87490172132406c882c802f124c225820d07810036002808b005a027407f80430006007c00a80170706003443088c7003601ec4a0401b924e20dc21b897503c2155c076812901d6035c612815b028a08cc11a801a802f010c001801f000a027400a8017005a03fc1c1803e8093019c1ea804902c500fe4ba8927106e19942ab82e519b6250420484bb130600fc51683b906ce0da419d81c7047a059a00bc003072e005a021c003003e0034002809d07be005404c8397005a03fc3328091094e024c71480bb1e2e106c40f8043098607b416b86bf0246156415880af011d024e43089750cca024c08b894081270f5421b8927106e199406b82cb046208cc11a833b00ee190415382fe812300140018099072e00b4332809d02b202440028015000602641cb80ff1c52080c762811907de0ee44554091800600d42538159046203f41018099072e00b4002801f198e04644ba83ef17ce0e2c1dc83c1076e25044728803073a13ac197810504920d32045c0930005010e0a7866f0596106c1bc80f301a608cc11a82b10d8e12f4021808b05be2d9463340438d8e12f422d809119460d7c02140d3829e19bc165841b101202bc06980e7057a14ac0ec82d7095103ce33786bf0ed6039e1d885ab01a5037e17483ef064e05b206bc665059635cc53885f30bda03bc2ef80d705fe0b7c17089bc81af116c0468071068e06ac27781b70b61034601a88b88093358c30c80d0803f0274002801f00060054049802d00920e0c007c83710c2249c007807b99aa25d2024c015013a0014001801f012600b4332861f01521e0c1bc8231046608d416580491c52129c03d88d68093001430f801501763c5c2ed8cb1009102ee71488528153199430f85db106e21844938aa1046208cc11a833b059603943208975022e250422a88c71372056c0464093872e02641c180a901262392054c39706ee026204ec003027626ac1bc88e307720da40b881750c321eec0c683ee813301fc1938619078207dc1f940938772227203fc3f107f2081c1e0407b877202a2024c02d000a187c2ed85eb002a000c1ef89b90e9a01fc04881a703b2328c30c807b009e10dc21d804913c62f6a048c3af06e212a203dc07b028615641af407f8c3e176c01e807e80e7155c07680eb0495006e3a2801a803f02440028073005a199400f8aa1046218844508158803f0244039802d000a199400f89410706027400240738006))) (q (q (ReplayFast.packedGroup 6 0x24499885300620d3c1c183791726020c46b8545003e0034146801101ca00e60cf833b005705d4762400d81060f54006802a8063002400180070d6a0014332800f00a600e2004c003000e1ad40028665002e03fc007805307be1bd401e8817120a21341c18b93010615342af8379006203a4468814b003e105c23e88b30012004201ec3df0006003c37a8007002e1ad407f80050cca0e0c1bc808300620d3c2538b930a9a157c78b814b003e1adc20b803d0022305c004c10d0216041c0048043060e08cc02b403d800a005c0078003000e1ad407f838306f2020c01886651726052c00f86f50ff2211401e885501be0e2c31883990e3a029c1f6403d8006003c37a803c8063000c00786f5000e005c5d5838b07de0bec01840579846019202ac0370006001c35a80050cca003c0298211006a01541c1837902b2206c07e88d1047a08843f18175033e038c3d385c3023a018202ac187001d014e37a8ba5009311c40d14037806e003c003800306b6021426640378092000c1a88037001e1bd40038017000a19941ad8085070620344768b93069615142a68139003e03a4277805300aa169c2c382611bde0f1c08882f9181636340cf405586a2123c008810d007a23d2029c003001e005c0028007071a00c2024c0370006003c0038017000a0d6c04288ed0366064a01bc003001e1bd400380050cca2e941ad400f801e001c00b80050cca045c4ba40279296233c029401f800e000c00b86b501fe0124002401d800e000c00b86b501fe001433281ee801f007400f800f1282231c1a78039000a176c00180070d1a005c35a80ff0cca2a841198bbf0bd61b0435f82ff04a2105418387ce803b25d44a08927106e007c0078003000e005c35a80ff000a199402a8861006e0f5400e8983021a2ef4013817c803b0cf428d801d046206a419d40558cca1ad410881930a42019c05580ad02c203944ad8cc70102260c6bb8aeb0812151409840278b121c5c59e83a90d820c1c234401d800e000c00b86b501fe001433288090079003e0018085002e001c002801d12022504463834f006a003c054401d8006021400380170d6a03fc00286650002007c41b8927128211c44c1801d10c202c40bd82cb012601c40f088e50a96156c44e8cf102fe0e2c17f839917e1007600180011306001c35a8471003a088401388e480931a4417f40398006005c00280070d6a03fc332868d0bb62a8436080390d7d00f628d8516806f005c0038003000a1ad407f86650d1a176c550838f13721b0435f85eb04660c1c24484cb0e9a02343e483ab06e1007625d851f010e00dc024401793560e0c4d58005000e007449f8973000600f43e388ff0106005c6cb85450692016c19c863f04b60a74117816d064e0fbc13c8365017a0682013c0030746009a01cc5eb046a0c1c13e401d82760072015c6f504161c6a013c00717fe000a00ec0030f8e23fc00e80831356001c35a803b0326005c1ea837911c6006401387bb02ea038c7048368804f18fc19c825b0bfa0a74674844080330f5428d842f0352026c19d826d0071005e00187c711fe001c37a837911c62eac006c38b185e01b41b44007805a009c1c1800d000e002e39b80e0800f0d6c13b800b0056009c0028007101a06e4476400b86b6009c00186f5000a19bc1868017000618dc02b800b0b4e09842ce8dd7030a114400c400b8056001c00680570a3623d426f800b0b9a000c01380050cde005c03d8637101a23a421b81330dea123c02a81fd021a16142c4855f094a1414305842b07521c5c3d982cd0a560d142ee828b0c91015e0018027000a19bc015807b00ee015a03dc1330a8a055203bc00d002e125417c4057801a00ac00b84d70ba215dc02a8261030a04e202ac0070266123c5de88f5025e054401984af0631002e00b802b001a001c26b8057001617642ea851b0aee23d45de88ad0b4e09842ce81cd030a114436a82708017005c0158007001a002c23b847500aa0fec5f6405789ae0be40fc8433062d005e0158003000a001c40688e904ee009c37a866f0bb62a841c18b9302720ab41188233046a15342af8017104a051c456870506760f1c56284ae8057009c015800d0e6e0ca41c184e08057000c1a8827700560d6c0138003000a19bc04288ed0c5a0e0c20785f300a708c40ac402b804e00340c34027805a00340018085120200ac39b8329145a1382006c02d001a0e0c4ba800d0046009a01fc50f1269009e006838310c2009c006801d000600141948035103620dc49388c700ae00044a089830c6e019c28f8a5b01861aa2013c003010a054c006402381da078433b401982560f62006c01d004e008c002800d0cde000c00c8e130f060cec1948ec5092a0de45c988d70a8a05d420f8207033d0066013801d007e0f7c011800d0006001407c8101121a207c410880b0c3e0de446b8443033205ec00c403f804e008c006801d007e0cec1188003000a214c7628203006a0344711800112d204741ce80e30c6205bc3c1849507b900fe07e8852804f0d6c011c003001a1bd474c8004802b202c425400d92ea0054001801f001a0214011819906761f5466385870b8e049c218402380060cec19483db198e125413788e502ea115c20f845d040e11e42b7819e802b007c006880b0c81003601f8e13007e0074002861f0006) (ReplayFast.packedGroup 6 0x643308b9300061bd400280070c5219842a6855f004a0e141ae802b094d00960028f17000e000c3cf87a10f02150c2ee8c2919761a24324802503b500ae00280030cc2001c08b802b0ff22114426831b01f6007c71883d516cd00ae0028629000e052c3308117182e1adc00f841709d200ac468831b08ca03ec1ea80f9020209ec12d8a1880570014330862900063c5c37a83a512521eaa013c019001600b401388610006001431480190106001c41b89270636119407d83ef01ca19041c5881104362eac1cc871b0e3a11bc12d800d0d0a1a446228c6111ca09ec09a804f0de2138c1d383d5084a051414880b712810086003831c8033000c00c89750042001c18d890d103e02140d1873712e201ac00f8b9306f615942a888d700fa089445c885b083e0fbc053838b1bca1efc1cc869119e214ac0da8f2080330064011c5630042000c00380051726194c330802d0e6e00d200cc00700420014015886101da00bc56789410066001c07d8021000a000c015886101da00bc56789410c522c4427c8697082e006401188c7039e0d3a017c021000e00c40178033805a0f4c27b82f709b900be01588610006001431480310a9e03b4010800701f600646bb84170046231c03e88e508020972011c0070636305c21b8003010a074c017802307de0f546ff827b0c62092471888e48033001c07d802106361194015886101da00140018c4b0c52194c41682c908c61ed408180dd006e0fbc1c5801906ae00cc114401990c2000c0028437118e00643468d2f155210a200cc8c710c2000c1ea801902fa260a01bc1d110b60514176804f066500d607d831b089606941fc4031805621840768021000e00144a080310c5a2b5c01682310e6e13b42258653034a0e22018c005081e15842a7802b10c203b40108007000618a460b8c4b119e2b4c5db86530caa20b437487b51306119418d84630206037401888c715ca161c019c68d047500c629587dd182e074c0a48c3d0d1a0332017c1d110b605141688168805700840038395005a03fc002818f004f001c1ca8211000600d423280fb0832256c6bf8027128204b40e4831d07b9009e00380fb04221064232895b1afe0e2c18d8927106e00d40018395005a03fc00280270ca60bc416488e507ba08b414c8bff01ea11042b840298006365c00240218042000c042835b000e001407d890101e223b4184802d0006121c00240218006021401089008047001c00180050bb61a344dc82428043001c001808506a203ec1ad8563000a05541bd86530cc2232c0168a23022a0b3c16484c111da00cc14a829b11ea135c31b812f00961b7a00fc005000618a433086f5000e176c3468db502e630b200bc02d000e00541ad81eb00060074099848500b2023c410855d06f62e4c46b865305e10056003801d0aaa001400a8017159d00560018009003a008401585550dea00b40028007002a007c40b8905116614a42458047174a196c33681650aee15fc01f401f800e07ac2aa8637004600a43ea846501f60eec40580e51766017c448825f01ba2bac00f88ba8053155400186f5000a176c30f8ba50ca6196c3368cb1192a05945da8af70d0a1a6436f8bf1096e077a011c63703d6210c07d83bb002637fc382805f013e04944254015805a001c0f5855500060cf400a884d08ca03ec5c980230ca6047c08080f910161f8a00ac02d000e07ac2aa8003000a18dc00a8b930696194c32d8c9517de00a420b85e908ca03ec0728bb30592305c6128b1504920a1441286f1096100a60038e27002f039423240158c6e000c000833d000e07ac42a846501f60eec0148bb3002e005412f80dd003d005e00186f5000e005a015c021003a00240168005005600bc316840f00b900be00381eb00061bd407d848500b205643f18ba50ca60dec17888d08057001c1154021803a1554004802d000a001c07d8e4f000e03ec0018085144600ac1a8846d101a23a400288ed004222b4245849d0e0a053404f865303ca0b24327804a804315540018005000e2e4c010834b0ca6196c0f4802f0a56079436886851bc900ae2aa800700c60012010c5550006001c5c985b50ca612dc177401d92ea00240018085000e00145118021086e00ac4808861003a335423280fb0ca6190408082cf059208b40378069066500ae003800505821192010c007144600b4010890110c2250431b846501f62ecc1dd80291bfe092401588c700261a841f488ea8057001c00180231c62190405088e4804308ac4a0401d800a18b40038f170041002600189ab0dea00144b98897000625cc004885f135609d41508981010a23fc003831b0dea00b400e83db08ca03ec4058bb3077618fc12f80290206037400f85290b7e144c6178c80803f1c4459381c1039a0fba00ec00312e6002442f82750542260401d8007003a10dc02385291a52119200ec02d12e626ac01d8003010a23fc003831b0dea24fc31b80fb1766005e13f8e1b0591003e6f78a57083206f4154400d84b60f8a004c23f000f00dc00483df0006003c37a8007002e1ad407f80050cca014c1bc8b930a8a00741c18117103e020c78b801f11ae11f445c800d10a600e407280f90202004476288210216086c14e816d014e07cc6c4845a801b03f40ac802b033d002602a80370006001c35a80050cca003c02983df0dea)) (q (ReplayFast.packedGroup 5 0x444ba80010016157400186f5000a00440038029103e214c45c81e1172616d432d866d1a66152c028882901662c6c2324001802200041ad400d80222432000c001003604cc003800b0006088c23880070446003418d801108ca03ec08080f9104209640098b03002a114c11782930dae01bc18f400d8766003a000c00b0006001c00888b912ea00044b4831b0032119407d801d001a235c7188a8105a60924082857708f609ea00cc011000e00644b884651016095200ec007000615140cd8b930ca60b3a00cc0110016000c35a8048801b0044003800d040e0062004c0090015006e003808f0023002c008801d0006004404289271202006c0108003003e00140058023008201140448e951c0e34bc29f80f7102d008e00d833d0042000c00f8005001618a404280970046155c0f080ed180a28840518b110ab61bc420b8617004a33c438d83ad05ba0b5416d8c230d8201cc2f484b0804b000c00f8005001618a461f83a5012e0214003879118461a1a011c00700361ad4005800308e2088a00dc003002202144808011004620dc00d40238022249a00dc00b003e00143148003012e008435a8011000e11c4463817b006a112c232801b0ca60e2c072864101720e641e28557162230f2010c01110c20044001808512021ad400580030022001c238831b08ca03ec22583f912b608340df8025045d007e00889aa802b1a8435e826306a5004600186f50016001444b80148017004400589728023002c003823f00210066112816c8023002c13a80070016000c04288ff0022006404182ab003e11dc23a878f096a119c19d40198016238c19780030746021447f801904a60cf442f80110106001c18d846501f6040431f83ef1afe00941ee833304f602540e481cd00d237e45838980803f0c640cf807502ea05e423f88b08033002c001808511fe0044041800709250046011800b1355003605082550021002e00c80070936002c00640118632067c03a81751041002e003801106b60064005846501f204040108820801b0044015897506b6001c18d80190106207c00180850016119407d897101f204041f7801f1726208412d8545001a35fc13d8027019500ae008897506b601ac39b81a28023000c042801112020064003810880230064008800b0059009e003831b08ca03ec20c80f90d420ef4037807909890096001800504922efc12d4011800e006424d8003010a009c37a8005000e00643148661172615342af8025070a00ac08b814b00221fe4426801f069d004600180050c520e943308f170dea00640428007182e0e9c0088243020a2d7c02683548057000c0428027000a) (q (ReplayFast.packedGroup 1 0x3400080110346000c00584710d6a005a000c01106b6001c0d1800b000a000c000897508e215740f584651726194c1bd846311ae040c1d98a98800b) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295020 : (runProg 6 (evenMask 217) (s2295020,get4 s2295020 0) p2295020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h59 h64 h84 h90 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2295020 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3901,(R u1 Z6 1),(R u1 Z6 1)⟩,Z795,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R Z298 u69 69),Z3976,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1899 101),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u90 Z483 90),(R Z4077 u126 126),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1191,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨⟨(R Z647 u69 69),(R Z4144 u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1516 30),Z2389,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3922 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R (R Z1762 u106 106) u114 114),Z2650⟩,⟨⟨(R u71 Z331 71),Z4012,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1067,(R u101 Z1940 101),Z2833⟩,⟨⟨Z526,Z4095,Z526,Z526⟩,Z1222,Z2267,Z3245⟩,⟨⟨(R Z702 u94 94),(R Z4160 u126 126),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1565,Z2432,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3941,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 (R u84 Z901 84) 90),Z1831,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z4045,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1109,Z2027,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4112 u126 126),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1353,(R u101 Z2317 101),Z3317⟩,⟨(R u71 Z740 71),Z1588,Z2471,Z3666⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z3958 u126 126),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z952 84),Z1869,Z2764⟩,⟨⟨(R u65 Z424 65),Z4061,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z2909⟩,⟨⟨(R Z597 u92 92),(R Z4128 u126 126),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1451 30),Z2347,Z3386⟩,⟨Z771,(R u30 Z1608 30),(R u57 Z2499 57),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,Z799,Z1712,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z311 7),Z4000,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1028,(R u37 Z1906 37),Z2808⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,Z1202,Z2203,(R u30 Z3168 30)⟩,⟨⟨(R u30 Z671 30),Z4148,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 (R Z1525 u26 26) 30),Z2401,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3926,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),Z1787,Z2658⟩,⟨⟨(R u7 Z335 7),Z4016,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),Z2839⟩,⟨⟨Z538,(R Z4100 u126 126),Z538,Z538⟩,(R u84 Z1226 84),(R (R Z2275 u106 106) u124 124),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z710 7),Z4164,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1571,Z2444,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R (R Z1843 u44 44) u164 164),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z367 71),Z4049,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1124 u94 94),Z2031,Z2886⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2332,Z3322⟩,⟨(R u71 Z748 71),Z1592,Z2478,Z3690⟩⟩,⟨⟨⟨Z189,Z3964,Z189,Z189⟩,Z969,(R u37 Z1876 37),Z2768⟩,⟨⟨Z444,Z4065,Z444,Z444⟩,(R u71 Z1163 71),Z2122,(R u57 Z2924 57)⟩,⟨⟨(R Z621 u5 5),(R Z4132 u106 106),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2354,Z3415⟩,⟨Z776,Z1641,Z2560,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3912,(R u65 Z31 65),(R u65 Z31 65)⟩,Z803,Z1727,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4004,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R u37 Z1911 37),Z2815⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1210,(R Z2218 u105 105),Z3225⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,Z1556,Z2408,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3930,(R u65 Z67 65),(R u65 Z67 65)⟩,Z864,Z1813,Z2679⟩,⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1997 71) 101),Z2856⟩,⟨⟨Z545,Z4104,Z545,Z545⟩,(R u57 Z1250 57),(R u37 Z2284 37),Z3298⟩,⟨(R u7 Z720 7),Z1579,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,(R Z938 u20 20),Z1853,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z389 1),Z4053,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2048,Z2890⟩,⟨⟨Z581,(R Z4120 u114 114),Z581,Z581⟩,(R (R Z1388 u89 89) u92 92),Z2339,Z3327⟩,⟨Z758,Z1598,Z2483,Z3696⟩⟩,⟨⟨⟨Z288,Z3968,Z288,Z288⟩,(R u84 Z1002 84),(R u37 (R Z1888 u5 5) 37),Z2772⟩,⟨⟨Z458,Z4069,Z458,Z458⟩,(R u71 Z1171 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z628,(R Z4136 u106 106),Z628,Z628⟩,(R u30 Z1502 30),(R (R Z2378 u106 106) u126 126),Z3427⟩,⟨Z780,(R (R Z1654 u92 92) u94 94),(R (R Z2566 u58 58) u178 178),Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3916,Z35,Z35⟩,Z809,Z1734,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z322 71),(R Z4008 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1056,(R u101 Z1936 101),Z2824⟩,⟨⟨Z520,(R Z4091 u114 114),Z520,Z520⟩,Z1217,(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z691,(R (R Z4156 u114 114) u126 126),Z691,Z691⟩,Z1560,Z2418,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3936 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z887 u20 20),Z1819,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z4041 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1099 u150 150),Z2022,Z2863⟩,⟨⟨Z551,(R Z4108 u114 114),Z551,Z551⟩,(R u122 (R u90 Z1334 90) 122),(R u37 Z2294 37),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z728 u143 143),Z1583,Z2464,Z3651⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3954 u114 114),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),Z1865,Z2757⟩,⟨⟨(R u1 Z402 1),Z4057,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1141 7),Z2055,Z2902⟩,⟨⟨(R Z593 u92 92),Z4124,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2343,Z3359⟩,⟨Z765,Z1603,Z2487,Z3746⟩⟩,⟨⟨⟨Z292,Z3972,Z292,Z292⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1892 101),Z2783⟩,⟨⟨(R u90 Z472 90),(R Z4073 u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1177,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R u30 Z1509 30),Z2383,Z3449⟩,⟨Z788,(R (R Z1658 u92 92) u94 94),Z2606,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z796,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z304 7),(R Z3977 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1901 101),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R Z488 u106 106),Z4078,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1196,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨⟨(R Z651 u69 69),(R Z4145 u126 126),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1520 30),Z2392,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u1 Z825 1),(R (R Z1763 u106 106) u114 114),Z2652⟩,⟨⟨(R u71 Z332 71),Z4013,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1072 u69 69),(R u101 Z1941 101),Z2834⟩,⟨⟨Z529,Z4096,Z529,Z529⟩,Z1223,(R (R Z2270 u106 106) u124 124),Z3246⟩,⟨⟨(R Z703 u94 94),Z4161,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1566,Z2434,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3943,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z902 84),Z1837,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z364 71),Z4046,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,Z2028,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4113,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1358,(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨(R u71 Z742 71),Z1589,Z2473,Z3668⟩⟩,⟨⟨⟨Z185,Z3959,Z185,Z185⟩,Z954,Z1870,Z2765⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4062 u124 124),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1151 u151 151),(R u57 Z2074 57),Z2910⟩,⟨⟨(R Z598 u92 92),(R Z4129 u126 126),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1473 u157 157),Z2348,Z3388⟩,⟨Z773,(R u30 Z1609 30),(R u57 Z2503 57),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z800,Z1723,Z2626⟩,⟨⟨(R u7 Z314 7),Z4001,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1030,(R u37 Z1907 37),Z2810⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,(R Z1203 u20 20),Z2205,(R u30 Z3178 30)⟩,⟨⟨(R Z674 u142 142),Z4149,(R Z674 u142 142),(R Z674 u142 142)⟩,Z1553,Z2404,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3927 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),Z1788,Z2659⟩,⟨⟨(R u7 Z336 7),Z4034,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u30 Z1078 30),(R u37 (R u7 Z1973 7) 37),Z2841⟩,⟨⟨Z540,Z4101,Z540,Z540⟩,(R u84 Z1227 84),Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u7 Z713 7),(R (R Z4165 u124 124) u126 126),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1572,Z2450,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z928,(R (R Z1844 u44 44) u164 164),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z4050,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1126 u94 94),Z2033,Z2887⟩,⟨⟨Z576,Z4117,Z576,Z576⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2333,Z3323⟩,⟨(R u71 Z749 71),Z1594,Z2479,Z3691⟩⟩,⟨⟨⟨Z284,Z3965,Z284,Z284⟩,(R u84 Z997 84),(R u37 Z1879 37),Z2769⟩,⟨⟨Z447,Z4066,Z447,Z447⟩,(R u71 Z1165 71),Z2124,(R u57 Z2925 57)⟩,⟨⟨(R Z623 u5 5),(R Z4133 u106 106),(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1497 u94 94) u125 125),Z2359,Z3417⟩,⟨Z777,Z1642,(R (R Z2562 u58 58) u178 178),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3913,(R u65 Z32 65),(R u65 Z32 65)⟩,Z804,Z1728,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z319 71),Z4005,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u37 Z1913 37),Z2817⟩,⟨⟨Z514,Z4088,Z514,Z514⟩,Z1212,(R (R Z2219 u105 105) u123 123),Z3226⟩,⟨⟨Z685,(R Z4153 u114 114),Z685,Z685⟩,Z1557,Z2411,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3932,(R u65 Z68 65),(R u65 Z68 65)⟩,Z871,Z1814,(R u84 Z2680 84)⟩,⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1091 30),(R u101 (R u71 Z1999 71) 101),Z2858⟩,⟨⟨Z546,(R Z4105 u106 106),Z546,Z546⟩,(R u57 Z1251 57),(R u37 Z2287 37),Z3299⟩,⟨(R u7 Z722 7),Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z159,(R Z3951 u106 106),Z159,Z159⟩,(R Z940 u20 20),Z1854,Z2753⟩,⟨⟨(R u1 Z392 1),Z4054,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),Z2051,Z2893⟩,⟨⟨Z583,(R Z4121 u114 114),Z583,Z583⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2340,Z3328⟩,⟨Z759,Z1600,Z2484,Z3742⟩⟩,⟨⟨⟨Z289,Z3969,Z289,Z289⟩,(R u84 Z1006 84),(R u101 Z1889 101),Z2773⟩,⟨⟨(R Z461 u26 26),(R Z4070 u106 106),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1172 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z629,(R (R Z4137 u106 106) u124 124),Z629,Z629⟩,(R u30 Z1503 30),(R (R Z2380 u106 106) u126 126),Z3443⟩,⟨Z782,(R (R Z1655 u92 92) u94 94),(R (R Z2567 u58 58) u178 178),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z811,Z1735,Z2647⟩,⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1058,(R u101 Z1937 101),Z2829⟩,⟨⟨Z522,(R Z4092 u114 114),Z522,Z522⟩,(R u84 Z1219 84),Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z696,(R Z4157 u114 114),Z696,Z696⟩,Z1562,Z2421,Z3598⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,(R u84 Z891 84),Z1822,Z2700⟩,⟨⟨(R Z360 u136 136),Z4042,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1103,Z2023,Z2869⟩,⟨⟨Z557,Z4109,Z557,Z557⟩,(R (R (R u90 (R Z1335 u89 89) 90) u92 92) u94 94),(R Z2299 u173 173),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u71 Z733 71),Z1584,Z2467,Z3661⟩⟩,⟨⟨⟨Z180,Z3955,Z180,Z180⟩,(R u84 Z947 84),Z1866,Z2758⟩,⟨⟨(R Z410 u137 137),Z4058,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1143 7),Z2056,Z2906⟩,⟨⟨Z594,Z4125,Z594,Z594⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3382⟩,⟨Z768,Z1604,(R u57 Z2490 57),Z3750⟩⟩,⟨⟨⟨Z293,Z3973,Z293,Z293⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1895 101),Z2795⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,Z1182,Z2170,(R u57 Z3112 57)⟩,⟨⟨Z637,(R Z4141 u114 114),Z637,Z637⟩,(R u30 Z1510 30),Z2385,Z3469⟩,⟨Z790,Z1659,Z2607,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,Z797,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z305 7),(R Z3978 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2806⟩,⟨⟨Z493,Z4079,Z493,Z493⟩,Z1197,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,(R u30 (R Z1521 u26 26) 30),Z2394,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z827 1),Z1765,Z2653⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4014 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1073 u69 69),Z1957,Z2836⟩,⟨⟨Z531,(R Z4098 u124 124),Z531,Z531⟩,Z1224,(R (R Z2272 u106 106) u124 124),Z3247⟩,⟨⟨(R Z704 u94 94),(R Z4162 u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1568,Z2435,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 (R u84 Z904 84) 90),(R (R Z1839 u44 44) u164 164),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z365 71),(R Z4047 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,Z2029,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z4114 u106 106),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2329,Z3319⟩,⟨(R u71 Z745 71),Z1590,Z2476,Z3670⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3961,(R u84 Z186 84),(R u84 Z186 84)⟩,Z958,(R u37 Z1873 37),Z2766⟩,⟨⟨Z440,(R Z4063 u126 126),Z440,Z440⟩,(R u71 Z1158 71),(R u57 Z2076 57),Z2911⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,Z1487,Z2349,Z3390⟩,⟨Z774,(R u30 Z1620 30),Z2547,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z801,Z1724,Z2639⟩,⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1032,(R u37 Z1908 37),Z2811⟩,⟨⟨Z503,(R Z4085 u106 106),Z503,Z503⟩,(R Z1205 u20 20),Z2214,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z679,(R Z4150 u124 124),Z679,Z679⟩,Z1554,Z2406,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3928 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z849 65),Z1791,Z2661⟩,⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u30 Z1081 30),(R u37 (R u7 Z1974 7) 37),Z2850⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,Z1228,(R u37 Z2278 37),(R Z3262 u123 123)⟩,⟨⟨(R u7 Z714 7),(R Z4166 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1574,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,Z1846,(R u101 Z2736 101)⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,(R Z1127 u94 94),Z2034,Z2888⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R (R Z1367 u59 59) u155 155),Z2335,Z3324⟩,⟨(R u71 Z751 71),Z1595,Z2480,Z3692⟩⟩,⟨⟨⟨Z285,Z3966,Z285,Z285⟩,(R u84 Z999 84),(R u37 Z1880 37),Z2770⟩,⟨⟨Z453,Z4067,Z453,Z453⟩,(R u71 Z1167 71),Z2126,(R u57 Z2926 57)⟩,⟨⟨(R Z625 u5 5),(R (R Z4134 u106 106) u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2370,Z3424⟩,⟨Z778,Z1652,(R (R Z2563 u58 58) u178 178),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3914,(R u65 Z33 65),(R u65 Z33 65)⟩,Z806,Z1729,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1051,(R u101 Z1932 101),Z2819⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,(R u84 Z1213 84),(R (R Z2220 u105 105) u123 123),Z3227⟩,⟨⟨Z687,(R Z4154 u114 114),Z687,Z687⟩,Z1558,Z2414,Z3548⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3934 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,Z883,Z1817,(R u84 Z2683 84)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u30 Z1093 30),(R u101 (R u71 Z2000 71) 101),Z2859⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,(R u57 Z1253 57),(R u37 Z2290 37),Z3300⟩,⟨(R u7 Z723 7),Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3952,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z942 u20 20),Z1861,Z2754⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1137 7),Z2052,Z2894⟩,⟨⟨Z587,Z4122,Z587,Z587⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2341,Z3351⟩,⟨Z762,Z1601,Z2485,Z3743⟩⟩,⟨⟨⟨Z290,Z3970,Z290,Z290⟩,(R u84 Z1008 84),(R u101 Z1890 101),Z2776⟩,⟨⟨Z467,Z4071,Z467,Z467⟩,(R u71 Z1174 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨⟨Z631,(R (R Z4138 u106 106) u126 126),Z631,Z631⟩,(R u30 Z1504 30),(R (R Z2381 u106 106) u126 126),Z3445⟩,⟨Z785,(R Z1656 u94 94),Z2594,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z814 1),Z1751,Z2648⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1060,(R u101 Z1938 101),Z2830⟩,⟨⟨Z523,Z4093,Z523,Z523⟩,(R u84 Z1220 84),Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z699 u94 94),Z4158,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1563,Z2427,Z3599⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u90 (R u84 Z892 84) 90),Z1825,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1106,Z2025,Z2875⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4110,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1341,(R u101 Z2304 101),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z736 71),Z1585,Z2468,Z3663⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3956,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z948 84),Z1867,Z2760⟩,⟨⟨(R u65 Z415 65),(R Z4059 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),Z2057,Z2907⟩,⟨⟨(R Z595 u92 92),(R Z4126 u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1447,Z2345,Z3384⟩,⟨Z769,Z1605,(R u57 Z2493 57),Z3752⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3974 u114 114),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1019 84),(R u101 Z1896 101),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u90 Z478 90),Z4075,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1184,Z2185,(R u57 Z3116 57)⟩,⟨⟨Z641,Z4142,Z641,Z641⟩,(R u30 Z1514 30),Z2386,Z3472⟩,⟨Z791,(R u37 (R u1 Z1666 1) 37),Z2610,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3906,(R u65 Z21 65),(R u65 Z21 65)⟩,Z798,(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1027,Z1905,Z2807⟩,⟨⟨Z496,Z4080,Z496,Z496⟩,Z1198,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3166⟩,⟨⟨Z653,(R Z4147 u114 114),Z653,Z653⟩,(R u30 (R Z1523 u26 26) 30),Z2398,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3925,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z833 u145 145),Z1773,Z2655⟩,⟨⟨Z334,(R Z4015 u126 126),Z334,Z334⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),Z2837⟩,⟨⟨Z535,(R Z4099 u126 126),Z535,Z535⟩,(R u84 Z1225 84),(R (R Z2273 u106 106) u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z705,(R Z4163 u126 126),Z705,Z705⟩,Z1569,Z2439,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z907 90),(R (R Z1842 u44 44) u164 164),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z366 71),(R Z4048 u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1123 u94 94),Z2030,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z573,(R Z4115 u106 106),Z573,Z573⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2330,Z3321⟩,⟨(R u71 Z746 71),Z1591,Z2477,Z3689⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3963,(R u84 Z187 84),(R u84 Z187 84)⟩,Z961,(R u37 Z1875 37),Z2767⟩,⟨⟨Z441,Z4064,Z441,Z441⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R u57 Z2923 57)⟩,⟨⟨(R Z620 u5 5),Z4131,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2353,Z3413⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2553,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z802,Z1726,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1041,(R u37 Z1910 37),Z2813⟩,⟨⟨Z509,(R Z4086 u106 106),Z509,Z509⟩,(R u84 Z1209 84),(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨Z680,(R Z4151 u126 126),Z680,Z680⟩,Z1555,Z2407,Z3524⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3929,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z859 u89 89) u113 113),Z1799,Z2664⟩,⟨⟨(R u7 Z339 7),Z4036,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1085 30),(R u101 (R u71 Z1988 71) 101),Z2855⟩,⟨⟨Z544,Z4103,Z544,Z544⟩,(R u57 Z1248 57),(R u37 Z2281 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z716 7),(R Z4167 u126 126),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1577,(R (R Z2457 u44 44) u176 176),Z3633⟩⟩,⟨⟨⟨Z141,Z3949,Z141,Z141⟩,Z935,Z1852,(R u101 Z2742 101)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R Z1128 u94 94),Z2035,Z2889⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,Z1384,Z2336,Z3325⟩,⟨Z754,Z1597,Z2482,Z3694⟩⟩,⟨⟨⟨Z287,Z3967,Z287,Z287⟩,(R u84 Z1000 84),(R u37 Z1885 37),Z2771⟩,⟨⟨Z455,Z4068,Z455,Z455⟩,(R u71 Z1169 71),Z2135,(R u57 Z2927 57)⟩,⟨⟨Z626,(R Z4135 u106 106),Z626,Z626⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2376 u106 106) u126 126),Z3425⟩,⟨Z779,(R (R Z1653 u92 92) u94 94),(R (R Z2565 u58 58) u178 178),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3915,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z808,Z1732,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1054,(R u101 Z1933 101),Z2821⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,(R u84 Z1215 84),(R Z2221 u123 123),Z3231⟩,⟨⟨Z689,(R (R Z4155 u114 114) u124 124),Z689,Z689⟩,Z1559,Z2415,Z3550⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3935 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z885 u20 20) u26 26),Z1818,(R u84 Z2692 84)⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1094 30),Z2011,Z2862⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,(R u57 Z1254 57),(R u37 Z2291 37),Z3310⟩,⟨(R u7 Z725 7),Z1582,Z2463,Z3647⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3953,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z944 84),Z1864,Z2755⟩,⟨⟨(R u1 Z401 1),(R Z4056 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1139 7),Z2054,Z2896⟩,⟨⟨Z590,Z4123,Z590,Z590⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2342,Z3352⟩,⟨Z764,Z1602,Z2486,Z3745⟩⟩,⟨⟨⟨Z291,(R Z3971 u106 106),Z291,Z291⟩,(R u84 Z1009 84),(R u101 Z1891 101),Z2777⟩,⟨⟨(R u90 Z469 90),Z4072,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u71 Z1175 71),(R (R Z2142 u58 58) u170 170),(R u57 Z3110 57)⟩,⟨⟨Z632,(R Z4139 u106 106),Z632,Z632⟩,(R u30 Z1508 30),Z2382,Z3446⟩,⟨Z787,(R Z1657 u92 92),Z2600,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3921 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z817 1),(R (R Z1759 u106 106) u114 114),Z2649⟩,⟨⟨(R u71 Z330 71),(R Z4011 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1064,(R u101 Z1939 101),Z2832⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,(R u84 Z1221 84),Z2258,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z701 u94 94),(R Z4159 u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1564,Z2430,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 Z895 90),Z1828,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z362 71),(R Z4044 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1108,Z2026,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4111 u124 124),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1352,(R u101 Z2311 101),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z739 71),Z1586,Z2470,Z3665⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3957 u124 124),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z950 84),Z1868,Z2762⟩,⟨⟨(R u65 Z418 65),Z4060,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u57 Z2067 57),Z2908⟩,⟨⟨(R Z596 u92 92),(R Z4127 u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 Z1448 30),Z2346,Z3385⟩,⟨Z770,Z1606,(R u57 Z2497 57),Z3753⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3975,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1898 101),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u90 Z480 90),(R Z4076 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,Z1186,Z2188,(R u57 Z3117 57)⟩,⟨⟨Z644,Z4143,Z644,Z644⟩,(R u30 Z1515 30),Z2388,Z3488⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2613,Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295020 ok2295020)
