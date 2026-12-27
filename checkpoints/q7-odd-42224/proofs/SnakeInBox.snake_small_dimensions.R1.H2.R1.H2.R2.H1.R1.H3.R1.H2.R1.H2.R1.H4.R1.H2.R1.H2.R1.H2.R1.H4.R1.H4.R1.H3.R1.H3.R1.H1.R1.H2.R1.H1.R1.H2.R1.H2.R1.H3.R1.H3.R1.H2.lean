import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318121808009) (lf 1728709) (lf 3162371)) (node (lf 385041) (lf 32988906012692) (lf 141302345375905) (lf 12080701492)) (node (lf 87421443301523) (lf 106115691372719) (lf 128108474212521) (lf 1695916)) (node (lf 1008911880453079184) (lf 48933703852041) (lf 1859795) (lf 15034024008))) (node (node (lf 2483200005) (lf 1053937981860438178) (lf 9076798002144061472918) (lf 3162383)) (node (lf 5435957257) (lf 531454995955236886) (lf 486445941139456068) (lf 1835015)) (node (lf 84122774184073) (lf 35738289143840) (lf 8389501035) (lf 125356405981236)) (node (lf 10773348921001831055364) (lf 12175328519692063703106) (lf 16577781975) (lf 17047347326))) (node (node (lf 1237127) (lf 16040468655) (lf 123709622395033) (lf 3277119)) (node (lf 10134659219) (lf 106115288703129) (lf 128108608413863) (lf 13087473688)) (node (lf 1302559) (lf 581699) (lf 7449960551) (lf 12885450816)) (node (lf 125905692565637) (lf 1712333) (lf 2056411) (lf 125905692565637))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 69825364451415) (lf 3342673)) (node (lf 99516071190661) (lf 8389107765) (lf 7047274537) (lf 109962437656616)) (node (lf 1318945) (lf 125907571875973) (lf 59380607877168) (lf 1695939)) (node (lf 100617059377319) (lf 5436448841) (lf 141304358985951) (lf 100617059377319)))) (node (node (node (lf 1204357) (lf 8560118009301034123428) (lf 1761367) (lf 3252619)) (node (lf 9961593105864873607174) (lf 12349513892) (lf 6778806307) (lf 12886007872)) (node (lf 118209782161559) (lf 140200686117023) (lf 128108407095464) (lf 15436447846)) (node (lf 11476967587) (lf 3837319124235667931144) (lf 974951) (lf 139651399532616))) (node (node (lf 10000375941) (lf 8707655931444491223180) (lf 48934106505241) (lf 3326223)) (node (lf 9731940489) (lf 855785096552431766) (lf 130307497435301) (lf 15435874311)) (node (lf 6789122479188201341064) (lf 106115691389089) (lf 8389501005) (lf 105565330604086)) (node (lf 125905424130211) (lf 1925325) (lf 8523849851) (lf 138552827412566))) (node (node (lf 22541129293829) (lf 12819226791) (lf 2056411) (lf 3227973)) (node (lf 945840594210685075) (lf 864792845495894168) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 4228112407) (lf 1630403) (lf 8523735087) (lf 13893107776)) (node (lf 1368103) (lf 1941709) (lf 8389607484) (lf 1368103))) (node (node (lf 110512261111941) (lf 97318390276241) (lf 123710025195735) (lf 3244397)) (node (lf 810731505810817156) (lf 69823350956087) (lf 860261) (lf 15033761832)) (node (lf 2214797329) (lf 8412634141899923931268) (lf 1007715) (lf 1835203)) (node (lf 6715398561535624495238) (lf 123709085524113) (lf 9445881521099733975230) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 8560118009301034107016) (lf 4353854988144777773078) (lf 3326211)) (node (lf 1302663) (lf 101167217803412) (lf 15504023779) (lf 13422362631)) (node (lf 7896026205551422750854) (lf 17114325167) (lf 15906726059) (lf 105565196386356)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 8523800663) (lf 1835215))) (node (node (lf 13221798021) (lf 3288719399) (lf 14564384969) (lf 3178789)) (node (lf 11879456905) (lf 1107989974220062870) (lf 1062975421309026468) (lf 17046683655)) (node (lf 7969822190145161576584) (lf 869299194036617376) (lf 130307900350637) (lf 12214460470)) (node (lf 99517413531813) (lf 1925315) (lf 17114833147) (lf 16913268860))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 16980386011) (lf 3342663)) (node (lf 3556941843) (lf 12752076954) (lf 9076870067985174806694) (lf 138548666662936)) (node (lf 10805829783) (lf 55530505183301) (lf 1076488969238724782) (lf 126456722931776)) (node (lf 56628540153895) (lf 663631) (lf 2089087) (lf 56628540153895))) (node (node (lf 6198790635083801870468) (lf 3691421747) (lf 140202699612375) (lf 3219847)) (node (lf 30238650343447) (lf 69823216672799) (lf 7047258153) (lf 139649252048936)) (node (lf 106113677910169) (lf 98531217785703672605851654) (lf 811059) (lf 15436636262)) (node (lf 26940786647049) (lf 5839151123) (lf 141304359002337) (lf 26940786647049)))) (node (node (node (lf 873787397950718084) (lf 15772000427) (lf 9076798002144061571270) (lf 3227913)) (node (lf 927837191354318982) (lf 34638307581975) (lf 15504007331) (lf 1105999)) (node (lf 396334361072549908) (lf 9371810785588483047582) (lf 15772442795) (lf 12080242740)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 7986667575) (lf 15436734566))) (node (node (lf 188423) (lf 7449468967) (lf 119311441666201) (lf 3227943)) (node (lf 14027202705) (lf 106115288719529) (lf 4353927054535982596134) (lf 98966247473176)) (node (lf 119857371898002) (lf 9445602264933327044768) (lf 130307497500845) (lf 125356540198966)) (node (lf 125906229469349) (lf 5436448837) (lf 17114816747) (lf 139653278580836))) (node (node (lf 79790579942186610048679940) (lf 4362477609) (lf 16980385997) (lf 3260747)) (node (lf 3556941829) (lf 137451705548954) (lf 57731273498697) (lf 100066832859176)) (node (lf 14966579355) (lf 13758963909) (lf 7315529777) (lf 13423370312)) (node (lf 88859811084653856798556166) (lf 1712335) (lf 572024230805094462) (lf 88859811084653856798556166))) (node (node (lf 112711552868493) (lf 3691405331) (lf 141302345490649) (lf 11275395112)) (node (lf 47832447049751) (lf 12953575607) (lf 7047028777) (lf 1409091)) (node (lf 123705863905425) (lf 8486430125394151096454) (lf 2023651) (lf 17047249022)) (node (lf 468400752277356552) (lf 14698602707) (lf 141304291885280) (lf 468400752277356552))))) (node (node (node (node (lf 548899) (lf 128104984289445) (lf 14161584277) (lf 3187075)) (node (lf 647185) (lf 29140413874196) (lf 9445746397715736690848) (lf 12214255623)) (node (lf 100615582834835) (lf 106115691372703) (lf 128108541542600) (lf 14362706006)) (node (lf 1335331) (lf 3837319128084159971396) (lf 137455464104146) (lf 125357748158536))) (node (node (lf 4630683653) (lf 130304007577771) (lf 9076798001593970114710) (lf 3211535)) (node (lf 3288604689) (lf 531458844581478422) (lf 486445941139456036) (lf 1835143)) (node (lf 88520954929289) (lf 35738289045536) (lf 68726792478821) (lf 126455917625396)) (node (lf 10773348927598900822020) (lf 1695949) (lf 16577781943) (lf 15034138710))) (node (node (lf 1368199) (lf 11745452199) (lf 1794139) (lf 3326271)) (node (lf 10403094675) (lf 101716973658265) (lf 131407143526567) (lf 109961363914776)) (node (lf 2214846487) (lf 680003) (lf 8523735147) (lf 13087801408)) (node (lf 125906229436549) (lf 1679557) (lf 2072701) (lf 125906229436549))) (node (node (lf 110510650499205) (lf 106114751783085) (lf 69825364451359) (lf 3277151)) (node (lf 10268876933) (lf 1564735) (lf 7047274569) (lf 11274936360)) (node (lf 2214846489) (lf 15369609413) (lf 1007735) (lf 14362001475)) (node (lf 127005875314855) (lf 5436448785) (lf 140204578693311) (lf 127005875314855)))) (node (node (node (lf 1335429) (lf 8560081976655523119240) (lf 52232641470487) (lf 3260675)) (node (lf 1302673) (lf 12349513876) (lf 7181492323) (lf 1597447)) (node (lf 118209782145171) (lf 12819292335) (lf 16040960235) (lf 16912842876)) (node (lf 11476983971) (lf 3837319128084159971336) (lf 974935) (lf 14362001487))) (node (node (lf 11074117765) (lf 1062946280693907596) (lf 5973401625) (lf 3211543)) (node (lf 10805715085) (lf 1107989974287311014) (lf 1062977070778040516) (lf 15436144742)) (node (lf 7969714099905612644488) (lf 141300197744825) (lf 68726792429645) (lf 12214362166)) (node (lf 99517413499043) (lf 1794255) (lf 8389615723) (lf 139652339056726))) (node (node (lf 22541666164741) (lf 16040452263) (lf 1794203) (lf 3342661)) (node (lf 1220629) (lf 864792845361676440) (lf 8781695141208057757862) (lf 15033630744)) (node (lf 6375596055) (lf 1728707) (lf 69826438324327) (lf 117660629778496)) (node (lf 30239321546787) (lf 1679501) (lf 68727664902204) (lf 30239321546787))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 140202833862875) (lf 3285391)) (node (lf 1237015) (lf 69823350956079) (lf 7047258185) (lf 125355600674856)) (node (lf 4362346521) (lf 1630279) (lf 1007699) (lf 15301640259)) (node (lf 8486285992611741450374) (lf 941365585509941392) (lf 9445881521099197104318) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 96218878664867) (lf 4353827965996922093590) (lf 3350935)) (node (lf 1433759) (lf 1499191) (lf 15772459235) (lf 13422878792)) (node (lf 1253401) (lf 17114325151) (lf 16040943843) (lf 12080144436)) (node (lf 55528088969251) (lf 7969930299079227113608) (lf 8523800631) (lf 15301640271))) (node (node (lf 7231862348606289805445) (lf 4228259887) (lf 14564384921) (lf 3227941)) (node (lf 14026940553) (lf 106115288719541) (lf 1062977070777794724) (lf 17046757502)) (node (lf 7969822190145161560200) (lf 1153027620231119024) (lf 139104127639725) (lf 13893025846)) (node (lf 95119098552453) (lf 1925339) (lf 16980599019) (lf 17047486590))) (node (node (lf 40133852274697) (lf 3288719401) (lf 2072795) (lf 3162443)) (node (lf 1677893637) (lf 16778772650) (lf 1908841) (lf 139648178307096)) (node (lf 12819112095) (lf 55530236715013) (lf 1144045712696787118) (lf 138551351017536)) (node (lf 56628540137507) (lf 647239) (lf 69827243663455) (lf 56628540137507))) (node (node (lf 7379382255801213173892) (lf 3557187619) (lf 9371950412022486253726) (lf 10200743943)) (node (lf 47830836387863) (lf 11732417495893667069982) (lf 860233) (lf 12081004596)) (node (lf 123705863954585) (lf 98531217821735768159698950) (lf 679987) (lf 16912449603)) (node (lf 468400752277372964) (lf 1761491) (lf 141304359002305) (lf 468400752277372964)))) (node (node (node (lf 1089541) (lf 11745452195) (lf 8191327264458147414166) (lf 3293449)) (node (lf 1187857) (lf 279253416822489110) (lf 15772442787) (lf 1695879)) (node (lf 396330512580509704) (lf 1581121) (lf 9224444023324234498218) (lf 13893009460)) (node (lf 55528088969221) (lf 647245) (lf 17114783975) (lf 16912449615))) (node (node (lf 319495) (lf 7449600047) (lf 15101272265) (lf 3309863)) (node (lf 7674638256168252833928) (lf 106115288719513) (lf 4353900032388126785574) (lf 100065759117336)) (node (lf 4093861909) (lf 1153027619828400288) (lf 139104127393965) (lf 126456051843126)) (node (lf 125905424130181) (lf 7315529805) (lf 17114816731) (lf 138553901154406))) (node (node (lf 79791760533807327459983364) (lf 3288670225) (lf 2072781) (lf 3342667)) (node (lf 99516071190675) (lf 4362575925) (lf 57731273498665) (lf 105564391079976)) (node (lf 12819095703) (lf 125907840344261) (lf 60480388137040) (lf 647235)) (node (lf 96218610196643) (lf 1695943) (lf 572024230804963390) (lf 96218610196643))) (node (node (lf 112159850864772) (lf 1482805) (lf 141302345490641) (lf 1409031)) (node (lf 84022336846697872777953286) (lf 12953575599) (lf 128108608659657) (lf 1597612)) (node (lf 123708011454617) (lf 8486466157489704943750) (lf 2023635) (lf 13422420040)) (node (lf 92919941079177) (lf 14430134419) (lf 141304291885248) (lf 92919941079177))))) (node (node (node (node (lf 9518817198302440767492) (lf 128105521225897) (lf 1613973) (lf 3195139)) (node (lf 647199) (lf 32988905898004) (lf 1859683) (lf 12214919222)) (node (lf 118207768879251) (lf 140200686117047) (lf 128108541542568) (lf 1835180)) (node (lf 2617548835) (lf 3246987285079943315464) (lf 2023543) (lf 126457259802696))) (node (node (lf 4630814725) (lf 792728653582860428) (lf 1777753) (lf 3244303)) (node (lf 5436088337) (lf 105015777091751) (lf 468429893160960036) (lf 15301640199)) (node (lf 119307280507017) (lf 35738154827808) (lf 8389501029) (lf 138550545711156)) (node (lf 95119098552483) (lf 1679555) (lf 16577650871) (lf 125358687682646))) (node (node (lf 1630343) (lf 12819226795) (lf 549490837693284378) (lf 3350935)) (node (lf 10403111059) (lf 106115288604825) (lf 131407143297191) (lf 10201194520)) (node (lf 4228128799) (lf 811075) (lf 8523735143) (lf 109964048269376)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 8389607532) (lf 8412490009117514285188))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 69825364418591) (lf 3318163)) (node (lf 12147957909) (lf 35738356211759) (lf 7047274537) (lf 13892911144)) (node (lf 4362346527) (lf 125907840311429) (lf 974947) (lf 14362894422)) (node (lf 127005875298467) (lf 5436416017) (lf 9445881521099734106334) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 8560118005452542083208) (lf 52232641372183) (lf 3285391)) (node (lf 1433745) (lf 101167217803412) (lf 6913024035) (lf 1105987)) (node (lf 6715326495144419672198) (lf 12819292319) (lf 15906726115) (lf 17047060606)) (node (lf 1017906985415508131) (lf 3837319128084159954952) (lf 974903) (lf 14362992726))) (node (node (lf 13221601413) (lf 1062944631225090188) (lf 5973286937) (lf 3227927)) (node (lf 14026940557) (lf 1107989974287310998) (lf 1062977070778040484) (lf 16912449543)) (node (lf 7969822190145161576596) (lf 141300197744817) (lf 13429788191944845590604) (lf 13087719478)) (node (lf 125905692565667) (lf 1925327) (lf 8389615707) (lf 15302656100))) (node (node (lf 40133852209157) (lf 16040583343) (lf 14967070875) (lf 3211591)) (node (lf 1677893651) (lf 12819194011) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 6375858207) (lf 1859779) (lf 69826438291503) (lf 15033958464)) (node (lf 30239724216359) (lf 15906480269) (lf 8389492796) (lf 30239724216359))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 140202833862871) (lf 3252619)) (node (lf 30238247673875) (lf 69823350956063) (lf 7047258153) (lf 126455112319016)) (node (lf 4362346513) (lf 56630687899719) (lf 1007667) (lf 15302418532)) (node (lf 1384489) (lf 1728595) (lf 9445881518900173848766) (lf 1384489)))) (node (node (node (lf 1597587) (lf 11745468587) (lf 4353854988144777674774) (lf 3178761)) (node (lf 1695903) (lf 34638307680279) (lf 15369789603) (lf 647175)) (node (lf 13745439023113) (lf 140200551833775) (lf 16846282987) (lf 13087703092)) (node (lf 55528894275619) (lf 8560226109437932765320) (lf 7986798679) (lf 15302516836))) (node (node (lf 1105927) (lf 7449485359) (lf 123709622509769) (lf 3309861)) (node (lf 11879587985) (lf 101717107974313) (lf 1892455) (lf 92369177608216)) (node (lf 10671579283) (lf 1153027620231119008) (lf 139104127590605) (lf 117659958689846)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 16980599003) (lf 126459138850916))) (node (node (lf 40134926016521) (lf 4362477615) (lf 1843405) (lf 3195211)) (node (lf 3556974613) (lf 16778772634) (lf 7047274597) (lf 11544100904)) (node (lf 10671579287) (lf 11953832472922519257092) (lf 1144045712428351662) (lf 139650862661696)) (node (lf 56628540203047) (lf 778319) (lf 69826438225983) (lf 56628540203047))) (node (node (lf 1207006482650996740) (lf 3557187603) (lf 17248821471) (lf 10201653272)) (node (lf 47832447000599) (lf 11732696719620923834398) (lf 860201) (lf 12215222326)) (node (lf 123708011454623) (lf 127008023060679) (lf 549504032302579762) (lf 16913031292)) (node (lf 468396903785332744) (lf 1794259) (lf 141304358772929) (lf 468396903785332744)))) (node (node (node (lf 1409359877) (lf 15772016811) (lf 9076798002144061571222) (lf 3326217)) (node (lf 2214731785) (lf 531458844581576742) (lf 1876069) (lf 14362001415)) (node (lf 396334361072549896) (lf 35738356260913) (lf 1941613) (lf 117659824472116)) (node (lf 55528894275589) (lf 745551) (lf 17114783959) (lf 16913129596))) (node (node (lf 581639) (lf 11879702695) (lf 15101272217) (lf 3326247)) (node (lf 1204243) (lf 101717107875993) (lf 4353927054535982366758) (lf 105563317338136)) (node (lf 4093911061) (lf 1597507) (lf 1135037413930598604) (lf 138550679928886)) (node (lf 99517413499013) (lf 7315497029) (lf 2089211) (lf 139653412798566))) (node (node (lf 79791760605864921497911300) (lf 4362477585) (lf 138553499271372) (lf 3211601)) (node (lf 10268876947) (lf 68723839311925) (lf 860263) (lf 11274838056)) (node (lf 14966579351) (lf 15369576645) (lf 60480388137008) (lf 1695811)) (node (lf 100616656707747) (lf 1827023) (lf 572024230268092478) (lf 100616656707747))) (node (node (lf 112161729937549) (lf 33538661720085) (lf 17248821457) (lf 1409159)) (node (lf 84023517438318590189256710) (lf 12953575583) (lf 128108608659625) (lf 13423181896)) (node (lf 123708011454609) (lf 1646665) (lf 2056419) (lf 13893173320)) (node (lf 97318121824393) (lf 14698569875) (lf 141304291655872) (lf 97318121824393))))) (node (node (node (node (lf 1106053) (lf 6789194545579406164104) (lf 118761350267028) (lf 3227907)) (node (lf 647215) (lf 101716973625493) (lf 6913040483) (lf 12885426183)) (node (lf 100615985504407) (lf 140200686117039) (lf 128108541313192) (lf 15302230116)) (node (lf 11208532131) (lf 3837283095438648967176) (lf 1040503) (lf 138551887888456))) (node (node (lf 11074084997) (lf 1062946280693907620) (lf 5973401673) (lf 3260687)) (node (lf 5436219409) (lf 105015642742935) (lf 486445941139210276) (lf 15301927012)) (node (lf 119307280490633) (lf 106115691389105) (lf 7315693645) (lf 139650057355316)) (node (lf 99517145063587) (lf 1794253) (lf 2056315) (lf 126458199326806))) (node (node (lf 1122313) (lf 16040452267) (lf 1827035) (lf 3178821)) (node (lf 14161240211) (lf 833265998702641304) (lf 9076870068535266394310) (lf 13892780056)) (node (lf 4228112411) (lf 1614019) (lf 7449927727) (lf 12885549120)) (node (lf 8412526037914533249156) (lf 13758931085) (lf 68727664902204) (lf 8412526037914533249156))) (node (node (lf 110511187370117) (lf 106114751766697) (lf 12913148743045081579550) (lf 3342691)) (node (lf 12147925125) (lf 35738356211743) (lf 57731273269289) (lf 117659019165736)) (node (lf 35736342749209) (lf 15369543813) (lf 974899) (lf 1835075)) (node (lf 127005875364007) (lf 12396576851988690042896) (lf 9445881521099734106302) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 8560118009301034123400) (lf 4353854988144777773126) (lf 3293443)) (node (lf 1695889) (lf 12148048020) (lf 106993846205060452603936802) (lf 1597575)) (node (lf 7895918115861830975622) (lf 17114325175) (lf 16846266603) (lf 100067638165556)) (node (lf 1351717) (lf 128107132035269) (lf 8523800679) (lf 1835087))) (node (node (lf 11074183301) (lf 1062946280693858444) (lf 15101272279) (lf 3277079)) (node (lf 10805715081) (lf 1107986675685179542) (lf 1044961022799544484) (lf 16912539772)) (node (lf 7969822186296669536392) (lf 141300197744801) (lf 139104127639781) (lf 109963377180726)) (node (lf 125906229436579) (lf 1794243) (lf 8523833435) (lf 15436873830))) (node (node (lf 40134925950981) (lf 1450033) (lf 1843419) (lf 3227975)) (node (lf 29138736029715) (lf 16845725851) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 10805829787) (lf 1613893) (lf 140203773485287) (lf 125357211287616)) (node (lf 56628003282983) (lf 1695823) (lf 140754468946156) (lf 56628003282983))) (node (node (lf 110512261243017) (lf 797232803100295312) (lf 140202833862815) (lf 3187075)) (node (lf 47830433718291) (lf 69823216672815) (lf 7047258185) (lf 138549740404776)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 811091) (lf 15435874371)) (node (lf 26940786663461) (lf 6107619411) (lf 9408965512754617893054) (lf 26940786663461)))) (node (node (node (lf 1597603) (lf 11611234467) (lf 135804653068439) (lf 3211529)) (node (lf 1695919) (lf 30239992635415) (lf 15772475619) (lf 1695751)) (node (lf 144128933447761928) (lf 140200551833759) (lf 16040943787) (lf 109963242962996)) (node (lf 29139809902597) (lf 8560262138234951729288) (lf 7986798647) (lf 15435874383))) (node (node (lf 73735) (lf 4228243495) (lf 123709622509721) (lf 3211559)) (node (lf 14027071633) (lf 101717107974297) (lf 4353927054535982596166) (lf 11543969816)) (node (lf 14698111123) (lf 1153027620231053472) (lf 139104127590573) (lf 15033876534)) (node (lf 99517145063557) (lf 1679437) (lf 2072827) (lf 138553766936676))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 2072801) (lf 3244363)) (node (lf 29138736029701) (lf 16778608794) (lf 7047274597) (lf 98967321215016)) (node (lf 12819095707) (lf 11953940561512599404548) (lf 7449976881) (lf 13422362691)) (node (lf 88858040197222780681601030) (lf 909391) (lf 572024230805094494) (lf 88858040197222780681601030))) (node (node (lf 95117487743109) (lf 3691405347) (lf 15101321377) (lf 11274616839)) (node (lf 47832446984211) (lf 11732696719070564040734) (lf 7047028777) (lf 12886310976)) (node (lf 106113677861009) (lf 7896134315035445444742) (lf 2056439) (lf 17046683715)) (node (lf 468400752277372936) (lf 1728659) (lf 141304224555201) (lf 468400752277372936)))) (node (node (node (lf 2483101701) (lf 15771984035) (lf 9076770979996205891734) (lf 3178765)) (node (lf 3288473609) (lf 531458844581576726) (lf 59930162274341) (lf 14362402902)) (node (lf 396334361072533512) (lf 35738289143856) (lf 7315742821) (lf 15033860148)) (node (lf 10773132748219717271556) (lf 876623) (lf 17114783927) (lf 17046683727))) (node (node (lf 1122439) (lf 12819243183) (lf 14564270233) (lf 3178801)) (node (lf 1543675923) (lf 106115288703145) (lf 135805726957799) (lf 10201096216)) (node (lf 32987496529932) (lf 565315) (lf 1957999) (lf 139650191573046)) (node (lf 125906229502117) (lf 14027432133) (lf 2056427) (lf 139654889193596))) (node (node (lf 84122371432581) (lf 11215908654132681310224) (lf 1826911) (lf 3244369)) (node (lf 12147925139) (lf 8389140541) (lf 7047274569) (lf 13087604776)) (node (lf 14966841503) (lf 13490495621) (lf 60480119504944) (lf 1597519)) (node (lf 127004935774371) (lf 1958095) (lf 572022031244836926) (lf 127004935774371))) (node (node (lf 112161729912964) (lf 32988906012708) (lf 17248821409) (lf 12080021511)) (node (lf 84023517546408279781031942) (lf 17114341567) (lf 128108608430249) (lf 1409103)) (node (lf 1008894837821472912) (lf 44535120453641) (lf 2056403) (lf 117661166649416)) (node (lf 101716168335497) (lf 1777875) (lf 141304157438144) (lf 101716168335497))))))
set_option maxRecDepth 524288 in
private def p2470950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1445d486b8b8221aa404c34d1011017601b805c8f87165c3e14067887e019a445c533111521c626b887090db0d244364181816e0602410c2b91041075e01d81d681f700e407d41d980760762247c345091d119e1ea846686af0cfc1ab4355867e0d5202dc03700b5016601b805886e700f41b94371807a0dc21b7c03d06dd0f9e1e883e681ff00e407f40fd807203f21f5c30f124d09061ef824080e300fc0384073807e01ca1ecc3d907d5043e020810e82230104088410d808204320f5c04303d515461ef855083d3010c0f44369868e0da22a9c3df0aa515561ef855488e70f74239437b86920dea1bbc34906ed0de61a483788fdb01043f649318a8a24be24384b8925b158c2e4492b860a17d419c49298b420dd426348bd86ea22f2313c627011121be002886f0c55249e2cf89258b7a17ba491c5d90aba094c2eb855d029a096c320c64105e5248607a82a0923f15e425846058c0a001248ec061040d246e2a285d8923307440fa4917868a15d211fc0b5047d24562b884a28c0300140d086010cde18c2240c4810561244e10b82d290af1bdc15d82930b4a042442b44498892111c2f4491185c2235a487c1090835243604c890b8082010c15449098b7e086416949078b521712482c5250b8914462df851105a5240e17f85ea9203119423087fc91ff153c2f348ef8bea23ba42fc2e3053d05662fa85bd02b2217a210c1d10a8a12f220dc41b0af6108247ec2e111b523ee0758047025523e6129825b05eb0bd4320c6410111189e335862691ef103425d48998b0e226247ac1990e0d23ce2c5858d0e6923c6138829c91df0bfc19b48ed84e21f4a475c491095923a6170828091cf066414148e5820a1072471c1b5092212ba425c2ad0556041c42548958b0e2252180c3030602026240fc26d103d0c5e18a83170131238608481308bdb01ac05d45eb8bda15dc2f548df90ca09fa46ec5670501236e2d485c8844b069410b822491b3085c0c648d790ca0a0246ac5a90bb5234e337860100091926336864891a30b842e648cf81ea046a466c06f041d232e07584128c3319b430c48238572208a464c26706650f2e1e5807a8cb70b743aa43a18cb60e82463c3f3080d231606a82809187066427681f8849309c41504153855e0ab412481529183160426848bf8aee0aaa45ec06f072d22ee245848d0f9122e607880ed0c1122de0cc87ca916b0d3c459c51d09611fee0ee87fa916303d42cc829e915f0db425d463f84d6098c04c425f84be18fc04448ad81ea0462311c623011122ae24384b69153066406a8282914f078c15548a583561c32451c1b911430afc144489f837e0a3a44ec1b10e19226e08582ae9133163439f46578cae0e8244bc057023d22562c487bc9127042415e82ac9123048c103488f83ba0aaa32cc363096118361d0860d0cb1223602b842d0235222e10c822c9113042415747d78b2e1f5a443c03900760a82442c1d109ce07d2441c2f905a92206061887f889604e20acc5bd0b360b4c16a821902b215442f542f781120bdc320c6270cd6190243ec5250b8d21ee248835d09f612ba43cc1bb06ce12ba43bc3f9083121d6083809890e70ba418f465381c6101a033c06706be0e5a120c0b504820262301c6030ca60e82438c487094521be338860490db0dec27f837690d70b5422685ee90d316a42e345df871202841c145dd8bbe158c2ee48678ace15b42ed418182a2060242cc26710b121962b685c890c30854430486386ba12aa3fcc5f30ff1195632a83a090c30c2c169485f88de17a242ec59f0559216e236859d0bd121660d28206904f16dc2de87be85f70bec41348578dea213437b4855861e0ab2429c1e106160aa2428c30706120262427c20f030e0842426c2f90559212e0f0809890930b743684847842e089a422c2e305a9210e0d4820c908306ac147483f83560a2241ec59f062e0ab241dc1e3041913161ba85a1083d120626285ee830312040c04839855a20de2bb82d4906b06c4144483386ba12ba418c1dd055d20be182859f0bcd20b624384d7094920ae00c834706920e5a414c7cb0e6d0f361128227079a01ea413c2fd0131208e0f08822904b0774154423f847e054e0a9809890470c04154482184ca0784107481f84ca026240ec1a70511206e17f82d490330d74258481782f604aa404c581092a2024203481585be1732409c59d0839204606f8806901f036c145480d8a6e173a405c43f01ba04ba404c0dd0031201e1fb80c8900b17c43a648038e9e05ec3d6480182b204e23ffc0e505151ff604483a10c4619c432a47fb85560abc0ad810e8ff316c42e747f787e6107a3fac0df05151fce2db85828fe30fdc2c147ef892213f426447ed82aa031408647eb82d60c923f4c45f0bad1f9e1f9841c8fcb074425c47e388561dfa3f0c3f308311f7e0dc828880bb022402e86210cde18523eec597097215c415047db8a3a1732314c6510c27022430986288fb30b742e445cb8a3a172a3ebc1d105391f561f984228f8b165c3e247d3833209fa1fec3fd0b051f4600480130389182600280890c0a19c43114607800a182430347cf84e20a023e6c0eb053d1f2e13882828f9300141d086070cda195a31fc6210cde18fa3e3c18904420ec61d880188f8b074425c857105391f0e0ea854709711f0627484dd0f69) (ReplayFast.packedGroup 6 0x16b43b64a1584e222c2509c08d00e51db6294876c82bb07340e58608821b05740864a0f8b2e03d4214836d141d284613b8622941f0a84506c5730825282e13b82a094130ba42c988f083df09c40f7831e940f15ec2034a058b5a17220f7c29d03de09fa501c5690941280606a828493ff188c30786050d5e033c1404915922a09fa4fec151055902de05b839293f7066425349f984b227de276819903e527d60c7828493e7032c14249f188c216442a285d693cf13844f349ed8a4227b24f7c2550eda1ff44f6c5ab0b8d27ae0e484bc93d301541f289e493cf151c2af49e589be0db41c544d589aa163c2a288aa9263135449849e381ca06fc14649e18ad217124efc0e5051927761a784a093b715a42e449d98b46079415849d7831e0a3a4eac41f08320574060810c93a70b6c19049d1923615a425b49cf8926071a4e6c36d0979254e17582550645147e28f8952939703ac20d49c9849e081a4e3c56f096d271624b858293870d7c32949c186da12da4dfc6110c9526f61838550937709b419d492183a224823fdc2b50ff526e6174891a936f096427b43b1835a07041d849b5892213324d9c43f080d26c6150829d0c16052431780fc935f1814326836e9357090c4d549ad833a0a0a4d5c18b044126a61e18692934f012c069811e934b15b42ec487585760c0415582ad03ce21d24d1c21f031903be07980ef0c1109de13b82790c092686072828e933f0d74257899d8b02101a4cdc1c30ccd1fae12c87ea93330cd419d826b10a1265e2b784ba92f70f5c1e98485092225ec3cb4995892612c24c9c25105d60c7a0b7c16f0649264602b838890bb0c1442e498f80ae0e2a4c6c5290b89045608a81f4910f221c341496b87a20f5c2ad4489891225aa4c5c49109f612b24c4c7930ed61a943fe4987853a198c14f498582de183a4c1c49509612606025819b03f125fe0b3832092fb07e40c281f692f7162425b49798f3a005c00680150d11206e2da85b30d8e003440d49778b6616d449a497580a205a408f49738de614ec299893692e31634387496f84b21bda4b6c2f105de188a4b5c193094525a6159828892cf052408c481b8d8e16cc2da881a92cb07cc00f81f692c7015c0fa4961807200dc08e495f85660a2a4aec5f30bee1eca402c8050ea9256e1e883d70abd25661a5834d0b05127e1298237047607cc24f855c90df1eb40df870481ff21bc07f495787ae0f542eb49178686245a4a8c6e512a125560de829092a7149c32b4951801a005c00a866a929f15142c785d6929b0cec19a83030c7d24d63a48934929713443cc4949807200dc08d494785d60bb430749378e3624da4a2c1f903ee063c0e4828d055e032c075811a9287142c2a849418e66005c00680150d09131e0df82888497131c266824b0aa5246e2c7891a927f183c3128370927b02b4114493b890e12ea27bc05709ee07e2460c8c108452436006890c9273014412d81f8926f005c00a800d0cf924d600b8015001a1a02499c41b083a01141fc83fb002e0d2a493c45f06d6106a486c015002e199a436c2590645206e00b80150ce9198e0e6881a88cf198c233481b839622e2314c3d30c520dca137c08b04dd1f8e2cd854f098d1de60aa80c502211dd63d681950ee31d9c3c786a10c111db612a85210ff907fe0e482a101d604ac0ff812c8ed309a4130890c8ecb085c0d281dd031a15e415782ab020e0c2c04c806b04d2081a3b0c0dd02060404094885300d602623acc2f905761d7c19882630c7e041c3ac475f84ce0b14198475985520ab42bb85a305a6085c0f5474392120052396c675085619e238ac6d3085a1e22166c2cd065a08aa37dc6fb0fc61b0a37dc427085a1b2236fc6cb085a1e02360c41b083a16841bc46b38926160a357c27304ea181a353c30f0d4716f416940bb80c202ea34fc5bd10351a6629286ea82030fdc08081350191112e22585c105ad1a4e2bf8406899f09c414f44cb899615e4267468f826e0eba346c215042e195404c468b805a01ea318c8d30c0e18c432b852b0341056604a815880331a8c00c46898d5e1cb233ac6750d811a1634287148d031a2437d467d8d021b7a33cc69f0d1519c635586708cdf1a9c337466d8d6619b2335c6790cd5199e33e86668ccb1a4c332464f87b621b21dac69b0769191634c864e806b00d43224349808a0d2219ec68d06790dee1ed837a86ef0f6c1bb437987b60de232ac69b0ca90dce1e9837286e30f4c1b8436f87a60dba1b9c34106e50dc61a0837086df0d041b743b58d1e0ed200bc0170769003600683b4802b00541da40198ed20062396c77500311b0636080188e2b1cb400c46fb8e86006236fc71500311a2e3b280188ce31dc400c466f8eda0062336c779003119ae36f80188ccf1bec00c46658eb2006232ac7610031193e3af80188c8b1a2c00c43af875e00621a4c34900310cf619e801886970d2c00c43a5874a00621a3c34700310d361a680188c23191430846438c8a190a31ec6450c791876322861c800b1994002461b8cca186a305c66b0c1518e633686388c6719b4319462d8cda18b2312c66d0c9d188633886548c0b19c430240898cde0222247c667091d022631080888c1f189404440058c1e0012305c60b00091846308800482b30bfc0ac48f984b223e2425c2bd109522e601c88b89177)) (q (ReplayFast.packedGroup 6 0xbc4490c15d05410eb657c85250f2a124425a85210a5213d43d085a90b0e1d7434b83db075a0f7c268824b039213ec3be842d00ae07dc12d82530aae15642ec85d70716053448086288fab0f741ef83eb0e6616341388aef05c617bc2ce859b0f1a24843cc42cf8e022be436382cf0b4e088438d87d5049e089c28e89ee8fab2be42de82cf0afa023c3ea822d1596149457b879495972be42d389ef85c2171a3eacaf909ea1e842bb857d0b860f6c1d683a30a3a14f42ae85450f322b5c12581c909f62b540fb42218d8e1f541108af909ea16f43d085870aee15fc3ae83db079e0eac04a83dd0272220406280c30e92108c147895f0f1a063c39980f512960a8414d81f505e20bbc508422195f213d41d58097012a0eb416981390026030c110889f0f2a1494147818f1595220616f87ea8fab1b1c17187d50e9209640b583228fab1b1c17c87ed05f20bfc44c87a105c62be42d484f50bb2152446a873315de1d741e780950faa1e342328a111102241c147818f0aae07e23eacaf90b52246c3cc83db07ba1f52111c22305a51e7622b879c93170b043ff41e9812e262c27d81ad03d227ba57dc0d50d8d24c60e8893094cf0aac53382a895272a4c1424af98f3a115c3c84af78d1612c257ac1af03862bce1fb834a95e3062c0f44aef918222c43c64aed81d61052492c3dd07be2492575c103055d2ba634682d695cf073c0fb4ae58b6e173a32ac1c1035a1952571c8db0f412b8656285c89547093c5514adf81ca2b7615b828a95b7074414d4ad9836600a4117494b8aee15f41ed83df039207444a54ad787b60f7c2be857709a12b5602b877c91830f6c1ee83df0fae0a7414f8799039203ac4604ad38d2e0f3c3204ad1835606f432a4acf846207d2561c3db07ba10942158ac2959b04244264acb93c2128a564c51d120d2b1e0cc81f4958b0f741ef85a907d61e82561c78d158316943f04abf856a20d255ec0bf0541249617189248633174418c4abb88361e3255cc28f01be039c32a490387ba0f7c4814ab784f203b41504ab5920e1e823eac5a10fa923062d088c0849b09342aa4ab382b6298404c4ab18a4a1ce2151c7b503321c8a14dc2a30ace0a6a557c24f063d2ab62c8871c955715c42b2829c9553181432e83e6954f0fcc2c14aa585ba1ca224cc1df09312a8e171831e95430b744344a9f85ba173232cc1ad0a72196254ec2590dd12a6e2988539002d2a6648d8722952f149425343c98792173a54ac45308b62502549c0d90d5d1a8e17f86a2951f087c5474a9180a20472547c5bf05ad23961fd88e4951b14ac2e64a8b832e06443034a8985760ab2543c539096123660d581bd0d11219e43387d6893312640d288d8950b09c42cb81d1054126a64d48a40950716042554a8189d2157a4dec2c500d604a24d1c5bb13791d8600787608ff700443fd476580221d9224dc49b134527be1ed83df0995248e4ab89228edb09744f7431d863a1db224fc4ed093d284601b8a10937b0ecc4de415d80760572077c03901dd24061ea89008ec30af43b049c78b2a271a524c5bf1491191e19f864693e30b6c50045af8b5e27c23fdc0130ff51d9615e876482b3024c0ac41538086054a522c4fd1489279e12989e6923b09a448e43958a020e5252bc50114ad08462cf82108c5300f4314489b8b4a226a402c95d10091f8e24b87e2921b1c04486410181ba0402520c5bf14811a2e1e3868a8c9f0114327437b808a0dea1bcc04506f100ae2bc802d005612c2122c5770af20914126851a94df1e840068a6e94ff062c0f54a1180a2012c5084a7d81c229ee0db828c8167086416b4071816601c253cc35d080d29de29985ce838b07141474a7583a2283a088c08b00d604440984a73889e115400b4a7186a606742524a6f8f42005c00a866c94db137c1b689c7938e104a535c579095926d60f185a3136929a617c82aa923b06cc48e4a678b4a293a532c5010955298e1b384b10926114c22d800c936b13f44da4377808a0dda039c0b100e60832530c1e106160aaa264c49903be132249dc4d9127522be26c8487115d056e157815b0555297e2de830f0bcd27260c789c894bb0fdc1468a5b834e06dc1a549dd93ba101a1e1c40707860da2021c04100860aba108c1e1062a0aaa030c26900c206cc1084997932e104a1cac06906c20e52527c0c5149d29662c782eb0a9a176252bc0690376084252ac5a91235294e292890694a3163c4984a4f82aa043a526c46b0b7617a2525c8fd0ddd08260f282ae838f002400981c681630824058820c94930ecc28b82d7018a04e2523c2e105b61d4a522c491037606a41a484cc9487096418f4a418b6e17044bc4a3f8a6e1fe251ec2c1101d28ee0cc8275019e0a0a291c5ab0a46171a51cc1c9040d28de081880a8fef04242d284330fed28d629285cc94670b84469c0d511ad21d62d188748c8f234c323835494630b8446f483b857a20ea517c2bd020e04c2516c13302a204ba515c235046212e21c3c38d070e109c1b94a298ae21f4a510c195033a1abc5104a2781a20a02512c27f0ae21292511c1950c0d288614080d10c0927f62b5841084830c142cf8335066627f412049bd888e11244de85e49407280c2e34a1f83a212f250ec271118920f6083883c94370db42074a1984e209fa50bc18504fd1db617385c90b9a) (q (ReplayFast.packedGroup 6 0xe8a3c8c5850fa90e8e3c883a30b0e1bc42c686d90b121bb437785f3105e162c3738585060a16c42f4847107922542481c5bd10b520be2dc882e8f231e442b388e981aa23a23c8c7910746161448185f50b16163422b873d0f520c1442d8a4d0b7211544bc49038f22161c22b87be91eb0bfc42d48e7801a005400b8678918316dc406870c91530054006801700311e463be85bd0f21224e51987ba90fb0d9c1b183b510a3005400b83468f2321442b3879090eb005400b800d0ce121462c585890b0a1ebc3d18491154d20be2a7882e908b12542c1478d86c614e425945658b6217c442543a38746159436d8457108a1bba1d1c5650f1a0e8c2c5874b08da16243a8858507e610bc3f0881306ea03ac3a280d51119212e187885a908b0b7449648278fa61e923efc2dd05011e560e489f88acb158c3ca85650db61f6437745658f2a15943ef88270ea61d3c0cc84f10a4a128a413c7df0f2a159c3d887ad05ba1f4a40fc5670fa61eda3efc58b0b121e342c287af0f4612443eac3f30f4316f42c1479d802e19923ccc2dd104e160a2e5c56309f612442e588628f2b1ba43ca85890f5d1e563c687950f5a1d340cc89f08f2b12442c585b10b0a0e8c553874a8f2322a43d6478d8b0e1df422b87bf07c624b23bec5870f6501160208045083d0906120882e8ed3052408e4743831e1d0a3b2c1c90ec30b8c154475d8ac621f23acc8f50da91d262c084010961043608684188e871474256473384b20c92047c08f15651c6e047881e8e03023c54d46e5811e29ca363c08f14c51a6e04789988d2f023c43a468d811e2532006c08f0019005604780148cb7023c3a14655811e1d8231fc08f0c7d18c604787688c13023c3b24575811e24ca00bc08f002d150e04787588603023c180423f811e08fa18bc08f062d13b60478850891f023c4254153811e054a17dc08f05f50266047809888bb1eec16e875088172a9439e43658a7207041b284b287c7196c3df43df811e24243a1800d12b10f760ca863080e713f42488a4510f201ca1edc56711cd0f3e27684a287570d3c1cb43a385b61faa18ec7a50a6e1c0a0b7c25d02dd0a6e2d28892844702842af422184ba0c92102c7ed05a9023e3c8808f0f39067e15f883481f304245444095857229a2047c08f0b860eac1d1845c811f02543d0808f0e9217d404a87a1011e240c3a440958b52023c3a4809511b6171429282e10f2a1c0438d81b51141025e15c82a8800b001431a819e811f0b7c14d82df0e020c7404a809705861b1c07c8733037208841478205011e14741e742058aee093c102831f14d60b8c11143cf8aee171c434856d0f4216743c688b105c6244c55c431d812a20d404b4221812a088439980f905ba1c6c55f870084430b7c04a80970372088418e824f0e021f6c047431d90e60c7c49287a0811f025404783a3045e2b6403d4095812a1b92110c221053728d43ca42218442025a07cc09701f21e5404a86e5056a1f7a07ccac510f9025e38d8ae307be0f741f58733012e095412e875d0d2e0f3c07c8a190f9e0c74010875d0d2e0f3c19084cf11e202fc0a181e9830a182207cc3df07ba0fac2c68732812f0c7c19282e505ce05b44f6875d0d2e0f3c3098a05059e0e8204ac0950e922be416f877c812b1c043ea80950e362b4404b82171571025e04a871b0caa1ccc0f483db07ba0b4416b82e30afe15dc4a5828905360b0407586c7084603d43c640958caa1ccc1388af90b1a1f540f4869b012a023c38080970d1a0b8c17f87d7053a230426787a10f1a03e42d485db0bb203dc230840b0a8615d41f1801b15d10f8e32a873303962be427a875d0d2e0f3c303861102ba195c12d848f0a560f8c2b0468d83d20b5204bc6550e6609c42c681e909ea07b41ed809707ba0f7c2be857f0aee169c4a585bd054223c43d080eb05c6108c168878d15e213443cc8545129e103425e46558faa07a457c869b012a023c56288450afa27bc3a482f914021c6c17085c70e021474292879505a2195425883670d1928064f78a010e9127be4f78ae115f127be16f8af8908b2be44f7874905be27bc3a4825903d2211418f4a018faa1c04568896893df07a444147d595f21df4170871b01be1c6c3be81e915f20b7c3a48701113e1a7c3ca8a530f411df657c877d0e9207a434f8ae28efb2be412c831f05c607a416a83ad8b4e1722167c5290b9907a61d580950272030c167871b03d208843ca41e995f20b3c38d8095075604e40f483ad05be28f43a443ad946a2be2167c095075604e405e8af90eba1a5c1e783dd07be0b844f68a05059e1e841f5873304e209fc54585cd0a52195a167c8db15f1088644f870083d32be436382210e3607a455a85bd0fa907a6110871b15f21b1c1d682cf03d21f543d043ad831e0b8450041e995f216a42e8870104421c6c3be82cf03d21e641d6891b123f0b8c489477d8d8e0f6c1ee8425158610ac3f68aba875b07b438d8af915f60eb404b81eb0b521e6448d894f029a15142c388e905c61c6c36384f503da15c413884b90e6608dc53382b1059603ac18d811b00a22b4a1d6caf90a4a1e5428e81ed123e29ac1ae850683d32be438085250f2a147436384f50f42161c0f6875d079e0eb42d1891f0b4207a4399834f0f1a1bec3be80f500ae046c08e838d01ae033c052827115de) (ReplayFast.packedGroup 6 0x251a1ffc16502da183a1f1ca8b07450f7e13a8a268217168c16e810b0f610f6e1e9893e87b31c9c39283bf85be236a1d1ca9304fd064e0c98606821716dc229845b07fe042c2c183b5001a005c00a834c8413168c10443998dae0b7437741e78b46079c18582b084830a340db83c2821716cc4e240f981be039c4ac4095808a2ab43934045808a16243d788950b0a02543678a630b1a1f9c39d40458b1a02542c283db008a0efc08588f30d761b642368437073203e416285f502f6120c1e089bb07b103e6085858d01f21ce41df84570e7a102c3ae40f98b1a042c394858507b623cc02286d9077e124427e82db01f21d0c39e40f988da29ac22c854f01f1042e2c283df03c609040858109057a0aba085c58507b60f7c54a809502161b341f186d107461d721f1c3bf048215941ed410b8b0a0f7c1df824107b6078c3f7854f09fa124408543df877e01141ed858b012a161435a86e7021211b421b848080b30e242ef805884830f6c18780950b16090436443bf87be163439b439988720dd403784ff117a1f8c1cc83bf128211c443b43df87b60c3c26083df0212011456a86e887bf13041ed830f0483162c02286e703c60af41ed858515aa223c081867911ba2474381421188a6116c1ef40f988a22502022c2110b1a0114120873c808b0f8c02283db0b0a0c1407c858b04221ea42b185c907c6162c0228211057610742c28acc883b0b843d443e3812a0844368824185c224b2108c3db008a17cc2d8858d0422280418282bb121627c2108c24107b601142f985b10b1a02542c286bb060a20bc10883c907bf003400b8ab484830f6c02285f30b62162c04a88f30d920c1415d890b048101161ef8045083a12441f183de883b10cc04a879487bf01142c580950d9210f4426404587b616342c585850f2201141ef874b0aea1ca21efc58d0f220f7c0228a47149a16141ed841d0aeb11b408484819026106c2bf830f090110762c587a905ba162c2b3882705ba162c47983db0b0a12442e583771536063c381841d0b7216ec2ba441d892210742ba83f50b0515d643e8a8711cd1076248894b0a62079425883670fe219e21efc0450f220f6c2c685850b6217c41ef846d0bca153c20e810908a211644a0441d88da204c1fc8459001a15d21efc04505b6162c1ef881f0f490f7e1ed85f10b62162c4068702808b159c2f087d30e9e06640228a4704fd01163e9879107b616c42c5874b0b1a1ca4084858507e6011420e847108b60c3c42b891307bd207e0cc88f48fa717843e98a470ac6172440f47d3913217843c8858d0ace0b6c46087d30e7123061ed85b10b0a04241f9841d08e2116c4e288a8913317842c587a50332159c2f1c2db04fd178642687910b1a16141ed873707e6194c24881090fee10742c185b90bc2178c56889d9158521362c587a28f2302543c887958d9a02542c686bb03da09ec16586bd07b61614187879505551e662f8880c8f2302542c586c90d7a12442c3858507e61e6404a84c108ae24b4368477d8a6212c2260c0950d950f8e3c883db8b0e0254369858b0f5610cc2c380950da60f6c3be85870b161eac44c81090b0a0fcc23b841c87b70f6c2c380950da6162c3d588990212161415d884c87b7161c2c587ab012a1b4c21985870eaa0254369858b0f562264084858507c623042c387b904b20f6a1f1c4c105c6161c04a86d30b161eac44c81090b0a0f8c460c8490de10f8e2c3875515a623041f18a428983161c04a86d30b161eac44c810915aa1bc421984c095ab0af40f182a88983161c3aa825909821ee41edc587012a1b4c2c587ab113204241ed80cb0256011c46144c19132161c04a86d30b161eac3aa858515a61ecc46087bf1536063c386849102120fcc3fb841d08d22b5426082b08ca70d9c3294ad58f1a12b42988a6e9183161c4604ad38bfa115c2fd42118b760842568c407089221f247fc5b911fd2b2e1b38ac5838212c2561c0dd06912aee0bb8171013101b60368132957316ec23885e4956b005433a4ab385ca095418f4aa5801a005400b866e91bb0af446e47e7821210dc23687e695370b7447ac56704fd23760218317091d210e0ee884291271acc43e484b85c614fc22f85ea80bf017c0994849857a078c15743a390921af2108c4710bd102562c283a31126212c2c4858d012a17d446e8a630e7611b418282b90bd217ac2dc821091bb16342c283a3109602544498a9b11ba2a5447a82e10e7923d62fa85b111e92a6e2c28a9511e5025642583a30b0a226404a8894842308442a84a9583c60c14539c2b9055529ae2d885f10bc92936496873c9097212c46e410b87e610bc236881302161f8443c86e50691252e2a7849709a1212e425858d05b61ca2425ca4711260e8c2c381130b8629342de85f11096252a526c2db0ea927c62f985b10481249e0758926912729342c489f10b1a1cec3be889307460ae418285f311921c22531c5890b161e9a526c9f10b1a293439b47438ac6159c13f87430b8d29361d18585012928062e786f50a662a5204ac1e3012927e62dc86b293e327c43a6494b8b1616244a549f185b623724f7c45b1151237606a88dc933313cc27487829297161447987a70f52078c2d8830f12960b524a6c1e10131252e52782b09267116c492c45314dd240e2e0887c8fab17d448143a39466)))) (q (q (ReplayFast.packedGroup 6 0xa4255ac28b156a0a3a435c59f07d621ac4004ad38ec61a743fe4ad18a2e26aa4abc9570b521e6a0edc1db031902ce2df80b295870b7c5614acd85be1b42561c2db0e491fc60cc87f095730a7414f81d503a622e255ac1b1059123d60b588f48887110c43e4aad8b7e1aca54dc0e701be006254ac5c10b05283624584b68c1703d4305499f839229421e1c3f70785236646c870a91631fd407386888c17283445843c584aa059a1b4c353071100b60168369078a08a20f4c35d0a0220cc0f4899e84af095c51544df8a8a137c25b403180620d1a2e5c60b0b952a4e2e0801680ab013c02a405f81c6017a4eec48713b92a1e0378065078529fe07380df0ce929f601e803b097529b62d181e3056129ae19f83450ed613a425249f183620a3a4d2c593134a22c24a6c00d002e256245dc18f09ed15262a481cd1175222e4458029008109f610b8156814709f4051494b85b62532473c59711cd21262d1884889b7165c26d48dd8b3e2372260c1ad0981219e2c589f08b23164443348958b1e2252020c3a90081023e2c7894a807f0b0c01f40438086023a460c59514d9174e15b82888ac7158c2e944db89b623023cac0110f2924c62c789308493011412443db807a0f6a4e1c43f138522be2ca88ae94c70b0c53e47a18b3e1e82471c4fd11c526f60bb89bc8cb3125432c44cf808a133a478c04511e1226622b889891ff167455c48558b3e21521e3c59b11fd00b61e3802c94130adc504828894b709d41404037806e00ec33b8259149b13d40fb43bb8aba157c1dd83e684bb0974515c16d0649274e0b589d291d713f447548898b4a2222514c5390a6224da4a6c31f0642097412a894c944f18e40eb45358a6a24323cec015001a1e724c2c1bd051d059e0b389849443015c0fb4a09901e2762480c3e112012806035813293ff16a42ec49f189a20dac20949ef86820d1425b48a78b46229a4ecc9d90362069c0db866693b31b540de81ab0cd50e1639e82b50ddd0dce1c2838d09c60dca4e8c2b50515272e11b84b88a7714ec49a46618c3a19824e4c047041526ee2998219044d266e24984ac803f027c00f89fe8147008426780bf01451f9e16187e692ab0d744aa887a93270d74147895595ea101a06dc0db01c219b20f4c0e31011015602a815c8217042c3d940a3863e0c8447880a3046207a2085c84d02161c7c092c2c301ca0494382494d82ca247a4a5c54513a124fe0d281df0415042e3a6810b0e6e24fc13882e91432133c504831f06420a0405f81850462059405180d90ee124fe16d874c90e7203c00c4241858621ca020c5330432222c113826900f500fe072803f00820fdc14681b9048124be1748320925b0b0c3ff491f8c46183c51083a29157135c4554873903a203c53e8680909b042c39b874d109a1ec4374825905be21ca092c84105221fd4092490b8196291c3e7482781ba209a47bc7730b52245a0abc2d302ae0b5a47ac2df064122562a2889482af055c09c48f381c22552473c1d109ca12f43ee836b139523060e8892e917b08c411a88bb934a0a72423c1ab108d22a64b2805a913b06bc4cd489988a627ba016c02d06d107be16e81ee90cf0744272886715b62aac47b48778a6e2b92405c89f0e11177e4eb882c88170f0c0188406815f0af42d281090fee02bc418880a82171ecc085840b0bbe0af401f8877008100fe0378065007e039414681a703722bcc1e1404181ca04bc1468a7d0082069c52d8347080d225625c8569129d21de06d8103025d177e38f884d0bbe1ec242bc0dd01c600622efc5df0e9921362fe883b8e0a2b94417c53b0a66114c454480b9016038c1a4482781c61a0240fc1e30b4613f4522883a902701bc406c35d0a020e5a2b5c4e306da15aa2f0c4930a3515ae576856a8817178438f840b0e991fc651484a487c70f7c1f147ef923e0c82057c5a5021204bc09680af02a50ef61de86468fcf039444e828c8217042c3d947e387e202fc20947d3830a12ea3cac1a5040e098413480988aeb0b6c38e412783c2081a085c10b0aea0af409380db0f2a0a22093c57502160af4093828c8f2b069c0db8018824f06c4382410b8e9a042c3d785750e3e049c0758109087e1e8c212878109c60db42a289c6824f1ebc219843f0fc6049c3d184250d421d9c15e81ed05261e04271836d01c603742b580190fa60b6c3ca81dd13920c7a3f1c43f0f46109435087670f1e0af40f682930f02138c1b682db07be15ac23084650f2a1f4c190831f02c205b4094804707160e241dc8025117612ec51581850ee11f4e17185d513d60aa23cac2db07be0a1413f80d90ada15c41398a5909761e46302863703ad1d9656e881d01b6038433c456b881e15ac2b785db0eca12ea3aec6090e051d0e485894d0551174e2b485d30971178615b8add01b6038400c883f0e0915d656f85748487090c53f45df85ba236a2bac5750e99172e31780fa8aeb1c7c3d9840b8f1e1d9c35086e903d70b6c205418b831607aa2b2c039007a1052260c5371305062e158818b05a5120616d86f283d70ac4169824303d5107606d80e10d0104960de801882172b7c3a6810b03c6168c38f878f0ece1a8416d82bd055e0aac09282e306420c7c1278255040e0ffc0c783a282171d3438f87b30f1e1d9c35086e90216102e4c983df07c60ffc192832104ae) (ReplayFast.packedGroup 6 0x153e2a780c283c7078c061459b8b36030a2aac5a1018513f627e80c289ff13fc06145518b46030a27dc4fb0185141e25a855089a3134406144cb8996030a266c4cd0185140e25a87c0897f12fc06144c3896a155224bc4c30185124624b80c2876b1244061437b896a0dea1bcc4b50a05069e25a8378816712d4283409185fe16f41484011866e0cd413382c6801f050c1904007834e02440078011000e199c059844f08aa0ed2048c091001e21fa391c5eb0b36091a384c05712311b3e01183888d57015c27b88850f8e07d22dac1bf09261df2250c871004a128222ec0d713590ca6292855a834f0044003800f0031056622b8018803f0b6c00f40c388ba1d442da87bb02b2069c06183290f5e1b3c22e875102f623ba0acc7090f76030c22e87510f5e236c0ac87bc834f11743a886ab034d030e061872314b62cb23b7c2c516460cd413682fa88bb117438446a98026200416a445d88ba11543d7445d94b61eec0618723063611743d787970ede1aa41678b1305c6242440545b58b6a1c22367ca5b0f76030c3918b2d11a61b3a282c06f021214144118aba8f0b17344f685c90a5216b41f186568e7716dc2a1886115751bb61d98156849b1bb410c85330766002432d824d065a146c4e789ba8ddb0bfc28887f88dcb0bfc288467185f20b4a326c06b11b9152629288d08a5710fc4094505887223821edc33b066a09ac17d43ab858a2c8a194c8db0f79030e06187ae836f038414740c38a5606dc3a880c30e761e5c3b786a9054b0b7c51542a385de15220dbc1b70f5d073635182ff0a2e17aa0dbc1b70f7617dc1528708836f06dc061873b057e1bb416086cf0f2e1dbc35586a911060a8c1bd87a701ea0ca406580cd01a609dc0e68163023a0a3c0238057031e1e1421d89930f6a14141d58a9684ef05a454841cd81861cec0db82c10d9e03d42c682bf0dda1e5c3b786a902ba0a842b982770826188c14781cd04a622ea194c0f50b1a25d43ea888d0236012c0e684130ae60fc449041cd86e20f6c32681cd14150a8e15183290b8a149438487b5037e227c58380e710b619c42df86e48fab03c40b18118865306dc195832905c6030c39d858d05821aac3ea82fb0f7a235422f86ab07e610bc2418455089e0fa443a86c10e121fb40594883836e030c39d858d05821b3c3558425085610b43d387850e121f543de888310b60b8c19482fb11aa0fa422f832b0905220e22a8b2690b70b4c10c84551017113c43a47d585fe1f52151c5a70b520a8c3de85f510b51f1e11886288b6b1ebc2fb82a588b20a942e784510a6621d2152c5b50b6621d2151c5a905fe1ef2148c59d0bcd06de15287f50ce2039c14841a78c7e1c22061c2a305660be406185770512257c1568afd005e030433840c385460be4355888305a6202c0d381e105660a244af8abf036e030c3e341a790160a8c44182f905660aa45338103034e174a405c2a305f20b4c159824305520a244af80c1031200bc338430386760cd4181871a854b20fc38442a3854a037c40582a50ea2037c3d782a30dda0ad4531828c854b2cc40738671054a0ad440e42a58ea22cc407386710f5e1bb459782a50545100e1fa840315dd0a9624a87090cb2131c10b8b27031a0a9416942a3854614aa598cb310e110a46597829094c706c438441a794c6069c3384b2f965e1c22598c28f165f06f40d58670965b0b843dd4b2b81aa2ca617087ce964f17042df8874964b15c414047018e02260a577c58107ee2bbc1a5452b88ae1eea151c2df140a2c9c0b6816505461ed429187970ede1aa41288a8d0ff90a8e593816b0d9e1ed40b681650546039416f8a05063e148c3cb876f0d52173429587fd05ca2c92593c2df0e652c9656e873a8547170c18d87230546117446f4a5b88ae1eba00fc16b01aa274c140832505da0bac1398285003e047a1e2c94706420f1418f44eb8a4a13ac250484b8b12138c1b6884a938b166c4e24433819e296a057c06f086602ba313c25304b6189a082c3fb020a107a591c33b066605dc17d40fd85420a740a480fc94572acc167876d05ce2c4a3b6c9ed140a0b3c3fe876d145521461af835910a12c860f48501102621e40d48348963f0d744fa84b08a7714ec37b48cb87da232c1574b1d8a8e073c25e4b1b84b607da29dc5330a7528862738a20909703d42cc89c71096105258cc0c305a9240e2df8902962f16fc2c14b1591b61b42571ca67106d28362cf8ae28a8315045064b13940a0c7c19081650ed92a5e2748a969623087c1694b0f8a7214c400a4b0d818602ca585c5bf02ad2c262a284e103a21f72583c0df051d2c160ee87949607070c0d7834a94f70ad453d4b0190f606bc0e1834895ff054408749c58b72271257ec1870555052e0a584ce95f705e455d810a95f3162c1b684e309752bde15982aa95eb06640fc4769828a1da24bfc2e712fd0d0e1a083430825182e2d8860a95e70fd44a6499b8a62266a114c1b304512bc643e84b0944706745114aef8e0212c2576c569079d20d641a870c95d31f3c39b460b861e11222ccc5990c152b8e18782aa93b3276414449ab85a614444d54ae189ba12e2165c2cb055911262f384490792173c285894c848f145c1238550929b0ed400a894c845301dc1144ad791b20a424b3c14512cd2b4e3c58ad2900311344004ad5856a)) (q (ReplayFast.packedGroup 6 0xc94365814505ee08dc0f9818f13421e1438f412580821e3c3b386a10549042e1348261013102ae3b081e11122208a00cc70500321d3413380410b86042c0058225034a085c3518227079a1ecc055812505c21c7c15f85f906750496020851d10d1042e00c874d0e0a042c0cf871e821700643a687050216049417c82b902e2053c0bf8099091e15dc430414f82a2053c41c417180321d3438282b905f21f1c484808d02ee02ac36580d502e21ecc42e869f0a0e0314435417180820b8438280190e9a099c434851d13ea08ba092c737021600643a6870504ce04941d581710ec205dc197821505a21c1410a80190e9a09c402082e104ce09fc0c783cd001221fa085c04105c200643a6870504ce042c3af83310d960ae406a8ae8843715541ba89d4821700643a682e305f20bec39b812510ae042a092c73700820b8450e86ca821709c402280190e9a1f344de4019824a1c7c022831b0ce21b2c08580410e0a170c3c787670d4217fc1528737057a0c3c2cf88550c122834530878103c6041c46e8a5f003218c410d41258ce2049436547a3857a1e02007c271008a2864140800f053d1e060818854845b0864298822c8ce3010416f86710e3e035446b80408eeb0b7c46946718eea1ecc02082df02d619c449787368eeb1c140d8804105be05ac14785bd0fde2a6a354c2ff0d521a8c12385ee8ee305dc50046df82ee132a2d1c1770b4507a61ae806f03d214ac0d481bb06f616ac1f986a781ba101a1a6c49506990ade16288cc836f212406f87bc80831ec42db81b70e9a1a9c020871f056e1ec4145832b05a61c1410c88988d4f20ec3d842b78e0a010438f8a9b0f6206dc3a6883f056e0cac48942b794ee22620dbc7710dd21a9c3c081b70d961b7c02b82b7019605ac08f42b7836e1b2c3b886e90d4e1e04020871f051e063c54e84f6836f1dc4020871f0e0a0adc39b8a9d0dd21a9c3c084f90ece1e3c0db80e5134221040c78019017a07e40f9805505ce059419146a78d4e1b2c3d887710e0a1ba40b5889912120b8c43646a780821c7c3d8870506360adc072843f134206dc39b8841031e21bc00c858d07ee042c2038899069e20b442d41b7837a06da082c37502090ade020871f056e2b7441f86a68ee3010438f87b10e0a06c4147888b11311cee12a82e506451b1e21884c48d4f010438f80e110e519c655f87048083010438243cb80d604c2166c301091d093621f886680f71d8409840418f62010403d88988283047c08d8169117101ee3a681410dd2099c1d485b30a6608644dd86710456063c0d981a50e6e006403d82d7161a1f2c06280d5137a1b2a0e3c0af034e1fda0a0c1ed04f620bc44c8141092616cc53b83b307521fe43d982190ce2146c39b853f038e06b41d8824d0cb60b5c18182e306560cbc17d82cd0f4602a458681351492269409486ca838f086411689bb0d8e09ac1e54141913216cc3d68199043205043388828828320bc3fc87b3113216cc06a86cb01a203643d683b309ea07b4022827b0e76086439b89310546124428d853f038e26ec127863f13ee2bd42af8141039602843b841c7838e055a020c7b100820b6c374870514860b8c48488988bfb167c52f40418f62234457288d1063617f438282db04ba226410c86a70e6e1f3c5598a19004203440c7804113761b1c13082690eea050404c48d18e0a14cc44c48bb85f60b52453c65d07750cb6162832d0e36221608382a88bdb151426e836d13d6107a11ec55114d108a615e87c68147041c04c400f801e028a10dc247103e08a205ac335047a054405a809883b7086c0ed426d84da17b2112c267044909f6009827c91071544158430387e615542c14007800e0c0a3b7c0070edd141600385048e77001c39d43db800e0f6a1d5c0070755100e003840290f7001c57d4875800e2c0a428c00710a100c6003803090cf001c59041e9800e07a23dec0070f7920ae00389929013001c52e4761800e2aea07cc00701f11c6e003871a8763001c1d8469b800e1a6a2d1c0070b451b0600389588d1b001c346468f800e1a3a31fc0070c7d0d1e0038346869b001c1a643af800e0eba2d5c00710550d2e003834a874b001c1d24543800e1b02276c0070a850c060038300847f001c11f4317800e0c5a265c00709d9123e003848e85f7001c17d44b5800e202204cc00701310f760ef84ca81ff00e407f40e98862106201ac4b5022603a425a800702b21a24336834b069a191401a833d068e1e8434287610cfa0b7446b8a19086617242e680d7031e16ac2d6851d096219bc47683dc8ec3001c1a6834b0f42044c18d8ab50ccd12d60ac84b481d3001c33a80cb0cda0d2c1a685bd01d205ac07c87a10b3a1a1433c872d1159107e1b684e30a8a23040758761011d0436086841e896b0efc344424d896a0932123c4b5048d030e47580c290b7271406148499602030a40fc4b51285204e53680c289931324061480b90ce030a3e3c8a701851f064da80c28f7b255406147bb927e030a3dac81f0185062e25a818a83cf079c06142098412030a1e3c3c701851ebe47180c28f4f21240614243896a090a039c07301851e5e25a8a9889331264061477d948a030a3a8c4b513451a5e49480c28497092c06145a38d2e030a2d0c87b0185131626280c283bf077c06141e583ca030a1bac3750185) (q (ReplayFast.packedGroup 6 0x3a2306c64905ed180e0728840809f11542278940801f013c0074141809e050200fc04f003d0f1602783c4854b013c152458b809e189a28fc04f0a3d1616027876c8a5b013c38f450f809e1f22247c04f0e11112e027894a80ab013c02a4167809e059a223c04f123d07ae02781ea881f013c32043ff809e0ffa1ebc04f1421097e027825e82bb013c0ae42f5809e0bd2077c04f01dd0f56027898687a7013c4a343d1809e25b21d0c04f0ff90e7e0278602873b013c306439b809e18821cbc04f07410e4602786128707013c3114089809e0222194c04f0cc50bde0278656859b013c3074297809e23e2137c04f1171070e02782f680bb013c02e41b98f82078c44d8376836f15dc16641af812609ba0acc015002e00340ac40878ae20a5c25d4085803a1b3a041c3e902fa0062027c6e9035e013c2fa8396809f013c38c8747073e0e741cd8087010a020c1eb83d1072226240db895b0ab625ec12c851d0dc60f4c0dc88190ef506be0e186e90f3606bc1948792835f06bc02781c30e320f541c1877b06ba01c4223840f0f160dec28787470896123c21586e30a561b12287c50f0582112c21586c48a1f1bfc0df828d0e021fd407386448707013c38c8383037e1bfa1c1c3d5073e0e741cd8087010a020c1c1842715a6103e382846d0f3d0f4e0dc8383085a1b1416189de87070f5c1e983d112f60e0c45a855a87ab0e7c1ce839b010e021404185870b161d343cf43978e6e1e7a0d7c3d507a60f440d7878b03860e5c2c5840f084a10f421d86c50ef60ddc2258415071603d402b87310f821b8a207c1af072e1e2c0e1804f0e320f5c1e8840f0e8e25ec2ad895b0a3a096437f86e3037e030c256844b0a02109c3bd440f881e1dc43cf440f835e0e5c3c5858b009e1c641ea83d30a1e01c43bd8427081e0fb43c2407189f601c2287c3970386013c38c83d707a2156c4ad851d049e1bfc0df8227045e091c2f584cb02fa02b400c43978f260e46374879b0a4a25ac0e1c1b709d21e4a0dbc4dd09a6013c38c807109e61dea038c43b036e0d742d087bd072e0e440dc81c301ca01c2027c39f073a0e6c04380850106013c296877b0a1e25ac27a84e90dc626242d081b50dfd143e027877b0a5a1ba43cd839f073a0e6c043808501061474292898908af13ec1da8862835f1ba40d785850b3a255c3cf41af8ece1c6421783f3073e0e741cd8087010a020c3f0875b0f1e069c3c8898906ba1154227840708ae039c06f84930c8a06bc359850f09611e46374879b06530f5c1e883288f1f0fcc3b8879f0f0b1154227885b08ad1dc637487378f360f541eb85a90e6d1d9e1f9804f0a5a1dec2aa80e986ea03a23adc4dd09e60dd43bd444b8b2a0f541e9844a8e9b11b456947378b0e175a38fc2df16251c262cb8ab88ad7163c2b546a18b1e17b234ac429109517e62ca85f88b27139c38442a38b260a8a338c03b0f2102ae16280aa83d310fc0f446698b2a286a282c4e11639137e2c784de88730b143b8410588720412136c17704d9120e15d8504800f0ae4003408d811a21ea00cc483003105e60bc801882fb05f400c417382e600620bac175003111a6234801888a3114400c447f88fe0062227c44f003105ee0bd8018885f10bc00c4437886e006221ac43500311106220801888fb11f400c43e987d2006223bc477003111ee23d801888df11bc00c446b88d60062236c46d003111d623a801888ab115400c445988b2006223cc479003110f621e80188be317c400c45f58bea00622fbc5f7003110ee21d801888af005c00a800d0c890b762aa83750999013e2798019009e1b8c296896b0a3a1bfc06187930a4a115c3cd40c3836a030a027c37d07a60f4427c85ff0d8a1a841c58383008e013c022875b07361a541ea83d30e3e1e7c00c843d0ce2115c20784150f3615cc1f880eb05ba06640c8866885bb09fc14182dd0196205c3a3471f808a1c164ab86e988ae0062350c04507a20f4c2ff86c509f20df42128427003219c43cf845712ad19c63c583f308da150c07581090e62133c171895b049e09643a3817b0bea0cda2ffc4f90bfd19a64df83568c6303d420a444b881e15bc225452d803219c43cf8631090e1e4c24685690ae20f5c1e884dd0d421d1c247855b0dfe14b416e879b0b7a1e62296c39f073609fc1408021034218cc33485c90a591a86338879f0c62121c3c985710d421b1437f8a3f11d21e6a365c7cf04fe00840d046a189ba0f5c1e980450d961cc435082c50dd11a86365873102f619c43cf85f50d420c2419a46e9943e1b8a350c6310ae21a8417187d70dc61c6c19d46a18d420ce2365c17b0ce21e7c15d892b107a1a8631f86fe8ce318c42b483d507ae01142eb4631808a137422545ff885a263a2fcc4271435123e27283d707a209642af444b87a60f5c25b43cd879214cc492422589262c7a0b8c0e5113d05461ae843f096904960cc82dd11bd01060cc8a308033054438f81250e9a1c140208019153610140d582170d46112c3d9870102e100660a8871f00820064374828f031e21bc0cfc52515da17120bfc0e71309054602082e102a105c652987ac82a3006437480410f1e1d9c3508784829f10a44f24125824a010400c831b0dd21ecc2c3884d11021b2a092c0190dd213d40208125153a1e3c3b386a10ba20b7c12b87eb063e) (ReplayFast.packedGroup 6 0x118449d84b7071215342a5835103ae18f41cb402d887a0af4019806b005a02640838173025900b6019806500de10f401486f3005a19f41fb8a86805b024c08581e1034a084c0c6802d133900ce21e82bd025e28b4081803300f60af421e8a2d026605e404c81270de500a615e806100ca06ec21e80e30ca604cc01483f50e9211540bc800d0a6201f2030c0610036102415e80af06ee1c5c3e08077884e1a82030c72700c207743d1867c80c30af45068726806719f4018cb050de500a61b381bb0065006e014801b0b4a042415e8437111207840f1803102a60264055815f034e243a018c06b02f204c2014c29b0037001c3a5801b03da28242ba401b8eba01fc15e87810e06006c03f82bd0c9a00c41a38029040e24740858317110900a603f81e30b7a0c3c16982d5100201da00dc7030036078c03f82bd0b3e2bac32688dd02b6247458286788037018400d8379087e018400d837900de193c1c9800700361e9403f859f057a28d43d488550c1600a40c0873080c301fc15e88dd011601ac05d8703160a01840648678817701fc46e806b057a078c10782690e05006e03f859f000e1d2c15e830f0f462374114888f06f619e4070871d0036021652b80b9072901fe15e807f0eca1c7203fc7ab11fa1ba43d440298eba07f200dc2bd00fe1744064806709ba0af4042802900362152042c2db0502032c13f818f057a21540838084805319343b1869d0b3e162415e85710d5e23741878a0d111e072433c84b90b7a0c3c34e859f057a14fc2f785fd0052151c1ff402985b60c94127817908f211ec099802901750216326843d057a04cc0bc8099024e1c0a00dc1ed05260b6c0758129010a0af400d867903ba2832094c58906da109c1a184130ae60fc414080d9040502162c4829303da1ddc16d81c70f560db421383df025219b404280eb0826080c2b980d9050102160ee818305b6109c1ef836d0eee1ac415e8113052607b4412883105c60214190831f031e05941278207008e0e2401185cb040504a616d842707be0db42c48777057a0a4c0f6801b00ca080410180eb0252032c140857104e607ea101c589132e271c20982390405080616d842707be0db42c48777052607b40b0832506420b8c119820101d6265c20982038ce215cc50b42018b12023415e81730e8507ee32b8af9036f08e43384189861a0262064c2bd0206062406e80c882ef2be4457848d0c010326429817701320324186857b055906262c4806b02060af43d1808d01ba04a2033c58900ce0af40c487810f11062606e8103100e0af42e88655011a05de09a8853013103860708a7a824f09840934077848e0faa033c1770f12193403381770f120af40c481dd0cca237407181b706ce00cc03b86fc836f0de403086fc831305dc3c482bd141905de26e8589057a17442a281770cca0194071879f011a062402185790f26081c106824f06f215741b388b28313078433141778c121bf2091c6e90f0d01fe084885480cf1e643c98664800f001c0338201057a07ec09182a680f706cc379406780fe001c11e82bd038e019c03d802f03661e4407581070e36083c0e487030f161bf203dc43d00ce1e6c11e81c710421d8415e807b145e03ac38d884f041e199433c81c90f15019e11e81c706f61e6c4108761057a10fc0338a2f0b561c6c427407f800e0af43d687b100fe08f4241837b087e0e4c0bd83e9060211f43c7407b857a01ea03fc2bd146e001c1018031071e0d640c481a500fe05dc0db830105a501fe15e807f04da1dc23d8c02f0f4d1eb611e80070f361eb43d88379036a199a3d8c007047a06a41bc47ad847a001c0dd83788f4f05ec3cfc43d02651e6e08180dd0f211e660d286fc8f2706cc37e407b904601ea3c8c2bd10461d8409441fb800e0af40fd806b06020aa20fec0dd01c619e2055c06f088204c2003c1fd000e0994055478f857a0ce4517871a8f17109c1b684e3065b16244cb42a780d61dc20fec43d065a07843b082bd054e04c403581fd0ee30c0419842a7865a07843b082bd020e0a9c38d8330865b0af4196820700d60c043b8478580d628e23bdc0e30d111dc605583308edb10bc1f9859d0a791d9e0bc866382e60262057c06f015e14ac1bd86628eb70fdc1a545e384e2178a3a6c2db14391d1e0f687f513b1099613287608e6f0ed425642958ae60a54208473180de10fc099446785d2003a1d2c0df01ce0e921cec39d08cd1c8e51c82a0847b0ae40f1823c81af065c06b87ca8e3f1524393471985c22862345c5490f7108b610c8531092608b411384b104d61a2a1e6c5b7079a173a384c80f11e620fc3364705926616d4202889e8dff014458d46e384e22b1c47d82a0810b1b14393804503da1ddc14985510b4a138c3d5842706da09fc2b88273050a195c25d8239010a19c2367c50110651b1636287550d9e27c438646cf8fce1b4c06f80e7006a1c3422a844f04fa16fc53746c5857e20d2011c02500460a12275c52513c213aa024c25b009207e2359ca2302ce088416646638f4e040c3da465789c62702247c2fb05a5026e04d848e8c8b0bfc320c2bf06660cd40ba871a8a7b11b420c43a7874e0ecc29e462783a2139407a87dc8c4716f42f4872305a518860ba817d0131184e2ce846d0bd10f6e1ed833302fa0bea307c455089e29ba074c55507e6))))) (q (q (q (ReplayFast.packedGroup 6 0x17242e685a70b5a1494294839705ee0bfc30e864906ae07e4089802d0c26036c02c41f980461bd43e780d50d6d07ce46d808c814f181405341db8a4a13a450141c782ca0e820ddc8db0e1906de374870b00461bd437c867b054906be3e181d505ca2aaa0c4c8a91499061e16d844b04ba2acc173844683030394161873082f313a426e80710e0d05ce44a845f11cd0136026805304dd056e22f85f8815f1ba438580af02b61c320afc0230dea032c0728b290de5056e21686b70dd21c2c46d82df05c21bdc4c586f2815f109c381842506fa008c37a86f90cf611b42ce87e1034e02bc2fa82a50ded02be057854f021f1154227890c815f167423688ff0bca16e405741098d2a1c0a07dc01d004207d2070c279157902d62fa8644805f1574017855a8163063c04a40ab8b1a13943f240a787a20f5204ac4f912c5009e05a83328047009c3798023012a02ac57b85a505660aa405387f50ffe2bfc19840ab804e1bcc01182b312be25a40c3807c814f029c01180270de606bc05580b10fa2257c04a8023004e1bcc15980e500fa2bf40c385a5021e0aa2058c0270de625a401140ab804e1bcc01182b30fea22744b440a7804e02ac3794027804e025617c8022804f025438686e90e16009c040ca530e0d009e04a870d008a008c374870b0b520c6c14986f90cf6038401385510b4a29542a2894f0e06053423080930a5214841cb839b0c8619741798081046e08cc25e836d0775024e491855d0ab608cc017c0a704bd009e07080450e1a02c40138545005e07244d584bd097212142c183f30e060db437e835d14ca090c169402f8a8a0384011831b05261be433d82ab05721b540178529005900be2d480451245009e01183b50b060c0c1f683f70e06009c15c82bb0daa1adc215802f056203ac527810f1016024c2a9851705b100be1fb83b5039207944d5866706ce12c4541818f09f607d402b86fc804f0ed42c183f700460aac3e381c903ca1b543338367135612c4541818f005e009c27d81f50f4e1bf402b86b681c3008c27a84dd0daa15440f18a72816302c42bb857d0afe1fca058c0b10daa1c2c37c867b0b8216fc48683b7005902c638585770046011400382b90d6e1f1c15584dd0a8a072417080d5164a12e204ac0b10b7a025206dc36d0e0502562cf8023060a001c35b809514661c2a058c59f00460c1437c867b0daa16f404a870b013b0b84167802c812b17cc224402d85c228141f189ed05ed008e04a80e1012a00b437b896f09ea008c0fc8197148607dc11b897d0e661be433d809d0c0e0ffa04ec3df0129008e37b8095005a1be433d81eb005a025437b8733013a290c0a2896f09ea0a4c37c867b038608dc11d81f312ca0644011843300ae18144534023812a1bdc016896f09ea290c399809d028a0a4c33d81c30476157428e823703e606440c7896500461c1c37c86b701621bf402d86170c0a09d414080cb087e0d744ce84b08163025401686f7008a25bc27a8a430e6602740a282930cf6070c11b81f3032208ec2af89650df2008c386870707020dfc25e83df0c0a18ac07d83b50b7a1e8418183ed08261c0a011c02d0dee025414986f90cf60664278896f15ea27dc08487f10e6609fc5218023028a0274357823707a6070a046c6e90e15021611d8235063d00b601686b70dee025437487750e15010e25b84bb0472075a016c04303921b5400d840901b61c1c090837b012a011426e80850e1a151444a84bd081a14ac01640858daa010c0ee81c90036102406d870702420dec15e878111ba215433380eb010a00b2021c6d501b61c1c090801b057a283438680430a021bf4213841e8087036c38386d5057a010c2bc8879011a02c408381030132199c0d481da8163214c0c482a8811b1b5415e80db0e0e010c2bc8879141a0254022806b011a210c32a866680870af4575804300d602c442181bb0ccd048615e855109fa078c57580430efa02c206dc6d5057a1bdc06d86fd00de042409081e309fe08a4551820e8243042436a80db0dfa01bc15e86f7012a0a4c33d84d702421c344cf8a510a8a054c0c78195040e093c192831f150202941758a2707a5054e13f8a25122a09cc13a80230779048636a801b08120dec06d86fd00de0af42cf8781061e2374447805f0ccd042604a80e184f6120437b40db8dee025413d8481012a011436a801b084e13bc15e82930df219ec07085710ae609cc13a8a710c0e04242a881e301b60abc506818f01d61c3448a841108c2147a084c8af036e195a070c095008a1b5400d842705261be4140827f0042063c0ca80db090e22bc1b686570fc606da06dc6d5057a1bdc2a881e30452010c171806b155e081a064c18f136d02563748094817715340e782eb14b2158c2ee40b7892a1b3a04ac6f3012a02ae15a881d00fa274204ac6f70e16025435b82df015502be22a890c815705ac39986d4812b2b7c379408b89222c5a03fc4e1084101f63fa80e70ccd01ee297853480c3124428d405f887e0d7c05b805e8067174c56e88a501b500c6384870c805b006c3c5806680530af401680e301ba19f40148033020e00c2019c029005a038c06e867d087a0af40988173006100a601680e301ba19f40c180290e421c4c00d8409057a0a4c0f6804700de01ac090871711ba082404a8727090e13641b684270ad6) (ReplayFast.packedGroup 6 0x96c166826f0c4a0cdc1b78161085a269a13bc02d03a213942c68ab713de02ac26d87dd097a1bfc24686a501ea03c405b8253059a09bc312804b06de07d42168025071a15644f04211885e239a05bca2112ca26ba016c2110da202dc35c86730d7e02ac2b4898d0059084605b86b90b6e09c43eb82e3042208661d483b30026086432d86ec843b131c00940b783a213942c682430da2136c36680ab0ad212f41b5821d0d860db436480b70eda239c3f486d2843b12141ae821d13c1038607089b084eb037c136c89f002509a62d487e911cd099e10c801284cb185c02d8383159e230a130c75b0b0505d6009868d02ea05f431f83010665090e12185f10bee1b4c12fc2130d79092e02285ec84871164108881b043d08d62998012843f29dc0094027804e0ab210ec51d037e12c20dec1bd0025086e55f80128427084c3748acc84271ba458a420f907e004a106c5b5002508262d2810e8407113c49b42018b1222aa014c0290e1d07f62288aa483f3115400a41bf837e004a0d6c1ad002506d60da801283e705ec2fa833880f71ba4216871708561c740f9871103f21c9c2fa807b0b7216ec0fdc455126d07e6215871d07e610b438b842503f21c841ae844f080e115449b85bf0026086458686ec83f3294c39241f387b21c94215871d07e61674561844f08aa24dc51a89f90e41078e4848012839b2b1400941b98d1a004a039c1b903c601ca0e2c1d10b2e1f943ee848d04dd06ee31282cc836f15fc1fc83fb05a6244c360821906ca00320d4c2c50026099c46486df067505e6133801282e70cfc3068356814b014c1c580a5023904be1b68669082a0fbc07983a0821f10bc3f040b7885e1b2205ac23b139502be02180590c3618ea046c537002501f60d480b680db0f942b040238b7e2c42009c08d00da06dc37b82e10de6004c36a82bf103a01f40aa4013836e1bdc03682e10de6262c35b80130dfa02bc01186f5016a25d413b80cb01d603d41478703031e0fcc21785430b26101c20584690aaa240c44940b58df2008c37a806d00261bf405782e10de606dc37b898b0d6e163402b84f9016a046c07580f50e060fcc217854308be11b438685a9120e176c2eb82990aae07da05ac0570196034c09e828f023a063c194809480271ba438580130e0601b40db86f700461bd42c6810f05c21bcc4c586b7085603d40b9870d0bea0bfc05a81cd078e04bc36a41738dd21c2c03682e10de6241c01186f500261c0c0db86f70dd21c2c4c586b701ea1494383807111462c2436a4155857e0a2a048c15d0541004e218801281030eac132876e8027004c2df810e80270fcc04081b70dee0244379815f00260b5c45d8083021e2a3c28c86670b06105c4084091810201b40db86f700461bd4170870b0b9e0f24229890d0a161434288809106060b8c063870c80270fcc0db86f702be004c33387f501be0afc41581c4802706dc37b80810026200404182fb05a6087c08740db89ea15140aa40c789ba15142c6891b0ada023c14f89270bb902060db86f70bee17d4385870d018e036c27d808081b7134c01186f50a8a036c0aac1d102e5036e2a284d3036e008c37a867b0daa1404383852514aa0bc4177802e818f06dc37b85f50e1a008c37a858d018e151426e80db037607cc1b58485096d036e06381b70dee17dc38585f50e1a008c37a80db02f2106c0758b0901d615dc26e8545036e1bdc01186f50daa295417187dd05aa07240aa87ed0e360ada06dc06d036e1bdc01186f506d601fc36a84d50e0e228c06d41f3818e06dc37b85f70e1617d438681bb06d6008c37a807f09ba15140db867b14aa0bc4177802f09aa1474431870680ff163403f41bb818e1f840bcc1b70dee17d438685f70e1616a40abc45f129d031e0db86f70bea15541ba817905ba1a5c1258ad10a2a0ecc16b8157018e0314262417986ea15542c0810988ea106206dc2e10de501ee21a846d0c26020c265406d80da1bf403d86f3036e1bdc08786e90e16172446d85a70e1a0bfc06d81b70dee17d401186f5078e184c084412f83a22b6c22f8295054101b6046806d0375036e4c586b680db06dc37b85f5036e1bdc17f80db0e160eb403d86f3036e1bdc011806d0b3a0fcc2188291025e17a42898471121a214420380e5074a1aa410d406d836e1bdc036857b07ee17a4400869e80db01ec379810f00da144c28b83c7076605e421d80db0e16160c0f980df161507ce503835d0e0e14944ee415f86be039c203406d80f61bcc0f9810f08761c0c06d870b00461bd42c685eb08be11bc23b81f9013201b435b842b01ea27f42e4406d836e1bdc160815f00d907e62f38579043a146a0f9c0db0a3a1734385412f8b3a2a9a06dc1b70dee1fe422985b107921b94486407b81b6008c37a827103e61c2c097835d08b6114c13f807b121a063c4ca412f836e1bdc06d80230dea09c42c687cf0196035435b827f087e063c3ac82c500de28b4097871b01d61c8a0f9c0db00461bd41388281019609fc0c785cd0a3a1494383835d0b4212c4259899d0a0210c421f87030daa1adc07a8a8481b707cc38680db0b361ba438580230dea09c413f818f0b9217342d3851d0a4a1c1c1da87490b05036e0db86f703e61c342fa86e90e16008c37a86fd015e138c4f6827104fe1f3c01081f30e1a06dc37b86f90cf6)) (q (ReplayFast.packedGroup 6 0xb8c17d832f099e03ac1c6423188aa09a20a4c1490aba08c411988f0871b10f416283ca868b0b8c52a41f19306085c481848f03e2084209bc7fb070104d61fa834480f30b4c16a814b026e04d404c8269021601e40f9438b83120adc1c0c0e501be039c01a8a7e86a30fcc363425184a22b9a0e2c5a303890a1e1a88287080d09de519871083ef06b413b41cf8d621ddc36286f112fa181c0fb815d059a1cfc0e782b30aa225121b9c0e704d90dbe07380df041e19b21b3c95f12d2039c06f81ab0cd90cee164828902fe06ac3fa833a864f0c9c377436580361cd21acc4e713810d0e00b834286af06fc04684b086a306f40d5875a868b15fc0bf827d0eb50c5e1178317051d0d0e00a800d06750c9e39e83270da10cee01a86748653039453f43278f5229d43c3431d850e06f40d5875b08150c5e0de875a843f16cc10f430d88aa24d2009ca29002506de0db8012824f049c009430187b6004a116c22d00250bce565801285cb1c14009417f82fe004a13ec27d0025042e08580128187030c00942dd8f5e004a16cc40300250b063dd8012856f126400940118022004a157cb0f00250a9e55a80128543266c009429f8982004a14dc78d00250a5e56c8012852b244c009426b8cb2004a134c65b0025098e3af8012848f18fc009423b8c12004a11cc861002508be42080128457098c00942278a62004a10bc2170025088e115801280f301e400942158a72004a108c227002507ce1178012834b069400941ab8356004a0e0c1c1002507c61358012804f0be40138a6883d305ec0e2c4ed002506ee2db82d283670afc3a341b1908e004a04dc2e301360bea0d1c8590025019603287a6832f06c4009418993e2004a0a5c2150025052611c823b11e104c60a6814a81ef14040f440e18f2a004a06dc1b3002503061a3840681731ca400d86da816f151400040ad80f61ae2055c013058223cc3018a3d0d1100c6160803080ff0d041a284ba80b70f340094019802618fc19b4001803211d4016805b00010066000801908da084202dc43711cd00660168001086e163400c807f0376136c174874f00b609a43a9407f80321d54016811303a213942c680ac803300b400c82c102f6000421b81d109ca06ec1718339049e07dc023813101d61f7200cc07f016e1c4405c802d02f601fc000843703760b8c055872708da184c00c85b90b760f0449b40ab805a000421b858d0156239c2b487e8817301fc0168001086e17d406d8726816f01fc0168001086e06ec174872708da239a03fc02d02260744272858d00fe02b60dd82e7016e12f203fc271005a000421b840902260744272858d0526004c26d888701b627bc05588e7091a11b4070875505c201fc2fb87be80ff10dc0bd807f0f7e1edc2ce846d11ca00643a883c112f214c42dc83b10c2617942658247017224f203fc5b710ee1ee4309859d0d3611b42658307064e179400c80ad048e207c115405b90ee004a01ec131018204ca000c00109b613940e8818903ee096405f805b0026094c12d81f5037600b42c689ef097a1f7401e814901ee0b34545807f0e221d143a78603083a10f44154189805a044c0e884e50b1a065c25e81a30abe0dfc0c486610775065e000825900fe03ee374875280ff00b40bd800109b6096405f824f03760b8c0e884e5066e0cc42fb85f505821efc392807f150a103444a40bf8f521d2c18e80a18b6e02262fb85ce80b70744272858d13990006016811303a213942c681bb09b602ac25e87dd0ae200f40a480a1000207142c5862f00b60db43d280fd017e065a02dc1bb03a213942c687dd0292068c25e803d005a044c0e28253011218541c8865103e2093c0bd82e300b60dbc07d840d0f96225419b83310bea0b0439341c5834615742af852906fe0f9c33081888347096c111419786fe157c0f880130f961c7416089e2800300b427281d1022606ec2c684bd0fba052401e80ab091a15c426d81f503ee096c2c58253059a18bc319819701fa000405f8b290345065e2c684e503a212f401e81f704a606ec3ee814904b60b34009824f03ea063c05080ab0ad212144f782e309b600b44e680f7081a2a2c2eb81f3032e0a540e2878883e71c843dc81c5858207ca0cbc44106ba113c2588b0f038a28a2050c4e503a200b408981bb0b1a12f43ee8149016e00f4055848d0ad227bc3a589cd01ee10342eb80a1052e07da050c2970aba157c4b2852901422aa205bc03d05ca09642af81f701420dfc05b818882e305c400940e184e209fc3e7819701c105462c089c302a10a5638e89cd0e2d09de3808012838b0b04072828d10ea101a0ddc4e50f8902de30c82cc805b00b4313802d03760744272858d13de02ac37f80b70ad210b402b8a210b26094c0e28025071a15642e241bb805a06ec21680b683771ba43b986ad09ca00b40e886ff04ee07b405b80ab0fba0df402b8a210b26121424580f10166094c0c782cd00260714312802506e60f84257899b08860e8205bc4e503a21bfc2c68ab713de02ac25e87dd091a00f405b836f01e2094c0dd429188aa25e213bc02d04ee13942c6829104b207440d789ef0dfe25940e2429189b61edc3a780ab03a213942c684bd091a15c4352876b03a213942c68ab7054203d405b858d03a215c415080f101ea2aac171848d0bee1a943b5824f04a6) (q (ReplayFast.packedGroup 6 0xc1c04c423f868624d2103c3ad060a00c20eec23b104d03860ee843f00de03841038107145e08fc15440bd8ea6201405e43e98e821a1c1f443eb8e821a1c37483e9813a1d4a1f3c51d036a12b21e5c30f07950f7e06583dd8852233a1edc53f07910f661a9803087ab174426143d38ba2154a1e6c5d108e500c62f480308797179c01843c98bd600c21e3c46f00610f162fa80308783153c0184311862200c2189c31300610c261848030860f0c1c0184315862a00c217fc2ff00610c161828030861f0c3c01843bd8b3600c21dbc5bb00610ece2dc80308763167401843ad8b3e00c2097c565025d0ea616f8584874b09c4365436789f21aaa1b0c4270ad50d6617788bc84ab15ec46541158b2a0452039c16700e509362ca865683e316541ac40a3835a07c2031c2bd0145017e031805e810f159c0434231885a225a112c2db148508862e083fc80c316fc03041fd8b6607f2084c493021108060738a7a820b15540824027885a009a0fec52f0bc106760a8824c82cf006c3e0840906ed027e13f85cd031e0d82042c75b0d4d0116089839505e5007e4e9816b0eea0114374877312c2021400f8030810b0b6c0228085064a09544b0816f0ba21d340e14085808a03544b3405d88d600c2022c045022610b40428026808b01143748a330f6d01160b582db064a01740b580d502261ba40228167006101760b580d502260b6c13d831b13a60a0417182330ae209c4142811f12ce04644a48199033a027c22380eb00ba070c1a0872b09be07f20b3c2db05961dcc3568220810b0b6c227839501090116216802705b608c4022844f010b11541a180d504490116212842d0856009c02287750f6d011616d82cb0ee61ab43d483f30eda0d9c1b584d7008a08042198153010a155c511816706490e8622a844f12f1011624384d705961ab43b982db008a0e844384231885a009c215842505b6011428e844f072a08c416587730d5a1ea41f9876d06ce140c1b58871090e0e860cc8195033a080425d8433010a19c44bf86b28463113c1ca851d04610e5610a8227068508c616d87b70462171a1c8c5f100610e3e06c80d10a1d0dd601c803b04921a0a1b7c48d15c100160f684e903060adc2438871094200121b3c59b06ea14f21b0c51d0e6d0d4e2de8030844308841e2843314460a12030c26700c10b961fc8a948597149454f42318ada23120d4c46d0061057e01885f5035104b63fa866e8213089c179409387ea2a52013c455089e1e7408986fb01261ba43c381090e8a044c51980270159042622a844f0f3a044c37d83f3021200c42ce876d0b72069c248858282131ba41df8786812712442df8302805b052c3108010804f09ec013802d0031009e01380930031009e0898026803300640184027856610944af87f501ce0d243ad872d0b4a0424013409384f600b42d4842b085a109448d82e3025a057c05b872f0126037c147882b031e067c39c415f85c61b9c37083f302be19ac2278230825b0afc320847f02f20cc2049c7350e5e1a141f9815e805b044c056842d059616a448d85a9129e05342a284dd0b120c6c0d588a1012600b409686e102221baa049c5a90e5e1a0c049811115610b2e159820e804f037c073834907e62754159802683ff12343e941cd86c207320fec55110260b2a0e7c4c907ba15541bb4191808a25c2099c7330dd504b624e86990b8904561b6899682230d7422781f6817b116422889770a76173a035c21f08b207f201ec06b007a044202dc77905ad00ce55982cf0b0a0b9c2964031872200c439382e100661b4c50e805a810306d42d040658322072c3e58115049100ce1c8806500661bc2032c6e9087a0b9401887270f7e0b8402d8271008a09fc3e7818f019607fc032849b0c1d019601887270dd21efc170805b04e209fc04085fb058a04cc21e82e50f9e032c09680eb04920614032802103da1ddc358866d017a1802099c6e902661efa040c6e90f7e02040e7805a849b0d7412680dd07ee26ca172c6e90f7e016c3bb86b102f60a943aa413380621c7a040c0810ea9016e374805b0da61efc0188a330e4d016e02d80310e4e24443df405b80621c9c3df868b00621c9c39f805b0de21efc099878901960b8409084dd0242006c15e843d0146214c094c0eb025104ce06580310e4e1cfc02d86f10036102415e87bf088201bc0518a610aa215241bd880d0f71028e3b38133025a01ac05142658c0a0992116c4f10fe1016e1c8803380621c9c3bb86b1013900c636286f100b61efc0188755045a1cfc01988810da508b602d87bf00621d540e7c7770d620a92018c031039e08b430741cf837e00c202dc2e500631ba401886d30066016c39f40318f7e00c43aa86c511021bc202dc6c50f7e1ee4018875505260cec21e838e806300c43df805b0f121ee4369871506ce1cfc27587b90d8a1bc402d878900ae13c429284890eee0d4c1b780cb111a225c07880ed02d2050412981ce86df1b1437881bb93ae067a02dc7b9072a1d541d0836f00b60cac0dd826712650dbe1b7828a87431b1437887bf120a067c2d3818f02fe2c1c3368397889e09f21cac7b9072a1b4c36286f10dd222043df4395887e0e3c1c8c6e90f7d0e3e36286f1071b13c407282df13420a2c0c78287069e276c25240198bea1a8c17f8623029611bc3108018865f) (ReplayFast.packedGroup 6 0x29440e4848701aa009c3c3873d14e207540e987cb0282063c4e4414b8296079c1858a4f05a1076e03581d98a4a241c00241c796561ca20ddc287000906a61c08680834b14fc4ff418783be068a0c0c383059a181431c81d9156d05f60bd8180814f161c138806501ae029a0bbc0dd01c619f20aac6ef00bf0afc02f815481fb05dc07e41498a3a052209cc0cf0c8d04de07580f506a21ea2094c381051d049e278805701e20472083c3e90db504161d881a8807b05f421e82c5007900d61d68305057605ec01a40db876e0ecc4bc40058032001202ec2ff066e091c1e383d880630f141a980310b060b541e3805d07ee04e201ac235048e041c5444011878a0bfc00840058dd2001401a80db003e04140948725024e1cf2085c3ad026e2b52082c00501b6007c09487250526044c01a8197054e0e040828353042e09f418983a702160842094c1a50009049e15a83f913a1036e00280db006a049c35c835303120e5c1c0412781b61b44081c54900d5036e00280350252049c014843d00d6036c39e82bd075a1dcc356844b05c6223c530831100c6040c3bd4129925a00d2093c00500d6049c3568773030e1c92093c00501b61c4c33f82a481b70014165806a817b10a41c581f506da1662007c2db001d001605e8035018a01ac06d80050d7904961008ad5075a1fec06f8680800b14940cb827b0e821a1c1a9817f160e086c3408729000a0a542c6827901da217a06dc2410069031603585490e2100d601a8127006a1b6c16f86990b990306502838e806b036c03580c1018a04a4092803507220c3c0fc403581b601ac06080c501c204a401a812481b701ac09480c106760492062c1a5025100d61d68353061e036c0bf813505aa078c1148295006a160c0628507092e220a0d2c06b05be28d2092c12501c2007c0cfc6e90e490306035819f01ca10f418b840701820d3c2ef83bd0115067e0358129033e00dc37482590e4a1dcc561844b07c627dc192823707fd067e094806b033e10f41c6419f825201ac092c2df0a46281412b812503b6290c3998037059e1c4c24f81c6818311540604129825202f2096c30f052904a60d2812900d6067c0c7812d01be039c3408289042e0b241a9830f05a5069609480e5025b06ec0354129817a1c443a086870139049e37486ee81c3090c36840db86a60d2a048c2b9000e0be409682130c4101ae04880db00d61edc47e872081b70c8c198830102520cc419180910e42007c36682bd00de28dc22080db01c2049c33780e300c5036e0d280db0cdd04a6198832302520c063a782ad878a0ae40bc830082530c8c19883ad012201ac3db87210f06007c366801b057a0a4c0f682e10ed61a944cc82cf0a5a0b8c3e3812905590cc639c80910e4201ac3db82e106621d3c19181790f9e1d3c1e2832301221c8406580d50d9a0b14401843d067210e4154433181221c8403587b705c21dac352803286471dac048872100d61edc37586a501390aae1d6830f06220aac07581c9022904b60bc82b9066101ae2e1812d0e9e00241c8806a82670174103409181221edc099874f025b17dc035409182661d3c09682b30e72163404882e3064616a44ff853f1236113c22a8907154a1474030432382661d3c17f8091889e11540f18aa480a301441eb8090837b117c1ed412d851206f40d5812c84570ccc19a822b0c410c461d6830f055904ce19182df0266065c4d0821b0d9a1ce40b5832103eb0b8c0fa413386461dac3528133054a1ce2099cadf0d9a0c8c0b582df026508a61a9831104510c8e37487b6863b0f0403043198e1e18c435c4085810a19f2143c3bf0e21091620088928477124c0d682f304c107d6174810586a60412078c05701da03c407a81f506ce0da40ae41a9835200c211ac305078a0ce2114c14b05a50206279878709ba13d437784e901021eda109c1e115c6298204cc2e305f2285439e405f903a22c2004c0090dd21ab43b987b70e4a0b6c00f86d109d2119c39e81eb0dde006c15e84090452084c243837b00be0d842ea824c80bf0af4356878702a610fc037818f146e049c11d877b0d1228b402f809884531c9435687730895084e17182e904521cf20acc2db08cd00263748008823f116c5728453046a056208cc0e5023e084a082c0c9031100263db83ef02321bbc0048787063a04143d480e5089e10fc18d87ff134204d456e818f11b20a1c39e845501820404134834f05d2164418c84a701161474122410581ca0fcc4d9834f1342177c08288d8863b046437786d104b205ac19182e303f30a2c0bf82d5052a078c344868f03f10a2e22a8a4081930a541c0400982321bbc00486d10192047e065816b0461032608c86ef00121b44064828e80130df4072843d00120f0c18e828e823304641ac82e906460a2c161811e86b3086c39e4119925a0fb408c811f82d61b4208cc7870b0e07b43b9828b05860e143688359004e0624026c0cb0702047c08c818300990fb60f6828b070a0ba41f68323049e06241c0838b036226e41d385a704f90a2e14583f9903a0e021f7c7b709ae13c41c586ee87db05840b581810da10f0e0728ad6801300241e143eb87d61b6a1e5c1a90762043a1a5c3ad07950d0e217855502190306227843d01ca003400b801506960302184c6ef00021cf2183c0e51012102c4ef42a98612)))) (q (q (ReplayFast.packedGroup 6 0x1208ecaad0009046e4158004822f0a7c00241038ca6001207fc749000903ee43e8004805700ac00240f184d60012077c879000903b625a800481d3089c00240e5895e001206dc0690341034e10a8004819b0d8c00240c789520012062c4ab0009026e2568004812b12c400240838966001203dc495000901c61ad800480db0d7400240498a020012022c025008a1c9414380490009011601281c5000a0114024c551076a0122035c3c5076e04ca024c00506a6024c096809b0b050116002806b0e2e1ae411e86d70aa20ed417c81e3008a0ddc0a583d309a2072404a818f0126004c578404585ca07ea012c02500921c9436880e5008901860b88004809300140308049004a05c4002825f00d90186024802500c20014036c3bd076a017a030c049004a001413680830651017e002826d026a160c19489030b8207da024c67f0e1e012415287108093012400283bd076a0d4c17f8583052a0fd404d404b876e0ecc49b40498322012c00281ad038219f422784550026012400a404b889e00141da801309621cdc43e8031800a0ed417980a300c2240c3ad84bf0b0500960188725004a00143a9873d037e16840b580270f0e1cec026828e804b001439283b5037e017c13a86ef004a0ef402280e705b21a242c1826b01b501160028275045e0dcc3444025800a1c940df85a10f0e015c27a82750e7a0a8c13683df004900c60188045005b0014089802d03da0b2410e402d800a06fc089817f160e00b41c582b70d0101160028113076a1c4414383bd06a6160c1fb83f5008a0e5433e831d04d608fa018c00500da0ed403d804b006101461d980168097001413a804b0156039c041868480970014038802709ea09d42c382a30156032c4a489750faa0b34312804b004b001403880cb037e039c16c80c50049012e07a888d02360dc4025805107e2104a012c005004e1f544ba83b50efe19e4314821700ae060c0c68141071207240128094818b001408983430692113c20281f680630ef401840ab84da0012045c071000901ee387807b000a1154227820300260c7203dc07b00d61c5c02b80ab01161c72055c0f507ba047409e88da81170fcc2aa8455089e022c49b409b80260fdc179867c80db01b400c403185fe00c2036c06d0366001413a817f0cd6020e56480a280df0874002406d800a0ed436b84fd07ce241a035c005089e115c038801280d3127400240558566257c3fa80e7041e0cf2020c1b30db900b636d833b0dad0026162817904c60b8c17d878511e1001e0bd800705761bbc2fb81b8800b076c07d81db00821ba41be8005001201ac2788587005a05ec21e811300aa1ab43b9819903d2054c39e80b70f96032c06c80d102761b8c0e586110c0e1814325806906aa149c1dc84a30ac215a412d826507a204c42ed406980d600140cc877309e227ec252851f0ad215bc222845f08c203a43d4404180d600b402081d900ab067c37480aa808300b400481ed0a12001403584f10b0e05ec21e8199008207a4374873d0d5a1dcc3c380b70f9623b406580d901a204ec37181c903961844303865100aa0d3c4ce8a07099a231c1bb4055800a02dc035819909e227ec252851f0ad215bc222846302ba01541f28386809309a403082e30349011e12d806c805b076c016819f0092011c0048005009210ec0bf86e90e7a02dc09a828b00d2037c3fa844f080e1154428826909220cac17d82fd06060f34041406991b21a241448217052a09f424782d706561134041404992be0acc4b480df02ea17dc46c404781c200b40cf802700d6002400286e90ee61e1c39e82a3008e032c06680d3051e063c27b809504b605740b18126808f13c44a48975111a1f5407880ed059a066c0c9403f8ee61e1c39e805705460502016c00900d600b40cc82e1045a2a34142827f140a148c19f80d504e619cc1c7402d81c200fc016829306fa01ac00480051476066427885870636035437482830d5a15b42b88273079e129429386470092260412985570bb2175c0a6840e807f03840168293004e01ac004819914d628ec06a828312ea15c41398123033213c427b888d046229c412980ef028603fa016c0e1001201ac06a88b70dd21cf2004c009000a1ba402386ee801300fc01681db000a00240bd82c50e6201bc0be800500d605240818177030e267c0d1402d83b600b2023ca5300d500b6002800900d6076404880e100d613a4002831b007e10ec1be86e900be1ab43b9873d0e4a09c422e8047090e151426a8a510f86026c1b581d300a60bc4017851d0a4e00b40c7882d02721f2a016c6e900be05e421d8211042e00b406289a900f21a24034835f08fa0e4a062c2970d120a2c58c4053942a031c3d44047800a01ac01f86e900be1c943b986ad0b0e05e427f8137099e0bc41778249039209c422e80d50f96063c0ca820b0302011c0b48116807f014c21e803f018a0b0c18340c5818a06ec07d40c580d603ec292800504f62a8406240fb800a002600480fa807f014c21e803f03b605260cf800702f605e413183ab0bee0cbc39e4053800a01ac0298a530011014e0ed80fb00a6067c374805e80a70384002858700d613a4013809106ea05e406a86e9089e11543b987870e7a077c4bc82710f96099c22e818f032a08440a487d50282014c0c041df8ee6001403584e906f2) (q (ReplayFast.packedGroup 6 0x19203cc17b00e1019600585a90a8a16244ff894f140a27b4167806480e3002c029c34504c500ae02f802b0d921b9c18d80691656024439a402b80be1ba4525800b02f202fc37484dd0a8a017c01681a7063610bc1f9845511fa1ab4368802701aa2904048873d00a60bbc3ea82e3005e0a5428e81f300f21a24015810c80cb05341ce405f80161c7436b86e90e4a16a402f817b0f2e0b8c131405f80161ba439285a9005a069c48d894f05c6117c217810f1582106c2bb820480b700b43c387570d220274370405994661ad202ac00b0cd215bc0f8404b80f6058c04d402d8dd200b2020c041030205fc0ca4025804a002a022c1e9061100461e2835305fe04143d486d10122004439e8161115900b60168045089e11544bc811102120bfc1348688808b002c016806d089e1514022830905f2078c14840458092015405f8082805b0064005802d009601b4022402d8876012c016811b01ce037c088866a805b0afc016404b8876113c036805908aa012c17088d71462032c0c7899d140e016a025c93700960bfc10c4059889e115447e800b0b5224dc48d82e303c501162a2800b02e605744b48001009d00b60cb807d005a15e42be80f9051900b60cb813a804b1b5c05b870e802f02fc02480d3002d000e1a08003067e036c02c861b0c69005e038808280171ba40054015811a0282005c01500160ef409a809306a6160c00b810902e2034c0064015804a002c0168015087a0ef409a804500be1d4c032805581a603a44bc402d804a002c02a802d07d6019428e881480cb04d400a83bd087a011418e80fb012a063c2f18455128101161fa8221008a040c1d7405f82f601761e2805c80ab0b841de813506a60bfc14a87db02e20982016c3bd026a04dc05f803f07ea0edc2c1402580160ef400a8113026a017c012400b805a002c00a8adf004a015435687730ea604840f586ee80ab16a4016801500162b7c012805502ce1f640834055804a00540be843f0262041c0c7816302ea0b6c3ad89f302a500963898024805b002c0e280148017002c39587730b0e01543a082e9005a1b7403281ef0e2501960308014805b0054496802c80ab161c00a872b11ee09c44c58712805b1c4c13888f6802b0054016805501a603a40168353002a154457980150aa204d42c14055826a05c42a88065002f0fd43ad80f103ca058c24d8016805b1ba4016877311fa0152039c33f06821d5c013803080ab00b435f80150e261dcc02a874101160b7c0b580730e661b72016c6e9004a005401686d104be08f435a8673013900b601280150aa204d4016809901a603a404989788133007c3a9823d0dde154409a81410f0e035444680eb01260be40f182b101f607240588094805b009400f8015005a0fac56480c2805b2b242a8813502e20b8406a8285031e0254066812d01260be405182690d81005600a802d0dd21dca00ac6e9002902064ae811e808302340b8804102ed005600a8025005a1b4439e8081031e0262040c02d0da2007c3a983c504f6020404fc2c705fe08aa00ac6e90029026606a87ca808306041a38405045d00c627c8990805b00b41de80310e561afc020818f02e61c643894041867e0d0409a81310eae009c279838900ae1b7409b82b7007e03bc110833c805b16a401886bf0e56163401681730e2609c448b402d8e56163419f83410b8604c43ab802709e623dc13883890e2600b402b80408063170c0184081826a04dc227803e806300940188a330d7501961a9858280630094170803080b7025434980e9129900c613883751466027404f81370d69002e012800b03321cf435681590ea50056012800b04be007c3a9801f038d002e00581990e7a00940bd843d026a00c40c7816302ea1f2c344875b0196040422a8407089e26a41818247002a031c134826705f6016c11180a9025500c609a844f006225e407d819e806304d401f80e9012a03a40184047813a1b6201fc0e5024603ea005c02503321cf435686d10102002c0c780bf0f961bbc0678939014d002e39e80250da2020409880270016035402386ef00ca035c01f4047826a04dc07780c302961a24093812d04421a3c181883701321ea2005c1310f0e009404086d10d5a060c00586ef0546035c051851d008e029c13780cf111901162e081488017002c09b8179024601120ccc8fd0049011609b81cf0582284c1e94025804a01140cc819c823305cc37787870ea6046414740738aa20ad4039419b81ce066a0d0c0fb047e067e0698094825304a436d419d833a07940d580f10936113c00b419d82fe02ac0cdc0df03510666012804500df0acc0374005848a00120cac34d0009064e11d8004821304240024191872a00120c6c1cd0009061e0fe800482cf059c002409f813e0012051c0a30009060613a800482fb06740024111822200120bbc357000905d60e08004817f06d4002406980d202fa0a8c15100090236046800482e706fc00240c3818600120b8c2f3000905a614d800482c706b4002415d841a00120a9ca790009052e16e800480e701cc0024013802600120a4c845000904860908004828706dc002407d80fa00120a0c457000904f6034817282771b3c00240f781ee001209cc069074904de27e8004826b0ed4002413385b20012098c5a1000904b64818004824f0abc00241238542) (ReplayFast.packedGroup 6 0x1200fc00b0012162413887cf0272036406881d301f90076003808d00da10fc0a8818d022e021200cc00700521b5a00bc90b03ba1ca200ac3e90e21004e003800b00ce1cba006c001000e002c36d80f70e8900260898007801600342c4801501c219cc35f80070012004c0d386c307961b241b680190d6a005c0b285050751005e00a800d04862b3400b83208033002c00380130012069c1e58173001a090c56680e10ce61afc08580330d7500560058009000e004c0208019034e0f2c00e832700120c3c00a401d8016001c020801300321e1c00481a707961ea40b9800d021602f439e4019801a23d400bc2e3002b001c006800906a603240554011801615a405a81c2800f004437480068023002c2c4800d00120b7c00a86bf0ce61ae426e82a5013a1ad450289ed059e0bdc31c83a30022069c36183cb0d920db40ff80c1008615c43ef4011801a113c0c88010802b003416f801f02d61c4c33f80ad064a23d4502823302de27b416783a9073e1da44b381470c3e007403a813e802302fc03680490105001e00386d0801b0004005801102e6003400980b3024605a42278934802700040b9806d089e10ec088815d033626740d0400d8016000400884dd0d7a002400981a7004e1d141e5874b002a003439440158002002c1b685890d0e03d45078599014a10540ea814d05e9004e000801700da113c0ae8934802300043748753000209dc35e400d800200240cb812480130004008800d0082002408c806d02ba0e82004c0010012097c0b5800d02e600442d482df064a171c12782590a3a06c409440118002097c004816b001a004400080410ee6254c10d81890e7a066c0888027009a1e1a008c00b09ba15142c785a914aa26e417582ed13de0ea410d8682801b0004005825f001205ac00f87130cfe254c374800707520bb452a40098002097c00486db0016000400680410ea616a44a7845f002201b4227815d061900460058001016e1ca426e86870b1e069c0138745041200bc3a5400d8002002c05b87290d0e1d04388809d000e16dc11c889907aa099c0c340098012002c00080410ea629541718189033603c414a802315250026000825f00121ba40034009800209dc12f400780021c9400f8752800300040378019000e002400a873c8013002c0038001016e00242fb845908a2087c0d989508013002c05b81550001001e005800703da000401680b7016605cc091804e800f002c2d48001005a001c059891b02e60604171812302d225440bf85c1052a19aa003c1b30003001c00480350016001c01681a70002003400983cb0021004e003800101021cf2008c3c5005a0204005878706121bbc3d4853f03a20042006c00702be0022000c00b0012001c0168001002602cc1ba8013001a1cac023400d84e20b8413f843d089e063c091803f02d2003407d80ec8027002c162817b078a00b40d381790672004c154400180160f1401687170e1e057c36b81d100020bfc1a9853f020a004438e4013879600f2008c00b09c616241b68427065a021c14e8af905c615bc0ad83c88013001c00480e10022004c15683ad005a02043c380450ddd004e03587250b6e25cc044401180120384016800700560f14040872501aa004404f4009800e0094156800b09ba00b4003802b0026069c1e580590012027401c869c8027002c003802500d600b400982ad0dae02cc00586b9005a1c5c38984dd005616241e281a707961c741b685410a0a17fc01883e507c20d3c09780c508be15f410340258016137401680070b12069c012837505c20b3c4f683cb00a628cc35f86bb0d922ca450c836d03fe0302029c6c316561cba012c00b005a001c0158589078a069c38b86b90e1e0f2c38e836d01ea166418c80251181011606a823102c20172015c00b034e0f2c37d402585c606f2003c00700560094005854503da1ba402240258056001c00585450b8613940f68589005a00944f782e100b602740328427007100960f681e9004900ee005807700c900ae005800703da00b401580b3001600b4070802709ca15140f68589034e0c6c37487250d5a1e1c184802f00d2169406a888d01d60be40a1818b0846169c0ab402f8016015c2a289ef06da053c02a89e90a821414480402b8016001c272802d0b52002401584090df6253c2308465005e027401cc00b007200ec08a8690805f002c20486fb09ca162433f87170d720db44f485ff0a8214141c183e1073500ae0168007001200ac17080648057002c00381ed0b52253c22f802d034e1c741048024801301cc35f4007801200ac0bd86e9005e001c00584dd0a8a162401685a900e21b84213836d1236230425e82990db20aec125402f80161b5c02987248057002c016800908121bec2c4831b0dd2151426e89ef00561bbc37086770d6a27fc1b685af118209342a084bd01ea03cc246823703ae00bc31b8529073500ae005802d0012102437d85890dd213742a2802b01c21e1c1b688c1011e12f407580f505c6072404b873c8057002c004802d0b121374015854513de16a44a7846105c227b416782f70c66017c048800b0d761cbc06a8b250499017e00585890272074c1b7402b8016151401684090df61c5c36b86b9118203d438782b900ed002602f802b02f61ba403c8007800e1bbc39e80bf001101e617080790dba))) (q (ReplayFast.packedGroup 4 0xaaa004c003001a2b0c06588d7000b2b0c389867f0e4a00cc00c40038dd2002c00184e503da00342c48259006e2b0c12e8325063e051400280090ee60f8c32f82cd0a8e279c282825106fe0eea004c00b001a09642c4831f09ca0c940a2825d03da00dc04e83bf0b9201fc0e88010800b002c00682590b122b0c18f84e5064a051412e81ed006e1c4c3928033077e00442e440038dd2113c00680030dde19dc36e839900661b6422a83bf102a25441d983ad0a3a04740c980fe8007001c0058589089e10f407b80030026115400489790e7a006c03182bd084e0db40f0807704aa0ecc1d68005080d002600380090016003400c82db01ee004c0d384dd0b1227b41df88d710ca172450280d9059e0f2c13f8569027a0d9457c842706da06140574003800e002c07b81a7001a13742c48293035e005416d85e306ea1f3c01080030ee61e1c233800f07960b9c3d4842706da07fc3f1860504ba0e0a001c0070016002400684dd002a178c16d87cf00420a4c1ba80f7034e0efc01983cb0eae1d8c2138002802b1c4c33f82a50e4900363748001002a1ba400380010db61c4400b8001000e002c227843d0e22291c3a9800d0db61a1c3a0858913da0b3c50282f70c5a18cc1d1801f0e5202e403182bd084e0db40f0803b04aa0eb418a8407117e) (q (ReplayFast.packedGroup 2 0x15144f781ea800b001c001800103da0374071867d000a002c046801d0166012a002c0070016000c06e80e30cfa19fc3898001001a09642728ac30e4a0c94152816302ca1c3c09983a9017611541d6844f00a20522000c6e90002001c0058003001a1374002890b00121bbc39e80f70026006c15e842700ee) (ReplayFast.packedGroup 1 0x700c2002c2c4800d0006032c00084e504b2001416d82810f9e0c942b8816502da29f411280b50386))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470950 : (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) p2470950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h22 h28 h48 h56 h58 h60 h64 h89 h93 h94 h106 h110 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1008,(R u110 (R u106 Z2148 106) 110),Z3317⟩,⟨(R u7 Z305 7),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2481,Z3904⟩,⟨Z520,Z1584,Z2689,(R Z4007 u22 22)⟩,⟨(R Z808 u78 78),Z1836,(R u121 Z2942 121),(R Z4107 u48 48)⟩⟩,⟨⟨(R u1 Z43 1),(R Z1072 u69 69),Z2221,Z3382⟩,⟨(R u7 Z341 7),(R (R Z1365 u28 28) u155 155),(R (R Z2562 u58 58) u178 178),(R Z3925 u48 48)⟩,⟨Z574,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u56 Z2755 56),Z4028⟩,⟨(R Z887 u22 22),(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z4131⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),Z2267,Z3610⟩,⟨(R u65 Z415 65),Z1432,Z2630,Z3947⟩,⟨Z705,(R u37 (R u1 Z1672 1) 37),(R u56 Z2807 56),Z4065⟩,⟨Z909,(R u110 (R u101 Z1933 101) 110),(R u121 (R u93 Z3150 93) 121),Z909⟩⟩,⟨⟨Z179,Z1209,Z2394,Z3696⟩,⟨Z480,(R u14 Z1519 14),(R u56 Z2654 56),Z3987⟩,⟨Z758,Z1754,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4084⟩,⟨Z948,(R u56 Z2023 56),Z3240,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1018,Z2170,Z3322⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1336 u89 89) u94 94) u122 122),(R u57 Z2497 57),Z3910⟩,⟨Z529,Z1589,(R (R Z2699 u120 120) u124 124),(R Z4012 u22 22)⟩,⟨(R u65 Z843 65),(R Z1842 u164 164),(R u60 (R u57 Z3001 57) 60),Z4113⟩⟩,⟨⟨(R u65 Z66 65),Z1125,Z2232,Z3390⟩,⟨(R u71 Z361 71),(R Z1388 u89 89),Z2586,Z3929⟩,⟨Z593,Z1638,(R u56 Z2767 56),Z4035⟩,⟨Z894,(R u101 Z1892 101),(R u57 Z3106 57),Z4145⟩⟩,⟨⟨Z153,(R u71 Z1172 71),(R u110 (R u101 Z2310 101) 110),Z3635⟩,⟨(R Z436 u89 89),(R Z1445 u124 124),Z2642,Z3952⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u56 Z2815 56),Z4069⟩,⟨Z917,(R u110 (R u101 Z1939 101) 110),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z917⟩⟩,⟨⟨Z183,Z1220,Z2409,Z3813⟩,⟨(R Z487 u78 78),Z1560,(R u60 (R u56 Z2658 56) 60),(R Z3992 u48 48)⟩,⟨(R u14 Z769 14),Z1761,(R u57 Z2923 57),(R Z4090 u48 48)⟩,⟨Z964,Z2055,Z3260,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1022,(R Z2193 u171 171),Z3327⟩,⟨(R u71 Z327 71),(R (R Z1340 u94 94) u122 122),(R u121 Z2516 121),Z3915⟩,⟨Z545,(R u93 Z1594 93),(R u101 Z2736 101),Z4019⟩,⟨Z866,Z1865,(R u57 Z3011 57),(R Z4119 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1135 7),(R u106 Z2251 106),Z3488⟩,⟨(R u71 Z366 71),(R Z1393 u89 89),(R Z2592 u122 122),Z3937⟩,⟨Z597,(R Z1653 u94 94),Z2786,Z4039⟩,⟨Z901,(R u101 Z1899 101),(R u121 Z3132 121),(R Z4151 u48 48)⟩⟩,⟨⟨Z158,Z1187,(R u110 Z2358 110),Z3651⟩,⟨(R u14 Z446 14),(R (R u93 (R Z1494 u89 89) 93) u94 94),Z2646,Z3958⟩,⟨(R u71 Z736 71),Z1724,(R Z2855 u120 120),Z4074⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),Z3211,Z926⟩⟩,⟨⟨Z188,(R u57 Z1239 57),Z2420,Z3868⟩,⟨Z499,Z1572,(R u60 Z2662 60),Z3998⟩,⟨Z790,Z1788,(R u57 Z2927 57),Z4094⟩,⟨Z982,(R u57 Z2080 57),Z3293,Z982⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u93 Z1058 93),Z2217,Z3353⟩,⟨(R u71 (R Z333 u69 69) 71),Z1358,(R u121 Z2529 121),Z3919⟩,⟨(R (R Z569 u28 28) u140 140),Z1604,(R u101 Z2745 101),Z4023⟩,⟨Z879,Z1869,(R u57 Z3015 57),Z4123⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),Z2258,Z3501⟩,⟨(R u71 Z370 71),Z1425,(R Z2616 u179 179),Z3942⟩,⟨(R (R Z647 u69 69) u78 78),Z1657,Z2798,Z4044⟩,⟨Z905,(R u37 Z1906 37),(R u121 Z3142 121),Z4157⟩⟩,⟨⟨Z162,(R u56 Z1200 56),(R u110 Z2369 110),Z3666⟩,⟨(R u14 Z457 14),(R u93 (R Z1499 u89 89) 93),Z2650,Z3982⟩,⟨(R u71 Z746 71),(R u106 Z1749 106),(R u56 Z2875 56),Z4080⟩,⟨Z940,(R u101 (R u71 Z1988 71) 101),(R (R Z3233 u64 64) u191 191),Z940⟩⟩,⟨⟨Z289,(R u57 Z1251 57),Z2467,Z3900⟩,⟨Z512,(R u93 Z1580 93),(R u60 Z2667 60),(R Z4003 u22 22)⟩,⟨Z802,Z1814,(R u121 Z2936 121),Z4102⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),(R (R Z3311 u120 120) u124 124),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1009,(R u106 Z2152 106),Z3318⟩,⟨(R u7 Z306 7),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2486,Z3905⟩,⟨Z522,Z1585,(R (R Z2694 u120 120) u124 124),(R Z4009 u22 22)⟩,⟨Z811,(R Z1839 u164 164),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4108⟩⟩,⟨⟨(R u1 Z44 1),Z1106,Z2222,Z3384⟩,⟨(R u7 Z342 7),(R (R Z1366 u28 28) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3926 u48 48)⟩,⟨Z577,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2758,Z4029⟩,⟨(R Z889 u22 22),(R u101 Z1889 101),(R u121 Z3040 121),(R Z4140 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),Z2276,Z3612⟩,⟨(R u65 Z418 65),Z1434,Z2633,Z3948⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2808 56),Z4066⟩,⟨Z910,(R u110 (R u101 Z1936 101) 110),Z3158,Z910⟩⟩,⟨⟨Z180,Z1210,Z2398,Z3754⟩,⟨(R u106 Z481 106),Z1553,(R u60 Z2655 60),Z3988⟩,⟨(R u14 Z759 14),(R u106 Z1755 106),(R u57 Z2919 57),Z4087⟩,⟨Z952,(R u56 Z2027 56),Z3253,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1019,Z2183,Z3323⟩,⟨(R u71 Z320 71),(R (R (R Z1337 u89 89) u94 94) u122 122),(R u57 Z2499 57),Z3912⟩,⟨Z535,(R u93 Z1590 93),(R u101 Z2729 101),(R Z4015 u22 22)⟩,⟨(R u65 Z849 65),(R Z1843 u164 164),(R u60 (R u57 Z3002 57) 60),Z4116⟩⟩,⟨⟨(R u65 Z67 65),(R Z1126 u94 94),(R u60 Z2233 60),Z3424⟩,⟨(R u71 Z362 71),(R Z1389 u89 89),(R Z2588 u122 122),Z3930⟩,⟨Z594,Z1639,Z2770,Z4036⟩,⟨Z895,(R u101 Z1895 101),(R u57 Z3110 57),Z4146⟩⟩,⟨⟨Z155,(R u71 Z1174 71),(R u110 (R u101 Z2311 101) 110),Z3641⟩,⟨Z440,(R Z1446 u124 124),Z2643,(R Z3953 u48 48)⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),Z2817,Z4071⟩,⟨Z919,(R u110 (R u101 Z1940 101) 110),(R (R (R Z3183 u46 46) u58 58) u190 190),Z919⟩⟩,⟨⟨Z184,Z1222,Z2411,Z3823⟩,⟨Z493,Z1562,(R u56 Z2659 56),Z3993⟩,⟨(R u14 Z770 14),Z1765,(R u57 Z2924 57),Z4091⟩,⟨Z966,(R Z2060 u120 120),Z3261,Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1050,(R Z2194 u171 171),Z3328⟩,⟨(R u71 Z330 71),Z1341,(R u121 Z2519 121),Z3916⟩,⟨Z546,(R u93 Z1595 93),(R u101 Z2738 101),Z4020⟩,⟨Z868,Z1866,(R u57 Z3012 57),Z4120⟩⟩,⟨⟨Z87,(R u7 Z1137 7),(R u106 Z2253 106),Z3491⟩,⟨(R u71 Z367 71),Z1421,(R Z2593 u122 122),Z3938⟩,⟨Z598,(R Z1654 u94 94),Z2788,Z4040⟩,⟨Z902,(R u101 Z1901 101),(R u121 Z3136 121),(R Z4152 u48 48)⟩⟩,⟨⟨Z159,(R u56 Z1189 56),(R u110 (R u106 Z2361 106) 110),Z3661⟩,⟨(R u14 Z451 14),(R (R u93 (R Z1495 u89 89) 93) u94 94),Z2647,Z3959⟩,⟨(R u71 Z739 71),Z1728,(R Z2856 u120 120),Z4077⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),Z3225,Z932⟩⟩,⟨⟨Z189,(R u57 Z1244 57),Z2434,Z3895⟩,⟨Z500,(R Z1574 u29 29),(R u60 (R u56 Z2664 56) 60),(R Z3999 u22 22)⟩,⟨Z791,Z1791,(R u57 Z2928 57),Z4099⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 (R u106 Z2093 106) 121),Z3294,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1060 93),Z2218,Z3357⟩,⟨Z334,(R (R Z1362 u28 28) u155 155),(R u121 Z2532 121),Z3920⟩,⟨(R (R Z570 u28 28) u140 140),Z1606,Z2748,Z4024⟩,⟨Z880,(R u37 Z1873 37),(R u121 Z3036 121),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1149 7),(R u106 Z2260 106),Z3505⟩,⟨Z386,Z1426,(R Z2618 u179 179),Z3943⟩,⟨(R u14 Z658 14),(R Z1658 u94 94),Z2799,Z4045⟩,⟨Z906,(R u37 Z1908 37),(R u121 Z3143 121),Z4160⟩⟩,⟨⟨Z163,(R u56 Z1201 56),(R u110 (R u106 Z2372 106) 110),Z3670⟩,⟨Z469,(R u14 Z1512 14),Z2651,Z3984⟩,⟨(R u71 Z748 71),Z1750,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4081⟩,⟨Z944,(R u101 (R u71 Z1997 71) 101),(R (R Z3234 u64 64) u191 191),Z944⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1288,Z2469,(R Z3901 u22 22)⟩,⟨Z514,(R u93 Z1581 93),Z2676,(R Z4004 u22 22)⟩,⟨Z803,Z1817,(R u121 Z2937 121),Z4103⟩,⟨Z999,(R u121 Z2106 121),(R (R Z3312 u120 120) u124 124),Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1014,(R u110 (R u106 Z2161 106) 110),Z3319⟩,⟨(R u7 Z315 7),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2488,Z3906⟩,⟨Z523,Z1586,(R (R Z2695 u120 120) u124 124),(R (R Z4010 u22 22) u48 48)⟩,⟨(R u1 Z814 1),(R Z1840 u164 164),Z2999,Z4109⟩⟩,⟨⟨(R u1 Z45 1),(R Z1123 u94 94),Z2223,Z3385⟩,⟨(R u7 Z343 7),Z1372,(R (R Z2565 u58 58) u178 178),Z3927⟩,⟨Z581,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2764 56),Z4032⟩,⟨Z891,(R u101 Z1890 101),(R u121 Z3041 121),Z4141⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),(R (R Z2299 u46 46) u173 173),Z3613⟩,⟨(R u65 Z424 65),Z1437,Z2639,Z3949⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2811 56),Z4067⟩,⟨Z913,(R u101 Z1937 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z913⟩⟩,⟨⟨Z181,Z1213,Z2401,Z3756⟩,⟨(R u106 Z482 106),Z1558,(R u60 Z2656 60),Z3989⟩,⟨(R u14 Z761 14),Z1757,(R u57 Z2920 57),Z4088⟩,⟨Z958,(R u56 Z2030 56),Z3258,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1020,Z2188,Z3324⟩,⟨(R u71 Z321 71),(R (R Z1338 u89 89) u122 122),(R u57 Z2503 57),Z3913⟩,⟨Z540,(R u93 Z1591 93),(R u101 Z2732 101),(R Z4016 u22 22)⟩,⟨(R Z859 u89 89),(R Z1844 u164 164),(R u60 (R u57 Z3003 57) 60),Z4117⟩⟩,⟨⟨(R u65 Z68 65),(R Z1127 u94 94),(R u60 Z2243 60),Z3425⟩,⟨(R u71 Z364 71),(R Z1390 u89 89),(R Z2589 u122 122),Z3935⟩,⟨Z595,Z1641,(R Z2778 u22 22),Z4037⟩,⟨Z897,(R u101 Z1896 101),(R u57 Z3111 57),(R Z4147 u48 48)⟩⟩,⟨⟨Z156,(R u71 Z1175 71),(R u101 Z2317 101),Z3644⟩,⟨(R u14 Z441 14),(R u93 Z1487 93),Z2644,Z3954⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),Z2824,(R Z4072 u48 48)⟩,⟨Z922,(R u101 Z1941 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z922⟩⟩,⟨⟨Z185,Z1225,Z2414,Z3854⟩,⟨Z496,Z1563,(R u56 Z2660 56),Z3994⟩,⟨(R u14 Z772 14),Z1773,(R u57 Z2925 57),Z4092⟩,⟨Z970,Z2064,Z3262,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u93 Z1051 93),(R Z2195 u171 171),Z3351⟩,⟨(R u71 Z331 71),Z1353,(R u121 Z2523 121),Z3917⟩,⟨Z548,Z1597,(R u101 Z2740 101),Z4021⟩,⟨Z873,Z1867,(R u57 Z3013 57),Z4121⟩⟩,⟨⟨Z88,(R u7 Z1139 7),Z2254,Z3495⟩,⟨(R u71 Z368 71),Z1422,Z2594,Z3940⟩,⟨(R u93 Z637 93),(R Z1655 u94 94),Z2796,Z4042⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),Z4153⟩⟩,⟨⟨Z160,(R u56 Z1191 56),(R u110 (R u106 Z2366 106) 110),Z3663⟩,⟨(R u14 Z452 14),(R (R u93 (R Z1496 u89 89) 93) u94 94),(R u56 Z2648 56),(R Z3980 u22 22)⟩,⟨(R u71 Z742 71),(R Z1734 u42 42),(R Z2857 u120 120),Z4078⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z3231,Z935⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u57 Z1245 57),(R u110 Z2464 110),Z3896⟩,⟨Z503,(R Z1577 u29 29),(R u60 (R u56 Z2665 56) 60),(R Z4000 u22 22)⟩,⟨Z794,Z1799,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4100⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 (R u106 Z2096 106) 121),Z3300,(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u93 Z1064 93),Z2219,Z3359⟩,⟨(R u7 Z339 7),(R (R Z1363 u28 28) u155 155),Z2541,Z3923⟩,⟨(R (R Z571 u28 28) u140 140),Z1608,Z2753,Z4026⟩,⟨Z884,(R u37 Z1879 37),(R u121 Z3037 121),Z4129⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1161 71),(R u106 Z2262 106),Z3506⟩,⟨Z387,Z1428,(R Z2619 u179 179),Z3945⟩,⟨(R u14 Z664 14),Z1659,(R Z2800 u120 120),Z4048⟩,⟨Z907,(R u37 Z1911 37),(R u121 (R u93 Z3144 93) 121),Z4161⟩⟩,⟨⟨Z164,(R u56 Z1202 56),(R u110 (R Z2379 u78 78) 110),Z3690⟩,⟨(R u106 Z470 106),Z1513,(R u60 (R u56 Z2652 56) 60),Z3985⟩,⟨(R u71 Z749 71),(R u106 Z1752 106),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4082⟩,⟨Z945,(R u101 (R u71 Z1999 71) 101),(R (R Z3235 u64 64) u191 191),Z945⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1305,(R u110 Z2475 110),(R Z3902 u22 22)⟩,⟨Z515,(R u93 Z1582 93),Z2677,(R Z4005 u22 22)⟩,⟨Z804,Z1818,(R u121 Z2939 121),Z4104⟩,⟨Z1002,(R u121 Z2109 121),(R (R Z3315 u120 120) u124 124),Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1017,(R (R u106 Z2167 106) u122 122),Z3321⟩,⟨(R u7 Z316 7),Z1328,(R u57 Z2490 57),Z3909⟩,⟨Z525,Z1588,(R (R Z2698 u120 120) u124 124),(R Z4011 u22 22)⟩,⟨(R u65 Z840 65),(R Z1841 u164 164),(R u60 (R u57 Z3000 57) 60),Z4112⟩⟩,⟨⟨(R u65 Z64 65),(R Z1124 u94 94),(R u60 Z2231 60),Z3386⟩,⟨(R u7 Z344 7),Z1384,(R (R Z2567 u58 58) u178 178),Z3928⟩,⟨Z587,Z1637,(R u56 Z2765 56),Z4033⟩,⟨Z892,(R u101 Z1891 101),Z3105,Z4142⟩⟩,⟨⟨Z141,(R u71 Z1171 71),(R u110 (R u101 Z2304 101) 110),Z3632⟩,⟨(R u65 Z431 65),(R Z1444 u124 124),Z2641,Z3950⟩,⟨(R u7 Z719 7),(R u101 (R u65 Z1692 65) 101),(R u56 Z2813 56),Z4068⟩,⟨Z914,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z914⟩⟩,⟨⟨Z182,Z1219,(R Z2404 u48 48),Z3774⟩,⟨(R u106 Z486 106),Z1559,Z2657,Z3991⟩,⟨Z764,(R u106 Z1758 106),(R u57 Z2922 57),(R Z4089 u48 48)⟩,⟨Z961,(R Z2033 u48 48),Z3259,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1021,(R Z2191 u171 171),Z3325⟩,⟨(R u71 Z322 71),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2511,Z3914⟩,⟨Z541,(R u93 Z1592 93),(R u101 Z2734 101),Z4017⟩,⟨Z864,Z1856,(R u57 Z3010 57),(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1128 u94 94),(R u106 Z2250 106),Z3427⟩,⟨(R u71 Z365 71),(R Z1391 u89 89),(R Z2591 u122 122),Z3936⟩,⟨Z596,Z1642,Z2784,Z4038⟩,⟨Z899,(R u101 Z1898 101),(R u57 Z3117 57),(R Z4148 u48 48)⟩⟩,⟨⟨Z157,Z1182,(R u110 (R u106 Z2356 106) 110),Z3645⟩,⟨Z443,(R u93 Z1493 93),Z2645,Z3955⟩,⟨(R u71 Z733 71),Z1712,Z2843,Z4073⟩,⟨Z924,Z1958,(R (R Z3206 u94 94) u122 122),Z924⟩⟩,⟨⟨Z187,(R Z1231 u120 120),Z2418,Z3866⟩,⟨Z497,Z1571,(R u60 Z2661 60),Z3997⟩,⟨Z775,Z1787,(R u57 Z2926 57),Z4093⟩,⟨Z971,(R u57 Z2076 57),Z3263,Z971⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u93 Z1054 93),Z2215,Z3352⟩,⟨(R u71 Z332 71),Z1355,(R u121 Z2525 121),Z3918⟩,⟨(R (R Z567 u28 28) u140 140),Z1598,(R u101 Z2742 101),Z4022⟩,⟨Z878,Z1868,(R u57 Z3014 57),Z4122⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1146 7),Z2256,Z3500⟩,⟨(R u71 Z369 71),Z1423,(R Z2615 u179 179),(R Z3941 u22 22)⟩,⟨(R u93 Z644 93),(R Z1656 u94 94),Z2797,(R Z4043 u48 48)⟩,⟨Z904,Z1905,(R u121 (R u93 Z3138 93) 121),Z4156⟩⟩,⟨⟨Z161,Z1199,(R u110 (R u106 Z2367 106) 110),Z3665⟩,⟨Z454,(R (R u93 (R Z1498 u89 89) 93) u94 94),(R u60 Z2649 60),Z3981⟩,⟨(R u71 Z745 71),(R Z1737 u42 42),(R u56 Z2863 56),Z4079⟩,⟨Z938,(R u37 (R u7 Z1974 7) 37),(R (R Z3232 u64 64) u191 191),Z938⟩⟩,⟨⟨Z285,(R u57 Z1250 57),(R u110 Z2465 110),Z3899⟩,⟨Z509,(R Z1579 u29 29),(R u56 Z2666 56),(R Z4002 u22 22)⟩,⟨Z801,Z1813,(R u121 Z2935 121),Z4101⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 (R u106 Z2100 106) 121),Z3306,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1067 93),Z2220,Z3372⟩,⟨(R u7 Z340 7),(R (R Z1364 u28 28) u155 155),Z2560,Z3924⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u56 Z2754 56),(R Z4027 u48 48)⟩,⟨(R Z885 u22 22),(R u37 Z1880 37),(R u121 Z3038 121),Z4130⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1163 71),(R u106 Z2264 106),Z3545⟩,⟨(R u1 Z389 1),Z1431,Z2625,Z3946⟩,⟨(R (R (R u14 Z676 14) u46 46) u142 142),(R u37 (R u1 Z1666 1) 37),Z2806,Z4049⟩,⟨Z908,(R u101 Z1932 101),(R u121 (R u93 Z3149 93) 121),Z4167⟩⟩,⟨⟨Z178,(R Z1203 u22 22),Z2382,Z3691⟩,⟨(R u106 Z476 106),(R u14 Z1516 14),(R u56 Z2653 56),Z3986⟩,⟨(R u71 Z751 71),(R u106 Z1753 106),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4083⟩,⟨Z947,(R u101 (R u71 Z2000 71) 101),(R (R Z3236 u64 64) u191 191),Z947⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u110 Z2477 110),Z3903⟩,⟨Z519,(R u93 Z1583 93),Z2683,(R Z4006 u22 22)⟩,⟨(R Z806 u78 78),Z1825,(R u121 Z2940 121),Z4106⟩,⟨Z1004,(R u110 (R u106 Z2144 106) 110),(R (R Z3316 u120 120) u124 124),Z1004⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470950 ok2470950)
