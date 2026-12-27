import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2429745 : Store4 := (node (node (node (node (node (lf 286725) (lf 303125) (lf 1876069) (lf 3277119)) (node (lf 10805715085) (lf 40136939708425) (lf 68726792478821) (lf 3195245)) (node (lf 2617548835) (lf 114912724066449) (lf 13577312605488510795824) (lf 16107044888)) (node (lf 129204227498147) (lf 53332555767837) (lf 14093884496544902529118) (lf 17046683715))) (node (node (lf 10000375941) (lf 8388976669) (lf 65427854647335) (lf 3490121)) (node (lf 1946361877) (lf 745551) (lf 132507057873069) (lf 3375481)) (node (lf 6778331173) (lf 1744981) (lf 1007667) (lf 136349911810076)) (node (lf 792728653582860428) (lf 123709890863261) (lf 3293443) (lf 15302516836))) (node (node (lf 40134926082057) (lf 1728707) (lf 132506789404841) (lf 3424597)) (node (lf 1269787) (lf 7315529805) (lf 8855504637150434525356) (lf 3359103)) (node (lf 56627600613411) (lf 1728711) (lf 25233924214) (lf 139649252048936)) (node (lf 11745452199) (lf 17114603743) (lf 3326223) (lf 138552693194836))) (node (node (lf 112711552966797) (lf 117111478853765) (lf 9150666052578913616040) (lf 3514795)) (node (lf 990879889489084556) (lf 647239) (lf 140203907735783) (lf 16107044871)) (node (lf 1333091880732508196) (lf 104576584825608357357961242) (lf 2072827) (lf 1695811)) (node (lf 11879702697) (lf 1013431976446263456) (lf 3424553) (lf 139653412798566)))) (node (node (node (lf 1335429) (lf 1515689) (lf 1603340847750594596) (lf 3178821)) (node (lf 11879456905) (lf 1477224663142154248) (lf 62129722662957) (lf 3244399)) (node (lf 15235063971) (lf 132505178546321) (lf 132507192107185) (lf 92369446043676)) (node (lf 1053937981860438178) (lf 105181121531399715726917660) (lf 14093884494345342271550) (lf 116561655005256))) (node (node (lf 13221666949) (lf 12349472928) (lf 13208400242012120989734) (lf 3244363)) (node (lf 5704458261) (lf 1695949) (lf 139104396091621) (lf 3473785)) (node (lf 88255274378863047984037892) (lf 1531274456545771588) (lf 13651140118577370775602) (lf 11274838056)) (node (lf 1062946280693858444) (lf 139103053717661) (lf 3449251) (lf 16107823216))) (node (node (lf 110512261111941) (lf 55530505183301) (lf 132506789388489) (lf 3359067)) (node (lf 1286173) (lf 14027432133) (lf 1957999) (lf 3539327)) (node (lf 11342766243) (lf 16711885013) (lf 16712007864) (lf 11543371820)) (node (lf 1450033) (lf 53332690051153) (lf 3424537) (lf 131956428636256))) (node (node (lf 9961593105864873607174) (lf 125907840311429) (lf 109412288176133265261609002) (lf 3375461)) (node (lf 6375612447) (lf 1695943) (lf 140203773485231) (lf 10469212184)) (node (lf 1333091880732491784) (lf 14832853147) (lf 2056427) (lf 14228676692)) (node (lf 132503030833321) (lf 7181475939) (lf 3522861) (lf 138555109113976)))) (node (node (node (lf 1089541) (lf 16845725851) (lf 130307766132933) (lf 3342661)) (node (lf 7674638256168252833928) (lf 8560262142083443769540) (lf 68726792429645) (lf 3408241)) (node (lf 1351717) (lf 1728595) (lf 1085498367650955440) (lf 109961632350236)) (node (lf 7315234853) (lf 123709890977949) (lf 17114710238) (lf 131954818023496))) (node (node (lf 319495) (lf 12349472928) (lf 1071984270166769830) (lf 3178833)) (node (lf 10470203524) (lf 1794255) (lf 139104396091565) (lf 3219847)) (node (lf 95119098552453) (lf 121510330785989) (lf 16779067602) (lf 13892911144)) (node (lf 7449485359) (lf 9298154428528259072156) (lf 3211529) (lf 16913129596))) (node (node (lf 109962438246537) (lf 55531042021381) (lf 128108474212521) (lf 3211615)) (node (lf 88521223397525) (lf 15906480325) (lf 62129856897071) (lf 11543085063)) (node (lf 11745419427) (lf 123709622493385) (lf 8523849851) (lf 125355869110316)) (node (lf 26941055115281) (lf 1585320401457348640) (lf 3195163) (lf 126459138850916))) (node (node (lf 13825851536) (lf 8412634141899923931268) (lf 15906726059) (lf 3506533)) (node (lf 53328528793625) (lf 62128917192781) (lf 9372026984762365821102) (lf 1597464)) (node (lf 8560118009301034123400) (lf 14698569883) (lf 1711436586065690716) (lf 15435874371)) (node (lf 11879653521) (lf 106993846205060452603936802) (lf 3326257) (lf 11879653521)))) (node (node (node (lf 4630814725) (lf 16778608794) (lf 1044961022799544484) (lf 3375433)) (node (lf 1677893651) (lf 8560262142083443769480) (lf 110016824881924623630434348) (lf 3539313)) (node (lf 3020234789) (lf 12470404363979179180050) (lf 974931) (lf 123155772080156)) (node (lf 95119232770189) (lf 123709890928845) (lf 3195139) (lf 14227767375))) (node (node (lf 22541666164741) (lf 680003) (lf 128108608659657) (lf 3227987)) (node (lf 153933775577108) (lf 1053962173398220994) (lf 130307497500845) (lf 3441021)) (node (lf 774711505958748292) (lf 972894631594852500) (lf 2039929) (lf 126455112319016)) (node (lf 7449600047) (lf 69825498701855) (lf 3211535) (lf 125358553464916))) (node (node (lf 95118293082253) (lf 117111747322053) (lf 136904835670185) (lf 3408225)) (node (lf 121506572230805) (lf 15906480269) (lf 110620845065368920025317422) (lf 1695751)) (node (lf 1035923583082487970) (lf 1117015867454554312) (lf 8523833435) (lf 138550008840236)) (node (lf 11216124826914795126800) (lf 1013431976714764496) (lf 3227943) (lf 139653278580836))) (node (node (lf 5435957257) (lf 12027736546106338197510) (lf 9224444023324234498218) (lf 3457383)) (node (lf 10805813393) (lf 101553310987325458780586000) (lf 62129856946225) (lf 14227767320)) (node (lf 96218878664867) (lf 68725987057755) (lf 139105000063196) (lf 16643981379)) (node (lf 417827) (lf 15772475619) (lf 3522869) (lf 417827))))) (node (node (node (node (lf 548869) (lf 169328146415636) (lf 59930162520133) (lf 3326271)) (node (lf 11879456909) (lf 44535120437257) (lf 59930565189677) (lf 3244397)) (node (lf 87650737709102135901454371) (lf 132506252353741) (lf 1657386792661942320) (lf 16643981336)) (node (lf 15772000427) (lf 68725987057741) (lf 14093884496544902529086) (lf 17047249022))) (node (node (lf 11074117765) (lf 173731159048220) (lf 13208400242012121219142) (lf 3539273)) (node (lf 46731190542357) (lf 745539) (lf 139104127639781) (lf 3408249)) (node (lf 55528088969221) (lf 51132995625029) (lf 811091) (lf 138548935098396)) (node (lf 1062946280693907620) (lf 139103322218653) (lf 3326211) (lf 15435874383))) (node (node (lf 79791760533807327459983364) (lf 1859779) (lf 136904835915977) (lf 3473749)) (node (lf 1270031589472165906) (lf 6241755205) (lf 9298240007368015970476) (lf 3383707)) (node (lf 56628003282983) (lf 122060287918278) (lf 3080313) (lf 11543273516)) (node (lf 16040452267) (lf 17114587355) (lf 3358995) (lf 139652204838996))) (node (node (lf 918820095555379332) (lf 125907571875973) (lf 1925227) (lf 3539297)) (node (lf 990878240020267148) (lf 778319) (lf 132507192058031) (lf 16643981319)) (node (lf 10920688686960707141640) (lf 14967087323) (lf 17114816747) (lf 1597519)) (node (lf 16174686383) (lf 1013430876934635680) (lf 3457321) (lf 136355548954736)))) (node (node (node (lf 1597573) (lf 2039993) (lf 1603336999258325028) (lf 3195205)) (node (lf 14026940553) (lf 1477224663142137864) (lf 68727060930637) (lf 3285391)) (node (lf 11476983971) (lf 8855446076609906966728) (lf 1085498367919587536) (lf 94568469331996)) (node (lf 1417261) (lf 105181121517887267174711324) (lf 140204511707358) (lf 123158724870216))) (node (node (lf 13221798021) (lf 1507504) (lf 1071984270166999238) (lf 3260747)) (node (lf 5704491029) (lf 1679555) (lf 132507057823949) (lf 3506553)) (node (lf 95119098552483) (lf 1531274456545771540) (lf 2056419) (lf 13087604776)) (node (lf 1433647) (lf 139103053652125) (lf 3482023) (lf 16643981391))) (node (node (lf 92368641532036) (lf 55531042054213) (lf 132506789388457) (lf 3178845)) (node (lf 18143888236565) (lf 14832771277) (lf 62129856929895) (lf 196615)) (node (lf 127004935774371) (lf 15101272265) (lf 16711876792) (lf 13892943916)) (node (lf 26941189365801) (lf 53332690051105) (lf 3473689) (lf 136354475212896))) (node (node (lf 1433745) (lf 125908377182341) (lf 16040960235) (lf 3391845)) (node (lf 6375858207) (lf 1827023) (lf 140203773452463) (lf 11274616856)) (node (lf 128104984289447) (lf 14967070931) (lf 2056411) (lf 15033983072)) (node (lf 11879686289) (lf 6778806307) (lf 3178801) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 1392794) (lf 1062977070778040516) (lf 3211591)) (node (lf 1812111379) (lf 7969930299079227113608) (lf 68726792429613) (lf 3441009)) (node (lf 2751766563) (lf 6107603027) (lf 1085497268139327664) (lf 10469629980)) (node (lf 90673421184014633310388236) (lf 139103053766869) (lf 140204511707358) (lf 136352864600136))) (node (node (lf 581639) (lf 1597507) (lf 1071983720075411622) (lf 3211601)) (node (lf 14228357269) (lf 1925327) (lf 132507057627309) (lf 3375485)) (node (lf 125905692598437) (lf 121510599237829) (lf 8523817079) (lf 116559507521576)) (node (lf 4228243499) (lf 1826911) (lf 3326217) (lf 17046683727))) (node (node (lf 9887797112474236461060) (lf 97926090784102505085681668) (lf 136905372803273) (lf 3244383)) (node (lf 88521223397517) (lf 13758931085) (lf 69826572574767) (lf 548871)) (node (lf 127005338427555) (lf 136904298930389) (lf 8389615723) (lf 126455380754476)) (node (lf 62125695672361) (lf 12986944728738600452128) (lf 3359011) (lf 131956697071716))) (node (node (lf 1187857) (lf 8412670172895966150788) (lf 16846282987) (lf 3539301)) (node (lf 53328528777241) (lf 62128917192777) (lf 9372026984762097385646) (lf 13422362648)) (node (lf 8560118009301034107016) (lf 16846119067) (lf 139105000063196) (lf 15436636262)) (node (lf 16174686377) (lf 15504023779) (lf 3391797) (lf 16174686377)))) (node (node (node (lf 10000343173) (lf 368669) (lf 1062975421309026468) (lf 3408201)) (node (lf 46730922074131) (lf 647245) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 24741763391493) (lf 1745107) (lf 974899) (lf 125354795368476)) (node (lf 130303739125925) (lf 139103322218709) (lf 3227907) (lf 14228774996))) (node (node (lf 40133852209157) (lf 811075) (lf 128108608659625) (lf 3277139)) (node (lf 153933305774088) (lf 1679437) (lf 139104127393965) (lf 3473789)) (node (lf 1026913085091496068) (lf 990909030104334484) (lf 25233924214) (lf 131952670539816)) (node (lf 11879702699) (lf 12913153249393756454942) (lf 3244303) (lf 126458065109076))) (node (node (lf 95118293049477) (lf 125907840344261) (lf 9150666052579048063144) (lf 3440993)) (node (lf 121506572230797) (lf 8707854109071898083468) (lf 110621361574202983892762670) (lf 14227767303)) (node (lf 1384489) (lf 1794139) (lf 17114833147) (lf 139649520484396)) (node (lf 97318524526761) (lf 8302034753247350751392) (lf 3309863) (lf 131956831289446))) (node (node (lf 3288604689) (lf 15503794375) (lf 1941613) (lf 3506535)) (node (lf 15100813469) (lf 101553901283135817486237712) (lf 62129722499121) (lf 15033171992)) (node (lf 11745468587) (lf 68725718605909) (lf 16980476124) (lf 16644595832)) (node (lf 417811) (lf 15504007331) (lf 3244349) (lf 417811))))) (node (node (node (node (lf 548883) (lf 1515687) (lf 59930162274341) (lf 3350935)) (node (lf 14026940557) (lf 1477224663142154308) (lf 68727060930661) (lf 3309933)) (node (lf 11208532131) (lf 132506252353737) (lf 1657386792527724592) (lf 16912449560)) (node (lf 15772016811) (lf 53332555702301) (lf 14093884496544902398014) (lf 13422420040))) (node (node (lf 13221601413) (lf 174826577051678) (lf 13208400242012121219110) (lf 3162443)) (node (lf 1677893637) (lf 876635) (lf 130307900350637) (lf 3424633)) (node (lf 6778363941) (lf 46734814781461) (lf 811059) (lf 139648446742556)) (node (lf 1062946280693907596) (lf 139103053717709) (lf 3350935) (lf 15436734566))) (node (node (lf 79791760605864921497911300) (lf 1613893) (lf 136904835915945) (lf 3490133)) (node (lf 14698127515) (lf 7315497029) (lf 9298226494919463764140) (lf 3408255)) (node (lf 10846892702916925472774) (lf 15101272277) (lf 136904835801273) (lf 13087637548)) (node (lf 16040452263) (lf 1144037465621479630) (lf 3375385) (lf 125359358771296))) (node (node (lf 918828891648401540) (lf 125908377247941) (lf 7449976939) (lf 3228003)) (node (lf 990879889489035404) (lf 909391) (lf 140203907735727) (lf 16912449543)) (node (lf 1333088032240467976) (lf 14832853203) (lf 17114816731) (lf 1695939)) (node (lf 11879686313) (lf 1859683) (lf 3522857) (lf 138554572243056)))) (node (node (node (lf 1597603) (lf 16711622825) (lf 1603340847750348836) (lf 3227973)) (node (lf 11879587985) (lf 128107668906181) (lf 68727060930605) (lf 3342703)) (node (lf 15235113123) (lf 8265082710607389065360) (lf 1085498367919587504) (lf 10469531676)) (node (lf 3288703013) (lf 123709890978005) (lf 17114808558) (lf 125357748158536))) (node (node (lf 7231862348606289805445) (lf 1507488) (lf 1071984270166999206) (lf 3293515)) (node (lf 5704425477) (lf 1794253) (lf 132507057823917) (lf 3539321)) (node (lf 125905424130211) (lf 1531270608053633044) (lf 2056403) (lf 109962437656616)) (node (lf 3288719399) (lf 9298167940976811344076) (lf 3514795) (lf 16644694136))) (node (node (lf 109960827576452) (lf 55530236715013) (lf 136904835899593) (lf 3244381)) (node (lf 6241394717) (lf 15906513101) (lf 69826572574827) (lf 10469212167)) (node (lf 11745435815) (lf 16711950553) (lf 136904768684216) (lf 116559775957036)) (node (lf 62125695688749) (lf 53332555735073) (lf 3490073) (lf 138553498501216))) (node (node (lf 1695889) (lf 8412670172896167502018) (lf 15906726115) (lf 3424613)) (node (lf 1318945) (lf 1958095) (lf 9372026984762366017742) (lf 11543085080)) (node (lf 8560118009301034123428) (lf 16846151899) (lf 2072701) (lf 15301640259)) (node (lf 16174686381) (lf 7181492323) (lf 3244337) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 2048170) (lf 1062977070778040484) (lf 3227975)) (node (lf 10109185075051814354963) (lf 8560226109437932765320) (lf 59930162339885) (lf 3457393)) (node (lf 55528088969251) (lf 5704933395) (lf 1007735) (lf 13892812828)) (node (lf 97318390292645) (lf 121510733455517) (lf 3162371) (lf 138551887888456))) (node (node (lf 1122313) (lf 565315) (lf 132506789404901) (lf 3244369)) (node (lf 14228299908) (lf 1794243) (lf 139104127590605) (lf 3391869)) (node (lf 125905424130181) (lf 990910679573217476) (lf 8121147495) (lf 123156577386536)) (node (lf 4228243495) (lf 69825498701915) (lf 3244301) (lf 17047347326))) (node (node (lf 86321394720901) (lf 97926681079912863791333380) (lf 136905372803241) (lf 3318163)) (node (lf 121506840682651) (lf 15906611405) (lf 69826438324327) (lf 1597447)) (node (lf 15503515811) (lf 136903762026697) (lf 8389615707) (lf 131952938975276)) (node (lf 62125695639569) (lf 1585320401457250336) (lf 3326245) (lf 136354743648356))) (node (node (lf 2214731785) (lf 1630279) (lf 16040943787) (lf 3359079)) (node (lf 53328528777233) (lf 53331750363153) (lf 1974385) (lf 647192)) (node (lf 1400875) (lf 1810525) (lf 16980590828) (lf 16107044931)) (node (lf 132503030800529) (lf 15772459235) (lf 3473717) (lf 132503030800529)))) (node (node (node (lf 11074084997) (lf 1024045) (lf 1062977070777794724) (lf 3424585)) (node (lf 46731190509587) (lf 630851) (lf 132507057873125) (lf 3391859)) (node (lf 55528357437477) (lf 14698586323) (lf 1007715) (lf 126454307012636)) (node (lf 130303739125901) (lf 123709890928797) (lf 3252619) (lf 15034081376))) (node (node (lf 22541666230281) (lf 1614019) (lf 136905372803303) (lf 3375445)) (node (lf 153933775577096) (lf 5436448837) (lf 9298240007368016167116) (lf 3506557)) (node (lf 1368103) (lf 990910679573102740) (lf 25233924214) (lf 136350717116456)) (node (lf 11879702695) (lf 15101321435) (lf 3260687) (lf 131955623329876))) (node (node (lf 112710479093893) (lf 112713432342661) (lf 8855486620552901755048) (lf 3473761)) (node (lf 720662262378037388) (lf 1695823) (lf 132507192090855) (lf 15301640199)) (node (lf 22542605918217) (lf 6376104027) (lf 16980599019) (lf 13422362691)) (node (lf 11879702701) (lf 1013431976714764448) (lf 3326247) (lf 136354877866086))) (node (node (lf 5436088337) (lf 1035941177416278210) (lf 62129722712165) (lf 3359083)) (node (lf 15100813457) (lf 123709085556937) (lf 1657386792662171728) (lf 15301640216)) (node (lf 129204361732267) (lf 53332555767885) (lf 2089087) (lf 16912449603)) (node (lf 417829) (lf 15772442787) (lf 3309885) (lf 417829))))) (node (node (node (node (lf 9518817198302440767492) (lf 1507494) (lf 1603340847750594628) (lf 3547567)) (node (lf 10805715081) (lf 1477220814650114056) (lf 62129722662989) (lf 3211631)) (node (lf 11476967587) (lf 123709085524113) (lf 132507192107217) (lf 17046683672)) (node (lf 15771984035) (lf 68725718556749) (lf 14093884496544365527102) (lf 13893173320))) (node (node (lf 11074183301) (lf 12416589985) (lf 13208400238163494748198) (lf 3195211)) (node (lf 46730922074117) (lf 12175328519692063703106) (lf 139104127639725) (lf 3449251)) (node (lf 6778298373) (lf 51132995510293) (lf 679987) (lf 94569274638376)) (node (lf 1062944631225090188) (lf 121510330736797) (lf 3416479) (lf 16107044943))) (node (node (lf 110510650499205) (lf 46734412161093) (lf 136905372803301) (lf 3539285)) (node (lf 14631010459) (lf 7315628109) (lf 9298240007367613317292) (lf 3441023)) (node (lf 10847144907794593103878) (lf 14564368585) (lf 16712007896) (lf 109962706092076)) (node (lf 1071953480082866342) (lf 1843297) (lf 3408153) (lf 126458870415456))) (node (node (lf 253959) (lf 117111747289221) (lf 7315742819) (lf 3342691)) (node (lf 4228128799) (lf 1712335) (lf 140203773485287) (lf 17046683655)) (node (lf 1333091880732508168) (lf 16846135515) (lf 2089211) (lf 14227767363)) (node (lf 97318390276241) (lf 6913040483) (lf 3244331) (lf 139654083887216)))) (node (node (node (lf 13020446852) (lf 16711622825) (lf 130307766132963) (lf 3293509)) (node (lf 14027202705) (lf 128107668906121) (lf 62129722466349) (lf 3375473)) (node (lf 1017906985415508131) (lf 8855446076609906966672) (lf 1085498367919390896) (lf 13087506460)) (node (lf 7315267629) (lf 139103322218715) (lf 17114808542) (lf 126457259802696))) (node (node (lf 73735) (lf 1441952) (lf 1044962122311188646) (lf 3342667)) (node (lf 117108525670533) (lf 1925325) (lf 139104396091597) (lf 3187075)) (node (lf 125905692565667) (lf 1531274456545656852) (lf 1859795) (lf 11274936360)) (node (lf 4228259887) (lf 9298167940976811278492) (lf 3547567) (lf 16912449615))) (node (node (lf 109962438189188) (lf 55531042086981) (lf 136904835899561) (lf 3277149)) (node (lf 6241361941) (lf 14832738501) (lf 69826572574823) (lf 11274616839)) (node (lf 15503532199) (lf 16711885001) (lf 2056315) (lf 123156845821996)) (node (lf 62125695688745) (lf 1585320401457348688) (lf 3522841) (lf 139653010145376))) (node (node (lf 1695919) (lf 7822338331541218279556) (lf 16846266603) (lf 3457381)) (node (lf 53328528793629) (lf 1712209) (lf 8855513644349823500462) (lf 548888)) (node (lf 8560118005452542083208) (lf 14967070875) (lf 8389501021) (lf 15302418532)) (node (lf 132503030833297) (lf 6913024035) (lf 3309873) (lf 132503030833297)))) (node (node (node (lf 4630683653) (lf 2048154) (lf 8707908163813707907236) (lf 3342663)) (node (lf 1220629) (lf 8560262138234951729288) (lf 110016382146554406048989228) (lf 3482023)) (node (lf 6778298403) (lf 6107586579) (lf 974947) (lf 116558702215196)) (node (lf 130304007577771) (lf 139103053766813) (lf 3187075) (lf 139651399532616))) (node (node (lf 22541129293829) (lf 581699) (lf 136904835916005) (lf 3342673)) (node (lf 18143619751945) (lf 1925315) (lf 139104127590573) (lf 3416479)) (node (lf 125905692565637) (lf 990910679573217428) (lf 8523800679) (lf 125355600674856)) (node (lf 7449468967) (lf 53332690034719) (lf 3162383) (lf 123159530176596))) (node (node (lf 95117487743109) (lf 97926681115943859833552900) (lf 132506789159081) (lf 3375457)) (node (lf 86322065875085) (lf 14832738445) (lf 69826438291503) (lf 13422362631)) (node (lf 15503581351) (lf 136904298930377) (lf 8523833451) (lf 136350985551916)) (node (lf 11215841098488869093392) (lf 1585320401323032608) (lf 3211559) (lf 138553766936676))) (node (node (lf 3288473609) (lf 12027628456416746422278) (lf 15772442795) (lf 3408231)) (node (lf 53328528744465) (lf 62128917192721) (lf 62129856946257) (lf 1695768)) (node (lf 1342097980676988962) (lf 53332555817045) (lf 16980590812) (lf 16107724912)) (node (lf 16174686353) (lf 15369789603) (lf 3506485) (lf 16174686353)))) (node (node (node (lf 13221568645) (lf 1024029) (lf 1892455) (lf 3457353)) (node (lf 5704425491) (lf 876621) (lf 139104396091627) (lf 3252619)) (node (lf 2751766533) (lf 1794259) (lf 1007699) (lf 131951865233436)) (node (lf 130304007577765) (lf 139103322218701) (lf 3285391) (lf 15301640271))) (node (node (lf 40133852274697) (lf 1630403) (lf 132506789404873) (lf 3391829)) (node (lf 1261025489527668744) (lf 6241787981) (lf 9298240007368016167084) (lf 3539325)) (node (lf 25841275035683) (lf 1777863) (lf 25233924214) (lf 138549740404776)) (node (lf 16040468655) (lf 140202833862875) (lf 3293455) (lf 136353669906516))) (node (node (lf 112711552835717) (lf 125908377215173) (lf 9150666052579047833768) (lf 3490145)) (node (lf 990879889489084564) (lf 663631) (lf 140203907735787) (lf 15435874311)) (node (lf 26940786663433) (lf 6376087635) (lf 16980599003) (lf 13423370312)) (node (lf 132503030849709) (lf 1013431976714698912) (lf 3408169) (lf 138553901154406))) (node (node (lf 5436219409) (lf 1646665) (lf 68727060930667) (lf 3178861)) (node (lf 1335331) (lf 132505178579145) (lf 1657386792662171696) (lf 15435874328)) (node (lf 11611234467) (lf 68725987057749) (lf 69827243663455) (lf 16913031292)) (node (lf 417813) (lf 8634112179769926238370) (lf 3326269) (lf 417813))))))
set_option maxRecDepth 524288 in
private def p2429745 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25f637581210df925a61b18592929f11fc31f4939841208aa457c0a90be507be2b6832112ba16dc0f7488b82421f4a0f7c56d064225b44be8229041225f41d682d705aa069446281070596253c44588af03de04ea2f9c5f30d6e1a8c29f851b0a3224e410141e783b6079c03841ef92d206a20efc1ef03be01c24c1c4ad083925a600e8968930315a4235858c92ff2264117463f8c7e17cc195811f02260c5418987fc864b0c94194497d81f2222a4bdc3f3086522be45781a892f312b4099841c92ef0aa415883b08b7b16f403449418ae2044423d81a8913b138444e894092eb05ec109497382421d42445c96d111625c616a83ac911725744b683ad05ae222c0d2496f85de09d414a496d86ce25ae1b4821692bb0aa415883ac92ab25544ae496981220b5c02c83b084e708f4139496781da08ba4b2c0350531258e13d8342864b148c192840a92c311ec20e441782660fcc20b495f85da0ba4218495d8a22144c16a846b0571256e1b283630685234e29988d292b30b3c1658290904713244114957824a046439b4955847a08fc148495381561ba24a8c1f110c11ad617682e70a21169e2d386b4929f0aac15a83ac929b0bcc282494b8892104a4a4c4750311251e095817f034125160bf810e8d5f15442c245958d5e1654003460d8d3e18324a1c12108111a9635286a70d252506270842a927f0fec298493d8a5a09042bb857506ca1a2a49dc1e5045524e6408832a926f0c6c19d462f8c5e0a9a49ac12102d1204e054837f017e204c2f94933868e21ea498c31b068e0cda3fbc6b50fee14fa497c569042d24b617985430b5316a4352492b8cb60f5a494c0a9017d249e0a68206924b132c3fe492386fe0caa490c51f065523ce12588f2923f0bcc14545f38be618fc48ec2030a4e0caa48dc34d0a95246611485b783d6077403841d783ae16dc034466f8cde101a433c0f307ad19be433866e8b931a9c2e447f58406173e3fa85428b5f16bc2e745b98b7201a248bc3e70845245629683e305920cd2434c4430a8d178e43485e28b5716ac2f1491388b224461a7854c921f12ec462490d829e081a485c53b0cd6225a484c34f0a95178635385e0920f0b4c20d4905886a1052481c0a311b9240617983d68c5318a415345a78b4e23fe351854291fb214c47148fb817e23e62f186970b9523de409863e91eb0dd42bd48f387ce101a478c24b081923be05588ed8702238a475c3e709121022474c40b0a460cb2473c34f0a8d239607980b891c7092c19748e1889e237e106854891bb03cc46b48db848a0cba46cc44d0a8d235e02080be91ab102428b854091a714d43f048d18222080a467c43b08292336054832c919714d42a048c988ae144a463c4bb0af505260a482068c57099420d411b823605a22cfc2a70b3e18aa462c0610351230e2968259068e0cd2460c0410a8622f645e80ba917f150c05c88bd8d56173633085cc8fff14ac1fa87ff0ae522ee0c181a691730bcc14448b787e609ec21c842e916b085443ac2130ad6031a347c68f0aea0b3c43a48b3888e1522455c39311551a2e16a8471057116f62de868b0c0122c60468070915f04dc097800e915b099419a48ab863a0cea454c3f304be10e420c48a7826a09ac20c48a5893e142a451c3bd063e0d0a450c49d07ea104a44fc42b113b14ac2c6489b84b20cd244cc1f703c601c2312c5330a7906fe04681bf00e1165e2cb8625054d225e1f38408912b085c1b785928d1f15ec2bb849f095e1a3a2c4c5270659161e2c485150b0d224e09087d491231ae4320c6a70c81223e038888d82f60852445c17b00e1222612f8412910f133c27e48858a5615e2441c627054d22062ad858e90ff0f042c7487d82fe086243dc3a906360cda43cc5610ace1fb243bc2fd07c521d62ae868f8abe0ae233ac68f0ce921ce408832c90e30fcc209486f8ab615ca436c4e10b1921ae337853d10d316ac35448678d2e1aea432c5f90405218e1f3840a900b080c402840a82e307840a681708cd71fdc335486183c201c242fc505081a2176348885b8d6e19aa2d4c3d70b52196a42cc3050a25215e2ad87fa90ab0e0419745d18d621742429c3d7106b20d431f484d909a0cba428c1e503e61d52427c4b70ae9213640086a28ed31da4007466d8d4e19b2425c5810d82195a347c6c30d1d212626884cb108f01a415385b9108b1ac431348438692152a420c4470a8d20fe1d48576907b156c2ba483b87360cda41cc4370a91197e330865e906f1ad441ac6b70cb120ce405869090631b04347482f84d60cea360c6c30d8120b62b0853090571a9c3524829884a209e0fa86a0904b133c27f482387661602410c31b0a61207e1d48578903b0d242a64085895a07bc0d480850a25206e1d08391057117e62d785f890330c6c1a14817817620562f988138d6e171a408c5ad0bed1a6e34d8528901f01640d445c18c2e169603485a50b81203607c80708c8b03f403845ad8b5a1912405c6b70d69202633481f58d8619d20b9c44b03ea05cc04585128b3b11542a4459b800e16742cd4807881220162fa88038d2e19ba400c6b70c7d1ffe1c7839f05711ff600382a70b361a7c31447fb873615ca3fcc6b50fef1adc35147f58d4617ae35b85f28b6f16dc35785ea8fe703ec11742b7856e003a3f8c2f1070a0f5a3f7c25f0669) (q (ReplayFast.packedGroup 6 0x2886005800d0cc123f617988fc943f002405a4a1d899e14dc2c04a1b935e1d5a50cc0f313d9285e09b812f0d0127be4f78202942b02d40724a1388fa0fa42044a1186260ddc1954a0f899a11f427f494b84b6252a506c7ad0af615dc24f84af0abe267a505c25b0872104a504c40902c20f9409e842c940f157425185789347002c4d14a05881619cc33885f90b5a080c29388cc9407010405d4a01841624624fdc9fb0a9527fe105890893fb082c2a449fb869e1d1a4d4c00b135125ce08c897293f30c0c28949f78bee16b446649f5805e02ea4f9c5af017527c640889e293df17dc4f6c5cd0171174e30a874504ee080c21185d30be923ee47d89348c630bec2cb86309207028c1c089ed1205186e42d861a93db171c40088e293d7047420449e9812e02ea4f3c85d09fd27961e2834293c7028c1c0832a93c30fcc21b841493bf113448849dd885610bc0e284f093b7091420549d9813e02b43fe485f83a61224179885e93af092c20549d58ac215da4e9c34f088615324e8c537099e160a4e7c13d02c9273612588e8939712c42bd499f8016267a4d7c7ad135d272623d857a935f26d44d749c7876a0ee442349c5807a03dc05f49c3808205a24e0c03902c926963cd89b5134926fe3a58755095e26c600589b0937b0c5419549bb8bca188a4dcc48911e1239e22188e6936f170c2e549b58aee15ec2ae855f0976002a4d9c43d0a9126c60068654925703cc1c0892b120526be2bb857b0aba157c25d899e935b003434a49ab84f60a4a4d4c00d0cf1269e02088b8934b15dc2bd855d0abe12ec4d1c00d0ed126861f2869a933f0034340492b85e61724495488383a614122f0c5050bc21a4a3c1c2e10b8209e23bfc11d11d51dee20c841505a209ba3bbc4e708551dce02c81a08edf14b419b476b84d600ac25e81a88ecb05fc345800c8ec70fd4298475f818a15ac10b474583f207ec2cd472b8e1e253c0d282d306751c3e16a82d106751bc629988d302aa1992147c26b083a106c016852f00a20a3c19c46d58ace08522ddc3b50c5e167c2dd85a307d61a6a361c52d06711ade38481210e351ac63cd817f0306002c3b446a7847a0cea34fc17b02fe18ec0384063804a018a15cc1a503421284256800d001604ea13ec2e904f909e6170827884ef0b8413b4279846e09e213bc23704ed003600682b88017002c15c400f8eee003a34ec76b001d1a5e3bf800e8d2b1bc400746818ef6003a33ec773001d19e6387800e8ccf1dbc00746658f06003a330c72b001d19563a2800e8c931d7c007463b8eca003a31cc763001d181636a800e856b0ad4007423f847e003a119c233001d0906120800e85570aac007423d847a003a121c243001d168e30285a28c07181430145ff8c0a17fa2f8c6050be1177630285dc8bab18142ea45b38c0a16ca153c655054d01a632a8068800f1954003460f8caa183a1f8c69f07e10c6634f83188bb31a7c2ec46158d3e1852316c6b11105166635885988c171ac434046078d62182a2f2c6070bc917a630385e88c3b1a9c30e45298d6e14a2310c6610c41187e34b86948ba71a5c33c45c38d2e187a234c6c308d10d86361836082071b0c08140958d860252294c69d0a5111a633e846887e319941f845bf8cce0fc21b0c64906c10c6631c83188b7718ec18c42a78c5a0a9a081c5d3020502562e1809480d316fc03445a18b7601a2003c5a1000d168e2d18006933b0fcc29849558d6a2552313c2e50c4d1a3e11e868e912b15ac44a4915873224523ffc2430ffd105e21d84169177129c45d4171841205c20a3c031028d05160188144863308e418c43f184760fc217dc2df05f5095611a825489b30b9426c44db85ca136a1ddc2e30775095e11a825684a708d41294045805e0112021c02f008509e6019827884ef00cc13b42f985be0be22cec20f0b3906fe17681be93370bac458426f847a09ba186c2e706190c3e173830e86170b9c18544ef85da13ba1e2c2eb078909b611e826c84e308f413844ed85da13b2278c2ed09e113ce17684f287ff090c1ff427d847e09f24a4c1c312910f6e17582e707b52666267899787ce10924cac27b0855264e2c184ff039e160427f80eb03aa16f62de8224908b0eec15388450ca116662cc800687b70f6c3ce499186fe1fda4c7c37f0be526361fb810e8fef1fdc2b8498b804e02d24bbc409125f1494101484d859a024234dc6c30d35206e0bf82148d1715a410a46878302043a313c2a709b2189c358868687631b0435041ef843a07bc1d8863f843e1c2a2d3c3b306850ec63a583b10b4e254439345a787620dd437680a90e961d14457811112da169c40d892f0ad2036406d82150376061c038800f011200b42a182451099169e1ba86ed01521d2c3a487430da20c842b683ad0576150c2d386a30d6e18fc2a9857108fe22643aa43b186ea1bb43a58745064215b4115822f041203ec06a8727115e04440908751042e084c4b6852b0d160eb4167841a83df0c842b681ef12ee16dc1d849898b8e02e24c3c36706c6163a4a7c2d505ae06921d8c56d06420dd44b683b105aa0b5c0d48111115e087c37441ef86ea07bc3f981ed03ca07740f5807105da0bac2c882dd0db21d843d487b50dee1cc429980a90a7a1fe4351848b129d26162b4818304291fe62a886250ff215c24a7c6b7129d) (ReplayFast.packedGroup 6 0x1224475885d110d01ae1f9842b13ba0abc2358af6809b01ac0268170957b0cd455e833691db0eac2bd48eb824a23aa429c0f30702214c05188ec93af0f9c4eb4b6f849209343fe4b6d8aa21602404c80908452dae2b3858c96d311ac2ba46758cea13f25b3c8430df12d96297833a809301241318294906712141bf84ff106615c2411c27b132a208c1a1430f859a0c3a139c2d104e52d8e406822896c313942c64b5f877216124ccc53713312d7617682eb0b1500ee052803b017d20ee1a2883a96b70efc2b2858e9543007c139416f95421bec3db8735161a1f12044c16d011205ba5acc0c704312d5e05580a10df126a61f98135025a08fc21747158e2a26a241ac835079d2d563d684a3096a267a5a9c7ad095e127c4cf4b518ac215ac5334907896e20f216cc2d9120d2d3e00580b0969b24842b84b4b824207ec04c820296930c545644b47880a29a4189832c968b146c292866b8cd61502538c0a114e12a5e1f48a96968714b419d4b41899e109259fc0a111c92cf61da83ce967705842f1854096730cd419b8245012e2cde497840a966b165430482528cd719ac2044b33881610241628252966317642d04b2f836206b42124b2d822e166a595c43510e12ca6090840c964f0eac592c4af0af12c8e26e83f913292c8603b80790a0906fe11681bf04552c7e07688be80eb01e403a83d4963b0f042c84b1b81f608c22e5c61f0b952c660888418962f02a4491461b880e186c1424b158aa215c441988868a9b10dc2a64b13890a2b82588c20b10852c3e1068adc961b092c33d4b0b82420582584c4d10a052c1e26984cd108d2c161798886954f0cbc553828a906f15c441b83ce960714dc26789169603145c28e87f695ff16dc1154afd85e60f5257dc11902d12be61d983d495ef278456fcadf082520d641a832895db155c5764af5850a108c0fa8618944711f45114af384f20a12578c31b06692bbe26789d10b0e155c4e34aed8ab2211a575c9c70f0609241424ae98e8a080a573c393066d2b962ac858095c7028446e4ae18242225a4ecc37706fa276256fc02b04dd2b76222854895b7095456cc5a30c212b5e179850295ab122427f4ad38abe0e4c2bb486986aa21a2568c041017919d633a8422959f14b42ba4acd841e2b2e565886190c208aa565c0f903e307c41184ac9800e088a563c1d313852b161a988728cf702a433d4ac384d6009c20e4ac1868e1fba55fc6ad0b5e237255ec02904851a3e25485750d1e14ac2094abb889e152255cc12f026e0ada55bc55d0a612ad61a3833895670d2440c4a058a320c54213859913db184c13b492585fe0b6a47ec1c111f9240e093820291fb042c0c448738416152a33dc1210cf6149429188730405045648d81148cf7048450245c1884a108c0a185c0822b1f341c080f301462ad43eb81150e7e115422c87e511fa1e5208ac7cd156a1f5c481879508a61f9422187df01e6028c08a8ab313c504561f387af0efa1b9428c8313062a27b433d8671124a102c2038123022a121c23e87fc924b0f9c128824f124a09dc3098599022a2892492c427084605044924ab58f9a111c226844f0fca1e54495873e8b83170413b4ab3948e191a558c335066e00a413846c38d860b3c3b74a9f89062a7a557c52f067120c62c0883109f913a6274858c955b172432d48f791ee02ea48dc20b1235212e42583ce9557246c3e34aa992361d3a551c37f154615c2553c5c30c85212628284ff05ee0bc44244aa5841608b2551c6b90c820cba550c27b0f15203e0f5880e953f0fa44f54a9d836e06c40b04a9b87d2101a54cc4df0ac6162a54bc62907d6166a54ac6cd0e1a211a549c1ed045d2a46314861504ed2a3e21f8a8d87f605542164a8b90b62004128812311d117be2dc80690b3217bc0ec8100951317bc0ec4a87892e0a9c3424a85870e2a0e245857095030b7c17183ce94ff08e411a832894fb28ec12a4a7b91ae02fc197803904a929e616f82e509f929561f58a5491b711ec2b788db083529de1f98439082928d64fa8a35108d046e01c811a94eb0fdc20d4a738072048c0b4410182d204040b34a7181e622fa537c14702cd29b607f8696944b284c51284870c5929ae1e688be94d3121c23e84050c5e168c18a809b0659299e3d8800d00161a5a4d1c79b134526b62af855d0dee002c4d64a65895215ca52eca6114b907460e8816894c712c425d8a5e94c312a425a8a5f8f520034005800e94bb1f4c3d084af001a002c3334a458962291252dc75509521d4252cc1c9045d295e27f84c90b19295608a840894a703c445f49ad8dee15742af89ac81eb03d41eb43898c9e0e22528c1610026059a527c04102c9293601780bc9497016c33243b7876e0f42524c2df05ca140a15fc2bf057a0cba523c5af0171291625b87d2948720ac2a14a418482090c29845fd839e140c28281b7080a0582003c0070bf928fe16f82e307a928f60e786a90c3e1ab42f2804105e6059c0db8502947700e400c816894730bc41be83ce8c9f0cac161832c8713167c3278388946f175c0a343bb94620eea51ac239046a0cb2519c4b70af128c6189835d065528be01e8a2d81ee02f21b0c31306ee0ed41b04a2b81ce03a42c24a2985ca0b8c2c04a27847208ec34d4a2594261034127862c910b221420d4a218e622882511c4870c51))) (q (ReplayFast.packedGroup 6 0x7cc35a85110f4211042ce87a48bcf1ed42ad8b5c8b971ea4158806f0566179c53089bf14ba062447e810d142a1cc408e847b0b961e9443e8bb1912e2e5642d86a3119528562ce87a50882257a2cec9e70b3a1eb24f3c47b135714d429e86a310b6049444b45e78f62179c47cc21d0e9521f60f387ac8d6b112c0f986b49067154415882b305ce0bac154857104420dd438a80fb07bd20962c887b48bcf1ea425681970bce11ec359476585d60bb42c846b38f420bac17685910f6a14dc115820904161cc43d6886b15c1179e3d487a50bce0acc15484c5032e1acc21e86b48d670acc15487a90f4a179c26281970f4211ec17582ed0f5a16443da85330d6610fc220853d0f0e1cc435685af045e03b456886f68d670bb417585910f6a14cc174895f0856053c1f287310a7a1a8c42d89428bcf0acc256843511fa257a2e5c2e905da10ca276c0fb07460f7a234c37507522e7c3cd416f8912279c4754105825605fc5d8816f02ee0412187c4ff061e1f8431287dc861f232c26787ea84e72e5444b41c78f7202a437e417783be12cc0d2410582fe1b540b782af09da05fc5d885b7034204140b7894f177600240e3880d142905be43e876482db04843e841538082059c47c80ba82572eec5d8817f001221f42db812b0eca02d44a780e48257002443e817f0b6e04ac5d881a1057204445d98bbb034a09cc0a986d507f6067c07f80ed01f6203407c830f009606ac0e3881b0eca13242a782bb104a05b43e287350f6e1bec0b780a9117e1f2a0b6c1a10222069423d816d0e662ea4375416d834204440d2847b031605b436586fd0e0e1be4377837f106615c435986b90d8219b45098bbd173a145c2c0416d97521f0c3dc8ba90f321b6c3b3816d06f2172c05280990b46166c31785e714260fa40bb84688b97172c4d587888b970bcc46b85cb09f926ae4d588bf0f7d05b63cc86db0ece107c3fc816d0f7e26ac3c44ba981520dfc2b886bf0d7217e4320891c904b1f4c3de873b0f921c040548b0d131e1e444d587e2833f2ec40bf887d033e2f140ef81a4833f2efc43e817f17622ea45d787e9033e068408281e78416081a0cfc87d02fe2ec45d98ba9175e11ec0cf81e703921f5c3f2817f02422f040b08bc3027a19b4087869307f61f7c36a88250fd92f0609085df10b62b8420487df07ca2f022d3c1f50d822c0c50e82750b4d26ae1a789aa82df1edc0b786fb085e2c34221878a978f02a43814bc5975e2dea5d4c17f17622ea25dfc17f0daa2efa5e1c161081204f41f2810e83cf079c39f4bc182aa043a5dfcbbb10fa05fc5d88bb301fe03242db8947034a2ebc0d08111034a11ec0c587c10dca1df43eb87ed0e7e189435686a30bf2216c5de8b290a4a09441018223013e001a0a5c4850ff104ae0a5812a977716dc43e876502fe084c40d852d17761caa0f3c1e7128d2ef60d281a108f604442044bbb81a216dc117488b91161cea5dcc7d50fc612143f44bb78a7a1a8c42d880b0ae214742a884090fb12ed62b0883e976704bc5d681a68c5704bc25c862a975b12945d64bb190fa018402c800d0ad2223a5d7c4bb094e003215cc1a509660ae25d6c4b900192eae2b4853081b30cd406c8338975316dc0d24773890a10320a9c1050216054c3b98070974f09840578338974b00ac11e40818aea0b542bb406581be038c0408064974712dc2af857890fb03142b5887c97432d14101414d8152240c0a68202973f02a419540a7814e2a2a04dc09b13792e760ea81cf138d13de27b84d307ae0f3c07b89c6973715641da858109ee0f3a5cccb870d45178e2a185e31385093602085430d5a1a8c2f2885b1386059444b840d14aa073c1268b978b3228da46ac66d105623525cac4cf13cd2e4e1d189d49077092c41d4b918ace2d825c7c511059a1432432c8650d592e361bf832e971720ac29d4b898b0a06e42c04185830a08525c3c80110162d325c2c80112392e0e24e8414970305ec0d0468b88e21a2a02ac0f900aa03925bfc49f0ae92df608f81130b352516255849d14cd04ae1fd812b12891b0e3618b5096f712cc2508a669493060c25084dd08f1289e2978412940b15841c985728b77289c2dd485f8472281241dc11d10bd1dae133876a8d7708dc35d44c7863620ea25fc4bf055e131a2ddc2e30b75264e5148992909329244244a058a4628123b5c0250ed52dbe11a8b6e960f0b9458349c785c6271a5bcc20912191aee17186ba957b14bc55e4b3584122b2a595c23516692a563898a94935310ec4d4404d84120132584c1cf161101262288048920b0fcc48243618ab20d82505c3f31415252e255894a8f0700cc3c149bf94c226fa591c43f1645298e2548b2a94c3129c5314a5b89462982522ca4514b51dde1fc877693631d2c4d8499f8f5a267a5a8c56916a1018e169806296ef292c0724b478f6a002c5a34159821605624dbc289136e02f2045c08b00952dd6253857496e70bcc1424b71849a049c2054b478f6a00343324913841a244a57bc31b0f7d2bae02b802b003a06540cd821701220b6c06a80c6952312dc0d4446988d219a2196c0a904960cb235dc3b515210786228841282e3128c2ba416d85e615442428571106e1ae435d86bd0772187430f865f09fa0f5c26684d301ee2baa0a6c117168d01360b8814d03c2013400e816c90bb) (q (ReplayFast.packedGroup 6 0x15f4067848d0e9601bc07f881b02b611ec02980cf090a1e84246874b0326054c3d686250d5a1a8c40086a10d8215443d289d1143a03ac26785af03ea14cc27a828d0216117c2b7841d048a0cbc31d826b0f350a3637b8525084a06d405d803d0bcd064e37b82b100da0acc1548097014202a438a879b0c76016c147410b84fe033c0a987ad00a6189435086c10aa2274450e80eb090a1e8423f848b08f61a8c0fa863b04c6042c1f2841a8217033c26780530aa2054c3d685330ec20b7421185290d760d7c42240ff8dee014c06784850f420fcc20f81530f5a1ed431286ab0c421ab42f286a10d82154429984f505d20acc176843313ba04f421c87870082059c0ea81cf09f213ec2c18581051203ac3c1409582a61eb402986f7019e01bc3b287b50c4a1aa430f86a310b61ab42f285f90d421b042a88533018215b427a86d905d20ac415982a905da036c3a5821f0e2a264c40d84cf099a18ec3d2801100b603fc21989dd027a042c292809502c2059410181c9006a025c0d4802d082212f204ac5230a4a1a843b086d90226048410085bf012a168a085c2e905da1a8c42d80ff086604f408581fd0a520c44298410b8d46216c35685e502ca102402087a108721e1a07fc3e507e6250c3d040db843a014a037c05311f2054c3d680530dee033c15485670f6a1894354861f0d421b0429982110a9e14ac36c82b10566036c0e4806f034611ec10f871500b618ec08781551326133c3d240db82a61eb402980cf0ace1ed431286a310021ab42f286a103ea084429586d900da042c0d38193090a1e8420a841b004a018c06d80d30c7603fc087813d02ce2944020878714ee097c14687a50f360f6c42f8b168327054c3d68053019e0aa42b387b50c4a1aa430f82b1056613fc10f84cf0e2a1e9402d8b5d02aa18ea085c1530f5a014c06787b50c4a1aa430f86ad0bca14ac2b684f505d20acc154847b097a13fc26787a516ba277409e84391216059a037c0cf0392074c0d0874a80a71ec406781530f5a1d8436c82dd056201bc15982e705d60bb42c885610f6a085c10a853302ea14f435086ad0d521b042f2861f08d21d2c0c481d3023203fc0b08169018e03242768bc30f3a1bdc01e805302161e94267814309fe123c5774053819e054c3d685330a7a1ab42f2811903a605840da81690d56197c2f487b10ec21b6408d803d0bce294c1dc80f101320f542cd82f10b6a014c2bc847b032511a60a987ad0f620bb417585910f6a14cc29e86a310b6200435685f90ac2085410b82b100da031c34f80110dee03240c581530f5a1ec43b086d915920dd41d484690f3622bc0898b489593062c3d887610db215e4519847b0f4229545a58ac88bf717ec1114bc582422e825e1c37507521e6c45786f682170ba4176810d021610ca598cb31028d2f062b08578956704f40f3489196fa18a23d4c24b090a0ca4448857082a71bdc43982e905d6082c559834f0f361e1c0548207027a054c1f0c1c90455040e1f58102819f1ea41f082ed05ce033c28584550e622f043d084530f0e0ba417586f715662c343cd4bc18f520f8417682e7019e111c28543e187c2033c3d482e705da142a5dfc5610ae92ef609b812f0c750f8606787a905ce0bb41f0873103e6143a5d9c131004206a21f0c3e10f592d7617482ed0a5610ca485c0410f0d179e36c82dd0b790f8637b85e70f3a0f843cd80cf0152242c3a58119131e1ec458dc8f5115d242e06787a905ce0bb40f6850e906703b405c43e18ec21b6417482dd05d620641a3878700820f843d8854311821ab42d785e5145e02f40788099014a08742f7820102d220960d6816487c3010406787a905ce0bb41f0850f0a8207240f686ad0e96179457d45e78f520b9c06782ed0a1e07b43a5859d0dee0ac415982eb0552150435686a30bf220042f387b109da1c542bd837507361e6c05181191239179e2ce85410d46202c35685e503da1d2c3b287b5039220cc24987a108921e1c2e5c041032205a2067c7a90562172c067459d85d60bb4299882487c314cc2f340cf8f421ea45ae83e10f5a167423d82b10566033c4df87650f6a242c3d2843f023a1e1c29982e905da150435686a30bca216c4f583e5086604f458d816492171d943da8533023a242a067c7a10f522d741f087ad0b3a11ec3d880cf0f4a232c351885b15c1033e21f87650f6a14cc3c386b3176614f435982b105660b9c17582a90d5a1a8c2d7880b0ae20dd41ef80ed01f61bdc38a8041019e02fa5d9c7870db20b743ce853b0d5a1a8c09085f910b6202c52a8409081a15c41f4837916de2d2c37b4b5d87c21eb42ce87a916ba1e8423d82e705da14440e481ed0e9604745de8bb30f492ef63d0874b023a0ba4176889f12be1ed409e853316752ece5d887a096bb1ea415885cb895a296c47c87b087c31ea41f087a1098b111c4fe43e18b960acc154840107c228542624b1b80821bda50ac56104290f862ce87a9056229845bd83e10f4a1ad621e89fc87c311ec1f04545848214c21f0c87d0aa20ba415882b305ce0bac15482ed15c219b435c81ed0a22087c38a83e10f3a15c41bf86b487c30b9c1758b1b01f615141f0487d8eca1ed235acab30f351ace17582ed0aa220922cec7a90b3a12b439881e908f60b9c176851108821acc3d2459d8e621d2c3d482e705da) (ReplayFast.packedGroup 6 0xba4140839b0142089c3e542e98a2e146c19a82e9066d0b763f4832115ee1f743c9834705ba0e6c188833486bf0fe42b48a4885d3025c122880485cf082c40e422781e627ba041c5370a6601ac3ee83f300960c8457b85310ac215a42b587e9133e020c1d3821f0e41020e13283f30676087c39080af0d0218ac10e875680d72c44025c537009601ac3dd820b0152020c3e889df15561e3c02082e705d20dd43ef857b096e0aa408c875281072c344ff878e80d7012c113806b12361eda035c04b044e082c3b38799010614dc4e9878900820bcc03587b902420d7c3e083cd0c46198c33988b905160654509827904921d3430989a507b718b41ba8b3c879b17941f0893486bf048428b8485081219cc2f289cf03cd01ae2be804b010613d410589d3086e153419f806a844f020c27a804b0afa146428d80a9044e0fcc21b835f04f62774215846b13c2104c088824513ee080a1afc227009610dc04184f50afa01ac105833f0a99089e025822711ce0d7a1b6c5170a360484242880704050d7e025835f161a246c3c5435f8096246c3e24227809202a4025851b044e080c4b9820b15fd089e1e380a9009614642fb85f50b9a16b44018923173e0dd447380a9044e0d7c46b80ed15490d7e28b878d02420bb64e48408844f089c3eb40838a6e020c02542e986fe0b9a154c51b102e080a113c1210a32146c0548b0d04061e543c585f70b5a248a043c8110405020e04187bb0fb621cc10588b3069e1f44586878e8107239c10589fd107210f43e982e90f21012e29b85330afa146428d87dd0f7e02a404387e900961d5c08c82030bee17d42d685ab10062e7c4668375048a020c3ea8195141a1f8a0cac517044d020e1f98a0714c61f8c0e989c30f2609ec21c89dc8097020c29987bf010e1fa429b87dd0096044444983f3096e106c53b81a9004a0b64137404b8a661efc04387e90152146428d82030bee16b45cf88cd06ea09144e587e300961f5425b8a171109012e29987bf00961f2c28c851b0152080c2fb85ad173e193c46685f50c3e200c2d585cd0f56284c05c8a11138a03c41e685fd1469012e29980870fd2012c0ca8756809714cc04387e9015214dc3ee85190a36046410185f70bea0aa42d6880303a6012c3f187d514c6091446640838a661efc054851b0392020c3e5825d0eae046410182a9823214cc04387e90a6e1f742fa85ab1006012c4e187d50fba1e4c154827b069610e40aa88a30d022d5413188708097056c28b8b0d0f26012c3f18227891227aa0cac9af073e0e3c4cf81898aba2dd2041c5330f7e021c3f480a90a32146c04189850d161d5c08c82030bee16b447a8b9e810714cc3df80870fd2158410a80a90a6e1f7428c851b01061c844f186470bf216bc10188dd0242224c3c982a911fa06540cb8a76810701242b0821503761d7c4cf83ab04ba23f40c48207143e089c038808301c9021e299821f043a1c843ab808704bb01242db40878a6609744c2875f133e018405485190a2a146c04387cb1246191c32085f90d7225041014087809226143af899f00c2041407d83a101ca038434080270036021a12ec049130a1d7c4cf8061020a0dd41bf87cb01f603940708681004e006c2db8087834206a410882cd0122223a025c27b069610fc591830511460bb44cf829904ba0b3c43b808700950c46263802904f6096434088a3133e0fec55b42ed887e0c1414842eb8ac228ca173c04105cd0ba658687bc85cf146405488f7173d0b763ee8af70f7e1e4c13d815310322794159c36d0a610ac65228759095a1f92154c7dd0f2622dc3ea428d902a080a140c7bf0e420ea43f4424d8f821c8c1d3839514cd064e1d48393074a1c520b5c5171665054e1fd852f04f60d1c40c89e506c62af207ac6a310021ab42fc85190a3602a44668203048a2c62036c7dd041a238422c88430fa21e3c19687ba80a71f7422a87da8093012402987ad10fa14dc03640538b3a012602987ad0092150a029c053041e03d20a4c3750af103d602981e70a9205ac11540cf85ee03d204ac5ff0445012604a87b10ac2033c3b287b500a608240a987a5099e052435188010d5a16bc35081f505d20b9c0c9813d132e109421487a107ca148c37b863b0a62012418d87870f3602a446682810175064e0298209040d054e48680528217026405285a281ff079411740db890a264204ac053043a24e40f2874a80df0bcc1bf8b1480db01b43d2405380a61cc2036c0530e62053c222895e80a7014c15882b3055201b410f871480db0bb4175859102a61eb42ce806f00a6033c036821301b61d2c34f805b021603ec04a80ff01c604445de8375176e12143d0410b80de014c0a987ad01ba038405781ef0f3503fe06d874b00da01bc109869f00b60bb417585910f6a014c2b680cf02a61eb40ad809501c60dd44ae87f908f6121414787a0812b054c3d6879d00da01bc10980db0e961a7c02980cf0b3a14f4351880b10020bb417585910f6a1acc05786f70f360dfc542809b0152054c3d680cf00a61d8436c82dd0ff222bc195847f16fa0c4c314406f82a61eb402980cf0dee150c351885b0d5a17e43b086d900de036c04a874b02221d943da87f9177a1e845a5877314aa2e8416180a501520934595406f80a603fc037887c81ff033c246874b090a2ef43d0406f80a6)))) (q (q (ReplayFast.packedGroup 6 0x10542f4863a8843150c35586210d46202c35685af008214d428a82f3147a269c1458279048a184c3038153012e029419d825706ea0b142b84153938a1e8446b40838096014418d87cf11a61ecc3c086e70a2e020c3f6842102a61e5c02085430d5a1a8c2fc85af0bca216c4ce87d9024208745b88b4b0565054e02584210fce014404187ed043e1c9418d88d302a60d1c13d808b087e27943ec842f072a1fd4378809710291086025805101061fb418d88d30a861a8c42d832d133a1f62196c5170659020e025883f0aee02042ba83930f390146046804b0fd61f2c02885670152023428c85170a36020c3ea8893040617dc2fa85ad1006248c5cf87e905db0dd417640838152012c04687eb0a32146c04187e906fe248c3238641043a17e435c8757040604440468515043e1c842b882a988f6099e4078410810715dc41e884f16aa1d5c1cb821b0e410146046804b0fd61efc04187930842014444982a901421c842b3804b011a1fac3f182670fd22d8410e8757110b14a45494421811a1f2c3df808304ce01443c982f309ea010428b87d511262ee423084090ce619c433685e50c421a4c0b289a709fa04f413a8421099210c43ee4051811a1efc041826700a21fa243ec26509721072028c21f043a1c843ab85e90d0209ac057813700b624dc01683a7072a01444cf84a5101d099e025808d0fd6156c41f883d10be1c84253821b0ead020e04687bf068e020c13387e890c309ec270843f113d1ffe0fb830912a9020e1a3804b011a1fac28d855b0ffe020c3ea8893040617d440185170e61099e10f821d0e421d5c2f4875f130a267c34083a704cd217e2bb80810726267a429c34b12c5211622484ec902f14d43dd87d101521fd240ac26106790a5e2b3853081170c6c12f8439068e09ec14b8291174e022a408c00d0c912036057833a900f099419d48058636145c45f8543012e0284351887b0672216c38d86b713b516d613d83470636097c560843906720e941d487770b691ffe18d8ac1074a0e4c3b1899e8feb146c09087f48f6b163427280708f631cfc3ca87ad8fae2c343e0408d84162a94115808d040e06f403847a580961d043e1875b0503046414047a181e21e0a3cec725168e086c253875a8f371f1447987c68f0f1edc1d187168ecb0e5c4d146f7812e091437b47618cb22bf23a5c83d0f991cc6204847b10791bde1ba833c8db3048435b869f0fad1ad63c7871d0142235a359c333083a104c08483f50016290234fc55b107d1a3e4ab89730e4d191613586788c7704dc33245ff86362b02024c049159517f60248860820b01240824177809205da095c049025517c60248bae8bdf01245d642b980920ae20cfc049033d17a60248bba8bcf01245b145bf809222c22dbc049159916d60248b4e8b3b012459a454d80922bfa294c049101913ee0248a0089db012434744c780922462005c0490015123e02489b4801b01240064469809225fa0efc04903bd1166024893c888b012444c443d80921ffa219c0490c891046024888e80e3012403843db87e612b444443cd8eb608743f6432d8242121420442f580c206844a7802701c909a625c826884cf02bc133833c84d304dc134841c80a701244b6800b1481012e17a853300a614dc3ee804b121a1cf217ac53300a6012c104873c85bb0cd40148336851b01244a84083812e028443d872080db0e4c1d2899e80d7200c2034053809614dc035873900da014c3ef406d809214dc10f8b350e39014e29b806b10e60d3c3c7834d0f8e0d243dd87710f46012c39c85330a32145c0418053089e01b417987d10c86190412585c31006196c142840704f211ec243847d0c260f6c2bd40838a6e01ac02588df0e7101ae439834d161e0124035804b0e7e087c10e87090e4e082c0f38157101a2462035cb0f00961cd4041804b10e60d3c39683490e66146428b82f304161524035832d0496214c32187091006101c23d89c911da15d41cb855d14410a0628d80a9010e14645cf4227896a15e2041c6b50e7501ae22284370e6d012e299804b00d6089c1a38082844f0a340358533044e1f8c02585370fba0b74041c793051a0a04299808300d6224c02582a9014208743908757072a0e9c4c2899e85bb2c8c21f827b103225641b1899e856705a40b281ad145e02f407885ee851b14cc041806b0faa012c29b87dd06422bdc11387e3051a1e4c02082811126145c17483450f960aa404b833b048a102c3398671079a179431082f5043a05a40b28287035a09e40ec85f10c2d0aa602082a8851b0d1c591827b10320cdc19a802904b21a044cf83fb05650a060358533044e1f8c041889300960c8429b857d0a361fa416e8a0d05020e6c050828d0f95089e0248533010601ac3ea889300960c8457b85170a2a089c1b68485012e0284204821d0e4219b43ab875f0d7204142b8898506ea267c34082670675089e041853300d6224c02583210a6e15f428d82dd044e0d143e5841105020284146c28d11b910462be85330a6e012c03582dd044e0d143e582f302b6020c27a827f08c201043f487d511260c8457b87dd0a2e146c1e6840b0812091423d833b0af2025c295855d040627742fb82750c42269a1e6c51b0ce619c42fc862104060a2c04b8311848a24da113c533009601ac3f480830faa224c1908af70a36) (q (ReplayFast.packedGroup 6 0x21dc07a42e98096087c392834501f60e7417480f48503025c46040d98106036402840f580960f741de8b470ada26141e640d9809615b410f8725079a03ec11781eb0821020e02880f50502036429a80830fbe0f0443f8b5b0b2214b42b184eb14ce10cc17488530f610ba61a2891481b3023406c428180a203d402585190a2e146c3f687d902420a043e180a905d90a061cd831b068a0ba207ac0f502a7159c43f40f580961fb45c987250ac2086c427875a81b31fa4041c55b10fd014628c80510106036407a85e9015218ca07ac0830152146428b851b01ea18ec0a9856700a214d404180d901ea0a0405485190a3605b41b6871c850303d4028808301520a042da436d93e2080a140c28101eb054c028853501ea1f1c3e6855b0b1a163c27383c301020cb6005800d0d3903d60a980d900a2020c07a8567065a0db4391879510da24ac3f2436d8a32150c35188010aee0dd45cf40f580a2020c06c80f5065b14d428c871d065a278a07ac05101060fcc07a40d98106014406c874b0fea014404180d90db202a429a879d0f8e1f14430836d0f911fd6028808301b21fd43a5c0a90e961e2c2a186ad043a16bc3a788d701da1e9207ac43901ea150a3fac0510106036436c85350f3a1f1c1f98439132a13ac294821d0e9e1e9612e822e8f3b014404180d901521d2e28c86328db302a402585190f9e18ce491832d900223fa06cc051010602a40a980d9065a156c2da432d80a2020c06c832d0c6518ee3e687c502420bb2319c321102d0cb606c8051010602a419685b58fea1f5a196c0d905030a040a942ed840617dc2fa85ad10060bb45cf428180a2020c05485190a361fd42c6858f09ce150c1e186ad0d4617e44008203173e1a3c1ba857b097617c4005866681b3054c2b3808301b21f3442785770e9e0dd414040d982a6014404180a90a6a16d419686330f2a21b406c87e48c671004427883d0aee02042518397001600344d88a5d0c920464303c1d30bc516d629a87df109e15dc3a98375023222ba196c15300a2020c05485190a360fcc21c832d04f61ddc2a186ad0d4617e44008203119a044408c8245083a1d6425c875f14cd0cb6427883d0aee020425183970016003409c823d0831054e02880830152012c3f681530fea1f620a9c0830ac20c842bb884f06ea1e9206cc1530a85020e041856701b10ace0768ad0852f002c09c40d98106014406c87b7052e1c5c10f80a10f821fd43dc821b109e1d3214bc5350f7621b43de85430d46216c28b82970f72048419684090f8211ec2bd88ed0b1a0e5c27389a2852f14d43dd886d0f7a150c35586210d46202c28a8401052e1f04159878900820bcc0a989a70516029413c86130c0e095c16283830ae10ace1f98439116e09ec4ca81550eee1d7c36a8769134609a44a442978b1a163c04084e70786268a06cc0510a6a16d414b80d902d7087c38e40d980a216d406c82970566020c0b5886d0f910ace10f85430e361a8c42d832c852f03642da808300a214d414b87c70f8a21b43e4832d10b623fa14bc0d90b6a020c0288535052e1f4410e85430ea61a8c42d832d0fb62d84442429780a216d406c8083052e05ae0b5886d0fa6222c37087a70eea1e442a1821d0fea010435680a5013216bc2f282b282d7145c13f834704f6218440c87d311160ecc2a187f50d5a1a8c35580a50b5e216c32f8a2f02d6102430384910ade18cc210c2fb079d0a5e02885b501b2150c351885b065a0c6c14b84210f190a5e02885430d46216c196831b068e2e9c49f866681b316d4041805101b20a5a2f4c21f0e310a5e29a821f052e1c7206cc08300a214d406c82970f8d036604180510a6a03642f487db0b1a163c26f83c30c761e3c2a186ad0bf216bc36c809704ca24dc1d386b484cb09ac1328731801a08f236cc51b0406235c08c80ed15261d4a31dc58f07860c6c1a38ac108921ffc3da40d980a216d420085350c760c6c210878f04be0d1c06c82168c770a5c04141538d56188435685af147a054c4d345b58106014429a85b50c761f343ef87d710da1f9436c87f501421c8a36cc0c90fae048418d85350fbe023428b84f50a861fd435186ab012e216c310819508161d6412286d90f2a11844d382750eee093419d46d9848a03241a3833d130a093231dc0510a2e146c41f863b0e321f140508121040617d4401840908f61d2a31dc83f0c76150c35686a30b5e216c36c80a10fea23743c646d98a2e1b64398871a8c7720fc29a863b0fa21c7405087f48d6b0034005867c8c770d1c13d8819078620fc18d8543100a1ab435180f30bf2216c3ce86d90e360e9459c45b58106014429a863b0b6a1f7c14bc3f306360a5a2dac0510a6a203c2da86b4901f17a43e347a1874a12d443746b58a6a150c35685af06361e8438e80f30d691e861f982968f3b1c54378c4e70b1916d629a86f10f8e0c6c56083930b691bc629a85430d5a1aac2fc86f10e3a028450c46f184be146c1f988a9087204444448203094612d404b80a111561c5231dc535107e1f7c2f4c3f31041022e355865f079d020e028804b0a2e1f3c3e1831b010614ac2b087ed043e1c9404587d902421fd410e8543012e1d6c351885b0816091419d85e90ebe26141d3800b0cc9022e02587ed043e1c943e1831b11a61004045879708421f9c21a83cd095a) (ReplayFast.packedGroup 6 0x276c46a86ad0d461ae42fc885b0ae21dcc2048375048a14941018097064e0cec3dd48ab940e09ac455800a93d317bc53a45cb831e172a467c04113d1227e07b803d07ae01fc0b4485f84be2ad2420cb0108111ace1f988ce80db283442f855d00d90986062889e84b3098412c44e98ac613a2307c1470bb7094c30785da89a313440a1842882c304640b040e380c2038c1088176807f00fc5164447888e1acc420480980960f9c4048ae0948f15a4523466f8cde15c22a9c553090215c231ac60d0c692d762b38215038616325adc1050dd92d3e1358936948b1a9429d48538726214a265c4cb14892d260c1825d034925d64ba8528967b2d9420d4b3387362cca0c3c187042917c62bd85770abe17c259ac02701612196432853c832b19b441581950a792cce1a28af0959b074c5664aed8b02161c0d78aec92ab112c4aa4863972a218a011c02700460372598c0e701791dae1d38052805b016c016876b03060682596c31d13dd294609982ec8c6712ec31947a184ca2942359c7a10ab612a45328a050d65217e5bf885e964f0d243db4b1990861d3258bc237046a2dcc3ae4b15874e0e541964a658ab6299257fc3750bfd2bae0938b2c94c30df41bb8327156d26fe53089bf093e1d52573c5710a3a1022536c7c50f162c3439a48f1824a23c249ec37d12791f4e52d8a5d093e1f4a208c4110ea5261e536859888eb16342bb8987010215d423589ee838711d40e184ee95bf0c4c1954acd823a0582565c72307421f32564c0e701711fd63fa875695830dbc0634abd88ea23f255cca290aa21eba55bc9e10815227e0718061113d0b4e295894b16a109be169826e93f327e4555cadf08292a962af838f14c929be12d8a6e8e630b7419a825984b21cc254bc1050cf929be255841c94a715a43b14a518956104a524c56b0a61291e2b58264948b0fb42114a3d815e039251ac033005e0a2250fc0af0d392866138833c942f0cd416e823c94030fd45c149f7815e1a524f8c0330062109a1ffc5dd0d1908ee11a823b08161db2086c477021a0ffa4f7c00b001a29024f2c2ad15d525760e9895c91ab121446a42bf95020afa2e9c04b0ba513de26684f6871315441c449e184762a5a4efc10516ed23fe5da88fe87b710d41ed49dd872e2e8a315c3f70c55276e025853c85530e6c15442b188020ac24ecc4b116f52516254894484e30b4c13843898aae156428f8388939f2e2c36349cd89622efa4dec47b0a1516ce02185b305f126d625a89b09023002c40849af8aba157c38a48c7873e231a4cbc47b177d02ee2e380ba82030404537497f846a08ec2034963889612a421e8412876327441d888ca92bf08dc11d842292bb0474244827282c7010c0b1415d82ba02fa137c02504dd223e09b888e92ab12b428942278756089a1c4c38912412546523866292932ae417648f790aa02fc00a804490270eac31bc4af0af510860548a110136224217dc0a906fe245432c80f711ee204a15fc5a5138e18dc2104079836a1092022c32f07ae02fc03c82bf05060bec02285b38b6618da4a1c2510e890c663a283190d35250618a869a91ff158447f46f194ca1bc4531493f86ea245249ec24f065d248e1d5839710ed246659385770aea0e5c24f8876917712ec2bc419f8ada067c45d8694922b17ac5c245858ab20ed42c24239847208d43b388cd0ddd0b1e16182c708192376296856b0ad22372176c3f505d9243618e8ae69217187c281416f899e05ba0edc1db1701241604f89bc91ff15dc0408575072e23e624f89a29177158451983970756016c09b88bb001523de03c83d685530e4c15448dd84ca0cea138c02504e101ae321851d00d5234e25b8bbe91731d441258746850f0a1c2e1c5c30d5122ce44c853a904f209c29d48b180e61042451c25f08920a4244fcb51042d226632f86aa8d4f0904353488f895a077c0d4488b842a081c0acc1c102b122161d58b468de30b3c37843258496216c4008121064920fe09e8b3a864b102c19289cd07d20fac4ec43258496216c400832511c51bc653184a904de00ac48246279712189c2c0463b87f61bc2025c04b107e14d431d86fe90a70e9443b463b8c76214c0258705043e087437486ed0ace223443fc5290f4918ee429855b0096020c31d808110ef002c006869490db00c45984853907e14cc0258706907f012c40bc08d0e0518ee2b2863a902b07dc289480f84d6201609b841a8fff1d5c25984a1133d146e28d87208feb12e4252899e8f63002c00686668f3b023c286474b896e106a378c155085d1b663b182648c8315742af82648c770f0c2c74633894e267a2dac3fb1579146e1cb83ab133d0db610d875285db128c20d404b80960ba6104828d04550aa61d2832c8257031419640f58642064c12640d984ca106202ac3970aed01461d28393168d012e02580510e82054c0258051011a1cf406c821f0e1203d439987410a6a1ce410e8727130a159c3af812b111a19845108071015e0e9c02a40f580a2023439e873501b2087c384804b0e82146428a80a9131e0dfc49181110c82087435c87270ae2159c15440d980a2012c3a0808d0e7a14d439c873f0106156c2c783c301022882041c5630de10146041856700a221fc041c08300a2023402587eb01b20ba43e180a903de087c39280fb01ea23043cb40f58696))) (q (q (ReplayFast.packedGroup 6 0xfe402443f387e60122188c41f08b509f620f827c853f10d402441e3883e117a0c2c839009101ae125837f0f5201ac194416d86f62b7a00ccbb10032101a0b5c0a5120502ce1ff84da80cb159c2c78ac1042d0126024843d0f75012602480650ea50126024841080cb01943e381e30fba01243ef821f0e3a03ec0f7832102d602ca024c185053e1f442bf86ff03c61f7405480490af611ec5d0812102d90a7e37f81e30fba15fc2e787d101520c445df875308f60a7a2e7c06516ca1f1a2bfc1e30b9e1f720b6c2090e7101260f187dd009614fc03287c700921f7c10f871d01f608743d2875280931a8c37f843d0f7602a40248739030a05b40718914862301943e38311118e2d82024c049087b01943e38b0107362752024c0490f7510ce254843d10b227e2024c0490fbe0614219431180ca1f1c5ba88c7062110ce3e886ff03c61f74054804b08661f6c2a086ad0bf208ac0f2875309120a7a219c06508661f1a024c21f00921c72059c0b301c90c465b1857683c7019448d87c6830b01943e38b6513a9038e1ba89d480cb1bfc03280e30fba061418887df043e08740f7871d0ea6078c3dd431180ca0dd418887bb115e04445c283ab05ae1c7410d87530352234c0f28a9686230e945c2418580ca0b5418886b501c61f740c287df043e07bc38e83950f75061603282d506221ad407187dd009614fc35685af030a0e5c472871c862311ec07187dd009614fc35685f900ca0dd44c087df030a129c25187530fa20a7e0928ba084c30bdc0ea850483ef1af43388ae6836316b449040e38416038a0c2c0a101521eec1d4871c81c7038c38e821b0ea606143ef856100ca2efc04084a71759038e0c287df00ca0dd407187db07521eec05481b10ea6012439c81d3023222bc48a87dd0bbe270c484878e836301941d583970d6a2d845ba418580ca087c10e871d0ea608b406a897480cb27543ef80650fba08742a6875282d704145ca406580ca06c44e487de80cb06143dd804b00ca14ec351885b0fa207dc0b58311081905ae100816a836305ac10080e300ca1f6c3e8804b0a761a8c42d880b02d612142aa87a30dbe1dcc4208409002e0e0c4f080990dfd05ae0c287bb01c61f6c032816b0e3a1f440d88485009614ec35685f90fa208745d08753022205b455a87390a5225d406981da836306143dd816b0e3a1f7c0d8869f0fc106c60c287bb04c2012c032853b0d52187c355865f0c421a8c42d86a10d8205ac38e87d103ee272418880e30fb6012c3d187710dbe2ca42068a9b080e049428e829f05e60a2c28284fd00ee06c44e38afd1456075a14fc9330f1d09860c287bb0096019429d86a310b605ac38e87d103ee0aec14f8383058e1f7c0928b610ea6098440f429f80ca1f4407187db090e012c29d86a90c3e0bc428284fd03620a7c0c287bb0d56197c31086a3101605ac38e81f70f461b7c1e783d701d201ec2d2868d09b615fc3c1857106361f7c43d833b068e0914142878e830b01943e880e30fb61d2c0c2880702d61c743ef811100ca1f44092875302da1ce40f2890f03ee22ac130c4a704c21ad2455c16b0e3a243c5b08578900f012c07187db0a761a8c4008a1110b623a41278ae88e97012c29d86a31016216c400837f090a0bac10088408cfb04c40ed42eb86fe12145a6416b94e21bfa032c0650fbe05ac03287df05d61eec0fb821d0ea604145a7867c86db04cc3a5406583ee0bac3dd836d00ca1c7410d8a330ea50db6296880716c1019617587bb03ee281c1b68561044e1ad445580c500c90db650389dd146609945a142eb86da1ce4175871d177a1f7c5038561044e1d7c35a4bbd81c61f6c3d187710dbe0614448c04b0a7e1a8c400837f120a28445c3898f091611fc448436d85d6167438e42eb86da087c17587de95d3012c29d86a310b6200435685f90f461dc436f8a1311d218a41288ae897772bac31440ef870203ba193cb0715da13fa0fbc32703ee08743a980b381661e945d7c0d112e91536105854c952f05b439c481387ee14c20fbc1f70ea62754208c21d0fbd07de0fb871d043e0c9e4ea87de83ef02bc54b41e3820a0e9c1ca867d0d6a016c5a4418581521bfa071cbbb01c615a40c240e3975e07dc5dd81e30456082c5d787dd0ebe1ad44098ba30e720c9c20087df01c608742084bbb975e2ede03881f783ee03e41174baf8e3a087c3ef85610aee02042ba849f175b25ac35a4ba7872626fa5d1c20903e608aa193c7d1064e1f7c5cfc4a9177d0c9e10f821d0e3a1d4c0828327172b016c33e4327895a07b4082832703512e2e294897502f6034c0d24b8596c215d218cc04b06312e0e254857a96f709141764b77889222225b9c52d042915562aa83790ae1046e0e9811a803b0074048498188f61fe44c087e096cb0e7c1c78b6102e21ad25b1c38f0d692d862af855d0d6903be07783d090cf0e04433428d851a08c2219c22b045a078c2194b018fbe087410f87530e3a03ec1ce8ab5820a19f451ec05b147928b64ba80e0864f04dc33e40e382b61f7c3e8816d145a0c9c3ed804b0a9e14f410e821f0d5a1a8c3a9871d0bf2216c405856b0ad210242b886b50a4a0dd4101809701c528b63e887df08f6121424987db0ea6087c38e81ed020a15ac2b486b500c223140d2813b02f608442948022864f1f440b6854f0a5a) (ReplayFast.packedGroup 6 0x78604587ab041e012c1508abb0f3d038e04587ab01c61e640f0872f1226038c3cc81e10e5e022c3d5804b0f0a0a84470879e85430b9417082df07ce092c57a41e183c20a6e04589ff0f55078604587ab05c20b7c02587850dea02a402082890c32188c0fa85f90b5e11c446b852501da080c08c84fb0e91038e04580e30253008c56287aa81c71ebc4ea80e30cba187c32d861d0cae07d404587ab0f5e012c1ba812906921ecc17282e105be151c238842907ce1e7c22388d9089e1e9c3c2872f0a06057c144412985c60b9416f804b1096147423840e38f5e0b8c16f80e3079d022e14d82e305c20b7c02585a70a4a0f9c1f7879f0bce1ecc2f4802301161e142a086ad0d5617e4310865f050a0a2400a81290f5e0f3c1ba8a650f4e1a7412b860d0c9a0a8414d82e305be0f3c51f80cd071504a600a824505360b8c16f83cf06ea0dfc3cc82570636184419d85d5012e1bd41018041043a04a2045c5e900460b8c16f804b03c21e6436a87af06fe022c29f46d58b4e0f9c3cf81e10f321a7442287a68d3b17a401185e70f660b9416f88cb0d561aa432f861f150213f41ba837f08f619f643787ae83c3169c1f3879f07ca0b9416f825f0cfa1e9c46586a90c3e140c27e847b03c2106c39781d30e9204dc09786388cfb2ddc25484ad0f5e08743a445e98b4e0f9c3cf85e70f6619f43d385ed0e921a74389821f0bd11a7607d84688cfb179c3d985a707ce1e7c17282df13b61aa430f85ed0e92241c3d7850303921fcc10f87128bdb087410d87af17261c4a2f4c9070f5d179e02585a70a3a28a452186c68b4f012c413847185c20b94211432d8d2613f2133c6250d5a16bc59f41d995922d7a0decbbb150d062603d85ed03b1008e011874f0f91008e27a80230b4e06242b6821f0e32041450f81bd0d3a007e12e8a3d0a522e2c00f817b16e60cea0dec5a70312087c38c8023130a2c52011c1890bd206f43e785670b4e008c13385a7037a1f3c2b3881b0d3a016c011847102f6060c09581890ada065c3e6875f12e104ae294825d1701008e0de87cf0ace169c40d869d0046066c36a40238b4e009c12e805b1716039401180d5025506f62d387d1037a1e2c38c825d171608a20dec1890bd21edc3a787c90b4e1f443cd87cb0312154433e8735130a1d7c196825d0972179c3e2817b0df60854536852d0fb610fc58981bd0cd11f6e3cd87cb12221f463cd820b0f951f362d3805b01ca28b400d80c500e22134196479b8b4e189435685f90f161c6412e867d0e6a169c3db86fb01521d7c117898517160cb423d84b9178a1f123a7c5a70f1607b438c874f152504ae2d380dd169204aa3c5c21f031119f60c485e90f16169c082852912ea034c33e869c8f1703fc2d3474f8b4e2e2c4ba84b3094204aa39cc183094a069a335cb91176e019231ac041117a150217cc2bd04a618d417c45158a2a147433545a7831208743a74493892615c2247c4110b1506260c4848f0f9a169c3a7470f8aba2dfa154c2a90e611ace222822a8a1b11040f9849f08b614320c4c48f0f9a062415485770ac21f322dfc3fb0a61123e1748735091e1f2c37d87b70152012c3e6853b0d5a17e435985bf0be11ace17487350f9a048408c87c511a61d3a2f8c6a311ea24522dfc47b178a1f1425b84a3096a1d3c196821b0ebe1c6225fc2d700a505860e98160832306440c684fe891f1f342df87b7091e1bec25f89ff0f1512fe05487c504fe092c536877713aa0dd419786431006265c3cd448f891e15845df8081094625ac196448f8aee157c2ae832d091e12d447684bf0e9d123e2f8848f0d3916fe1908b2710e5169e5da84bf84361c620dec34f0b4e1ce2016c22b045a06f42df402b805a00aa237c17f020a2d62015c7e50056003c108c21f043a1c7c0828754805b1a2c108402b805a00ac2378214805700b450a802b0042009c25f82ad08e2130a25fc02d142a084c01580af018d00ae10a852d005511c612e81a0805b11c4016821193aa0e941c98a5e805b11c43f28211043e087438f875502f614a451e402b8e1e297c25e896d105d007e057826b0056007c25f825d0059084616a896d14bd035616582d500b6035412e82f5035205ec10889e500e119be1dc8a2b07a1148e1a383428a3f074c27f441f8882053c217406b86fe092c242806b0a3e148c337410d883e04320e1c41f0385012635980488f8f107c5ae45b58b6a0122378c6f100911eee20f888a8f5326cc024479b883e1e6a041c08300911e9643080488c7718ec0244159883e0562187c41f061d0f6e1ed80488f472de4024435f86be01223c7c82300911e0e4d480488eef2c3c0244771932a01223a9c89d00911d2e43880488e73274c024471d9646012237fc86900911b7e53180488d7b2b7402446b59416012234fca770091173e54780488aff2a3402444f394120122277c8e7009113ae3bb804889cf267402444e392f6012220bc41700911386454804889bb22dc024415782ae01220aac155009109ee13d804889b7138c024445f89d6012222ec4e70091116e26e804887f70fec024414f829e0122221c41f08b910de21b804888831104024443b8876012221fc443009110e621c8048887b10fc0244435883e13ba218c431009110b62168048885f10bc024442b88560122208c4e100910ffe20f84f287f3)) (q (ReplayFast.packedGroup 6 0x2f1c3df429985e6133c582818f0a050a5e06480b08527003414b4289874a15ea142c0a3157e14ea136c307052509661e0848e83c30dc41b98530825b022c32986510c2a18b413b84ca825322641e8408b811607843d582590f3e04a43d3836d0cf904a612c879f03c21eac094879905120b8416f82990f0a092c14286190d8204b43d98533157104b612c879f05321e140948799049609b4096830308220f0444a8674853309b4094879905121ebc17182e505fe0c141a686570d820dac5b6871d0c821eca136c26d05320a84154878485430a6412c879f03c21eac09482a10f310a6614c82590f3e07843d581290f320b8416f85170a660dac3d987850822092c4de861a84db0914096826d053310f4223412d85121ebc094879905c60b7c1bf88350a3204b2136c25902520b3c1368aa1069609ec14c42cf84b21e7c0f087ab02521e6416782d10a16144c20884db0f6614cc150878506960f8c4cd83d886d710f40f087ab0a661ecc13d8752855304b4182843d052309ec1a5829084b3111c0f087ab0512096430e87b284b307843d5827b02521e6421c82890f5e0b9416f87a509d61e9c2a186ab0d52197c30f834d09fa0d2c1e0847b0686289c18f825b055104b60f087ab02521e6414484290f5d04a62f4804b088e04b4094869d0f4e0d1c29783350a56022c2f683f904f610f41b5895913dd04a609681290f3e19743d38259104e11c212cc3470b6a09ec38e895b04b11b5621e8770825b04b4223469d825219743cf412d82521e7c32e87a7011604b232eca450cf904b632e87b3087a10443b84129825a1e1457f812d0f0a097c045843907e6104c23d82890f5e04a417182df106e153c410467d85121ebc17282df090a13f2094c1290bda19f41e0865d0f6511c61f3847086d70d8c1b583348cbb0a2432e467d8a660f043d9467595320aa232ec9cf157119062088895055118e618d8ab08c4710e41f988888c3b1ebc17182e50aa211022f6c31b025a022c3c2852384f6148a2f4c1e10f550a2604582888bcf038c2a54511873e15ea22ac3050a250a8617082df05410a261448447825a1e12220c5330867273c2c0436d94861a4a106c20d06af0e6c2bb428983c21eac02582890f4e0d5c1b684550a7d0db621e830506960f8c07e8071088a136c2884357887a07843d5804b06ea0d5c1cf8305071e111c154428983c21eac144872f0882012c17282df0a7a1a8435486c10c3e10cc27e850308f6074c3a4884f0af61e7c1ba812106d90c9e53c832683ef12140fb4325825a0c922eac2ad0f41169e24488f08a8f0824146420d86a208321efc44b12f10f1e1cd878686b30f1c1ac43af878e0eba1d6c3c707590c361e3830c86170f1c18543c5878e0f12011c3df00450f761ee802287b30f6401143e387c6008a07ec0fd00450ef61de802287230e44011438f871e008a1c6c38d00450d161a2802286970d2c0114307860e008a182c30500450efe1df802287830f0401143038606008a1ccc39900450e861d08022873f0e7c01142fd85fa008a1cec39d00450e8e1d1802287370e6c011435386a6008a07dc0fb00450d461a880228a1b11a45c88528888f116c45244418f3211042ae85770736008c1ba81e10f56012c1ab444183c21eac025853d0d421b042198577074a0e4c154443385c60b942a7855b0b021eca1b6c8af0de90d5e29f889915010aa6006800b0c710a2604587a2841b14b42ae855f0551054e13d842e825b07843d5812d0046012c29d86a10d82083455c8152841b022c106879903c21eac16f82e1009614ec3558621050a092c3cf83f3048a04b401182890e5e0db42f68748841b083423d81e10f560d5c02585a6841b0d5c096802305121cbc045804b086611043d7820d02a7054c3d9444185c60b9416f88570ff61ecc2a78830886710cc3cf843b00921d2c3a4848d0f5e19043fd4433890a1ebc1cd857a809304cc0244357825a008c04587a706ae1ecc2088b1c86af1e9c02581e10f56022c144872f025a008c29f86a10d822ae4355862108820b8416f850d06ae1e7c142824504962ccc3cc435783e610cc4b18aa504c904b6144872f03c21eac025812d06ae1e9c0f986250d56197c4b38a3e86af0b8c16f85a70a7611ec35086ab0d82197c55c8a29079e153c0a4412d825a091417082df088e170c142412d85121cbc04583570f32151c3cf843b07e6229c20c812d0c71169e5228a788a8f1ecc0f087ab05c60b9416f804b0a8e1e9c29d86ab0d52197c30f83cf09fa0dd423d84850cf9151e22384558d56197c51f844f81da11a2223c1e113b61eaa1abc1e10f560b8416f804b06ae1e7c150c24b05420a121abc2890e5e07843d5808b009610ec22387af148a0d5a223c1e10f56012c214c8b306990d5e1f982e505be1b7c20987a708f613f2144c1e10f560b8416f804b05121bd21a6c37f15010a2602082890543170c2a041e1841607842a4429b86ae008a0f0c1e10e5e022c0c2879f0dea10fc3c28b0d10861e62106c2e305ca0b7c2a8883083c3083404586bc81c70d34011408b8dea038c04587ab05ca0b8416f804b03c21cbc14d878500820a2430c81f5156610a20f0c08b0f56012c107844703c224443c241e18096022c3d5844703c20a843cc444785ca0b8416f8455089e1e9c3cf848507ce19d2150c20f1039) (ReplayFast.packedGroup 6 0x1d7c1ba835d0ebe16743938ae10ea2109c18d88130db2203432a442791ba025c23a86ec86bb01ac041875b0aa21894351880b0ae2012c42d86ad0bca17e435086c10eaa1d343a186d10f461c9c21387510d1e136452a82c70812160429283e906ba080c23b8302884f0a7c1f9845b084d136639387430da21d443478a5508122a7429283e909b2080c346847782161bb2156c0830eb601ac025874d0ae61a8435686a30d521b042fc885b0c3e11dc3ac82ad0ea212143fc837503ae1e8c393868f08122ca41638525048a080c04b833d09ee0d120ebc55100d61b4430d84cf143a03ac0eb42ad810611dc3ac82ad0e99075e4c984ff09fa06bc03fc07f03ad0ab63ad82ad043e1c2c18d88130ec6195413580af0ed60cea314c5510096264a2b9c53d00d511de3a680830eb60ab42bb8215074a0e4c4d8847710410ab6156848b8a5614b441642ad80d60ab439386250d46216c3ac856b0ad226c410f870b074e15cc04b848b0dd915ce29688dd06761d4412284851651122e15687270eb2087c23a870a889b10e422644758ad615a44d883a700d6230c226c8c10e8d0ab628687588107020c2b3859d08ea122c3854083855a159c23a8759010626c43af863e81071d34226856706361d8c3a8875500d61c9c4ed86a310b62c4c04144f789ee1bb2156c56701021d64156850d8b3a18fa156c74d01021d64035844d00961d5429e86a30d5a17e431482bb055e0ab4393821f0e160e9c397831b09ee09942ff833b05021d1a27bc7270da21d443478231890a08c2226c44d0e99122e10f8758889b11343ac850d0c7d113627a855b1102163426f83c3137e26c41d28572884f17544d84421868a2bc20a2c2770846109c0db814487f32e9c2ba42ed8e9a01ac0f7875906ea012c1fc870b072e0eac1d189b10a7e1a8c40086ed00d6241423187430da202a44578a11065e044412282ed0ea224f457582e087f31d34035804b07f214fc35685af167e1bb21fcc06b03de1d641ba839f071e26c4055804b0a7e1a8c1748801122a0cbc0888b7b0d1d0d2613d83c51031091e1fc8baa84632d2c42d84cb0812103452a8b2b0a4a05aa035c75700d608c43938851041e08aa118c6ed09ee01ac3aa875713fa13142298751117219ea035c757041601ac3a389090ead01ae1a487590e721d5c1188727041e091c3a8806b1631091e3ab823111c21c9a118c6ed00821ce417983490eb2122c3a680a906fe2a9c37683490eb21ce4226848b0e9a0dfc05481c90e861b441238231100224545c3847f084108c637687570b8e235c076820b0461132e24285eb10b6202c5a58a551652284c2aa84ca889b113427bc74d09172c443ab444d8e720bcc1a48759089a140c264894d09161bb43a186d106fe1a6433184f716d61d6a34cc6ed015201044f9444d8dda01043ab86990bca2acc0b343498eae082c4fd875705d21c9c439844d0ea21bb458683490e9911363ab88e10e4e1d5c3a4870b0e721bb410589fd098a11343aa8747108624ac3a647498ac215d42bb8397094626d239cc7571552082c3ab435386a621ca39ac56106ad1cbe3768719843a1c12389c2e90e791bee29d851d105104d6353813504d62cf237ac35b0b2d1bc61a8830507c509c61a88270812b025418146df84ba1d5234ec6e916b627da344c1f3045119f6015857880fb01f41e843cd8df21c045df89d5093e214a03ec07d079d0bd62648430859b15b410f83cd003e1c920ccc1eb00ae06a20bbc183094a0fd439c81a3083607ac031412b93fe1e5a00fc98504ba007c5d7867d020a0184332802705ea006c0d4817b059a0244038401f8332097408289df12ea03ec5c5852901a61c1c062817b025619945a38177026e04c425d87e70fb21d043f6801f03621f0a0ccc19905aa19f63af8b468333066412e867c83331a7410981990d111a76062869d168d1a2612e8b8b0d111a7608280d50cc91a2608280dd004e199233ec105149606a2043c37f01522ea42908087124106c61bf80a9024212140fb81b1175101462b08b7500a1048e09189c08ceb1c3c4ea83971109014602885768cbb087c3f64657940e2d1a01bc1d5006e05a21ecc3b305de0f620b8c56102e10b2620982c90a15194e1c7839f13450be617c853c8ca3189417cc1950d5a1a8c34985e510b6122408e81d302d210342828b21002a0a0c17c464b83d2232207ec0fd00e1190624288d50d7214542b841298252150a318c4af11f118be1c5836d0c9518b607d822e88af159c314445588ae1152314c3c10b1d187634484d88c3715444e789d0893b1584378445b87e6116c50088a1093a15a423c81071749036650080d8871b0c741c687ee8c3317c42a045ed938626ec4d345e98766148e18d85228b83183417041bd8b360b7a071c0e310e5022e04581bc8b7b022c44845b9811621b22dac08b144516960458aec8b43022c318459f811629822cbc08b0ff914660458ab68713022c1c444218116108228bc08b13c113ae04585bc829b022c0a641d78116075a265c08b16dd123e0458aee88e3022c2e04447811629a2214c08b108d0dce0458a8686e3022c51242a781160a9a1b6c08b0b2d0dae045859e869b022c3164303811618ba172c08b0b490b8e04585b880d3022c03442e1811618a216fc08b0b410b3e0548864855303cc48a89888543))))) (q (q (q (ReplayFast.packedGroup 6 0xf361e6854d09ae1bf22a6c56104be28cc4a4885289af135c23d898510a62f0226bc04b010614f4351885b0802158410b898510a622ec2a643cd81061bac190804b0a021bcc26b86fd0ac2085c1e682f30a761a8c354885b0c3e14a4011898510a62f0445d847b0a9b21dc0f083e512fa1022294c48911050f7643589b8877b0ef41ee450193aa0e7c1d18501135a1ba45ba851d8436008a286c9fd098a114c37e89d70de510d644a82b5086a01c402b888e8a030e3c28044ab853e0b2625582c88a030e7c43b44f79396008a279ca330045136618d84e689af27540b88852895b12b40114085810a008a268c535122d108e26782f305e207d4360832707da160428e855708460d344f643ed899e0bcc17b82f1077211c41f689c70d761342012c1370836009454844c79322097423d8b8b045d07b62ae8b68820b0e4423a40d583da231403081050d022e94013892501aa0372261c38f073e267a097c12f0045125e006800b047d122e1fd8242826704cc011447785560ad41d6447588ea0e7c565447594ce0e8c38a44678a6a1bea227c53b0d4a2532226c1af0a761a8435481f50c3e01e427f843912c1109e18186030449039e243847d0a861aac32f86210d5a179435086c10a660bcc020828b080a270c27c8b9d03aa2bf42c380e70b491066355865f0d46202c35086c106f22e6c2aa43f98aa214cc2698583035e140a1f8c38315050fbe5c4807d05c50f8e1f7814116810f664c18022876f2014011438d898e008a1b9c54d00450d7607980a312a2219a1aac1ed00450c7e1d28b248573154435c86930d8e15c427e858106ea0f620efc1df0571064e03e8b89057d060e296831f042a206c520818304d2002a086c57716ea064a041c2090ac20854103810d06aa23f41fa8082821b158410a87a3021a020e2b082170106078406343559466085c041896d018d0cde11a85c104ad0ca6241849506990c9e1da8ae4831b063c0c6889686270ca418a83130b2d01e60dc8078862f1e7418642ed976a0bb2187c3550e610bb618b82ed00460c3c2ce8023064e1ee43c48733066e158427787bf0f86074c24481950d26295a19bc7b900461e2419b84ef0f7d0cde0e984890c4a194435686a30d52179442d861f159a24d452a8b2909fe0cdc282430f864e1ee424484f511d619cc336885b0bca1a4c351835d0e66074c566813d0f8e079c187435d864e1ee4475885b0d4616dc46587be866f134c17880150c1d0a0e354861f0d46216c35685e5023a09fc27a81d3091223ac2308935055a0a0c27942ed976a008c2ce808d05d90c9e2b089d5044e05c43b242ed8e660bb43df428389920a0c28042ed85da0c5e47f87bc85db012c29e81d30d52187c4ea8bbf074611ec4a640838412020c14642d98bc2270a156c1250819094e5088596830f15a40c341fd8402026442084090706145a0ebc55d0aed070618d8345066d06ee1a8838c8313094c00b8015017d042607883b6811f154c2b88491060501fe1f9841908360a7c261406b89fe01fc27e403f809614fc35188010ade22bc04d8b7c805b07e40fe8745028e2702014c04b0406044c5be83f11281008e035803f005a012c29f86ad0bf20c8417686ed0152082439380230ea225cc5d088af08f615bc2bd8758804701ac01f802d009614fc35685e506420bb437682090e4e27543ac821f0e161d7c011852b0a9e159c2b4875b1362023c4c880fb0c5a072401489c30e8e0bf41a583e2805301ac01f802d0dda023c025853f0152087c38586a90c3e1a84360832105da0824393811105b2039405a844500521d5420c81d70899023e2b7804b0a7e1a8c40080a9115e01ce08888da804700b401f86ed015201ac025853f0d5a0c8417689d50eb21a8c400816d080216bc10487270e861b440118073115e026c197811f02262df4162859505c2182423f8a7b089e1d52039c56f004701ac01f804b0a7e1a8c37680a9043e1c2c3568215100205b4354861f0b5e1a84360832105da1d0c3688b8706fe0e1c07d862d039211140dd875500e213fc039808f0992008c5b583b30eb61abc5648326805b00b41034083842a14a40e08206807f1d34156803f0eb2122c1fc8576807f14341ae80830eb60ab43aa874d0e4e109c35086ad0d561b042f2865f007e1d44347821f0e161d7c0c483170e8e04241a4c34706910c5e24084910aa2012c3a186d1062e15bc33786ed0082270c44f8165035a271c27586ae862f18b40e489c30dd906263a68083055a109c356875b06ba00fc34787270ea2087c38586ab0cbe17942d786a10d8207d418b81890e8d0c5e1f3848109221d343aa80830eb6154402587430da209fc2b781090dda227c33782bf09ae11c2084c0fb073a1bc201fc75508f61c9c35586210d5a17942d786a108ea00fc224825f16ee1074084813915860d1c557403f880211ec36081f50aa201ac02587430da21d1c13e831b0dda010401f81bd06e6125c1ad86830312294c088811f16fa09943a283171342106a0dec2c505820a2a01fc31b0aa2012c2338465084a160c2c08141028603ac1d98343068a230401f80a5013206f20c4c06b0e861b443768041138605940a08143118202f405280990b36062223ac3f3053e104c5238820884f150c035435d81061d6c2a8806b055a1d3431286a3043e216c405870b0ae2) (q (ReplayFast.packedGroup 6 0x2a458f44938dd20f3439184930aa2023439087090a861aa430f86a31016200435086c10e1a1b34054816d09821c7c267862908fe2a1401f82e0898302a404687210a861ab42d788330ae5124e0328724879b0f34247c56113aa05c4040896d0e2911f622584ec879b020c38d86b7011a1c842a186a310b6265c44b42a789320a9c342415f8d8207d429a84cf1332108c19381430a06221c0ea815f08fa121c2478b31085108c609b812f0cf106e62f5885b1016080c59486f70ae1022e360804b0cde022c2c283b5064e06e403e84ea81170b843a2804b0c4a1aac32f86a10d8219bc1a683ef011622bc2dd4175846208741e6821f06de1c542b584c506b612b438d847b011a1c8437485430d46216c35685f90d9a0d5422982b501fa00440ba89390e1108c610e857282eb07f45e2413b8276150c046872082770abc07a839906420b5416b837505761b3435686a3092617e409f871f06aa04ec0d4413f824208c209dc375055e03d41cc84930d5a17e409086a316961aac32f880b0bca1a840ad840105960aec1aa84a702ea041c2a9889f0276004409f87250ace13043da413f8242012c36086cd0e1a19bc2e882e10b2e2a543a2813e8ba316141da8b8909d5124e351880b092504fe09f810282c704bc0b1459f84820d1450b4595859a1fb223cc2cd0fda19d423c8724816311143164021804202c223ccbbf04360db21fec12105510cae2cd80f105bd0c561a7873a83030ff40c08478813b0c5404e832a8627284c20688e90816121c2cf83eb0625131e4808aad11ad0b462ae8594830b0b4416a8334804706140114435886a008a012c02500450bb6263802281ab035401141df83be008a0c5c18b05d9060e0c1802280ff062c03f45c19522008a086c10d0045007e00f802280a3014401145b79176008a0bbc177004516c632580228b4b203c01141998332008a2cec9cd004511be23780228527062c14940498092008a20bc417004516565ba80228b0f2e2c011435f86be008a2b9ca9300450f6e1ed8022808b0114011454f92aa008a0edc1db0045153631980228a97294401143df87be008a2a4c18b1579147643e80228a1b2ecc011426984d2008a27dc9d9004513a62f78022898b206c01144c193ca008a25dc62b004512e649d8022896f13ec01144b38d62008a12ec25d004512c64d28022894f253c01144a58e56008a250c9470045126e4c2802288a72234011405980b2008a02bc057004505f60be8022833b0674011417982f2008a0cbc197004507760ee8022830306040114443894e008a21fc4a50045066e0cd80228867062c260405b80b6008a0bfc17f004507960f280228273062c09c41a7834e008a0d2c1a500450186030802280bf017c011440f8972008a1e9c4bb0045068e0d18022835306a401143cd8942008a1b7c4b300450db6258802286cb12dc01141318262008a09bc137004507a60f4802283d707ac01141d1807a07421a7c59d0e3e020c1a0404587fa1a1a009c04b0a7e1aac32f86a310021ab42d780a9131e0dfc4948013008903fe07f80228683087c3f240558abe01520d0c8d3004505ee0bd80228197068401140c381d21c1203dc2f70a0601ec1e94093876a1564299853b0d421a8c35586c106c2200432f866f07de28441e885d10196024c06141ed8a66133c219419f86da19fc24d4185894a12e452f416393d2008a08fc7950bfe1f02089c47b096e044c27f406980d22a22089c1d3004503a6021870301d2082c3d4870113fa10fc3798083030a1bf43758b670a0220ec1b940e98ac203a4021870313fa114c3798083098a25f437e820b0a02210c37c850d0ce216b448c88ef0dd103a60218703041603a437e80430e0615242b089d502e202042ba8877081e0d9429840e980861c0c2a58549010610041a784428087020c280851d0e020f3437c804b0d961bbc375853b0d421a8c35586a91002188432f861f008604444be8561023e04640898023096e241c519870706ea24145be85990c2603a41f9869f08361bcc12282f315e503a626784231612140c1e783d703aa03a416f40438a3a1c0437583cd0df2140402181630046074c025853b0d52187c35685e50d421b2c3778161027a067c56b850309fe1bcc23d84dd107a108c383419f8ac2147438084c90b1a1c1c26784e70682138a0b1c561009614ec35188010d5a17e4519837502c602ac48e4163833e1ba2021c3cd0a3a1c0402586f90a761aa430f86eb0dfa158410b80430e0e163444084c903da0dbc43b80ef004612ec2f884e912a503be0e98ad4808714041e6851d0e02158410b80c10dfa012c37c853b0d52187c351885b0d5a179435086eb0dde0d841b885b10bae010c011877f0a52074c1ee848905ee13fc2068a5509a609440a3816280871bf41e6851d0e02012c37c853b0d461bac02180ad815a2a2a021c04b0a0214ec35186eb0dde1b2c192818b10b61a842b0821701820d841b88a130d56197c35685e50ada03bc45885b100860b8c412893481df0ee451c80ef012913a62bd892309d221fa28ec3cd173e1bf45d1897d0dd61be402586cb0dde150435686a30bf2216c28e847b093e12bc206840914aa2f1443b8251049e0fa404f86f48a3b15ec1ba804b0a761a8c37c891501561ba43878922879b0c841e682ed0a3a1ba226bc57d0691) (ReplayFast.packedGroup 6 0x217a042c25f0376058a03ccb890c3901ae03c80eb00d501de114821d04b901962b084f280ab0e3c1de40518436062c004401f8b2a007c041874080930e74004402982a205e44c6401f80920024383801f0092014416687ed00121fac33a87e7176a1f0c2b08119005222bc3ec8375044e1d7c32b4051809200242ca85390ac215d40408bb500aa2d1c25180650fb10126024865d00a21584040857702e225ac5a340518fb20144032c7c30fd61c1c586812a80a3086c02840498092087c3f6804b0a7a1ab435185f90b5e200442d821b10f21c1c24d84c50cca004403281a10fb1019605087810dce04845a582030a4a07e43a284090816168c23d85b5090e18441ad8b470a22019457180f3031101960558a1080bf03ec004404988f21f9a014c1d3091204740ca8bb10d2613fc2a180218912047435686a30bca216c5668a9d153e29540598146802f09741174009811a1c84004871b00421c7c2a186a310b61ab42fc80290e2e012438486b7002e23ac10e87230ac20a0c032835700ee1c4200bc0290e2e005c391810d00be0214392410d80521c5c1ab83c7135e0f4c2bd40858afa1ba401487170012012435b8709011a1c8438d80210e3e150c354861f0d561884351885b0d5a17942d785f90d421c34366815f00ee1c442308a4f134e0bcc073813d04ea0bd427e407786360d1c291834906c62ce200bc00900921adc384808d0e421c6c010871f0a861a8c42d86ad0bca17e4014870d0d9a2c4c24287730c82295420482c30a4a080c00b86e91696166459585d7149e270c0e7814680bf156c086404980421c7c004871b011a1c842a186a310b61e8c10488eb097100b607e8572804300845d187088043002438d8121011a1c8402483550a861a8c42d86ad0bf200a438b86e9010a01dc02f8b39005a0cec04b8ba108f600840d4402d811a1c842a186ad0bf2002438d8b4b024201241aa866b0e4a00b42a884f50d56197c351885b0d4200a438b870d0d9a09142058b2902ea14941f484910ade06a40b5808b04e1017e024849b06aa00a438b852d063a131438a867906de017c0d44077809200a438b8b3500ee2e9449b40858092126c3358725005a1544004871b00521c5c4b6813b0e2901de0bf88b480930874016c72300521c5c01685750aee127c07a402d8e4600a438b855d135e03d431b40098012123c391400980121c7c10e804b005a15cc07e817b10ea114a004c04908f60874031823109360d9c0148717051e19e4010800880c7079449c4049811a1c84024804b005a150c41580290e2e018c39284cf068a0ae2031c04b005a115a024c21d009200a438b84e7063a0ce423786448093012c01680290e2e15a42b58a470e2a00fe1cc8420805b00a438b8401043a00b4388819b02ee00fc256840f0e2a0c742b5804900ee139a024c02d0e220234390821d007e12b438f847b0a861aa430f82f309fa13240cd8177081e225438a403f843a00fc38481e5033600b4388856d00521c5c200828f009206a40d1816700c6070c03b8567026a0b5c4b483ae80ef1c7c179808d0e42150c354861f0d561884351880b0d5a16bc35086c100521c3436687250aa2221c20c81ed099e0fe41f8847f0a06271c37482e101ee01dc306803b04ae247a031c1e503520f7c225808500c5059e10e803f0e1207940cd80290e2e0a3c2868678807f059c0468721005a1c4410e85430d52187c23d84ad0e3e0bac582803f0e490bae10e819b00521c5c0bb840f0e2a15ac18e84e6851f29d40bf8a470429059e0cd802d0e220874374804100521c5c0bb808d0e42056c2a186ad0bca0a3c09e8167039206a40d1802102fe002433c428f80521c5c0bb815b05d6002433c817f1319002600485a504d60664295852f067612fc14742eb8dd20234140872083370874118402d805a0bac04b8375043a066c04687210a861aac32f86a10d820da439285510cde08c40148717043a066c311808d0e421ba412f85430d5a16bc366841b083a0f9422484510e3e1c2430d84cf138a113427543698ace131433c8021004e0d9e12e81a88337023439080290e2e11ec256840f087e1c54016837506c60da41b3819a867300a438b852f063a058c33c85a5081e10fc38a42eb843a00a438b856d04be0d1c175419b8ff21c9410985930336070c27042eb86722abc18e83af02c6103c2d282aa82db11ec0d1403f8936159c22984c5042e10d4063402d805217fc38b40298bde1164391808d0e42124c17587250aa2150c351880b150a1aa430f88010d5a17942fc86a10d820f3438686cd0e121ba4054816d082e0b842ec803f178a18a401484d30059105e23f84cd0c5100a601482e085d71164391808d0e42124c1e6870d0d9a1ba405485430d462004405845706fe16f45c682eb170e087438482450e3611ec20b401392ce004a249c4930e1217be1e687a289db05ec03844938e3e0f34276829f0926044408c83d9095a0d5404280630351124e04687210096124c22c8723011a1c842a183cd053e1a8c40085270dd2233410e8245095a1d2a276c08d0e42150c35188010d5a17e40ad84590e461c6c35b86e901522f142b7891c88b30f3404687210ac2150c35685f90f46085438484590dd2139c054871b0d6e17c4260c47b1789124e16786e8879b0f34391821d0926023439080ff0dd2))) (q (q (ReplayFast.packedGroup 6 0x122c3eb821f01a1077e10481df01fd07c6104828d0412077e49380fc82db249c03880f903e103ee02f854681a30344245821d0fad034600b80f900e209740b6848b02f6084c06280d301a2069407d821503be126c29684a5097903ee07d84a10ccd071e00b80f9003b117c038400980b2039400480c5075a129c00e817f08ed05b624b848b0fae02343ea87b906fe012c00b80f90dfa071c12e8071115e107c0bd811102d9125e02f801684e32b4c138437d809602a416788af082e07e40fd837d15b5124e1d4831b1262135c057855f0b7e0ad2236c46d08d61dc206ec3d301b9123e06280e1033a084a245c0830e6e2efc025876d0dba123c245805112ae086c2b086fd015214ec16786ad0d46149c0fc81fb0bca200420b864f05ae1f4c0e989c302362b6453e448f811a1f52245cbbf05a20f4c3d8855f12d615da0bec355034606a40be847d80b201c223cc3a30af50c2618483ec88d3017c234447580e203e41174471874e0184072422d81f201c2115c22b045a077407e42d985e60b6222fc3b708a5064e35086c10d56197c337819286630cc436c412981e604a216ac3c105fe092a165c041123e170c2a1401d80ae0b54165801d0351117602c81eb0e0a126c1db8219042e031434b8a6706021e540cc87ad015e03d40724199826e103c0cc4301808e0c0404840218a760654010869301dd116e025853b08b31ab42d78b3f0e09115e1a8804900be1b0c07284558432016c34b445194320392226c52516e110d61d4857688630d442968b510732226a211cb45059d07be0f789a286c70d8c1f6441f973214fa1fdc5510fed0bfe29583bf077a125c2154295823a1584125c3c107c9076e29981da823b092c13d811d040a1aca0edc5a90a7d047608e855f0496107c21e85750862141c21783fb09b615dc0c58375011a04ac07480f3056a01c402382950142091405c85c70b9a2004355832f0c4a1efa08ec11d049610f431d827b0495047608e824b087a1c7400582ff095e108c289821b06a90476125808d056e122c34082ab0a661b5426d843d10ee04740ed8070883f092c0958ad309ad092e2ce824b064b0c84028424b84960c944b6857a864b0db42af821b05af031410b424b8e1e127412583390f1a20443c484af11ea0b5c09288af0de50b5e257842301560ce402584f706aa0b5c0d481110c31092e12589a30c62108c04687bf02560a0e13380428497023424e812b09ea092c3ea87d30f620a0c211424b809604ac046824b092e267c006800b0916181411985410d460c9420f8a208497092c09584af084623bc05586470c8617e4401843509ee0d5416b81a902222cda21ac4af0436108e1d5857a88430c7452444178bd620042c48202882302bc120440d876e0f9210cc17f08de031410c43ff863606160c28638870b010409080a101e62b8c47d84c70b8e17241c2885b0cb6284c5ce8afc80e720045c380731229037603081a881930f1c1f240c78192031a004c0dd00110386070800881bf037c00443a3874600221d0c3a100110e461c8800880b30164004405b80b60022057c0af00110346068800881f303e400443a987520022030c0610011017602e8008874f0e9c00443ab87560022062c0c50011035e06b800881a7034c00443c58afa0f121fcc57d07fd0fbe2be84f0803f162c00f43ed8b1e007a1f2c58d003d0f8e2c8801e87bf117400f43cd88be007a1e3c4e5003d0f0e26f801e8783104400f43bf8aca007a1dec563003d0ede2b3801e837304840dc43af8cde0fba09fc1b1027d0e7e4f88470873b14dc21143978a6e0fb200cc3e7003100961b28024872b0a7c22d438f8a6a1092147c12f051d0dde1f984aa86df14dc1f142ad89120ab21b4c3550dbd0d9e0468a0c805304bc014406d811a01b20f4c1e90a9d081e1fa820686bf02343ff41ed880207b21abc44914dd008e2568022869302345a94339811a1e4a18bc08d0dc50ae615c800886130efc00f42f5811a1de2176c3a50b6d0abe15785d485d7284410188e912860b82160c3c3003d0af615e82c108190b36595840a82ef06ec1a8825f060a112418d88a3114205dc24b42c3868e10f4291827b07660f5405e82ef12c9096612c801e805f00bc018816485730e74210428384ce1bf2131c04b0aa2087c13142718fa615d2049c3770125098e176800884af0c5c28540e581ca002206ac21d06be1f54090821d043e021c1aa800908f6161c06a875f133d076e1848814816302c40ed4243967e1c0a118c3931705089e10f8134840f10fc2d241ed8fa625143f241db843e00220cdc21f0f81062e1cb8008820b0414004418982561e520bcc395001105de1cc88ac82eb055c216416784c60eda0a8c3c1003d04d63af8008825704ac1c789d48263081c0ab807082571c3c046812b16a614444cf412b826a04ac098801f0a66059c27b81a1073e04ec3d8812102a1059e095856d043611d42bd41518a0214ec05485f082770e6c3294135826a04ac2884135944204ac098801f0a6614042a086a3100207cc22a88110ada15ec23e837508ea0e6c32987b10146238a095c131003e14cc2808135023b12bc005800d047e090c27a8a5d06da11ec20f8a21023a2d14095413589ea29744f3836c82630f04440412b859e0142082c0c90209043657d873e81f704c40ed40b38636) (ReplayFast.packedGroup 6 0x134c1788b0b126a29544bf82ad006200545e28b97028e027c2ed40c380f203040688489024a2ec406180e380a210f2061c0d1018201e42448021024a14cc29d86a310b6102429282cf0185030610e816f01c605bc5888079038a0344060883b00a21f02060c079018213d43ca8561177e1a2c25141c582de00d442181c502de00d42f341cd81061cb20e2c16f004201e401a80d109120714179885d0eee1ccc2d3866d0d260f8428241c5818205bc396820f03a21af20b7c21d02de0c943f4416f843a03043c9807901a21efc389883b161a107a060c21b043a03040b781b7853621ca0b7c0c10fd2054e1d189d481df1dc42368153038a0fba060c0c1004203bc025807904fe034437f885d099e0f9c0b781cd11d503be06880c1004201e43f4871312ba124a060c0c304fe03040e884ee818301e401080d1024a12243bc86e30fd21efc15081ff0e26074c33d8251049e03bc1018b4b0a4a07e42b0821708120304334866d06c21a4c507859681df049424485f70bea16b42d588030c3e28440b08a5501de0dc40db8a3683ff0344010807912ba1c4a0e8c0d1024a012c01080790912217426783e7112e05bc0e6c2f705e219a40e681f50d822c0c4f8895f064e09dc0e5c6130c2e0d341728557077228720c7c5e90e59063605180f30702189435686a30d5616bc400865f11ed01e610d8078816f099c3824079843a0d24068840700f211a43f2847900560eb203cc0d100420494299853b0d5a1a8c2fc880110b62a7c03c87e50dc21dd4380856105d61ef41d4867c80f30634010853301a214ec35686a310b617942d786a10d82049408e86e50efa1c140e880791386293c56881cb01e216e427582e314aa1614194407981a2049401085330a761ab42fc86a31002216c54f818d023a1b943be870505d61a842f28b4b03a21aac32f86c1059a02940ff80b70396063c52a851500f21664163866f05c502de29d86e50e0a049435685f90d46200442d8a9f0efa0bac16687950f821aac32f85e50b5e24d405b82c280f30084068853313d6145403c42cd824a1ab42fc8b4b0d46216c2f28bc5040612540c7852503f229cc16642eb815224f4175418d81a2049401088630a6614ec351885b15c21ab42f283fd00a21c142e586ad0bf22d2c351885b15c212541f386a103ea27c42f28125031a2cec53981411655101e20383150042047421ec7a30e7d101e18a8407025704ac5d1873e880f0d240688315004214cc1fe80510e7e0824493822d0d110ff61f3812506422ec429d849509061a8435686a303ea17e4400885b13e208e41fe870505d702a417543fd897a03a203cc6c1004203441f483eb0a2e16ec2cd8079064d0d2610d834887db072424f4349843a0d22036c7e300da1efa1a4c08d01920d243f143d5811a1efa1a4c5610691034e069821287a3012c29f86a3101612142aa86ad0bf22e841b3c0a509710d8e11781eb00390cae1b38314837f02bc340411586ce1f8a01ac20b0e25008601a8021043e071a055c80b10b62b9a01ac035015606fc0a8845913b604520dfc0350156008419581be85b7018416d432b803a03e422e431181ea1df437280ed01ee03c407282e300b6261a0dfc021006a02ac08b4115806a0324055c0210ac20b4456982ed13dd00d601a81bf0156116c0a840ab8f82054438283810156034408a83fd0e7d045638287e9022a237a154c121095d06fe0108561006a06fc1548bbf07a6110c258836313450aa6068812116ae05441c082a901d106fe0418561177e117c1b18576806b008406881bf006a1f04025877d0dca1c1408b81210cf60b3c0e1c251024f1d142fd411780c61cfa01ac0210ac2045c0a880d1006a1584010812113b62ec4355847b0cbe15ec1ba83ed07660f4404dc25d12cd01ee04d807b06560f4201ac561004200d408bc4a7038500d60a885610a72008406883e70a6a020c39486cf0e661bac0548541097a1a8435686a30d561aa4093811703ea16bc400885b0cbe187c5088367062a0c4422388f3080e0f941f6872d048a11d426483b312520f54268803512dd0d9e1aa83668787062c4d141bf804206fc24541c3845a005a0dfc56100420dcc168851b0aed032604687e88043086c0e1804b01a206fc06483c3043a0edc12580210fc90f0e0e1821d02da1cfa1d6c701087a1ef216ac3c105a906fe0e1849d041606fa16ac44505a9070e06482950759032606880c903860f0a0b6c20902d911d607680f1045e072442443c3897e087410d82538fca11141b3409d8702028c04e825283870324068812501d212f402840c98192023424e40c9843602342b080c909ea0f940e18214819315843f180c907ca0f0c28d857b0a1211d2219c21d0e7d0eb62b0843307c906fe1db81bf07c90d9e1d684748193158406443498aea0d9c0c58348897f12244d544bd976211ec58d44b9809614fc351885b0d5a17e40fe8ba088bf0f4c22f443d815210f2257c0ab070217ca255c0c5133d129e1e683e488d702d407244338aea0204235843289472efc040843282a305441db83ec8943087c24fc05f045d0f7e1de83df07c9127610e87e889170dcc3f4447786e61cf4586879288bf110c510443d8242276c35685f10bf2130220fc5010e0906e6292834503710eb61db80c885ab10f45c782d4851b03cc05084c681a3)) (q (ReplayFast.packedGroup 6 0xc840098033023a14ec35186ad0b5e029c3824033805a008429983210a761a8c4008239010e0084016853301a214ec35081f500aa00cc3678b030f45015602a8021005a14cc068801b0a761aa430f86ab0cbe1a8c40086a10d82024c04f838101e6028c4f18855019e24843f8852704a219bc583858309d606d40d781b3141e13fc04e84050205027e04f802d01a2008404380550a66004c00a814d0846020e08885610106126c16b825d01ba288204fc015010e004c08b403d8bae0b8c01e81d50201021e0438095805a0344154801a810f0084016853301a214ec35186ad0bca17e409080ad012a00bc043409583f6027c1014087803600b4010853301a214ec351885b0476024c509880100260054189824f012901560748054805b00541b9802c80ab004c382402d80360344381802d01c6028c1c08121122a171c121402d8e06005400987e901c6034458687930ac204ec10c82d700e2126c340825d00b203e4180899e8027008400d801501a215441bf8013005a14e40258121016206c40548b0d05f6021c48a82f5062e015424086590d8a04945c483b50b420f5c07684b6816300b429c8816805b00b400d8021002a098a016c7030026006c06881b1005a1f8a02ac01b004215440688491049e2a8a016c4f500361c0c371877900260dfc010855106420344025812105422c3433d82fb010e24543c9824f04a2100c24085c70bbe1b1409281d90ba22a7417085d301a9004e01085510642006c06880e3002614cc06d401b805a006c05c87bf002a061200dc01506e6015405c812700be005438187130036224c05481a7004f00842a880d1090a15c435f86b90bf219b44bb401b81721c4c010889300aa0e1c1bd86e30ef21c0c2a8856d01a202c43f18bb90cf60944191802707ce006a013c0d10042102433686930cd2012c360869b03f207ec2cb84cd1325006e06880b9002a049c016805f06ea00dc38187130cf6091412e8b0d0f2602d402d802700360d2c13d80cb04da13b201bc0e501be018402d80c5133e00dc3404055802a049c20f8373002a02e402f80d10e261fa40ad847908ee15341a58054824f087c05c8015024e0616105822a824f1fa42b0813b042a03f4117849b032e130c2bd40a781a204840108533002a029c05482cf13ea049a0bec06103fd053601080d10c4a1a8c40086ad0bf200540a685270386233209dc56108a502e605c805f002a005a05cc02d16ae03440be80b9005a008410f87c10c4a1a8c42d86ad0bf2005409082030a4a102424d847b027615ea0bec02d01720ba439940b9843e107c01085330a76028c35685af002a09744b380b882570a040e0402d805a06e402f8015009204ac1a88185015e126c0be821905ae06fc120830e825700b400a81b900be04ac1b981a78ae61f8a095c1b9009604ac01081a70aa200b406884f5090a073c0eecb13099e19a433688090d821a4c0198992839f005424d805f009204ac0ad835308c2073c23884ab01bd073e00a849b004206fc0bf857f0c76084c1f7833f01ae0ffc0ee81a48373087c0d3c015005a0d4c0c4c2170fd100de2b4846e805b00b410f8015006e0da424f40378256034401086250d46216c2a88121090a06e4204402d834e00dc00a820d0fca00b4218845281d706243c84037883e00540d38037009208341a88457093606340be8218806f09fc068812b0042189435685f916961a8c42d85e50d421b0409085330642028410682030dca148429281f90812102c2438b2b006e29cc0e784f90b06160407584ea834f04ac01086250d5a16bc20f8015034e017c02489d50f2a233c10741a78256028446087350f2906163b78219047904ae095835105d20054139873f043e012402f849b02fa086411e80af0cc105f6296856b0e6104ae0be82e90256008400a82730e7e034424285330a760fec35683750bf2087c02f8345002a03442288097015e2e843308111043205fc2968185156201840d3427387362b4c22f857a847b039419e805b0479085e1cd8a1a841f039423881ff96a211520c6c0af0d2d05f61a9871280d7034401085330a761aa430f86a10d8207d42428551002a0f9c267861b00d62872095c315002a0d5425080ff82560c52009c11d062a038c00a835501fe004c37540ff823a005407f8209043e03e42fe411d862a008407185330a7200540be87c10e660db427b811d0a7a1aac32f818d04fa0d6456781d192b607161e28342831b005427b837506da16c417783d701da151a0bec0e3032a1cfc0108315023a005427b836d01a21bac0c684bd0756062c088817d1441065600a806282df00540108557012904961bf855105f624542e386590d8a076415f40e3811a1c4a061c927045a03fa060c3ab078501e6038817b042500c606883e70042133c44b82730cd219b40fa86c10d262c0c4af89f1165e0c9c443827705e20bdc0e54015843a005403c8021018214cc068812507ba00c40ca82f90d260bcc294403181a201e401080c10a6604941ee80e2802b00c403c8021018214cc0688489024a030c0e981950a760be434986ad0d46108c29485e510b60af449a82ad164200542d940e389122ec407140318062030a0a3c31b09ae0d1c1c9890d05ba0a5a018c0d1018201e4010895d03a614cc24481950a761a4c35686a30a3e14a42fc85e510b6) (ReplayFast.packedGroup 6 0x126c04a80710966030412e8059060211aa013c013000e065439940078126009c010853301a200041d4853b0d5a17942b68121005e27240034027804200040138533075214ec354861f0d421b040fa803d004214cc00d84cf064e03441f389f1071e13445e0847b160a221c27f827705e20bdc0d681ca807b000400a803b08f6009c01085330126006c29d86ab0c4215b424981cd05e628d4041800680770ea45e040398242001e010853301a214ec351885b0d5a17e400a8b45174210240b5822301320fac00340278ada006c00a811d062a0ea427b4019873a221a000c0010192000400c801307a900660688019004e008429b8551007212140ee40398002019a013c001007600e400c801b0042154406880010126012c0908067090a07dc01385710156197c04c80a50d72177c34886c50cda00bc4c98a5509a61664337803c80cf0054033802b044e0d7a033c0150936023404a87e3013a0d540df817f0426035c0d24039800200e401dc01300ee1efa01cc01b0706006404980d1024200e401d86c90d8a17e42f2802f027d00ee0688039090a0064090804b0036008401d84cd14262db433683c9065900ee00080190126006c010803900960e0c1bc855106d6180401d80750d5e2e24112806701e201f43c980778416022c03b407d81a2048400d84cb0ec101d600d838306f20b8430a800101a20064049848502420f2413c80750416079c09e807d039208a4045c0f9026101f62f08b0a80eb006c01086e30f262e742f6403b8036008411384d68073034400c8001002a0484049801b07060de40108551062e15bc01d83e9081219a433986c10b5e179401c8339008205a40b281ad145e02f407880688073012c010803916da132437f801509361f8c11385cf06be267c0df809508e100ee18b80d10242012c010830305c2185401d86270d921b142fc885b14aa1024085892e8077006c1e483cb007209e419c8041136d00e600985e907a9006607180018126006c00a802101a214cc00086e50c4a1a8435686a30d561aa40fa86c10bf216bc2f2885b0cbe187c01c81210032227c01d815f15c2218c162805b054a01ae2ac83b50932182c1d7405b81a22b841f38b4b00360054010816f0cde0a9c26a8425028605041cf82df014e166a01dc01b01a200e4049800100421894355865f0d5a17940908019113e1884351885b0d421b04372853300b600ec2ac81090ba1016e06880130f82006c15e83cf0766148c3ca804104920a2a01dc0d10072024c000801500261f0401086250d56197c35685e502420064351885b0d421b040b7805b08c60fa4126840908f600ea02dc34d0036008444f86e500261f04299866f075e10a41d98a9d0b06148c0d789c30f290066000803901261b9402d80d10042006c31286a310b6048416386ad0bf22d2c2d786a100260e2c317864d07d2155c204846508820f2c00c831880b70344010801b0126000400a80130f821894351885b0072048416383750d5a17e45a586ab0cbe1a8436086e50a660d6c2ac83b51712126c01d847b09f629545e28b290fca025c0528b2b06222bf201dc17d012a039412e818d02fe069201cc001002a045a000c0930036008429980d10026154400086db00aa1ccc29d86a10d5a1a8c35586c10bf21794405865f02422d2c01c400180421544049801b0a660344000853b0d421ab435186ab0d8217e42f2880b0cbe04845a5802f00730f4401c85710aa619bc44f808b092217442148a73035a048a01cc0d1004214cc00d853b0d5a1794090802f0bf20de42b783671789006601c80bc800300842a88093003614cc06886250d421aac0fa86c10cbe00ec1f389f1003219bc02a8001076a01f42e8400181a20084049862507ce14cc35081f513e21a8c4058551003215c4248847b0aa60054035831506aa216c35685f9011e0b842ee86150002022c3a280990406044402d4055802a027a000c3e700022dc40a2401981a2008400d862507ce14cc35081f513e21a8c42d86ad0b5e1b042a88379070615bc00c81fd03b2028c22086af17121354213403b802a00ec04f86ce8077008404986250d46202c42d86ad0bf2154429980d1002a00ec02a85710aa60c5423d849106aa065403a80a70116026402d81fb11a1016e0d481a300b605fc33040a7889a05aa03ac01b0042063c0c9403b81a2008400d80930c4a1aac32f86a310b61ab42d786a10d82154429981950ade00ec1f484090402076405186af171213ac07b8075017d028e00d83cb117d00ee010801b0c4a034435086c107060de435685af0aa214cc1b5860100761abc5c48627044a0f441008ac88077008400d86250d4603442b7837910b61ab42d783cb0bd21cb401d81fd117d027e10480c281170344010801b0c4a1aac32f86a310161a842a880150ff2154c248808a813b00dc2388179133d025607c825d00e205ec06981a48127024c00a869d002a126c01980f904ba01c4229817b0a5a15ac25288768127004c37c40878026005425882d1018100ce01684710066037a02ac02102960342019c0c510ed00b61d3817910ed004e010802d0a66004c019853b0d46200400a80550efa1dd453f837509ed015600d8321002600cc08e8095004200b4299801b0642004c019811d0a761ab42d786a300aa029c021802c80ab008401685330036)))) (q (q (ReplayFast.packedGroup 6 0xd5401e851280ef096407183c102120bfa022c0e306961e3a015c391005500fe085851a805b049c05f402b818a123c07c8078803f038c0be401b811e09bc0d440158ac215e40eb807713dd004e03e808b14cd003600680d505cd003600d800d0fd2087400a80e300560112006c0130e0a0874009870501c6033c00a80e3027e0034298821f077a0efc34e802d017a0cea009c0a7002a1e8c009802107be02f401f829300fd004e3d180a70096005410e873f0232007c08e847b0326074c2a080130d52132430f851e803f007c3038794814f0054022807d011600541db8b2d01c614c2022c0e3027e00341db8530801b0c7412080a702aa049c022800c802b006c00a87790a661bbc3be87a30e52065411a8237031e1d7206cc56d028e01940c4803b06ea0a3200ac015003715840a64015802a1fa410e801501c600ac00a80e3027e006c058c1270d0100ae21081408037038c00d805a802b00ac00a8705043a087c024869d0381005601580e3002a08740588795023a037c0b280ee81631e8c39f811901c6181c05840158056038c00a80d900fa022c2108a6681b31e8c39f811d0f2a036405088c081b304743ca87a30e7e012409540158056038c00a847b0ff20dd410f81c100be02bc2cf813102aa049c08781e1033a038200ac21f01c6005409f80490382025c0ac87a30cc200ce4608648805700ac382821d01c600cc067c07d0116108443b4033843e1a7404a849b006500ae31286ad0bca05c407187a30056087439f8795030602c63f280db02d61084080829301b100ae3d186250d52187c35586210d5a16bc0b8832100561cfc3ca8ae3019e11ec04580b1049a0b2c17989a7048a13f413a8937099206340aa80f0819f1e543d1873f01c604fc06787e50596091402d817f824e1a5a067c0e3027e0612015c7a30c4a1aa430f86a310161ab42d786a1043e033c23d803d0ff20dd41c1802b00ea11ec2aa85510d82012c18d817f032d01d603a80af126d05fe0bf8130832f181433086a71326098404b81d9160d033e071813f043e1e8c0b880cf024e044433086490bc6025452c40cf81c62084067805a832b087400a4171802a047423d87a30c4a1aa430f804b01c6087439f842102be074c28f84c9002504f62b08170803f1f941e080db027a0bfc12b801f0582057a0c9c7e502be0efc125418f8a820104143403980720d3a0c2c03d02b21a5a0c1c119158d05fe2b5812482fb037c077417b81c610bc215815708e60fba000c331000105de0cc800082e72e0c0004005800a0df2039c073000105c6002827082df0d5c000416b855e00020b4c2070001059e118800082cb05dc000416382ce00020afc1ed000105661478000829b136400040b381660002042c085000100a60148000826f04dc000414b8a960002099c1330001044e0898000828f0d940004145834200020a0c7f5000100960128000827f1694000413d86ee000209dc51d0001008e0118000826313a4000412f800a067a093c12f0001047e08f800080cb0194000412590260002091c183000101fe03f800082431704000411d8c46000208bc005066d042e0b8800082130b2400041038376000206cc0d9000104061ca800081ef211400040f189c60002073c43b0001038e1f9800081bf10e400040dd89ba000206dc29f0001035e0b1800081ab10dc00040d38d6a0002068c8dd0001033e5238000819707a400040c994a60002063caab0001030e1698000817f1dec00040bd84ca000205cc5ff000102c61588000815b09a400040ab928a0002053c4bb00010296513800081472d54000409d8f06000204cc94b0001024e52d8000811f0f64000408b887e0002043c4490001020e002825480fb103c0004077896a000203ac26b000101ae209800080cf1054000405b8836000202ac41d0001014e1fb800080870fd4000403d895a000201cc44b000100d625480008063096c000402f84be0002013c173000100861df8308803700041f985a5051e291c2a2401580020fcc311843907b603ba009c00107e6138421c8111107e10b2002c4010003005400980010ece010c0138ad305a2003400582328003004c00283d5003600e401a815b041600040f387bb02b215ac0638212803700d400280210002004c00d80d10dc600bc3f4806d0e060e143c98039000a00bc3f4801300da09fc00d80d1006a0484025803108f600f201cc08d0071010e0028001043e032201cc0050e06001437180d1004200d400080130036087c3f4806d070a00e43c9403d802a15845e0849b098a0bb40294039804200040a3801a806b00143898035108500be10f8000804f00541e98288800b0014021801b004214cc29f86ad0b5e2cfc0004007843e1c12002c0010042006c001c21f016d000600082f5000208d4068800300aa1ca409088628007000406882a3053a08d400280030da6008431286a310b61e8c39481210a310006003801500020dcc04383a91435001e000856d0126004c00d80150042034429980070db6009c29d86a10d5a1a8c35586a903ea1b042fc85af0bca216c32f861f005e057c3de84f706ea03040908ae1113e118c43182c500d6016a017c02f01a2009c00980070db600042b68039012500be009800700020a543de80d1004e024c36d80150036008423d80e70f12158409d82d7042a) (q (ReplayFast.packedGroup 6 0x15dc2ba818b0125005600684cf0091004600a8011006f023c0a240158022005401ac02b005b00340a28561086a00fc04085770aea042c1ba818b0182024c43b88cb009613241f24015805a004407480150e261efc1508037006a1f8c1ae800d0ef21b8c1ce85c5048500de00687130ef21b8c0088561006a1f8c26780370232074c023857906ea245433b85df0cb21a441b781610236140c0a1839d072e18f403d4047826a028a01bc00d002200d42b0814700ca062c1d5851b003e058c01b82b6802b0044074802d002a29c400684cf0c4a1aa430f86a3100213d40088561008e0144054804b06ea15e423d8a6b110d012e354861f032222ba024c39d03a6140a023c011028e01940c583ab003e058c0188045801a051c2b080c10ed200de01483f903010056016801101d2099c0088561028a00d43de831502320b5c4578375002900d607b8010806302a40a3806506ea062c1d588af065e0444122801f00b500b60168010805f00342a186ad0b5e1a840fa80f30252076c5268396805b158418d80b907260e9400f85308027158401a831f00d6281400f4011805a06dc0168151001a0044009870501421fa43be802d04fe00c43e0802f0fca133c31286a10d5a1a8c0fa86c10b5e200401b873f0436126c0228a670576011c00680a10a6a14844908467059e03340ae4047801a14d41d88a1d159228c409683ba808b15ac12e84c508a60ad407e8071060e011c02b8090806f004410d802d03bd00be016802f002100c6009802d0022040c10d849b14ce0e6405c402f843600c2016c9ff00261fa422d80108027087c008c9ff0022004c3f4821d005a00da009c00d002209fc29a80450dca1df438280fb0e7e11a43f28049023200bc054853b059e1ab4351852703f207ec2f28801082e046c3278012805f00bc3e040498022125a022c011002d00be01782b88063021c03c402d805e0d440248085067a104419a401395b2020a008c013093a0034009802d04fe14d409a816d043a1b943be87050e7e02a408c853b059e1a8c29381f903f6200448a84170c9e28441ba8245002200143f2815f018605bc492821500ba041c09c4005801a14d429d86ad0bca001435140118efa1b9409a8a6708c6061c2cb80110d2d004e0168321002604d424d8141133e025401880090a56058c06b86808027003401683210a6a04d404f849b008a1b943be801314ce1cfc04a800910f2030c29d87e50d421aa4267839d14b2242a022c263038d00b600680450f7e14d43e0853f0d52187c36d8767043a1a8404f802d026a126c39989a300fa0254004852b01321ef4267839d14b2140a022c27f008a02cc0c6818701ea047a022c045043a012a00cc0190019012e01780d702f202e2022c21d016602bc12082ab056a08fc02283470389011624d83b713dd008624d8a20803f14ac02189ee801b003406a89fc801b003410d804a801b00340a98044801b003400f87bf0e061c4c150804b008a0a543f181d302321584010879303060b642ef847b02922452010c021008900fe01f89d480431584010404b828a011600f87e9043a007c3f4821f003e0034025803780be04d424d8141133e0e84030825d008a00da025c01f0fd21c4c02587930e06010400682a10f7e0dfc071807301750026229800900e1012e00f87e9043a0084296801f01c62924123814101a6267a010c0e30a62037c10a877101ba1524091401f803e0084015c21b0289008600f87a301d200342b0814502162754040804b06ea062c0608541144202a435181191229002e056800a803f007c006802b0f821c14025802100aa01343ca873f050a103410d83cd0115015606f807f13b61ab42d7821b167e022a010c02b0e0a007c044802100ee03ec3f283df0e7e299c4ed86ad0bca01543ca8183092d02263828089009a1cfc00687c1015223043ca4089801a1f04382877d0dca09fc16a87a30fca1cfc4ed86ad0d461794044800582360464002408981be01fc11680dd040a0e3203fc0e3079a05d2015c21f0055015606f80a6805b04d424d801d134603e4004c1eb02ee02d4004402b803e08740e3401f803e00b4299800d0056013410f841f0f2a1cfc5ab86348057007c01680df01c6086c03c849b01ba055c1f78770803f00b400f8533001a1e8c0158017083e1e5439f80a90c6900ae3e0821d026a017c015849b134601fc030825d01ca01164c581a8803f00b40448017026a01543d1873f0232107c054877d0a6614fc35086a30d82200420b8389048a0114055801e808b037c29980a50089005e02f821d002d029e01882fd0521022600687c1043a04d4015849b134601fc01882fd05b500b6001802c809b053c073804d04120224038402d814e1e8c01680bf0e0a1e5404ec73f01522302016c7a3026a14cc00680a70a7e1ab42f287c10f121be4399821d0936268c15d807d012a00b406d87bd14b21064165844f147611fc08b402d801a02b401687688113027404440a7814e037c07180bd017e01543b880dd04f6152410a80c302f5015606f80130936299c01880ad02fe015205fc21d04c502f606f800d0f82087424d89a3006201f40568055024e1da2053c0030269023e10d8152803700f400d408b81fa005a03fc391074207bc082407781b601da016c00d01c600b2015c07d011600ac4d14079860a) (ReplayFast.packedGroup 5 0x87427a832104fa0d6410f80950a8e04d40f181230389003e00487e9043a00243f18355007a1fa410f81350936267c03081a9026e02c2004c00d0022003c46586a90c3e002414c804a801300040318008801f003400085370022003c02585410d5a16bc10e87050152004c501873e8027015c0b6400f80020c8400180098012098c04e8704801300441318794800700441a781f300350006006801100021e243df85370a821aa430f86ab0cbe000c13e83590df2002427a84cf05e60144281806503920dd40e889010a5e03cc01280448013099c01f40018006158400880010e061e4c389806d01b22bdc10d812507520152000c003002200042a186a10d561aa4310861f027a2c5c004803b001e0bcc51a801500ca0dd449680f301d1003e00885430d56188458b86a90c3e1a8437986d70e5a0054017837500c9002600684cf08f6044c582872c8003003400088cb0d52187c0048b0508f60a0c01d400982b600440e640018ac20d3c01c817302ce00040094003801a000c3e08011043e09f41ac821d026a126c4d1807d012a002429681c4800700340088003001e13d40f180190fd22bdc10f8011043a007c09a8140803f003413e805300aa0e9c0bc801f03a10066001800f0032015c0114019801a14dc26788cb0d421b04193801103ea257c354861f0d56188435685af09ea078c01086e50f2a1c1439f801900822b8c23d81bd00a600cc09784630499008600688cb0d421a8c4058011043e15441f886a90c3e1ab42d7825d045e03b411681ab0052016c582892d08f60dd4019802080b7003429b84cf0d822db41dc832703ea257c37986d70e5a0064517847f0851003e007821b0045015e11080b68047008c24e4055837e0152011c31b00460e9c0bc821d0192299a011c31b000600440258023024a0874382873f05020342011c055043a0632007c00d0006004402b87e503c6087c108800d04fa0c6c00783a702f20744011801f803e0ccc035400f80ea003a02bc05b0fd2087c02e81bf00aa0e9c0bc8057133d016e00680030a6e004429e86ad0b5e016c024c21f0091016e001803d0042003429b853d0d56197c35685e50d421b04008803d04fa0c6c02e803306ea0e9c0bc81d1003e0ccc09f805b0c921a5434b86050222154444f8a4f138619bc0a1806880bb00f41aa805c8067004403a8055012e00cc34e402182b2017c1d381790041017e03a866080bb049c014847d0351015e0b482b680a7014c093806680ab01d4353404d843e116a001c15b0e26000c0b6404b843a1e5200ac01504ce1baa024c7950e0a2b8c39f401b82660d3c01c801a802327fc008403f8ac2))) (q (q (ReplayFast.packedGroup 4 0x4446586ad0b5e012400680110006001427a81e30002001c0058719001a232c35685e5030610ca005c4f5001300441db813508a6126c262801d001608b412e8059009e0aac1858090800f00440258011076e04d424d84c500161922002c04d02d9000e001802b007d000e00187e9043e000c3f4821d0006000408a40038006086c0008003043a094a001c00d002214d400080050642000c2a086ad0b5e01240e3400580120d0400680110012004c0cd8535001e00142a086ad0b5e2b8c0034013843e1e52007c03d0022082401c81330196009c09d830c80130004008832b13b61ab435585af0cbe00243c8870105660d8a004c03d06aa08bc076822d078e143c1f182ef15f1001610f873e8003003c0008011000a1e4c004856106421c0c150801304361c4c0238183023215e449f85de802700443c982f309ea0c841ae800d00ca051c008851b0756010c06381e303ca04cc0a5826f0241001600680010012003c29b84cf11961a840fa895f0d52187c009829900221bcc36b80050399004e00680010012003c46586ab0cbe1a8c400801305e6005443380e8802b00c40744013801a01941ba8537099e232c35081f512be1a8c40080110de600c401781cc801f0024007821b007d003e0a28009801a00243f480110f260004007806f08f6) (ReplayFast.packedGroup 2 0x107c00880eb0082056c0a989db0d5a17941f6810c800b004407581450fca0d5424f841f13b61ab42d780a111ae03b42b940038002087c00b4001800200d40028703000600443c980010fd21c4c003848d03a6046416c4007801a0044389821f09ea056c0f18008800b0004002802d14e203a2002c00d000a)) (q (ReplayFast.packedGroup 1 0x150435685af0bca07c4004808f000e1cfa004c011028a125c3ca873f0142026c46b40058006000400280fe800f060c3ca40058002001410d8001000a) (ReplayFast.packedGroup 0 0x8d000a000400180370fd10016006853500020044001841f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2429745 : (runProg 6 (evenMask 217) (s2429745,get4 s2429745 0) p2429745).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h30 h44 h52 h58 h64 h75 h91 h93 h96 h107 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u95 := (R u96 (R u93 (R u91 Z1580 91) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have good : Claims4 f s2429745 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u30 (R u26 Z1305 26) 30),Z2541,Z3610⟩,⟨(R u71 Z362 71),Z1822,Z2758,Z3811⟩,⟨(R u1 Z814 1),Z2050,(R Z2882 u52 52),(R Z3956 u76 76)⟩,⟨Z1056,Z2342,(R Z3232 u64 64),Z4101⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1520 30),Z2614,Z3658⟩,⟨(R u26 Z452 26),(R u37 Z1879 37),Z2783,Z3858⟩,⟨(R u26 Z879 26),Z2117,(R u57 Z2925 57),Z3977⟩,⟨(R Z1123 u94 94),Z2370,Z3325,Z4121⟩⟩,⟨⟨Z161,(R u101 (R u65 Z1703 65) 101),Z2680,Z3710⟩,⟨Z599,(R u37 Z1908 37),Z2802,Z3880⟩,⟨Z921,(R u107 (R u75 Z2211 75) 107),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3998⟩,⟨(R u71 Z1167 71),(R u107 Z2414 107),Z3390,Z4138⟩⟩,⟨⟨Z293,Z1753,Z2699,Z3763⟩,⟨(R Z702 u94 94),(R u37 (R u7 Z1971 7) 37),Z2837,Z3931⟩,⟨(R (R Z992 u28 28) u52 52),Z2299,(R u121 (R u93 Z3138 93) 121),Z4082⟩,⟨(R u96 Z1213 96),(R Z2486 u128 128),Z3510,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 (R u91 Z1425 91) 96),(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨(R u71 Z366 71),(R (R Z1843 u44 44) u52 52),Z2766,Z3821⟩,⟨(R u65 Z847 65),Z2056,Z2889,Z3960⟩,⟨(R Z1072 u69 69),Z2353,(R Z3236 u64 64),Z4105⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z2619 u52 52),Z3665⟩,⟨(R u26 Z456 26),(R u101 Z1889 101),Z2790,Z3862⟩,⟨Z887,(R (R Z2138 u44 44) u58 58),(R (R u57 Z2929 57) u58 58),Z3985⟩,⟨(R Z1128 u94 94),Z2374,Z3333,Z4125⟩⟩,⟨⟨Z183,Z1724,Z2685,Z3733⟩,⟨Z652,(R u101 Z1932 101),Z2806,Z3886⟩,⟨(R u91 Z945 91),(R u107 Z2252 107),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4006⟩,⟨Z1182,Z2437,Z3434,Z4149⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1757,Z2722,Z3775⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),Z2847,(R Z3939 u76 76)⟩,⟨(R (R Z996 u28 28) u52 52),(R u101 Z2311 101),(R u121 (R u93 Z3149 93) 121),Z4086⟩,⟨Z1221,(R u57 Z2493 57),Z3534,Z4165⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1493 93),Z2579,Z3641⟩,⟨Z386,Z1865,Z2770,Z3827⟩,⟨Z864,Z2064,(R Z2910 u128 128),Z3968⟩,⟨(R u30 Z1094 30),Z2359,(R (R (R Z3262 u95 95) u123 123) u128 128),Z4110⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z2645 u123 123),Z3689⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),(R u101 Z1895 101),Z2794,Z3868⟩,⟨Z902,Z2148,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3989⟩,⟨(R u7 Z1139 7),Z2380,Z3352,Z4129⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),Z1732,Z2689,Z3752⟩,⟨Z679,(R u101 Z1937 101),Z2813,Z3901⟩,⟨(R u91 Z954 91),Z2260,(R u57 Z3106 57),Z4011⟩,⟨Z1194,(R (R Z2458 u44 44) u64 64),Z3443,Z4153⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1761,(R u101 Z2736 101),Z3782⟩,⟨Z765,Z2025,Z2856,(R Z3947 u76 76)⟩,⟨Z1021,(R u101 Z2320 101),(R (R Z3179 u58 58) u64 64),Z4093⟩,⟨(R u96 Z1225 96),Z2511,Z3551,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u93 (R Z1498 u89 89) 93) u94 94),(R Z2591 u122 122),Z3652⟩,⟨(R u26 Z443 26),Z1869,Z2777,Z3832⟩,⟨(R u26 Z875 26),(R Z2086 u43 43),(R u57 Z2921 57),Z3973⟩,⟨Z1108,Z2366,Z3319,Z4114⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),Z2676,Z3701⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u101 (R Z1904 u69 69) 101),Z2798,Z3876⟩,⟨(R Z911 u90 90),(R Z2167 u122 122),Z3052,Z3994⟩,⟨(R u7 Z1149 7),Z2392,Z3384,Z4134⟩⟩,⟨⟨Z287,Z1749,Z2693,Z3759⟩,⟨Z685,(R u101 Z1941 101),Z2829,Z3918⟩,⟨(R Z966 u67 67),(R Z2275 u76 76),(R u57 Z3117 57),Z4015⟩,⟨(R Z1206 u32 32),(R Z2482 u128 128),Z3501,Z4157⟩⟩,⟨⟨(R u7 Z341 7),(R Z1791 u43 43),Z2748,Z3789⟩,⟨(R u96 Z798 96),Z2033,Z2863,(R Z3951 u76 76)⟩,⟨Z1050,Z2332,(R (R Z3209 u94 94) u122 122),Z4097⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u121 Z2525 121),Z3570,(R u57 (R u26 Z1244 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2547,Z3612⟩,⟨(R u71 Z363 71),Z1831,Z2760,Z3813⟩,⟨Z833,Z2051,(R (R Z2884 u52 52) u64 64),(R Z3957 u76 76)⟩,⟨(R u93 Z1058 93),Z2343,(R Z3233 u64 64),Z4102⟩⟩,⟨⟨(R u65 Z67 65),(R (R u30 (R Z1524 u29 29) 30) u32 32),(R Z2615 u52 52),Z3660⟩,⟨Z453,(R u37 Z1882 37),Z2784,Z3859⟩,⟨Z880,Z2122,(R u57 Z2926 57),Z3978⟩,⟨(R Z1124 u94 94),Z2371,Z3327,Z4122⟩⟩,⟨⟨Z163,(R u101 (R u65 Z1704 65) 101),Z2681,Z3712⟩,⟨(R (R Z620 u5 5) u29 29),(R u37 Z1910 37),Z2803,Z3881⟩,⟨Z924,(R (R u107 Z2217 107) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4003⟩,⟨(R u71 Z1171 71),(R u107 Z2420 107),Z3401,Z4139⟩⟩,⟨⟨(R Z295 u69 69),Z1754,Z2700,Z3764⟩,⟨(R Z703 u94 94),(R u37 (R u7 Z1973 7) 37),Z2839,Z3933⟩,⟨(R Z993 u52 52),(R u101 Z2304 101),(R u121 Z3142 121),Z4083⟩,⟨(R u96 Z1217 96),(R Z2487 u128 128),Z3512,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 (R u91 Z1427 91) 96),(R (R Z2565 u52 52) u58 58),Z3633⟩,⟨(R u71 Z367 71),(R (R Z1844 u44 44) u52 52),Z2767,Z3823⟩,⟨(R u65 Z849 65),Z2058,(R Z2906 u128 128),Z3961⟩,⟨Z1076,Z2354,(R (R Z3258 u123 123) u128 128),Z4107⟩⟩,⟨⟨(R u65 Z71 65),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R Z2641 u123 123),Z3666⟩,⟨(R u26 Z459 26),(R u101 Z1890 101),Z2791,Z3863⟩,⟨Z891,(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121),Z3986⟩,⟨Z1129,Z2375,Z3335,Z4126⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1726,Z2686,Z3742⟩,⟨Z653,(R u101 Z1933 101),Z2807,(R Z3895 u76 76)⟩,⟨Z947,(R u107 Z2254 107),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4007⟩,⟨Z1183,Z2439,Z3436,Z4150⟩⟩,⟨⟨(R u71 Z321 71),Z1758,(R u101 Z2729 101),Z3776⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1999 71) 101),Z2850,(R Z3940 u76 76)⟩,⟨Z1003,(R u101 Z2313 101),(R u121 (R u93 Z3150 93) 121),Z4090⟩,⟨(R u96 Z1222 96),(R u57 Z2497 57),Z3545,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),(R Z2588 u122 122),Z3644⟩,⟨(R u1 Z392 1),Z1866,Z2771,Z3828⟩,⟨(R u26 Z866 26),(R u57 Z2070 57),(R Z2911 u128 128),Z3969⟩,⟨Z1099,Z2361,(R (R Z3263 u95 95) u123 123),Z4111⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1659,(R Z2646 u123 123),Z3690⟩,⟨(R (R (R Z489 u73 73) u76 76) u90 90),(R u101 Z1896 101),Z2795,Z3873⟩,⟨Z903,Z2154,(R u57 Z3000 57),Z3990⟩,⟨(R u7 Z1143 7),Z2382,Z3359,Z4130⟩⟩,⟨⟨(R Z269 u5 5),Z1734,Z2690,Z3753⟩,⟨Z680,(R u101 Z1938 101),Z2815,Z3911⟩,⟨Z956,Z2261,(R u57 Z3110 57),Z4012⟩,⟨Z1195,(R Z2459 u64 64),Z3477,Z4154⟩⟩,⟨⟨Z334,Z1763,(R u101 Z2740 101),Z3783⟩,⟨Z771,Z2028,Z2857,(R Z3948 u76 76)⟩,⟨Z1022,(R u101 Z2322 101),(R (R Z3205 u122 122) u128 128),Z4094⟩,⟨(R u96 Z1226 96),(R u121 Z2516 121),Z3564,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u30 (R u26 Z1517 26) 30),(R Z2592 u122 122),Z3653⟩,⟨Z444,(R u37 Z1873 37),Z2778,Z3833⟩,⟨Z876,(R u121 (R u107 Z2093 107) 121),(R u57 Z2922 57),Z3974⟩,⟨Z1109,Z2367,Z3321,Z4115⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),Z2677,Z3703⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z1905,Z2799,Z3877⟩,⟨(R Z914 u90 90),(R Z2168 u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),Z3995⟩,⟨(R u71 Z1158 71),(R Z2404 u43 43),Z3385,Z4135⟩⟩,⟨⟨Z290,Z1750,Z2695,Z3760⟩,⟨Z687,Z1957,Z2832,Z3921⟩,⟨Z970,Z2276,(R u121 Z3132 121),Z4016⟩,⟨Z1209,Z2483,Z3505,Z4158⟩⟩,⟨⟨(R u7 Z342 7),(R u107 Z1799 107),Z2753,Z3791⟩,⟨(R u96 Z800 96),Z2034,Z2875,(R Z3953 u76 76)⟩,⟨(R u93 Z1051 93),Z2335,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4098⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u121 Z2529 121),Z3601,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u91 (R u75 Z1375 75) 91),Z2560,Z3613⟩,⟨(R u71 Z364 71),(R (R Z1839 u44 44) u52 52),Z2764,Z3816⟩,⟨(R u65 Z840 65),Z2054,(R (R Z2885 u52 52) u64 64),(R Z3958 u76 76)⟩,⟨(R u93 Z1064 93),Z2344,(R Z3234 u64 64),Z4103⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1574 u27 27) u29 29) u32 32),(R Z2616 u52 52),Z3661⟩,⟨(R u26 Z454 26),(R u37 Z1885 37),Z2786,Z3860⟩,⟨(R u26 Z882 26),Z2126,(R u57 Z2927 57),Z3979⟩,⟨(R Z1126 u94 94),Z2372,Z3328,Z4123⟩⟩,⟨⟨Z164,Z1712,Z2682,Z3713⟩,⟨(R u93 Z635 93),(R u37 Z1911 37),Z2804,Z3882⟩,⟨(R Z938 u27 27),(R u107 Z2250 107),Z3098,Z4004⟩,⟨(R u71 Z1174 71),(R Z2432 u79 79),Z3432,Z4147⟩⟩,⟨⟨(R Z296 u69 69),Z1755,(R u37 Z2703 37),Z3769⟩,⟨(R Z704 u94 94),(R u37 (R u7 Z1974 7) 37),Z2841,Z3935⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 Z2307 101),(R u121 Z3143 121),Z4084⟩,⟨(R u96 Z1219 96),Z2488,Z3515,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1429 91),(R (R Z2567 u52 52) u58 58),Z3635⟩,⟨(R u71 Z368 71),Z1858,Z2768,Z3825⟩,⟨(R u65 Z856 65),Z2059,(R Z2907 u128 128),Z3966⟩,⟨(R u30 Z1087 30),Z2356,(R (R (R Z3259 u95 95) u123 123) u128 128),Z4108⟩⟩,⟨⟨Z87,(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R Z2642 u123 123),Z3668⟩,⟨(R u26 Z460 26),(R u101 Z1891 101),Z2792,Z3864⟩,⟨Z894,(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121),Z3987⟩,⟨(R u7 Z1135 7),Z2376,Z3337,Z4127⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1728,Z2687,Z3745⟩,⟨(R u30 Z668 30),(R u101 Z1934 101),Z2808,Z3897⟩,⟨(R u91 Z948 91),(R u107 Z2255 107),(R (R Z3102 u122 122) u123 123),Z4008⟩,⟨Z1186,Z2450,Z3437,Z4151⟩⟩,⟨⟨(R u71 Z322 71),Z1759,(R u101 Z2732 101),Z3778⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z2853,(R Z3941 u76 76)⟩,⟨Z1018,(R u101 Z2316 101),Z3158,Z4091⟩,⟨(R u96 Z1223 96),(R u57 Z2499 57),Z3547,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),(R Z2589 u122 122),Z3645⟩,⟨(R Z410 u11 11),Z1867,Z2772,Z3829⟩,⟨Z868,(R u57 Z2074 57),(R u57 Z2919 57),Z3970⟩,⟨Z1103,Z2362,Z3317,Z4112⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),Z2674,Z3691⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),(R u101 Z1898 101),Z2796,Z3874⟩,⟨Z906,(R Z2164 u122 122),(R u57 Z3001 57),Z3992⟩,⟨(R u7 Z1146 7),Z2385,Z3375,Z4131⟩⟩,⟨⟨Z284,Z1735,Z2691,Z3756⟩,⟨Z682,(R u101 Z1939 101),Z2817,Z3912⟩,⟨(R u91 Z958 91),Z2263,(R u57 Z3111 57),Z4013⟩,⟨Z1201,(R (R Z2460 u44 44) u64 64),Z3496,Z4155⟩⟩,⟨⟨(R u7 Z339 7),Z1765,(R u101 Z2742 101),Z3784⟩,⟨Z773,Z2029,Z2859,(R Z3949 u76 76)⟩,⟨Z1023,Z2329,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4095⟩,⟨Z1227,(R u121 Z2519 121),Z3568,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 (R u26 Z1518 26) 30),(R Z2593 u122 122),Z3654⟩,⟨Z447,(R u37 Z1874 37),Z2780,Z3835⟩,⟨Z877,(R u121 Z2096 121),(R u57 Z2923 57),Z3975⟩,⟨Z1112,Z2368,Z3322,Z4119⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),Z2678,Z3707⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 Z1906 37),Z2800,Z3878⟩,⟨Z917,(R Z2169 u122 122),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3996⟩,⟨(R u71 Z1161 71),(R u107 Z2409 107),Z3386,Z4136⟩⟩,⟨⟨Z291,Z1751,Z2696,Z3761⟩,⟨(R Z699 u94 94),Z1958,Z2833,Z3927⟩,⟨Z973,(R u37 Z2278 37),(R u121 Z3136 121),Z4079⟩,⟨(R u96 Z1210 96),(R Z2484 u128 128),Z3506,Z4159⟩⟩,⟨⟨(R u7 Z343 7),(R Z1814 u67 67),Z2754,Z3801⟩,⟨(R u96 Z804 96),Z2048,(R (R Z2880 u52 52) u64 64),(R Z3954 u76 76)⟩,⟨Z1053,Z2340,Z3211,Z4099⟩,⟨(R u30 (R u26 Z1293 26) 30),(R u121 Z2532 121),Z3603,(R u30 (R u26 Z1293 26) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u91 (R Z1389 u89 89) 91) u95 95) u123 123),(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨(R u71 Z365 71),(R (R Z1842 u44 44) u52 52),Z2765,Z3820⟩,⟨(R u65 Z843 65),Z2055,Z2888,(R Z3959 u76 76)⟩,⟨(R u93 Z1067 93),Z2346,(R Z3235 u64 64),Z4104⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1649 96),(R Z2618 u52 52),Z3663⟩,⟨Z455,(R u37 (R Z1888 u5 5) 37),Z2788,Z3861⟩,⟨(R u26 Z884 26),Z2135,(R u57 Z2928 57),Z3980⟩,⟨(R Z1127 u94 94),Z2373,Z3331,Z4124⟩⟩,⟨⟨Z180,Z1723,Z2684,Z3715⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u37 Z1913 37),Z2805,Z3883⟩,⟨(R Z943 u27 27),(R u107 Z2251 107),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4005⟩,⟨(R Z1177 u95 95),Z2435,Z3433,Z4148⟩⟩,⟨⟨(R u7 Z311 7),Z1756,(R u37 Z2706 37),Z3774⟩,⟨(R u7 Z713 7),(R u101 (R u71 Z1988 71) 101),Z2843,Z3937⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 Z2310 101),(R u121 (R u93 Z3144 93) 121),Z4085⟩,⟨Z1220,(R u57 Z2490 57),Z3521,Z4164⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u96 Z1438 96),Z2568,Z3639⟩,⟨(R u71 Z370 71),Z1864,Z2769,Z3826⟩,⟨(R Z859 u89 89),Z2061,(R Z2909 u128 128),Z3967⟩,⟨(R u30 Z1091 30),Z2358,(R (R (R Z3260 u95 95) u123 123) u128 128),Z4109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R Z2644 u123 123),Z3670⟩,⟨Z484,(R u101 Z1892 101),Z2793,Z3866⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),(R u121 Z2942 121),Z3988⟩,⟨(R u7 Z1137 7),Z2379,Z3339,Z4128⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1729,Z2688,Z3746⟩,⟨(R u30 Z671 30),(R u101 Z1936 101),Z2811,Z3899⟩,⟨(R u91 Z952 91),(R u107 Z2257 107),Z3105,Z4010⟩,⟨Z1189,(R (R Z2456 u44 44) u64 64),Z3439,Z4152⟩⟩,⟨⟨(R u71 Z332 71),Z1760,(R u101 Z2734 101),Z3780⟩,⟨Z762,Z2011,Z2855,(R Z3946 u76 76)⟩,⟨Z1020,(R u101 Z2317 101),(R u30 Z3178 30),Z4092⟩,⟨Z1224,(R u57 Z2503 57),Z3550,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),Z2590,Z3651⟩,⟨Z440,Z1868,Z2776,Z3830⟩,⟨(R u26 Z873 26),(R u57 Z2083 57),(R u57 Z2920 57),Z3971⟩,⟨Z1106,Z2365,Z3318,Z4113⟩⟩,⟨⟨Z153,(R u37 (R u1 Z1672 1) 37),Z2675,Z3696⟩,⟨Z557,(R u101 Z1899 101),Z2797,Z3875⟩,⟨Z909,(R Z2166 u122 122),(R u57 Z3010 57),Z3993⟩,⟨(R u7 Z1148 7),Z2386,Z3382,Z4133⟩⟩,⟨⟨Z285,Z1737,Z2692,Z3758⟩,⟨Z683,(R u101 Z1940 101),Z2824,Z3915⟩,⟨(R u91 Z961 91),Z2266,(R u57 Z3116 57),Z4014⟩,⟨(R Z1203 u32 32),(R (R Z2461 u44 44) u64 64),Z3500,Z4156⟩⟩,⟨⟨(R u7 Z340 7),(R Z1787 u43 43),(R u101 Z2745 101),Z3786⟩,⟨Z776,Z2031,Z2862,(R Z3950 u76 76)⟩,⟨(R (R Z1044 u5 5) u29 29),Z2330,(R (R (R Z3207 u94 94) u122 122) u128 128),Z4096⟩,⟨(R u96 Z1228 96),(R u121 Z2523 121),Z3569,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u30 (R u26 Z1519 26) 30),Z2594,Z3656⟩,⟨(R u26 Z450 26),(R u37 Z1876 37),Z2781,Z3854⟩,⟨(R u26 Z878 26),(R u121 (R u107 Z2102 107) 121),(R u57 Z2924 57),Z3976⟩,⟨Z1115,Z2369,Z3324,Z4120⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),Z2679,Z3708⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 Z1907 37),Z2801,Z3879⟩,⟨Z918,(R u107 (R u75 Z2205 75) 107),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3997⟩,⟨(R u71 Z1165 71),Z2411,Z3388,Z4137⟩⟩,⟨⟨Z292,Z1752,Z2698,Z3762⟩,⟨(R Z701 u94 94),(R u37 (R u7 Z1962 7) 37),Z2834,Z3929⟩,⟨Z976,(R u37 Z2287 37),(R u121 Z3137 121),Z4080⟩,⟨Z1212,(R Z2485 u128 128),Z3509,Z4160⟩⟩,⟨⟨(R u7 Z344 7),Z1818,Z2755,Z3810⟩,⟨Z811,Z2049,(R (R Z2881 u52 52) u64 64),(R Z3955 u76 76)⟩,⟨(R u93 Z1054 93),Z2341,Z3225,Z4100⟩,⟨(R u30 (R u26 Z1294 26) 30),Z2537,Z3604,(R u30 (R u26 Z1294 26) 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2429745 ok2429745)
