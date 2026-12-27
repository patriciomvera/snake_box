import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2304816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139654889193596) (lf 155653) (lf 155653)) (lf 7449468967) (lf 8255135771) (lf 572024230804963390)) (node (lf 10805715081) (lf 12416639145) (lf 3579091739248066953248) (lf 3342685)) (node (lf 50579481247756) (lf 35738289045536) (lf 7315742763) (lf 94568469331996)) (node (lf 12013887651) (lf 15906513101) (lf 549504032302579762) (lf 123157785346106))) (node (node (lf 73735) (lf 3288703017) (lf 53332555767837) (lf 3326211)) (node (lf 14228357272) (lf 12953542813) (lf 6913024035) (lf 10470088732)) (node (lf 14966595743) (lf 1613893) (lf 7315693645) (lf 100066832859176)) (node (lf 56628540203047) (lf 15101206733) (lf 8523800679) (lf 14227767363))) (node (node (lf 756688309946753158) (lf 450611) (lf 123709890928845) (lf 3277079)) (node (lf 118208171548823) (lf 35738356244511) (lf 9003074085041039229124) (lf 14227767303)) (node (lf 53328528777233) (lf 14027382981) (lf 1957999) (lf 105564659515436)) (node (lf 57177826205734) (lf 1744981) (lf 8389615707) (lf 14362001487))) (node (node (lf 1695889) (lf 531458844581576726) (lf 69825364451415) (lf 3227973)) (node (lf 12416458905) (lf 106115691405495) (lf 1071983720075411622) (lf 94568200896536)) (node (lf 123708011454621) (lf 1925315) (lf 7315529777) (lf 12214460470)) (node (lf 837765199746654370) (lf 122609976631495) (lf 16846119099) (lf 138552693194836)))) (node (node (node (lf 548899) (lf 12819226795) (lf 14967070875) (lf 140204511707358)) (node (lf 369322658980085779) (lf 12953526425) (lf 436899747296051232) (lf 3342687)) (node (lf 1810589) (lf 35738289045536) (lf 4501501009324950700074) (lf 10469531676)) (node (lf 15369347235) (lf 663631) (lf 2007219) (lf 139650460008506))) (node (node (lf 1122439) (lf 4362477609) (lf 68725718556749) (lf 3227913)) (node (lf 30238650343447) (lf 16980074653) (lf 15772475619) (lf 11543830572)) (node (lf 14966579351) (lf 55531042021381) (lf 7315497005) (lf 13087604776)) (node (lf 127004935774371) (lf 6107603027) (lf 7986798647) (lf 15033172035))) (node (node (lf 42333143932933) (lf 3959873587) (lf 123709890863261) (lf 3326235)) (node (lf 118209782210711) (lf 69823350956087) (lf 4353927054535982596134) (lf 15033171975)) (node (lf 53330676293657) (lf 127557309087940) (lf 7449927727) (lf 13892943916)) (node (lf 101716168335497) (lf 50583441154130) (lf 8523833403) (lf 15301640271))) (node (node (lf 1695903) (lf 105015777091735) (lf 140202833862875) (lf 3342663)) (node (lf 50029725442067) (lf 140200686117047) (lf 7047274537) (lf 10201096216)) (node (lf 123708011454609) (lf 5436448837) (lf 60480387940400) (lf 123157516910646)) (node (lf 59376849494058) (lf 122060220711062) (lf 8389607532) (lf 126458199326806)))) (node (node (node (lf 1335443) (lf 16040583343) (lf 53332555817045) (lf 1148555359906676926)) (node (lf 14161240211) (lf 34638576050203) (lf 123709958095008) (lf 3342703)) (node (lf 4228128799) (lf 565315) (lf 1941613) (lf 116558702215196)) (node (lf 15302230184) (lf 1712335) (lf 1728691) (lf 13893107776))) (node (node (lf 1122313) (lf 106114751783081) (lf 105180088500219139439820828) (lf 3326221)) (node (lf 47830836371475) (lf 16979959965) (lf 59930162520133) (lf 12483354682)) (node (lf 35736342749213) (lf 15369674949) (lf 68726792233005) (lf 117659019165736)) (node (lf 127005875298467) (lf 6107586579) (lf 16376463544) (lf 15435874371))) (node (node (lf 9887797121270329483268) (lf 12282388643) (lf 139103053717661) (lf 3309863)) (node (lf 18143619768329) (lf 34638576148511) (lf 4353927053985891008550) (lf 15435874311)) (node (lf 123705863954589) (lf 127557309071496) (lf 140203773485231) (lf 125355869110316)) (node (lf 32438747504683) (lf 14832804051) (lf 17114833147) (lf 16912449615))) (node (node (lf 1140957193) (lf 855785096552530070) (lf 8265145767599913156766) (lf 3260747)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 1908967) (lf 116558433779736)) (node (lf 6644129827) (lf 7315497029) (lf 974947) (lf 139650191573046)) (node (lf 3288719403) (lf 53332287348761) (lf 16980599021) (lf 126458870415456)))) (node (node (node (lf 872488965) (lf 3288719401) (lf 51133398294557) (lf 3227907)) (node (lf 14295474329) (lf 549471593488007194) (lf 1859683) (lf 3277179)) (node (lf 6375596055) (lf 1614019) (lf 68726792478821) (lf 126454307012636)) (node (lf 30239724216359) (lf 1712209) (lf 2007253) (lf 125357211287616))) (node (node (lf 9740061023700435124228) (lf 106114751733905) (lf 123709890977949) (lf 3260687)) (node (lf 84023517546408279781031942) (lf 138551351410844) (lf 59380406698052) (lf 1105987)) (node (lf 53330676293663) (lf 12027664488512300269574) (lf 139104127590605) (lf 138549740404776)) (node (lf 1384489) (lf 14698602707) (lf 16376463544) (lf 17046683715))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 53332690034775) (lf 3326271)) (node (lf 48380189523976) (lf 69823216672815) (lf 1071984270166999238) (lf 17046683655)) (node (lf 88521223381137) (lf 1794253) (lf 7449976937) (lf 102266795671606)) (node (lf 58827831861283) (lf 4353854988144777773126) (lf 17114816747) (lf 117661971955796))) (node (node (lf 3288473609) (lf 106115288719529) (lf 53332690051105) (lf 3244369)) (node (lf 18143888236557) (lf 7084410014100092207262) (lf 15638241449) (lf 126454038577176)) (node (lf 1466531) (lf 7315496973) (lf 1007699) (lf 12482895930)) (node (lf 3154468903) (lf 6241869907) (lf 2089087) (lf 138553766936676))))) (node (node (node (node (lf 286725) (lf 7449600047) (lf 4501428942933745877018) (lf 572024230268092478)) (node (lf 14027071633) (lf 12416639129) (lf 436900847076180000) (lf 3211615)) (node (lf 50579682598924) (lf 4362584112) (lf 7449960547) (lf 100066027552796)) (node (lf 15235113123) (lf 14832738501) (lf 2056437) (lf 125356808634426))) (node (node (lf 188423) (lf 35737416605713) (lf 68725987057741) (lf 3350935)) (node (lf 1237015) (lf 16980123835) (lf 15504023779) (lf 11274616839)) (node (lf 10671579287) (lf 55531042086981) (lf 7315693613) (lf 102265856147496)) (node (lf 88859811084653856798556166) (lf 15101206673) (lf 8523800663) (lf 14228676692))) (node (node (lf 1155085) (lf 483379) (lf 139103322218709) (lf 3195163)) (node (lf 118209782161559) (lf 69823350956091) (lf 1892455) (lf 14228185172)) (node (lf 53330676293661) (lf 15637995717) (lf 7449960551) (lf 11543273516)) (node (lf 57177356419080) (lf 48933972369477) (lf 8389615675) (lf 14362992726))) (node (node (lf 1302663) (lf 531454995955236886) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 828750302635278472) (lf 140200686117051) (lf 1908841) (lf 100065759117336)) (node (lf 106113677861009) (lf 1925339) (lf 60480388137040) (lf 13893025846)) (node (lf 1053937981860438178) (lf 122060220809414) (lf 2072701) (lf 139652204838996)))) (node (node (node (lf 9518817198302440767492) (lf 16040452267) (lf 14698569883) (lf 140204511707326)) (node (lf 1237139) (lf 12416524441) (lf 123710025212113) (lf 3211631)) (node (lf 1302559) (lf 4362469408) (lf 16040960235) (lf 13087506460)) (node (lf 15369347241) (lf 647239) (lf 2056403) (lf 12885450816))) (node (node (lf 1237127) (lf 3288670225) (lf 51132995575837) (lf 3178765)) (node (lf 47830836387863) (lf 12953428125) (lf 15504007331) (lf 12214255623)) (node (lf 14966841503) (lf 11953868503918561476612) (lf 68726792429645) (lf 11274936360)) (node (lf 100617059377319) (lf 5704933395) (lf 7986667575) (lf 15033983072))) (node (node (lf 42334217674757) (lf 3691405331) (lf 139103322218653) (lf 3178785)) (node (lf 6715326495144419672198) (lf 69823350956079) (lf 4058752127208773959718) (lf 15033491552)) (node (lf 53330676293649) (lf 114362498449544) (lf 8523735087) (lf 116559775957036)) (node (lf 15637881001) (lf 48384216547396) (lf 8255266875) (lf 15302516836))) (node (node (lf 1695919) (lf 101717107859607) (lf 140202833862871) (lf 3162443)) (node (lf 50031738724379) (lf 140200686117039) (lf 7047258153) (lf 13087473688)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 60480119504944) (lf 125356540198966)) (node (lf 59376849494028) (lf 999917328870719638) (lf 8389607516) (lf 138552827412566)))) (node (node (node (lf 1597587) (lf 1450033) (lf 68725987057755) (lf 3162371)) (node (lf 10537345171) (lf 279255615845777434) (lf 1013431976714698912) (lf 3252619)) (node (lf 2080595991) (lf 581699) (lf 7315742821) (lf 117658213859356)) (node (lf 1368103) (lf 1695943) (lf 1126034062429536434) (lf 116561118134336))) (node (node (lf 22541666164741) (lf 106114751766697) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 47832446984211) (lf 105565599924380) (lf 486445941139456068) (lf 12885426183)) (node (lf 53328528793629) (lf 125908377247941) (lf 139104127639781) (lf 123156577386536)) (node (lf 127005875364007) (lf 14430150867) (lf 1999032) (lf 15436636262))) (node (node (lf 112711552868493) (lf 12282388627) (lf 139103053652125) (lf 3195179)) (node (lf 48930482233353) (lf 69823216705591) (lf 131407277777063) (lf 15436144742)) (node (lf 106113677910169) (lf 876621) (lf 140203773452463) (lf 126455380754476)) (node (lf 32438613270563) (lf 14295916741) (lf 16980599019) (lf 16913129596))) (node (node (lf 2214731789) (lf 828762948696850582) (lf 9371954918371161129118) (lf 3293515)) (node (lf 837756402579759250) (lf 140200551866527) (lf 15638257833) (lf 117657945423896)) (node (lf 441380254091886627) (lf 5167947789) (lf 974931) (lf 105565599039546)) (node (lf 3288719399) (lf 53332287332377) (lf 16980549869) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 4362477615) (lf 68725718605853) (lf 3252619)) (node (lf 10470228114) (lf 12819325099) (lf 6913040483) (lf 10200743943)) (node (lf 6375858207) (lf 1630403) (lf 59930565189677) (lf 138548935098396)) (node (lf 56628003282983) (lf 6510223437) (lf 16980549861) (lf 126456722931776))) (node (node (lf 10268844169) (lf 797232803100295312) (lf 139103053766869) (lf 3293455)) (node (lf 100615582834835) (lf 1564735) (lf 59380608049220) (lf 1597575)) (node (lf 35736342732825) (lf 12027736546106338197510) (lf 139104127590573) (lf 139649252048936)) (node (lf 57727649128487) (lf 14430134419) (lf 2056315) (lf 17047249022))) (node (node (lf 1187975) (lf 34638307581975) (lf 69825498701915) (lf 3350935)) (node (lf 396334361072549896) (lf 69823216672799) (lf 1071984270166999206) (lf 17046757502)) (node (lf 106113677893785) (lf 1925325) (lf 7449976913) (lf 105565330604086)) (node (lf 10994520702001000833058) (lf 4353854988144777773078) (lf 17114816731) (lf 123159530176596))) (node (node (lf 5435957257) (lf 106115288719513) (lf 53332555735073) (lf 3342673)) (node (lf 51129505521677) (lf 9371810785588751483038) (lf 1908905) (lf 138548666662936)) (node (lf 1859747) (lf 3984911095072614285324) (lf 1007667) (lf 13893058618)) (node (lf 4228243499) (lf 6241869851) (lf 69826438225983) (lf 139653278580836))))) (node (node (node (node (lf 286727) (lf 16040468655) (lf 14967087323) (lf 572022031244836926)) (node (lf 14027202705) (lf 106115288604825) (lf 436900847076114464) (lf 3277151)) (node (lf 1286299) (lf 4362584096) (lf 7449960491) (lf 102265050841116)) (node (lf 11611218083) (lf 15906480325) (lf 2007267) (lf 126456320278586))) (node (node (lf 319495) (lf 4362477613) (lf 53332555702301) (lf 3178761)) (node (lf 30238247673875) (lf 12550774941) (lf 15772459235) (lf 11275395112)) (node (lf 14966579355) (lf 46734412128261) (lf 8389501005) (lf 105564391079976)) (node (lf 88859811120685952352403462) (lf 1728595) (lf 8523800631) (lf 14362001475))) (node (node (lf 24740957921293) (lf 417827) (lf 123709890928797) (lf 3244315)) (node (lf 100615985488019) (lf 35738356211759) (lf 65428391780391) (lf 14362001415)) (node (lf 35736342700049) (lf 15638077639) (lf 8523735147) (lf 13087637548)) (node (lf 468400752277372936) (lf 51133264076869) (lf 8523833451) (lf 15033172047))) (node (node (lf 1433735) (lf 531458844581478422) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 32437673631771) (lf 106115691372719) (lf 7047274597) (lf 102264782405656)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 60480388137008) (lf 116560447045686)) (node (lf 1417261) (lf 122060220809366) (lf 68727732019293) (lf 123159664394326)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 9224371956933029675162) (lf 140204511576254)) (node (lf 1269907) (lf 864792845495894168) (lf 123709958095056) (lf 3285391)) (node (lf 2214846491) (lf 12953526433) (lf 16040943787) (lf 10469629980)) (node (lf 15302197410) (lf 778319) (lf 2056371) (lf 13087801408))) (node (node (lf 1368199) (lf 4362477585) (lf 68725718556701) (lf 3195149)) (node (lf 47832447000599) (lf 16980123821) (lf 1876069) (lf 12214919222)) (node (lf 1318945) (lf 11953940561512599404548) (lf 68726792429613) (lf 13892911144)) (node (lf 127005338443943) (lf 6107619411) (lf 16443580601) (lf 15301640259))) (node (node (lf 42334217805837) (lf 3959840803) (lf 139103053717709) (lf 3277089)) (node (lf 7895918115861830975622) (lf 69823350956063) (lf 4353900032388126785574) (lf 15301640199)) (node (lf 87046200935750735069642768) (lf 127556637982856) (lf 110621361574202983892762670) (lf 117659287601196)) (node (lf 8560118009301034123400) (lf 50583239802948) (lf 8255135803) (lf 15435874383))) (node (node (lf 927837191354318982) (lf 7010591510958326464662) (lf 123710025162911) (lf 3195211)) (node (lf 50031738740763) (lf 140200686117023) (lf 15638257893) (lf 10201194520)) (node (lf 1335331) (lf 7315529805) (lf 59380607877168) (lf 126456051843126)) (node (lf 1941677) (lf 53332287348821) (lf 68727664902236) (lf 139652339056726)))) (node (node (node (lf 1597603) (lf 35737416622125) (lf 53332555816989) (lf 3187075)) (node (lf 14295441555) (lf 549473243359494186) (lf 123709957996704) (lf 3187075)) (node (lf 4228112411) (lf 680003) (lf 8389501035) (lf 123155772080156)) (node (lf 30239321546787) (lf 1827023) (lf 2072821) (lf 117660629778496))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 123709890978005) (lf 3211535)) (node (lf 47832447049751) (lf 138551351525548) (lf 59380608049250) (lf 12886007872)) (node (lf 35736342749209) (lf 1026937276964839618) (lf 130307900350637) (lf 125355600674856)) (node (lf 6715398561535624495238) (lf 14698586323) (lf 16376463544) (lf 16912449603))) (node (node (lf 112711552966797) (lf 12550824099) (lf 9298154428528259072156) (lf 3309867)) (node (lf 17593863946248) (lf 69823216705583) (lf 128108608413863) (lf 16912449543)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 138550008840236)) (node (lf 58826892337187) (lf 1098999269653364932) (lf 16980599003) (lf 17046683727))) (node (node (lf 5435957261) (lf 855785096552431766) (lf 9371950412022486253726) (lf 3342667)) (node (lf 981871590655615122) (lf 140200551833775) (lf 15638257833) (lf 123155503644696)) (node (lf 1368227) (lf 7315628109) (lf 974899) (lf 12482797626)) (node (lf 4228259887) (lf 1794139) (lf 16980484317) (lf 139653010145376)))) (node (node (node (lf 4630618117) (lf 35737416605737) (lf 53332555767885) (lf 3285391)) (node (lf 14228324498) (lf 9224227823600260169882) (lf 7181475939) (lf 10201653272)) (node (lf 3468267126628559306774) (lf 1728707) (lf 68726792478765) (lf 139648446742556)) (node (lf 56628540153895) (lf 6510223377) (lf 16980549845) (lf 138551351017536))) (node (node (lf 11342585993) (lf 864788446912544912) (lf 121510733455517) (lf 3326223)) (node (lf 118207768879251) (lf 35738356244535) (lf 130307766132963) (lf 1105999)) (node (lf 53328528777241) (lf 15503909063) (lf 139104127393965) (lf 100067101294636)) (node (lf 57727112241161) (lf 14698569875) (lf 8523849851) (lf 14227767375))) (node (node (lf 1302673) (lf 279253416822489110) (lf 69825498701911) (lf 3178821)) (node (lf 48380659310600) (lf 96114251527134608856825886) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 123705863938201) (lf 1794255) (lf 7449976881) (lf 12214362166)) (node (lf 10994736874783114616866) (lf 4353827965996922093590) (lf 17114816699) (lf 125358553464916))) (node (node (lf 3288604689) (lf 12953526455) (lf 53332287299617) (lf 3195229)) (node (lf 17594132414476) (lf 1581121) (lf 1925227) (lf 139648178307096)) (node (lf 11476983971) (lf 14027432133) (lf 811091) (lf 116560715481146)) (node (lf 7449468971) (lf 8255168603) (lf 572024230805094494) (lf 138553901154406))))) (node (node (node (node (lf 286739) (lf 11745452199) (lf 14967070931) (lf 4686022498755334094910)) (node (lf 1812127763) (lf 12953526441) (lf 436900846807679008) (lf 3318163)) (node (lf 1319069) (lf 35738289045536) (lf 7181459499) (lf 105563585773596)) (node (lf 15369314467) (lf 8707854109071898083468) (lf 2007251) (lf 138550948364346))) (node (node (lf 581639) (lf 35737416572945) (lf 68725987057693) (lf 3211529)) (node (lf 47830433718291) (lf 16980074669) (lf 15369789603) (lf 11543085063)) (node (lf 12819095703) (lf 55530505150469) (lf 8389500973) (lf 11274838056)) (node (lf 100616656707747) (lf 5839167571) (lf 7986798679) (lf 14362894422))) (node (node (lf 24740957888517) (lf 417811) (lf 139103322218701) (lf 3277083)) (node (lf 118209782145171) (lf 35738356211743) (lf 4353927054535982596166) (lf 14362402902)) (node (lf 53328528744465) (lf 15637995657) (lf 8523735143) (lf 11543371820)) (node (lf 57177826205704) (lf 414379549934633028) (lf 8523833435) (lf 15034081376))) (node (node (lf 1433759) (lf 105015777091751) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 32437539397651) (lf 106115691372703) (lf 57731273498665) (lf 105563317338136)) (node (lf 123708011454617) (lf 1679437) (lf 495455339618631728) (lf 117659958689846)) (node (lf 26391299309580) (lf 118211594469526) (lf 68727664902236) (lf 125358687682646)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 1810525) (lf 140203706269886)) (node (lf 10403111059) (lf 1531963) (lf 1013431976714698912) (lf 3309935)) (node (lf 2214846487) (lf 869299194036617376) (lf 9224444023324234498218) (lf 13892812828)) (node (lf 15302230178) (lf 909391) (lf 1859795) (lf 12885549120))) (node (node (lf 1630343) (lf 106114751783085) (lf 68725718491165) (lf 3244301)) (node (lf 30238650327059) (lf 16980123805) (lf 57731139264581) (lf 12482723847)) (node (lf 18144022470681) (lf 14295867589) (lf 59930162339885) (lf 116559507521576)) (node (lf 127005875314855) (lf 5839151123) (lf 1999080) (lf 15302418532))) (node (node (lf 9887797112474236461060) (lf 12550856883) (lf 121510330736797) (lf 3227943)) (node (lf 1253401) (lf 34638576148527) (lf 4353927054535982366758) (lf 15301927012)) (node (lf 87046201075363972919820304) (lf 127557309087880) (lf 140203773485287) (lf 123156845821996)) (node (lf 1400875) (lf 50583441154116) (lf 114248139091603012690067514) (lf 15436734566))) (node (node (lf 1187857) (lf 855785096552530086) (lf 140202833862815) (lf 3244363)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 15638257893) (lf 13892780056)) (node (lf 2886000675) (lf 6241755205) (lf 1007735) (lf 138550679928886)) (node (lf 1433647) (lf 48934106603545) (lf 8389492828) (lf 125359358771296)))) (node (node (node (lf 106663500726406) (lf 35737416622121) (lf 68725718605909) (lf 3195139)) (node (lf 14295474323) (lf 549473243359494170) (lf 123709823778976) (lf 3219847)) (node (lf 4228112407) (lf 811075) (lf 7315742765) (lf 125354795368476)) (node (lf 56627600613411) (lf 1958095) (lf 2007269) (lf 123158187999296))) (node (node (lf 9739988966106397196292) (lf 106114751766673) (lf 139103322218715) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 138550948757660) (lf 57181383442500) (lf 1597447)) (node (lf 53328528793625) (lf 1630279) (lf 139104127639725) (lf 126455112319016)) (node (lf 8486285992611741450374) (lf 14295916691) (lf 1900728) (lf 16913031292))) (node (node (lf 385041) (lf 12550824083) (lf 1826911) (lf 3277119)) (node (lf 48380659310614) (lf 69823216705567) (lf 131407143526567) (lf 16912539772)) (node (lf 123708011454623) (lf 1695949) (lf 1144045712696787118) (lf 139649520484396)) (node (lf 58827831877675) (lf 1761367) (lf 16980598971) (lf 17047347326))) (node (node (lf 2214731785) (lf 855784546461073558) (lf 1843297) (lf 3178833)) (node (lf 1286173) (lf 140200551833759) (lf 1908965) (lf 125354526933016)) (node (lf 1400995) (lf 6241755149) (lf 1007715) (lf 13087752250)) (node (lf 7449485359) (lf 6376104027) (lf 1139548161054703836) (lf 126459138850916)))) (node (node (node (lf 1105927) (lf 26941055115281) (lf 68725987057749) (lf 3293443)) (node (lf 14228357266) (lf 12953542829) (lf 6778806307) (lf 10469212167)) (node (lf 12819112095) (lf 1859779) (lf 8389501029) (lf 94569274638376)) (node (lf 56628540137507) (lf 12396644407632502292496) (lf 16443547861) (lf 139650862661696))) (node (node (lf 11342651529) (lf 1466419) (lf 139103053766813) (lf 3227927)) (node (lf 100615985504407) (lf 35738356244527) (lf 128108474425541) (lf 1695879)) (node (lf 35736342732817) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 102266124582956)) (node (lf 26391030841352) (lf 8043744303020015894674) (lf 8389615723) (lf 14228774996))) (node (node (lf 1433745) (lf 531458844581576742) (lf 69825498701855) (lf 3195205)) (node (lf 101715094462601) (lf 96114251522628260181950494) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 123705863938193) (lf 1925327) (lf 7449747505) (lf 13087719478)) (node (lf 10994736881380318601250) (lf 4353854987594686316566) (lf 16846250171) (lf 126458065109076))) (node (node (lf 5436088337) (lf 101717107875993) (lf 436900847076180048) (lf 3277149)) (node (lf 50579682598938) (lf 35738356162593) (lf 7449976939) (lf 92369446043676)) (node (lf 15235080355) (lf 14832771277) (lf 679987) (lf 117660227125306)) (node (lf 4228243495) (lf 6376087579) (lf 572024230805094462) (lf 139653412798566))))))
set_option maxRecDepth 524288 in
private def p2304816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ce006809e92e3064c12f468d9182197232bc21904560b7616e865700b118e63468638866b0c6419a496f881e25324b6c33d07c525ae1cb839309bd25a646185ea912709c413780bf1125259e173826e92cb0aec2a085fe92c710141f14383807e038a1bfc38306fe0d22173c2e705ca01b24b0c397072a1d8c39687cf0c1e0aec41342398a5a23a2118c2390461257e17a82f700d925761d383c892b7030c07149598a4e17ba22ac35b08a9255e19b8955874e0f724a9c1ad0aa6136a4a8c4a309b1253e2b983c8929b16f42f5480b8d6201b23bbc5dd0eee202a4a5c56f0bd525261908350928f028c22b83e4928b14340f148c98b0a23224a1c5bd0c01184e34a8613001519863498660928300fc0e6493f866e0f72314c6930c5124f627d803f06a124ee255859287730f9c1f483b908e524e63ff85a90ee124de21385ea8ceb19d41aa4935874e2482499c4eb038d24c61f980dc925f165c47d492d851a16da495c28710dd24a61208262924f090c15e891e924b10ec206486d84e609c4106886c924713ec01f834c9243107c1e448418152029440d423789f208da0d3c1a71081247e05685ab04c108de28f87fa845f08dc117806c903304f424446358a3e17a2197c63500b10bb62e880430fc61eec3eb82ed065e17443dd87d700861f8c2c185d31032162c1ea491d8936131a48dc28910412466145882086fb162c2c1849706fa0f5248bc4f10b5d24560d7826e922704f42108489079215842be84b49223064c19b84dc921b15c425b466f8cde0d52485c13b0609240621083c891f3030c1f348f589f616e22f8c47901ad120627184f1090212d2021c5f1008523b60c981c091070a04138481787e6052406b448189361ffa021c5d10b0623f43fd80430e3a0ac43ab85af09c613c43ff830d8936148c25a416b843a0c2a029c4b70afa0f2a021c5d10ba6175c3c487bb0fae0bb4021879f11fa1fec07b830d0fea205c159879f061a1fd42c185af09c603dc3cf83a109e213ec47a87ff0e76126c11484b711060c843b8838711f2014c0b5430d8b06050c2d784fb1201010e2e885830f761f5c176858b055e1c7448586fd0086103c22387f507e604f41e480d70ae615f41d380a30fda16cc2d7887f07ce0a1c13e84e30ffe0cdc39d88ed0ee1010e2e887bb0fae0bb4157871d12161bf42c5890d061a227c3fa842107e604f41e783c90206035c19083a70086028c1c387ed07320f9422b8480921f148c46f490d8b0616ca485c58312130a242d94907844a0c2a482c0c304e1240e15d826e92031cec47fc229061523f62c188fb89ee16ba47cc58311ef0a0c2d948f5825a050c24b87f491e70abc3cf48f1834e09ba338c67f0c3b0d5430e867091df0664167825e91db067426648eb8146035a474c5ed11cf15dc25a482b82aa20aa472c0c304e5238e251833d09de137245dc4f111752386293880c91bf138c25d48dd8046009413148db896a23662bb85e891af139c46ac19d038119ae1cd839d06aa013c33586950c55234e03f81c103fe185602c86330c2a19dc1cf48d180b20b7c32bc6390d1a195a467c0c107c9233612082609197103c2f548c9835e1372463c33d07d123162f388c38af20f22460c6150cd60d5245fc4f5067d22f62de85e891770cf443f858f09b922e6092840908e518161d383da8c0718142b78602916f172414a48b58aea15ec30048b38b4a0b4c13048b1874a0f92457c331098119b63368354915b092415e8296915711ac30648a98bae177440048a788ba1802452c2f104e1228e00c80fc9143079c0f5850103bd0c1e15d8306913f0e8424b42ed8ba617541b242eb85d60bb4036489d89f6226e14385b691330b841384897834e09ca44ac28b1119224e0d5806c9123107c447c51f0bdd223627d85b69117126c26648898b2a16ba443c4a3098105ae2468497024205aa1c2c385070617da442c5d10bed220e15e83009103177414e487f867a0f9a43ec5bd0a5a17a243dc17d053921e62e185ea90ef0f342bc85ea90eb0ba43054873802e21c618c831b069921be2ca85b890db047c036486b8b2e16e2434c39107260d3a433c49b096d08c6118806c90cb07340ba818e90c70d3c1a6837d066921861d383ca90bf165c42b485d885a17b242dc33d09b9190e34b864290b316642dc485789ee16d2329c6970ca51e8e3d1801690ab0e9c2c048538d861efc03648518eee1ac400b484f8f32059c3f7484d82ce038a425c7ef0ff61f9c23588498ba21822423c4ed0b5d21160518262908701641aa86350d2e19b2420c26f04e6049c066483f89da16c241ec2c9060520ee1d983e6907310840a18482906f04ec185483587660f92419c3b50b2520c61d983e2905f14442f4482d885a17aa415c16500d920a612088268c7b016401c86330d2a1892311c66902d30164311863c82af055c0b4806c904f16a40ce825e904b05241824823850620862cc85b2903f040c07f8047103b039c072881b8016016430b86970c69186e00586198c36186240cc43b089a0d9240bc437088e0d9240ac05d00be0be2409c49b0969204600583550c321a4c337480f888617da22ac36308a920362e185e8901717642ed83649013057c0a8806c86c30d8400b41a1834215242644425873610942444807882a1164241480586620f52401c2250605) (q (ReplayFast.packedGroup 6 0xbb42fb82ad055e144433586c10f421ef43a587110f66088412481eb03d2011402381d3108223342b7881d052d19ae2ca82ed0bee0abc15682490cd6207a4cdc21f008a07aa335c2490f66247c288822103d607a40e9866b1336011402389bd052e15bc46680a5015226ba4dec0e501ce26be3d7899f935e16ba4cdc7150e3a263c389466b844207a40e981eb0cd601140238401827a0fcc20080d68cd70fcc124822103d2075c0f587b3104e1c34384899b0ae6253c1e58411083a007432f866b0d1615342b4499b8492247c38988270e3223343dd8728903f247c3ab874d0e02207c4c7874e903f209c3a9891f0e9a0fcc09e84f1133d186612485a50c32247c41388b30e521f643dd87de8c3317242d28249055a18041c68729032a22cc05480a50bfe237448f881f0a8a0abc45b829707fe186423186830d0a190c329863901de077410f8035008a071c2ac81ea8c3317242d2860104920a5c1ff838d116602a405288dd0bf2266c38080ef0c32191c0198639028e24c24cdc3f308ee04f44cd49bb8b2a262e12c898a93730eac1e44881802a004c34c481f8b4a066412f40f98dce165415686e10de203e415d82d30dfa010c2fb860b0a22150411081418aca04ce27185ae81f30ab437082490de21bb434d86e9104e1ecc37c82af0dba03e40a084210265050607f810301ca03ac022804d02d2207c33a81d30b960a5207cc2ad0dc2092441386f901f204ce37a8221110103e61248595055a1b843d986ed0d361ba40a081330c7205a432089b9008617dc288822103d207ac0eb80f9009a0a5c2e68674937309242d285c91166180414b845d01ce02da32bc657136a1e1a32bc9b50efa1b9432b873f043a0c2c0a483030f020aec16487890086183445584570dd61dfa32bc7790d5e0ac4382813b060a0c2c16482c70cad26de4d286e0936b0af44d9c229060526c61cd88428017002c32a81dc935f138c2888497135b0e642b646198e121862336c013002a19b24d5c33d09b226a62c783e2934f247c12f82610f761dfa4d2c21d0605268e16985a5049222cc4d0c8bf04bd214600a801310a11a4e00a80130d25267e19e80dd01ae00c4051834d10fe0c841d283ca9337037406b8033006a266c2108489079e0e2418888bf129e097a4cdc7a90f8a1fd445f87b69163028c22b88b093170a342d948bf833222fa492c91f0dd60aec22b860c8c3309242d285c9116e0a5c30081d307fe186245fc1951081100621083cf062212241c48023117e0b3c2004913833a098a469c4f10e3122fe2108489079e0e241888840880302941248621108207441498295080215e42e583c9085619d2440c595092e16bc423839909c61bdc291856c900b017411d47bb8146064c45d47b78b4a097a3d9c2490332074412f856f05291ebe3d487c50d92206a3d5c21b0a2a210a287c54f0952143a3d3c24f05e222023d1c59f1009091612282470c351e3624e85808ebf127c2c047458a3e1cd2394c24104bd1c2e08888d28dd716ac4c546c38b2a266a00bc6cb002d1afe36b870a8d6f1a7437546a98d5a1ada34cc6b50d311a8636187a28d2f1b1c34b46958da61a52349c6a10d251a1e36786868cfb1b6c33e46738d4a19ca336c6a90cd91aee2ea89248cb70e4c45f43658d7e0d9219fc01f0cb50c6e017831a86770e4c19f431387160c4a19cc38b06710c4e189833a86730c4c19c43658d760d9200ac01506c9004e0098364802f1eac00b470b8f6e005a375c6eb002d1ade3af80168d331e3400b46978f4e005a34ac7b3002d1a4e38580168d0f1ebc00b467d8f76005a339c729002d19b63a280168cb71adc00b431b8636005a18ec31d002d0c6618c8016863f0c7c00b46218cb6188232cc65b0cb1192632d86488c63196c31843558d0e0d5202cc68700b1002e343800a8c9f1a4c327463f8d2618fa333c6930ccd197e34b866c8c2f1a5c30b463b8d2e19f231bc6970cbd18b634b862c8c671a5431945cf8d32173a1aac67306a9016631d80588c6718cc02c461f8c6e0162005c61f00151886310800a91a70e24469489387e6244a32bc2290cad21c613f88929083008c420466b871219aa431c87110c5267627388128c7b008431e498b87de262a1bec44106f9266e14485b8834316a40d04925876a249245fc31b117d22ce12488b2909b0a2442641a5804a06920d1c02503450cb6188832c8a9b0e3c2a64467871a119a231c38d08c511961c6846486570c441954039804200e201bc021006d0cee013833a8673009c19c439f87120e7a05cc023017102de01180b693130bc44c448478b2e211a020c0290081033601580cc819700ac06541b7805a06da2aac3970aa906d601681b488e70e5423943bf863a0efa2abc3970aad11d61ca847488e30e54238433f86360cfa41fc597107d2516105894491730e5445c4999873215aa4cbc3a300d926562a3849b0991264e174830e932316f4416498f88d612424c6c33d09b1262e1d380ad07b518e631c80589313177430846178c2e002a4c3c5bd0bcd261621688788c8b03bc14c461981de002c30c8644930708440364981819209c24bfc02b005a09da4bec0c307d109b6405806d049e00ac016826c90171dec405497b8a82158a325c0590c661a54325494b881e252a4bcc54f0c1525de1ca8391092925d60ce8547099d) (ReplayFast.packedGroup 6 0x22c417e828d0215270e39689c291631c8c397897b0e42092436f872514021cec02182af0dfe2494398898f0e660fcc09e88b09403172416985a50e5e1b7c15786ff119a028c05687310c02115c1f28491074a2404399497b92f61c8a4ffc5210cdd25ee397897b0dbd27f6161860093870054009867292f70ec439285950e5a1cac352892f0b5e1cd427184f10e6e270c399849707320e8c4f0873b0086257c2fb860b0a2225ea4f0c2c30aad270e0a483f3061624c4182822d04360b0431e801b00a523f637f822505621c7a1d8c27d021716542d940f981f20ec43b787870df61f4436a87e102161e74114830b029204d40a2830305860afc0b4867b0d2223f44b3c92f0ff123f640087f309d624cc4fa81c101a2034c029832309220e7c22b846b0ad61fac2a684c50c09042e37d827d02162004174830f042623f427581c1032609bc281c5890b65042e13e810b04260c3c15d85570f661ff2085c27d02161fcc28188fd8ff2165c4e1450384fa1b5c3e984eb0382064c2d984970b120e8c4b3410b87e611dc12187d10f6a1b5442f87f9028e13ac085850300a607043f58321033623f43fe410b8fe60fcc2fc82430fa61f443da86d509d6140c4f8805313ea1fac191866f0cea27840b487fd021604dc19e80d701460ee24fdc4f10b69140e4f885c9074e168c4e6845d079216042fe82d705aa1074281884293f3193c0d249f78a8e16842fe49f58a2627ce24e84b493e30ea420883c893df0b5c300470b896a070424c819309b50ec607c859507621d94385879311260ab43a584e309ee1f7429184b5093613c43ef470b8e161bc24dbc2c312151c2e3608229136e1d2c49787dd09d6148c0f584bb0ada0c2c181837302921c2a4dbc2b1109720dc38847af845227621d8c0f90761075e0f581e9009e075c460862a876326dc42585950f5e0ec4110874113db270439e43b1936e212c3d789e91112138c1d887830e7e148c4f5c4b509e2126c3c243b189c616541d884f1138227aa4cfc99f0fd127ae39e876b061a1db21d8c3b10f3127a627b888893cf064c0518276912709f42d848818f2222023d7c5951112138c27b82b1055a1e443b987990e0e0ec444987970f5e14442fb85d30baa227c44047af89c612d424d84f10f350ec6121878f0f161acc2718595038224cc019803509e21e6c24d819b032e12d428885210a2617dc2dd82ed0a8e16842ab856b0bfa160416b839908ae0ec41d584930f5d267e1d3890091bf0b0c182484b8452222427184f70616052409a81450276212c35787830e0a0ac439f852303d6237c2b6830306e61c2a425c4e30452165418182bb05860afc02185f70a2215b42b283890a82212c4cf83ef074e0f2c1b4839f0cee18cc4f2c02300420362425c3d71096182c240499f933e1f924f1c3cb003a0dcc02740c981920f9a4f0c49b0a8e16844ee48b18842035c48088b10905277e4ec878093bb199c4edc339098d27660a4830a93af0b2c166861e93ab172416188a693a7022c06649d18292273e09d87148193032423983e292030fcc48049cd8b92229a2abc5c908010d8627684a30f660cf447184d9005a09ac0d981b110fe155c1dd83609397136426e820f0aad272619084b6938f0cf425188e3138b13641078175036926de37289b70dc5270e13e8856936f16544db86e7138309f42d949bf840a15524dec411083a19d24dbc595045226dc37b84eb06060aec16186fd008617dc3058511135d26de1148595108e1be427489ad0dfa010c2fb85110a7626dc4ddc2bb0c1626be2a08564935b0b0c18149a7858626ca4d0c5450cbd229e2d188a68f6713c42db44018b42151c2ff40f981f21f8436a87d10df61e1c20088010f661fcc4c787eb07de0e9c1eec0ad0b56092448f826307ba036416882cf033a00d44c5c61f0cce0c4a3d9c7b30f0d222e2d4819d09ce222a3d9c6fb0fc209243d982d1059e262c3f585f1815a0e9c1f985f093170f5c1f987d10daa051c30f8667067224bc3fc84eb00a60c8447e87fd0b52067444548fd89e20cf42d7834d0b0a00c426e881d8326070a3d9c91f104e1fac3fe865789e20cf42d785850b0e13741f38193014609722f8c6eb0be20f22200c2d30b4a092448f88271166097c3f587bb0ff903e632b80f90ee61df43728401057620743c480430c1a115c15786eb0e0a1dfc4c787b30f012076156873f0ef21abc16d82d9055e1c1440e87810b2a262c28885230bee23f43c1498b844216bc24b84e3135920761f98147027a108431c80d7090603fc32380a508b603c230cc4f109b510062ca82ad0e7e09043bc8775123e1dfc2008789008617dc15785110e0a266c4c7878107e604f4210893101ae253c01989a08803209c3c285a5134d0ec622d845f1085051e01a814701b9050606e80d7006a210207cc6570b2a03e430c82d305da17dc28881410d821e843de8793055a1d2c15787111336088416882cf02d2187c12481eb03d20134023829103a6075c33a861b10820ec4044414185a6165417685f70576262c15682af103a144416782d105a60aec124822103d607a414881d3028201140238401103e26ba07dc3ef074e02b41e480fb01ad207e1d580a50111050638e860b0a82050240ec7570e02183422b86eb0e9a22ac3a787b387e604f4335c421090518662ca89bb0c32))) (q (ReplayFast.packedGroup 6 0x13ac52c4aff881e0f22576c5b30b2e1e0c2db84e303961e1c2788aec95fb107c4a6481389ca204a57dc4eb03812be628888bc8a9313a42a4856a8a9717042f545158a2a152a57bc21b0f56210c2a5c5bf0bd115162a5854510852bce27181cb0f0e13c43c284f715e52986530851911792bd645e85eb149a145420b8a6095e72bac3c14af18a3e22f2577c4eb1595247627285a10a8e24724cac4e513290c1e28f830695db1e14575c51f10252ba628f878295cf0c2c2b68145073d2b9646587a2860f08a427185650ada15042a383990f1217bc2f4840f0b76125c305812d060d2b8e20f85ee95c3151c2de85fc95bf0d1c0b180e295bb16642d74a7f89ce29fa56dc4db0b0a16ba53fc49b14fd2b661f383e30252022c0654ad78a8e10042bb84c695a70a0c5694ad584820b2448f4ad393b21b921dcc3e907ce0ee42c8812b13012b4613782bb0c0518ae319862b009d2b3e116830a959b19a4333816913ae152c3014acb84520702564c3a707b12b1e165821b061127fe28989fe958b052c1854ac387660f52560c0a307d12afe24d819d09912af61298251063526c61ce89b09577171c2fe4ab98592209255bc1fb11a12ad6207895c956714444ce4aab84822aaa4e2c4a3138a1372558c0ad01ad072e0e5872315531654382c4fb0b5d0c3627985b083972144275830d0ee62aa43ac822903961e041858303107a050c15d878905da1c1430582b10a821cfc557c5230ac92aa655486e5155b0a0c0854aa9861a1dcc0e587af0f010c36156873f1112138c278878509ee0c343c141cb8396214649787828397072c15685950b5e1cfc2918850954f08442aa41cb839622224f5c21d11ad072e27b81ca90a3138c4f541cb89f6072c0f68190839716543b9877b154e17dc2ea85d310a216bc2ca85b303961c8c44f812d11fd2a9e2ca892f0f06112c38285b30ee62a9c372828b05061c8c3ac8aa90b5d2aae1648826955313c43c2822911ad2a9e3b985af039629cc3914867815a219a552c22910792a8e0a1830a954317442c94a9f827a035a54ec7590b861dba54dc29d054203d254cc2c7152f04e41824a9581c6056404f4931829224c2549c20d041e182a548c46b13e716cc103c58707c5078e10381e29203037400d83ca9133169443348338b3220ca0f1c17d03c5055e0ab8a9090cf0904164826082af055c4f94607849e22620abc15709e21ff20abc90109c6126c0ab876f0b52067426481c10aba12d20abc86706460ca424d87d10daa055c13e879d027608a449981c113ea12d418080350336148c17283c50832035c08b8a4685cb03fc081811500a218b419741578b6616240ab879d027608a40e083010427064c48141578b66160c2c4849b0fa61b5c25a85230eaa0a7c3c3821305760ba417282e71002055c1d185470b42172430384570929084e3e986d704de064c0e082130aba0c3c26481570b42083c43a88008c471324263819b0c452a4627d873892031fcc210813d12020fcc1d283a70fd62a3e06b894709052a3619b84cc8c47188c19c49f389ee1fe24cbc491092e11bc4cb4435886a11a4248451b8a3627ca1d6c3ad075e2042545c25104a60c62544c0ab014e206a543c22111ad296628f8a58838b06740e24a8588ae1bac3bf846b0f1216f416485a50c012a0e2a084c6950309f4449858904e129fe29684b494fb137426c8649841e06d2280c297010e0a5414b850101de192433a4a7b8a4e17a253cc74f05561c5253bc0c7077621fa430c3ef10c129d620f85e694e708a441b495d87de2572097c0e5025e03fa490c3f3124129c612482d3104d29be2e18a6a94db161c2604a0781d6281a535c41f0bd5294e3e28a5294d30cf43f24a59845229642b24a6194a22982533c457128529960878119090504361608305021a0a5a477c24911dd28ee12480a91475298e0e0819304dd186e337849f0c35191634f8709108515fe2bf83ab0c89298652f8843026a0b341824a5f842e0b2c1814a5d8ca60cba52dc4ab0362136a52cca510bd217bc18583030b7e170421481350406210a247c457091d295e124882694ab1b643dc884294a71b243d4884294a3089c52146718ce210c2527c2e904e1044e0898296949b10a429285e6949723743554a49893e12d2523c9e51422210a522c53b0e3d290e0a2830a9483089438f45438a86131a51fc195038122fe12f88bf04c128f62bc85cb0b9a285433a4a3b85a20982458c9f51162148432f42018aca15b4100861494731f4c00a80130d7d28de156874a946b198430f421f843e071a519c8ab0f8128c60518270945f08841148740945b0b6c16c832e934315b44d0839d065d28ae0a18304945328241e48a27942a284a512c2c31349288e50082490eb9036e011802101b528861c4838f0ad5287e18e831f0b25287610c81ff0381286e10c856b0402070250cc389071a121a50bc033038d0e6e1cd841d08fd28561e4836f0795284e30e867f0865284618a83110795271e27789c6941f00d40a280dc941b04d416083049417085c15f830294130ea41fb83c8940f0ea4208845b08052816319832f0cba185c1d583c907960dbc196414f8c96053a501c38f071a17f2500c315062e16024f7c5c908be27ba4d0c56d0aca0e6c4d0497b8b920b542a585fe916327d425d83230cbd03e607c873912f6) (q (ReplayFast.packedGroup 6 0x1f9c59787e897531dac3fb8aab0f312e9e5d384eb09d21fda5d3c73509ca1cda5d2c56f0bd11ede16987b69747180410185fc8c8318e432080b897431fec164876a973f108c2f74b9d854a1c425cdc52b0826210a5ccc27b04e1192e325814c972f0aec15e860d0bba072a5cac8b5104d2e4e15281ca972310845c7c3a707da0f22536c58f14d92e36176859d087617da100c0250401115602f845494532844514457f875215fa503c4f3140d2bde1168af6940b2844502455f8712157a100ca21040128a61c68a28943713ac50d457f8af215fa50ec4eb14392e2e1438b228a8b0e3c2a249b1871226c240dc0251035244e2d289129513008c544499792ee265a5c4c5a30bf924d61f6893495d713a457546138622184a1d6c315075929563ea8a548c8b1c343224b5d837203e2436cb5310d9281e1408b5c834f003c0d3454984321522324c4ef0c91207e2e68a068497092c40f440d850210325c3c281126d2a862ca8aa0970b166448b450f8bb2143a336c7490cd9196e017865a867700bc19d454387520eac3108542970705f40db45438cd219d419c8542959713a45654b818116038a5bfc2bd119924ae27d892a96fb02b41f88a9e96f708840e04b7989c616da52bc2bd14ad2dde3eb8015002619f22afc5610abd2dd628f84ba88ab15541d18495091a057c22a4123853a048c54d4b7380fe01f42b44b7185c2093c1374b6f8a4e1fe251bca370fc12db6157871896d71ff4156875285df093c0d582ef04dd2da6255831e96cf022c18f4b6584de16441f14b638a3e12d25b0c51f0ed6149c5afc18b0e79069e00881a696bb06bc26d8b5b8b0a16d25acc273024e09ba5abc12913a52d56291881284a7094c0664b53805600b413941a784a2069a478c25111e107660ec850896a316c42c1860c93bf023c4ef4b4f8a8e147c2728564969b0aa436e4b4b8552072a5a4c5bd08012d1e21683c8968b204c3f744df8a82137a59fc795044a1d32568c45d167e151c0c98ad096871e4c112874a9683149c28f874f03161fba59fc5470b462bb259ec25104a61afa59dc2a103952ce61f98934966f090c2c04b33854a1b822f6c5c30bd92cc615286dc965f147c4094a2d8b4a28b4197845f0c01261e28f8986961316844ca40c5818a1ada579c397072a1822576c49b09ca1322574c3ef0f292a165428ae90fb60fc43ec4ae987e60fbc3f24a858de21bd41f686f28abf26c42af850893bf048c06649c988d2176c306498d8e5e1ccc1f68730930710b44ae494b8022063249bc4f30b6d1c3e2de89368d271c3c3494911849e128c276859709ba272c26c81b10bbe14342c9829d01220c72206c4f3119216d21dec4f5067a137a046c3bd011a1032457c013013514662df85190bd121462be84b2902b105422d84828c37127430d480f8a8e13223d5c0c31075197628f88e88a97106c2a546138c2619741954779896e12d41b8832a8eeb167422186b193920f52357c59d101d166e23583e283e707dc0f984c88983128c2cd84c08c93128c471864913190c1e2cf88ae839721443918b09060e1d6448881cb0b4a2bb414387730592233406883048883149c45e41cb8f12072c4a587728397214439181cb0f021ac459741cb8ef21dd435781cb0f0e0c1c3ac8441122201e43be882516111df6163877d0826108c57b477f8b7e14742f4477d8bd617bc2e087aa888321443918b090ef627643c086b10efa16642d7830b0606138c574812d05761102358c2fd10a21c8c3828b09060e1d643bd86b10b06161c12089250efe11ac40a88aa9223214439183070eb21dec358891112961dcc4ef8b330efe20f43c4846b0e0a160c2c3860d102b18241f28815024e260a4efcb091222252c4ef87729297214439184fb10a2226c391491196661dfc59b878116622c2418387590482214439181cb0f0e2bcc44d87730b5e161c54283e50146244409682ff0922252c1304b3796622c240e58787166b107c1f9896896672cc458483070eb22c6e1f78b1a966321443918b2f8efa2cb62cc870496570b244a14b29845a1eae29287aa9647166447a491181aa2c22341c68308c92146428878509e2244240dc199032a206a58dc0ad01b124462d783070eb22c2459180ad0b562c6c42887850b0a16643be83ef04c624444aa4b2390a21e1458483070372033c3bf8b230b0a161c2788b27867a21fc53e83e300222c9609480ca9647214448b878490a3214427184e70f062c862cb85ae90a3072c3c38aeb10a12c7e190803106992c7622287a2899b098c26680a3066e0f9a58dc30704821d6258cc31312a92c5e0568954962b105c4214b13859216943944b118b4a1374587c1930e512c264288b090396147c3c34b0996121c8c0e58787125e1e0c586c4eb11b52c2e14485b6961322543724ae983961e1c27c8ae890d713e44354b018b4a16f42f5847912852b4e181830b15320b140a58842938b13b44e24ac5844e2b123bbc13b01b911062b685650732150424b860b08821dda183cb010efa166456987810b5e2c2c140872316121dcc0e58787122e24bc3c283070f052b4e584877316160a04391822915a52c2e58088210ef92c26580877d160f16644e04b058b2e0a0427c85b09607107c4b44b0183961e1c35787750ef22bb4140827d05061c8c3b986e515e616bc2cb878314b3) (ReplayFast.packedGroup 6 0x1dbc5b088bc834f03242d081a70e6e244c140810b15e21ff211ac27d0b6d069e06785a10b4a168c064826b00821cc44758281081a13cc0d785850b12165c0d3802f0c3209bc5ac821100da00f40c78235039925461408b2292271cdc58287f691d71cc43f4876709e61dea469c3b30b3215c43584869872a1f9a3ebc7d30f311f3e3b68b070f3503262d285a101921f3c3b6827d0fae219e42f87f690b70abc3fe47d78fa60ec43fe47cf925e168c2d2872d0f9e1f4c3f3826b0ed51f4e2b884eb16c51f3e3f5826b0edd032606485a30b4a16843cd875b04d61e523e5c41f129d1e462b887908f8f0fcc4f88147026e11ec50d8a468f23148c3b1c4eb0969032606487af0b4616843b187cd0f621b443f487f10f221f7c4a6892f0852105c53087f68f230ecc1ca8a730fee2c7438c47638192168c3b187910f4a1b143e087e709e2128c3e387d915f20c1a3c8c5a50ec60bf40dc80cf04d61e423e3c0c90ade2bd23c8c28d107e1daa135c4f114ee1e442d785b70b0e09ac43f4791867a13c445d84dd00562da23b1c3950193168c2d285a10bf215c406486d70fd61ff43b78229067a269c0e5826709e21fe42758933163e12da133c33d107e238c1338910819303242d0872d0ec61de649787f68ec716542d784e30ae212d428885f70bae1d264d381ca8e5b165448b46ef91be072a083c1070135084e10989b28193168c2d080c90dde1fac3fe822914e61c6c2248439147212a439688470ff11cb627581c1032613c442d46ef889616842ca85af14e6234a064c1b90f5e2ebc2d287690b461f942d087f10bf229a427883610fde13ac377896301911bbe2c788ed09b919161528644872b15bc31a436b89060dac243435f8ae21de20d4c24f04e50186255858f10fe00ac5b34041808206a42d085a50f9e1d243b1404186be01841ca86ef0e5a1e440d480410502219c3b1435f8f8e0d7c43787d28f8f13ec02047c389e60a2c2da47bf88ba1baa3bdc2810b690e5602084fb10d101861af87d30b2a01040308393851623d2030c7c306be1f4c2ca804107260e542d9828100c11cb61af87d30b2a0104310c28711e906a61af87d30fae17440d4449382962b3a1cbc8eb07d10e46310866886bf01041af8791050e0e4c1cb83910f9e13cc5ad84d8872301041af8791050e2cbc43587ca80830104396435f86be1dec2e183910c6a1f2a1c8c39112a21f3a1c8cb2f07220d7c5e443918f960104396852707210d7e1af84928e93010439681af09e625aa249cbdb0fad0e460c5874886bf0e5c1ca898905fa2f4a1aec5250bdd0d5e292842f0bdd08fe0ce8994840f2bec52481a4836b0a0c42f40cb89d6023e28f88da80d7050c47f406988ba20e2030c0cb07c501064b0808f0f220184377897706ae1f1c3e1823f12c2023c3c880610dde0a24020876305a6072c2db84f709e21f2c3e78a87053e1d22030c08f0f220e4c1ca806900d627041f185950b321f0c3e987bf167201843e3406b92c21d8c120806903720e4c1ca83e30f860d7c3e784f1178d01a6067804105762584047879103720e4c1ae806b00d20e5c2c785910b0e162c4e0876304820b4c0e580cb0f860d7c3e784e1036a081c0088a9a86bf02b4489420782fa06d2065c39300d20e545ea4041811e1e441c98069072a01041ab820707c60fa44e080ca840f0e4c1ca820686af0e4c1ca828913e508fe14485b7138224bc27885890f962b443e7404180821f1c4b0808f0f221f0c45389cd15e61f4a020c7c3011e1e444bb86ef0082018448f876280c3023c3c88961160e1efc030877b047e0ec43e9423f86ba0d7c1c8839506ae2614249887880c30d741af835705461f4c2de882d05421a4a020c1b900d601a4030839106ae08fc121824103961d8c5b882e104fa2c1c13880cd002201040db8951066a2ef2579c2a30395258604787910fae2bcc2e887d3178a1d8c12085bb037218d43e5895112c1023e1ca8397011e1f5c30782bb1365023e04789b297070a9c0e5408f97b2130c5eb8763045206e41ae806b06be0d5c15d82c30396093c5ed87d3011e2e0c13782830dde0aa441b869297b72bc449787ca97b31f3c4a887cb15e22f5c3b1822906ba0d7c1ab87d30b2a26cc16181cb05521a4c41b88f70ddd2546276895097af08a417e8259107a2f4c3eb4bd587d2032e1dd80ca97a701ac0348395072e183c57985dd05f12f4615e8a2a979f00dc314861e935326a42704bcd829605a25e5c19d04b92f161ca839717892f26406877a92ef059c4bb408f849e175c1ae806b00d20a7415480f5011e00440db8276978f0e4c035839709b225ac25581b4978b0ba43074869807e21a2111c223108525461c9839712a12c462518b109787197c10a8223065d2f062718888915308740f44493881e1a4c0b084928f6f09243db41878552061a0d4c397072a18243eb4187830e1fe40d487fd054a2d543aa41a9895606140d484f309ba0a8449b828105160aa43aa879d0ede1bec1128241115216bc2cc87e1107a200419e89250fd522a641e88a8977f045c06b426589d60ca45ba425d84ca15d412e4bbd89e20d425ddc33517612dc613e8b70977322645dbc9470c01239614188e4976b1cd439c8b2f0e6d2ece1a284db06752ec61a8834b09e20cea5d7c2290e65229e2de88a6975b090448f4bab8fd6)))) (q (q (ReplayFast.packedGroup 6 0xfbc4b4840f0852105c50789b30616145432f82bb022204b4197897f03de265a522c0550b32165c2ca86d70ff21fac3f084eb04520fbc02981c703820c840188193177a2b6c1d083a30a9e257c4e48a3893f301542cb85950fe60e543f749bb8fae25da3e5c0550b2e16543e582fd04fa2d6c1ca89608f9701542cc80cf08ee2a142ca8a610f95032602a85970b2a0324400873b0fa61fea469c7d90b561d923ebc7d70f391f2e3ce87cb0f251e46015802d04e91a3627d873a84a71834269827504de04a4129462f819215d64c4880089971f6c2258710897f1fd4225871c80ab01542d9448b965e1f721c3c7ff0b4e1fb202ac70500a907c63ef85a70fb104be4fc862e80ab033c02a828d0b5e138c2b8892f122e1dd425a85230a3e234a072c7fd0b521dba02ac5af09c61a3425f85730ae215bc2ba827d00aa1e4c3c7878b0d661c944978799096a12dc2788511064629143cd8b610f2227d43ce87410ba2221420782b1054e0f2438381cb07e604bc3cb846b06be22ac3048337005e0aec4af8541052e0a5403784cb01d607e442140558b5e1a3425f85730ade0154395872f125e1cd42788af5070e1ccc235835f005e0d142468495081e04b41e6832301ca17ac39c40e595ea11ac35187270e5615bc2ba85d11156182415d82f105ea257c0e5855500de112c14a829709fa1bfc18081f101ca03ac42143878ae605241f98931102e240418284930616045c0fa863c80ab16bc34684bf09e201544978386872f182422a895e870f178c2b78b250452298431a87ef061617ac096840f131d0d7e23583e307d2162c13488aa80ab16bc278892f09c608a40e385af0452138c34684bf019e15c40108031006a00cc1af839707e60fbc06983010576122c3fc87fd0fd6055c3f98791096e267438d846b115627243aa83210a22162c2ec83e314720d1402a8449070d122e114830105761744306848b115626ec3f887ef0f8a103c4ce8b5515f614843a781ff05622c72245c57115162da454284b709160c845d843978b5e138c34684bf0ae60f242078b69072e26ec53087f2937708a44dd8884872f11ac4c7848d025a0d141cb4b698ae22a2c25a8511110a273a1afc033006a00843f087bd0fba1f7c2e8899d0a22148c2fb874b081e0ac41538afb06be1c440e5819b0cc204bc30f49bb8a2226ea346c7050d1923f629c88808d1b23f448b868d0e4a1cdc13e8b678b521c82346c8fd122e29142d784e3125e1a345b0827d11961dd25b0c79915d61e6a346c917125e033c346828d0eea1e44469cb6b0b521f3e3b782ad0e791dd63fb85a90ed51a362d78917125e23f452283b309c60f042b8825904fa1f3c3c7878b0f321e744ce85210a26148c3ba88d30e822ce42078451054e1c1c0e584b7027a040c07f801d01d61a341af4a4596c209f451aca3514892d863ca85a70f352d7e156874e96b71e6413e8b1e96731e5c13e876892ef1c94398827d0b561c82465c56f1196234a47ec70511fa12fc4978917164a25dc1ca822914e61c5c18589d9025a1fbc222898e964b0e545454b1f8ed616ac3f34b1d85ca1c52582c46b115609a41f24af58e6e169c3984a9b8fe2169c3f24a8b8fce169c3fb4a358b5228d2522c76d0b561fa24e7c9cf0fd523f638288fc946b169c3b349cf8b4e1ff247eca8b078212fc4e785af09c623f436a87d10e721fe447f822914a226cc50b8afb026a0d7c0ff8a3491fb1744522813b153614444dd822911f926ee2e889bb06052a6e2fb86af08a22742522c5d106160c145d78229044a0aec357871f139214dc29e89c2939f2a2c25f89cf0e721fcc1148a7306161c6c423812d088a1ff44c785a70fd5273e2e885af09c6291418583030576182c2a085650a2217dc3578451139d29165d78229044a29143574a8b85fa033c54582590e0a0a32545ca8b029212fc185830504520aec2d784fb09c615c439a87390ba2183422b84b50a2215842fb840f09092a2e25f80c902920c2c1828229044a086c545828116bd2a2e15d81490e721c9c351871f0ba214ec30685f7171a0a9c1588457081e11340e586ff090a270c16080ff01d613f44d84a77964a0f8a536c2bd060929863d78739166a1cba4bbc74517490cc61988a6d0f4512fe06489770e76032425f87570f2208c250dc4f30b5d27ce0a48906897f032425f897785021dc42d4896b922e1ffa25fc0c9097e09f43b882ad019220042d489f30ffd12fe064873b097e0bb44008a1b01921ffc1768801125e2bac3fd44bf8192033c146873b12d6200425f871d019229cc3cf44bf81921e7c3ea87b90db225dc50d87ff0b4e1fb42d784bf0fc624bc52c87fa897f138c36d844507662b0c5458593097e234c3fd4a1b819227ce4238989872a1fea4bbc0c90fea0a940e58977046324bc3fd4041808208c2457c041115d0ee602083b880270104009422f808208ba00ac04100290b9e02082e692bf01044af42eb80820baa438c04110e109b6020826c90db0104436482b808220aa036c04100d92026020880892ef052406487d50f721b642b785750616085c113810d0bd217ac28c8b9a92d703243cf82b10e3a0324539873a92c71d6c2d4879a92c31dbc2d587ea919313d419e88c892272e0c39e48eb854e1cf2206c2a70ea5069e0a486ee819303242d285a1034e1db439084f31112) (q (ReplayFast.packedGroup 6 0x44e0898500870f09fc06187ab012a2af444b869487070264129caa30e3107c600a890c82c70cd41a541538bb225e2072c529009a07aa064c16302a601b202ac0c900aa094c0f88383051203945858167070e28d42358a91072b0d1424a4387851216cc2cb85830b12059c48d82e91196264c5a98b9910ea081405f855500da0e8c1ad803b1775039606483830512015412981f1021616cc2db85890b06165c1c387750ae203921c3c2e9173221d4137860d018602fc107847106c615521c1c05504a624b413e86f9021616cc37d8597165e1bda0f8c1f1105e0e1c47680c30b6616dc2c4858716a62e6447c8adf05cd094e2788b0b0f66015449786f70e5a1bec2b8828704fa094c48b85850b0e2c9a129c055125e1bdc1c1839504a61bec281857189c615c2281c05507060e5413e82e915022d5c5a8425384fa0ba443785d104a623921c1c0550f6607c6144827d070503260f880550192140c44a892d8dc616a437c490d80261ada281c1f10a060322481c2c504360c0a281c50309e6211c48b8b850b6e16140e4450380aa22541cac6e30b561bca175c013002a1a1a0bac2a70e3d03260f88175125e1dd4064839501c903260f881750192258c49787751112138c4868aef045200940e3801b04522884175417583e2140c481817511c624820bac1f11206140c0ba8921867a13c42db85af170a161c1f3864981be218a0bac1750c91240e51a84f11112258449789768a070154371828d0b52140c37c48e58ba2182a281c10b107e24b2175c4eb0452071c02a830b136601dc0888a1d179d07c62ba81f084d700fc43141f184d607c41758503119711ac14180c30b66169e2c383e48a0724bc496846b00aa17444448aad021622ac36f86e706be0aec1a28495098b08a4096830085d7015417585a70506042c2d9859709890bae17582830f650bae396892f125907c6135805505d607c446586e70506140c47248cb83e226244cc88cb11ca162449048e59046030c14188e516a609c417a895f120606da490c98903e2266447b88cb80aa15bc36f86f50df21bec37b84e7119624824ccc1b5131207c402a86f50df601542b789210ade0ecc572498980aa2ab436f86f50df224bc37b899d00aa08a42918aa30dba0ac437041f180aa15bc54d85a71312273c4118a6b03e1262602a8aad0b4f1bcc2d386f885d713c41758597111224b44a7c2830b6d16e601d806c85d72224175892d050616e2496c055125a1bea175c2eb050620fa175c0550ade1bd437d82eb124329ac378426b84d6248249cc4f3051616da490c8ed124213c444485af1002165c4c4492191da169427888890b5e1dbc2cb83950ed523b649c85a10b4a1db2439c4eb11d920ae158873c817b0cf445d84dd017a037c255887287071bf42d286e2835706ac415838290d30a0447a45758502223226fcafd0df513560a188de868f064c19b84de84d709ac49083470b6e16cc2c385970b1215d42d085a309aa1ff41ca87f689ab21a447284d511f121a61c387eb107e21a21a3c055105e1bec41f892c84d7015414186fd105e168c13586f2841b030c2d985b7077216242c3802f11ca09c41f28347041a06dc0958011152a01b2496c3950ded24862ca85b30b2a01541418917105d240e008803b1529229604c871c870f0e1c2d085a30fd120be37e85a10df11f5e27e88428cb7138432d84da8953153c25484e08fa70bc412782768f970abc400433386660d94009801506311f1e00980150d29167e2cf844d0a7222122b8c57116c5041e12788a4811711ac1d9844307ca1244045810686a317741a8462f967a1dba1a8c24f0b250bae2b784ef094620bc183405586a2227402a40c996ce1cda02ac3510c5e032402a85990b2a161c2c187d70f8e1f2c455846b05d6115430447c78f8e032402a859715161f4c57a47d78f8e01542cb87d70fde1f4c39947d78f8e01542cc85970ae624841ca87dc8f8f0d4431780c900aa16642cb85950b0616242b987d10e721fe44e780e50ffa1f84273827d05d222ac13887f301460fcc06b894f142a27d43e343518fae0d4427d80c900aa165c2db8281072a1dd23ebc35109f6032402a859501ca0a042db47cb805600bc1f344c5964a273a1a8c7d70c5e032402a85990b2a161c2c184c5120616b41a888ab152211ac01783e50c12049c108845500d90d461a884c501921f2c51a49038c5e1f5c1a884c5019201542c38583019e24b42db8b050f972a1457a44c580aa16642ca87ca86a3032402a8597174e16542c485710e721fe407287fd045207040c984c5126612dc018832106a216b4481435193320d42481c903060503260648937137518be02a85970b2a18ba064c0550b0a165c2cc80c9137613cc0e4c33d09ba072443149bb93761eca3e5ca610f961cca4ddc0c900aa161c2c280cf0b5a26ec13e8b2693770324067826b05191f5e02a85970b2a1f5a064c0c909e616dc06480550b2e1654140896112ef0e5458f47d78fae1c92064c0c90f651f2e02a85990b2e165453087c50f521b243ed87f314b21fba064c0550b2e032417e827d12ee2d6c02a85950fa62582064c0550b2e16544dd80c90f9627e4067828d00aa165c2ca856f148a1ce45b0c7450bd1291602a85ad150a291258ec809132d2a1602a85990b2e16241ca82290d9a1f743f387c90f5a) (ReplayFast.packedGroup 6 0x1d6c1e0830905a60b6c16c877301320f4c383869902da0eec253879909d61acc3c5878f054e1d04517852303d6268425d88e7009a011c20a840301d2184a1ddc6490f350c2602e806903061e5422e87250eb60eec18444a789da130429988fc8777163c39486030326150430c4183817a01a4392805d0eb60ecc3dd82bb05a61dcc2eb80950d3209541dd84ab094e060c3cd8799053a222c45c833710611eee034872500ba02f41d9875b012a1a643dd87730b9204e23ddc3b3095621143cd4139976e2332034c06900ba04e443d82c900ba01a409c887b14561eec38d487b8ede1c3c38147bb96020c12034c05d00d202f439082c9013228ac37f4069817a01a43a48099054e0b244d28a2b0e0101a605e805d0f7601a404c8703028605ac4754845972a251c5e5482b85922ee2255c4ab07750c1e27b83068f77026432dca2b0e050eee12a8a348273026405ec1390f2602f44fc41598bd61e7205ec13900ba1d6c0ac82d30ee61e4c05e879505522e4438340bd8272056415d805d0eb60b4c3b987250d6a0eec2fd80bd0f3613a43ad819d08ae09042678337108a0fa21ddc13902b20aec02e875b05a61dcc39286b50c921e6c05ec5d70b2a13c44e380bd13f60cf443180df118e21fc45c8591077621ec18e4649833a097627485470cb5056609c81590f3a017412e88a70f290976392875b105224843cd415982721c9402e875b02b2115c22e879515ca1e6c12e875a86132e543cd4159827201740ac87950eb61e4c39288290f3613c4184434790521e6a184c3ed068d056609c805d0eb61c942ca86b510521e6c58780bc827301740ac8721059228ac0ac872f150a056437f805d0272115c22e87310b2a0c2427889c713f60cf432488c686131cdc4f08b4a8273056402e87210e5e20ac39b83090272052c44c87370d461cac3dd873111da2b34189430982b220ac39b872f00ba1c841848899931a1eee44c87bb16250c26390873705921a8c44c8b130146064c45d8731016a0c24563822d121920ae0ac805d0e420b244154479874e0eac05b415982b22a440ac805d08f21c3c3b744798286237c0b5891282b3056423c8adf15792b96200857b104d2b7e22b845d0e260b24555825d0e312af623c81590e220b2457e8abd134a1c6c0e58a25854e1c0223cc1590592289456f87e112861f84164894d08f20c1256fca2502b22b7c22e8afd0fd62bf45724aef81820fa2572caab0ffa2486423892095bf05645128b2b059226943aa8abd1725289615487489057151c30143478e5223b41a3860282b301743b2870300ba056415481cb144a20aa560c2a50e7902f64fd84f10179081e275852316aa081a55ec5c90c012a6e19b8ac0935317244bc48b58b92072a12ec33d118e028c12e8261032615ec45a85ff08ae15044d44a9582722f32548c2c914552a2e011802504b92a1657e873887230e441894a618b7a29342a2499385621d3a49ec375097521d603f864a84ff0ca425b415995fa1dba034c2c905861d6202ec06900ba056413f886b170e1fec3ff80950cfa06144e7482f95461c720acc0690fea1e7c39d8159041b01ac38e4159813201760ac803f00d205645c3828310d606e402e833b0d1a218a0acc15900d21cec3cf8283006208342db47b38b862cda106c4f70ff608a4499415985061ecc03487e30e761e7c3fa87d50db2056438e882f07da08343f6482f8842050c18583051072089c10b811b02d21a245c883c90752119a0acc2830fea0564417841f02162002417cb8f0fd9056614180c301c6056447c886c8f230aa43c4472d812619f232dc4c90aee27da034c069170e01a401f806904fe2c8c034827f10d6017419d865a80bb09fc43580c301c613ec2da85890b0e21b41f2805d010611cc49e83590669196e27d88628a03150432d42fb812a1a620d4c3a707da0f6a03ec02b005a018c032879103520bea034c0690f2e2ab43f987330506140441f87ef0b6616643ed872d0d921f1406780f710fa1d3c152807d0f011eae039864a8a0301a455687f30e6616f414187f10b66165c2cc87ef0fb60834273850109361f943a783a7166e1e04152872d93221c52034c82300d22ab43ce8afd0f2501a6411806887730aa43894069955a20bc1dc82830e5a20fc55680690fb21f743f088750e1e1c4443e898880d30ee4556806887731cb419e83b88e5b2ab441782830e5a16da034c28313262bf41f680690f551cb6556820d050613dc2d985890e5a1f7c3ee87e104522d3a396ca6117562b443964a6195fa1fe2106c28304190ee614180c30771291608b83da8817102c1df497794be258c1828977061528d62eb859d0b2527e657e879c91f3164455e88f8939f2d543ab49bb8126005a4ccc2a50ead1eae0e58afd0f551cb657e87fc80d31cb4034499395fa1faa4c5c2b10ea52626152874a92f30aa43b9410d80ee192a03ec5c90486237c505810d0c960b0c03e83028b7300a42dc482f905e1ce24bbc22713ad258e098813f0c3d2586152874e925b0a943c0490d919623b622e8ac891970e2c4c548978046009c4aa86c48ae302642b840698fd61f84034871a90eb27540e5482f95fa1cba396c24f05520a943f5872d0ea91eae4ea87ea8eeb024c35f472d8fc2087422e8303057609c405186048ae3024c3504503828605aa280c52d11b5))) (q (ReplayFast.packedGroup 6 0x2cca062c23708ee0dac114830b00ee071a037c2c30396093c15d84770bf20bf403e827104de06cc0d880c5017e01b4037836a86bb10a41ae40c58bf20bf403e82bb0586072c127827108ee0dac03780c500d90dae4c8836a8427084c21187390daa1f443fe8aab0ede0a0c25586fa886710cc4ae8462895708a4181854709d208a42b2856b06da08dc23b822909d2151c16582cd0955108e10985bd08461a8c393872b0e6e130420083bd8b7a0b341de825d165222f2268c39f0ad113062de86df0506135439044a78b7a2934164883d12060c142f58515045a04d458a44238426130414184230da21f343d886f9094e08a41de4423842613041418229135a108c0e544ab838e15ac01a8614884712ac4d982cb059a108c22082a505b308a43a186a70e8e0b62255c4e90a8e1a6c37684aa8427084c26887390ffa2aac3b744d1842616f426887210e6e1356164840089a3084c260c4c1154a1db2260c22915561aac3b0875d13660b2c16682d915561d84355854709d212ae1148991046e11dc185836b00fe15aa211ca7304521a7c386870913660ef616582cd05b10dae1148a5f13660c2c166864a8427217c5da836b0ffa1fe44d381cb049e084c4ca436b974e0dac04787f686d708a44d681cb169e22f4293875113220d861528716862b21441e642d7844a2aba135c86b09f609aa0d5c869018616240d5827284bb105c2f542378bf20f0417e80328447008c32041f7944e230a05cc0190c55017618b831109721eb2019c04d00ba1b9c3cb879307e600cc581879c80d327c4421403380d201743cb8793017210843838595006607dc3924033809a017437387930f2e02e421087070822103c03485e307e61acc3c5878f028e0aa43b98b5d05a60b5416b812d02d20cbc30f80dd01ae198c31f803306d613ac45840b980ba1e5c034804d0f261b9c1f983c912ba0e943ca80b90e4a088c2ca81f792f20b4c434875a81730134373879712ba1e541f983c90afa0e944dc83cf0d661e3c0a3823703ee1e6438382a90ee60b4c4bd82d70eb605a4197861f0cd2198c321863f0afe02e406c8033065a281419c8361073605bc12e879a846f0fcc0a384eb143a0fcc359878b0f1e27c41e4895d074a1e544588a8f026e0cba111c1f70e0d01a602e80690f2507de09e8a8e80d307dc39280690af60904111875a80d307dc3928797009a1b9c03484210e0e25e42e489cd04461e543ad8971046d07de3cb804d0dce01a42108707083a0fcc4f886b30f16051c4d481f6846f17242ab85ff0f3615041de406987e601a2111c5ff08021504503879a83ef17fc18a860080d30f244ae83a50af21e54300840108ae25b43cd405d809a017403486f10fb61f8441282c303960b2c16687bd0f421b044ec870f129a1c44211841313121dfc111406980ba08dc03487f303ee0b243b482c30396093c15d84ab028a2944185873300f20a0451880d4895725342168715082e22f41ba82c303960b2c1668a530efe25820fbc5bd0bfe0c1418188bd129a07dc0a2813506ea13fc20b8a52894f16f42ff830514be294445e894d026a0cbc1ba84ff082e197a034c05d046e2cd40a488df0396209415d82c90ede093c0348739050209c4051881680d30b341648b350fa21b541f984a70e3625dc0348816894f2cd40a4816b0eaa237c5c9436b87e6281400380b908ba21841b5832c85b316f41858145129a293428a8b14846f013426f86f480bb01743ed804d0de2052437782a705522d0c425405d809a017411b86f481df0ea41d580ee846f0b6415382b10f020b0c11b42d98e9e089416c81cb055220dc38a43d3942a0fec21942fb8146220a11bc9d10609017602682fb0292237c0e583d3054e0aa416682c902920fcc24989f300ba205c50c89d70e0201a631f8069084208da1e9c82505f50de619183ce862b117c2a242fb809a0c5416486e30586072c2ca82a705521b8436e814302d60bea18ac315009a0ac415386dd09aa1b921b7c453087e07c218ac04d10061b8217dc8690dbd08de4dc80b8842f0c5418883cb0f4108361b7893c80bb008c36088170d350136106804d07a6200402e87f505f61e7c3b884a70eae21e42f585ef0f1216fc2e082370e76085c1bc82a50e3a050c081421795321f543dc86d9042d129e3ea87b90db21dfc253842308260eee54c83ba894f1dfc3ea87b90db217ac2f785c10a6208dc39d821d15a5085e10b8ad2846f0a2c11b885887a701343f1805d041a20043fa87710f3e1b643dc87d506e3107c2f585c10b7e17bc1e9837110ed085e113821687a72a645948ad287772f0c56942fb884e229210bc21714a90836026805d041a06e4145868d0b6d08363cf87f50e760bec158820c85f71cec3cf87f50eae087441787570f3e1dc417d8802868f0674565430992aa199418942fb857a1e4216dc2c9162617fc0c9850085b308944d6404d912a01320c1c28b030509762fd84d0830713ec437415986520f2a05ec38f071a180a034c45d07da20e2026c04d0f2e1ccc02e8aa50ed10136034804d017a1e742de80990e0e109c0ac404d809a060c034805d0eb602f416c82d30ee6097425582fa84bb01a402e875b03061e54392879b033a1e6c22e825c85b31e54392875b068e025434c84ab139a1dca026c0bd076e0ed41d2806903061e5422e872500ba) (q (ReplayFast.packedGroup 6 0x1dbc16482410a8a1c6c48f87eb0766061c28045458592242a2a1c193161114e615287148a03111426fc3d5012e0c6225ec13b0dfd089e11381c88667172424740bd925e02f2122c8bd12de13520d8c58b0bbe178419983d4817b12f405e81b1112a1cd20d8c0bd09be06c45c287f6836312f426f8501017b06c425e84df017a099c145810b0ffa2d543aa8185012a1afa05ec4bd09be06c402a85f905fa013429c88230a861ce439084430592042c12282a70396172404c80e111be1bfc24880bd08ae2e8a2a1c229107a2e143b64539897a137c0d8882316aa14e439c871f054e27840e5453996aa2a944d389130edd06c625e84df03622bc42208751012a061434341b1897a137c57887350a721fdc11481b1107a1daa0d8c28313660aec16181cb049e09c413780bb03621a1a29cc7350a030bf42618823175113fe3a288bc89bf12f402a806f09be1d9455284f3912a1cba26fc05500de0a0c26f885f0fb9137e02a806f0506042c57887e0897b12f436f805500de2cb437844c18b7a01541d9882a897b130437d84bd154a1b8a25ec9a70dca08a425e86f515462d3225ec05500de1bc42cc84430b5e138c26f89a70dca093c2eb85f7097a14e4299883303e1137e02a806f0de2166422184df170a1be226fc6f709361ac42c584db956617da260c05500de1bc44b784c115f20cc226ac5110661130657886f688171fac06186fa837f015403740918122102a05eca8b017a258c32789e1049217240df87b6862b0c8c290831489670aa451240b9874e12ca010c021017111862d4846088670fb421944b38ae6150a255c05513b9129e4ec8ae68273015409c448f80aa2cda231c38910e902e603880b8862f0c5c30d446189ce2afa219c5a311d908fe2d0823e884701545bf43ff80aa24a21dec02711950cc627b833085b70154466426b80aa1ca2133c5990f8508de2be83cc83ef15942b5836d073d072609f830a836704ec06b41af8af207da086c021021906ae214852b0bcd01be497806e834b0b245a4407d8b2a21a2037c07d155201ba03ec1a50b0e16242c2806f03661fe436687ad0f9216f403e81ab0fee06bc135876a835f13cc14081af04de259426d41ab877a2d2203ec06f0dee0a2c03e89370fed01f637b85bd00de08dc2fc807d1742100203ec4c3051617e41e082fd00fa06aa0d9c1a50b0a01bc1e0826703662bc43fe84f3170e1dbc56a87eb039216da0d9c2670a8e2cbc0d9876f0592108a0d9c2670b0e16240378281046e1f443da86d509ca11dc16d81b30a8e100430185790b8a115c56b833714520f8c1f787ea85b70aec13781931329099e037826715e21bec49c87fc84d720ac16d426780de08dc1e084c3165e1b543da87d10dae1bec4f0828b16aa072c3aa82a50e3606cc164876f035706ac19d826a834b01bc0d281cb0b920b0c13387f90d9a1eb4121843311be04d40a282970bfe250c1ff8a6088671bdc4f0828b061a1fda133c2c30b9201bc1338af113c21ff443484330edd099e03782670df60a2c4f0830d0ff9099e2e48634834b01bc0d287f90d9a1eb43e4826710d2129c3b542678b7a01bc37b828b061a1fdc200806f0bf221a45d041a584ce2bc40d289170ff910ce03784f30bfe18042a0845713562b543f541a5834a01bc2a388690ede108e301824109ca115c56a87eb15ae2a6c130436b854a1c6a133c06f04ce0a2c57886fa84cf01bc57886d50f6a1f4418687fd16aa1d540d282a50e3606ce20085790b8a171c1818305045a086c0988843064610ac1e641a580de0b24434876e80df069411b806f04ce033c2f183c10682072c46f89b7025a06cc37f434185520a9c19fc6ff0e3e0b66112883684cf069403785950dbe23dc39082c904ce072c4f089170e6d099e153824590061c7a0d2c92f0e9201bc0d28595122e084e15482078452081c41b8718840f0aa41038229106e2892103c22916aa20dc38b41a5925e01bc2ca89170e922e9c1548213040e28941148933107a2bec1858a2114be008409f89630c52193c01b800304fe126c0d24207840e2d5438c42138b2a1bdc47b8aa50ed5081e10e81c1004a20f45108a5f12ee193c10341b3889603e2037c06f0e7226cc0d9806f0e72084c36a87d1046e0aec2fc82c303960b243b786d7048a244419b82cd059611dc5288a7302d21a2434082d904ce1faa16cc3a707de0f6450a8461086509163e887b50daa130c3fc84eb059a0b2c164822914a2275c197864f11622bec50b85c707520694122875e836701bc39c82130df626cc15d82c30592072c3b78283049e09bc13881b101761afa037c5bd00de06cc16c88bd0bfe157418142d98e561c9c35183bc84cf099c01688e2837f0a540b781a2836701bc4d985bd0bd6105c21482c303960b341658a730452110428a82d90616051432240c586220c5c259406f8b7a280c2de821300de1b7c06288bd0e8a20fc14187210bfe157441e40c585760b0c16481cb0e420a0c127827104de02ec0d8867280df26cc10982bb05860b240e5806f0d361aac141824f04e209bc05d81b1067d01be1648213046e01bc37189910e0605740d9859709da031411b847706d616f411b85eb081e128c11485bd061601dc0df88bd032614442ac84dd110e17f41a0848e8367032c3b5406f842608dc037828313221b7416181cb0882) (ReplayFast.packedGroup 6 0x183422b87f302761c6c1a883a700721dbc17786d700aa0f04067828f0792103c30280a304050d0615d803d06810d4615d803d027205241a0c0390ede0bbc17dc03d05760c2c114873905f6035a177c3f307de04e201cc03d05760bbc09c83f300720bbe120892480730b1c16282bd000200f43e886d5057604e40a48931061601e448382290071036e0a480010452036a166c781057a1da2136c39d0911082e15e876e836f18340db8276840709c413b82811526202407c41e38a1a082c2aa41b7952606dc0bfc01102fe164c20383be83b70ea41e441b18e3611243f941398fd622ac3f9403980b2195430f862901ba036c0ed80030071036e31c868513e203745088467090e18f400d83cb0af215f42af40c78ba217743c3403d8002031c36c87d50f720d4400080c70f1201543dc87d50db200f41d383ef059225a4101842d0e3a26640fa81b0807b031c00082bb0f122cd43fa80550faa1b643f680db04b200f439d834111fe1d5c09d82a50e3900f63c4824f05020bbc4358869119213ec4c0826f0ff61ffc136819309ca126c1d1803d151a0d3a06dc0c700021ee43ea86d90ee20b141638212818f04e406385dd166a1f143d486c906a21e02063c139018e0e9c1f78055166a1f143d486c90592036c2e182bf03c5036e09c8b350576036c06383d7074e0fbc3c0860b071a1ccc02a82c90d921ea43e28259000225a4507842d11a21c540fa81fb12c225a42168417141e0b3428e863113c6079a1c6c0cf050223c408389df168e1e9c38a82a51289031e09c8b350f8a1ea436480c706a30afc1608212818f04e459a80db03961f9436487c504b20aec0638733175e0d043a788370a710d0629382cd800205ac4548135028a2ada063c24f050223c413880c7002d081e49787ee8273015409c85830b1616ec2ee81cb057e0b041218a010bd6103c0f7820707de0b2c166838d0405081e05e86c50f82081a19fc38d048907be23585af0b360d14246413981b60aec1e0813907de25a4207860d08ae085c0f782cd80aa0b2c1d383ef05920f5c122820285970fbc1eb88968407080c4b441b18a4e06c2164c11b148904e623b82bb000204e445580db0aea0b2439840918f4e02441a842c98f821b1452c892f0fcd09760888bbe83df07bc0fa82bf0616072c096824f12fe265a06dc0db057e0b0415e86ab0eba1d8443c8203817a10a428a820281b7036c0d282c7058a2cd43e287a90d9214541ae80bd15ee290c52941a5966a1da206dc1cb0bba036c2e085bf0af215bc23b82bb05921d843ae86ab115618343b3845707de25741ae8a450bca09744608af70cee0692164c56f0af611dc15d8001058a0b1c525835d04ba0fbc09c8a33058717042df820284bb15bc12e838d1156091212ec5c10b7e097452340db8396036c41687030bd2149c560425d828a2b3a06dc2bb058a0b1c06d41e38a2a25a412e84290405036e23b85dd1156183422b851506ba02f42f486eb0002036c09c87c103c62ca452141e38f82078a15cc3ef156109161c58ac90f81084e05e82078a2a0d74101c84315ee290a0f1c7a50d8a210a0d8c1fb03d1069e28681e2834b015c10184d082731ea409c87b8830f1d3c455874c82ef02f428c884302eb10a429585ee827322ac3d2410588ae1baa06dc6d90d921b142ee88aa817b170412e406f801a1ada019cb310dc1000601985950e0a01bc05e80cf05fa14c4497800100c30a3441040018066000417e806f0a62036c05e81a7076602f415382a9049e28d40308213067d03c616c86fe81b724bc09c4001806601bc05e8175037205dc08281490a0227541f88ab90396036c3b082a705521cf42ab8703059a0b2c3bb883700f218f41978001008e190c40380f101f905de0ba807d006505d6019859511f600cc2ca85af027200cc27881770e621cd439b89d516aa05d40e54177817a084c3a441398066165403787ef0b5e01bc3998033017a13c45d787f1134e20dc5aa84b3039504163f28ad50ed1025e1da87a2806724bc2fc806f05fa069427d805515ba00ca037c92f00de2aa40378595122e02f404b81cb0ae60ac44d384bd11bd025e1548207068101be17e8105027201bc0c582b480df05dc17e806f020a04e436b859910d21dbc16480bd012e0b0c15c4097888a061c3d18097063905de0378245027301bc082813900de16640828869017a2bc43b584c115aa1f9a082c1a500de0bf41fb873902ee11141988559088a1e8c2c886d7054a1d544d282bb020905de11480bd106e1c6a082c599088a06c40828097053a05dc50f43f780de09140d243618a22103c19841a5817a06943e886d50ff21ce42758229134e20dc0e5871b054a1d5429189b314a2297c16681690cf612ec2b68369094d069605e85bd034a072c4d38b60834b13fc57884410ea229cc1b0406f80aa01bc3f0805500de02f423b8af10fba165c27b83f70e5e21a43b282c915aa06943ec87df067a2c421fbc5bd0f421ef402a80bd117a11044a685150a4a1d2c53987110ce20a941fb89fd039515ce4d38a41135915660f682b48aaf155c5d6890b0e25155e32d87688a630154298454585522742298c5f90065104e209851d8a62147433a450195721d9a1b5c2fd05710b0e485836a827302f428081cb0586172412189510ede247c3f583b30271140636b859912a2))))) (q (q (q (ReplayFast.packedGroup 6 0x254c01e8039024e165c09c8b2f018d0b2601c87670d8a1f043d282db015205fa15fc3db13ce132209cc7e7175a1daa093c127007a00e409c81af8b2a0b2209cc127007a00e423582bf035e11ac2c183c10b4e00ac2ca846b08ee0f5c1cb813885f316542cb87f8857f11ac0d282b385b6028c2d341a58b2a1dba093c03d0072049c2cb81b7034a2cd44d987331192084e59787f0834b00e40d28b3505b602a43d487c50d9205fa093c5e3007a161c2c183c108d622ac2cd83e5024e00bc304821100da06bc22a41b7966a1fba0d7c58712d903be1d28a8e81a70be43b440c7818e1fa2048c06d12be154c305403d807a04ec15f403d8072024401e88250e2900f60488187007a178c01c82a9039620944c98039104a1b243e287a9044a0c0409a814501de034c2d7886909c6071c3994091830e00f40d78091081e06dc4ae8712836f00f401c810b05021bfc26282128123000402183c105fa033c44281b701220acc29e85370d2611a44e4884905ea245c2aa409185e202420dbc1b7115611ac4c7802f0367257c041848c835f11dc0c38055000200f402185e300720f0415482b106a2090c0d981af074e0fbc4ae8a15042e0bea0d7c477007a178c01c82fd0d8a1f043d2874d167e0c0409a814501de034c08585af0502138c0e3873081df090c0d78295052e074431c86470cfe03bc1e983c886a300e4401873e85f70cfc17d41b3889606dc455898f005e06ca17dc1af0b020a5414b850707f6284a0d7c5cb0b9a06ba17ccbad0fc90bbe20e837885d722ac235898f023e212410882f8848b09041218758807b00f412242c9904a1fca15fc039060909160c385750e72080e01c89b2807b080c59a86c90f8a1ea401c803c8407061c434805500720f041828303025a04d40a2821304060fbc1658969081e105c214889f092211a410b89b304361cac3eb89c2842716bc2358395036d080e4d98730836f0d7c2d941b382be257a01ec305060604d401e418785fa033c06dc5af01b616ca0bfc9030425031e5d6876c807b0d7405e8af68073000401e8039100216540c3813b01ee031c1f783a7000200f401c88010faa1b6417e817f0a220ae43b881b7051e0acc1e489010a76106421587fb0366029c18b88690ec61cea0dbc0010072061c01e88010f120a9c16c8756830f00e4000871d02fe00f440082a9056217d43ab800100721e2415e8771007a0f040678907025a21a407c417f818e0fbc1d38001007a00e4400804315fe17da063c0c70072000401e85951001031e0bf8259030e0fcc0a4800100721ee43ea86d913b207d40634187800200e401e8801008605fc2d98281030e17dc0db81d98eae24bc48b87fb16aa1ffa0dbc511000200e439d803d100214ec3fd899d12d5061e01c8001007a20040bf85b305021cec11485af09c61f5436c840f097e04ec49789170ff61ffc0818933142e2bec5aa831500e207fc172417f8072000401e88010b2a000401c82fd019e16bc2d98129851a03360dc868c80730aec00083c1019e015401c80430b2a2394306854108ae061c1eb83a707de0b2c5228217019a052440b82c90122072c15f83c91202103c20e841107b20914442851109260fbc0b48a8910860ef451e84a103b103360c383ef074e0f5c00082bb0072010c01e83c1019e05fc09682c901220f24207807d01f1024630688e50122277c09482a70f4e0334008894482ff0f040c383ef00020aec01c80430c1a115c1d38055148a0f5c2ca83db01460b2404881cb057e0f2448080dd081e00c41ec824510c2285444283210a2205fc0db807d0e661d3c507853b168a0ef20dbc8e50a1614442ca89c90aea06dc1a0853b13860bac507899d077906de3368381176105fe17e81e5056603dc01081eb00f2087431e40918c1a23942ca824f020e1f4c140817f054e06dc4a284d7012107be17e81ee830f0aec01c803d0782033c164818703960afc16082ef025a04ec0a482ff05f61f94389844b04050bee0a4814511ca1504000804311561b243e286330cee222427181f685df061c0e582c1057e0b2412c82bb00720f0417783f3042e0fcc4f28a19018d0bbe472854100aa0bec36287c10216222414084e309ee13c439887e70fd208a41774341888e14f444242fb91ca15042ca80010086015445586c90f8a042c444828109c613dc48b8733175e1fbc3f882ef893624cc01a8622830f000415d803900860bbc3068457030e0fcc17d866b09650bee01c82bb0002010c1778906830f000415d803900860bbc1538907030d0bbe09d854511560ee2164c2fd007207be067810b1112036e27d828c818f037406b825d00aa031c121830b120e01e419781690446036c51e8653000e0eac0ee85070b01031e000849311a100e602a803d0782033c01c858d0b7617742ed85d9018e28e415f82c1057a090c1b3876f03de1fac1d3895d10c2160420782c9025a080a164c3ef074e00f43da87d10daa0aec48080d7014609c41408739141e0cbc5448637093e0cb20f7c0390bb600f42ec8a390b16160c0f7814907e60b220f7c7f30b5e07bc0ab84490e350b2601e8039018e0af43b7858d05f5080e2ba80f88073080c01e80390c5d080e01e80390ede0d441a0800105760bfc2ba873905de01541d382c90daa1f440a2820311a207fc57d896684070aec01e83410292) (q (ReplayFast.packedGroup 6 0x564148bad0fd1004e176808d0136110c2ce86af0a220204009853300290206221859d070a227c1d083d51586020204dc6af0136222449784fb0321026e221859d068214dc009408d88860ed43d1836306b20bb435785110a7e0a9c158801508d210d435d808d0136055407940158ff62b745c2868d133a1ffa009c365002a004c18c831d07a9078629781eb06e612ea0dbc2830186041a0d9c5410acd06be0bc8792834b08ac10c88428243198433c4081891a0484040410d822204320c5c18b154e27220d1c54b06060c140988af6831711a4424418780021f8c01c86fc82ff0a6c10481e082f305e40bdc92f0f3105e6596859900aa12b40c8894b03da05fc596872502f2139c5c2879a82f3166459684ad032207b40c6817b02f21e7c0c3808f0f39061e1768aa107a217da0bfc5f9030e01340bf84430bee042c2e985d501c20df4440418781360ac40bfcaf10f39051616a829503fa17fa09cc55d11ad04d604a874103121a6208cc3db07b202d41de40d584422bea055cb09123a10044fb8193066e0aec22b8b6481230bc4170880100021e72045c2d102320b6a030c1650192013202cc2c5042a0c0a01ec039019e00f402880910e5e1cac39386a305621bfc09d82a703960184045873101561ccc1f880d50e6a0c2c06e821b045a201c2128825141a210c15d85cb093a144c02c88e481ab024401e805100721cbc2fc853b0b3e2e344e184a5060d02ae15886a50b2a174422183410d5e14dc4578469139206cc21a408b812200f402880390e5e0a9c0e582b10dfe04ec02a80cf0d461cac1eb808b11121ccc271892f0e6a0c2c10d822d104a283427882bb0c3e1cdc4728667093615044ed40618072018439740919552014202cc5410a120a44451863c80a304a439c80510396170c4978b6080a304a439c86a30e4e1cac01e81e50bf20a3c02c825901221cc44978745054a1bfc09d85150bde152c21786750c620c1418580ab00a2035207ec4270bdd024609487390bba016417888ab0e66052412c828f0d461cac2fc803d054a1bfc213830513b203f408d809080b304a402c806185fa033c0304129965a016206dc427111d033627288da80b3016401c85750e5d016601e80390fc21d9406687d9015a108c0e58059007204ec5ce405980721f8412080550fb202b41318bad058e0b1439786c10f7a0c2c06a80790c7a062c02c80030fba194459781a2819b00e43b287a10d821ef406780db0292033418240db8eca0bf43ed846b172e0acc06d40f18a3e1f72055c0f1015620dc07ec21b045a2342078c2c110f20c2c217841b15ed014610d822d11a2045407e801900a1025e2e18634812312142b085ee807b024438f803d01e1024604b89510121025e01e80390e220b643a5409183de0dac01ec039007a024403e872f08a206442e885950bee00e4397859f0a66025c4e14091812200e401e871f12a21d2a048c0910e7224bc39a852d00721cbc093cadd01a7138c46d40918aea00f601e809115521c7a048c03d0b2a024439080d30ed62d5450d876c81a713e44444091807a0bf4067809115520182048c03d13e600e42e880f705fa132c3ed82a905d6072c49387d8807b00f404889f30e79024601e8149060a02443aa803d0e8e1d0c35380cd93b2124c3be409193e600f601c82fd019e0334048812d007a072c069876f153a29ec39e40d381a61fcc470874e81a70af401c80d30e9611144c78bad0e99034e01c88e101a61f8201ec039007a1f843aa80d38b32034a01ec039007a1d9439e8add0a4e138c27c88db0ed500f601c82fd019e049c01e874a824f1774147812710061b243e287a9026a0b1417f85270bde17a4161837703d5049e4018145026a00e417e80cf05760b1417f88ab007a1ef436087d911a60cbc12080ad0ca624bc3ee852d04c607a43bf816f03bd034e56e8a1b09f21ff45aa87f8819b03342cc818681a3089416b8b6f0ac9033601c82fd16860c2a048c0610e5d00f62cc80da8073000401e80390b2a200404882030ee21cec14080cd126e1ffa066c03d000200e42ca88010b2e2cbc3fd4039807a000401c80cd13661cea066c0d1007a0004066877a81a300f400082fd019e1dc40488801021604a4444409180720b6c054803d00021ee43ea86d902fd02062038474807b00f401c8081035e0204093803d0b2a1fac1f783a70072024417c805508ee15d439c822909d6071c4fa830101a204ec5148604812306945d685950fd50206093803d0b1200e459a808101a61ea43e286c90b2e06dc28f8a590e660a04048891505e2031e40681ca81232cd410981b681030154093803d018e04e41d383ef05960bec10b84c3067e020417881cb0b86090c3d983c91402056424e841708520c5c33780a70cce2c62040c3ef074e165c02a85830b120f044bf860d0c16115c237855307b62b2404880a3066e09c42d683a306920d3c19a808106fe265a10bc2fb00aa049c09c82cb07de0e9c01e85970aea2e9c19f821705ea0bc40e587b30792126c207842d0da62c7438c421787de0e9c02a85830782183430584570a82085c15f8a590e6d0afe24d8589057d0bee01e8597007215d4164c9b30e6904e601e85970d8a1f043d287e714b215d439840c7807a049c2c2803913660b241d383ef175a2d1c4b486ad0e421c0c20784fb163a) (ReplayFast.packedGroup 6 0x24ec00a411b90fe005208ac847002903be0d68014815f0cf400a409f89a6005204ec553002902562a78014811713d400a408789e20052037c4ef00290196261855480c7138400a405b89ba0052028c4d9002901362518014808b130c19d401f907e0052009c28b001e003434c80130d721af400f885910de1a841b886d6805b003c0068001007a19f2014c02d00520a1c0e68233001e21ac0c7402b808a1a94007800d00562e2c34c80010cfa246401e806e805700ac44e86b48057003c00686a1005200ac01c869d0516038c0ae809e808b011449786ce808b12b400781b9031900be20b81da802700bc0098b070d5900be009804d005d004e007800d0d320004017800f001a19f434c86ad008a0a0c140806f0d4a004c3d780168027016c03280630072004c4294045805e1654356806500c6016c022808a809b0abc4b94045805a003c01588f700de00e435a827d05d209d2017c6d7008a00bc36386b50d5a0194031805b009a2c1c429404d805200ac00683c1126a027442686ca808b003c00680010cfa013403786d7008a014447080450b86003c03785e90bd60dd43d7805b00ca018c01c885315ba090c02a86ad0d7a007c5068a5114160cbc329863b14e618d428a84310d9e0fe41fd84ed010e160410984a103b9022e4108852809b1ab4016802b050609cc2c488f6805f011436b85c30d5a00bc007800d009a1a84045869900721a74000867d14d61b2c235897c81170154356802f005a00ac13e827304ea164415d82e907d6299c36d404d805e00ac41d40458d5a0194031805b101600ac01687d30db6003c006824f04ee0b840008698802b01342ca8015042a0114026c7fd009a0452043c1b50029013644a8014808b0114026840c808b1e14022804d83ca0054085828b0115011600087ff008a1fc43a9804d0a6e14f40c587c6809b01143f880010ffe174435787df0ea6090c00a80cf00aa1f343d886d10216165447b828b110a0d043b68737081e10dc22582bd04521f1c38c84fd0846097c4778301032a04c409f8963065e18fc329847903ba0f3414a82930b9a021c42183251035005637c80150e6e046c44e879a802b06e400a81150ff9005637c80450fe200543cd80390002004c3ef40158b2a013402287f10fbe2c1c22185af012a0f5c08582870e6e0a8c3c2876d0df2004c1698014812b1f7c3f48ac30766092a026c595113a27043b68737125e16bc3fb8ba7055a1be44fa8241008a01543e687b10da21d4c026852301aa08841918329096a29240e385770afa00d445f80af040101364878752808b011437c80ef009a1db414181ef0ffa025443341ef808a1be40268aad0ed9013610480ef0e6e085c3cd822915461c640f7804d0fbe085c3cd87cd0f621b441b8404d81de1cdc10b879b043608b43fe8209009a103c101422d842e03bc39b879b009a114410dc06b0e31085e10482a30412013420787fd0bde149c14f8752841301342078785041221e43fe4209808a1be42ca878504120856484879a841303bc39b822904121db415e8253056226943a94209808a2ab437c40ef808a225437c4045808a1ff410480ef050e045604a877881df086c3cd4045842a2db409e804d081e01143ef83f3133e03bc1e44045827a0854104827d0eda0a1c39b82fd009a103c3e687b10da2113421d892f0f8e1fdc5d384fd01fe040c1568753044228fc29180d5008a011c0f4811511ce06644d181df0ca628b208ac24100aa24cc57d8a17006a066445f811505ba039c40d4215809a1e6c01c87df08a2085c38c42098412042c3fe42098b6e13ec27b87f7012b147c04a40a1851621aa04ac4ad174e236a026c0950fbe013437c80a100721e6c42d80950fbe0854026c0950fbe01343fe841f0bde147c3bc404d912a1cdc23b80550b2a16cc14485af0f3601342718229110a2a8c2888719131608a44d282bb135e2392101c2a512b21d4a04ac09501321c6444a8737123601ac3cd40958412166404a87850df20fc43f485af07662b0c1a18ad91382080c3cd42098b3208243f48ac3076602543c282030f3608b44e085af04970d0c56c422d812a1e14101891b0f35080e3f480010ffe080c04c871902860c2c114873714560e1c15e876c841308b43cd80010ffe082439b82290706080e37c87af040508b604a878512361be411687fd0b8617a431a851106621fda116c59913821db41578719027a2ac210dc7af0235025604a8753045a1ff410d86f913e603cc3cd82a10e3108b610d86f9012a1d4c151879b029205ac08d421b812a1d4c04c871901e61ff40c187370546140c3cd4095854a1c6404a82a70ffa109c34a888f03121fda04ac2a50e32025437c829f0f36085e539811a842b2cd437c421384860a62104c1b91232080a0fcc221142d047621088188237000401e87fe815f045412e811b04960f14201881081171cdc3a987cd0f621b44067828905061e6c3b6821d125e1fdc5d385231266035451f81e903d627d40f08071003207e401b86270c4a18b432986170c66013c0ef80e7015e04c4163808b0239080e01e86f883fb17ac20985e883df0aa43fe41ed8f3a149c45e879e814f029c18441c9844207aa079c42712b101d625a89f50ace127c03a80b794ba077a04dc26304be045c05b408d853e072a040c5150a960d5c4218af70391))) (q (ReplayFast.packedGroup 6 0xe8c00f420788da007a0fdc46f003d07d6234801e838711ac00f41bf888e007a0bbc3a1003d0586222801e82bb057400f415f82be007a094c44b003d0486221801e822f058400f410f815e016a069c0870b5e16142c380128143028408787d101a604543e440d381a6032c395410f8142041e2ca81ee81a7028404580d30fa221bc14586ed03720a1c3c78001007a1f52069c1b90bc6034c14582870dda1e3c00081290fa9034e0d680a1820e043c39580d301421f22069c0d3071e0e2428f84e50ac5043e08380d3021e2c2c3c784e904522882087c4f715d61f22083c6ed01a6041c2cc85970f7a1f2401c878f15d622743954107871e0e2c02a810713821d842d985af09c60a1c395819d099d041e37680d30f1e00043ea803d125e032c3e440d380aa041c069849b125e1f22083cbc10fa1034e1c5838f098d01d60658800803f034c3cb801f03ea041c03a40d380ea034c3c081078b8618d43f781070bd60d842f440d382421da408b8baf0e661f14364828f0002034c38a89b3061629cc11381110dea234414181ff021d04863e287a90d92045c399807503861c5400f89b51259041e08b8733003e01d43e287a90d9204843c081bf0f2e041c0e18538820f06fc3cb807500aa1f6c01c86f5022e2ebc0bb87f502421e0439987c50f521da414181b7020e1f9405180bd06ba145433786750c3a230433386590d0a19dc10381fb0615081e0df8797022e26cc39941fb874e044416f846500ae0f7c1cf85490625043e57d810e837f04843c0829f003d05de09087810fb6007c0df8176824301d43ed85c3105a048437a81fb022e1ccc31a87ef136a06d43b441fb803e07940fd412180ea1f6c2e1882d0e2a007c01c81208153126c27380a8802702bc1098011002507ee53c879683eb0a7c3c04117822e22743cb4177853e1e5a090c2ab0f2d045e08b82630dea01d4145885909c613e404787ee822f01d43ed8121022e0a6c38a4121968201d208bc2630dea007c0c289ba81a70a9400f404d86d20cac090839e803f013400f87690506034c087c85f0fdd034e3a780750a4e013400f876905062de446d404d803e1d3c37a8207009a01d429380d2809b16bc2db859903ea2ce200fc0750e9e149c00f86f5125e1fbc08b8813117a1f6c3fa8599009a1ccc01e808b0f2e0a1c2d8404d80ea149c586401f819e01d43a78527009a1f143d486c9021e1ccc11081e903d607ec0bb801f058e070c3d5816a803f165c3cb82890b62007c27188d482ef01d43a78527161a1fba087c0750e9e149c02687c50f521b240878225058e0b1405087ef16aa099c3ed81eb061601cc0bb410f8f2e0a2c104810f0fdd082603a8b2f035901be1428940809b1d3c401874f00ea1e5c02687ef0a5a01bc4098797050e06b604585b680df1d3c02687ef00ea1ccc53f808700de2c2c37a406f84822eb40d687e4809b090413581930b2e043c399882700de013402d85b105121bd45d68208853710b42f7426380021fd410bc1b9007907d601c87da83930cdc2634103806e013c316862680eb01d43ed87f3020600e437a81f50e9e225439982170fde0a9c08a8aad03921da210bc0390b2a07bc37a86c90f8a126c273827f00f22ab43b441f580ea1f6c08180390dea1fcc0fa87ef042e2254399421780721bd42ca8aad0ed227ac0f741f58fb600e437a811501421ccc0fa8283068e1da20fac4f710dd07ce144810a82071fcc2ca85b3125e1e5c08186f50fde1b243e28b39050e1ccc2ca81ef00c313ac03041038fde16545af8895138207bc3998a870ed101d63f9807500021e5c2ca821b13821da4081892b0e65040e000879710520b4c57940b7850e085a03ac7f3016e1fd4158871500ea1bd40f285950d921f1410d8889125e138c27d87ef0e6626742888521110a103c156879713a22ebc56581030602071c50b819b00e20b92087c28710d502de3a7821b125e2d543f740758fea246c48c88230f2e1ccc3b481f30e9e07d414782a90e2a222427186c90f8a02dc15d82c7058a23942a080750fde0d1c0374075843a148c454807503d502de10e82410d921f1441381150fde148c13582db147e22a44cd89f50602066408780b683eb1da412082cd104e086a0f9c10b05621c54145873305061da448d87970d921ea43e281c30fe6086c15381c9859a20a20e1c9b3058e0b1404041178dea2d5428f87a90f8a00e404387970b6e0a1c39984eb0ec6088411c81c90976146c2be893303c2105c21683c50cea00d431889e2815309fc03cc19d048201541318829022e235c0e181f500f22f3a030c19d093601541ff888b038202b405483390cd207cc0e1803502d1003600680608533003426f40c9801a0322020c00d008108be006822e831b003418c406d801a0c7a016c00d063900ae00682e6805300344384017801a01b2009ca7707cd003e21688c4801b063427d818d005206340dc800f001a00ac00b8699002600b435b418d801e24bc0c64293898626fa0f1c4c303c5005650d80148523245400a4281938a00520a9c153002909ce254801484cf099c00a425f918e0052129c6190029092e2618ba6845b272c00a421b970a005210bc30d0029085656d8014842729f400a420994d20052101ca5b00290806385801483df245c00a41db8a1e00520d6c6570029063e4a980148317) (q (ReplayFast.packedGroup 6 0x15f41e184b6873f1b9c00086fd07920e941d386f30e0a070c0eb83e504d20a321cec2a7055b16540f7892f0b5e1bdc27d8523133a1b7a131c10b055a010c2ca89c10dc60a1c36f81ef033a13a45bd41bf84c606fc0f84391861a105407580fe850b2a8c36e41bd866e2a0a0d8c2850361043e0dc8259033a0e4408a810f019e06f427587dd1636034c3f343978ff60e5600087988723067410d410f833a13ac08784e31616045437b410f89d6043c000819d022a1e62087c19d021e13ac08a87fa871f169421980b307210e36158804283130624021410f821e067408a410f89d6067408782f903dd0d0e3f385f10ded043e0ce84e3032609640dc810f0f32086c3ee83610dee034c3f38b1f07de02b40f7858512ae016a087c10f0f5a06ec0cc8025158a2a6455189b502d21c5c0e581fd054b0a94021432580721bda087c7ad033a17e40dd84e30326096410d81ef0fba161402d810f066e1f9c58f83a70606145405e835d058e096c1b883de83fb1dfc0fe85c106860c921c5c6f300721f6206cc0af010e046c06c805a871316a4266438793821dba1c2c19d055a2dec0214383807a1b7a0d8c383037e06c21c1ca3902521a4a015c0c30b1209ec5cc8a4f001a00ec015424984920b4c45b43758942065c40742bf86ea0afa046c08d00850a8e2de85e70ac617f420782a2853f0a7c021427793a609da1b1c523054f0a9c02142c386c60b0a155c2ab00850e06156837f96aa010a1bec2ad00850de64e787fa86d7116c55d4119815a046402d426d93e20d02092c409024a0afa0edc2c704c1052e0a5826c82fb16fc2e082dc82a713a44ba412b8b320512021c1530e82010c14381da8087010c42f87508087010c410874a808705f43aa812b06a2010a166c19d07fd054e021815303b71c7c0be892f03b61d420bec043019e16541b58741059a00040a9874b0eae1c7c4978a2f106e1c04228817d11090dae2ca89ed125e1d442ca892b0e3e09ce0f7818b88c2235c2ae899c82570dac3aa859503de04ac1b587550b2a270439e85af0b6609cc095828703161c7a1b5c36b0b6e13ec27b808706f21c7a1b5c12b050e1c7c1b584f7010e0de6575875086d724bc095828704fa0dac39e871f00861a9c030875086d7015439e8043019e086c0f780d30e9616143a683a707de02b41ff8193127e016a0c5c0430d4e0182095c18b02561d0402181530e3e076e06587548257062c25687410002010c06782cd0e96054c38f82ed02560d3a0c5c92f0ea1010e0ed859506d61b840c5874b06fe1d040218379112a1c7c1c085f706fa01ac380437d8dc20df439e88950e3e0dfc3a0836b0eae076c2ca82a90e7e114c21f866d14ae00421c0c6e103b6225438f892f02550dfe37081f303b50df60ed859511ee1b821bcc6e103b616540c5874b112a1c7c353836b0eae010c47b873d06f21d44050812b0bee004413181bf0cd90de64f481da86d71b840ed800103e61d02139c4f70ea1076e0ed875109ee076c590875083b71d54370889501961c7a0c5c6e115ba208c39e8599112a1c7c0c5875512361d0400084f702561d5c4428b8d089a19b41a3801083171b840c5891b0e81062e37088230e7a225438f80cb0ea206061a3811482ff107c4c3417d8be604ac38f86e102a618843a041538002085c3ab412b825617cc0f7412b95661d42008c5f50ba60d8c0a9809503b61824095817f030200440c5817d04e60f841b58121077d0dd61b1806486e72854504837185ce1a0a1b5c405057d05963fc878311c21d420aac16502aa005a1b3c3b700590d960b2811f8412007a08cc19307fd03660c980a307fd035e08f801681670ebc05983da80ff01fc1d3811880ff120c03f847e8153035c05480d886c3021c585435f8a9a159a11bc329046e09fa1acc32306810d56227843d16ed0d461f9841f0a3e230c53a41d990020ab40ec400d92b6030c006886c869f167409085f68547115c1cc82a286870d0c5cf434b96aa021a073c0e701d60d02160c2c1152d075e0e1860c81db236425c401b91ce090c0e381e903d612ec0f0801b03a2008403882c103ae03b414b40e3818609ec0b380e311f20cae01d802b12090b3e2cb859285730cac33082dc829f01541218a3b0be2247c15c8b1b059e02a603b814e814302840544079814201e2030c0a100c107f605081fc869302844ff41a581420692086c0a1021902060508080834702840d14343814214721a0c0a1102101a60508068867f02841dd42238142088a010c0a100410c5e0508316867b028454a433b8142258a19ac0a10c9502e605080b8866302844de432f814218aa192c0a115a5044e0508112863f02841d6431d81422a220a7c0a1029d0c6605088be861b02844214309814219c2182c0a11161075e05081d685ff028452342fb81420d52175c0a10c390b9e050865e82d302840b442e5814218e2170c0a1065d0b7e05083dc85bb028433742d98142187a0a0c0a102810b5e05089a285ab0284420406780ce2012168c20906950b3637080390e81051604385b481070acc04182a28027021c00941198b56046202fc5c90289003602f800c858711dc23942bf88ee11c200fc495003d0ace248801e8547123400f428f892e007a0b2c165003d05460a8801e82ab055400f42858872007a131c437003d059e0b3801e8413) (ReplayFast.packedGroup 6 0x1fac47c832b001904d639c80010f3a0a2402a80870a8e11843b789c10b1200ac56887ea81c7006c082810b000204d40bc879d051216dc14f81cb030e021c39c82430b92015424d854708c21dbc07188550fd5061e00d800102f21e74144888c82f3006c578810a826b006c0858af1026905760ae80f8826b006c000879d051216dc0438b55021704d41cb801b000204144f4879d0b7a13dc44a8115129e1c943ad882d14e207b40854135820a006c14485b7111a138c04384f70e6a04d417c87f91382061a09ac441053e0aac0e5898501f1045e59d80f8821703e41528772820b04d4085810502f2045c14481a310be1fe20d1c28910de208c10d84e309ee061e1c2876a82f304d40bc821a825313ac0944179803600040858135047e05e4411875a82f304140998381070d04d608581050266006c00087e10f261b0c04384f71382151c192410b820a042c3f081830e5d042e00d800102f20a240858105112a1ce2099c5950b321f82082c01b000204143c9801b000204cc57887988267006c00085e303da04d208bc01b000205e2082c2890b6e246c04384f70915006e08b81050036138c099818711361e7a099c8950209045e2cc81330035043e1b38298820b006c39d84eb0ff6138c590401b820a1f8c2cc801b04b2045c08782fd034606e4114828d0b6a235404341a3820a1f8c2cc868d0b5d043e08287e30f3e16642d982870e76043c40080cb0461043e087879e822f24bc08b81050fc6068c39d81d900d61fec1ac839e83b3246c3cf41a3820a24643f1408192060d5c04082c70345045e08287e30b3216bc0ec892f022e1fea0ecc30703b21e7a183c5990b5e006c18384f9022a0d1c39d43078b3216bc3fd868d10020bb41a842b1855603e2082c231020a1bf400d86d9011e20042ca818303de028439d41178a3e1202082c0390f3e0ac407c8105166a1f2a082c2b101f200e43cf87cb00721e7c44e801b056203e401c879f022e033c12c873b060e1fec28f8aeb11d2103c06987ed020a0aca183c73b003604540ce8b7b05550ac611880390f3e043c40082af8a3e0dca064c0c91701079615280f8836b0a8407c410f8bc6043a04cc09901f1024e04980f883130aa407c401b80361cec2ba877080eb0abc07c401b8f720dfc1ce81890dfa00e411481b500361fec4f488010f5e149c53d85c10b7e07ac2f783770611006e1ce837f03121bf40da822901f21ee4275801b00e906d607c81b503ca1fea0dac0f900721f8c1c68801036a0a943c484d5101906d601c87e306aa1294158830683130dfc0da83a10ff603e40c4872c87430dfc0da839f81f207961c68074836b1dc40f28801019606d43fd401b8a46006c3c841e58ee206d4141886f03ca021a1cec37f01f21e7c15588f31002149c3cf880d16750dfe3b8837f10020e741d8879e873b08a44008595106e23dc37e437f8ee2032c3fd859706fe27043cf437f94e606d437e4379853e21e40e54373885a23a21acc7fb09d6148c5bd81e5025212d40c985410932094a072c22101c90a8e1c680f88503045c07c426b8b961e320c0c5770b9a0d6425b40f983021c6c07c810a83b7021c2db41818bc6060414087168303165c42b80f9830216540f780f904d61bfc144870705060d1c381418181f20a2438382830e0609ac37f828103021c5a07cc6dd03b609f438380390e2203e4151826b0dfe24bc38b82810ba20d461a78511067b267410d42a38dba1c1c13587af0dfd0a0613586ff01961c6a0edc1db0502086c388428184d61bfc140871709d6076c38180f90bf21b7438480d30e262eb437589f5074e0fbc2f8825d06e50a0608a81db84d60a340ed826b0dfe0e044ce851f0e3503e638e80f904d61bfc140871b15d6076a140c0010e0e0e040edc92f0e2d03e638e80010e0e09f410d871101f2041c38d40f98dba1c0c38e826b01f2076c1a880af05021c5a07cc0550e0609ac37f80d3022a07bc07c87170b0a0ffc275851f0326094c2a082a284d7223414582870dba1c1c10b80010e39076e3df871283b32004087c59503b101de1358301021e06640e3807705c102d605a81da83fb0cf40fe400f8a5a003a0cfc19f032e1c821b7c6fb00721f82192c76508c21f72030c88b004e018203ec28900f908be3ee83250f3107960f2837882cb07940b2406783ca019a0d3c1e5034d010e1178042856f079443242b58a6e010a158c535008508ce11980428477079411d423d83ca08f2156c53d008506460f28190850b079415b426383ca0ad210fc035043d07c61088064837f070c1594185830a010a0b5c8950e4903e636e80ad0e2501f6064830e802306fc2ca8011010e224a008c6e701ae06fc03e86df03e201ac36f82290002165437486dd05521b94008851101f20dbc29985370dee010c275801a81f3178c07c82b1025a05ac021401185da1bf42fb82b100220dba0f8c21b037f24bc37b837f021609f4373807d0dbe08a406b82b1050904a61108aae81af165413186e700021bf417682ad008604a42fb85370a7a07c40fa860d0c120acc041821101ad04a613186e7000216542d784e302160e743728243125e1bdc02a82ed0d361ba42078129024206fc36e86f109fa0c541cf83a1079a0ca40f784fb09361b7c2c08229038e2bec4ce85cd032e0d240738629020203fc03980368743)))) (q (q (ReplayFast.packedGroup 6 0xaec17681588167020c39280df0f3a2bac0ed80a70dce020c39284eb01be1e7428f837302ba1acc141875b03de16142c388e9081e10a420b82b301b21d8c5ba826508ae1e5418b83c50165037e05386e701061c942ca88f70eb6062c08340a781061c9427580550f161acc06780a70a22147c290879d0b2a0d8c3b980df020e16cc24d828d04fe03c417681190bee2ad43ca40f1866602e607880b8823304d41768161003609a42a081c907d1037e0418725014e147c3ce852309d61e2c1f989f100a60d242588107023212ac2ad80df054504665c882a2814f020c39280a70f3a267408340a781061c943c586b302320ca419181330f2a00be1f784eb00aa00bc4ce8763060a029c18b413382320c84041872509d626743b18087015e12641a6805b0062207208cc0830e4a13ac25d40f985aa0b6c12e80a8810713ec04188890f39020e0418895166a1b9a041c0830aea1d6a041c7050b2a1e74497879915e21c142ca80f9023207943b9892f0f321e7428f85870b06161435988950dce04042f68795081e036409a81510106052c00d4119925e1e6438285950f3a147c2c385830b0a015421688950dce257445e885d0f2a04d42bb80d90266006c27281bc81f324bc3cc87050b0e161427d805516aa03643ca88950dce03e408c4151803607c40b04133826a0f8a07cc0af15d20cdc0578b170f2903de2c1813302c1020e159808301f2005a07ac0f701e903e60a880f882bf057c07c4109821203e20adc15b01f1006e304801a82c3183400d41598c16006a0a9c60f0035053e0fd801a812b025400d414b8aa2006a0a4c2f3003504ee17a801a82670bdc00d409d813a006a096c2e300350496174801a823b0bc400d41138bb2006a087c5dd003502e62be80b88153279405441018072053a01dc03b10c5028601c80a0816b16ac05a40ff86220ae2078c5a106e903a62d0815281bf0fcc08e40c986fa026a059c5ab016500360db800c813700fc3c940739206008c112880303d60c2c163807303fa0cd203fc24100aa0af42e18879115a203413083fb0a4a044a025c42d10ee0c44040403d8e4e0202001c03f00da1b54001876e804b090402a88dd0005008e17e80cf0002006c01e81b9007200fc2cc85b3051a16bc2718229106e0c2c07c812d0292058408781bf056607044d9825103f6064c15d8276803b07d400d4007820201cc07f400581ee0a12001c803057a072c1128aa301f20aa4112803f00460c2c16282c7092607f45518169019203e40e5800100720bf405e80df00060b141638493044a2a8c185816905c2032432988a1000a012c00e83cf079a11f41d48025067d00161708653114203a4197835303bd000e16282c705b218fc3308241044a2a8c15d801b0bba015401c8003000e03a40e7816f03aa05c414e83ff013611e41eb83ed0b0204941e380050736184403f854115da0cb2074c1e903ce14a419740c9866211ec012c5170ad214140f4402390060af40e58225154603e4154806d0f690026011802507fe1aaa002c009000a0ff42e782e505d610740a540598a4e0204185805908c615a201fc92f01d200fc5aa87dc807f041c07487dd0a46000400d82fd0fc2032c397821701161bc4145803f11ea16140c780c901da08f4042894881d303a437887dd01e213ac27940f181d21bc43ee80f10fc204cc0c181ef11ee1cbc1a38764816302c418640f181e2236a074c7dd0002006c3d086c1019e085c1c1822909d6032c3d787e1026617441c680f90276285c4998afb13ea0c0401a81ff057607bc0eb849b133a065c3ec84b70a420c7418f86130572091c0748088829b0da41b684ba826b070c00d4129893e074c1268a4902e606ec0f4411b89d61bda085c10b01f104561b7879c81d71b7c08a86f10dee13ac1b940e3852a0a5c0ee80eb01c504462c38207119d02f637d82250dd20c0c18581110a4e0f0400085150bde0d7405e829b05d60bec20f864d0d1e053402b8b730a9a2d54497822e80db149c571402d805a063418d806d059e1a1c065812881bf095c12a858901be093c35480f7019e0a842d986990b5e0a2c27186730452046c0478687120626cc1858115021a071206fc25704aa063418d80df0253248c33940df8b22095412b85710252032c343818d063624d442f84f70d2e0f9c06f834c8253095412b811b85521afa085c0f7036104160e3873881df1ce45978734818306e40c8400d801a165406081ee81c70bec32a40c18036042c0068b550a8e1654000837d0b660a0c145875b08c21c92028c0010b2a014448486b280a3151c2d085fd06d6000440985130a420d8c29181cb12f6014422f854709ca126c25b8311034a26c42b5405186fa05aa006c10b020a006c071817f0036038c082810b00021e74144800d16aa225439c8087028a16142c380c10fd604a42a08051066e10ca060c0af023608b41f180c10585032601f808b056d003600d810b001a032427d80010f3a0a24119803f0a860732064c0010f3a0a24119808b007e01bc0c280ef01921afa006c01b00021e7414480e3020a042c02a813502b200342da845d0b122b4414f81cb0b922e445c480f90a82080c3ba41598e721dbc11f80010f3a0a240a285850b0e1dbc3da86d501b21fac1d3845d07da10cc0ac8337071e05b410941358036042c09a80e2801b) (q (ReplayFast.packedGroup 6 0x1ce455685950e4216bc12084e3054e072c2118031027e04c4083849b03420cec31f84790b0209ac2e6830d08560c52018c0230dbe2ab400fc721054e29b40e540178e8a0a6a003c01d0106001c06580d0800f020c00e84eb000e019c02c8017104608a43b782ed069e14444d9803f0ac9005e1148259068e0c0c16282c7001227d411381690cf61a442a681f6800f020c04d8007003a00e4065809e800f026c00380670106007402a80a7003e002400e822915f6064c00b401f826a030c4be83e504be0cdc2c5849b00da131a00bc13506ca007401882ed003605841088155002e007c0a88111068a16ba018c76f014207bc04380af00b5001e04d801d0196020c02c801d014e001c14188f70b6e16241148087038e070424d80450062064c25b826f16b20c8409d82d1002d001e02b82290382001c2078419085601dc176859509b6041a03bc9f5045200241d380550f6a1dbc18280a1048202d4332807706e20c4c12d83de800f08a40e08193038e00c44fa8009074e08dc18a83cd06420c445d8820902ee01ec083849b133a067c0cd83630396091424780e70b9a060400380b1011101ee11480090ede028412080b503de021c2c18215013a025400b8a39029e0fd40b08305057601da02bc7eb0d8a16545568767014207ba01bc6270d1600dc02b807b06bd016602c80810e4a008c36f40d18046027e06b86fa8103016404180810046035a040c083003a008c06586fa80b3016400e8081013e02fe39c80b38b2a02b61a585ae813f020c02c8081013e029e275801c813f087400e815d00c707040c9852300c5024e0c481ca8103016404082a30e710206041801d09d6033c040406389d612d44ce849901260a3c1598399026a159c2a080628127042c04a8252810308a40e381c113660c2c0ff810c80cf032c00e40598106026404d8059050616dc033808680db150400d4067965e007202cc01d00b2032c3904059803a032c28f8727101a1c8c08780250e6204d400d816106ca01061088149002d00fe15d80b2804b0e9c28f824100aa236c07684e5064612bc2c080b50b8216fc0be85ef06e2199c1e28313159100760208025003a05bc3fc8287007e1bdc59a88210fb901063cc80230dee00fe44a8025804a05bc3fc801d0e1e010400e816f0ff2015401f802b0dee2cd458387dc805709f40928361121216242c1802b173209bc0b580f5017e083c15f403f80821cd40b787f9004a0074213876b0482016401f86f702e62df459a87e70fba0ecc06985eb033a15dc1c4405982de1fe401280f300390106012801d0e6a01ac3cc401d80ce016400e816f0ff2009413e88210fba10b422088790081019e1ca801c80b3019c02c801c80cf00741ca889d0ed61cd400e839502de1fe42de802500aa20b401f87dd0dee086c16680e9014602b419b80a70fcd010614f8782803b01042ba801c80831dac00e8041113a1e62020c02502de1fe4366802300961bdc48c87dc803b0644020801d160e1f7403287e7074e00940b787f9085a09f409282fd07920fbc4e086f70b12213c5cc8119017e010a032c27d026a16cc2c180f48083007439a802502de1fe40208527044229ec47085bb0f0605e414d85410fba15942718adc80831cd43b5801d007e1bdc02087dd04360b3405180ad01e21f9a020c16f004a1fe44168983130a16ec3f38783026a05c201fc02502de1fe448d829f0fba26143c1401d8e6a1e6401f80230dee05bc3fc8025050623dc41185b70b12160c3ee842d136621e415d878302b20584138826f029e007405d80df013d00fe3cc802502de1fe43d686cd01021daa016c15b023205ac0338205002e0214084828e804b00fc0328799005a1f745838024805b00b4020816f00da1fe2020c02501a2024c140812504f20c3c020814f02c2054c2c6811305260a42068c02501260494016873504fa08844e085b70b12138c53140938f32019601186f7005a00940b787f9050623dc2db858311c2138c3c180d10a820362012c025007f00fc1ca405982de11043fc4025804a1bdc0118064807f00b40b7803e804b0264067876b005a0194012816f0ff21eb43668527044a200c2f482bb058e16ec0ac854100b10096012876a80cb05bc0168799007f06d40b2402d80ca008c37b809900ca00b40b787f9007e107c0f288790f0501961588798805b07943c182b10f32008c00086f70132008c37b816f0ff21eb4016807f0ed623dc14185890b0624142db827104de056405f820f013e019400b804506b608242dc8162805b008c37b816f0ff21eb415d807f0ed623dc2c485830592024c0c2802c82f70894551416f8bc605bc3cc80230dee2ab43b582f907261cd41a3810681c3007407082b282f304b40ac417384b2092c10d80d306861f72031cbb300c505c6096816082df178c17c81ef13821dac2d7870509c60e1439a416d803a03d20b5c12502b1037e0f180de82a3053c577414b84161e1a099c159061e027411d4119824a0c3a00dc135003502362f6808c81eb04940b0405b8b0a016a078c1351069037e07a829c81b304740ac4083810606ba059c54102b1029e1f4845715c204d2041c17b014e020c083879c810702cc041872509d6107c32e40a781061c940538aeb0f39029e2ca80a70dce020c392899d06c61dcc47b875b033a118441487b70a82) (ReplayFast.packedGroup 6 0xe002800d000e000c007842706f1004e0a382ef13e227d417f401187e613ac11b89b905de0c5c3b1400d801a004c00185990022086c00e818b070d00465968738801b000c002801d001e004c3f080110fc2001437d83f30842000c00e8157002a2a7c051800d024a2a02006c7390df61dbc030895d0019005637d815711350046067842100aa225439c8361005600443b74013800e0df4001401189ce222c013823700f1003e00382b10005003606987ea80130fcc272849b0be20bbc4f889f509560b72003c00d000a00740038009001e004427582210a4603cc36a87b50df603940f5804704361f84524851b07e6004a004c003022e007400680070012004404b84eb0442148c0dc80550df604a40f581e903c2041406a81f9043e0744010804f147604ba008c00d06c2000a003c005000e005400880f30e710056003801d0006004439c8523002d004600681ad050e000a003c00d000e00242ca8145000600342ca80b70dbe001413e872116fa00c2003c0030bc600440068006802710844dc826c802307cc39c400d96aa0072004c0750007020c001801302f60012001c0830012004c01180030022003437140038006060c004400d90060af404940098106004c00180230012003448c89510dc5003600982630006001400480830046026c05e828b003a0054006824f023a0a44014804509f600ea00ac52315c61dba004c01d0106008c29182590012017403980148027020c00980030032008c0c180110dc500660418005002600641538bd10395001e145800680330a8c009c0830046000c0098015912a1bea009c0830006001400e80131122026c06d89510dc61ba401980148027007400984e50006001444882670135005603f81ca8027023c00e400380261c940118003003a165405680130e4a001400186df0b2a0a8c0a188f7003d004e0c88083000a01ac15180038006008c04140038026001439c874501fa004c00180990dbd004e041800300ce001437d806b0131000e04d800300260012001c0030106026c002801d00aa032c08a86d50f6a0a0c2758229002a072c0e089b30926282c160819305760b8413a83050146102c22c81a8802b0a0c048824f10e609ba001c0050136004c002809b010626cc00a80130452000c55181e4802b072c537814a80271ce43a28ae2800f022c4374005800e0014007c0b30039001e002837d000d0016003889d003a003c39c8007000a2c1c3b7833d043604e4230400f800a003c56e80ef010d003e00e851f0679001600a8007003a006400787390fc2148c1108005013e055c2d785b703d626742c2858704fa004c3b780fb0fd5001639c8221000e0a242d985890b06006c3b78125173205b40b5826f0176069c091800480371ce4003801d11ae0d82007c019002a001c00e802f003600b43978721001e01941f787308037005400d8018805f096400d80cf005e1cbc077842d12ba00c60698730805f007401784eb03f203945ba82390a36106c07f402f804a007200dc01d0a5a001c00d872f0dbe0dcc1448b78803700742968007133a03ac0b382890b6e16cc271858304720014207812d051e04cc042830e8033005400380190fc2006c3b7812504fa27042db85890b0600c40ab826f02d6010c37d820f00f9006e36a8739000e007412c801b019e018414f81cb01a61fac1d383ef05bd006e00e8739014e1b5400386fb06c2126c13f80788033001c00e8019003600b60128aeb0eca09f40ed402589d60aba00cc0070032006e3978745085a023200cc007003a006412c800900aa13ac28f88e9018a27d4106829f0836072c17388ef14760b840d280351265006600e80070a3e2cbc1b080ea802f06d40634015802a2b7400d834b0039005600a801b000e007400b80250e41005e00a801b000e007400b80250ec9005e00c80150036001c00e80170ede009613e834b0b6d005e067801d0a5a017453f8175010e16dc13e86ab01a6099400b4019802a006c00e802d005e00942758018804b001c36f80250e4100be00386f1004a1d92016c007013e1dbc012c27b11ee160c0164019844214b449988e7035607ac03880190205005600e801b000e0a0400a8739014e08840314015804a007400d852d002a1cbc4ce84eb044207e404384bb043e080402681b2802b007400d852d00ba033c12c800705fa00bc07780d3002a045a017c52d09d603540fc88e90976292410f8199078a03e2012c01b000e00740128739013e2a1c1b04025803a14b401286df0dd21bc408d88e904422a1c25d841712660ca4182851b006d009600e852d000e0d8424d824b0969006e1588006802f00bc3b340158a3e015400a85ed0e621e943628417085213ac25d88ef1476099452489f5078a02a40528340802b01541658100800f00f400b8083000e0074011809f0b32147c0668014802f020c003801d004a00f42ba809b0072027c28f869b026a1b8c406804b0396006c00b403d912a001a012c8950aea0e2c04d80390dc61ba4012809e8063053c07b401b82be047a00bc135021e006c0208160800f00c400e8007017e005c00e80310a5a049a00bc00700b2005c04d4031800e1c9402c80230dbe00c404d882110461c8401e873905da04841a782b5055a03844e1403d8d4600f2018c0070e4a008c36f801d00aa1a8c3938059002e))) (q (ReplayFast.packedGroup 5 0x42007c003002609f400e800f03961724055400d8006004c006800880230024008801d09d6000c005801f027a01540e5824301ba00d402f89ef084a27d41c840118006004c00f800b04fa005c3878b230e7100260008011003e000c003800b0e1e0022008c011002e006c3b74011843600440c5801c8023000c009800706fa000c009801b17161ce2006c27d025500163f0891b0df5000600e800b0782005400280030002020c275801f084200641f9805306220ca44ae8147153e028c532802303960044006827d0c0d008e02a897b05ae26e4111401180060f0400e800b00320fcc00a8005003e04f4210881513ca072c1b180108033000c0008083000e0df400c801f00160054001800101061bec5c887eb0006001c14f81cb0b9209f400e80ab06c1006600f800b07820054002801d09d6015400180230b2a003c0e585c91722207c51183050cca0ce448e81ee801f000c000800f0105003600e800b07e60f0400a800509d6014c19483230622015436a876f0482003410c822b0031007e003801f0005008e00583c1002a00140018001010600743b786fb047e0d8200cc31913ea097403440158032002e00380150016002400580150043000c000808300ce2274397400b80060004041800b051216cc2ca801b0042002c001800101060a242d9859500361ed436a8007053e072c58584e3003a021c24d899d066609fc29080b8803f000400f400b8006000404180070562000c0008083000e0a7c00e81cb004600940e58023000617240008083000e027c02a824314020df400180010106090c00e86d509d6055c00582350edd008e00e8023085a147c2f640238006000404180170043227439c40158006004c00e80150196001c2cc89c10f9e0054139801c801700744fa80030b92015400382d311661edc12488ef014a065400580e30a420c9c106814d00920dea00ac003002a008400087248043007400a800706fa1ce428f829f101a1c8a00ac003113a004e0008082801f001c14f400981921f82002c01500060004041801d001e1c9c39c872f0dbe16542d981ef000a151c004400f800600040418287002a005c3f086fb07e6004c09e842117221fac00788f4803f0ac40414015802a006e00e851f117a000a00cc41f129a000a00bc007000600041be8082802b000c0008083000e007400a8739002e0d8200ac015000600041b08082802f014414f88b4802b13ec00180010106001c119801d0a8601ba009c0830562001e00380c100060004041801d113a02fa007c587151d001613e8004801b0fcc0298329038206640ca8013026e0502003c01d10fa000a002c2870e41) (q (ReplayFast.packedGroup 1 0xc0098007146e000401080058006004c003837d001a00240018013000200745978004801300240018013001a001c005801b0daa003c3f583f1053e) (ReplayFast.packedGroup 0 0x4978003000e004c1be800100361ed2000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2304816 : (runProg 6 (evenMask 217) (s2304816,get4 s2304816 0) p2304816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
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
  intro h26 h28 h56 h58 h60 h64 h74 h82 h94 h100 h108 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2304816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4167,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),(R u37 Z2296 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u124 Z1429 124),(R Z2457 u176 176),Z3749⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u37 Z2710 37),Z3961⟩,⟨(R u65 Z854 65),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4058⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z1195 56),Z2342,Z3327⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1529 94),(R u57 Z2503 57),Z3898⟩,⟨(R u71 Z740 71),Z1712,(R u56 Z2765 56),Z3982⟩,⟨Z935,(R u100 Z2048 100),(R u57 Z3010 57),Z4085⟩⟩,⟨⟨(R Z188 u66 66),(R u57 (R u26 Z1239 26) 57),Z2366,Z3427⟩,⟨Z526,Z1556,Z2588,Z3921⟩,⟨Z773,(R u100 Z1845 100),Z2806,Z4002⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2117,(R u57 Z3111 57),Z4116⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1364 u28 28) u155 155),Z2394,Z3635⟩,⟨(R u74 Z584 74),Z1580,(R Z2646 u123 123),Z3941⟩,⟨Z800,(R u101 Z1899 101),(R u56 Z2875 56),Z4039⟩,⟨(R Z1070 u69 69),Z2207,(R u121 Z3150 121),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u71 Z1169 71),(R u101 Z2317 101),(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z410 u10 10) u137 137),(R u124 Z1439 124),(R (R Z2461 u64 64) u176 176),Z3757⟩,⟨(R u94 (R u74 Z697 74) 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2722 u181 181),Z3966⟩,⟨(R u82 Z897 82),(R u37 (R u7 Z1962 7) 37),(R u121 Z2934 121),Z4064⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1200 56),Z2346,Z3353⟩,⟨Z499,(R u94 Z1536 94),(R u121 Z2525 121),Z3902⟩,⟨(R u71 Z749 71),Z1732,(R u56 Z2769 56),Z3986⟩,⟨Z947,(R u57 Z2070 57),(R u57 Z3014 57),Z4089⟩⟩,⟨⟨Z265,(R u57 Z1248 57),Z2370,Z3449⟩,⟨Z538,Z1560,(R Z2616 u179 179),Z3925⟩,⟨Z777,(R (R u100 Z1865 100) u108 108),(R u56 Z2813 56),Z4007⟩,⟨Z1004,(R (R (R Z2140 u10 10) u58 58) u170 170),(R u57 Z3118 57),Z4120⟩⟩,⟨⟨(R u71 Z331 71),Z1373,Z2411,Z3651⟩,⟨Z606,Z1586,(R u56 Z2654 56),Z3946⟩,⟨Z804,(R u37 Z1906 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4043⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R Z2221 u108 108) u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1175 71),Z2330,(R Z3263 u123 123)⟩,⟨(R u65 Z431 65),Z1461,(R (R Z2484 u108 108) u128 128),Z3825⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),Z2753,Z3971⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121),Z4069⟩⟩,⟨⟨Z141,Z1213,Z2351,Z3380⟩,⟨Z506,(R u94 Z1546 94),Z2547,Z3908⟩,⟨Z761,(R u100 Z1752 100),Z2773,Z3991⟩,⟨Z958,(R u57 Z2083 57),(R (R u124 (R Z3100 u123 123) 124) u128 128),Z4093⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1276 121),Z2374,Z3505⟩,⟨Z551,Z1565,(R Z2620 u179 179),Z3929⟩,⟨Z788,(R (R u100 Z1870 100) u108 108),Z2847,Z4011⟩,⟨Z1025,(R u74 Z2150 74),(R u121 Z3132 121),Z4128⟩⟩,⟨⟨(R u7 Z335 7),(R Z1390 u123 123),Z2430,Z3666⟩,⟨(R Z625 u5 5),Z1592,(R u124 (R u100 Z2681 100) 124),Z3951⟩,⟨(R u1 Z830 1),(R u37 Z1911 37),(R u57 Z2920 57),Z4049⟩,⟨(R u7 Z1132 7),Z2230,(R u94 Z3193 94),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u56 Z1189 56),Z2336,Z3321⟩,⟨(R u74 Z479 74),(R (R Z1472 u30 30) u157 157),Z2488,Z3870⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),Z2758,Z3975⟩,⟨Z922,Z2011,(R u124 (R u121 Z2975 121) 124),Z4073⟩⟩,⟨⟨(R Z164 u36 36),Z1225,Z2359,Z3386⟩,⟨Z519,(R u94 (R Z1552 u90 90) 94),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3913⟩,⟨Z768,(R Z1787 u36 36),Z2796,Z3997⟩,⟨Z970,(R u121 Z2102 121),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z4101⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1341,Z2383,Z3612⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1571,(R Z2641 u123 123),Z3937⟩,⟨Z795,(R u101 Z1891 101),(R u56 Z2860 56),Z4034⟩,⟨Z1041,(R Z2191 u171 171),(R u121 Z3142 121),Z4132⟩⟩,⟨⟨(R u7 Z340 7),Z1425,Z2439,Z3691⟩,⟨Z654,Z1600,(R u124 Z2688 124),Z3955⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1915 37),(R u57 Z2924 57),Z4054⟩,⟨(R u7 Z1141 7),(R u37 Z2281 37),Z3211,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1149 7),(R Z2299 u173 173),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z369 71),(R u124 Z1430 124),(R (R Z2458 u64 64) u176 176),Z3752⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u37 Z2712 37),Z3963⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R u121 Z2931 121),Z4059⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1196,Z2343,Z3328⟩,⟨Z493,(R u94 Z1530 94),(R u121 Z2516 121),Z3899⟩,⟨(R u71 Z742 71),Z1729,(R u56 Z2766 56),Z3983⟩,⟨Z940,(R u100 Z2055 100),(R u57 Z3011 57),Z4086⟩⟩,⟨⟨Z247,(R u57 (R u26 Z1242 26) 57),Z2367,Z3443⟩,⟨Z529,Z1557,Z2594,Z3922⟩,⟨Z774,(R u100 Z1847 100),(R u56 Z2807 56),Z4003⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2119,(R u57 Z3112 57),Z4117⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1365 u28 28) u155 155),Z2404,Z3641⟩,⟨(R Z597 u108 108),Z1583,Z2647,Z3943⟩,⟨Z801,(R u101 Z1901 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4040⟩,⟨(R Z1072 u69 69),(R (R Z2217 u108 108) u123 123),Z3158,Z4139⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1171 71),(R u101 Z2320 101),(R (R Z3259 u123 123) u128 128)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u124 Z1440 124),Z2463,Z3820⟩,⟨Z705,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u101 Z2729 101),Z3967⟩,⟨(R u82 Z903 82),(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),Z4065⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1201 56),Z2347,Z3372⟩,⟨Z500,(R u94 Z1540 94),(R u121 Z2529 121),Z3905⟩,⟨(R u71 Z751 71),(R Z1734 u36 36),Z2770,Z3988⟩,⟨Z948,(R u57 Z2074 57),(R u57 Z3015 57),Z4090⟩⟩,⟨⟨Z266,(R u57 Z1251 57),Z2371,Z3469⟩,⟨Z540,Z1562,(R Z2617 u179 179),Z3926⟩,⟨Z778,(R (R u100 Z1866 100) u108 108),(R u56 Z2815 56),Z4008⟩,⟨(R u82 Z1011 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u57 Z3123 57),Z4121⟩⟩,⟨⟨(R u71 Z332 71),Z1375,Z2414,Z3661⟩,⟨Z609,Z1588,(R u56 Z2660 56),Z3947⟩,⟨Z805,(R u37 Z1907 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4044⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R Z2222 u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2332,Z3317⟩,⟨(R u74 Z467 74),(R (R Z1468 u30 30) u157 157),(R Z2485 u128 128),Z3854⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2754 56),Z3972⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u123 123),Z4070⟩⟩,⟨⟨Z155,Z1219,Z2353,Z3382⟩,⟨Z509,(R u94 (R Z1547 u90 90) 94),(R (R Z2562 u58 58) u178 178),Z3909⟩,⟨Z762,Z1755,Z2784,Z3992⟩,⟨Z961,(R u121 Z2093 121),(R (R u124 (R (R Z3101 u108 108) u123 123) 124) u128 128),Z4094⟩⟩,⟨⟨Z289,(R u121 Z1277 121),Z2375,Z3519⟩,⟨Z564,Z1566,Z2627,Z3930⟩,⟨Z790,(R u37 Z1876 37),Z2850,Z4012⟩,⟨Z1028,(R u74 Z2152 74),(R u121 Z3136 121),Z4129⟩⟩,⟨⟨(R u7 Z336 7),(R Z1391 u123 123),Z2432,Z3668⟩,⟨(R Z646 u69 69),Z1595,(R u124 Z2682 124),Z3952⟩,⟨(R (R Z833 u18 18) u145 145),(R u37 Z1912 37),(R u57 Z2921 57),Z4050⟩,⟨(R u7 Z1135 7),Z2236,(R u94 Z3202 94),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u56 Z1191 56),Z2339,Z3322⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1475 94),(R u57 Z2490 57),Z3895⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1698 65) 101),Z2760,Z3978⟩,⟨Z924,(R u56 Z2025 56),(R u121 Z2977 121),Z4074⟩⟩,⟨⟨(R u100 Z185 100),(R Z1231 u120 120),Z2361,Z3388⟩,⟨Z522,Z1553,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3914⟩,⟨Z770,(R Z1788 u36 36),Z2797,Z3998⟩,⟨Z977,(R u121 Z2106 121),Z3105,Z4102⟩⟩,⟨⟨(R u71 Z319 71),Z1358,Z2385,Z3613⟩,⟨(R (R Z571 u28 28) u140 140),Z1572,(R Z2642 u123 123),Z3938⟩,⟨Z796,(R u101 Z1892 101),(R u56 Z2862 56),Z4035⟩,⟨(R Z1044 u5 5),(R Z2193 u171 171),(R u121 Z3143 121),Z4133⟩⟩,⟨⟨(R u7 Z341 7),Z1426,Z2450,Z3696⟩,⟨Z667,Z1603,(R u124 (R u100 Z2693 100) 124),Z3958⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z1931 u166 166),(R u57 Z2925 57),Z4055⟩,⟨(R u7 Z1143 7),(R u37 Z2285 37),Z3231,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u71 Z1165 71),(R u101 Z2304 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z370 71),Z1437,(R (R Z2459 u64 64) u176 176),Z3754⟩,⟨(R u94 (R u74 Z684 74) 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u37 Z2716 37),Z3964⟩,⟨(R u82 Z891 82),(R u101 Z1937 101),(R u121 Z2932 121),Z4060⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u56 Z1197 56),Z2344,Z3351⟩,⟨Z496,(R u94 Z1534 94),(R u121 Z2519 121),Z3900⟩,⟨(R u71 Z746 71),Z1730,(R u56 Z2767 56),Z3984⟩,⟨Z943,Z2064,(R u57 Z3012 57),Z4087⟩⟩,⟨⟨Z261,(R u57 (R u26 Z1244 26) 57),Z2368,Z3445⟩,⟨Z531,Z1558,Z2612,Z3923⟩,⟨Z775,(R u100 Z1850 100),(R u56 Z2808 56),Z4004⟩,⟨(R (R Z995 u28 28) u148 148),Z2128,(R u57 Z3116 57),Z4118⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1366 u28 28) u155 155),Z2406,Z3644⟩,⟨Z602,Z1584,(R u56 Z2648 56),Z3944⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4041⟩,⟨Z1076,(R (R Z2219 u108 108) u123 123),Z3166,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1172 71),Z2325,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1441 u90 90),(R (R Z2482 u108 108) u128 128),Z3823⟩,⟨(R u7 Z707 7),(R u94 Z1644 94),(R u101 Z2742 101),Z3969⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1202 56),Z2348,Z3373⟩,⟨Z503,(R u94 Z1541 94),Z2541,Z3906⟩,⟨Z758,(R Z1735 u36 36),Z2771,Z3989⟩,⟨Z950,(R u57 Z2076 57),(R u124 Z3093 124),Z4091⟩⟩,⟨⟨Z267,(R u57 Z1253 57),Z2372,Z3472⟩,⟨Z541,Z1563,(R Z2618 u179 179),Z3927⟩,⟨Z780,(R (R u100 Z1868 100) u108 108),Z2832,Z4009⟩,⟨Z1021,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u57 Z3124 57),Z4122⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1388,Z2415,Z3663⟩,⟨Z615,Z1589,(R u124 Z2675 124),Z3949⟩,⟨Z811,(R u37 Z1908 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4045⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2224,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1184,Z2333,Z3318⟩,⟨(R u74 Z470 74),(R (R Z1469 u30 30) u157 157),(R (R Z2486 u108 108) u128 128),Z3866⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1677 1) 37),(R u56 Z2755 56),Z3973⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R u124 (R u121 Z2973 121) 124),Z4071⟩⟩,⟨⟨Z158,Z1220,Z2356,Z3384⟩,⟨Z512,(R u94 (R Z1548 u90 90) 94),(R (R (R Z2563 u18 18) u58 58) u178 178),Z3910⟩,⟨Z764,(R Z1763 u66 66),Z2786,Z3993⟩,⟨Z964,(R u121 Z2096 121),(R u124 (R (R Z3102 u108 108) u123 123) 124),Z4099⟩⟩,⟨⟨Z293,(R u121 Z1279 121),Z2380,Z3524⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1568,Z2630,Z3935⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120),Z4015⟩,⟨Z1030,(R Z2164 u108 108),(R u121 Z3137 121),Z4130⟩⟩,⟨⟨(R u7 Z338 7),(R Z1392 u123 123),Z2434,Z3670⟩,⟨(R Z647 u69 69),Z1597,(R u100 Z2683 100),Z3953⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1913 37),(R u57 Z2922 57),Z4051⟩,⟨(R u7 Z1137 7),Z2276,(R u94 Z3204 94),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1193,Z2340,Z3324⟩,⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z1499,(R u57 Z2493 57),Z3896⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1703 65) 101),Z2762,Z3979⟩,⟨Z926,(R u56 Z2031 56),(R u121 Z2978 121),Z4077⟩⟩,⟨⟨(R u100 Z186 100),(R Z1232 u120 120),Z2362,Z3390⟩,⟨Z523,Z1554,Z2568,Z3919⟩,⟨Z771,(R u100 Z1799 100),Z2799,Z4000⟩,⟨Z980,(R u121 Z2109 121),(R u57 Z3106 57),Z4114⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1362 u28 28) u155 155),Z2388,Z3632⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1577,(R Z2644 u123 123),Z3939⟩,⟨Z797,(R u101 Z1895 101),(R u56 Z2863 56),Z4036⟩,⟨(R Z1046 u5 5),(R Z2194 u171 171),(R u121 Z3144 121),Z4134⟩⟩,⟨⟨(R u7 Z342 7),(R u124 Z1427 124),Z2453,Z3743⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z1606,Z2700,Z3959⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R u57 Z2926 57),Z4056⟩,⟨(R u7 Z1145 7),(R u37 Z2290 37),(R (R Z3232 u64 64) u191 191),Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1167 71),(R u101 Z2313 101),(R Z3237 u191 191)⟩,⟨(R u1 Z398 1),(R u124 Z1438 124),(R (R Z2460 u64 64) u176 176),Z3756⟩,⟨(R u94 (R u74 Z690 74) 94),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u37 Z2719 37),Z3965⟩,⟨(R u82 Z894 82),Z1957,(R u121 Z2933 121),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1199,Z2345,Z3352⟩,⟨Z497,(R u94 Z1535 94),(R u121 Z2523 121),Z3901⟩,⟨(R u71 Z748 71),Z1731,(R u56 Z2768 56),Z3985⟩,⟨Z945,(R u57 Z2067 57),(R u57 Z3013 57),Z4088⟩⟩,⟨⟨Z264,(R u57 (R u26 Z1245 26) 57),Z2369,Z3446⟩,⟨Z535,Z1559,(R Z2615 u179 179),Z3924⟩,⟨Z776,(R u100 Z1854 100),(R u56 Z2811 56),Z4006⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R (R Z2138 u58 58) u170 170),(R u57 Z3117 57),Z4119⟩⟩,⟨⟨(R u71 Z330 71),Z1372,Z2408,Z3645⟩,⟨Z605,Z1585,Z2651,Z3945⟩,⟨Z803,Z1905,(R (R u56 Z2882 56) u184 184),Z4042⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R Z2220 u108 108) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1174 71),Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z424 65),Z1447,(R Z2483 u108 108),Z3824⟩,⟨(R u7 Z710 7),(R Z1657 u128 128),Z2748,Z3970⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121),Z4068⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1210,Z2349,Z3375⟩,⟨Z505,(R u94 Z1542 94),Z2544,Z3907⟩,⟨Z759,(R u100 Z1749 100),Z2772,Z3990⟩,⟨Z952,(R u57 Z2080 57),(R (R u124 (R (R Z3099 u108 108) u123 123) 124) u128 128),Z4092⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1274 121),Z2373,Z3501⟩,⟨Z546,Z1564,(R Z2619 u179 179),Z3928⟩,⟨Z782,(R (R u100 Z1869 100) u108 108),Z2843,Z4010⟩,⟨Z1023,(R (R (R Z2143 u10 10) u58 58) u170 170),Z3129,Z4123⟩⟩,⟨⟨Z334,(R Z1389 u123 123),Z2418,Z3665⟩,⟨(R Z621 u5 5),Z1590,(R u100 Z2676 100),Z3950⟩,⟨(R u1 Z823 1),(R u37 Z1910 37),(R u57 Z2919 57),Z4048⟩,⟨Z1129,Z2227,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4147⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1187,Z2335,Z3319⟩,⟨(R u74 Z473 74),(R (R Z1470 u30 30) u157 157),(R (R Z2487 u108 108) u128 128),Z3868⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u56 Z2757 56),Z3974⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),(R u124 (R u121 Z2974 121) 124),Z4072⟩⟩,⟨⟨(R Z163 u36 36),Z1222,Z2358,Z3385⟩,⟨Z515,(R u94 (R Z1551 u90 90) 94),(R (R (R Z2565 u18 18) u58 58) u178 178),Z3912⟩,⟨Z765,Z1765,Z2788,Z3994⟩,⟨Z966,(R u121 Z2100 121),(R (R u124 (R (R Z3103 u108 108) u123 123) 124) u128 128),Z4100⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1280 121),Z2382,Z3610⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1569,Z2633,Z3936⟩,⟨Z794,(R u101 Z1889 101),(R Z2856 u120 120),Z4016⟩,⟨Z1032,Z2170,(R u121 Z3138 121),Z4131⟩⟩,⟨⟨(R u7 Z339 7),(R Z1393 u123 123),Z2435,Z3689⟩,⟨Z652,Z1598,(R u124 (R u100 Z2687 100) 124),Z3954⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1914 37),(R u57 Z2923 57),Z4052⟩,⟨(R u7 Z1139 7),(R u37 Z2278 37),(R Z3205 u128 128),Z4153⟩⟩⟩,⟨⟨⟨Z88,Z1194,Z2341,Z3325⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1528 94),(R u57 Z2497 57),Z3897⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3980⟩,⟨Z932,(R Z2033 u36 36),(R u121 Z2980 121),Z4078⟩⟩,⟨⟨(R u100 Z187 100),Z1235,Z2365,Z3425⟩,⟨Z525,Z1555,Z2570,Z3920⟩,⟨Z772,Z1817,(R Z2802 u120 120),Z4001⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2112,(R u57 Z3110 57),Z4115⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1363 u28 28) u155 155),Z2392,Z3633⟩,⟨Z580,Z1579,(R Z2645 u123 123),Z3940⟩,⟨Z799,(R u101 Z1896 101),(R u56 Z2869 56),Z4037⟩,⟨(R Z1049 u5 5),(R Z2196 u171 171),(R u121 Z3149 121),Z4135⟩⟩,⟨⟨(R u7 Z343 7),Z1428,(R (R Z2456 u64 64) u176 176),Z3746⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1614,(R u37 Z2703 37),Z3960⟩,⟨(R u65 Z853 65),(R u101 Z1933 101),(R u57 Z2928 57),Z4057⟩,⟨(R u7 Z1146 7),(R u37 Z2291 37),(R (R Z3233 u64 64) u191 191),Z4161⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2304816 ok2304816)
