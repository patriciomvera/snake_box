import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (lf 286739) (lf 1062946280693907620) (lf 139103322218701) (lf 3457381)) (node (lf 1187857) (lf 100617327796375) (lf 15906726059) (lf 14228185172)) (node (lf 32437539397651) (lf 14295867589) (lf 16980598971) (lf 123157382692916)) (node (lf 15100813465) (lf 14698602707) (lf 3178785) (lf 139652204838996))) (node (node (lf 13221601413) (lf 11745452199) (lf 69825498701911) (lf 3408241)) (node (lf 46731190509587) (lf 855786745484361882) (lf 138554371817676) (lf 102264782405656)) (node (lf 88521223397525) (lf 1679555) (lf 140754468946140) (lf 12214796342)) (node (lf 55528894275589) (lf 990909030104334484) (lf 3522869) (lf 983140))) (node (node (lf 9731907717) (lf 1450129) (lf 1585320401457250336) (lf 3187075)) (node (lf 117108525670533) (lf 17114325179) (lf 131407344681134) (lf 102265050841116)) (node (lf 6375596059) (lf 15906513101) (lf 17249067233) (lf 1695939)) (node (lf 12282355879) (lf 119311441764505) (lf 3342663) (lf 12282355879))) (node (node (lf 112710479126669) (lf 29140480991253) (lf 59930162274341) (lf 10201653272)) (node (lf 819742003801809030) (lf 140750240481440) (lf 2056371) (lf 13892943916)) (node (lf 53328528793625) (lf 53331750395921) (lf 3547567) (lf 15034081376)) (node (lf 102816082665643) (lf 16846119067) (lf 3490133) (lf 102816082665643)))) (node (node (node (lf 1597573) (lf 1062946280693858444) (lf 139103053717661) (lf 3424615)) (node (lf 5436219409) (lf 104465887019158) (lf 1941613) (lf 835591)) (node (lf 10404369013426501148690) (lf 12027664488512300269574) (lf 16846250171) (lf 12080578612)) (node (lf 2617548835) (lf 51132995510293) (lf 3195179) (lf 14362214486))) (node (node (lf 7231862348606289805445) (lf 8781505959783715651750) (lf 105785658223678075989245982) (lf 3359091)) (node (lf 29138736029701) (lf 1126002723126591642) (lf 138554371571884) (lf 116558433779736)) (node (lf 88521223348365) (lf 1925327) (lf 1720444884832075870) (lf 13087752250)) (node (lf 99517413499043) (lf 1540282755446358086) (lf 3440955) (lf 983142))) (node (node (lf 10268844169) (lf 3557187619) (lf 141302345474209) (lf 3416479)) (node (lf 954848893111279748) (lf 17114325167) (lf 1657386792662171728) (lf 123155772080156)) (node (lf 10805829787) (lf 14832738445) (lf 3187075) (lf 14362894422)) (node (lf 11879637129) (lf 15101272277) (lf 3260747) (lf 11879637129))) (node (node (lf 918828892453707908) (lf 12148162708) (lf 1603340847750348836) (lf 12080021511)) (node (lf 2214797335) (lf 581699) (lf 2056315) (lf 11543543852)) (node (lf 10625473221738958618640) (lf 15101206733) (lf 3162383) (lf 1695846)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3359067) (lf 1053937981860438178)))) (node (node (node (lf 4630585349) (lf 7449485359) (lf 9298167940976811344028) (lf 3391851)) (node (lf 14027071633) (lf 8120623157) (lf 62129722662989) (lf 1106040)) (node (lf 119857371906203) (lf 1712325) (lf 208915598884972) (lf 12214362166)) (node (lf 12013854883) (lf 12544200348022960848916) (lf 3178801) (lf 15033204832))) (node (node (lf 319495) (lf 1369121227842879504) (lf 9371950412022486253726) (lf 3252619)) (node (lf 46732801122309) (lf 69823216705591) (lf 69826572574823) (lf 10201382936)) (node (lf 990879889489084564) (lf 1053962173398220994) (lf 14093884496544365527102) (lf 117660227125306)) (node (lf 99517413499013) (lf 122610110881943) (lf 3178821) (lf 16912449648))) (node (node (lf 1155085) (lf 3959840803) (lf 9445746397715736690848) (lf 3539325)) (node (lf 1237015) (lf 140200551866543) (lf 1007715) (lf 10469965852)) (node (lf 10671579287) (lf 778319) (lf 3285391) (lf 1597542)) (node (lf 1400875) (lf 6376087579) (lf 3244369) (lf 1400875))) (node (node (lf 1302673) (lf 1499191) (lf 1612345298024710182) (lf 12482723847)) (node (lf 119307817394327) (lf 1630403) (lf 8523833451) (lf 100067638165556)) (node (lf 123705863954585) (lf 1728595) (lf 3326223) (lf 16913129596)) (node (lf 26941055131685) (lf 53332555702301) (lf 3375457) (lf 26941055131685)))) (node (node (node (lf 10000343173) (lf 7449600047) (lf 1826911) (lf 3285391)) (node (lf 1220629) (lf 11585104751532957909034) (lf 68726792429613) (lf 85772107743256)) (node (lf 15944730714125) (lf 972891882010476680) (lf 141304224768221) (lf 123157516910646)) (node (lf 55528357404707) (lf 121510330671253) (lf 3391797) (lf 138553498501216))) (node (node (lf 1368199) (lf 1450159) (lf 53332689952801) (lf 3449251)) (node (lf 99516071190661) (lf 69823216672799) (lf 69826438291503) (lf 139648178307096)) (node (lf 1302559) (lf 7315529805) (lf 1153061709118423230) (lf 12483166266)) (node (lf 56628540203047) (lf 972895731106496662) (lf 3211591) (lf 139654889193596))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 6778806307) (lf 3441023)) (node (lf 100615985504407) (lf 17248428193) (lf 811059) (lf 100067101294636)) (node (lf 14966579351) (lf 1827023) (lf 3416479) (lf 16912449603)) (node (lf 58826892337187) (lf 16846135515) (lf 3375445) (lf 58826892337187))) (node (node (lf 1433759) (lf 34638307581975) (lf 109412288176133265261609002) (lf 1597575)) (node (lf 972865490711134344) (lf 55531042086981) (lf 8255135803) (lf 12080242740)) (node (lf 123705863938201) (lf 6107619411) (lf 3244315) (lf 14227914836)) (node (lf 97318390292645) (lf 139103053766869) (lf 3514795) (lf 97318390292645))))) (node (node (node (node (lf 9518817198302440767492) (lf 8707655931444491223180) (lf 139103322218653) (lf 3539301)) (node (lf 3288473613) (lf 105015642742935) (lf 16846282987) (lf 14362402902)) (node (lf 50031738724379) (lf 14295801989) (lf 17114816747) (lf 12080414772)) (node (lf 15100813457) (lf 981902380739748034) (lf 3309861) (lf 123159664394326))) (node (node (lf 11074183301) (lf 12819226795) (lf 53332690001951) (lf 3441009)) (node (lf 46732801122323) (lf 1126004372998078634) (lf 138554371817644) (lf 10201096216)) (node (lf 88521223397517) (lf 1794253) (lf 139105000063196) (lf 138550679928886)) (node (lf 10773132750418740527108) (lf 990910679573102740) (lf 3359031) (lf 16912449636))) (node (node (lf 10268778629) (lf 1466419) (lf 1585320401323032608) (lf 3219847)) (node (lf 117110136348821) (lf 12819292335) (lf 62129856946257) (lf 13087506460)) (node (lf 4228112407) (lf 15906480325) (lf 17249050849) (lf 14227767363)) (node (lf 819750800901554310) (lf 15101272279) (lf 3162443) (lf 819750800901554310))) (node (node (lf 95118293049477) (lf 3557072917) (lf 1603340847750594628) (lf 10470088732)) (node (lf 963857191877664902) (lf 17181311136) (lf 1728691) (lf 116559775957036)) (node (lf 53328528777241) (lf 62128917192721) (lf 3383707) (lf 819279)) (node (lf 129204361732267) (lf 1810525) (lf 3359063) (lf 129204361732267)))) (node (node (node (lf 1335431) (lf 1433647) (lf 139103053652125) (lf 3457383)) (node (lf 82209907429036952849055752) (lf 100617260679318) (lf 62129722712165) (lf 1106022)) (node (lf 102815008792731) (lf 12027736546106338197510) (lf 16846119099) (lf 138550545711156)) (node (lf 11476967587) (lf 1531274456545771588) (lf 3309867) (lf 14362280022))) (node (node (lf 1105927) (lf 1450033) (lf 140202833862815) (lf 3391859)) (node (lf 46732801155093) (lf 9224227823600260169882) (lf 1957999) (lf 117657945423896)) (node (lf 121506840682637) (lf 1794243) (lf 1720444884832075838) (lf 12482895930)) (node (lf 12148121765) (lf 1540282755446358038) (lf 3522875) (lf 16912449638))) (node (node (lf 10268844169) (lf 3557187603) (lf 8302034753247350751392) (lf 3441021)) (node (lf 954862087519273109) (lf 17114325151) (lf 1657386792662171696) (lf 10469802012)) (node (lf 10805829783) (lf 15906480269) (lf 3195139) (lf 15033983072)) (node (lf 1450151) (lf 123709622493337) (lf 3342667) (lf 1450151))) (node (node (lf 385041) (lf 99517749035156) (lf 61029808365639) (lf 12080701492)) (node (lf 10330320810210796666888) (lf 680003) (lf 8523849851) (lf 11543560236)) (node (lf 88521357631641) (lf 14027432081) (lf 3211535) (lf 1695856)) (node (lf 1053944578930204834) (lf 53332555767885) (lf 3162463) (lf 1053944578930204834)))) (node (node (node (lf 4630683653) (lf 7449468971) (lf 9298167940976811278492) (lf 3441003)) (node (lf 7674638256168252833928) (lf 8120623129) (lf 62129722662957) (lf 16912449543)) (node (lf 119859250970779) (lf 1777861) (lf 208915598884956) (lf 13087719478)) (node (lf 15235080355) (lf 1531274456545656852) (lf 3211569) (lf 15033221216))) (node (node (lf 581639) (lf 1369155862660497452) (lf 1843297) (lf 3375481)) (node (lf 86321931657349) (lf 69823216705583) (lf 62129856897071) (lf 10201464856)) (node (lf 990879889489084556) (lf 1679437) (lf 141304358985919) (lf 123157785346106)) (node (lf 810742502000967812) (lf 122609976533143) (lf 3195205) (lf 17046683760))) (node (node (lf 24740957921293) (lf 12282405043) (lf 9445746396616225063072) (lf 3359103)) (node (lf 47830433718291) (lf 140200551833775) (lf 1007699) (lf 138548935098396)) (node (lf 12819095707) (lf 909391) (lf 3293443) (lf 1597552)) (node (lf 32438747504683) (lf 104576584825608357357961242) (lf 3293521) (lf 32438747504683))) (node (node (lf 1433745) (lf 4228309043) (lf 1925227) (lf 12483354682)) (node (lf 720660063086346376) (lf 1728707) (lf 8523833435) (lf 102266661453876)) (node (lf 15100813471) (lf 5839167571) (lf 3490065) (lf 17047347326)) (node (lf 59926672416805) (lf 68725987057693) (lf 3408225) (lf 59926672416805)))) (node (node (node (lf 13221568645) (lf 11879702699) (lf 53332690034775) (lf 3309935)) (node (lf 15944596496403) (lf 11585104751532957909018) (lf 59930162339885) (lf 94568200896536)) (node (lf 10478164982626875818004) (lf 745549) (lf 141304224653533) (lf 12214632502)) (node (lf 55528894275619) (lf 990910679573217476) (lf 3424565) (lf 139653010145376))) (node (node (lf 1630343) (lf 1450157) (lf 53332555735073) (lf 3473785)) (node (lf 117108257235077) (lf 12819325111) (lf 110620845065368920025317422) (lf 94568469331996)) (node (lf 2214846487) (lf 7315497029) (lf 1153061708313116862) (lf 12483231802)) (node (lf 10846928735012479320070) (lf 999917878962077846) (lf 3227975) (lf 10846928735012479320070))) (node (node (lf 86321394720901) (lf 12282388643) (lf 7181492323) (lf 3473791)) (node (lf 118208171548823) (lf 12752126112) (lf 679987) (lf 102266124582956)) (node (lf 1318945) (lf 1958095) (lf 3449251) (lf 16913031292)) (node (lf 58827831877675) (lf 14832853147) (lf 3391829) (lf 58827831877675))) (node (node (lf 1695903) (lf 11437260579116744491030) (lf 16040960235) (lf 1105999)) (node (lf 972865490711117960) (lf 55531042021381) (lf 17114833147) (lf 13893009460)) (node (lf 10805813393) (lf 102157552558725185994768402) (lf 3375389) (lf 14227996756)) (node (lf 130304007577771) (lf 121510733455517) (lf 3375461) (lf 130304007577771))))) (node (node (node (node (lf 1106053) (lf 1062946280693907596) (lf 139103053717709) (lf 3359079)) (node (lf 3288604689) (lf 855784546461073558) (lf 16040943787) (lf 15033491552)) (node (lf 10404224882845128286226) (lf 954875284410613892) (lf 17114816731) (lf 12080431156)) (node (lf 8264866511433774596240) (lf 1744981) (lf 3162407) (lf 14362116182))) (node (node (lf 13221666949) (lf 16040452267) (lf 69825498701855) (lf 3457393)) (node (lf 29139004497941) (lf 1126004372998078618) (lf 130307833036972) (lf 13087473688)) (node (lf 121506840682651) (lf 1925325) (lf 140754468831452) (lf 139650191573046)) (node (lf 11611185315) (lf 1761367) (lf 3359035) (lf 17046683748))) (node (node (lf 10268778629) (lf 3691421747) (lf 141302345474265) (lf 3375485)) (node (lf 117110136283269) (lf 12819292319) (lf 62129856716849) (lf 13892812828)) (node (lf 6375596055) (lf 13758931085) (lf 141304291885280) (lf 14228676692)) (node (lf 11879637157) (lf 123709622509721) (lf 3195211) (lf 11879637157))) (node (node (lf 112711552966797) (lf 1387137825643986964) (lf 1603340847750594596) (lf 11543085063)) (node (lf 963870386419851398) (lf 1597507) (lf 137454121795762) (lf 117659287601196)) (node (lf 53328528777233) (lf 12396644407632502292496) (lf 3211529) (lf 1695844)) (node (lf 102815948431523) (lf 53332555817045) (lf 3424599) (lf 102815948431523)))) (node (node (node (lf 1597603) (lf 3288719399) (lf 9298167940976811344076) (lf 3506535)) (node (lf 10805715085) (lf 104465886920854) (lf 62129722712109) (lf 1106032)) (node (lf 120409073885339) (lf 963883583311200390) (lf 2072701) (lf 139650057355316)) (node (lf 12013838499) (lf 1531274456545771540) (lf 3391789) (lf 138552827412566))) (node (node (lf 73735) (lf 62125695688749) (lf 140202699579551) (lf 3424627)) (node (lf 29139004465157) (lf 1564735) (lf 62129856929895) (lf 123155503644696)) (node (lf 121506572181645) (lf 1925315) (lf 1720444884831944766) (lf 13893058618)) (node (lf 11611185285) (lf 1540278906820018198) (lf 3350935) (lf 17046683750))) (node (node (lf 1187977) (lf 3959873587) (lf 9445746397716005191840) (lf 3473789)) (node (lf 954862087250813060) (lf 105015911309487) (lf 1657386792661942320) (lf 10469818396)) (node (lf 12819112095) (lf 663631) (lf 3227907) (lf 1597540)) (node (lf 1450149) (lf 14564368537) (lf 3440973) (lf 1450149))) (node (node (lf 9961593105864873607174) (lf 99517749035156) (lf 1612349146651181126) (lf 12214255623)) (node (lf 119307280507029) (lf 811075) (lf 8389615707) (lf 11543707692)) (node (lf 10805829789) (lf 15101206673) (lf 3244303) (lf 983119)) (node (lf 1053944579064422562) (lf 68725987057749) (lf 3277151) (lf 1053944579064422562)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 9298154428528259072156) (lf 3539307)) (node (lf 1812111379) (lf 8120606745) (lf 68727060930605) (lf 16912539772)) (node (lf 1286173) (lf 1777873) (lf 1711436586065690716) (lf 13893025846)) (node (lf 15235113123) (lf 121510599237829) (lf 3326257) (lf 15033303136))) (node (node (lf 1122439) (lf 11879702701) (lf 53332690051153) (lf 3408249)) (node (lf 99516339658901) (lf 69823216705567) (lf 69826572574767) (lf 10201530392)) (node (lf 990878240020267148) (lf 5436448837) (lf 1153061709118554334) (lf 12483067962)) (node (lf 1368103) (lf 999917878962176198) (lf 3227973) (lf 16912449656))) (node (node (lf 24740957888517) (lf 12550840499) (lf 6913040483) (lf 3383707)) (node (lf 47830836387863) (lf 9371806279240076607646) (lf 1007667) (lf 139648446742556)) (node (lf 14966579355) (lf 1712335) (lf 3326211) (lf 983107)) (node (lf 58827026571307) (lf 14967087323) (lf 3195219) (lf 58827026571307))) (node (node (lf 1302663) (lf 4228309031) (lf 7449976939) (lf 1597447)) (node (lf 972865490711134356) (lf 1859779) (lf 8523833403) (lf 12080144436)) (node (lf 88521223381137) (lf 6107603027) (lf 3522841) (lf 123159530176596)) (node (lf 11068532859376786292748) (lf 68725718556701) (lf 3440993) (lf 11068532859376786292748)))) (node (node (node (lf 10000375941) (lf 12819243183) (lf 69825498701915) (lf 3342703)) (node (lf 29138736029715) (lf 105015911276699) (lf 139104127639725) (lf 98966247473176)) (node (lf 10478164980977407000588) (lf 12175328519692063703106) (lf 1153060609606910172) (lf 12214648886)) (node (lf 55528894341157) (lf 990910679573217428) (lf 3473717) (lf 835684))) (node (node (lf 1188959098322862084) (lf 11879686289) (lf 1585320401457348688) (lf 3506553)) (node (lf 117110136316053) (lf 12819325103) (lf 140203773485231) (lf 98966515908636)) (node (lf 4228128799) (lf 100344827939109294114897932) (lf 1148555359906676926) (lf 138550948364346)) (node (lf 11745419427) (lf 999917328870719638) (lf 3260743) (lf 11745419427))) (node (node (lf 95117487743109) (lf 12550824099) (lf 128658095751330) (lf 3539327)) (node (lf 118209782161559) (lf 17181425840) (lf 1666398938913718322) (lf 13087637548)) (node (lf 18144022470681) (lf 1712209) (lf 3482023) (lf 17047249022)) (node (lf 10994736874783114616866) (lf 14967070875) (lf 3424597) (lf 10994736874783114616866))) (node (node (lf 1695919) (lf 105015642841255) (lf 15906726115) (lf 1695879)) (node (lf 1269787) (lf 11953868503918561476612) (lf 16980599019) (lf 116560312827956)) (node (lf 15100813469) (lf 14430150867) (lf 3391773) (lf 14228062292)) (node (lf 130303739125925) (lf 139103053766813) (lf 3391845) (lf 130303739125925))))) (node (node (node (node (lf 1335429) (lf 1062944631225090188) (lf 121510330736797) (lf 3408231)) (node (lf 5436088337) (lf 104465887019174) (lf 15772442795) (lf 1106020)) (node (lf 10404368998033204142098) (lf 1630279) (lf 17114816699) (lf 12080513076)) (node (lf 1335331) (lf 46734814781461) (lf 3309863) (lf 14362132566))) (node (node (lf 13221798021) (lf 12819226791) (lf 105784551419033653416149022) (lf 3482023)) (node (lf 46731190542357) (lf 1126004372998013082) (lf 1135037413930401964) (lf 13892780056)) (node (lf 121506572230805) (lf 1794255) (lf 2089087) (lf 12482797626)) (node (lf 12148056227) (lf 52232641470535) (lf 3391803) (lf 917606))) (node (node (lf 1122437) (lf 3959857203) (lf 141302345474257) (lf 3391869)) (node (lf 810733705035423876) (lf 17114325175) (lf 62129722499121) (lf 116558702215196)) (node (lf 6375858207) (lf 15906611405) (lf 3162371) (lf 14362001475)) (node (lf 1368229) (lf 14564384921) (lf 3244363) (lf 1368229))) (node (node (lf 918820095555379332) (lf 12148162724) (lf 1603336999258325028) (lf 11543830572)) (node (lf 1253401) (lf 565315) (lf 3080313) (lf 123156845821996)) (node (lf 53328528744465) (lf 12396716465226540220432) (lf 3178765) (lf 835663)) (node (lf 129205167038635) (lf 53332555816989) (lf 3490135) (lf 129205167038635)))) (node (node (node (lf 106663500628100) (lf 4228259887) (lf 8265136760400524181660) (lf 3359083)) (node (lf 11879587985) (lf 3691421721) (lf 68727060930661) (lf 983047)) (node (lf 120409073901723) (lf 1777863) (lf 1711436586065690716) (lf 102266795671606)) (node (lf 11476983971) (lf 1531270608053633044) (lf 3522861) (lf 139652339056726))) (node (node (lf 188423) (lf 62125695672337) (lf 8265145767599913156766) (lf 3539315)) (node (lf 46732801187861) (lf 34638576148511) (lf 69826572574827) (lf 10201366552)) (node (lf 720662262378037388) (lf 1925339) (lf 1720444884026638398) (lf 116560715481146)) (node (lf 12148056197) (lf 1540282755446259734) (lf 3547567) (lf 983152))) (node (node (lf 1253513) (lf 3691405331) (lf 9445746397716005126304) (lf 3506557)) (node (lf 954862087519248516) (lf 140200551866551) (lf 1657386792527724592) (lf 10469900316)) (node (lf 14966595743) (lf 647239) (lf 3252619) (lf 835651)) (node (lf 96768164659336) (lf 15101272217) (lf 3178833) (lf 96768164659336))) (node (node (lf 1187975) (lf 12148048020) (lf 1612349146651181094) (lf 12214919222)) (node (lf 88520954929289) (lf 1614019) (lf 8389615675) (lf 139649520484396)) (node (lf 10805829785) (lf 1008921229322190992) (lf 3293455) (lf 1695864)) (node (lf 1417261) (lf 53332555767837) (lf 3318163) (lf 1417261)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 9298167940976408625308) (lf 3211631)) (node (lf 1812127763) (lf 1531963) (lf 62129722466349) (lf 17046757502)) (node (lf 18143888236565) (lf 1777801) (lf 208915598770268) (lf 116560447045686)) (node (lf 1351717) (lf 121510599237781) (lf 3375413) (lf 15033368672))) (node (node (lf 1237127) (lf 11879702701) (lf 53332690051105) (lf 3424633)) (node (lf 117108525703317) (lf 69823216672815) (lf 69826438324327) (lf 138548666662936)) (node (lf 990879889489035404) (lf 6241787981) (lf 1153061709118554302) (lf 12483084346)) (node (lf 56628540137507) (lf 999917878962176150) (lf 3162439) (lf 17046683768))) (node (node (lf 42334217805837) (lf 12148170915) (lf 7181475939) (lf 3408255)) (node (lf 47832447049751) (lf 17248542897) (lf 811091) (lf 98967589650476)) (node (lf 12819095703) (lf 1695943) (lf 3350935) (lf 1597560)) (node (lf 32438613270563) (lf 14832853203) (lf 3277139) (lf 32438613270563))) (node (node (lf 1433735) (lf 4228309015) (lf 7449960491) (lf 1105987)) (node (lf 972861642219094152) (lf 1613893) (lf 8255266875) (lf 13087703092)) (node (lf 10805813401) (lf 5704933395) (lf 3195163) (lf 14227898452)) (node (lf 11068532859376786243596) (lf 139103322218715) (lf 3490145) (lf 11068532859376786243596)))) (node (node (node (lf 11074117765) (lf 16040468655) (lf 53332690034719) (lf 3375473)) (node (lf 29139004465171) (lf 105015911211163) (lf 139104127393965) (lf 100065759117336)) (node (lf 10478164982626875768844) (lf 1695949) (lf 140754468946156) (lf 12214730806)) (node (lf 55528357404677) (lf 972894631594852500) (lf 3506485) (lf 917604))) (node (node (lf 1188963496369373188) (lf 11879686289) (lf 1585320401457348640) (lf 3539321)) (node (lf 99516339626117) (lf 12819325087) (lf 139654017663182) (lf 100066027552796)) (node (lf 6375612447) (lf 14832771277) (lf 17249067261) (lf 139650460008506)) (node (lf 12282290339) (lf 14564384981) (lf 3293511) (lf 12282290339))) (node (node (lf 95118293082253) (lf 1482805) (lf 55531981545509) (lf 10200743943)) (node (lf 118209782210711) (lf 17181425824) (lf 2056403) (lf 11543371820)) (node (lf 53328528793629) (lf 62128917192781) (lf 3514795) (lf 14228774996)) (node (lf 96218878664867) (lf 14698569883) (lf 3473749) (lf 96218878664867))) (node (node (lf 927837191354318982) (lf 105015642841239) (lf 16846266603) (lf 14227767303)) (node (lf 32437673631771) (lf 11953940561512599404548) (lf 16980599003) (lf 117659824472116)) (node (lf 10805780625) (lf 14698586323) (lf 3522845) (lf 138552693194836)) (node (lf 792728653582860428) (lf 139103322218709) (lf 3424613) (lf 792728653582860428))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24262758907882e144a482c0dd078e013c07c4903809e03ea480c2df05c6055c41b481d806e00d440e48ff858a0b0c03f48fd848220da241c53b0a720d6c24184c091f7090417148f9852219ba41fc0490125105619284148bc3178441f851691ef0f8c32388f5893212543cf48f386420cac206483b8036073a323c517082f20ec3234411882e0c8c20848f18ce601fa477c1a503ca07fa476c37908360ea2475c4eb0a5923a602f8175026d151e3208547000516d631885b491cf08ec16e48e58fb61912471c34900cd238627788df87e6144a2e5c5cb0639237612a826c91b712242914873877e21ca46cc5091155235e13584e3073d2356247851691a7180423248d187da0e32467c4d3071923361c685e10bf2193c28948cb8a2a2326444838c918f17fc23148c58a22201c26748c3837e203a436c23f10d91646118859100d921460b184428c03214430048bb891e14422bac8b70e1915862b085748b8713ec2e187b6903f15ac03645c389f6170c386875d0d2e207a2e1c4fb0b8622de14a86b8916311542364869817a09a22e1c4fb00c21e041e685c29057030c13447e3893e22da3e2c2930f6d018603084e109f61d7434b87c48f97139c3e0c7cb1131171e2e3831c8c531384133406189f601843db458d88aa0dcc1c787e30bb2195431445599056119a030c4fb0e1a01842ac878e8ac702ac1c7455989f61dcc34b84e105220a5439286b901ba210c14482c500fe05fc0248519878e03e2030c4fb06e61f0403086d5015e22e42a1838d07de1e6a030c7c10a32140427d875d0ee621a434b84ff09c2156414882950e4a1ae4059800f037e0a1c145817702ae0b0c458807f00c204ca2acc7c10a32140427d873f0eba1dcc434824709d21ecc14a86b902ee04dc098805100ca03f437787a5033a124c27386330c6a158c2ac85a50b1a0a6c0fb82ad04560b6a3e0c4fb0eba1dcc43484fd1176026405780ab0daa1ae43e081770a4a0d2c09b48c1833a22fe13285999076166245dc4fb0f4a13ec280873f048e0dcc27488bb071e17642b1862909ba11543d648bd81de073a45dc4fb0a021cfc123837309ce13a431986350ac61564314859909ba099422f87a48b8713ec3ae877310d213f426f85c2917320ec2ed45c9837e0a1a2a8c31d0aa2172245bc065041122d626f8301077e0e6a459c221031e07b2458c151022522be23284d10a2122b615182a10a16054408848a187f222822f1c6550bc522ae12c82bb054922a61a384810661229e1ed8110914b123c451c4e70f9a1442450c37f07411fd63fa85a4913f0dfc1cd489d8ca619542cb47d581760e7a2e1c7d506020e6a10fc08f043e01fa2a4c5490b860c7244dc4b1084214ba44cc45508c9225e1b184ce912b13ac28847e1848e09943f0851091270dcc1d54891836a1ea4447c45508dd223627a82989117135429648898c96177631c85dc90ef08ec43b488789aa144a440c1e11101221625884c8901714fc40548838b8a0c72440c2cd054521fe129826890fb091c132487b8a02141c2a2487984b6003a43bc1a5039d21d60f282a890e710241be839c908b0af44224871884214b2437c14910bb0a94154814d10b921b611a807e90d70b3c144486989fa13fc198486785920b2c03f486587da110a431c2bb051121860e0807e90bf0794100485d844601fa42dc1a904d921660d482668afb19242be461989be148a2adc55b0c6e139a28ec4fb0a3916f630c85bc8557141c155485789d61264288485587ea214e277851290a3189c326455d8aba1802427c2c70a6d2136148871690970a4438c484984a6099a423c2e305b60b1c2a24845857e01fa421c1c105860a32420c7c7001d20fe2fc864e907b115423385fd8bfa20ee2ac863509cd087610e814d00fd20e60df825b05151576132855d0b3915fe2b0857e8f971f2c2fe4837847201fa310c621106b19242fe4833834e099a418c2c1054920be12b8266905b190c2bb482b89ae0e3a404c8090bb520a611d81ab039d209e1f78392904b095413347458e8a003a411c3cd0ef92086340875f00fd17fe31c85fe8e531ca4339800e903f13843e2481d879e206e0c080f89033156c2ee8392902f0f1c3c54815900617c20aac1550221204e25984ad102301b418e856b0c861712407c2870516055c071480d88121482405c4fb0a3d17de2fc85f6901319242f948078fba1882402c8030c3d182631c86089007195432947c58f8a099a400c6390cb11ffe31c86368c0b181423747fd88de1f6c31947fb8812148a2f2c3ab0cb218e42f245a18ac216823fcc37d07691fde26e85130c521fd632a86448fe718a426e47f186e60fd41c647ef818609b23f6c05f04111fae05e826e8ae317042abc06d0aae15c23f4c16f02fe01fa3f3c3f3087d1f960c781c28fc70dcc26e47e18b36192a2afc55f0bc11f7e1048205031607b23eec6490c8d1f6e32a86048b4719542d147d9800601b42a586430ad5153e001854d8a9e15323ebc6270c011f561fc840506611f4e32485da8fa3000c18e854d0c62171a20ac32f0829166e2ad859a8aab000c2ab85548f9f13bc28847cd8c8e1f2e32486348b2315a432085908f9306ac13347c784b60a223e2c1a7035e003a3e1c32d001d1f061fe840b06611efe0dc84b308dd1ef61af83f108851eee1f3841b087d) (ReplayFast.packedGroup 6 0x183a2fcc68b0c1517be33185f88bd71a1c2f745e98d2e17aa2d6c6670bd10cc633e8330897f00ac2d642e58cee0b921abc039097d049e1ab81268bcf19f42f3430b869e0c2a184c34f06110c2e174830a86130ba418443318cf20cc2006c00d066100260048330801f1d4c00746278e96003a312c75b001d185e352800e8c2b1d5c00746138e26003a308c6f7001d183e3a4800e8c171d4400745f98d86003a2f7c74d001d17ae3ae800e8bd31b7400745e78e82003a2d6c675001d0cae195800e85cb0b9400742f385e6003a190c321001d0bbe177800e85eb0bd400745958b5a1652036c5ef00d9000e2f780028ba717bc2e945bf8bde16fa2ddc6310b7515b6321856c8bb7190c441429f8c860a7a2d9c6430b6515a632085688b0b19042c245b78c8217aa2d7c6410b6d163e2d7858e8b8b18e42e245ab8c9216aa2b7c6490add169e32485a6811717e404545d78bf2179a2eac6270c491736313860a8b4b19542d243d38caa0f4a26ec62f09b9171631684dc8b5718ac26e44798c2611e22d2c60f08f115ce30a84788adf184423c43d38bd20f4a1bdc5d706f515b62ea837a867b173419e408b8ae6022a036c56f00d915a62b4806c8aa715b403640038aa6000a2c4c0371201070e1a981c280f701ec437458184b20a222b5c259110112ee12b885a837700c40dd437b85d60dea1b3c34d06cd0bfe17382fe88530d4c25d442786a210a217ec351084d00f617382fc805b00b401e403f805a00fa185c03306150c26019830886cb0d341b24519859e146210fc35b043d130612b885886df0d541b740e3806e038a072c03701c9038601b80e0897f08843f2445d86b613021c1c2f3070510c61ad84be885f0bd422e430d86b210c2178c359085d049e178830c820f049c45340cd819a041c2b545798962223a2b5c56b07ea02bc27386370c6a18e4324864b0bb615de46785128ad71b0427786cf0a9b229436544498892139a2a5c2c7043b15041704107819a0a4416d82bb05821afc39283f512110336000838504be087414a891905b61a9c08380cc8a33141c29e40cd85860b1406688fe853f152c00140cd80be04cc09b8113019a0cbc00381ad03da07fa083c1071089087600080e705220b6c10e835906aa1c5447c829f0ec20f3c225421d85b6143410e851911fe0b0c162805f0266044c191832f09421f7a28cc50d043a0a44387871f09de229438d429f87da207210ec2db05220aec422871300be23a414f80b3043911262588637100214aa222c04910ed0d062d785aa865b19542d2421d907e23bc1a0800f065a1282047c08f0439104626c8464820f017c0838137004603321e8c0dd0a310c7632a87f285b30794151429f80be23a410280b30b010a1628482a28393000c2a6857883870c7425d85c50c86185a095c8030c65041e099829f03fd00061c2850d11ee070c09586dd0cce1b840008411020e0a1414a869b121a0724222824104720b6403f887901b2010c07c41c991ee070c0958107050a072216cc6e10cce090443042858dc2199c12088fe820f0004286838508220f8c083854112121bba083c3850a1a0f4448682e280030f44142844905b20f8c08a80010dc2199c36e82410472041c03f80b301b22102224c44907a111de20c83b488930f8c08a8001070a14344904285850a0f4614a869a850b0f8c08a800103930e14286890d05bd041e120823900fe03640798043039221e414240018dc2199c36f8665055a0b1c15d88ff0dde1b6c04084eb048e214c32286550b4a194c446829b0a5623ac23b821302820f44036856b0c8615dc2c4810700020772095c1c3025608ec224491d81be0a2248bc4e10a710f661ec83d50a7123ce1a3834904091126479850d070a11242084913890614e40e084e1050d112616d844905b923ce15d82c7082e2492096c1ad039d04ae0e1812b047604b2478c72d11e104b60be82db02fa0f8c156829505c6111c22288f9048e13bc42986450caa169414d829901fa0744489805f025a240c479491389de04bc10281ff013212240cb87e091f30aec39686730d42244c47f48f38d4e198447f48a984b214240f382a2825708ec09547cd882e143a095c1c3070a143414a812b0cc22434423412b8a1a0e1448e88f303861f3416d82dd025605ec0b6854500fe070414384e110f206b410481ff115208941ea853c903b105c42947cd8a1a0e1448e82c711fe05ec491458183ca003a0c9c1930322139220ac04901e50eee3e68514854f1a0c20c83ba82d301b40b485690c8216020e1c8f711f2246448b850d070a0f3c486825f05222074389823b009e03ec1538415019e001c0d6801d039e070c1108203068e1282153c04f047604b405982db001e0a9c113887688a30d641aa8450924b0f8c42989150e7d23e648c88f7122e08ec286838511f2248648682da91f308ec49088f90a1a0e14486891d10ce248e2a282e2924314341c28411121a23cc0378073047e012c02f8093067e10341ed812f0166003c153c1a510ee1f940ff42a1854e1384150491f87b20f6c152491d863e0c9c206491b8e661cfc210873092330a4414a869e860b0bbc182491785221b62302c6550c0924562758512870f135c1c384669227017c41f491181ba0eda487c37307192186144828701b22182486c17703021042485c023019d)) (q (ReplayFast.packedGroup 6 0x1fa435088d30e7a152c399809707de1cbc1f1873b09ce18cc31f86350fb6200c2d08835013e186413284d509b21194233848905ee1a1439b472b879a0e6a342c80b0a461cfc26f873909620e6c4a183c10e611866469873d032e067436d823b0d0a14fc39f8739023a1cda04fc54b0e660fbc39783f107ce0f8c469873d0132027c05682630c321ce2338c4571269186639d86710e4e1cac2738635106a1f942e3854f08b21194233848905ee18641d047e9852a1cea339c241047223fc03f81c981b20a3208ec455096211bc0da8109809e073a04bc73b05221c3c14a86a10e5a19cc27386330c7e18f42f188030b4215fc2fb80970212037442187c70e52010c3f483d082131cec2a5873309ce18cc2f188030c7e16842bf863d0bee025c469873d0212056c21f8419123614fc27d853882131cec148870f052a1a8427386330bc6200c31f85a10afe18d431e85f7012e20d4396867302120b6c11d82390e721b6c03f8493033a0364232804f09b203cc04c826482131cec27386330bc6200c31f85a10afe18f42fb809704820b6a04bc54b0e661cec148870f052a1a8439686730ce21c9c15688ff058e09040bf80490e7e0f44398891b10e210fc445843d09a613cc0af835d075620fc068805101e60264132811d0336068404b81c90211234e2a5873307e61ce424785170c961ffc273873a8a971cec14882950e1e1a844c3873d03020f3c4be854a90af234c42b454b8a961cfc275873b114a1ce24c3c73b052a1a84148870f022a097c1e7854303021cb4339897d05c223fc02480fb01f20a0c0e78023019e0ffc1b6845292fb1cb43398241047223fc03f80d912fe1f1c4be45478a8e26162d8803c9307124c36d4981859214da4bfc0d901f1084607d814b01ed0836108820d08dd25f6021872892bf066c2a7453582f605b403f43d982ee0b8a1dcc2c705be0b741dc821e87ab0f541ec895f0a6925ee257858a92f3123c44a46018c0222524bbc95904dd25d612b8728902b14b440a843e8ebb1d7429549738cae20d4231441b8846106c40843b98296053c1dc4971892a145a4b7c4b5095e20424b6c1630fcd23964728894916312c445848d7817a235a48bc31909bb0bdc231446187da145a1dcc91705110ed626e831d0b42176432282650722118428a40e187720ed40ac80e09013202421f45e5850e0a2c15680d10bca14ba4b3c4f112cd25ae1b983a89003122c400496989621d0429784f10e25259e279881092cb0fe41ce496389e614a23eac3030fa9162e1b1858a92c313fc1fc852092bf0b2422e483789a6250a40cc95f103223fc0b6883705b9257e0bd88fa92bb0314394495b89fe14824acc1af034e1ca24abc3bf073d063e110818e85b3097416c418f831e07a24aac1ab1049254e01180c892a3094c143486384b2218a4a7c3090b76171a4a6c48b0fa115c62b883089297096c1774949807a16cc2b24947912a201e40384ca928b1f5c32685109287108429449418a22201c26447ed814e0fd43f68854927f118c26b838a927b1afc05f861292770fb43f6850e9273095c30a486586c6059c432415d81fe057408d4813899e132c1b1835f1025206647f82de8fdb2064325423f847e1fb20a2c377071d04ee09d8145087d24de12884590b5524d62e384590a9d216e2ed890910b62042499c2b10a5524c6257852a925f1b2405f8626925b0bac173838a92570e042724929895a11b2493c24d053521663f288590922176a492c2c70511248e3b8800d0012189234bc4ff09fa1a9c004869692431dac0068009001d1b7e27e84ff0dbd243636b849f093a1b7a484c2b9056e207a34bc6a709fa13fc34b490182ca110a3a2c4cf0e8a0d8c40f48f9817e185a388c881049a1c4247bc53f0a861e6a479c34d06a6133217ac2f305ea1392475c35f07d610f2474c5430f29229e17582e7071d0f4e29f870c827f0dd41f2841d07a504f609e813f0a59220e1a983510a51220617582ed063921e625785288fb313d421287d88e8b133c265835f0e8921be27a82b310b712d429548598fca11a417c85da9083047c1c9805105ee00a2418c5c50cb120760d8826e900312442e347f3896214a22e9c3650ba6161a3f2c48b08ae11923f0c37507ca0e323efc4af0916132a3ecc2b50a591d7640284ca8eb70b8c16f82c510d91b7e37d86de8eaf11ec22e47538e2a003400486128ea31884265474d814e0fbc1c6474b89ea21c23a4c4f50e811d1625785da8e8312c429546c38aa616ec185468180121a0233ec0090cf91a963b786c30d491c4e20e842510211bde1bb838c8dbf003400486108dbb02fc30a46858e5a1b0c342458b86be20420eec0030b160772361c5210a4a13f427f849f00111a96290852509fa13fc24f867c8d2f003430b46858a42149427e84ff093e1a0600687288cfb003430a41d383a61f6233cc15101c919de26f839c8ceb0aec332c23b05b5198e0f2828500190aae12c82cf0555195612e832a84970924125854e8ca719244798205068a0e82324c34706860e82321c259059e190628382a28c73010404946378a0e20c2318c84500fe042c150462f84ba0aa2316c4e3074118ae27787e080f701d403d400f8d1a003a313c6850c4d189634a86248c2f198430b46158d221852309c66f0c25184633586108c1f1a043a2460b8d06) (ReplayFast.packedGroup 6 0x16742cd87d70c9622ba495c347026511de3ed880311621fcc1838476918702ac35a4679878e19e211ec00b000e142c03288c3047924a608588f9801621b447748f3840a07fc244819708c923663d087af091e1ed2461c00b00be211245ac49f093a0032448c30301820e7a441c51f068e148243ac25504d1142e086850b0caa21d242dc54b0c69204e1608640901f12c43a841df83be07fa3fcc3ed0f99089e11381ce8e27018c10446f984ae184a340c52d043214a233ec1af0c25152e3e987dd0a9518be284862e850b1204142466382f6016c09b43d58a0a0f520c4c2e90311187e28385030a0a161a254c3ed09d6144c32288031286178c1b984210752192c2ee838b0c9e17dc43882191126050c1a9802f087e10f404385530b760c2c19a85690b9e12c41b344a389460c9425443b19106216a1a6c34d07611866479881287ab0cbc1ea45cb86a625ba2c5c34d0b15106e1a8841a8b7f0d44389418986a206222a3c2e70a8d08f612e866281d308f4074413f89e604fa03dc07100f5169605a88f88b0f1cb434045718ede19f227cc5090c3113a612a8974824f00ec09344c786ea0ddc2aa85c10b960c24494447d89f20c721f3c0b9035e09aa108c21101c90ef624e851e876701c402480e501f10ec626385a4870320cc4cd85e8861f0ecc1d88318814b0af4154818b03d100564d78015052a02943d0428186822232096c19d0dd9035615d830e814b0a543b7869101ce0a043d484b1070217ec4d986ed04760ef43c580d51186029414688ff0c2a03a6026812c814b1ea425880e7070217ec4d986ed077a1a4405284e1101d029607387a909620e042fd89b30dda0ef4443878b0af61154455873b09ea091c4a186570b560dc407387a913661bb434888c304761dbc4d088ff04fe013427281cf085e065c23e8487130e08143da805100be148c36883e302c6029408f40d589620e0430f85f10eda1a3c3aa81b51122239430480e901aa196421f84410a5226ac29783e309d213c427987b50b16083c46d84ca877b1dbc34883e7037e224430486590a5214bc27484f5055a1cec12c88ab1152236448e842f125604421c0c7db10062244294852f09ea0ab439d830f84b20a1a140c76d0d1e108421285bf05020f9c37687a9096226cc31085fb0bfe0d8c3ed86231162270c2b8428188421e2c20c876f0d2206d40df87a90962223c30387db106a1f7430f89b309921bb421a85170f6a18542c3849d093e19f421784ff07020c3c14084e4861f0c3c1de45bf88421e2c20c876f0d22122424986ed07ce06fc30a8587838208ec0d6820900ba01fc4db80df09c626e4187c30f076d0f9e11d876f0d220f9c30a8549808e04b21f3c5c9133e21da00ac9af0e121be437a88b5002a12241f386fd0e06124c248848b09ce1b5c319863504761f6c40187d30a9206244e245498df619ac294852f09d2134c27a82ad0e9a1bcc16d86bd0ad614d20c4c421083a253a00ac7090e0622d433486f50df2005437e870509ce18ec2ea84c906c60d7c2658635106a18cc40187db0bc609c422a888f08da226410681b5031225a40dd82ad0b0e0a342df806d01a20c242128892802b139c31d85d50c6a20d43198803070a1bd437c84c906be1fe429484d109e213cc23284630a9200544c247f9887210d43fc48b589621c121f3c0e7137a1af40b189bf0e121c0c3fc83e307ce1b7e274852287cf270438486690dea1be421983e307ce148c43d86df0de622d437f842109ce18cc31e88030bee250c3ec886f12f611023fcc4e70c6618f43ed85f7087e106421086ff077e1fe418389c591621c124e1c493045a132a4e0c5250a3e101436f49bf937e1c224dec709137a26fe38584eb114a1c0a4dec66b0812148c26f86df116a0c0446183a1018218424ddc6090cb21d224dcc4e305020ef2310c4931366188444249b791fe247403f49b585760a1a166c25903820b3414349b3833a26c62498898935f26bc14782950e4126be38482930de126b61458157050d26ae275852888f312b40ed847891970dcc1fa80a71195265e19289968abb124c0ce855d113126a601b80390519269e28a864b0bba17fc49f49a5833a09924a2c4ef1289175e0d381af05e50b4e0e082d3050d0eb6247845508e2181c30687dd0bae144426983ac9347123c4a289869187096c46145c984b617224d0c2db0296038a4cfc04d11fd236612c82bb05120a1c0e081bf131e08ec120807f0c62054446c81e8933b069c0d785e8932b12c44ca483384ae20ca4cdc0bf13252666158874a932f0cbc2074995891e251a2f0c0a707ea17841c649918a021a1249ec99104ae184c49e8993835e09ba4c8c26704d2069c49e498d834e06bc00745e586e610844c684b1036a1792300c48f0c02261a4c7c53505b5135626a8264931b12c444788e50c12034432c8289055a226a4c5c2bb05b926260d381af0c49261e247889892fb242440f84250a5924d621085e31006224c13b887092371c7c147870691cb1084258888f0c1a18242eb8659106e0eaa46fc24d056209ea464c4b111ca223a2d2c58b098a1692443c15101c51046208826489b7099426d88c9110d234e2cf859b0abe192c2bb488b892a18aa3f4c4eb11bd1a1612a82a48c33140428589228a97233c287438f871e136626b8462813f0f9c20e843e812f))) (q (q (ReplayFast.packedGroup 6 0xaa23f7c2550fdd2336062861487d30fa41ba88cc90af067442b4a17818a189a50ac45b08d9284e0628624942309544154a0f818a003a42bc49910ad2836280852282e305c44bf475f81761d7a505c02705dd282606086168e5b1cb42914a07818a185a393c033006211c2243c78d01ba1ada217c72709ea1c4217ac26704d220cc4d4802305e906562438195085d1b7641986dd138d2816004800d05e9280e49e86f0940302e4274439185f212441c843e787ce1bc24e2c6b50ecb272438444c786e6131a23cc48d08f119c627d876486a30d444e241c386a6070a176c2ed0ce111e627b847882d700140b54975801625d2361c0330d851f561e687d4882b05fc20a48ff816a23fa3b9c3ff0ee50ca61c283288df3094c37c49dd93ba21d24ffc69d13c61a6a4fec03701be01fa4fdc0b90c4925ce3a0845512e527a637689e911f127e60da857885cf0b9c176846293ef00640e744d98b9218521c8c4d90721203e27a8448835306c40d4861481eb03d407d80d9101d26c60cb89ef136226324a7c1ab129d0ba617482ed08d927d611088ac93e706bc2f749f184ce27be0d581a7035e16b24f6c26f1066279e4f386d293d71b7436849e98dda1b4403e86dc93cf02fc31249e5906609bc0d781ab0b59278e12987c893c309bc4efc1a7035e185a4eec8330b49085610a846e93b70ddc18e48c9891e06d446449d9893a079c10049d785f20e4a4eac3eb06be110a22bc9671022172c22b856e8817102c4e9c49f0a45158e279841d0a590bae17582e70e86158c35149d1906626744a985e892cb0dfc4b249cf863e184a4e6c22b0211272e419860f1246254a4e4c83311e6271e444826e828b028c0a2435186a60d44297423d896208f233ec1ad034a184a1f3c25510660f9c309461d834e19f20a9c2a302a60aa20e1c58b0852070c30e83610aad26e625889b8938b172c4b3852a8def028c37b415382a6044240ec0b91039270605a887490bf06a442f49bf860e11c23b9c3f90ee50d661ac830a8ae302142b849bd84a6013c05e80f704d60f9c01b81a70bae0bbc1cf49b98fb6200c23784d10fe525be4b783aa82eb05d427349b7806a03da4c7c0bb0c29050e0a183aa87070f7c1c145718112110227cc4f90ae125d60d286c5039d25ae3d989b30ddd251e0e081ce9253069c0d786269247069c0d7860e82eb17dc31e416b808602cc079816b02e91d1e17482eb0e8e10841d443af805e00cc1d7480f806a203a089c11302a604ba1adc3ef06b5240631984e691ff02cc30848fd884225aa361c34f0d8523ce05c8614916b140428f4889834e06bc30a4867906609a4433826690db031417a486190c214e2047c2c71352023a435c009001a185a433c0230c292186216807e90bb010c07d485582fe05bc03f484581ba218a025c04b01f5206607a80fb01b6203a0bac17500fd16de05986148acf16dc2b3480f809601fa403c8070a21023e29f84fb011d203629f85208ee710143b8c009001a189a3b7c3310ed700341774769801a00242fc47658a7e20323b0c25910d51d7e18183a2880f096c30a43b987da101a047c3b9109d01f603e808e8eb701f447e472d80fa22d238ac07d131d19ce03e86728df701f440c453580fa14d2370c07d0eb5002603e80088d8b01f4436463180fa18c2006c07d00191a9e03e88fe8c3f01f4433458980fa16222f3c07d10c115c603e885c8aab01f4422407f80fa01fa089c12f026e0f6c089450b873600941ce448b87f210142b8444f89162042203c88911a10fee27e84ff0ae10ca619783f906510cde21f833708810ca63bf86d3080e0fec491428b84b20a2a03ec44f00fa1dba0f6c4f5053501f603e83290ee60b1c0f6445186c62402194c76b00fa0ab4319880306521c5415d872d0e921da21adc373015e0e32194c32908a10d662aa85c086ab05dc332407d80fa07b638a81ed06530a4437d88330bce0c7e0d7895283db114438a407d8ed60c7c3b889750ee61da425886330fb601f40da888f0ec901f63b485c90c6a20d403e832901aa0a1c0f682530bce1bec3b2876b08aa26cc370823b035a23cc00b81ce863f113c3b5876f10aa0c7c30f87730ede0d641ad872d0a321c541aa850a88a30a4c353435586aa203c3af431f8c6a1f7422887610c3e1dcc36288e1063d215627789b6901f030c494451389de2292228c3550ebe187c3b985410a261a9c1e584508a27187c3b9880f128e1c521aac61f0ee60c7c1aa864b0ffe113e273876e86ab13bc42a86c50a26187c3b9835506b20f8c1f687610a82113a3fcc48f0ff126de45287648c3f187c3b2494785261dba30fc76b0ede160e27588a4834713bc4d140038006160c0d145878962251a193c55b0cb10c7e1948327063e161c1ac835b0c3e0b0429e499f892a1442052c0a5054926160bb82da92f71084449497586b20d6c27d853c92df134c3f94953817209ba444c8890a1d253e05a826e8e2706b4389492b835a0074104492984de20cc0d785e691f306ac13748ef9092254c43f480f86b20d6c407445183021142407c2c70a751d462fe8464889f05f4227462f8ab6192c44a450b85221bea11ec4930ea226ca103c80f1131023e285800b03ca08f431788ef011e069447c8207021624aa317c1e5047a24a4150450b8016001c28581e5047a0034494862e8b37) (ReplayFast.packedGroup 6 0x1c1403584750f5613b43bc83ef015e139c31a87d3106a1bdc48787e1071a0e443c38371041e1eb40308a3f0f3a11d43d5853f14321c14273863d0bee18d441a83c70a5a0f1c3ce87a714321c143b3874f0d161a240ad815f02ca0cec105804b10c10cee2a9833b1021083e50c8705015e0fbc3d384e70c6a1f4c1c68371121e1e1c41a83910fc2233c31d85d50c66200c3b3874f0d120a5435883c70cee057c0b2843b0b9610e4266852b0992083c227467794321c14273863d0bee14b621f84190522244438e44ed94321c1451f83cd09ce18d441a806b0f3a11d43d583a30cee259417b8a190e0a236c234819d0dd6148c24e849f0ed111d63d38437891e10d61f9864681e321540788842883704c416d81510eb502162e485f880d701ac3d68a190e0a29243d4877909ce18d43ee87d3010a1b34065835b0f0e106c52787368837286438288e10f56023c52b408580d61eb452487a90ef2139c31a87d3013202143c3837311a21eac0b3c0611019021620d87a880d729243bc87a909ce18f42fb816708421e1c035808508860fbc366841b94321c1414a82910d621c7406e80b314710e4e50c870505221c7414a86b102ee2412042ca4914321c143d487a70ef2139c43c816708421e1c04c86350fa61f8441a863310061d9c3a7868906c610d437b80850e6e21bc2c585530f3a0cee20d87e4810b286438282910e3a211451f406b94321c143d4829514921de43d48a190e0a1e9c27386350fa602640b3843707261bdc21c88790fc218ec2ea8633100601ac3b3874f0d121ac429686cd09da02cc39b85f910de061c0b480850e8a13343ce847506762892296ca490ef21ea404c84e70c6a1f4c0b384370726233c0ad88790fc218ec2ea8633100601ac0b281ef0f4e1d9c3a786890cca0ab429584b50b96164419d874482cf21e452487790f5202643d384e70c6a1f4c3f0863b0baa18f42fb8633100601ac3b3874f0d1223ac43d815b0876059c358852d02ca1b32296c4ed0e6e13d429682ad0cc910ee2e585291452233c21d84cc90f71e9c3d48a490ef2139c31e85f711d621e404c86350fa61f8431d85d50c66200c3b3874f0d1210fc22083ed06c61eac52585cb09121b7c29448799492286438287790f52139c31e85f70c66200c03587d9084a1cdc42886cd09da28fa428c3ef10a101ae52487790f521e9c50c809908661c143b3874f0dd6293427386330c6a18f42f188030fa617dc3f08a550e6e21ec52987ab0a7e1eb446d82950d6201ac21288eb14a2176c278887894a3286438285b9061623f4528406b8d121d3c3b38a190e0a1e9c14a86b109ce18d43e987e10c76175431e85f70c66200c0358a4b08422942525c8eb14b101ae0358a4a94b3172c51484ca94af0a4438e4a558f52026446086ea94a71e9c50c8a530e0929363758a490ef21ea43d3809914321c14526873714621eac529c3ed092a145c14a82910c961ac438e85dd108a243c3c34a518f0e293e14888450e3929363d480991181292e117874491832864382824711821e7250dc8450f0d13b60598a1a87d313b41f44a498f5228643828a490e6e091c52586b1017617e4148871d037e286438280990f3a139c31f85a104ca0674375804f10ed292e50c82950e09292650c8705149220e641c86b0949302ec2fc8a490e3a03560df80d4949328643828a4785221ea2430c61f10c128d650c8a34948b1ac450c870510730a543d4416b855a0b0c438878701ba20e40b54a438576261251fc2950d6128de1be83c10739216e247885a902709544094a19946e1ea2083c4ff09fa1da2052c25510ea209415f81071432029251bca370e3a0a4c51f4a4189de13ac39b82c10f5928fe3588833063e17e251ec0c504dd21460af843e84370fbc42841f983f2086c0f442f58a020bd251dc2e305be0b143ad40c9822a032251cc8390bf128de129826704d2008c41985f882d705ac2fc47f585361fd428841f580a207d251ac2910e090d661d583a901a60d62010c021068a0c124b8c24709ea0c7232ac3f312e113e617182dd02fe15520e9c4f50536223407f810103a504d6086813509f2018c32a476b86060c043b5496f935e0cc634e82ef92321ad2006c6b305261c7a004c331001a002417782f3073524ce2f1880312dd1c4e27a89328ba3122438945b58b6a17422bbc7d30fba15da15ac07d0d35050615a829b028214b20f9c1f3099928562568a148b37155414242b380b6044a14cc5fd1365084e1598299042614aa26ac48f1346166c26a4a3386460cbc2524a318a021482517c50902a528b6249820694570eac1d480d70d8528a6294852f041e259a4bac1bf12e9289e4f788488423126445740f7842203da4dbc037136d257e05e83cb01f524de028811e840706b4101441b8342257a1c4c2f908350bd612c82f484a30fac1f2838904a10bfe49b82fe944b0bec3e849d787d6275a502c245048e1c3a36ec2cf050d121636e86d08817102c5024225890a089422e4a0586622812101c05d0405046e1f7811a87bb0aac443876082ab0f740aa425185da119a0ebc25103ae2232511c18f050d28662848a1889f304d4098806500be13e2510c8331442270405a897694431b044f98824943f001430b476f8a160e6c180876e8107020c08f4a1d8dd6286e03e85f890cf094c4334a198902)) (q (ReplayFast.packedGroup 6 0xa9e0028672851700142eb4289800a1bea130c0050a690946002894a843f0014370421d800a1b120fec005065507ee00287c283eb0014179418f800a0c820b8c0050d4d059e002861e827b00142f340cd800a087a058c0050aa901fe002807e810b00ec38340778c92128203ac2910e0d01be002875a80870a4c35940378f5e0b0401b850700861c1c12a828500de20341a3891f124101be38f88130582128c0fd81e1000a0a4c16d88550d65010e160803705221c7a01cc2910f5d00de3d78039006e1c1a01cc03900770a543594039800a096436e82850c86063c11080b0806f09644098951050a063c0fe8848806b109409e843e800b0014348402b84aa18da005c31d0c650016021808500de01dc03a8005104200ac0218035001603340c0895e800b002c021802b000a1a0c0668035006e0f1440d400584be010c005800509ce18d43e980390bde09440664039807219840158181006a00dc079809906e6010c138807700ea0e343f883e30d2a059c2a1852714620b5416f40398526010a015c043007200d40058005006e189c01d81f5043a183c13083ef02e20a4433584e7105218d431e86670fa617dc1e38683121e026405080130d0e03cc137815b032e1eec015868c82e3002c002821d0c1e189c13083ef00860a4433584e70c6a1f4c41a88270716026426b826f032e05c2130c005001617bc0fa8043052209460bb8035001600dc47f80f2843b07d41e6803a83eb002c066804282e3119c3434167801600140b385e8805718f42fb8635106a19ec01584930f7a0bb4232403b8016010c01d80cd8526287a030c2f708c61154000403b80160014030860f0c4e00d401b80f9136e056c0bb80990bde0fbc273803b006e18d431e87d30bee243c153843e80c301840218085852219aa030c0bd136d010e337800b000a010c2f482c71351010e02184f50cde1a4401c8037051a1a3415684490d15010e337807700ea01bc01c8037051623c2000c7a900c21e4c0008543148a060450c87050d160a4451d871c80031ea43d380010ef21eac5228a190e0a033413082910e3a010c04c80bb0bf202140df8a4514321c1434582bb0d4e1cdc0248445039e1bac0cb888a810b2914000877901760212021c0610f2629140c08a190e0a0a4438e82510d1603ec02480430bf21a9c2e440cd80c21e4c522825100e21a2c51a871d0d4e05c406c80430f8e17e2000c7ab00c21e4c522818114321c143d482890e6e1e9c00086eb0cea295a000c0610f2629140c0825114321c1400080cd04c208743d6807100f208ac3458495112a1944325858f0bba0c2c366810b0c6204cc0e881f4843b1504215844c819b01843c98a4503022864382868b019a1bac24a821d0c96177418586cd1486295a185ca4514321c1405782910fe2286c38e421d80c21e4c52281810a222254520821d0f590a263d48289148a01843c9818114321c1434580cd0dd61e9c2778417133d0a263d48a190e0a09440308793148a1a2c3ad804f02e2295a130c68b0eb509460308793079e2912124c4f905be09042aa41ed89de267a030ca190e0a20e450c870500c2291c38e40618f5207b43d587a700c20f8c3ce8211891e191a0f6c1ed011e1eb20f6c7a90d1603743c387a700c20f8c3a78689084207b4068820b0ef2102420283f90d9a1da423984e70c6618f42f188030bee0eac21e843f09a60de40af86810b15082e44985e3120107b634587a901ba1e1c027806107c6210c42a80f301f202641cb87791172243a06ec04f01ba0f44421885482d713ec163853f0a71041e28086750ad62152058c8550ce9028e1ca839901f501ae15d8259054501863d480610d9a1e7450c870500d61a2c27386330c6a200c41a80a30ef202c40f687ab020e0a5414882630d621c74234846502ee19c417b84d10f5a18b40b5841b0511041e0f687ab0146041c3bc41ed8162286438287a709ce18d43ee88350f3a123c13188ae8163286438284e70c6a1f7441a80610d9a1e7421980b10a1a0a5414886b10e3a05dc0a286eb033a08420a2c23b108d02c6051877900c21b343d580b10ce21eb2058c0a30ef2286438284e70c6a20d431988030bc60184366879d00d6041c05882f7114218b41d0837109be0df43c38421075603440a286eb11821cdc14888630e390516205849d0ff5041e03086cd00d612243fd84df020e0c041d040b194321c142348463033a06840cd84d109ae1bac3a7868910e61e1c210887106b20ab41aa86b081471e9c2738635106a1f4c3ce80a301620fac1c840b194321c143ce80610d9a1e9c10787ab0416028c058819b0342139c31a87d30fc220d43b3874f0d1207b41c78145129907b603086cd0f56286438281970f3a0674375823b0fc618cc035868b08be092424e8769026a1cdc4b8829506e61ac40f687868493018436687e3020e148a0f6c177009e0f1c07d40b18f4e139c31a87d30fc220d431985e30ece1d3c42c85b906160e4c47e87868147286438287a70f3a083c3d580610d9a082c2738635106a1f4c319832d00d61d9c3a786890156028c05886b102ee04c409b80fd027e07b43f2838704a20e2c17c87d105da0924232831d09121b7a0f6c0fd0f3a2864382819d04c21bac0318355143a0ab40f68736841f139c31a87dd07da2352105c1670f5901863ce87a71432) (q (ReplayFast.packedGroup 6 0x131a227c0c70b211136063897c8897031c4b44447818e1d12222c0c7121110ee06388108873031c2a84433818e176a215c0c70aad106e063881e80db031c0364417818e15a2209c0c70b8d103e0638552881b230c3be43e1830605c20f4c4e103d10f7e1ef83e109c9102e0b9807e8807094c0d381bf0b9226b40b8806f009a073a089c11302fa1482200c39303020f1a1bfc4ef0fe9084e27a8212828313d40a0414d829a0dfa01bc17f006d044e094811287ff0f343af43f7886615120c2c43303090f662198412879f10cc20743cb886610321b7c43306dd0bc621982f080eb112c03a43c9889a01d21e3c45300e9060e0c1807482e705cc03a43c587ee01d20c0c18100e90f0e1e2807487330f0c03a4393879e01d21b6c44700e90da61b6807486a710ac03a434f880201d214ec36900e905e60bc807483bf100c03a41ab879601d20bec3ff00e9054e2a0807482a305f403a41458a8601d2094c3c900e9031e06380008227137c27e84ff0539031e3b680c708aa1d8a063c0c70fb62402063c34f06a611b203ec007018d01d60a9807d0a1a01d436481130d5a1e5c14a82930e021c640d5826f03be08ec09481448227054c03a86c9129e1c040a880750d92054c1c9817714860b6c08981710c4e06fc22243938476054a03ac79700ea1e421b2c321038222f442140758f2a0e4c1b2815300fa123c27386350fba1f3c4bc87330f360aec12c87610cea01d436e439386ca054c03e87190f2e0a4438088f9013202f43ba83f50f221e5442d84e686cb1ab41b287970d5a054c14a89e30e010dfe0a5858083bf054c49788f88253098409481de822702cc031811286cb0dfc3cb4345866a00f42da836482a7054c0cb807d0f2e1e5437384950f222294135c4d10ea1054e1c9807d02a61c043cb87950dce12541a286ad07320f1c135877507ea1784269890684d7285c13543c782a61c043cb8345078e1ab21ccc39302a61c043cb83450d5a24bc1cc83c784a60dfa1ccc15304d61c021cac4ef11450e4e0a987011252054c4178700868b1e4403e81530e020e4c05a86c9017a1dd43cb86e709320d121c9c6e700fa1e4424c839502a60e4c3804395882e1e5a025c17f00950e4e03e851109de21d4399434587ea191a1a1c45510ad0c5e12c86dc80fb1e5c03e870110660d0c1a2831686ff0a4c38c434580fa1c0405c8626862f0c5c38c82930d590d0e03e8701125209ba18bc07d0e0224a4424429d8ee61dba03ec07d02a5088e1ac883a82a3054438c41d383ae074a024c04903d305c409e41e389c60c840bf82c30279054e3cb86e70f2a1e44083c299000103be19080f880fb1e6403e80ef0ee6041c0a984df09fe1dc424f872b04760d1410481a506b1054e07787730a46127c3b88153035a069431341538f2e212c1bf8523091208ec3cb81e311420e6c05d81530c4d078e3c882f7000211542fe8462820f041c3cb4153837e0c5c0e740ef893a13f43fd852304761e5c14882950e321ab4077866502e20b14024897502a6082402e862682a706b431340ef84760c840bf81e3040208140d688e281ab02c4152407d8f2e0a5406a87970f321ab43ca80ef00de08e40a887190512000416280d9051a054c3cd807d09cd054e27d884f08ba1d5c4cb851c82a30a443cb40ef8f2e212c1958733048e0f643648775015e1e5c3ca80ef05c20ab4163879b021f203c00040ef8642210c0e080ef039e065c45f40d58f2e0354083c2950d5903563cb884b0f2e1e6447b88e90002139c31a88350c661dd406e878306e61e4422a89b312e21b9c083873281830b5c0e4806e80fb18cc3ed81b50af21e4203bc2db054a042c037407582ee27d419040438172003a01bc241107d006e01b801b0e7100ee0f2807d02a5006e00d87af004a00ec38f829105261c1c43486b280770354007400d8e7200dc00d80250f5e00343838043001d0036434803b0019010e3d7829101aa1c7a01dc50100d60f1c0c58848804b0974007401b808611fc01d801b05520954383806b026d006e01d804308fe01ac197810f003600940888149145e01d405d86b304aa246a03ac29d0c5a146c16f40258812030403a401b88fe01ac38f8027004a006c0a887ef00ed05461978a2f022209540a481510e0e0a3c07986b2821f11fc035871f03d201de01c870680eb18b43318392808700ec03a8223054201dc00e802306860c8c0878043094d0d0e01d807504460a8403b80c102220544431839480ef0a841a1807709c618b432483db124101de15184df00ed088e0f48707057604da0f4c00704aa283c13681b1094504de01c871e80eb14043d7806b0e3e0e5443a8074808708740ff403b800e12041cc87af0086096415d83c70e0e04dc2528107007504de240849f1445010e24083d10f5e001c38f840b06460d2c24f81e900f2088c0218111132201d2021c7af018204dc0bb8042881712041e8892106fe1c7c3d783950742009c46e807487a310141fc892086870d0c25043c7941e09a21ccc7b109121ecc31787ae872f0a543d74395872a031438343958e3e02ec14786b2806f00dc39c4005800a28ea124c0050491037600280dc820f001408340f1800a03c21c9c0050b3504d60028134870f00143b54359800a282a195c00509f10c8600288548617001440c42f3800a21b2176c0050e29) (ReplayFast.packedGroup 6 0x1e2c02781970da20ad439d813d0efa0dcc057887d0b2e167c4b8855f0f6e0d6c1638282827b00a44448709048e1e840008385027a026413c81a50dda15743d7413d879a160402e804b03c60b0c3ea813c856b00a415a86150626008c1e682cd00b90c4e01482b50c2a06b437682bb0da21e84444870901ba1e2c000877d06260d6c2ef87d713661eba079c843064203ca189c04f050706041c98282856b096415d8029031622b43e3413d880e04f2141c029032e0004060814502a61ebc3da87b70c021e8213bc4b10892139c26887fc81eb013c1c980f8805300a407a800484db10844dc40f5804a0d92060c2e112fe01ba024c28305b500a6014804903820c8402780f912fe0a0c03782da80bb0c8407a404984ee030402481ce80b724cc3194029809e00a406081ce80530ad4411881706e6000434787550726013c0788277036a07040df826d01a20364076861500fe1ebc04087a10626239401487b700b6017429f86d10dda1ed41f786550c8a192c2f187db0bba0eac447838b095a12cc1c4426d837e0dcc000892501e61edc47985b70e121b441ad85d904da25c4431873a856b0ad41c943378f121e3c3a48730856b09dc15a824105ae04f215ac3cd01ba013c00080f105b6073c1568171058e0aec14181b5037e10541fb884909ce18cc31a87db10061f4c15382b5066b226c3a58738856b0f4c3c0852905690a9e3c482a70f1d0ad61ad86d484fb1f6c13e8789054f15e43c2427d884226e43bd86cf06b61c1a13bc04f04ee073c1b2827d05b509e64c7877c84ef072c15342738e061e8c39a86e911ea18aa135c7090e761ed446c862a8473139c31988030a5609ac27a89828017002c24784650bfe20d4325863512f2139c3db400b8f6a1ee4243877f0e161cf427384f506e6091c005420b860607d20b4c16902eb0a4c34c416985221af441985ef13e6254a098c3931205021e0c080bd0b01006e148801a80db1a8434c82b51411006e0438421003609dc105401b803601b404382b102d20a4c098416982d21b04363825510d105a64e0872f10560f34271889109d104c635486a114221a6200dc06d0036021c15882ad0a4e04c4254873d07ee0522098c293010e09dc139801b056e0ae4158816902621dfa0b4c17507e613ac210828b087a08e42f1880311020ebc1d589ab082e0de42e7816906ce139c19c83ba8473191448a4131906604c412a895912ba09ba098c269017a0a4c50340d785261ada036c01b0e1613ac38188a50e0d009611c83208037021c15682b101ae0a4c273863d0bee18cc2f182790d66200c15b82b90e7210841d78501004a0a2c036861b02621dec00d852307a211cc214894309a628aa098c28b06e628aa012c50107c6009436783ef0ef6006c291402582ee0b6c037854502160094098801d026509e6273863b0baa18f42fb829301ae021c15b82b905620ab421082790aaa0a2c1b183e30882133c0b28489066a283435043358912283436083550db6124c39a42f384de20941338a010d410a2e2ab843e84f3108431985e3075e0e943a3863d0bee200c3618a2b11da20dc0b4c4af0b96162c19b843d07e205a206bc29301ad09b640185e30842135c13683a881af240406b80870842178c13b889284db1344235894281af0a4404382b1074a0ab421080d709ce18cc179827904da1c1a13cc7db0af209e4499426d8a0209544c882a3032a13941c1856b051609b2179c6f30e5e1a8405e856881af1cd438182550a0221d441982f30eed021e043829309ce18cc40184ed0b35021e480859b05260dcc0008421074a178c40189350e8e0ebc44989990a5e035c2c884b907de139c31a863d0fa617dc1c5843d087e021c19a845e8b37000414884e70c66200c44d87068b23288434c89dd0d41160602783cd01f513b64cc856909da15ae05e80c51066185a2b4c87512ed155e043843c8aab10842b8414b88920002074c08f0daa14d4273863b0baa155431a88350c661f6c16d86cf0aaa17240008579036a254414686bd029626cc2f786bb035a03a41b281848aab08ac11d86cf0d76124c26584b1000114d60a285348aa702644d240e189c603822a8c2910e1a0e061c0855113a2154c47745358a6a10ea2a9c833133a28f42f4455193a21ae43e287248a8b01bc120810b01a9130e1ae84c3122d150e0cb826e8a5b1f4c41a893e8a5302cc2f442bf8a5a1c5a0fcc17105b9053644288050e91027e3be809f0e5e053438b8149057e01bc195852c8293095416e82df00de01ec0a485090542209441981f8829b027c39782bb13160b7c0a6806e813f027c29445418596059c037818305c514a621d85290a6b05c40c1800488af0404081846688770b7416f817300dd027e4e5809f0d8e1aa414982890e2d027e3548163022a1dec3bb85350dc619fc3a184e70c6618d431e863b10061f742fb85d503da1dfc04f87810b86129c4058883094a0cbc1e7409f8f7a124c3ec886f013e111c117845703b610ea29ac77d13c614a6294871689430c8c19784a08a5b0a4c3544529852613b227cc173030601fa095c12b0a5113b64e586a8898f16f42f644a789f62032016c9490059120651b80f683a7153c20740c7818e074a19dc0c7067511fe063880088eb031c5144467818e1f4222bc0c708ad117e063896682d3031c0b44453818e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c25586050c89002e0e0837d001601fc4fe842d077e0eda005c2c709b207040da8041011e0b6c3da826109f20244368800b07e61cec42986450fb60efc18187a1063211544df405b89f20b82026c13d000200a401181c100b601343da405b8f5e1edc35a801500b901260e086b500921ed402d80a900bb13e404e82da80b701243da86b50e1202ac0e0805d02a60fb4469805b032e136a02dc0490f6a1ad40e08709015601740a982c705da1c2435a80ab07da15dc2f982c7070a1b44065816312da1064003805b0e760964320405b87da214c328864b0afe177402d84d880bb0b1c24182e10832056c13084f90da20fb42bb85f30fcd016e023884080930e140e0804d058e14fc27d884f00920a243ab845d064a0cbc1e7851c809b013435a4049828a037420582e0804700a409e86b510ce008c14382c7009201363d787b7002a14d2024c2bb02e20204163804d039e23640cb80488047219c0118709027a10340148001080e096439d80470f42073c3d781ad03561bb2011c867005204f435a805d0f6a03641468023050e096c20380ed01be088c02d82db081206140be40ed93420a32011c6b501b20a34038804d039e0a1c271825b080e038c1ac802312ad03760c1814505c103663da8535058e02a63db80150f5d017643380290002017404ec2c70f6e13ac15d873b0a1a1ebc04e86570fba2364288405d80ba1bb41438549080d017602e87a0813b0ab416387490f6d0176384819d06861edc18b873b03461eba014c1cb000200a403782c504761bb43d7822b051a05640b587b710ce1c2411e87a0805301bc162823b0dda08ac0e5828d135a056412c873b09c21ebc3da849509de161c3db80290a79016e203862d004627da024c7a10e121cec12387b70d1e1d543da8049112a09ac22c86450152027419688030a9e084c0a0840e80931e843da88d9128a1192014c4ab100d009e45c88268017141c167825905460a940aa8006801308d44a34007844a14f428c85031165001602780dd0092009c037813d001200a402d80ef01a20014003800b0132008c0fe860b09ce0dcc31986350bc61f4c4bd88d10bd2189429f827e8017016c02581e901f605dc0ad805d0052001c1ac813d001200140938049004e01bc18c835d06de0c8c192818f022206b4005827f0a7e139c31e85f708860fbc1f686d280170b0c218822903d6096406a4007800a016c0938049004e01bc00483850052001c0c5818d0016017402582c305a608a42188325060a0dbc18c400b8092009c0378029034e069409e8009000a016c07780d1070a00040cb890b0b92290c15682c70bfa094405184e7047218cc3c485e312f50016024802700de00a402d818101f600241c280d9034e242c52181a50132065c0008005028a002c13986ff056a1e22002c1810009002e09e800906e60124013806f0052060407d80ef070a069c4858a43034a0264000819701ce05140a984e704e618cc31a8455106a028c005870712e21ce206cc02900b606040938049004e01bc1ac831906d20c3202dc05b0052069c0d2813d00020e4c2e482ad058e0aec12885fd09ce18cc4018337066a028e4b5870c80b703c4024802700de00a402d830d062a028a02dc60b00b6097c0788049027a002401484e70c66178c40180d901a203b4098800f036617ac107897b0c4a17a429f821e81b3000414682ad058e0aec2f487290e92003a02dc13d000200a402d86110bfa26c42f5405b827a00040148197035e06b438186d701821c1a024c02903820714190804900b5030627384930f81028e00f863880b703cc04c805b01820aec16382ad04be00a40da813d032e028c000813d04ee0a72060c2c7055a00a401181bf036a04f400080c1070209dc00740c185760b1c156813d00021c3437984f508921c1a051c1e30e7d016e01481c10642071416d4027858a0722004c001027a00a40e681c701ba049c0138283079a028c18c835d01de034400480d9018207d4305800f0bd2108402d84e683eb012c04c813d137a00a40cb8001034a172415682bb0bfa07d4128829d092608e4377429d827a00a40cb870703c61ce211cc4b1047109463d2879f101e1cd20fac8990f4a1e7c0a68734818305c41b785c9031d002606e8127079a0c640c08369053a05c4060836d0b9207ec0fe800881b30b1c14685c901b207ec0fe818f03ea09fc004839f0a7e02dc1ec40a3879a037401481c7039a0bdc1ac825106220c040c581a501460c4c16385c8862704f406e80010052065c189817f064207a40b8822909560a8c41e87a50f0a1cd427a832712850c4e2c080b700d200dc186c17105b50ad637287310357091c2ae40a3830206ac4bf80a3016e0f1c03a806902a60c3401b832f02e201fc218822885070004014813d01ba009c491860f034a0a0a013c127035e009c01181ad05060f341ff81ab00960c6419f836e85071dec3bb86fd05321b8a13fc2c712260b841788180835706040d580fa83c7166443e40ef908603ba09ec13d02ee078c05b858083c704f401488890e121e84000845501ba1e2c3be837303c616dc0d286ed0f5e26cc2fd827f058e0aec3db89710e7509fe09e877d03c617242db41e3827a05dc00087a101ba1e2c02780f3026203640378985058e09fc3db85e50f5d04f601488890e121e84000845501ba) (ReplayFast.packedGroup 6 0xcaa079c19b0342077204ac1ff0081004e1ba841d09e60c6c09584e7096a18cc31a863d100604fc3e985f7006a05543f080f3051610fc20785b3105a004c08b80950a9e0bfc082412d89e224c204fc09f0df900ae0158141031900ae0c6802b0d42059c0b8402b87b600ac096418d894e04b20a0c141031a14fc096c12d0d71063612a80811106147c43583bd014a0a12096c12d0d69050635a86a102ce20cc0a041678a7e1ae408186b48283185c040888310d6147c23d86a100ae040c35c85371302059c0c6808f0281063613085a5056505c604085210d6a0f5409686b88283148444183ce825b005c08189190d3a277c179408988aa12c4319863b0fb6200c2ea88b10f7e044c18480890b8216ec2ca847f0992132c1b18230820701ac34f82b109ea052c359408f9066281c4f040818d661abc040804100d61a7c28086a109f61ae415886970666015c32f86a30d6a124c27386330c76200c2ea886f0fb2158c1a8822f088d020603584e10f920cc2035c6b5002f000402686b300ae020435484e70c76175431f85a10c66200c3ff8017001a1a8432f86a309ea21bc3ec84b10e921fcc08982ad0b92185c035816b0b1605c42668497045e16fa035c00d0d42197c02089e30d3a01ac34c80af10f9005e00686a100ae1acc04086a90cbe1a8c0cb88490d3a000427386330c7e18d431d87ff100615fc3e985d5009a21bc3ec84b10e92044c15685c90c2e023c020808d0476122403582db1256082434c815b002e0fbc0578840811f05ac2c581f302e10206000808f0d66003435086b909ea015c35784b109ce11240958633055a10843ed80810d56138c1df847680af051402b86b90a8210ea02bc5350d6a05140c786af0d661a7c21d82ad02820f8c1a781df02fa063434b86990d5211cc1de851f025a010405286a100ae06542734057849a13d432f86a3035217ec30185ff0206200c2c782f900ae14ac0fb84c5067906a632f86a308d20bec17c80ef0ab616a20a0c145031e148427089df04cd040e12685fb0c060cb4401858f05360504109802902060d4411781f6832b18d441a87d30c660cb40a2818f0d5e1acc32f86a3032e065404c81a907c60d3c0ef818d07221a5c34c8473077a01040cf819905e6115c27a82b1124d06a60cb8145031e18a429041a3849a0c720cac543031f063c34e40e381c6139a0c7c6b50a6a24620c6c3c5069e21aa0c5c4c1008104ae09584e6831306a446e81a910be082400e8614830b20241ad417388aa20c43f941718b1613220b5c45b08f1050e211814282d30934158888c82ab1a04145841a829f0fb4287405b86a6016a09ec29f088904e600a869c80ef01dc368408590660212096c4890a3d043e22a82f908a501de03b86d309de1532074c29505221a6400286be80ef1b2c03b80a382d21afa042c9f3147a17ba03bc08f0daa03a4156810e80d70104046823b0ba10136002808f0d720e0438682950099003600282bb04b2140414381b5000e01ac047800105ea14d40ca84e70c6618d43ed883502720a9c006807704da021203bc0a30f49003615d82590a020a1c0da808f0002001c17a853500d6065427386330fb604e415386350fa601dc14b88a9025a09f413683d1001a283209cc2bb04b214044558077123a0f7c088412d93c6001c002857482531a7c1f3870e822710744b140f387ca0e2a078c219042903be27a829b03ae115a076c22f0689038e31f86350b4220d420840df845e225a048c4df09fa13fc1c383a0811312c418485c10b76024444284cb01120d7c21582b90895024624684970312258c209407781220aec12c807681bb0a4437e40d984be26bc17740cd89261322054c0070e41027612080b0804b0094124404180821b64376809d0dda010436c82930d3627bc1378267017202a2065c1450225031e0b980cd05b902ae50a84668153095c2d6408d89960234264409d85221b5a029c24f13b50106029804113de1b5a029c84900a50246035825904c208844da408d8112113a040c00113f20a1a02dc06f00b501762368471042e06ea02ac20b0745014e36b80418dda0a54020404987f2227a020c0050d3500a602a8053049a031a011c83311122334137400b896e076c1408572800f219c01181c10052000409e86b50e1201243be804d058e1ebc005878b00ba016c040816b000e1ed41ee873b09de1e8402088d91346108c04882db032e128c04681fe80b7054c02d408180e20bc40718080812313bc3e789a30c9e065c0ce85f70dda25b411f86d0810314140e0832f08ba213c29f87b50f5e24943b084070e7622cc27787a10942268c101812c80bb008c0df81c1009a185403f8139000204f401480490efa002c09382c7008e0c0c02e83190102120c0208152810305641a9892506de138c19f850a80bb04f40008029004601343d787a10e12115409c80490efa002c3c582c7036a1a3c3aa8129008210640a7815905c224943b0853f04861cec3da88d909de1f3c4d186450c9a193c0ce87db063a17542fb888f06f20172020c13d000200a4011804d0f5e1e84384845500921df4005878b058e06d4347875502d6001c3da88d90082034444383ad05561cec12384ef0f9e268c322864d0c9e06743ed831d0baa17dc4478379074e017630c84b30ae2113a020c2c7124a1d84270873b0a7a)) (q (ReplayFast.packedGroup 6 0x3c060805c80ef0a6437a8669092611541f784e70f9618cc31a87ff0332067c3ed87d30a5a05ac08780a105f211f4233405d819a003c06380e7138a0014390803d009e06744d982450c0617fc2d0864b04ca195404c80af0f6a1df441181ff0b86160402584810642082c2458219044100f60bb800f092600f402e81af00ee07e4124407785321c2c10786fc80bb00f40bb800f0f6a1d94249819d136617fc26a864b013211842c0877c807b05dc0ff82df01ca08a2008c4550926058c27387cb0c6618fc31a863d0c7606640cf87db0ac21f4c41a85f70baa118c3de80df042e01dc01e8011013616c407585af0b0a0a4c02e4217821e1d32104c499086907e60cb87ca82a308240a8414389a6050a0f7c5130d41034e4f787ea816702cc30a405d80ba034c184413b8276108c44941eb85f214b20f3c517134e192c26888c6838f0fb432340db9106147c06d852082a7025c37940c782a6079c0e3821f018e0b7a0f3c21d00de054c16e81c78416054c0ac41c186d210020dec0f70d6906be05b858082eb05d405a8130824b0fd4108405780ae1ada091c07f03fa072c09580750542049409181210c5a0d6404a416182c2109440a416784ba0632032c16700c903363d080cd03d502962808a31014a22d20b8c1c707c205c20d4c1950031033606687a104a61c6c0f7822a82970ab40a541a782f60b6a06ac0d5021601fa0c1c1c702da05ec0e081f882e30b7416f81a909f105660c188fa81cb090410540db83ce0452066c267035e069a03ac1fd042e08ea00fc17102aa007c0334069830200141c980f501ca056403a83c906ba054c00084b1019a1e8a010c3c30302013c07a80db00de04240de807f06d200dc034802106920c3c03a4249816a09ba121c2930df108fe2708520847704ac1514239852a1ada11bc2950e1508564198a1283bb02dc4b281dc84170854105807e846b0a4c39142318e460a44385422b85261aba0f5c1eb0e0508a60bb82e28267017c099408d8962191432687db100617543df87f3011a1d020c6c18d00760434154406580ca0522097c0b513c9045608a83ce819f04540674069822a01a2033c11500cd044608a8110801b04bc0064133826600320efc1df001905b60b6800c80bf017c006406380c60032059c0b3001902fe05f800c82430484006417b82f600320bbc1770019089e204800c816b02d4006406580ca0032086c10d00190496092800c8217042c006412382460032112c52707ed088e29382d482a314e40a842218a6e054210fc53b02a108761a9815082a7054c0a84219897a054210bc2d102a10856165815084170b240a84209885a0542102c2c102a1080e1638150840314cc0a841ff8a7e05420fec50702a107ce26b8452801713dc005406d865201b2079c19d01e500b61f781f28023004401641f785ae089a0f0c9ef03c100ee12e803a83cb0f140fb417984be05e209ac40503c901b600686a100da04d20fbc14512b507d619083c1131e0c2a0f9c0a702c6047a0f8c4ef048e22020d3c1a70bd507be18f88330bd5004e1f2801283d707ac14880050e3507ae12f81790d5d07860c2809481ef062c47989e4808b185402280f6835709342e2407d87fa003200cc07d13ca006400e81ab030a22cc04a417983c226ba061c0c3001905d60bc800c82bf07c4212834c820b1084258835b020a05942ec85dd02be200c2fa8943113623ac15b845e828f0614171408d828e023205bc0b7001905463db855107021c343db88b7000a1c92051c0af0fc102160a8800d801a1b1c05180850d7903a624c839481730f3446b407788ca118c0cf81990a8d016e05c885c801b1b4403b800d0da618bc02d4077801a1b4c03b86ce80b71b4436a805b001a1b4c1f6800f09ce18d43ee851700ef123c365405b81461af403b86bf04a6016a03bc6d102ea1b3c0a980a30d7a010c03b40a381d21b42006c6cf001a01de03b86c0801b1b4400680a283d3197c002866c83c30a5400340a186ee02841c6410f85f6043a05ec0bd140d015602a839c831313f40f04041831201020f3c1ef14650026004804083cb274c02041e3903a010201dc03b008102960f780a483c30ef40204135826a01020eec72d0081076e33e804083af276402041cd925601020e5c2d9008107264738040838f087c02041c58cca01020e0c21d008106fe35280408367194c02041b190ee01020d6c4bb008106ae414804080bf017c02041a9846e0102034c1ef00d106960f38040832b1274020418f83de1292031c063008106360f28040830b08ec0204171840a0102032c0650081059e24f804082ab080402041498412010209bc1ad008102760d2804080fb06c40204043865602740a4403989d61f32007c0390e3e003c03e887f0e0d003e01c871f0086003c507870700721c7c03ec00502a9003e002800f080601f201cc0430072059c3834043826e1ebc14986b302e2010c38341718f5e0a4409b405b82a6016a09bc7af001e1c7c00286b3052a23bc383405b858e0b4c02d8482801f04dc0078706826f04dc0aac3970d6504de0aa80b5026e1c1a0aac7af000a1c7c14881550e0d04de0028136808720cc021815482cf20cc5078155931a09ba007c8331336003a0a0c955008104fe4dd857880f301e40b7830a82570784020410587de10840c24025804a) (q (ReplayFast.packedGroup 6 0x2a43478755001e03341f78163017602fc39d84f50562058440a841d018e15ec2ec85f1005a275c22880290b96169c32b8712818f058c27a83ef0562205420e8161065a200c014871310de04b401681c30afa17cc10d40bb87de02a4347875501761cec05fc889104902ee066800f08aa000c24984f505620934005814d027e20541b1835f037216fa04ac77d015201dc00780cd0e12067412280af04ca16743eb80be80ef12140018095010a003c05d84eb019a22ec32885a10e1202a403b82450aa604c2061c001000619342ea864b0bfe191440187db001e13ac0668493096211544c387f30f7e132c264811302bd02fe4d9800081771ed404a814503be0214242800712de0704055c58901e9024e04986b4812b1214041c001019a1c240ce8003001e124c31084b108aa226411e836306be17ec11685e30fb6200c458872705d2044c225807b061210844a1814308e901ee2dc85c1086610ac27884250fe5016627a81a2808f02d406186a8807b0fac24d81ea80330a5402b40098292007406440038032031c06680030106031c00c8009000600f4066800f091e071c02389e5017e01060c5860e8007025401e80090032143406380cd004606144f2877d01320fb43d788d90a9617cc432800302c6275402c873b03fa081412a8685038a010403d84a1022101661f6854b0be625b427788e10fda0fa4465865105f615fc0ae802d084e159c02c400387da0264347875504be27a44f5873b030e13bc287893b0772192c17d83770bfe000c4c38000812b0064063809507e600f400481bd011f023c0664095818e006401e8009037a0334007848f038e013609786a9008f030c4f240098032031c00483f3012a1c2406682110e0d002601e804d012a26bc10180ab038a05b40bd807f0c2204dc0238008812b05e4026407581761842026c019018e033402683f3011e01d2041c437001d01d602687090d6a039400780190a1a00f40c280830e7607f410281cb038a09e40bf832102de1df403a812b09c60a840d981110942007a041c03d018e0064066877d048e0fcc24785170c9617fc328857f009e208c041815b000200140c28987032e073c1ab809504c624da041c04f01521a3c27783f3091e145c32585ff0ca215fc32287db0b46160407c8099131e03440d88001036a1154238846f04f61efc18384c3055e231422781650105039635a80af0032031c1f9850d007a039439d820511b2071428b815b06421944095857f054203f408d40e58032031c066800f091e118432585ff0bba19140f887db015e18ac0cd81a1048e13bc1f9839100021a3c22a81f30769013600c803d019a0134072800f02161aa40c281ef040a03a416d410b801e144c0bb80930e5e08140e2403780be00da074c20502da05ec09140e58d6a1df4049c177035d01360668019018e0fb4026808f8422003a026c385007a006428680c70e12023c35a88d9030a05dc0e282ad040a082c100804f0e76017c049836b009a001c50280fd06fd013602f8177026600341e580b307ae064c0d8402783c6062c3124019807a013400c87b5004e1adc14980db944e1c8a06ac9e50316279a055c2030b91009e063803d009a00643da89e5042a1dfc04c80cd0eb21a4c09781e307de18940c387b109ce00043198635004e1f6c3e982fb05f207cc1c64019807a07fc0c480c101560a4c4f8814100321be2055c0ab005503064f789f1104a006449c404d809a1c2c06086b7052a1ed2060c06f0f690136026803d015707fc0a381c902fe082a04dc1850451023e0c280aa80df0014118405d800a1c5a01ec00100de0334047803d018e003c02e820900231a4c35b875900210176063806f019a00f404d808f001e124c05c805d01d2065c06a825f04de071c50180c301821cba06ac0c70526071c35480c313c102e624987cb032e27b2037c08f013600f406380cd08aa003c249806f0eaa1a3c35a87b50caa191432587db0bba17fc4c384630332085c011877c80df1d5434787b50152008c3be83ed01721cec0fe820504aa0a94085806f138e048416d40b9892611540f684ef049a079c32289a3063a1f6c0cc810e81570b7406a82e2811f170c04d81ff1106147c06680c7007a02e40c7848908aa003c05580db011e139c31986350fb620d439382e7002103560bd820a8173170c04d81ff018e02e401180da8173220c28f818f015720cc055899303f502ae05f81fa813700f406380cd013602ac05c870b041203a4379896f018308140fe82cd1156096408580d500de069a05cc239033a0172055c03d0099026e01e8076809b01344b74077800e25ba02ec4990f9500f60668455018e001401e800f0926017403b809b015603040cb84e7041218d43bf883509ba02e2055c49308aa0fbc27387cb041218cc31a863d0332067c34987590e46178c3ed87d30a5a17dc3df80a105f2114414f85b90836214409d841f061202aa04dc1ff0b86147c2908833068e0c7c0fd818e80ef0334063800f00ba0a6401e807704121c2a03bc005019a031c007805d05321bc4249803d009e11540ff85c3004a054c12680770dfa0f3404d819701ca049c27386350c7620d42ea846305ee0c641ae84c9095603ac105822081d700140bf83b281cb170c1be87d501ca04240c9861081cb170c0ff824100de082c0a8409b819a) (ReplayFast.packedGroup 6 0x6400180110016089404d86b6803b00441c2802b0033000c27583850022033401987f9001d004600e801900221df200ec0110016014c00e80210f6a14d406c401d80a6000c008800b09d602a4003818512de009c4f289ef013200dc01c83f50e7614543228651065a15fc0b481d103c20554028834b003a047c033815b00e601c411182da806f004401b80538022002c0c0805900a61ed202cc0110016000c2758181019a07143d782ad1176191440187410001015e3a4800080730044005803902821c2201cc011051e1ad2013c011019a123c3d740218e121ed40a281890181004601080850022003c00184eb0016052c0e24011804202140058011004e00140b88057028a08da013c0530461004600780030022002c010802703be0162013c02100160352010c019004e00e43bf80210ef500e600c8027028a14d4426809e804f00e4005805b004e015c1498069028a079402c817103120d3c3a940698016036a02cc14500b1016e02d8039801e0fd401c405b804e015c14a89af0a6a1c2a013c05b001e0334092800b004e0604029405b80b6023c034403980060334247803880b7002c1fa805a8077142401d406f90fe062c05e403d90fa04040794019801e0064027800b000603340c0813100de00f403c898e80df0604098804f010e002c00180cd00d201bc03a8079800223240d8406f800613ac06680050016061445d82910c8a010e0ed87db023a000200cc019008500f601e87b4803300a400c40698016016e0c0806f00a705140a3403d828a05f40df401980160064029803d028a05f402cc23f13e1014e385814502fa25844868524802313ac008402180420332021c0070d6a008c4d7403d842a2792019c03300571ed4005802b0d6a02a401b828f0e120304192832f09fa065408a8522806f001c242896e805700ac019c77d000202a4347800f019a115400184eb0016123c046814e80571df400080030016061400780f70e12033401588170eaa1a3c054837308420414122817302ee13d416d873b01620c5401b402b800600ac1f7800b01ee1c240578185001e03343aa868f015204143c58033032e06840cd8109036a15e4303860d0c121f4c2fb8659119e0284228813d0e8100ce001802b0016003c25880f70e1200b424480a90f6a00cc39d8501007a01e4025807f016204ac150852307b6044201ec185039a033a019c87d113a1c4a016c0cd08aa000c2588899040e17ec2ff87db1006188c45882e90e4e0834089888506120d7c1b1807a805700140058185000605dc04d81c5009e03ec07c81570f6a02cc04e81b100ca07dc0c883fb031a088a008c8a50199002e008800b0053033400780218b06000a008c0210022000402c80cd08aa000c00784b10016124c27386330c6a18ec3e587db106a17540cc857908c6132c26489c303760be411785d280430044014800b005600843bf80870175008601580110052003c00580bb070a06040ba839300b604c404c89fb131200843c684e70c6a18ec3e985d5121e0f8c034402b8022002c05d814502b2060405540118052002c00780cd008600ac3918001000a004405c402b808600a4007800b019a124c015803d10661c5c30e8a3d0c2500ae00780030016033427386330fb600ac01988b1000100ae005883300a6003c0668493005600b449e803d9092065c04a402d8016003c06684930006139c31a883505ce004c31d85d501be18f42fb803d0fa618cc401874d014e0fbc26984d706ee0e3c01a846505f6172c0cc8467005a15ba029c005139d010e005805301ae00a400182250eb21a4c000804301061cf40cb808880a7002c0298029052600aa029c02901ce20cc18f82e5097e0004041819701120bca014c0a500a600a405f86fc80b3000c00580cd001e139c31d85d50c6a20d424984b108aa1f2c2658059099102fe065870a81770a4c02b4029814a1c2c02980290a6a1bc2014c0a50e16014c138896f028a1bd401286f300520002052c05300160a5402b8005019a003c0058493123206740c081310132038a029c053001e000c05286f1000a04e2052c0cd001e041c00540958f960002044c003001e12c4066849309ea0ac409f875d036a2732041c00f000603342498a2d113208b411785fb0bfe1f6c40186230af2221413a835f0895014e001800b0036003c066849309ce18d441a82e700a619a403bc0890001014e148800a805b07540ec81d2805303340078003056204fc018802c8017014c1c2800b0052000400184eb001e033445d864b0bfe124c2588455134626544a0805988c6067c076405380161df434787550152000400184eb001e033445d8645100611544d189950e82014c0cc819f045e04f2014c0a90016000c275800f019a22ec34787550185002e005802300161ed404180ca80171ed403b877d012a097c4e28029028a10ec15680a50e76000403b80a9049a000c27a80a71392001c3478755019a003c2498455001601643c58373035616342d482fb05f203ba02cc003019a1154126800f0926002c1d2839900b217ec44c8463032e067c17c826701de03842d483070c1222c202cc0cd08aa000c258824d09ea0cb43ed880300b20a6c458853106ea03fc18484c705f900b6066800f08aa093400184f509261d2409f89730cae196c0db85ab0b9a043a014c0a70006)))) (q (q (ReplayFast.packedGroup 5 0x6c40da85790c0e20d41ab81550912243403080488027005400982950052005a00ac009002a002c37e8a2700250056008800b002600740018a27002a1c1a00ec06f0d39004e004800b12de0afc4f7818b04ce09bc05e80c50485003600e800f0006004c008800b0019007600e802114060a4c0094021852a004a00ec013003a008c00180110042005438f40218026007400cc023051e1c22009c0130032001403540198026002c0088003044a060a009c00b0006006428680130042089c0138081026a148c0ca886b020601b2013c00b016e089c1e6809103ba0152010c01300121c5c06e80090d52002c02381e3035a183a00ec0090ef900660058009009a25bc008800b0006089404d40138022024c01940098012003a006ca2700290026004800b144e009a004c00d003a004c00482930cd9004e00680e70006007427386350fa618cc1c2800b085e0bac0a086f4801300340738003003a0044273863d0bee18d43e9863310060e140058019004200ac1f78163014e114446787bd006a004c378818513ca27bc41289f10df206a400440138022000c00e80cd09ce18cc40180130b9614ac31d85d500160ec415b844f0fbd00ae010800d003a0a4c5014027801a000c00a80108043003414a801c803300740068019046900360058021001a27fc002800d8042000c00e84e70c66168c005800d005e00c40f4866911be27bc179400d80060074066801109ce18f42fb800d07de114431a87d3125a18ec2ea86331006002c009802710de1f64227841b0fbe111c2488432804f008400e801109ce18d43e9800d07de24b401c812880430074066800d0022000c273863310060fbc31e85f70c6a1f4c05788cf006a0e3426b89d70146114449680a1106a1f6c01385cb067614ac0788000801b003400e80190042005e00b86b680430014006c003003a0034501802109ce18cc01584f50e22040c005812f0cd200e2015c00d0056164434e402b801a002c01b8669001a00742738a030c6a1f4c01588a70073000c00e80110036033403b84e6806f078c05a84e904d100ae0068003003a0044501801b004202640bb800b0ad21bcc37f8185038a00ac15e80b100c618e418a830a805714040b38611016a21d2006c003003a139c319800d0016200c148869f02ee07141568056801b0074013800b004200340158197006e1c3c0c281d700ca1d4c03e810d0d3e05dc0e28133016100de148801c80570334008801d09ce18d43e987e113ae229c41a863f0b421f942ac841305f6092c132400d803a003448c4027852207a2006c177003a02640058291038a1c3c058805f0096105433c800c8043) (ReplayFast.packedGroup 3 0x6143ed8803116215e40898309036a16ec084847f032e00b200ac005001e1c2400687b5019a004400187e90ca2168414786b50c8a200c196864f048a0fcc275800108aa1fdc34780090016005404b82b1042605a43a587130e820a6c2b184b7020215b41bd803d0aca164c2268439015a045c08c803f04660d8404540158006002c0c28011044a0caa009c0050031003e01180058012004c002805d000a004c148800900161bf40f18040800b003c0028012801f00540098003019a002c1488185001e139c0218632802b004c00180cd0022002c06986f10036061437f837d078200a4385800f0002013c3ea8611013a)) (q (ReplayFast.packedGroup 2 0x20d42d58109036205a41b88197131e074444c804b0366122400f4017800a0024411800b0002140400b80eb0162072c4c78044802f002c0028501026a00943d78185001a0e9400b85fb0032122c1fc851b034a00ec00f807303e900661be80050012208c0668a0d073612240304017819a000c25880110016) (q (ReplayFast.packedGroup 1 0xcc0028721000a004c35a80030002002c00a80090f5e12c40078709030a09140668455001a208c0278017012e13d41588713027e197432b81b50682) (ReplayFast.packedGroup 0 0x1000a1d52000c001000a001a000c0050022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h64 h73 h84 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1124 u94 94),Z2369,Z3780⟩,⟨Z334,Z1381,(R u101 Z2736 101),Z3922⟩,⟨Z605,(R u100 Z1749 100),(R u121 Z3138 121),Z4027⟩,⟨(R u96 Z803 96),(R u121 Z2102 121),Z3469,Z4139⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1167 71),Z2388,Z3827⟩,⟨Z447,(R Z1494 u94 94),(R (R Z2800 u114 114) u120 120),Z3944⟩,⟨Z679,(R u101 Z1890 101),(R (R Z3207 u94 94) u122 122),(R Z4047 u124 124)⟩,⟨Z884,(R Z2168 u122 122),Z3570,(R (R Z4155 u114 114) u124 124)⟩⟩,⟨⟨(R u84 Z179 84),(R u96 (R u84 Z1225 84) 96),(R (R Z2460 u44 44) u64 64),Z3866⟩,⟨Z484,(R u96 Z1583 96),(R (R Z2855 u115 115) u120 120),Z3964⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),(R u96 Z3300 96),Z4084⟩,⟨(R u84 Z948 84),Z2253,Z3651,(R u84 Z948 84)⟩⟩,⟨⟨Z288,Z1296,Z2560,Z3896⟩,⟨(R Z540 u73 73),(R u96 (R Z1657 u92 92) 96),(R u121 Z2941 121),Z4007⟩,⟨Z765,Z2026,Z3339,Z4119⟩,⟨Z1051,(R u101 Z2322 101),Z3713,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1128 u94 94),Z2374,Z3787⟩,⟨(R u7 Z344 7),(R (R Z1390 u92 92) u123 123),Z2753,(R Z3929 u115 115)⟩,⟨(R Z625 u5 5),(R Z1787 u36 36),(R u121 Z3149 121),(R Z4031 u124 124)⟩,⟨(R u1 Z814 1),Z2135,Z3519,(R Z4143 u120 120)⟩⟩,⟨⟨Z87,Z1177,Z2408,Z3833⟩,⟨Z454,(R Z1498 u94 94),(R (R Z2805 u114 114) u120 120),Z3951⟩,⟨Z689,(R u101 Z1896 101),(R (R Z3232 u59 59) u64 64),Z4052⟩,⟨Z895,(R (R Z2191 u44 44) u59 59),Z3593,(R (R Z4159 u115 115) u124 124)⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1244 57),Z2477,Z3875⟩,⟨(R Z488 u73 73),(R u96 Z1588 96),(R (R Z2880 u52 52) u64 64),Z3973⟩,⟨(R u71 Z733 71),(R u101 Z1940 101),Z3318,Z4088⟩,⟨(R u84 Z1002 84),(R u100 Z2260 100),Z3666,(R u84 Z1002 84)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2567 u52 52) u58 58),Z3903⟩,⟨(R u28 Z552 28),(R u37 (R u1 Z1672 1) 37),Z3105,(R Z4011 u114 114)⟩,⟨(R Z779 u32 32),(R u100 Z2048 100),Z3382,(R Z4123 u115 115)⟩,⟨(R Z1072 u69 69),Z2335,Z3733,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1139 7),Z2378,Z3803⟩,⟨(R u71 Z369 71),(R u28 Z1398 28),Z2765,(R Z3934 u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),(R u116 (R u100 Z1856 100) 116),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4036⟩,⟨(R u65 Z851 65),(R Z2142 u58 58),Z3545,(R Z4147 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1203 u20 20) u32 32),Z2434,Z3854⟩,⟨Z460,Z1566,Z2811,(R Z3955 u115 115)⟩,⟨(R Z701 u94 94),(R u101 (R Z1904 u69 69) 101),(R Z3237 u59 59),Z4057⟩,⟨Z907,Z2203,Z3632,(R Z4163 u120 120)⟩⟩,⟨⟨Z247,(R u57 Z1253 57),Z2486,Z3879⟩,⟨Z493,Z1594,(R u57 Z2923 57),(R Z3977 u124 124)⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1973 7) 37),Z3324,(R Z4094 u115 115)⟩,⟨Z1023,(R u37 Z2291 37),Z3691,Z1023⟩⟩,⟨⟨(R u71 Z320 71),Z1341,(R (R Z2618 u52 52) u59 59),Z3907⟩,⟨Z579,(R u101 (R u65 Z1698 65) 101),(R u57 Z3116 57),Z4017⟩,⟨Z791,Z2064,Z3390,Z4129⟩,⟨Z1077,Z2344,Z3758,Z1077⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1149 7),Z2382,Z3823⟩,⟨Z440,(R Z1469 u30 30),Z2771,Z3939⟩,⟨Z657,(R u100 Z1866 100),Z3187,Z4043⟩,⟨Z871,Z2161,Z3564,Z4151⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 (R u84 Z1213 84) 96),Z2444,Z3861⟩,⟨Z480,Z1572,Z2824,Z3959⟩,⟨Z705,(R u37 Z1908 37),(R Z3260 u123 123),(R Z4061 u120 120)⟩,⟨Z935,(R Z2220 u123 123),Z3644,Z4167⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),(R u57 Z2497 57),Z3883⟩,⟨Z525,(R u96 Z1652 96),(R u57 Z2927 57),Z4000⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1999 71) 101),Z3331,Z4099⟩,⟨Z1030,(R u101 Z2310 101),Z3707,Z1030⟩⟩,⟨⟨(R u71 Z330 71),Z1358,Z2722,Z3914⟩,⟨(R Z597 u92 92),Z1729,(R u57 Z3124 57),Z4023⟩,⟨Z797,(R u57 Z2076 57),Z3445,(R Z4135 u115 115)⟩,⟨Z1103,Z2361,Z3763,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1125,Z2371,Z3783⟩,⟨(R u7 Z337 7),Z1384,(R u101 Z2740 101),Z3924⟩,⟨Z609,(R u100 Z1753 100),(R u121 Z3142 121),(R Z4028 u114 114)⟩,⟨(R u96 Z804 96),(R Z2112 u73 73),Z3495,Z4140⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1169 71),Z2389,Z3828⟩,⟨Z450,(R Z1495 u94 94),(R (R Z2801 u114 114) u120 120),Z3946⟩,⟨Z680,(R u101 Z1891 101),(R (R Z3209 u94 94) u122 122),Z4048⟩,⟨(R Z885 u20 20),(R Z2169 u122 122),Z3572,(R Z4156 u114 114)⟩⟩,⟨⟨(R u84 Z181 84),Z1235,(R (R Z2461 u44 44) u64 64),Z3868⟩,⟨Z485,(R u96 Z1584 96),Z2862,Z3967⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),(R u96 Z3306 96),Z4085⟩,⟨(R Z969 u115 115),(R u100 Z2254 100),Z3661,(R Z969 u115 115)⟩⟩,⟨⟨Z290,(R u28 Z1302 28),(R (R Z2562 u52 52) u58 58),Z3898⟩,⟨(R Z541 u73 73),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u121 Z2944 121),Z4008⟩,⟨Z771,Z2031,Z3341,(R Z4120 u114 114)⟩,⟨Z1053,Z2329,Z3716,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1129,Z2375,Z3789⟩,⟨Z360,(R (R Z1391 u92 92) u123 123),Z2754,(R Z3930 u115 115)⟩,⟨Z628,(R Z1788 u36 36),(R u121 Z3150 121),Z4032⟩,⟨(R u65 Z843 65),(R (R Z2138 u44 44) u58 58),Z3524,(R Z4144 u124 124)⟩⟩,⟨⟨Z88,Z1182,Z2418,Z3835⟩,⟨Z456,Z1499,Z2806,Z3952⟩,⟨Z693,(R u101 Z1898 101),(R (R Z3233 u59 59) u64 64),Z4054⟩,⟨(R u84 Z901 84),(R (R Z2193 u44 44) u59 59),Z3596,(R Z4160 u115 115)⟩⟩,⟨⟨(R u100 Z185 100),(R u57 Z1245 57),Z2483,Z3876⟩,⟨(R Z489 u73 73),(R u96 Z1589 96),(R (R Z2881 u52 52) u64 64),(R Z3974 u114 114)⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),Z3319,Z4090⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2262,Z3670,(R u116 (R u84 Z1003 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1338 u92 92) u122 122),Z2606,Z3904⟩,⟨(R Z568 u44 44),(R u37 (R u1 Z1677 1) 37),(R u57 Z3106 57),(R Z4012 u115 115)⟩,⟨Z785,(R u100 Z2050 100),Z3384,(R Z4125 u120 120)⟩,⟨(R Z1074 u69 69),Z2340,Z3750,(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1145 7),Z2379,Z3805⟩,⟨Z386,(R u28 Z1404 28),Z2766,Z3935⟩,⟨(R (R Z651 u69 69) u73 73),(R u116 (R u100 Z1858 100) 116),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4037⟩,⟨(R u65 Z853 65),(R (R Z2143 u44 44) u58 58),Z3546,(R Z4148 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1204 u20 20) u32 32),Z2435,Z3858⟩,⟨Z477,Z1568,Z2813,(R Z3956 u120 120)⟩,⟨(R Z702 u94 94),Z1905,Z3241,Z4058⟩,⟨(R Z915 u114 114),Z2214,Z3633,(R Z4164 u120 120)⟩⟩,⟨⟨Z261,(R u121 Z1265 121),Z2487,Z3880⟩,⟨Z497,Z1597,(R u57 Z2924 57),Z3978⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1974 7) 37),Z3325,(R Z4096 u120 120)⟩,⟨Z1025,Z2299,Z3694,Z1025⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1342 28),Z2700,Z3908⟩,⟨(R Z593 u92 92),(R u101 (R u65 Z1703 65) 101),(R u57 Z3117 57),Z4018⟩,⟨(R u96 Z794 96),(R u57 Z2067 57),Z3397,Z4131⟩,⟨Z1089,Z2345,Z3759,Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1158 71),Z2383,Z3824⟩,⟨Z441,(R Z1470 u30 30),Z2772,Z3941⟩,⟨(R Z675 u30 30),(R u37 Z1875 37),Z3198,(R Z4044 u114 114)⟩,⟨Z873,(R Z2164 u122 122),Z3566,Z4152⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 (R u84 Z1219 84) 96),Z2450,Z3862⟩,⟨Z481,(R u96 Z1580 96),Z2829,Z3961⟩,⟨(R u7 Z710 7),(R u37 Z1911 37),(R Z3262 u123 123),(R Z4062 u124 124)⟩,⟨(R Z938 u20 20),(R Z2221 u123 123),Z3645,(R Z938 u20 20)⟩⟩,⟨⟨Z284,(R u121 Z1276 121),(R u57 Z2499 57),Z3884⟩,⟨Z526,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u57 Z2928 57),Z4001⟩,⟨Z758,(R u101 (R u71 Z2000 71) 101),Z3333,Z4100⟩,⟨Z1032,(R u101 Z2311 101),Z3708,Z1032⟩⟩,⟨⟨(R u71 Z331 71),(R Z1367 u59 59),(R u101 Z2729 101),Z3919⟩,⟨(R Z598 u92 92),Z1732,(R u121 Z3132 121),Z4024⟩,⟨(R u96 Z798 96),Z2086,Z3451,(R Z4136 u120 120)⟩,⟨Z1106,Z2362,Z3775,Z1106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1126 u94 94),Z2372,Z3784⟩,⟨(R u7 Z342 7),(R Z1388 u92 92),(R u101 Z2742 101),Z3926⟩,⟨(R Z620 u5 5),(R Z1763 u114 114),(R u121 Z3143 121),(R Z4029 u115 115)⟩,⟨Z806,Z2117,Z3498,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1171 71),Z2392,Z3829⟩,⟨Z452,(R Z1496 u94 94),(R (R Z2802 u114 114) u120 120),Z3947⟩,⟨Z682,(R u101 Z1892 101),(R (R Z3210 u94 94) u122 122),Z4049⟩,⟨(R u84 Z891 84),Z2170,Z3589,(R Z4157 u114 114)⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1239 57),Z2473,Z3873⟩,⟨Z486,(R u96 Z1585 96),Z2869,Z3970⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),(R (R Z3311 u120 120) u124 124),Z4086⟩,⟨(R u84 Z997 84),Z2256,Z3663,(R u84 Z997 84)⟩⟩,⟨⟨Z293,(R (R Z1313 u30 30) u58 58),(R (R Z2563 u52 52) u58 58),Z3901⟩,⟨(R Z545 u73 73),Z1659,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4009⟩,⟨Z773,(R Z2033 u36 36),Z3352,(R Z4121 u114 114)⟩,⟨Z1054,Z2330,Z3719,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1135 7),Z2376,Z3791⟩,⟨(R u71 Z362 71),(R (R Z1392 u92 92) u123 123),Z2757,(R Z3932 u120 120)⟩,⟨Z635,(R Z1817 u115 115),Z3158,Z4033⟩,⟨(R u65 Z845 65),(R (R Z2140 u44 44) u58 58),Z3528,Z4145⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1186,Z2427,Z3837⟩,⟨Z457,Z1553,Z2807,Z3953⟩,⟨Z696,(R u101 Z1899 101),(R (R Z3234 u59 59) u64 64),Z4055⟩,⟨(R u84 Z902 84),(R (R Z2194 u44 44) u59 59),Z3613,(R Z4161 u115 115)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u57 Z1248 57),Z2484,Z3877⟩,⟨(R Z490 u73 73),Z1590,(R (R Z2884 u52 52) u64 64),(R Z3975 u115 115)⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1962 7) 37),Z3321,(R Z4092 u114 114)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u100 Z2264 100),Z3674,(R u116 (R u84 Z1009 84) 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1339 u94 94) u122 122),(R (R Z2615 u52 52) u59 59),Z3905⟩,⟨Z576,(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),(R Z4014 u124 124)⟩,⟨(R u96 Z787 96),(R u100 Z2055 100),Z3385,(R Z4126 u124 124)⟩,⟨(R Z1075 u69 69),Z2341,Z3754,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1146 7),Z2380,Z3809⟩,⟨(R u1 Z392 1),(R u28 Z1410 28),Z2768,Z3936⟩,⟨Z652,(R u116 (R u100 Z1861 100) 116),(R (R Z3183 u30 30) u58 58),Z4040⟩,⟨(R u65 Z856 65),Z2154,Z3551,(R Z4149 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u84 Z1209 84),Z2437,Z3859⟩,⟨Z478,Z1569,Z2815,(R Z3957 u124 124)⟩,⟨(R Z703 u94 94),(R u37 Z1906 37),(R Z3258 u123 123),(R Z4059 u114 114)⟩,⟨Z917,(R Z2217 u123 123),Z3635,(R Z4165 u124 124)⟩⟩,⟨⟨Z264,(R u121 Z1268 121),(R u57 Z2490 57),Z3881⟩,⟨Z500,Z1605,(R u57 Z2925 57),Z3979⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1988 71) 101),Z3327,(R Z4097 u124 124)⟩,⟨Z1027,(R u101 Z2304 101),Z3699,Z1027⟩⟩,⟨⟨(R u71 Z327 71),(R u28 Z1346 28),(R u37 Z2703 37),Z3912⟩,⟨(R Z595 u92 92),(R u101 (R u65 Z1704 65) 101),(R u57 Z3118 57),Z4020⟩,⟨Z795,(R u57 Z2070 57),Z3439,Z4133⟩,⟨(R Z1100 u30 30),Z2348,Z3760,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1163 71),Z2385,Z3825⟩,⟨Z443,Z1485,Z2788,Z3942⟩,⟨(R Z677 u30 30),(R u37 (R Z1888 u5 5) 37),(R Z3205 u122 122),(R Z4045 u115 115)⟩,⟨Z882,(R Z2166 u122 122),Z3568,(R (R Z4153 u114 114) u115 115)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u84 Z1220 84),(R (R Z2456 u44 44) u64 64),Z3863⟩,⟨Z482,(R u96 Z1581 96),Z2847,Z3962⟩,⟨(R u7 Z713 7),Z1931,(R Z3263 u123 123),Z4063⟩,⟨(R u84 Z944 84),(R Z2222 u123 123),Z3647,(R u84 Z944 84)⟩⟩,⟨⟨Z285,(R u121 Z1279 121),(R (R Z2537 u114 114) u115 115),Z3886⟩,⟨Z529,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4004⟩,⟨Z759,Z2011,Z3335,Z4102⟩,⟨(R Z1046 u5 5),(R u101 Z2317 101),Z3710,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z332 71),Z1378,(R u101 Z2732 101),Z3920⟩,⟨Z599,(R Z1734 u36 36),(R u121 Z3136 121),Z4025⟩,⟨(R u96 Z800 96),(R u121 Z2093 121),Z3452,(R Z4137 u124 124)⟩,⟨Z1109,Z2365,Z3776,Z1109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1127 u94 94),Z2373,Z3786⟩,⟨(R u7 Z343 7),(R (R Z1389 u92 92) u123 123),(R u101 Z2745 101),(R Z3928 u114 114)⟩,⟨(R Z621 u5 5),Z1765,(R u121 Z3144 121),(R Z4030 u120 120)⟩,⟨Z811,Z2126,Z3505,(R Z4142 u115 115)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1172 71),Z2404,Z3830⟩,⟨Z453,(R Z1497 u94 94),(R Z2803 u120 120),Z3950⟩,⟨Z685,(R u101 Z1895 101),Z3211,Z4051⟩,⟨(R u84 Z892 84),Z2181,Z3591,(R (R Z4158 u115 115) u120 120)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u57 Z1242 57),Z2475,Z3874⟩,⟨(R Z487 u73 73),(R u96 Z1586 96),Z2875,Z3971⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z3317,Z4087⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u100 Z2258 100),Z3665,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2565 u52 52) u58 58),Z3902⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4010⟩,⟨Z776,(R Z2034 u36 36),Z3372,(R Z4122 u115 115)⟩,⟨Z1058,Z2333,Z3722,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R u7 Z1137 7),Z2377,Z3801⟩,⟨(R u71 Z368 71),(R u28 Z1397 28),Z2764,(R Z3933 u124 124)⟩,⟨Z641,(R u116 (R u100 Z1852 100) 116),(R (R Z3179 u58 58) u64 64),Z4034⟩,⟨(R u65 Z849 65),(R (R Z2141 u44 44) u58 58),Z3534,Z4146⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1198,Z2430,Z3841⟩,⟨Z459,Z1565,Z2808,(R Z3954 u114 114)⟩,⟨(R Z699 u94 94),(R u101 Z1901 101),(R (R Z3236 u59 59) u64 64),Z4056⟩,⟨(R u84 Z904 84),(R (R Z2195 u44 44) u59 59),Z3620,(R (R Z4162 u120 120) u124 124)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R u57 Z1251 57),Z2485,Z3878⟩,⟨(R Z491 u73 73),Z1592,(R (R Z2885 u52 52) u64 64),(R Z3976 u120 120)⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1971 7) 37),Z3322,(R Z4093 u115 115)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u100 Z2267 100),Z3689,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2616 u52 52) u59 59),Z3906⟩,⟨Z577,(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),Z4016⟩,⟨(R u96 Z790 96),(R Z2061 u120 120),Z3388,(R Z4127 u124 124)⟩,⟨Z1076,Z2342,Z3756,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1148 7),Z2381,Z3820⟩,⟨(R u1 Z398 1),Z1447,Z2769,Z3938⟩,⟨Z653,(R u116 (R u100 Z1864 100) 116),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4041⟩,⟨Z864,Z2156,Z3563,(R Z4150 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1210 96),Z2439,Z3860⟩,⟨Z479,Z1571,Z2817,Z3958⟩,⟨(R Z704 u94 94),(R u37 Z1907 37),(R Z3259 u123 123),(R Z4060 u115 115)⟩,⟨Z932,(R Z2219 u123 123),Z3642,(R Z4166 u124 124)⟩⟩,⟨⟨Z267,(R u121 Z1270 121),(R u57 Z2493 57),Z3882⟩,⟨Z512,(R u96 Z1641 96),(R u57 Z2926 57),Z3999⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1997 71) 101),Z3328,(R Z4098 u124 124)⟩,⟨Z1028,(R u101 Z2307 101),Z3703,Z1028⟩⟩,⟨⟨(R u71 Z328 71),(R u28 Z1347 28),(R u37 Z2716 37),Z3913⟩,⟨(R Z596 u92 92),Z1712,(R u57 Z3123 57),Z4021⟩,⟨(R u96 Z796 96),(R u57 Z2074 57),Z3443,(R Z4134 u114 114)⟩,⟨(R Z1102 u30 30),Z2358,Z3762,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1165 71),Z2386,Z3826⟩,⟨Z446,Z1487,Z2799,Z3943⟩,⟨(R Z678 u30 30),(R u101 Z1889 101),(R (R Z3206 u94 94) u122 122),(R Z4046 u120 120)⟩,⟨Z883,(R Z2167 u122 122),Z3569,(R (R Z4154 u114 114) u120 120)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u96 Z1222 96),(R (R Z2458 u44 44) u64 64),Z3864⟩,⟨Z483,(R u96 Z1582 96),(R (R Z2853 u115 115) u120 120),Z3963⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),(R u96 Z3294 96),Z4064⟩,⟨(R u84 Z945 84),(R u100 Z2251 100),Z3649,(R u84 Z945 84)⟩⟩,⟨⟨Z287,Z1288,Z2551,Z3895⟩,⟨Z538,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u121 Z2940 121),Z4006⟩,⟨Z762,Z2025,Z3337,Z4115⟩,⟨Z1050,(R u101 Z2320 101),Z3712,Z1050⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1379,(R u101 Z2734 101),Z3921⟩,⟨Z602,(R Z1735 u36 36),(R u121 Z3137 121),Z4026⟩,⟨(R u96 Z801 96),(R u121 Z2096 121),Z3458,Z4138⟩,⟨(R Z1123 u94 94),Z2367,Z3778,(R Z1123 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
