import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2454422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659958689846) (lf 155653) (lf 155653)) (lf 11476967587) (lf 1486246157188972620) (lf 1080994218402152620)) (node (node (lf 385041) (lf 15302557796) (lf 385041) (lf 385041)) (lf 97318390292645) (lf 14564368581) (lf 8523833403)) (node (lf 47832446984211) (lf 3691405347) (lf 69825498701855) (lf 3227941)) (node (lf 8117414157133615939724) (lf 35738289045536) (lf 468430992672604198) (lf 12886007872))) (node (node (node (lf 2483101701) (lf 131953878499386) (lf 2483101701) (lf 2483101701)) (lf 1026915284114751620) (lf 6241755205) (lf 132507192090799)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 122060287959190) (lf 140754603065566)) (node (lf 1253401) (lf 101167352037526) (lf 1843297) (lf 3277119)) (node (lf 10805829783) (lf 55530505183301) (lf 7584161893) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 1736899) (lf 1122439) (lf 1122439)) (lf 12416508041) (lf 778319) (lf 508967238280806448)) (node (lf 3422724115) (lf 1450033) (lf 6376104027) (lf 3227907)) (node (lf 7969822190145161576584) (lf 12617998506) (lf 141302345441489) (lf 3178833)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 7449976939) (lf 13087506460))) (node (node (node (lf 13490069641) (lf 1736783) (lf 13490069641) (lf 13490069641)) (lf 102816082665643) (lf 123709085556937) (lf 9445818463007429755056)) (node (lf 10182728842672787832836) (lf 132504104607919) (lf 123709890978005) (lf 3326223)) (node (lf 981886983952621714) (lf 69823350956087) (lf 59930162520101) (lf 3244397)) (node (lf 123705863938193) (lf 468418346611163144) (lf 62129722662989) (lf 11543371820)))) (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 3020202019) (lf 1925325) (lf 62129856929895)) (node (node (lf 1302673) (lf 123159664394326) (lf 1302673) (lf 1302673)) (lf 103915460059301) (lf 1761367) (lf 999532)) (node (lf 87421443301523) (lf 409636) (lf 105785658228184424664121374) (lf 3309863)) (node (lf 2214846491) (lf 141300197728433) (lf 130857454854342) (lf 1695879))) (node (node (node (lf 4630814725) (lf 12885549120) (lf 4630814725) (lf 4630814725)) (lf 1324087980348203042) (lf 14027432133) (lf 140203773485287)) (node (lf 10805715085) (lf 7449485359) (lf 119311441764553) (lf 17114710238)) (node (lf 17593863946260) (lf 12282282134) (lf 53332622934096) (lf 3178821)) (node (lf 1318945) (lf 117111747322053) (lf 132506789404901) (lf 13892780056))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 828759099600830600) (lf 1827023) (lf 141303419363561)) (node (lf 5570224147) (lf 35737416605713) (lf 14967087323) (lf 3326211)) (node (lf 10404369013426501156891) (lf 12550750362) (lf 8302034753247350751392) (lf 3178845)) (node (lf 87046200935750735069642768) (lf 1468220762757857351) (lf 8255299691) (lf 14228357148))) (node (node (node (lf 86321394720901) (lf 15033172047) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 132506252353737) (lf 811091)) (node (lf 86321931657349) (lf 106114751766673) (lf 123709890928797) (lf 3326229)) (node (lf 51129505521685) (lf 69823216705591) (lf 486445941139456036) (lf 3244399)) (node (lf 123708011454617) (lf 110514274869385) (lf 7315693645) (lf 123156845821996)))) (node (node (node (node (lf 1204359) (lf 109963645616186) (lf 1204359) (lf 1204359)) (lf 6778298373) (lf 1925315) (lf 69826572574767)) (node (node (lf 1433735) (lf 139652339056726) (lf 1433735) (lf 1433735)) (lf 103915460010125) (lf 52232641372183) (lf 2089087)) (node (lf 118208171548823) (lf 294932) (lf 140202833862871) (lf 3309867)) (node (lf 2080595991) (lf 1153027620096901296) (lf 130857387475110) (lf 15301927012))) (node (node (node (lf 13221568645) (lf 123158187999296) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 15906480325) (lf 9372026984762365821102)) (node (lf 14026940553) (lf 7449468967) (lf 123709622493385) (lf 141303419248833)) (node (lf 84122774184073) (lf 12953526425) (lf 53332488618016) (lf 3227975)) (node (lf 53328528793625) (lf 117111478853765) (lf 16175145191) (lf 125354526933016))) (node (node (node (lf 1188989885118226436) (lf 13893173320) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1044936280432230536) (lf 62127843418185) (lf 141303419314385)) (node (lf 10403111059) (lf 11215908654132681342992) (lf 1810525) (lf 3227913)) (node (lf 120407194837147) (lf 106115557073053) (lf 9445746396616225063072) (lf 3211615)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 16040943787) (lf 126454307012636))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 1876181)) (node (lf 702645114753925252) (lf 16174817457) (lf 1008927827197329564) (lf 3326231)) (node (lf 88521223397517) (lf 69823216672799) (lf 1892455) (lf 3252619)) (node (lf 8265006124671624741008) (lf 8560262142083443769540) (lf 132507057873125) (lf 139649520484396)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (lf 11611185285) (lf 5436448837) (lf 110621361578709332567638062)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 51682885550102) (lf 69827176546366)) (node (lf 118209782210711) (lf 34088551858214) (lf 140202699612319) (lf 3309873)) (node (lf 6375596055) (lf 9445602263833815416992) (lf 57731273498697) (lf 85772107743256))) (node (node (node (lf 11074183301) (lf 139650862661696) (lf 11074183301) (lf 11074183301)) (lf 8486322024707295297670) (lf 8707854109071898083468) (lf 62129722695729)) (node (lf 7674638256168252833928) (lf 11745452199) (lf 1008925627905638600) (lf 141303352131776)) (node (lf 6789122479188201341064) (lf 549473243359494186) (lf 141302345490641) (lf 3244363)) (node (lf 35736342732817) (lf 125907840311429) (lf 15638241481) (lf 94568469331996))) (node (node (node (lf 110511187370117) (lf 125357748158536) (lf 110511187370117) (lf 110511187370117)) (lf 58827831877675) (lf 53331750363153) (lf 9445818464107210014896)) (node (lf 1946329107) (lf 106114751783085) (lf 6510321741) (lf 3211535)) (node (lf 120407194820755) (lf 35738356244511) (lf 7181492323) (lf 3342687)) (node (lf 88521223381137) (lf 44535120453701) (lf 7584194667) (lf 102266124582956))) (node (node (node (lf 112711552966797) (lf 17046683727) (lf 112711552966797) (lf 112711552966797)) (lf 26941055082509) (lf 6107619411) (lf 1007707)) (node (lf 47830433718291) (lf 483379) (lf 53332690034775) (lf 3326235)) (node (lf 121508719730843) (lf 1581121) (lf 61029808365607) (lf 10470088732)) (node (lf 6644080675) (lf 8560262142083443769480) (lf 132507057823917) (lf 109963377180726))))) (node (node (node (node (node (lf 286725) (lf 123157516910646) (lf 286725) (lf 286725)) (lf 11476983971) (lf 1695949) (lf 1067481769849749676)) (node (node (lf 385055) (lf 15436775526) (lf 385055) (lf 385055)) (lf 103915728511147) (lf 14564368533) (lf 8255266875)) (node (lf 47832447049751) (lf 3691405331) (lf 69825364451415) (lf 3309861)) (node (lf 8117414155484147122316) (lf 4362469408) (lf 495453140528185382) (lf 1597575))) (node (node (node (lf 4630585349) (lf 139650460008506) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 7315497029) (lf 140203907735783)) (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 118761685827734) (lf 17181958382)) (node (lf 18143619768341) (lf 12349530278) (lf 53332690051105) (lf 3309887)) (node (lf 14966595743) (lf 55530236715013) (lf 62129454227529) (lf 13087473688))) (node (node (node (lf 1237127) (lf 14362894422) (lf 1237127) (lf 1237127)) (lf 15637733513) (lf 909391) (lf 508967238012370992)) (node (lf 5570207763) (lf 35737416622125) (lf 6241869907) (lf 3252619)) (node (lf 7969822190145161560200) (lf 12617998490) (lf 123709622460577) (lf 3162451)) (node (lf 53330676293657) (lf 8412670172895966150788) (lf 7315742819) (lf 109961632350236))) (node (node (node (lf 13490135177) (lf 1736911) (lf 13490135177) (lf 13490135177)) (lf 129204361732267) (lf 132505178579145) (lf 1007715)) (node (lf 86321931657363) (lf 12953460909) (lf 123709890977949) (lf 3178773)) (node (lf 1286173) (lf 69823350956079) (lf 59930430971941) (lf 3309933)) (node (lf 123708011454621) (lf 468418346611146760) (lf 62129722662957) (lf 13892943916)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 6778298403) (lf 1794255) (lf 69826572574827)) (node (node (lf 1433745) (lf 125358687682646) (lf 1433745) (lf 1433745)) (lf 95119232770189) (lf 52232641470535) (lf 999516)) (node (lf 100615582834835) (lf 409620) (lf 105785658223678075989245982) (lf 3326247)) (node (lf 2214846487) (lf 141300197695649) (lf 130857454854310) (lf 1736839))) (node (node (node (lf 9463472261) (lf 13893107776) (lf 9463472261) (lf 9463472261)) (lf 1324114368627269666) (lf 14832771277) (lf 140203773485231)) (node (lf 11879456909) (lf 4228243499) (lf 119311441764505) (lf 141304358904033)) (node (lf 13745371906056) (lf 12953526455) (lf 53332622934048) (lf 3195205)) (node (lf 35736342749213) (lf 125907840344261) (lf 128108608659657) (lf 14228324376))) (node (node (node (lf 40133852209157) (lf 16107724912) (lf 40133852209157) (lf 40133852209157)) (lf 1044936280432230564) (lf 1958095) (lf 141303419363537)) (node (lf 3025491222364862709779) (lf 62126769446957) (lf 14832853147) (lf 3350935)) (node (lf 10404369013426501148690) (lf 106115557187757) (lf 9445746397716005191840) (lf 3244381)) (node (lf 87046201075363972919820304) (lf 1468229558850879559) (lf 7449960491) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 15034081376) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 123709085524113) (lf 811059)) (node (lf 117108525703317) (lf 132504104607917) (lf 123709890863261) (lf 3211543)) (node (lf 414348759850500116) (lf 69823216705583) (lf 468429893160960036) (lf 3285391)) (node (lf 123708011454609) (lf 128107668906183) (lf 7315693613) (lf 125355869110316)))) (node (node (node (node (lf 1335431) (lf 12482895930) (lf 1335431) (lf 1335431)) (lf 10773348923200854310916) (lf 1925339) (lf 69826438324327)) (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 130304812884109) (lf 51682885648454) (lf 69827243663423)) (node (lf 118209782161559) (lf 1499191) (lf 123710025162911) (lf 3326251)) (node (lf 4228112411) (lf 1153027620096901280) (lf 1908841) (lf 15436144742))) (node (node (node (lf 10000375941) (lf 125357211287616) (lf 10000375941) (lf 10000375941)) (lf 15503581351) (lf 13758931085) (lf 1974385)) (node (lf 11879587985) (lf 7449600047) (lf 123709622493337) (lf 141304291786976)) (node (lf 88520954929289) (lf 105565532897432) (lf 123710025212113) (lf 3342663)) (node (lf 53330676293663) (lf 125907571875973) (lf 15638257865) (lf 126454038577176))) (node (node (node (lf 84122371432581) (lf 14228717640) (lf 84122371432581) (lf 84122371432581)) (lf 1044936280432214152) (lf 62128917192781) (lf 141303419314353)) (node (lf 84672462880915) (lf 11216124826914795126800) (lf 6510321755) (lf 3326217)) (node (lf 102814874558611) (lf 103916332482716) (lf 6913040483) (lf 3244383)) (node (lf 106113677910169) (lf 8486430125394151096454) (lf 130857723322538) (lf 131951865233436))) (node (node (node (lf 95118293049477) (lf 15436734566) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 8265082710607389065360) (lf 1867988)) (node (lf 954848892909928580) (lf 16174686353) (lf 1008927827197264028) (lf 3195163)) (node (lf 121506840682651) (lf 96111964126363120197550110) (lf 61029942616135) (lf 3187075)) (node (lf 1335331) (lf 7969930299079227113608) (lf 132507057873069) (lf 102266795671606)))) (node (node (node (node (lf 873787397950718084) (lf 123157785346106) (lf 873787397950718084) (lf 873787397950718084)) (lf 15369347237) (lf 6241787981) (lf 110621361574202983892762670)) (node (node (lf 2214731785) (lf 126459138850916) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 122610110881991) (lf 69827176415294)) (node (lf 6715326495144419672198) (lf 34088551858198) (lf 140202699579551) (lf 3326257)) (node (lf 6375858207) (lf 1614019) (lf 7584161895) (lf 94568200896536))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 11879637157) (lf 1695823) (lf 62129722499121)) (node (lf 1204243) (lf 16040452267) (lf 1008925627905638552) (lf 3162371)) (node (lf 7969714099905612644488) (lf 549473243359494170) (lf 123710025113761) (lf 3260747)) (node (lf 53328528777233) (lf 125908377182341) (lf 16175145161) (lf 100066027552796))) (node (node (node (lf 13490004101) (lf 126457259802696) (lf 13490004101) (lf 13490004101)) (lf 10994736874783114616866) (lf 62127843385361) (lf 8892402629997261095088)) (node (lf 1946361877) (lf 132503030849709) (lf 6510321693) (lf 3244303)) (node (lf 120409073901723) (lf 69823350956091) (lf 6913024035) (lf 3309923)) (node (lf 106113677893785) (lf 57729259986953) (lf 7315742821) (lf 105564659515436))) (node (node (node (lf 918820095555379332) (lf 17047347326) (lf 918820095555379332) (lf 918820095555379332)) (lf 59926672416805) (lf 5839151123) (lf 1007675)) (node (lf 30238650343447) (lf 417827) (lf 69825498701915) (lf 3178785)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 61029808136231) (lf 11543830572)) (node (lf 2886000675) (lf 8560262142083443753096) (lf 132507057627309) (lf 12214460470))))) (node (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 93469629776035) (lf 1679555) (lf 1080994217999302828)) (node (node (lf 1216014783430770704) (lf 16107864176) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 97318390292621) (lf 121510330671253) (lf 8255283293)) (node (lf 10256632915856673923090) (lf 3959840803) (lf 69825364418591) (lf 3211559)) (node (lf 8117414157133615890572) (lf 106115557171377) (lf 495452590436827174) (lf 13422878792))) (node (node (node (lf 2483200005) (lf 13087801408) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 7315628109) (lf 132507192058031)) (node (node (lf 5436219409) (lf 139654083887216) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 122060220711062) (lf 17181958366)) (node (lf 13745439023113) (lf 12349530262) (lf 53332689952801) (lf 3326271)) (node (lf 10671579287) (lf 1459208065542299652) (lf 7047258185) (lf 109961363914776))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 15637880997) (lf 1712335) (lf 508966138500743216)) (node (lf 1812127763) (lf 62125695688749) (lf 6241869851) (lf 3285391)) (node (lf 1269787) (lf 103366643761306) (lf 141302345441441) (lf 3227987)) (node (lf 53330676293649) (lf 1630279) (lf 7315742763) (lf 10469629980))) (node (node (node (lf 7379382255801213173892) (lf 14362001487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102815948431523) (lf 132506252353741) (lf 1007699)) (node (lf 117108257235091) (lf 11879686289) (lf 121510733455517) (lf 3195157)) (node (lf 18143888236565) (lf 69823350956063) (lf 59930162274341) (lf 3342701)) (node (lf 106113677861009) (lf 114912455614661) (lf 7584194637) (lf 14228488236)))) (node (node (node (node (lf 1335429) (lf 105565599039546) (lf 1335429) (lf 1335429)) (lf 3020201989) (lf 1925327) (lf 69826572574823)) (node (node (lf 1695889) (lf 126458199326806) (lf 1695889) (lf 1695889)) (lf 130303739125925) (lf 52232641470487) (lf 8188166236)) (node (lf 118207768879251) (lf 3355738132) (lf 123710025195735) (lf 3162411)) (node (lf 4228128799) (lf 141300197630113) (lf 1071984270166769830) (lf 14362402902))) (node (node (node (lf 10000343173) (lf 14228652096) (lf 10000343173) (lf 10000343173)) (lf 12282290339) (lf 15906513101) (lf 140203773452463)) (node (lf 10805715081) (lf 7449468971) (lf 123709622509769) (lf 141304358904001)) (node (lf 17593863946248) (lf 106115288719513) (lf 436900847076114464) (lf 3227973)) (node (lf 53328528793629) (lf 112713432342661) (lf 15638257893) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 17047249022) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881714614408) (lf 1712209) (lf 132507191877809)) (node (lf 10134659219) (lf 62125695672337) (lf 14967070875) (lf 3178761)) (node (lf 87421711769747) (lf 106115557187741) (lf 9445746397716005126304) (lf 3277149)) (node (lf 88521357631641) (lf 1468229559387799623) (lf 16040960235) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 15301640271) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 132505178546321) (lf 679987)) (node (lf 117108257235077) (lf 132503030833297) (lf 121510330736797) (lf 3227927)) (node (lf 414348759850500108) (lf 69823216705567) (lf 486445941139210276) (lf 3309935)) (node (lf 8264866511433774596240) (lf 128107132035269) (lf 7315497005) (lf 126455380754476)))) (node (node (node (node (lf 1335443) (lf 13893058618) (lf 1335443) (lf 1335443)) (lf 11611185315) (lf 1053962173398220994) (lf 69826438291503)) (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 6936768500368374268044) (lf 51682885648406) (lf 69826438225983)) (node (lf 100615985488019) (lf 34638307680279) (lf 140202833862815) (lf 3178801)) (node (lf 6375596059) (lf 1153027620096835744) (lf 62129454243941) (lf 16107233392))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (lf 15503646887) (lf 15906611405) (lf 62129856946225)) (node (lf 14027071633) (lf 11879702695) (lf 119311307448473) (lf 141304291786944)) (node (lf 119307817394327) (lf 1531963) (lf 141302345490649) (lf 3162443)) (node (lf 35736342732825) (lf 125908377247941) (lf 132506789388489) (lf 131951596797976))) (node (node (node (lf 9731907717) (lf 117661166649416) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 53331750395921) (lf 132506789224625)) (node (lf 1220629) (lf 91882494649641645491191824) (lf 53332555816989) (lf 3178765)) (node (lf 120409073885339) (lf 35738356244535) (lf 7181475939) (lf 3277151)) (node (lf 123705863954585) (lf 8486466157489704943750) (lf 1941613) (lf 139648446742556))) (node (node (node (lf 112710479093893) (lf 16107044943) (lf 112710479093893) (lf 112710479093893)) (lf 59926672416811) (lf 8855378520966094717072) (lf 1040507)) (node (lf 1237015) (lf 132504104607889) (lf 1008927826794610844) (lf 3244315)) (node (lf 86322065875085) (lf 96114251527134608856825886) (lf 57731273252903) (lf 3219847)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 130307900350637) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 125356808634426) (lf 1089541) (lf 1089541)) (lf 15369281669) (lf 7315529805) (lf 132507192090855)) (node (node (lf 3288473609) (lf 131956697071716) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 122609976533143) (lf 69826371108926)) (node (lf 7895918115861830975622) (lf 30239925518358) (lf 8265145767599913156766) (lf 3211583)) (node (lf 3468267126628559306774) (lf 1630403) (lf 62129454243913) (lf 100065759117336))) (node (node (node (lf 13221798021) (lf 1597519) (lf 13221798021) (lf 13221798021)) (lf 15637733541) (lf 663631) (lf 508967238281003088)) (node (lf 1543675923) (lf 16040452263) (lf 1008925627905540248) (lf 3187075)) (node (lf 7969822190145161576596) (lf 549471593488007194) (lf 141302345490593) (lf 3293515)) (node (lf 53330676293661) (lf 8412670172896167502018) (lf 1080992019110461640) (lf 102265050841116))) (node (node (node (lf 10268844169) (lf 131954818023496) (lf 10268844169) (lf 10268844169)) (lf 10994736881380318609451) (lf 62128917192721) (lf 9445818464107209818288)) (node (lf 1677893637) (lf 12953460911) (lf 6241755165) (lf 3260687)) (node (lf 120409073868947) (lf 35738356211759) (lf 13060772241828668530722) (lf 3342691)) (node (lf 123705863938201) (lf 468418346611163204) (lf 7315742765) (lf 13087637548))) (node (node (node (lf 918828891648401540) (lf 14363033686) (lf 918828891648401540) (lf 918828891648401540)) (lf 486415151055323148) (lf 1522266157846519826) (lf 8523833451)) (node (lf 47830836387863) (lf 417811) (lf 69825498701911) (lf 3178789)) (node (lf 8117288054694580748428) (lf 4362584112) (lf 495453140528414790) (lf 12214919222)) (node (lf 3615787041520735256611) (lf 745549) (lf 130307497500845) (lf 13893025846))))) (node (node (node (node (node (lf 141839281831940) (lf 126456051843126) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 1794253) (lf 1957999)) (node (node (lf 1187975) (lf 17047388286) (lf 1187975) (lf 1187975)) (lf 130304007577771) (lf 990910679573102740) (lf 8188166236)) (node (lf 10256777044239291965458) (lf 3422855189) (lf 105784551419033653416149022) (lf 3227943)) (node (lf 1302559) (lf 106115557171361) (lf 131407277777095) (lf 1105999))) (node (node (node (lf 4630683653) (lf 109964048269376) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 6241755149) (lf 140203907735727)) (node (lf 9731940489) (lf 4228259887) (lf 123709622509781) (lf 140754603065566)) (node (lf 18143619751945) (lf 101167352037526) (lf 53332555735073) (lf 3350935)) (node (lf 14966579355) (lf 1459221259950268420) (lf 7584161865) (lf 10201194520))) (node (node (node (lf 1630343) (lf 15302418532) (lf 1630343) (lf 1630343)) (lf 15637880969) (lf 1695943) (lf 132507192107217)) (node (lf 3422740499) (lf 62126769446959) (lf 6376087579) (lf 3293443)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 9445746397716005191888) (lf 3277139)) (node (lf 87045020344130017658339344) (lf 56630687899719) (lf 7449960547) (lf 13892812828))) (node (node (node (lf 9887797121270329483268) (lf 14362992726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167038635) (lf 132505178579089) (lf 1007667)) (node (lf 117108525670547) (lf 16174686381) (lf 123709890928845) (lf 3227925)) (node (lf 51129237069845) (lf 34638576148511) (lf 486445941139456068) (lf 3211631)) (node (lf 123705863905425) (lf 119310502125765) (lf 7584194605) (lf 117659287601196)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (lf 6778363941) (lf 1794243) (lf 62129856897071)) (node (node (lf 1302663) (lf 131955757547606) (lf 1302663) (lf 1302663)) (lf 103915460059277) (lf 47834326425623) (lf 884828)) (node (lf 100615985504407) (lf 3355738132) (lf 140202833862875) (lf 3195179)) (node (lf 6375612447) (lf 869298094524989600) (lf 127558852591782) (lf 15033491552))) (node (node (node (lf 11074084997) (lf 117660629778496) (lf 11074084997) (lf 11074084997)) (lf 15503515811) (lf 14832738501) (lf 8855513644349823500462)) (node (lf 11879456905) (lf 4228243495) (lf 119311441666201) (lf 141304358772929)) (node (lf 17593863929864) (lf 12416639129) (lf 53332622835744) (lf 3211591)) (node (lf 35736342749209) (lf 125908377215173) (lf 132506789404873) (lf 123155503644696))) (node (node (node (lf 1188963496839159812) (lf 13422420040) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1044936279761125512) (lf 53331750395977) (lf 132507057856721)) (node (lf 10403094675) (lf 62126769446929) (lf 122060556427418) (lf 3211529)) (node (lf 102815008792731) (lf 103916399599773) (lf 9445746397715736690848) (lf 3342685)) (node (lf 106113677910173) (lf 127008023060679) (lf 15906726059) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 15302516836) (lf 112710479126669) (lf 112710479126669)) (lf 1053937981860438178) (lf 132506252353681) (lf 67076786634802)) (node (lf 117108525670533) (lf 12953460881) (lf 1008927827197329612) (lf 3277079)) (node (lf 88521223397525) (lf 69823216672815) (lf 1062977070777794724) (lf 3342703)) (node (lf 8265006124671624773776) (lf 128107668971721) (lf 110016382146554406048989228) (lf 131952938975276)))) (node (node (node (node (lf 1597587) (lf 14228602938) (lf 1597587) (lf 1597587)) (lf 15369281699) (lf 1679437) (lf 110620845065368920025317422)) (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 47834259308566) (lf 69827176546398)) (node (lf 118209782145171) (lf 34638307581975) (lf 140202699612375) (lf 3244337)) (node (lf 4228112407) (lf 1153027619828400288) (lf 7047274597) (lf 17046757502))) (node (node (node (lf 13221601413) (lf 131954281152576) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 14832738445) (lf 62129856716849)) (node (lf 14027202705) (lf 16040468655) (lf 123709622395033) (lf 141304291655872)) (node (lf 119307280507017) (lf 279255615845777434) (lf 123710025179297) (lf 3195211)) (node (lf 53328528777241) (lf 117111747289221) (lf 16175145189) (lf 139648178307096))) (node (node (node (lf 10268778629) (lf 123158724870216) (lf 10268778629) (lf 10268778629)) (lf 32438613270563) (lf 62128917192777) (lf 9445818464107210014928)) (node (lf 1677893651) (lf 11879702701) (lf 6241869853) (lf 3162383)) (node (lf 102815008776339) (lf 35738356244527) (lf 6778806307) (lf 3318163)) (node (lf 123708011454623) (lf 1646665) (lf 62129722712165) (lf 100067101294636))) (node (node (node (lf 112711552835717) (lf 16107823216) (lf 112711552835717) (lf 112711552835717)) (lf 59926403964965) (lf 8855446076609906966672) (lf 1007723)) (node (lf 30238247673875) (lf 450611) (lf 1826911) (lf 3277083)) (node (lf 121506572230797) (lf 96114251522628260181950494) (lf 61029808365639) (lf 10201653272)) (node (lf 2885984291) (lf 8560262138234951729288) (lf 132507057823949) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 126456320278586) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 5436448781) (lf 140203907735787)) (node (node (lf 5435957257) (lf 139653278580836) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 122060287959238) (lf 141304358887647)) (node (lf 7896026205551422750854) (lf 34088551759894) (lf 9371954918371161129118) (lf 3244351)) (node (lf 10805829787) (lf 1613893) (lf 7047274569) (lf 102264782405656))) (node (node (node (lf 7231862348606289805445) (lf 1695939) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12416589991) (lf 647239) (lf 508967238281003056)) (node (lf 1812111379) (lf 1071953480082866342) (lf 1794139) (lf 3195139)) (node (lf 7969822186296669536392) (lf 103366643761306) (lf 123709890896033) (lf 3342667)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 1925227) (lf 105563585773596))) (node (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318601250) (lf 101553901283135817486237712) (lf 9445818464106941382832)) (node (lf 1946329093) (lf 16174686383) (lf 12839366271999406604316) (lf 3293455)) (node (lf 981871590655615122) (lf 35738356211743) (lf 1876069) (lf 3178861)) (node (lf 106113677893777) (lf 468414498119122952) (lf 7584194661) (lf 109962706092076))) (node (node (node (lf 253969) (lf 15034122336) (lf 253969) (lf 253969)) (lf 486415151055273996) (lf 121510599237829) (lf 8523833435)) (node (lf 47832447000599) (lf 3959873587) (lf 53332690001951) (lf 3195173)) (node (lf 8117414157133615939732) (lf 4362584096) (lf 495453140528414758) (lf 12483354682)) (node (lf 11208532131) (lf 876635) (lf 1080994218402152652) (lf 14228570166))))))
set_option maxRecDepth 524288 in
private def p2454422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9941a046c1828e001c36086f48e6f100430b87370eea1d9a535c057028129a608c8324899313243524437886a10dc14d4a67808601141944a07865e281a532c09714c7010c02283208eff20543bf4a61869e28a252fc61f0d45297633a868c94b70cac1c74a59821e0c9a4a7c34f129d295e2fc856e94ab17343514a53869a238c1ca4a518b6e1982527c9290fe52936282850311ed238e1a688e312dd292e35686230cb11bee37d8084838f02140e386fb8dae1dcc37d4a49840e270a523c5f91449291631486a292871abc4a14a43889211142a74a4184261c1437fc7750dfd28fe1118318947b1af43944a3b86620e3a4c0c3750ed7260404246dd8ed61b7251cc317092d28de1308344943f13f44f744cb89960d0a50bca17143d0f0e1cd83c2946b0d2c1ca4a338b5e188c32f4a3183520e52517c061017128b631386a6927f0cc41cc42d9868a0b64174893e9457177c3474a2984ce0d02513c5d511bd289610d856e944713445004a218b6e15ba50fc65f0cc210d42e68414943b018c0a14a1b869a1eea50cc6af0a6614544b7865c942f0e6c1ce83f092330bbc48c4a1581aa231a509c05d0171284622584450cbd283e0ed8a0d866227fa505c5eb0bce2272504c4570c8913d6119862d0b1513c627a840709e1281e1918231012e043c1924a058bce1a3a501c235064d280633a868a93ff0bc41cb477f8efe025a4fec951061527ee07a84f7094127e62e8826e93ef0854132829493eb08541178265040927ce11986250b1527c623c84f9092527be33a869a93c701b44f149e7929e255c4f1c1d903091ce64188829106e279c2ef89e308ae114c2d087390d1127b63b986bb000d1ce633186790cee15a42b3840104221ce44f5c3a50e5b1dc439649e9854a18fa4f1c83713ce177c41886b90b4218f430389e30a5214bc26d86890cc619944f485690ace1254013820b017a048c4be49e98cce0c2a4f3c8330ce220b24f2c06304a1278e27b84fd0d4220e24f0c0ff13a51b463b886d093bf188c2c449dd8656247a4edc67b13b3136c345473f8e7e10024ebc5cd0cbd27562ea868e93a70bdc18e49d181b60c2a4e7c32504820ca24e6c45907c1272e1188322936f17542f589b69393018c1fb49c78ab2156c46249c5879e16224e1c2f70611270607d80f7119526fe22b83e2937b13dc25249bb81fe0c6a4dcc3c70b0122f617482d9012d0b4616888bd010926de14f87f0936b0b2c1c146d98db202124d9c5530af926c606a830a935f069c0b049ad88be02143a087730dad26ae0da8382935308d419149a7837a0e0a4d2c4570a61268e39c8400934306d41bf499f8226128a4cec35506fd266e08983249333044c4cbc32f064926560d483828e9b08b4191473b8e9a1b1620086c50e75264e03c829e93230ae41018270931f1a343318568931b179c461498b8b5a092a4c4c569130f198c344498583ca0bbc39a4983810a0ddc4c0c6dd0ed61c824bfc5df0d1102ce0d180b3012d25f600380e10d761dcc371497b8a1a127a4bcc1a906fd25de103830892eb0b7c04b497380b20ec41fb49718b7619824b7c2f505c2025a39ac331072d1af635e8735080125b62a9856892d71dd435f496988ba19124b3c3d50b660f424b2c343099a1aa24b1c6750d1125862e085c70acd257e1ef809f07b925762a9857e92b71a0419c49598cce1a6a4abc06d129d255631382df0cbd254e1b4831a92a3199c345494f929a238c04b494d84c20d024a5c60d0c7925261e784a4928f054c069433f84ca0cfa4a2c7370801250e28a86a492831444352493f829e025a49ec1dd027509a61348340927713f434d4939833e0d0a49bc25103fe094a49ac2e70436094a499c217049d24c611a824e925f188c351492d879e128a495c6750bd61a22494c67b0d15249e1168248924b0bdc18649238aa6165c2b5492180360e6c1ce83f6923f08c4190491d845a0c8248dc2dd0462094248cc2dd012d245e129825103fe088248ac1e90275244e1e7858e92231bac379c7750de5243e48782e305ce20da487c7db05e21fba486c21b0b720932485c4b501ca04fa387c7750e1d2106420801a921311a41fc49078f16218c04b490588d21542407c80f0efe006a481c83303d2224a480c2f10cb123c6478885891ff0bc432f45798af21a6247ec1a702bd23ee1b4869a91f3183c30488f7810a100436c87750e6d23d620984f291e70d841be48f18b6e2172477c5ad0b15046e0d280d1023523b627e852a91d708d42c746478c8e1532474c309040e094a473c2f103a60e5a472c08500a21b5c3b986cc91c7053c1a148e18afe19ac18e48df89a21a3a370c06d053d1b2e04286cb0dc1237626d852a91b7083c18448d98212034a46bc20304712356111824c91a7075c0f5809691a30be41854201853e0a6c1008270919f070c1bf48cd8b6e0bcc12980b10cc1232e00380850d7e1dd436c46c3800e1b0636186c091930be418448c785ee0c2a462c00708021b043b88738918719ec34446c9800e1b2c36448c185ce196245fc08505a622f636b87730e2922ee0f081d1012d22e631386a2916f16c411a82508823104400d48b58cd60c62459c0ff092d22c6113860f0afd22be08184ff06be22b624a866d063522ae26a84f90a5522a6454889b0b362272454c5a10b2e2282453c2cb06f9) (ReplayFast.packedGroup 6 0x2d4633f86969577117455d4b4f878e15f25a6c5e30c7d2d2e1078310969306dc0944b478cf61fca5a2c34906820d340af4b4386be2d060d9837e967f03540d48142967b118c21c42038572080a59dc2110619080e101826e92eb0bcc4ba4b3985ee0d8418d4b3787921cc44d14b3589ce11942a84a958a96154428a8a9496671384287854a9663199c34c4b2f88f211ec4624b2d889a196a595c30106061afa395c3a50e561b3a594c35107312c9e33a8b2586c21a6a591c2eb06a20e52590c4fd0d2d171e2e3866e91f3191431f845d08a623e258fc86911ed2c76155827c83130d641bf818906752c6e1548736963315542b3436785fe03ec1b34b178cd2160258ac61f0d412c4e4d185570d8508de2d782370b151d8e2f784010ec52c4619e83390326051a587c1bf07052c3644e88930d56227a585c1b101f604b2584c1f90cdd1cee39d84de960f17943434b0581461912581c43d088214a2580c43d088618f257fc7e111ed19361ca864d12dd2bf60df86c695f701cc01f4af9835e0dfa1b3c3670635186e3b3861a907f218c41f4af790ee0064007801700352bd607a832495e7070c1c14af1832e04a2577c1bb0a612bb617c833a95d706f41bf4ae9887a110c3214ae7887a11042974ae5835e0d641bf496b92d6041a571c18d031e1a6a0e5c6fb03952b8622184410d2d0db6340850106d92b7e303858a8bc317844d14add86b61a6a562c35b15892b6e306869695b311342974ad78bae15542b44ad581ea04a21b6c36d0d352b4e27b84ce907f003c41f4ad182c205f255ec82b15792ace0078ab2959f0d8c1b286c6959b117c35e8740959717343174ac9838606d43e64ac78ffa006400780170f152b163408a80958724ec4004ac18d8e1cc41e54ab5801e2ad255fc4fb0a0223da55bc00f156d2af600c8017001e1dea55dc45311ed2ae62e58711800e1c4412d4ab7802e00643ab4ab58032005c4074ab38032005c3b8483f803220fa558c7550a0d2abe27b86a4955b1bd40a34aab85961912554c1a501a2047a553c86911952a9623786ab0aa12a8e16385d911ed2a8623786ab0cc10906111831d01ea04ec120813c8dc30d3c37047598cea27bc1bf837d0d16063c260850701421b2c3ac4a9f8c52174a54ec7271195299617282d714c92a6e1328215040b08b41024a9981ca042c0848139123e017404b4a3b85c628ea54bc3bb007a17fc14f4a539452005a50cc48712cf033c1a1494580be11b405c48d785f60bf4361484d90860d0a425c05501710b661a582d88db713ec27e873f0d8a1b6c36485570cdd0426084815701a52126347868909ae137433b89a2908f050c09c84ab023d211617b831a90870574207484190c60994133800f107f005c3bc474584c209943a28096907b00dc03d483b93da1b0c37e89a30bd2084a3fbc82b04ce003c415826504ce005c3bd44cb869e132a3eec6ad14a5006e3ca801a8f831e3c3fb47a38eee1e8a3c5c77d0fb91dee3c087c08ef31e2c42047758f1a1dd23b9c7930ee51dc63bc87708ebb1e443ae475b8f2e1d6a3abc77b0ead1d1e3c28746904b111c4b344158f121052393c7870e4d0e76023839c8f07011446b43d5888e0f521e8c44707a10f4e22383d28e8b1e243a243cd887e0f321e5c43f07950f2621f83c8882b1e0c20a401980321052007c00f0829005e00b84148037212c00d47f7908a006a3d1c7a300351f763fb801a8f83209400d47759086006a3b9c84900351dc63e0801a8ebb211c00d475b909a006a3abc7dd00351d1e41d801a8e8b20fc00d4727907a006a207c40f00350e761ce801a880b101400d439b8736006a392c7270e491c6e393871a8e271c9c389470b8e4e1c2a37cc7270df11bc639386f08dd31c9c37446d38e4e1b4a200c757080102163ab8084800f1d5c003447d8ee211f2383c7710e0d1c063b887008ddb1dc437646e78ee21b9a398c7710e611d0e3ba89448d7f1dd435f472b8eea1caa372c7750dc91b7e3b986de8daf1dcc36b470d8ee61c322aec75b0ab91cf63ae855c88fb1d1423e46df8e8611f236dc74708f9100639e8400810b1b7c04246d78dae0212363c6db0109001e363800693cf0d3c4f34a1788922862508ca11142d1cde221873692af0d3c4ab48e78662239a512c5ad144925ce25a897292db165c4b64967873a259a4a9c2ff12a524d62db893492370cac48d46198886186222fc43d08bd185e22186168c37110c30d450b8882142a283c4410a0d1426220850893e716c44f940b3889202ca1dfc39b077d0196020806488eb111423a4473888a11ca23bc44508ed11c62228470823b010c08e411f8086047a46bc2b911ad18be225862e8473011411c451f8892147a1dec39b07790f061cd83c08c63112c318451d889214721eac39d07a90f461ce83d087a70e741e949f9857627e208dc04302352a56235809695271ab41cb4a918c1a2572547c6af072d27261e789c88dbb1b74042496b800e25ac3754a8d8c0e1aa2545c6a910f51dae3b58372951316b42c446bf8d7e001a543c05504912a162ea829695070cb41c74a818c1a1a6253fc4f70d5129f633d833a94f70bdc18c4a798cd615a253bc11706491aee00382130d761dcc37e4a758a2211a4256854694e7054c1a1464d8a2a153432686a694e30bb416d809694df03d4111831c94db)) (q (ReplayFast.packedGroup 6 0x53c0a887f3158e16fc653880b0d0232a4358880305e20e3c198879d05f20c2c50080d709b2134c4d1833d04ae1b0a654c2f10729329e3568b14994b1ab41c88393039e25ba651c073053d328634d82b30d2d3266042876c949f0be446d4a23993213443be87fd14461f745274a239446202a64fc26b068132663be87fd17a605cc2688c99149e09ac1a24c9999321ffa64ec65d0cb216ec239426d94e60d04136878a993723243f94c9989da13945634c9784c20a5264ac1550685324e0ef80690309324636e86ef020d323e2f484d90d1d2e2618883091712317237dc32d0649072637d81c8991b0d3c1a14c8b8c4e196256fc22315bd30b60aa818297df099c2f9861d0ba5133e0aa84ce979b0cac6164a97876e2a5a54cc01115312dde1738bcc8c0b0114023858c8c03180420486048db7110436d4ae9859e2dda47ccae911f12e3e5738bee8c9b1ac43264a97806e2a5a5afc44116bd2d5e1a88b5696e3110c5b84abb887a2aea54ac441171d29362208a4c9487290c54a4a99865e2a6255fc441157d2cde2208b3698870cac6214c29802230a2644c32b18d52db60068b6c990f21e447b4ab38b5a2aca637c32b18dd2f562fd8bd4990b0be44e84a8785ca2a1a624c5b9189130fe2dc8c3e97b31ab445c4ab78b5e2f6255ac7e3156d205640a8ab482130394084483d886620f2412c04710490f5602383d487a7011c1e94c83869e06140bf807302a61d6a640c37d07060d5c0e286c688eb21ec0078474868f099c1a34c7f81fe2d2263ec2e70cb531ee26d868e98f3115c2ce83dc98ef138427380188b330e8c108856a88eb21ec00c80170eb50a3601280e0851310a423a42818aa616642b4402f80d6002c01e802f05120a041468343017210e40b9815e98eb16741e38b5396a6125a639c23518e12a1e10c8a8696bb17545ae4913846a16cc4894b3789fa13ec59b4c718b5a163a637c91b04620b74637802f04950f4602383d098df022c032891a94d329a404b4c2b8bc630aa636c2ef00aa094a635c39107260b745e94c69845e162a633c6750d31319608b84a498c711640e2853098c311642974c5f869e054c0c149b98b32154c4dc4c5d982a2e5a62dc45907c531661d083a31189315e33a869698ab196432f842d016a11ca629c5e3041e30aa628c6630b01313e1728055189b08641294c4b962e125a624c05b07660fd2623c2090d8531162f3896298870d341928323046230c41778097034a0d0a620c3630c2a1a6261fc05b187b08741294c3b8baa258a61cc431078530de41782cb0fcd30d641682cb0fc930ce41a82cb0fd930c61a68bd3071d30be2268528985b0c8c1cb823117a530ae2a985950ad130a604b81150649309e0318252984b01841294c23838a0dec19c81f70546232a1f5c58b07d61642610c0eb096a121a60fc0dd009604ba60ec50f0d491ce639c882e9837092c057824e9833036c3d54c178cea2762559c21d042e0e742c747c78f8e2aca482c4b11209305633b85db0d11304e2f58c11841e2622589c2f711b5135626a84fb0a550c9e08583268aab15545894c0f8216242a606c1130956128a605c9fd0416084406c883a9813136c06d89fc980f188c5e84b819026300c105821117020c2c06c86c3109217a42ed89a3180b135c5cd4b818cce254446b8b8098070c4418480d901be199c17d89510d862e0634484d709ba2e02600c20f0bd62ffe1848bfd8cce1a225fdc9ed0e520e925fcc62d0d452fde31186a892630cbc4984bf5865e043c0a04bf38c46162a5f8c143034204fa5f7c2a70a6214ac052819b0d8d2fb638386c697d70aa4152857e97d308d45f3c32f06452f962d889de97c7082c10888d70d7e2f8606c830a97bf0c24335856a97bb082c3614bdb841e0b4a5e9c1df17a52f6630e89c497af18742c54bd585ce264a5e9c1cf012d2f4635686a2979f12a424f4bcd8bf2086c512829f006e19c421983be9797027404f86449793008c1d34bc78b52277a5e2cb8d0d112f0e2888bc18d561a825dfc09f013614ba5decb1709252eee2dd865e977301841fa4aa383ea0c2238ac35d06be1b2c36b87151546134c26c8b770e7e2ede1698bb58cee17743444aa38dae1c54345868f0cee19e455188f70bda0b4a5d9c9a303ea1b0a5d8c5df12c52ebe1058308975b0b3c551c5e515452eae1e3849897531d442844ba781fe04b40c689ba974b03fc1e384970cda0c725d1c66d092d2e862c7822314f52e7e0758486973b134c5cdc6790d152e6626c85e50d1d2e5e3458689084a2e5626989a297270df41c18b4306ba071447b4b91838a0e0a5c7c4ff09f223da5c6c6630acd2e2e18883091713037446b4b878db21b1c35f88d701ae0c2a5c2c1a106492d5e0e78b5697071a342b34b818bb6268a5bfc0b507e52df6103831096f7081c06a831096f30d8c1b288f696eb17645ba4b77858e2a8c47b8b758cee1a225b9c3af0add2dc6308860b11ed2dbe0168039049d252e22b859d12952db610c8073053e0a542e7827096d706dc46e4b698446160a5b3c59d0c1e190a5b2c0bd02092d8e2ce83c707c12d862ca860d13652a462ca8a908d1b198c3464b5f89fa13fc4c14b5d873e159a5adc6230b212d5e45e83908cfb115c29745e18cfa2d5a2ebc5d70bc12d661d188d696af19fc47b4b5580920f825a9c6690af9) (ReplayFast.packedGroup 6 0x3743644007997a218c3fe8bb1000d1ff6338886e8fc70cec1be81890d16131457447a981360f8a3c4c3c709251d96337855b04251b7e0fa88ca8ca717942abc4dd0d1d112e15587108893179c3444445865a076c1c7426984d20c4221dc2ff063107f62ab81fc812b03d424c40078ca61ea42258445197621dc003865b012a21ac3b282c115e5025632987a90896111465d8877000e195c32d82c108761ac4355882b10f619d436f87e3089228041c181b5037e06bc1be896306c617b4365874f0ede148443184df012a12c41ff84c30982219c428869709260f1c30b46538896111465d8877000e195c32d86530d621aac3c484b310c51e2643d882b05821126222844914020e0c26881a90a91194e2258445197621dc00386570ca6196a3b2c2f110551b7e43b8007197611142258c7c8ca7112422582f10d521ada223c32f0e99103605288f688170be41b688c911a20d6c340833b004a0df41bf80bf1845100e1648b90800f21dc00387e318023342003cccd10ee111c21d8a8b10e614845e08cd910f61ff44b18425000e100c3b2840b06222e2c3d48863181a037c39d8cd510cd102e1088cd0880719d4268843b08161034222844908060ffc2618c0509821f1c4f78ca10d2e218c1b2809510ce194c2a484b30962124c3d48851078e307c30b81bf1931194e0d481dd0f5203740978021062102562238449011b129c24f4007978221ec4b184250cea33643fe887709a2194c290859319761e24223840b012a0234206844908061b7c468830b0622205433582fb05fa235c10380070ed21c243b283ff180a13043e38ca10d2e0d3c30b8229052e0a7c2dd858100e621441e3874518ca219a3b2c7530cea10ec66446df8dbe218a3b0c8d7175e1b0a36fcbc110f6258c212867519b21ff443b84d10ca61484139859319761e242058095011a103420186df07fe130c60284c10f8e27bc650869706b620541a78761040e0c1c14b829f0cde01cc0fc85610e8a17bc05d86c90ec91d8606a83090cd60bec17e88d713da001c3b087690e521c242f786170ad608a41cf83a50b02121c1e384a710cd1b7e212867510ee10ec36f830911ae1d4c664c9a30b82335434c869706ca141a36fc42510ee111c21d83070dbe1ea4606886719aa1cec3b180d90e93082c46246df884a10ec06d80d709be1cec3a485c319aa1b7c33748739992164c43b886b151616dc2d885bb10de21cc42885530b32332c6674a8b8892112c5008a8a99b310ec5e0887b19af19d41b088f30d361a644b18a0106fe1704154842509822b8c05088f699ab164c2e185c10bb621bc2da85a910a22d3c4394653888a11241608653070606a42a64bc190ee11242258bc099a707143654cd18b6e21ba666c593197621dc222844b105616dc2d885bb05e221bc43988510cba1ab4358887b10d619d42a98ccd0b32333a651c2191945333e21d8c5d11ae0c2a666c6751402332e26985530876304c2cc8c5d182a1a2446b83090cde082c061883a891f123c2c04cc98892112c33a8a8a998f02f418e4cc5859223da661c2f706c20c62660c74305860b2436c4cbf841e25b265ec87b0892112c3544cbb8baa112422586a912c621ea426c2ff109931ae1a68c6a9973115c31e4cb794e217ec14d463193f61a6a15bc2b70c6132d64f686cc996713b40c24ca585360a542ea82070ad132762768438993709941a7834095870bdc4dd4a239586200a47ac5df0ad921361b48318867f102447a426981be235a0bac17504d2081c64d417582ea0cfc1c5826903c6076c3fe877d039e25bc5e98a230fae1fcc401884d150b1754461484d8fe60be43ce87fb168e213432c86070c4e1894405880714020c2c26984d901ba035c4e38b21176a19bc23e89a2944709a40ba833f0716078c3fe877d039e25bc0ef8bd3168e2f54510829705763272510c5d50d110cfe13487f302ea078c40181db0ffa1df40e7896f17a6058c652880b0d021e743fd82f90616280406e80d709a60db41848963040e175419f82970fae2ed410486c3172d0cfe10382f904aa0ae419e81470dea1b0c105833f049521362c98c13067f16dc402426d8cbe10b432c426982ea073c3be87fd17a62f64405896f144209841a2815502e22a1414d4175944609a4175884d0ffe32cc03c807302ea09b40bf417580e6039c0ba833f0f1532ce0c280ef01ce27dc3c54a858bf617cc563484d944621340bf814504d21fcc17c8b4705d60cf4184868904aa081c54242699442202c511826902fe1ff43be87dd0fe62d1c0a282f50fad288665a87d685eb0be419e830904ee1a22136c15504da2b1a134c0d50fae1fec510880b0cea09a4358880306160c445da8cb284d309a417a8394996b24ac40286710ffd32ce5cb820d11ad32ae2db824c944303543be87fd0fba23443f94269995609a4426ccaf0fe509a665587d719622014134884d1442039c3ff4a218f1600e401d8a20909b1df42f885f7158e1ffc077884c84d31df43fe8343029e09a404b4cb181aa2d2a657c0d511a132b6178838e995732ac511818500ea05fc3be87fd195a053c0a9809704d21e2a656c7f3195e1f5a655ca23030a1f5c03e8cab144605fc6568ac702aa1fcc657c7ff0ce2293c4024cad8ffa1df404b8a23001605fc2098c9f02c132ae511801d02fe05143eb87fb034e))) (q (q (ReplayFast.packedGroup 6 0x18c0a081d91acd02562cf83c701292ace11a85ad156624c26c2c0630b7625d44b98d849b1b018c6c5c3af0b720fda6c4c041027d360e2cf8d829b0f0f1c4294d7b8b7635ea6c2c9371241360e1e384fd01293606031832f0b7224cc1fb83b3124235fe085832495b3042c071813e812b025456c4d7d8dce0382053c0a700f935ee23683f88ddf065c24a40c78dde031a6a6c14f1a9935e660b87ca9aef0bec211c42317f535d633a84fd140213642698c4118ae2d9430988f7038a0e0c63cc0a50a5d2f261d8803e947b173c67245e18bc222645f489991122265c4518887096a217c1e389f10b3e0cbc07a810f026e126424b8b5309fe19b43348581044625dc451885f078e167c3cb88790492093c1608975114a16f422b88f918f218242af8b63084628f45e44d7388f602f424b4d7183ea16026b7c5bb0b722294629889e9adb08541248d6b85ae35a617280969acf07346ad4d6581d2038c3b9414d829a034a6a5c231049117862f08be9112a0cbc4cb80f50226043c09b8d4b096a21fa6b0c37f06fa028416181c89a9722243c788570b3e0f1c24b8b530cda19a43068581112e088c4ba8977049134ae197891c954f07d45534b698d2a2da41904c6197c20c4418480df0cce19ac17d8c410b022ef635f870504512ede11189b88bc32fa42f08bb709ee13f44178113095e0f4c2524bb78bc22fa441a899701ea044c417882d096a2eac4134ad98642088c5de4abf80ae03a46b045e197d2048435b85e1132e03d40218113051a110427d850109fa223433a868914021094291838318822eb455f8099140d2afe2808441010a2afc38c8bb6851b13540b1828d10e219d45008c5712c62d946508d2a851b2b6424a84990cda199423d843f0d2e184c5cb830906161b9c1464ad990ca215433a8a0118ae31045b284d909a6184c47b81c518c1178625784b510fa220c43084fd0cea280426c84d318ae2b6c6208b6512c6181c30988850baa23dc2dd81c515b2195a26ac4d510e2216c44687d1037a2f841c1849516ca0dfc0a4867d0cda0d8c567808506160c2438c80df188e0b4a26ac4d5092a12643328479087e352c34d8697188206f41b28613070614bc545840c89ab21543e581bd02922d941bf836315162b9c3e585e10d96135434b86130e7d358e02e81d90271358609c8d15839a34526afc9cb012d356e5318d5a9abb26f42954d5b923e025a56ec68115b9356611185809aaf148c1bf4d558bf229c414f4d5384ce174a6a8cca10a5614a457180a3038d353e15985829a9b07340bd4d4b8fa235261e387c29a8f0b241c14d05808234126a2cb81103905260dd8c60819705240654d43835606e43634be185fa2f82695c4d309b21704695873696cb0d945a040c796ca0414063830a958310fc560426984d20c226a0c5c111ee21bc69c4d3f80e61de269ec0eb1a6934ee11a85b10b1d34e665087370d2d34de07180e90ee934d607180e90ef1251e085894687730ee401f4d33865e044c2558c0d07a6018c485813f01da24743b94d31930a343a697c10d128d34b61ef895f009d349669286a49a33003c00c8d189a5721bc47b4d2986820d0c130814f012d349e2368a329a4b146c04b4d23893a1aa2690c05d0281347e0f281d3012d23062d888c09a3b145c3504d1b81d22bea68cc0170f45345e1ae82c706f934560ec80969a27003c00b80190eb934464ba88b69a1f0cbc6844d0d8c0e2092685ca8d0c8134265318a06926708b44994d07843a01a401f4d038c0e13dc353405380a6050a02fc05f1a05341602f80969a0707640a14a03865e280a58dc5c11635340602a803e99ff145c35248258b2220942c54c7789c231da65cc6070b4e32e2488c1911221310e1958a63188533f62d28c1299f719c444d4cf980920f7a67bc89712fe224a67ac23519d533ce676889d0b4a2172678c5b30b1d33be21083dc99db169c2d0885899d716c45f94ce982fe060c0d080a903e1339e1e683dc98ef139c2538c77001e005c1ce849e99cb003c00b80190ee9338e00b800f00321f02670c01700320e6a66fc01700323376007877299b7036c3dc43b5876a17f42b74c9989da32625e1c6231785336666c8882811b14440464cd990fa22141e78bc699ab03d40964cd18762121a667c0190e8d333602180470945332e3138096948722ec5214cc9832e04b265ec2a7170d32ee1658af298d714c4260850a800f001c6354cb7800e32da48cc007123131de0038c769863001c6184c43800e310a614c007185129a60038a689913001c6444bcd800e2f325abc00716ad2f4e0038bd292eb001c4ba464d800e1932007c007001d005e003801694a7001c5294a99800e2a6245ec007117929960038a6485b3001c16c4019800e0062471c00711c51f7600387dc940f001c5034a71800e29c24f3c00713cd25be003896e92af001c4ab48d3800e234a4a7c007129d025e00380969177001c45d443780f20a5421b80390309326607783b7090d31f6105883a98cb08641268031005a121a611c0b1016e09425e0c0d70d91133e27184ce922303140a38911020d2ebe0f0818497230f141ef4aef875e121a545c52b083614ba465c35b06fd21ee1aa837c90ef0f1c63c4873859e2c3a437c1c510d70b3c1c1486788ba2bba431c11b068521460ed8a3a90570cac19147fd81ae) (ReplayFast.packedGroup 6 0x22ee68d88ba998719d434c8cc30d11331664d8cc4967f06bc59f463786fa0dfc16782c70c6d333e00b800f199d334e0c781c895fb06bc57e4cc582fe06140a980730035330e31a837c99830ce40fdc1fb04552fa60a98be902fd3096039817c97d3138c2758c60829b16ec4ba8be30462092a08ac11502992f8e2dd8975184a025a5dfc05d02852d361658b4c94c717544b649098b7624222c1c0950b3e0f1c34a8582940f298c503805d03ce050a3d4c2c30f512cfe0df86d895bf2b7c4264b1782a633a40694afb806e0efa553c21f1aa92a262fc8660944710742984201857608024fdc2af0afd1ea65da8cc48f172efc096475991ae11f43374739929e0bb4370467f8d7e1b3c0284579813a00845c344038cfe13ec34d428d968633045c940c78af2031c41c828d10162264338889f0e7222643388403113d1ce626d84d909a61f5417b887902420c2c5a189c311b630541038211041605ac3f88b930e8625f41ae835505821c5457487050ea202ec06180bd10461a4c452831d1936142c111822b0eb6125c02b83c7049a16ec42f440390f2100a36fc0bb0eb5100e17b830b1686270c345868f182a05ac33c85e908051a765a18bb5198a2e4a0b5c025108a02f40b54579818e221a201c74317260d741bd8d570db10eb603183ad007d09e6104840282d70df41bf8a7b01420a9436f40c782d6031c418828d100609e42bc889505ee19d41b089fb0d3915e643485788dab19c444945798cea0d842bc884513de310424687588d3b0d846618699044634322bcc2f706c219bc2bc8cc28c6f06ac0a5441f842a08bc126427985ee0d842558889108a330c080810306160df41bf89c3004a0a940508aa682d721fc063c28d018e1fd4669867505ee1e044148121142a107c31b84fd182e1efc50f8d5106d2134426c84d3101a121c0b583af076220cc3c58c9b069e29cc1cd416b943e0dc433a84fd19422c84244882707a205ac13c4637883e285417b882f0d3a0da440686d5104e19c4419878b0e7218da3c5c8db0fb51ce60318be904320ec457d46d5982e1efc33888330b4a304c3ed8be9069e32641a1834102aa1fda34ec82f05ee27ea20fc4ab096a20bc41383d109fa287c62b816b0c0e20d439c85b10b1109e641a860710520e7c54488330b4a05b422a88f70f5214ba0b6c5a512c105ae2cf83c70932124c18b8b16818f0a340638cd3051a05b413c8d6702420bdc1858cc302d62ce213cc6750ff6305c50087bb0816134407587f3090e19c44b18d2f100a17544bf8c0110121f5c64d82e71a560d3c3c58037053d05b625580c7824205b43fd88010cea280406384fd1aea1364269836506c62c846a0896282db0d8417b830b19862ce4575816b938602f459f414b8db21b1c5f1826880cf14c45c780a504d21b7436b86f70daa052c0b5816d01be107c13c8066818f2d9440084fd0ff6288c34e837d0cca0aa434984950dba031a669c28d0ffe334c4164adf95be1a625f4cbe919361dea6b3c36115d52aae2d185e308ae2aaa6afc057027d26ce2cb89b29aaf02942984d3584320932695c219042a1e2a68dc2d7192d100e35f84030db133e646b8209061133de0728d8e8e6f18c442244559576185c39b876f08aa1b2a4fdc31b13f627ba669c67506c228046ab8b2498f30ecc2b744d58c1a1352630c153068e005a606c155001d1e3e02c878e97d3038c6974bb78366334a5b4c037078125e621284c10aa9249e05181c88d27028463c45e18c0e088c2c643df8cde1a4c2bf428d865e26a414688390bc225e45b487d5113206f419788a3176e018c4cc83d507060b041ef80d501ca03b4188875b040e249a1efc063065e1e5c09f814317e2042c0f780b507f20fcc6b783b10fe20f7c3ad4bb791460cbc42f83d3181a22443388323176e227a5b4c28d107217844bc832f135203ac0b1832f0f2e228c4cc889107aa2da442f806300be2b640a18bf1012e06a46c282310706229416082cb04921fc410a8bb384321d6a5b4c1210b3e0f1c4cb80f5092e19b4334847b06160c242c08b3f804a07d44be49ad85f60bf44be4979851a221a485c20711911e3e1d9821f1a3513562bf866315b50f7e1168d6c851b2fa414688310f1e0cbc2f0896310fe13543e683df00c6242c089810b021e0f546c28d8b112e177c44943df912a21a442b83d307be303444444d59402134433a88950f1e0cbc4cc80eb132e22241ea84870216043c1cf84d510ae0ebc6c28cf689ab167c1e38cf909a9242e031832f027e242c0768d2b0f810f7e5f083130b3e0f1c04a8c610a06135402483df07c2106401489c70afa16043098bb289ab02541e3859f09aa03d424b8b530cda1a541858b3f06fd13565b4897902810a36197828d1352135431bcc170f7d135641a86750f020cbc2f0899907aa20bc27e8d67012a042c0878827105a36146c8428d97d217844cc8d35024235e427e84d500c6265c07a828c89ab35e427e89ef06c60d94197899701ea043c26a849509320f5c3368665087e0c2c59080d5028606a40f783830a5e2a2c04c8637135934d64cc832f0bc2298c69a8997021e364c02e8d5e9b27265c08780eb065e050c0ec8d5e9a6b21f427e832f1106025442980631a6a03d424c843f1ae934d6197891d1a6a04fa6c8cadb106d363e076877a9acf0cbc27e8095104e)) (q (ReplayFast.packedGroup 6 0x37ba6fec9b510ea3892474c8e90d2237f43fd87d71b36200a140ce171c361f843f48281119d386e70b87e10fce1fa407f81c31c45385e57c8df91a8e385c70d4af986be2be270bc1c315ce385a70dc88901fe387a6a3c1bf1a8d37f64748e071bfa1fa2703ce071bf2233c1bf88691bea2bf2703cdf906be381c0df81c310d237ba703c3830592381c57387149c0f21a47124dfd8fc2233c5798715155e1a4a4a0c0c30cdd23a66f8894111d21f843eb87e705ee03fc18580dd15860c744e1835d06be07d45c381bf1a9f21cc71148e98a421a44474825f0ff620241658dfc84bf38840d781bf1c560de44478c3710ca097a474c37902420ccc29086911c4e1df43fd88011c36300440285b711d206d43dd8a430ff2381c403859f078e37d457e82c306fa0abc6a74df59bea08345c548e987060dfc16082c90586260c0cb819b025a1254024866d11d1389e29086911c4e06bc0df8e291c5703fc6fc8e1e9c5321946fc8dee9c4f14843488e2701fe0e0c16482c306fe0d7c70fce1f087e110424c4e2790ca38961c182c905860dfc1af8dee9c4337e41c1837f05960b241af88751c42223a711c12d07060dfc04e835d06be22fa710c0ff1c3f1b7436587550a121a2c3448daf1c3b11e426084948a13199433c8509092937e61ae8c7785860df253ac511011a2c5463b8a7517860f4a6f8c69110c21f946f88df91c3a21fc6cdc1c307060b2416188cf176a366c36389831bea37fe06e88d09b37070c0cd8af1151614ac6ff80dd01ae134c6cd4e1d9bf21f94430869106f214843558885186a37f62f38b1d935626d443988a7035e2ed4344868f0cf219ec39d8983084e2c726fcc7e510c20de470b887f0d56221461a825f931a229c1c1835d06be097a6f8c7e510c237c46fc887e9be31f946008881176a21841bc85211be21a8c4428607186a179c32089ab0d1237f43474e1b976a19ec17a8929190a1a2426285ed0e7537c62db86a50d46307428a8df09c3317dc330425f967e1c3c12f4e1783860e0c1648715119d38561a7821900e6346c00483b709da37a40c28939012d2c5e1a78b169c2713dc3494c2d89ca30b2708c219179301cc5e44a97869e01cc01f8a9704ce0a52707c4db0a612db62ef888083e307c404582e516d9041e05281070d2614c437684c10ea6142a6eac2191ba92f2602d8bc8948716ec23484b109d2290a706c5bb04360ebc52b4ce9843617e42db8935119a15bc1dd80649837306c674824a96b708d45ad49bd937a19f2705c1b50251380610b824a9bf337e47008af29c1303d44224e07978e2f0c1e84e0589da13946714e03934619e45cb4df591ae37d2700c5ed0bba09ec6ffc3091716199c4d184d30d1537e65fe830b01ba37e43444dfd8cf237ee20d873a9bf319e46fbcbb50d121a3c33384d9134637d618580d71b8537ce33c84d911892c3e0fa86ba85032bcc437871484ff17ac107828084bf2ed42f3868f0d122c3c213827d04fe07dc12f4def938608246f74df18c4e187c483883f05e617dc5504def938608345c34a4392aa290a5eec21117b937b61038738899f143c2674deb805e1ce26f4c055043200fa552caa51ba1379e152837c917322e404b497188da25c26f2c8c71005378e17b82f90fe5378646388089bbf14643524a758d5629d26eec81f0f26253c3f64ddb8b3615fa6ecc81b06aa200a6ebc5d1057618ba6eac06b0531369e64a847485db119c1768da69ba7066c3774af1831a2bc21edc5850afe0f6c1e44b0f8cf219dc5874dd18d561a94351851519952c3e47b8ae9161d28be4ba8a2e9b9f070c57348fd899a23f2324c6490d712b86354896511f909762f6868e83fb09740fe456b8cea2b82182c5550ad5095e182825712b537365678afd1a8d056e0ad87c69b97027445f4dc98092335262fcc5f00f231826b5c01b001235ac6514afb88662bea6e3cc9b0ee5371610683109b8733e43614db5875636d26e0c01100121e8a6dfc20f17bd36f618c831b044e08944e04dbb81b6231a6dcc7ed193631843b94db784121b246d74db58bee15ba58dc963140210942608b1a9b67134c6d74db192c628045da84250e7536be2f685dd0e7d36b6111831e9b5715642be4ba381fe2e8a6d4c0ef0309369e2fd86609b4b039c07787c09b47039c00d46318d0218c44a94ba3974626ea6d0c47909292cc626084790925178607f8b310bc20c7a6cfc1d517e933460768cd09b3b00f41cd4d9b841223126ccc0ed0035014e07680529b2f19c43d84d95869e298464a8d189b27039c07787a2962f2c5c6c8c4ed09ca31826c7c59f0b2e21620cac2ff109a256c34c82b10b96065430b870b0edd36162f485669af708d41944cc182a61dca598cb31137525665398772832b0bfc3408cc1109906460ca819112b20c6a6b2c793012e35944f14d7581d21dca669c37f06fa02846694279841a09e2017c407005d25e6220897885eb19ec17a49c98b662722033c2a700cd00be044802e88ab110c22a4a07865e281a662c34f1989249e21e89269907326c6414be9869e2fa2553c009154d2afe0048abe9adb004c6b64d0780aa341a4e4c4af1391251e07389469adf01846bd4c61869e31825b4c43316d1359e02e82489aab0bf41854d518086046404b4d41859e34be0dc83829a572cac18d4d0d8ab619ba674c2d7012d) (ReplayFast.packedGroup 6 0x526471885b0b4a11143e88067062618cc43888831a6622344ed867509fa052449d8b2119421dac0d681970a5e22ac5458e251a720f644b0444580ce20d419582f103b62a4c45188e3088a0d4449587ec96bf015c61e49e7845a38024bccbd3146e09840b8829a91c733ec44146f585f20cf232acdf51b11157606e8dc484f7019c41a8793140224a434788a3103e1754356834d11c61952083c067106a1ab460b88a280cf019c29083790d22031c3d988cf10e215e43e8840b103e1e4c50089631c4617547288ded0fd9019e033863310e209ec3d981c31c8a32f41bf838301b6037415387d10aba207c17c8ae50cf6366c494868909b2134c45f8693013a04b4083848d0cde170c4bc87628abb1ecc44183790a4221c46cd83350f261fb46ee8db9162e337464d834f011232dc2fd84671bd61dca13dce6516be09ec441855d06121e4c4a884d113ce1fb46008cfa8abb081c2ae820f19f515763f68db91cdd09ee5af8163024221c440f82f911a22324012827b07060df40d981c506ae320404286e701c20014061867b0d12381c33785c30ab909ee40f86f5036609ea37ac37f06b209ee46888c9004a0be45af8163024218cc438867b0d161a2470384d909a609ec3b185c30b8a19bc19e80c3028e038437386f496bf1f445af89db103d2d7e4d38aeb054e220c0de8067100e0cd46878d33013222345af88dc9ccb019c403887101aa0c441038cbd0f6639b43e889a711060b0407680e51cc939b60758882997b0c2c17d8311038604a4097837f0706065c04e80211979019e5a1887117da39b43e889a7037a2bac26d8be1180a019a736cbed103e220c5a182f710e239c43d988cf15e60c24185835d0582081c06a80d704f21fb46dc834f185a39b2738cbed103e220c17b8e710ce22c4c44d4e718fda36e44bb8e6e9b731fb41a7807300f232546dc4e6f869e03ac3c98c2d1a9a29c4736c29f0bf617cc66f4e6b8cf2134c34348fb8d0223ea32ac39517a6189c32c865d0d4e13dc32a4a318cf611243f64655889a1954518852e9cd303ec0948af1031e22b2733c2dd072115b61cf856c881b10345754e658ee6398e197822d1acf359c6874e61865e042c6b18d0e97db21c40fdc67b06aa0bfc43d837f06320ce40c482a501422fb40fd4e5f85fe06244e1816b061536a60398da89cbb13a46dd87d09cb72ec44504e59869e28dc0c04e578cd60c2a6fdc5e716ea1a2434786450cf2149c6fd4cdd99360d3c5308a73192a33726d9c68b1b661a2272ac2f90cf61a242f287e299770de443887ed18660df42f38cbb1bea26d4344868f0e962bf433c82ab04fa137a2bcc1b501b62684185838306ca0d8c17d83110af204ba6e5cdcb025d394e33888829ca30d6c1b1887117162b3c57e809907060b246ee4e4f97ba2e2a726c675171331745ee8b889c97036c0da814b1c9304bc723c09d0705168e2ef85a30acd340e2cf83c71a05112e494867b05f22dd472286890bca1cec262833d08960cea722c0d71aa92ebe03185b3049d255e1a78957175e253a721c67b05f224a460a8689084a1cec2b08c79898619ba605c68f0bd61a2c33b8c05181525ee24f897b0a2e031a4d7c5b918f110ce26689ae878700dc21983c298db08746364e41821a128a71fc4db140938f633785991b0b11ec23c8b2f18b236122e5c2ad004a256c19d86990b9607dc05f871095730ab4012836912a621344ad8699017a07d455c4e3b9a2e194c697835f1c3934be5ba8c050ca623dc5748d2e9c73378c1844ce187620ea46704e378b42304271ac025170d18c61b486309c6719ec3374bab89ee2eaa63fc0db18fd38c6103820f121e094a141c34305060d22681c0ff16a6340c24c4e2f84e6243c6514e2d8cee176c3434e2b8682375c3514e2986b62c6a713cc9b0f352c6e33a89ef0d320df44b186351635389627e84989c47134c26c867516ca31145da87a91a72148c1c14e21976a387e3478dab89b2268a304c6091b553876602837d06fe06ac5744e1b84ce0b6414d4a37869e28dc5e948f58b4223d270bca29001d250662e868912821b0a703c2f90cf6232446889db0d120844105897d128315844a0436b8bbe2ffa156c36b06720ab434c4dfd880e104c3014d89976a2e5a58bc0e7162d0a3e1a4828f0685342e1168d6c951316dc5444b6b838614ac0cd8ae70a621a3c345841d0cee23da206c1c309b62bcc1538c050d1e1a2c5b5853115ce107433b819b081933260218d8897ef30545da87ea963b1dcc2cb875c823b068408e47e38cf61f8a13ac67b0d120ce40c4837d054609d445f48e983d63742284c1991089126e0f38d1f018d109e1e3859f0b010a060c68cc884bf23a412f87d70ff61a446cd88030d5620242f382cb1b362c7213ec42704f9097e474849b04be1f9c07f87e10d220a0457c85210d561fbc4398d1716ea1b743aa85090d121a2c2f28e1d15fd097e24d88e90d22385c29086ab04bd126e6f888e906f22fdc3f08d0b0d721fa431981c30706233c711871501ea1a4c27b84a1094a12a424d4d0b8d56144425387ef094203d46854def8842159a685c7e110e62be468b86d905ee0c2c4e1831d01ba035c0fa86be97ef37c44748d0b1c0d126e24d8bf707a5342e35584a70a22351c6fc8af91bfa06a46f785e70d1e13442a4844d114e0dec6854def90ea)))) (q (q (q (ReplayFast.packedGroup 6 0x35450342db8d461a9416d89f906810b6e00a88fd06850a4616d8c8a80df01bc41a87b300ce2254438829111420e143e888d30d5622ea469c88310e21ecc0378835070a1f44729889b0c9a223403388950522228453a88bb8af2228a326c0db13560c2c4d082a70cda374c725438591c6220c60087ed0c9a207c4b083848c9b058c033887108970be47218308870b0cd44418067112a13a413983848523220c03388950f660a4406d87d109d203540378835197609cc225881f070b37740f081488523220c185866712fe33ea037c06f1142220c148832b100e1ecc46380db0fa20e143f6844b1176207a1c2c88300ce2254148806f11420cac40388c701aa1ecc06d87d103c613a41c2817f028a1e4c2f382f512c6207c451814f0d5e191e48c8394870b0d341a88a31103d01be0338895070a01bc0f187d10c8e201c17b89d10f65191e1958290870b220c14887b300ce225472e8b9a80df01bc4518067112a1ac414887b3070a223419582f1100e0e5407f87b3118e254c06d88d2870b019c44a88830d6201bc45182910f26129c2a584f70a2625bc1ca8b9b0f66231c06d87d1069a23ec40f406f80ce22543c9838511d201ba1c2c067112a1ac4441879309ce138466f861f194e14cc28a8a17123217542f885f30cbe226c3f68593182101be03388950d62220c482885b00de17541c2850f0c9a337c2f885f30c8d19362ea85f70bf6191e44d87ed041e24ea1c2c6470d4d01be1488067112a1e4c32683850d622a9455c851500de2ca652f8cde80df019c44a86b105221ecc3c984650cc21974313809715aa01bc3e880db118e2e6a56ac24701712ae603388950d62329c2a6846519bd2a960338c1d1129234e3e8834d103d22ee033889503c613a44b0814885231ecc43882910c66394c44d88a906d6177c108820b0d12198c33c86771c8a159c347842111890a464718291103e220c03388950f661e4c46986670616035406d87d111b60c242748db90fda081c1a788bb0291234e4508291103e1ecc43886890baa17ac3f682e711a61f44521c0db0bb617a4722830b06220bec10888c512b3135c4fe48d399360d3c651895885230be41488e5311b6226a148c2911142112e3d982f90cf60c2c06d80dd00ce21c446486890d162dd42f2873b098619bc0fc844a85230a4441a888300ce225471488a30fda0be43d988710f261aac18580db0fa223245218e4319d2226a224c35b09090a46552844905c60a443d98067112a2a9422482e311a632143e848d383c62ca2224caa511061ecc3c987ed0892036c3e88007103e293c67d444986162a9433388d3072e0bc422488a091a70bdc40387b300ce22543c981a911a62b544ee4aa59106019c44a86b10d5e228c72d8cfa94f331143f64a0f9ba2078455244f18d022ae2277c309090b1a042e5433f91b6083c2f18a7884f711fc242814280cf283c26880671252207a033ca0f09a2019c450827b140a1fb213dca0f00ce148413d843509de0cfc27886710bfd13be507843519b913261a78c9b12b109ee6cd8dc704f61ecc29080c7106a019c4508a0f09a221c46f586b90992164c2dc885b08ae26943458c6303661a3c5ba86790bca2eb447b864305660df2264ca0f0a4215bc2178671099213ba6f5c0671142283c2688a2b1135371e0338deb1141366e03388a104f61ecc6cd8dc71bd7081c10d836b1135371e171834b0f260a5c1308d1f1475366e5138a0e97370cac403427b941e134403388a104f620d40e188cf10e60e0c1638b9b16d509ee4418a0f09a2019c4508c090fa224a4347881f0baa179c13d87ec9acb01746874a0f9106019c4508e531152366c3e8889b141e21c42ef8e6b18261fb44bf898916ea1a3c33d82070422082c26c881f118a0d3c0a48c9b1b72391449c8d1b1aca1eca6e2c2191a352b5e3638ad711ed366e729889b00ce22846c6c5df18f50c3e1d3802700520c3a30dce6b16ea258c34784d90e86186a0a4c34f02913626163837b134a19f4269819b11ed34e668f813513b934a625a8d8c9983018c1988252941f283c4414ad797ba2b5a657cbdd134530f60b78a369853038c0748dc6941f283c657881e941f035403388a1141e1fb42f38bfd97fa0c2a507c9610fa2035426d89fc92c303bc0738dc684f7326c1a887931b2213b4272877319be01cc70d4149993605fc6d48cc0820f0d4469440678292201c17b88e310e225843e880670f660c2418582110416035c3618c5d182a37cc13d406792c21f440838067141e20d25c4c33103b60e5a4b0c149100e041c17b8067106a0bc44718c090f66236c19887ed13b60a4640f819586960e42083c149100e0bdc4718067106a18cc35688a30cea236c44187ed032a207c083834b05221f420cac36903290a4641a82f10f260a444bc8a370bf617cc0aa8cde8523326c148877302a6039c4a2cd9102fd0a463198e2f1b5217ec2f984e519bd0526033883511c621c40a487b305221ab44518675115739145c4429180ce20d419582f1072e019c41a88e3052222ac3e8493b8b4a2622455c14918121eca148c32b0f26001c5ab881f149e1fb20a4c067106a111445181490f26019c41a832b05e2238c2af80630b76094c49b891b1a3e0e3c148894511550a461488035044122ae3c98d1f1852025c3b9810f007204e2222c6ad1a61) (ReplayFast.packedGroup 6 0xf6418e430585ee03da180cac301ed027e00980f71b822b0c0658489097a027c3c98047008a33c204fc013001200443e080f71b8203fc0658489097a12ec0f7849509fe13dc459816d0eb61e1c18283eb013e0c74470830106060bfc59582b3153a172c59f8e46813f0f5c3c382af0af6239404e809f0c861e542dd8481008e01041fa86a50c961aa2182c0f70aea274a0f7c0f70026002400887c102da1d6c1eb80ff0cda26ec18e830509ee13fc24584f9038204b404e809f03de019c3028671163918165468b5283df032c023804503de31c430386230f221e542d0864289f30abc3c386d70d9a0f64094812d003e01421ecc787055e1b7439081c30a4624a41ba430581ee19b44dd80ff063a0abc23c847b0cd2004c00480110f8205b43ad83d709320c14112838107b22a741f580dd02550fae07b801f004224921eccaf10502007c33f438183821e2a18fc96d0052159a182c2af07ae032c02380450f0e1e4c1e587330e621c2c0f786230f2a08ac63881f50f2216842eb856883df01141f5416d81ee03fc27e8e25092a19b4332831d164215ec30387930b661812065c0cb199a1e32065c30501ee004c0f78dc1001200443e0878701fe032c0e188af025204b42958531003e13e404f816d063e34ac1c082a50db105b607b835d16d5032e0438091011e241c00981ef1b8203dc07f8305001200443e082f715860c74157816d07b2019c1128c7f1252032c23d85cb033606c429545cb8f0e26041ba81c10e3e04a4096801f0d85032e07b80ff05ee0c741128ac3055e011c02088b3092a0f1c27f84f90f0a032c6c5879108ab037459d43d98026002400887c103de3704182816d0eb603dc56180ff05ee0c74157878707b2188c3ca84550cca125427f84f9125219dc4c08abb038214c222ac3050d150f6602380450b2105b607b8ac301fe0bdc18e82af09fa38941b888ed0a5212540e0866508f22c84303857b0f26115456086050c160f640b687950b521e42267c3c700cd0c1600981ef1b82002400887c1199a1e3407b84cf01aa03fc2688091011e021c3c38013001200444838671090e1e441cf82f701b6037406b84d909a6236c2aa831d0ee21d5c2e5877f069e32541a08267082a0ea43c285a5060a159c0fa85db1075192635686a48b9703dc17b8787119219ec0fa8940899f03dc048808f010e1e1c07f8e69025604a4483809b0a461254456866d08f60c7415786c701ee19c43c88bdd1249132607d81b1025107be0098011001207bc3bc4385918e03da0f7c013001200443e08041008607bc3cb80c7182e1dc407581db027507be07b82f70616010402180d5027633240478087070a0cc40f7438581ee0bdc18482070082010c06a813b03520e140098009002201140ed877b07060b0412686a50c921aa21c2c0f705ee33343c681210026002400887c100821e1c02184f706160c2406a8025027606a43388a8b11ba1e441058c1512fa2cbc0a4c0bd092903de533877c8197010c02283290efa0dd438f871d0d861bcc06b80f7019501be00c827080ab015469a406780ce22540a48835070a2284358806f03d228321c2c5cb09921dcc40382f7118e0c2406a8025040e0bdc1c28067112a01bc0a4883503d21e4c19882410492133c09e805d0bce177c07a8097063a0a840fa8a4104551dce2e584c90c66019c44a806f029220d40f4832d151e228c72d88e28b97172c2688149106a019c44a8a011286228a2e5c38500ce22540378149106a07a43e888a30cea216c40f82f90fda1dcc403836911a2172c184477391060e14033889500de052441a81e9065a043c53587728fdb019c44a8149106a01bc0f483850fd91dce09e891d01ca1dca42dc067112a052441a806f03d20e143e888a3117629e23f6c7d1188a228a3e8c6af0a2a152a267c067112a01bc0a4883503d2258c54788a28993052441a879312310e160378067070a22520a4c85b00de019c44a8149070b12cc44141498292207c267889b17da201c1c287ed043601bc03388950f2613243e8485b8292207c5f688071aca01ba3e8c32f1b3e093c12982b51ad113260a4881f099e226c5f68807070a1fb443885b7114239541ab8359099234bc3e844cf899e216c4418149103e19ec17c806f10e22fb42d288070d1234cc2ed888d1192082c2b08e3c899f01bc0338895110612cc0a4881f0cf6018c5f6880713320f54484897f11411326033889500de07741978d6515b2367c0a18d0b1ae90e161c288a300de019c44a8793110612cc26488a10d5637440f38b3516662ca2264c149131a207a1c2c1491c52207a0a4c06f00ce22541c281dd0992228c44184e901d605243f68e531256226a264c8d300ce22541c287930992226c2db84cf11d202246e844cf80ce22542f885f7099e337a474c6ab12ea2a846658658899301bc033889511a60e140ee8c010fda36e41a78c2905ce061426484d113aa328a469c37900ce01bc090838502c6228445d87ed1866234c72988a891a7179c45383830c7e19140c682b3124d22ee033889500de0e140ee834f1852326c5f4877300e6061427184eb1c2d0e163e88385100e220c67d88710f67305460288c71386037c06c8c0b0416137446243858fa201bc033889510e2220c5f084b3070a301426e86711136300c60a8cae870b01bc033889513fa)) (q (ReplayFast.packedGroup 6 0x22b60048bcc915700245ab48a980122f4a451c00912e9210e00488429143002445e474580121d121cdc0090735103e004840e9137002449044118012104216cc00905b1101600484048fbb00243ee4895801229c2323c00912dd02ce00480b28c0300244a740978012025a29bc5cf112e14dc5398c95029e2bdc21a86470036326c3004647801203bc649809704c2180229bc7d30baa31ea143c009123105be1a086a5001220dc442834314aa13340d38af7086a10c41438a19090e23f40b78646850f002441b8343034e0a1c29b8646850f20dc44284f7112e1a8c15d860100120a1c1ca81a917a623743e9488d98121ed2441c885106e20841a586018ce21802438c9c3118e212410680d91b85216e068832b064919366a3864c908f19ec344892905ea13146d7464d85f20c24104830b15ca38d41ab8c7682e72db4442402f80120d3c215843500e6053c0b988bd086e0a7c130802f012d0ede1db8c9c82eb1fd43dd81751011120e2808ae30a5503c606d8b48811b02343bc8727106a19c43ae408d801213443bc839b073a120c3ad80f1090e19c43ae864d0cf2134c4bf87c10036023425886ab0eea1d1c59883c70b59193672287790ce21d747278c150e4e36ac004877909a2120c07886710eba30541cd84870eb61c9c1ce87c1011a12c43ba87470c9a169439d83a10bd22f12078c1210e4e035465e80f10f8120d660a8e4518022544345868f0612115433c8c7c890700243bc84050e4e103c20886750ce21d744b1897f1256290c60a85e90baa2804722801b0eae1dc42688e4d0f821cec26089ef06b6205439c8b7b12ad03c63ad80f10ef2002427480d50616199c33884830eba283c4bf801a904b16ec2368bb8903f19d432a45718ae2375a033cbe500cd203e2b88e2a900f2ebc03347ed99ea019a3e8cceb00cd1e5e5f980668f2b15c4565479396b6019a3c8cadf00cd17862f080668f1b35ec033478b98d2019a3c3cc7300cd107e20f80668f0b34ec03347839566019a3c0c8ef00cd1dfe4d480668efb349c03347779182019a3b9cd1100cd1c8652280668e3b2f0c03346f39392019a33fca0300cd192e41280668c5f244c033462d97de019a314c94900cd18964fa80668c4731c4033461d97f2019a305cc0700cd18165bb80668b972e8403345bd938a019a2d9cab700cd16c65eb80668b5f24c403345ad925e019a2d5cbc700cd16a65258066846f08dc0334591953e019a2c7c9f300cd13d627a80668b1b2894033458b9466019a2c4c8eb00cd161e4ef80668aeb262c03344f9925a019a119c23300cd08be1178066879f0f3c03344cf8c4a019a25dc62d00cd122e314806688b318740334235846a019a20ac58700cd0fd62d8806687d716b403343d98b66019a1eac5ab00cd0f4e2d78066870b15c43c143058ae218ba11cc571047109be2c8806682db163403340f78b16019a065c58f00cd02462c48066811f15c445440878c46019a023c57107a901162b885bc808715c41e94041916e019a009c5a900cd00461788a508013010407b87870012335c3cb4009808a011c00980090022010c3c6808d0ef1010e009800900221de407b82f706160c240128087008201143c380130012004402186711b821e4456180ff1c8a2be4107820b17ba0d7454e8afd1a9d021e009800900221dc407b80870122023c48387870ce21ecc3c8409f85c60e52021c4b301d605b2020c013001200443bc80cb0f0200240088013008a03dc17b830b00821dc41a681e301aa0244047808709d205fc0c28155008601f4204826f1689010e07b8013008a0bdc18580d5001200443c080410ee2032c1a681e309d205fc0aa808f013e099c5a2404181aa024404780870082010c06d89070eee12cc48a40cb8026002400880cb0ef10c060c5837e8197004c0048011101e032c02285210f0e2324721830482db0104021893c819703dc17b80450082004c0048043002232143bb830b0966035409d81a903d226743bd40458026004400480450ef1027e0b6818502fe01e40aa8414808b0c0407b82f7013e004c00480110626023c020830b01aa01143b881db0662211a022c0f705ee0c2c1848025040e0c04065809f09561e3425a87850026002400887c1008a136c6028be10d1e1a2c33183850eae0f640fa820b084e1e4419882e313161e4a1ecc0f705ee0c241858025180a2f8426d868f070a1a2c33b878710750e163c38db68603004c00480110f8203dc065809f09561e343bd88af05ee12d43c281210f0e0c2c184816b040e00941ae83010706269c0e286d90d8e1b9438380e1000a02f46b9831d078e08aa180c0f7008a01043c382c10e2a09341678459013a164c3ca83e10b62133a0b6c4e509da105204fc0f705ee004c00480110ef225dc0b680131b82027c3c680cb09521e1460f800900221f041848301070a011c0218d5c870b1e1c34288ab060b19c43c843019c8a01140208787002600240088e6b0d121a3c1808df70cee13643ca875713462f743c882e719550c060238043137905b60098dc102da048c1c241ef9cd623e20b6c0131b8203dc0b68127118d05b6009800900221f046e080f706360c7415781b1038204ac06e80d715462a7204fc0130012004407b87c11b82032c24484bd02da12ec07f81ef092a027c09681c109fe03dc07f8301060a) (ReplayFast.packedGroup 6 0x228464b443b85ca0b5c04b41ed92e2298c3be41e597b223ea063c979018e206c21d87cd10d20be433d8689061617a42ed80df01b223246028748818f031c418843b0f661e5419581e5170a343c0f647af939624e404b41e5818e20c43f4834b06560b8c1c8877f145210ec3e6808b03ca02a43d780db10062264356832506860c140688ae090071fa4063883105c6258c2ea8b7d053d1e563d980c710621e5445e87e9018e20c43e0c34b12991e5621d87950f991ece21d87cd018e20c43f4834b05c628ec1c787af065625023cac9410f5d10ee06388310876206c3ca87e919360d4445488ed02a605c46e287c08f2b1fa464d883106a20b8c43f8da50f2a1f0410c80731b520a541338e048f2b054c4a246d585fe0c6419c822304aa0afa21dc87f0daa058c434844a83e3086c14b82b9049609242dc806482a30d4442840c78fd205443d781f1087621fc06380eb069e1e5410c805700e62a5c6a68d1b05ca025a3cac7b30fd1031e1bc81510f5e031c21d889703e21fa443487cd0d7238ec401832f064a2a6c19189cb1afe08d40878d0f0d461f0453287949127177c5ee8bfe887725bc21d4857869e29ca3d9cc9b069e29cc3e0464f865e35fa21dc1510f5e224c21d832f10062924327416b85ee270c185816b0635193e0a887af112610ec197880305ee1fa417381f110d2215c18580d50f661f3464d834f14e61f0402b8073194609346a68d1b0c9e025c474884a90af05443d7889308760cbc401822310ad22264e1820b004a1ecc4be485785ee21a44e1830b004a082c18e87b3017a25f221dc1510f5e1fa4173843b13be215c48588030646266c48c822313722222485c43b02a21ebc0f887e910d20bdc3d987cd19360d3c48580f5063a088c539824900ae1f02485c7e9069e326c53987c1157e01cc68d443b82a21ebc3f48207042a08643e08d7f1386200a0f8c81b0cf605443d7886903e20cbc4018dd91cbd07c6485889703e21fa4172815113aa1eba0f8c1510f5e242c0f8843b049201744f4443b912e05443d7881b0cf62dd434584d10d1210943f48869044610ec11889e90132022417c88d11caa062406a83571a5e2c7c3e684bf11d201b47308ad093d3275444b443b9036200c6ec843a93ab206c4348e551a1e3762485c81b0cf605443d786890baa07c43f4886905ce242c0b189df0896224c49a85b700ae295c12589d50ce20efa4eac40900f227524efc5bb184d242e40d887f0ce2224c17c890a93ab264414c490b90361f34602867b0d161a242128869182a268c3e6830b061203645ee41f19216206a0a8c3790fd221a4090887f13aa058c4b7889302a208640f8415193aa1fa44b7889302c621a40a8834f13d105461bc812110fe27543f489df112e0b9c4b7889302c621a45ea815103e307c44f4c44b103507c63f48c9b162e1f020a8c7e900e603bc65182950b9e38146718da9030630b40a881f093bf25bc449886913be0f5c4f2c5a10bbe0dac34482110416198c2b38e45106a10845fd49df92de224c434885706d639145ba897f0416198c33c8c590b450a7613385f50539275656487cd01b621a409487e904e627f41c1837f180a1374153819715d2372a4e8c0db0616199c5218688939b08bc3e849c5893e1a9c0218086937b168434486630ace15a43298849005227aa403c22f100d26a617f8e32933b07945df497589ba0972456c05d04a51bc6281859f176a258c2f689a30e5a36bc37886d30a0a0f1c456810500020e9c69648ad878e2d4c24b86150cda2934187895e8fd322b44ba88030fd226744de810b135230044498787138a1e0a4e4c67b12fd271603183d0937b267445689750cfe200a4d4c1130cfd26763f4896f112617ac65f497992de224a2cec59d078e3142456c9790fd222b46008892916f0cac3bf48ad8f5e25d440187e910d216dc6fa871f115a226433a8a0112c62ed42f689a3180a130426287cd13de328417a881b1b9a20c41b9832b05e20a0445b8049123522b63d788ad106219c46f848ad8b6e1ebc4ba880306560bc43568a930722279c5c288ad18de315404b88a913f231b41a983490f82034419248ad86561ab41788a93170a0534103831101b622b43e6498b85661862217c42f08560fea4bac96f0fd20bdc4ba497990fe1fa444b893d0da925de19889e492eb236c449401380261e5a4b7c67110fd0a1616c88a1050a053c4774961879e39024abc0870d41253e1fa816c929312a427c49439bbe025a4a0c0db1bc918461b7861113d229ea49ec5e31c6d015602a809692770d640d5837e865b0cb45494931866224be52c8286925b0e3c490c343029e0a1a48cc23517cd245655f8301821e025a0b5c30102d5244e07f8952921301344e647958ae21e546ea48f9993623e400d80e71989220e1c9839103a622820b7c16f1105241e143838e910717544b188a48a6f025c49c838e82df20dc4108883110a05bc35783410a6e0d0a004c0091a7124160048c3c820f002408348fb8012349247cc00912f123be0048e588937002424d48ed801228da475c00919c123a60048d1491cb00246ce48b9801222e2471c009183523860048a2e91a700245f1414d8012053239cc0090e7123060048d80917b002468f477380121dca45dc009196d001e0048006916f002461848b3801229a2457c0091911))) (q (q (ReplayFast.packedGroup 6 0x14443558b1483970e0c0c685e70c7e28bc1598a0680970f1c22b8b63092e1264025847b09fe1b0c363409b8136072a1f3c3e710d129161f38e028fd30f9c3f447b387ce1eca0b5c3e702d522261f3888888970f9c22549e587ce27924e8c3e713a125de1f389768de30f9c3784a4387ce36ca520c3e7148515e61f38578946f0f9c71d461b87ce186a0fdc3e703f5211e1f3884694670f9c726481f87ce207a326c3e70c9928c61f38ad6945f0f9c6fd487187ce21c2516c3e7197928961f38d8494330f9c71045d787ce175a50bc3e71c79283e1f38acc84eb0f9c13a4a0787ce34ba501c3e71c391f8e1f387e293f30f9c6d748c587ce23124f9c3e71b6127ae1f38dbc8c6f0f9c31b49e987ce2de24eac3e7167d271e1f38afc93830f9c669414b87ce052a13cc3e704f11ea61f387a8917f0f9c45f428d87ce0a3234ec3e70d39268e1f38c9093070f9c6b0455587ce15524c0c3e7176d1dae1f3876a838f0f9c0e3440b87ce102a485c3e71a8507261f381c885a30f9c16848f787ce320243cc3e718b921d61f38c5890db0f9c601486587ce2e5a430c3e7170d213e1f38b928e2b0f9c38a484987ce26020e5c3e7039520ee1f38ace90530f9c47b476387ce1d8a39dc3e70e7510061f384008d7b0f9c35e46c587ce1b123a1c3e70e851cfe1f3873e8d970f9c36546dd87ce1b7236cc3e70db102161f380848daf0f9c36b481387ce268a363c3e70d8d1fee1f3883a8fc30f9c5d647c587ce21223d3c3e7138d1c9e1f389c08b530f9c4c1456b88ca154224ec2350f01110e60c87c8858b183c16286428883075c04b443f88d607ac06340b38166151a21ec511093d0f9e430867110da0f9c3f0887487cf15ac48585a9109e0f4c1d8843f0882110c21e8c5715ce14a443c81a909b6021c2c38797139a1fb424e87c50b7a0f9c11187270ff60c7443280e701fe09043d3456b93e615ac3d38813160610fa2b5c67110da1f8443a890b0ad621e421f8dcf0c1620a2409c43f09a2136c61087c4887f10fc2b588790d5627a23f0c443087a204a21fc67110da10fc2d4890b13aa213c43a84690fc2162c4f547e185ce1f844518515125621e24fac469096214341e785b311d60fc241ac1e9027910fe48589e9087e1c644f984690a8e138441a84590d4e27aa4f9c5a9109d1c6623284e70a8d10fe4f48441087e129c25984b110ca1e9c42783d113e621b438c84990ad603fc43c87930ff51c662d2871893e727cc2cf871893e716ac4f5c56b10f127a643a89d5888610f4338886d1027177c40949bd8a222c5238cc441087e1c624cec4690cc108be117871c92f30fe41fb8429001d25de2ef89bc855b1a0415648e18112238244cc5bb113125be198899c92c312bc4b049418d5a28b224dc08b09351ae62db8a468d6712d466845218a421aca35bc5210d6d12e629084b889e7148427944bd8a4212f22a7c5210d7111ce290847288ef148423b44718a4211c228fc5210a3d1476290851c818f153c06345498a92031a2a6c54d018d152e2a580c68a8f151c06345518aa2031a0f3c1e7018d07ae0f580c683a3074406341d583aa031a0ebc1d7018d143628680c689c7138c06344e189c2031a0f4c1e9018d129e25380c68a8b151406344ad895a031a25bc4b7018d14fe29f80c68a87150c063446f88de031a29dc53b018d15062a080c688d711ac063446988d2031a299c533018d144e28980c68a7b14f406345398a72031a28ac515018d143e28780c68a231444063446588ca031a273c4e7018d13ae27580c688c3118406346ab8d56031a274c4e9018d07760ee80c683c3078406345358a6a031a358c6b1018d12ce25980c68d5f1abc06341e383c6031a258c4b1018d1f763ee8bd9115120d600c8017001e1c9a409c5a10c791c761e780ca8b5316a42d38b0110c219c42ef886c8b5316a406383d7121621d41fa856b10f21c7440945a98ad616a42d288348b5316a41cf843f087a0f722d4c8611282110c21e85a50b5221d42ef863c8b5321e42d4849d9216021c220843f0cda0bdc24987fb10ca08d43c986a9093a0ca22d4cae70352110421e852912160fd443c886107ae05a43e285a91052373c3d3896f10270f442c345a992160fd417887dd0b522a14409496f888210f4255852909a2136c24380eb0f89251607f84988e33124c334871882d305a418549418ce221b2485c90b0aa620d641a886c9273231c18480250425242e41a886d0b2e1c6244cc2f112ed20d633888608e3310fc221857c8b0b2b9c5c784d9172912460e18ae70706233c248868f0d1614c45c788350cf2107431d8df50ec512460e18ae7197a03747228383119e0a9c26c84d3112e380c3628401118a271c6fa8b8b0eaa1c643b681f505a6186403f809d0d26161409684910a15225e43784d309b2070c5738383119e32f47018d8915d2037436880510501220e61a88848cab21d432a487f8a6214ac0528a9490d3305470f485182aa3232418c44f09b214c240dc2e717aa328c2f984748f230da43c8480383860e0c46782a716ca2b9c6e681c307060b245738cbd01ba33e45c347e99402134c26c8b650f511f36246866e8f6732bc3b147958ce21f3a3bec6990d2e0dbc52645918696220a16ac2550b21020e096896b010601fc140837f05a90b661a582d905291d261a581cf1152) (ReplayFast.packedGroup 6 0x287c07f83df13a612641e38223078a09ba247c79f0f32389c6c943df89fa03fc1c08499062b13f418a836f06e22b0424785730af60f7a36bca1f06de0dc41b084fd14ba14ac47785290b82071c22780ff1b4220a222fc4fd0dae1b2c5b888290e821ccc309845f079614bc71280ff038d2ac60bf8033030123be477852a920b170430b45778b26185c2e0856907d60fd444e43158cda0c5424a43df87be0c72247c4fd0cd215dc24943df891e0f7a2bbc6630aee2c82480c063096a050a477c0a30a5123b635881e9072d1d261b0816a89970cac17886b10721026e094809b025510de3628ab085b31b143aa428b873e221c25984e9173d0a165ff85db06122f7c5ac8a44805f1ac4480402d993600b4204841304ce31843ad807304320b62016c34b005e0a1414589051b4e326c03c818102a6053c3ad8039086e00b414f8261085a02e404b428b805e326c64188ed02e2054c5d98748805f00bc21a84cb08e900be1a5802f05c62b22017c02f06960d1414588ee805f055423a8c9b02a600bc3ad4ac999360a7c0398a730eb52b1623481dd096e154255fc9cb012d2aee2588a510aa12a5634486670cc619dc33c830b0ace1a3c06c842110ea2fea444cc010fe22224527c86d148317a42ed85df180a2f843d9488997fe082c520885f12ee22244524a418b4a1a2433386630cee19e4185856701b221d2444c2730fe222243db80db110e0c2c7068667113e290434448898fe20b9c2dd812100c62224405832f04a624d4103886d113d22263f888c7110e03647068889113d23be4778a4f08ea13b44434a4f89ca221a49dc6770d12170e2e185c1066d24ce345867710fd22ce1e38d7312f921ae4e588b28fc313a43ea42b5856a08e23c1c5bb08d20fea3b2c3f5046a16c208ac10b01c6358c08a80968e7300a401383108e43177c34685a289df08346e14127902e049c22084ef110e1c843d5873906aa24643ff473986fa2324160820702d61ffc11a832f1acd1c8639087ff06aa19fa390c441110a2b944648e45040e19fc64283570e421ce444083eb0f0e2dd446189290baa179444b856f0e7612fc488883f07560f4239ccbdd138e21ac363467f8cf60be419c837d06fe23244688e45054607dc4e380250d8513be442881705f20d6c45384ef11a117be33f810b0f0511261d987788883110444381fb83f61fb43ff44418cf618cc1ad81fb0ffe1a6430385ef093a11043f243378b3e2d3a093c3370eca205c17c81271102154c18588c9149e009410587390fc2112444347e1824e2204348844b182a124239cc81705f225f40618e32824f1f8409389330c9a1f942fc899d0e72102c4434933824e1f843d580630b6e1f2449d83550ffe2a141978933043a1de469e8e60927723243d580630b6e081c1268a85044629ec3ff41278fc216dc429859f1192081c09387ab150a1ffc43dc35502d5049e17c830b10a616dc319864d0fca2a542fc86b9151219641cf844d08520f8c41f81270c3e232c44347e185820b9c17987e510f61ffc687864d0f550cde3b288171276234455d837d06fe02840b288d101b23064464802505f205ac3ff87e105460cda55dc8d101b23064464802512760d541ab87ff0fc22a8604c8d0e8fc3081c0a586d911021afc10485b70fca0b9c5424765902e0be4442830b1192009433d898d1252230c4bf8189084a1f8c1ab8aa1059e1f8436b84c30dfa1d92550c817110a0be44618929084a1f8c1aa87ff06ae2a84268867b03122dd44c6830b11920094562888707062aec57981bf0e7621842618d0c957706a43e487e501aa1eac1978e610d4a1d342198c250ef1072e0e5837c9573078404b44ad89d620fa21fc4ad087d11064958880887f11a4288843f128211040634ab78b762552508c5bb05e22842559c35916812a9628a86a4954324ec503835714050a6e04387768403080414d4a9f9186205a44ac8950cb9075e0eb81eb012d2a5625f8379153e0d6c54a4a9f910a221c39c850f0d491ce63f281c306fe232446183550e712a762868546952b19d441689630d16109433a837f06fa028434c8ae30b820aa44144a938b761962547c46907f12a361a681e3072909d617f835510f60dfc050827494f30f1c4dc822316aa09224cec5bb1339244628886a48e731ffc34882e704e61754103863314f21ce440b82f90cf62a143d581c31812233c345830b07060d5c1ac84d309b2035c45f87b30d26027409685c50b861bd4337848d891a244239cc2e70e721f2420687ab150b0cbc456c8ad1a1d29e62ea82070b6e0fd4440820b0422176c2f48491148a381c46b86c3102e0c2c06c87390f9129d6030824c94e310ec35481a7050529a65ee856105fa19bc061830a8f23081c33a860d0c0e18cc50089630baa17942f3863502e61f941f5858d093a03dc3ff822305ee1e4418c837111e6205c416834b14d20b8c5b8829f0132041c41e4a6b9a7a1d7a534cd530696134425f84d7107e1f24142899294cf02b404b475f993605fc0c281531a7d17be3398a010abe19d41398a6712c610942e08a650bde135c3af87c90d360d6c1b18365102e1b5c04c860094cf19d4260868914cb10942e0876294c719d45404a55899a147a528c4e709c211d24fac3cf179e0f4c4fa4a4b874a291e39688128e571cac0284a2f8d56225428a86a690d3)) (q (ReplayFast.packedGroup 6 0x103e08580e507130cbc4ee88bd027100ee07280ed0ee90026698891900120e2411888bd09aa011c1f7822d0076103a26ac32f02263484435440f865e0c944cf810b0b0500ee004838904620fbc11684d5132e042c01d8747026303b4429403b80120e2411883ef117a103c4cb8131065e043c14382530b26025c08589190912011c11682231182277c01d86af0aee014c075857b0eba36343b845778ef203a42bb403b8912011c3ad80ed0075135648c8009071208c445e8223065e1d0407a86fa881f2464004838904620fbc111832f0b3a22b407a810f02620a1c1298593081e10461e38c4a881f0e2411888ad021e025c00483ef0216167411682231232103c07684d4881f1224023839b0822103c2028747104a2bdc4608a910eb91356004838904620fbc4568131065e043c14382530b26025c08589190b3a12240238691045a088c42987791182277c01dc03b09a922b60048389046222f419786fa89ab0fcc26a846a8b3b00241c48231117a0cbc2ce86fb9aca05022cec009071208c41f7822d0216044c2c1c77501da21f21f7c8bd065e25bc180813c87130cbc4988d66865b19c4022400980120bbc6874009865a0024541432d80120cbc1c4832d00c612d425b8cc107de277c2dc8249045a343c1928a13021615dc03487788aef22144408d8d0f91135644384d5111e2a4444544d589fa1354442432d865e266c1c489190012160c37d810b021e04dc1248253044608c41168577008a025c196865114261674034806b115a2904567c85910be24ac3ef4a419372360c44f48ad9af222422cec7750e8e360c3ad458387120cbc456832f064a16dc197899b0712246409b8249044619c44298885097221f4357859d0b06221a3a0c3c7084e19a424b45838b062a022bbc8ed096e0112047caf10b51015644287411596227402a8c010cce19ec3f783090616208410380d5011e1f4c26d83a594821a3a02ac741159622744e8885d110a300443c868b0d121fbc02a872d09b220241d28acf0ac615dc5c587b4959f29a45ef43a58e720e924e8c68b0b4a136434485db050a29a4432443d894e10f23a0c8850ce222144e887d309d21d043da889d18021fbc22588211c8a393c60a8c9b159e17542f48813097e2b440778da295a30d3c6628c5f03a235aa567c6890cce180418581e101aa33124e8c7410f6a2744566c89d159719c44424741910a19c43a04ac9862229ae5da820d1189287e12081d583ce075404b47418e82221444e8cf318021fbc07887d3089613a40ee80eb198a20823a0c88509661d0427481dd01d62bbc44e8485065e202458980548e831d044048a1f110a28fc600889c947f018c4cc8d290bdf011c2f74a1f8e8220243e988850fde15dc2b980f190da084410580f08aef164c2bb8063065e16bc6078219042a006a29fc67105ee14fa3a0c05505ee221436bc6710a7f236c44e442f83ce025a08fc46b012d042616482c30d8d015644286710fde0bdc44e805510f62084463830901aa081c1058211110a023c3e980f194822a52047cc9b069e29cc00d80731c2a30b457b8267052a0d140a7843a80ab33cc3a0888f00aa023c410835501e22b0c3da40f19192081c46880d506aa164c17b806301e228fc12640f185822654704813a811f01543a0888f19e6023c2c9889d0fde0bdc189862501e21ed4031811f0fa6231c184888501aa03641038bdd085e006c084843b049a088c11980970132274c53d810306ba1b1a217c5930d660ec4217803f07f601ac23b84e10a7e2bdc36b826715520d2208fc7b500c60c4c1a788571136086407480731a9a346c08f88e9027503c63f788851b761f4c1a782f7118e0c2406a8207179229cc00d40558e82223c679808f0b261fbc44284b509621ed407f8ac306aa20844e980f10c4a088c02a87d2943b0a9445f4055869e32345398341029e006c130843b00a91d066798741095222123a0c593011e33cc27c80f50e3a1ba611189d28daf04ec2bd85770c4915ee0728d988aef19c404745738ce2227225ec6c312150dbe25884690aa1041e17b8107061109de3588ca8820f09dc3cc80ff13a607d4422837106de041c59c809b01ba218410387c904461efc17b8573025a012402687c30ce21f3c46d87b905c609342dd84bc8ae7041c13b879901fe2ce43e487bf05ee254c3de81a90ce21f3c46d87b90696027c35884bd97621f4a242c4b7143909de08382770e921efa13bc33103d209dc24287b905c60d2c1c7448596261f3c22fc6710f9109de17b87bd06d2232446888c312b609dc242414986c22c6a083c4fd05ee041c0908c57182e287c1b0837106de117c26c84d306120c2c4b180250b821cfc37480e10186052222fc8ef038e14aa1efc33119590e060838a1f06d20d8427e8c57182e20b43e48817069a076c4e18791066232b44424315993629aa083ca1f06de0dc427e8c57182e181c08387ab01fe0e041ef89d3092a126404286d7044619a423c83c50af61c243b684d902da08ac5b881f50aed041e60b84fd18ae0bdc50f836906c2122450a85730f421e7c3cc834d062a0f5c36b84bd09a2121c338810716d2077c0c24315982e15cc3cc8a1f06d21e7c1b087a109fa315c17b83150132041e33881070f62236c3cd431586de0dc41b084fd062a071c4f88a8b08bd15ce27e8c570c0e) (ReplayFast.packedGroup 6 0xf1c19b8d7306590e2633887ea8643140c39d422f87b208ba156c6ab122109ee35585ac849f0f1c59884970f121d0c07e8ba8848700243cd423d896620d2064c0c901fe11f20f5c6af03d50886195886a83e71ac40f5c1d7072d079e23688e082cb0e3c1c8852103ad04de2dc8b728263129c251411d894e127a00ac32b06420e5c08e81eb0342002c00a822104920534032410f872e0e440f18352806f16ec01b40d3896a0ec45bf8052815b0b9c4ef406980661d04054403d840e15b201dc70b0e7d00de03184b7151d00d6412803d11a500ce4cc8447065e0c8c019864f0736007411a8035006e034c01d888a806f343c04480330c9e2394069888b046a154c01a839f065e053444785950bc6159a01ac32f1afe1f9c019832f1aca23941cd80350492296421d403581a6222c3f38d65006a223c11a85950aa600cc1cf803680830d041a188fd026100de2ef8566806b00cc01b80d3111602b4004882f065e0b9c02089df049200e42a982230afe181c08782e7065e094c0ff88e9026a02e432886a2806704dc01a888f07ea16ec0198be68077083c1274033815a00244178231045a090c11e887d0076193c01987750f9600fc0348134806b034c0f381650069079e00481650fce20bc069888b026e164c11a864b0c0e2d320b2c9190c6604dc069804500c60cbc68780891a160594327877500d637a20b2c03b10f904de19781651a1e022402e81e71a16313c09b41e783e6343c06987e704f6343c044888b0fce079c44788a300ba0cbc48b41e780ba2154004882f065e079a13dc05d01122154069888b001220bc197801d03ce223c4518253040e093e069888b015a0024417812100662d2c4d6830883cf32c455581e7028612cc43e41f387a216220b2cd0f02ca223c03180d311160cbc0f9823504a20b9449e87e683e7018c02383f7096a21f20b2c32f1a1e0c8c412813f808e08d209bc64f0ee904d61978914821f00cc3e540d3815a0024417832f0c9e343c48c874d008e1dd406987cb006602de61f80b71891034e327832f0e9a1dd469b8d0f1a0e0eec43e40ad815a222c338887c815b034c05687cb001220bc44881210abe19cc09a8819021e30043f3413585f20d6c340840b0d360ab44e0410f81d6265c4a3834f1936043c3ba843b00e6326410c8ca3052a30b451e40d3815a1f2c004882f1122157c33980eb065e12cc2058819132e251c09a813718021f9c1a78c9b0eea01cc10c8da904f600fa056c89110fa02b460b84b2815b0024417832f0efe22440b2881910fa0cbc0f9810b01ca2a6409f80ad01a507ce448887d065e0e2408781f30eea00ec02b814309362afa0f9c165103200241978a9b0fce07cc1c1837f058230dc16482c306ca01540a5888b0b6e279a0f9c1f30352093c06a830b0622199c17e820d188212f2127c32f02860fcc02e809682cb232c127816511a10fce19789ca87130cbc48e87750076357a019c32f1336193c0548039065e0e2401983f306490e263278d6500720cbc18580d510fa0c241038389134e06f420782c10cc60924111857f0c0e10ae35484f711b90e266b2832f09662fc41c4440f8c9e0c2c06a887d0612081c1978325021e27641c440339aca0cbc333866b11ae343c191874d04461dd42bf832f0c0e1aa43518033037a242c355860f00a900ce1c182c113b2079c29a8539028600cc42543899aca12cc1c4805500120cbc0a181a903ce0e0c04b81ff186d0e2619788a307121dd402b8249028608c421743f3862603d41f7832f003a1d343ba43ef878e125c336847b0616037c6258b53092e0ac45de866d15450cfe3388886865b0ac45de42d78ce2227a11dc4271372156c35d40d38476034a127c68106b62bb211dc1571ab502a632780a910a507fe16b8d4a826315c435440a99aca04c442e80390152081c0ff8747042e085442c8c2b0fbd07fe00e821d0432216411d87de81530024413813100720cbc0ff822d0e8e343c42e80ed049e0eec01f8d0700d602a43e187df02860b2c4d384b2849f21740228859189e0cfc3ef41ff82620cbc196824e826307fc09887470713398c1798d0e826307fc319813111e216dc01c832f003a015c33980ed04761f7c1738249046203c43e1807311d200fc24081428477083c5a588db1b7e25b40608d7683ff15dc098c32f1a1201741798253126e1d1c10e821910b230043ef411380ae313201cc009065e164c2cd859f0b2e21744138859088e00e4327874716be0b04451810f0262265409c403980ae111c3a3810b139d00266b28008806b10ac44540098af607fc11d80090c9e1de2004c57b0476246c45e800912320cbc10e803d007200d41c483ef021e044c1438097008e212c4c28541097220941f9423b83fe246c45e800912320cbc4cc84770476087401c803504320e2426a80f5021e0a1c04b82511096088c207844508e2101c204851d060a1aa2207c40f1122222c49587e6881f1d0456741ff80120cbc0ff892f126d08ee004840f047624c2207c477065e0944111840f123226643ba8747065e2bd43a0447792322664023840f123622f419784b512e62fd444d8287126d10ae62987e687e7011c01e803904321bec25a86b309aa25bc1f9842b08ed1bee442888118a61f922cec8c91045160e1978d828af700242bbc23d17cd13560f484b30285))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305433d86790fb20b843dc897d0fba02f43ed884506ba030a170c02518f603643fd406780d21f5c0e987e70ce21fac17b85a5061209ac3f8820b118e009406a83d707a204842598487073e1aac09180670f720f1c06c8cb51a5909ae10585a50cea258c60a8561142d074e33884ab0fd6074c3f785e3090e0e7c2d1866312fd074e3f585a509560f5c0e985e3090e0e7c5b483c1006209ac295860f05c2076c45e87b917b2305c3f842e18662050a135c3d709561fac2d281d30bc6121c1cf80690fae1354226846f07ba0f14251849f01ea044428885390a1a274c04b87f10c1e2ad411182e10c420afc318826b0fb1074e25581d30bc6121a0e9c417080e0f5c3f585a5095612241cf8b69086210a42f184d50a56147c3f7860f03a6128424f81110086191c32e84150cc1147e2d287210bbe168c22b84d31632154c1ee88130e620f320e9c60f0ca21fc428f8c1703a6069c0be87b88ca3146c5ec896f012d183e03487d705ee1f6c078830b0e921ee409187f08a5701a43eb84ab0fd616942f182f70ca2183c27b86fb0d5a2f7c60a89d102621f6c331866502d60abc29546fb8fde153c39085df0cfa136c46181a90f721f64359c34d0309183e1eb849f078a010c1ee84570c1e1fba328c7f10cea2742307c0870d51135630784d50a92077407887b889ab01a43eb84f70a221fc433a8b250fb61ac426a460f80d21f5c2a3855109ee14440f487f1164e1f6a2f1c069142a1f5a2c5c4e11569156628886ab162a021c38c8d1d1569030e3e8820b00d21f5c06187e7078e125c23d88c70b161622061c55307ae010c10585a500d21f5c17b85e30d5a1aac46389d10fb6162c06a8559018619dc3cd84ab093e13dc295839f0aca237c24345e387ae01a43eb82f70d46187c352851706162ad4276812282631f942f180690fae0f5c4e980f50b0e010c4dc81310fcd161e355808707ea1a9c2c3851107a1178e03487d705ee0c2c3f28025060619c43f58bf7041627445ee86790ff60f9a2c5c0690fae0bdc185802502c615644be41238b5a1f7c03487d705ee0c242c4802501aa058c3f280430b3e162c3f385950246089c2ac879b12fa12ac0618671090e128c24f87eb17ee0e7c08884f711462e243ed85530a5719bc33c85670bd21a1439f89810a551566012806901ae097c35d87db13a21f7428c41238b3e0bdc18480250606274c4be86c3024620c42b68a450d1215642e0857e8b2b082c1c4458b804a01a43eb8d03078e35cc4be81f5047516260b187e50d5609ec29a87df004a162c0fa81f91222162229ac6ab09d201a429a8ac50fb6097c3cd458b80d21f5c48887e71a0622ca2c4c4270fcd15ee27888c88adb19dc33c881286070c0c66345198cf61f6224dc63f093618f227ec0a1160913564bf87ee810724b41a088a905720c8a034c4d50fde020c3f880690fca0de433a8519121e13f43ef8069065615b42bbc9cb03e515b64e8838889fb01a41bc890f0fde0cac3bf80090f3617542dd854118121ee427e87e714ee310c3a687d90eae232461f805b1c621faa2a0c6b1133913f62ea8675164213f430385c10c2a196c22685290a5e109426981c115c62bfa29ac6b103c613a41b745198106258c3f844d581061fc403483f70fd616842ef88b70cea01a41bc8a630c1a2b6c0cd84b98c7e18f4153849b814a0b42222ce450e21108e2ef838884870f1c3f3408381061f94034824308461f640048c430f3630243dc44238fca020c3f7867b12fe0e22121c7ef071201a435786a30c0e16842ef88c30c7e1f641608a8d0f7221b43e28be117b9020e3f2808300d21ab433885ad17b21a8c3f586070c3e154c55a84230f7211146048242888b1ab42d6891103ae139c2224423882e1ab42d685530c661f7421187d8888b0dbc3f383370fbd108e33d82f906161a242ed866f0186232449484c30f65020e3f280690d5a1a942d68bd90d46145c28c89430c0e1f9c32380830ce21fac2a9833712e21f7a041c6711bf901a6034879b07ee1fac21187df0b4a3054722808312fe0dac2ef86630cf2082c43a856681070c4c3ed80690f360fdc3f584230fbe020c3f88e451c9e1da460a85a50fde11c423e8329088a12043c980871a460f42240c5530afe2fac157837c88fb088c4ae823488e310bc30c40839c8a393c3b4874b0e2e30542d280f10cea2ec44b18a01146617a426f84c109861a5c65089ef0c2e271c41d85530f120e0c60f809d0cde0bec041442387ae0fdc3f580690f361f6c18989e50fde16ec7228e4f084608d4222847106fa2bcc1b1847784f61fc2238c2c1054e233c58d84690fe211b6355858a888b1c5c034879b0fb6271c1c182d3013a335419444239c8a393c3b48c1507ae27942cb855307e6084410586bf0e0a108c2bf8607085e271c30c838312c628cc16085d508d2196a217c2b305520df2211c229055e379a205c57d08161602207c6bf0afa1604382840b856208a21fbc6710fc9034e7228bbd05f62a8a034cbe7045a088c019848901a61fac48c8047065e35fc68783250eae03d405b806881a7034c48c43f386122f7c4c482fb05fa1ce421140d38066122402383f30fbe018c1978d7f1a1e1d343ab80d30fc90fce01985a506260fcc33582fb05fa166448c832d93720cb419b43f380660c4c1858309004a082c48c85531372) (ReplayFast.packedGroup 6 0x1a0c37a833903261b02091c45b0c89047e27481e301de05fc649814f193e025a015c02b0fc9031e0d88371018d030e2668069834e1472033c1d70a96154428a811e80bf18cc4878a928057019c03487d705ee0c2410380c30fde00ac34785d50bbe04dc3f5402b80d21f5c06187ef16ea0bdc1858309004a019c1eb805f0fb619c43f5897f12ee029c10586790f721084462802b01ae1e6a061c6710c6601a43eb82f70612081c185806703221fc402f87db0fd62fdc48785bb19821e6c06d80d70f722f743ee85350a322192033c1910fe2048c03387ef00be182c3ed406780ce1344211868e80cf1f7c06180690fae1f7c46380670f36035c5ba82f706122e7433887eb041621d405341238fbe06443f880690fae0bdc02f87db0612231c0918b7503fa1abc09280670f36035c12f41258fbe048c02f87db03221fc40fe86af08ae01a43eb859f16ea1344092868b0d1e2694294802b0cc619e42f2818f0f7222c43a181bb0db107f603487d70fbe167c0918b7505ee0c24463802503221fc415684d10d161a3c33c85df0bca1cfc40986d30e5a0e9c092812103fa24441218d2c824b048c03487d70fbe134434785df05ee0c2446380250bca2dd4345867910261cb41d3879b01b6049427487b8855b01a43eb87df02462dd446382f70612019c3cd80d70186097e09286710fd6274411dc20b0cf221d2092c59f118e035c17b8309004a029c4df8125161e0c72091c0690fae1f7c46381910fe2017c3ed87ef0d5a08ec033812319b61e6a11dc05f0fb606443f887ef0d5a01a43eb82f70fbe0c2446380250476162427384e10f722ad406c85bf137a187c3f3805f0fb61ab42cf85950d4227b427b86fd0f12084c3348a248477134402f87db03221fc43f786ad00d21f5c17b87df0b3e0c24463802512521a2c34787d90cee19e43ee87b901b603643cd87b30476105c3f384f30956145c4e2423b840e017c3ed823b078e07d44f8890f06621aec462844f14f107f622b8aaf0a5106461c480690fae05e617b81618cea258c2ed85e906122804534856118f2204a053c5df0b422f1202fc0690fae0fdc5fb805f0322029c26c84d3109d029e0c8805f07ee2fdc05381630fd605843f7897f0bbe168433c864508361cea0b0c19109a201a43eb805f070606a40b083610fe21f941fb87eb06f21aac0bc836f0b2e183a0c8c0690fae017c1c183f717ee05841b087f106ba1f9405387eb0d161a3c33c85e90bbe1d0c42787ef13aa1aac274879b158a019c3ef405f82c21f94053837b03fa029402f84d10a6213a202fc7e500d21f5c0b083610fe207f412f879b059e1fbc1bd82c107ee2fdc3f580670fbe16ec0c880630b0a231c4e18bdd00be09be46a830283fb01a43eb83f717ee05841ae835f0fd607f44bf85df0b42198c33c868f0ace108457f41fd80d21f5c0b0835d06be22fa0b0c06902d61f5a053c3f700d21f5c3dc8c0517ee029c3f883610cea23cc5008b1b06fe310426e80a1035620a2053c0690fae1f940b087b9146e1fbc0fe87df014e2bac25385590a22010c24f40a7946e0d7c1ae82ad09b6029c4d341fd8f720fdc03487d717ee30143f28161146e1fbc1eb81fd09b606f4298868f070610740528a0e83fb12a423486ab0a2221a438c858b0a8d05860b087e4832311a4355895503aa0dba0bcc0690fae0d8423b41618f7205843ef80690fae0fdc3f58a370fde05e426d819106c21fc435585ad033b165c078419180d21f5c51b87ef09b611a425884d106fe06a41b785490d5613dc4f787f082f31f9c0b087df00d21f5c1fb87eb146e05e40c8837d06fe02840d588bf054a29ea0c8c0690fae28dc3f783610fe21aac2d6825f008e00dc3cd4179837a31ec57583830bd20d74499416187ee1fac2d280f0829717242e341119162089c1ae88b4821b0d7c18d40fb85ee274c53d81970db21b1c38786bf17ba07f2063c0fb032214040ce40ab8c6e350468b835f0295029e63188be80fb11a4063400b8016058202fc06914921f5a015c33100be1344015405f8156076c075826f027a04340a18067090e029c3ef83b107520fa402f8bcf00fa1acc219402b8156076c075826f027a04440a1802b02f2241a055c1db01d609bc09e814300d22aa405384d10055029e0758067090e05f43ef83b10752029a015c9290fb20d340bf817b071e13b4055802a84df076c25a87df00ce134419889290fb20d3449641399c1204e2015c02b00f909ae0d38a5483a719ec4e841318c7a0aa416841019c5a1a1c2f4873e8187019c3cd86710fd6169406187ef0bbe2fdc4bf89891c8a198c33c820b10ea168a061c0690fae0bdc033879b0ce21fac2d28633018617a42ed84551c8a0c243b085610f6615b433784c30d15030e3f5879b01861a2434784211719030e03487d717ee1a243478dbb0cf21cea033c67100d21f5c03387ef0b4e178c1eb81d307a21f9c3f585df018604042598487073e168c58c866b0cc604c4303863d089a114422d877d0fe212ec0ea85490d3e1542098c4b300d21f5c1378233143d040603487d703a61f9c03387ef0b4e178c06185df0b4e115c31e8a090552186a061c55313720f1c2d182250c120e7c1d18487144a12cc24b89f1020221d2033c1d30fce048403487d70ce21fac17b88c706120094105826b0fe204c4111806713a2)) (q (ReplayFast.packedGroup 6 0xa7e14f802a84c317cc015421f8bf600aa10cc2190055085610a802a8437087c015415185ca00aa08fc2e7005501561a8802a80370d3c0154007800e1ed400d8055106e22dc0a84007910a19c400387d300aa20dc0048809180a0bdc18488c701be2f8444e811f1626082c60a816f8ff62a5208fc59300aa20dc198889d19e6018c718401b823e1ed402a88370012202410d80070fa621c408f87b500aa20dc198801b005616445658055106e001c3e9889d074a05bc35788a48437047c3da8055106e0cc400387d302de229456685eb074a243c27941eb8bda370c2b6416f823e1ed402a88370012202417b81611599047e00387d3023e227406d8b4b02de05844b1886d05fa17a42ed89590f6505be00d8055106e001c3e9811f113a036c5a5802b0696302445286af101d054600387d301b6378208fc055023e00ac487821b0036015441b834b000e1f4c06d8c09066a05bc14b82611bc20cac0f58164823f001c3e980db1812047c4528a0106162f8426b84dd05f62b2208fc055106e001c3e980db03d63782041c02b0f82075c04f401b9042006c00389db0fa5006e00d88090b8e00243da80070fa6036c2eb401b904222142e380070fa6006c06a80db0f6a0cc411e80f501061abc4a988a48107171c00d80070fa6036c3da81e906620e4c1a982e3072d006e41082ff0615001e2e381510f6a006c04180071042064401588ab0ae5020e442811f0a4213a40f1853501aa1724410834d01063314404853f0055172608f852103c6006c0b181f10ae70de42e445359bc2310c2eb411f8b8e006c0a887b5023e2084003834d01061abc29a8609101107c633d88c30d1617742f682f5098a1cea08fc11f02a21ed40c8c2f90ae5047e1bc811f0036172208fc1510f6a015441b88a903c6077c0c888210cf619540158351023d064602a883700360d3429a81510f6a015441b81e303be006c3048655101219ec3d78820823f05443da8055106e0b7400d802b0a6a2084464892911862e7472284d90baa1ecc7178c1503e2227200dc885032205443da85c7065620241bc834d066a05bc08f82f71242006c36b802a80370de41a6833502de006c6c888f8823f0d341bc8e2f0056182427481e3023e2ac42fc8c0c8c130bdc1848b9d0616082406b87fd13f2069a2fcc0ef00ea32ca00dcc9b1c5e006a0c8c19101aa171c1958de08323171c410832b10120bdc0a887b5032200ac2b9c30911a2211c104820d178106462e3832b10120b8c1a8857309d2078c0bf81450322229435783948ae7171c139867b0656202417b81510f6a0c24185868b173a035c26c88c30f6630542b945e39416258a2ebc8d1104103161b480c482a32b342eb880900aa20dc0a88b130055175e00485c68b9300ac4878351071d171e02a88368a6b0d341bc802b121e14d41c745c184c200aa284c2b1056629ea1eec19b0a110e9660084db074a21b214ac29500550f364b083cf00c60f6411789731135095e01987f4829703fc1e6853104ae1d4c3a884d90192052a0a0c79901fe1f2a066c141019a050a1e6cc6b0a5d01a64b280690d510e8e31e86430bae1cc436883cd07ba0f841d1809d009d0b3605a87a083db16ec0f6820714e90a8e4378ab311ee0b1c36342838a1a152a0f5c32b139607aa091c2cd024508fe15188be834b08fc21d8283034a0ca22a1c3c713650f4e355851112ad0ede1e985bc816b19d42a187ab13b22e7434589630f3213442ea85890056168c2e0837f06b61e7c247834f193632546ca8c5f00f210140c283b7016a18022e0c37b0a461a6a2d1c4d906fa0e0c0e2852313d2170462b458986c619d43f48a4313020e0a2a1c589005619d43d5868b12c613442ea83630b461e642e3835b0f3e123c1a78d951936325462f80790f46061464c8543076d171e4e0869a86c719d462083631635168e2c489630f56293c6cb4589925616243d8459592c6298c2f285d906c60d945038adb1402162e260873a8b1319c43d545018bf200aa154c5df0b42115c28082a90c7915662dc821b1981155e07780e70eb914d63e088a885d7326c2748da90eba039c62f42e985d628d2100c2e901720e1c100452b8032003c00b839c84db086c01540b18cbe09b42398c23011602c428fc937047114662f3863e880f0cc427941eb8d5e07ac20386a48a03169c50444f383d21abc1cb44d589fe1bba263c37d05922ed44c186cb180a27e42ab873e88f70f1c33186651472109a23bcb9d1bf21a7412ec4d904b9116e19b86690f110dce39f872506e5114626c8b06889f218c4a44433994223bc36c442394ae00aa025c3c712122e9407f8225044e012a20ec2eb005510561a5802a880f145414342ed85da00aa1fbc3310726399c45e43898cf625fc3e7438187b229d21b8cc851a890db6073875a8673321441142e1948e0e9a051c04d07c2028c09642ad878e1e2424c847901fa20a20a5c14b0e85095e12b853084bf13ec5a842598ed220ec30c4257898214ba0d9c1b3038a1b620ccc3c70afa0ac42058bbd0e1211ec042849703321e22121c2b313f507f615782288377129c31841a794321a246e18667041a0c220c9c1d11571064617c868106d20cea0c7c2cd12d104de43e83810ffd020e1958082818b1a0417b89530676095c34d836d06120314263820d0d81049617c83ff04b2) (ReplayFast.packedGroup 6 0x37d436342a985520c863e4867118021f3a154c2a908be1f3c60a830913860dac33389510f761f4c34484250746164c2d287c30fda08d431787d501ee1f2c303869716420c821d1c30912a213441b587d3062203544e187bb0cce1f241f98bdf07ae27441cf8487094e0ace1e8878485531f243ca83c90faa0aa415985930f7e16843e986890cce0c2c1d187bb0f2e16b411186ab06062f7408643c98552258c159c7c90ac61e52154c7bf0f9219c43e782b3041608443dd82a907450ace3df88c7004a052422f816b0faa1f3c1ae820b05521f4c13d82b302190e8e11a82070fa60fd408f824b065e1e647228bdd0ed208441058c150f360f2433a836312c6280430b84330ff50ace3838bdd04560c0a154c5df12fe3054053868f0cca19e421088c50e761d0c5258e45055221bc0d9861b08ae0acc1d144758b4e072a219c4c10d2d0bae17182ea87f31abc0eb86a507f215ca16dc6af05b5100e1ec8063045e258444d43f98a2a17d21e4c27b0fa90db611180ca8673047c4ce42b387060dfc15384d50db1097e1a988bc81f707e42aa86ba810b120c19c840309f6097c159843311de021435f876b0eda03ec11286168673204c46b84830e861b6c219402f805e06de19f889e805f00bc19c81b70faa070c41c8e45180204340168bdd0b390ce619f889f005e06a419c8839036a0f243ea88870896208c60086310ca2006c387836c86730cfc44f802f03521ac41788277067211a44ce85bb0cbe173455d88868673217c67e8055082a0ce43ea43c9836a1f84443402f805e221c3cd82d685a72ed46e1858483d7069c5da8dc303d62192017c02f110d09fe2328e18827f0bc42db832b18de07ca017c2d7027e217c2af802f10721ac467e841d04fe1f540f1860a84ff036c3d9402f827e00bc1e8885f07060dfc1698b13101609fc3c242d3824218cc16980d501b61f54274844b1046006c3188535192a07440c9800f0b8201e432a42d3854e04bc578804d117d00be09f885f0b4a157c31984a70792081c10782d3005e047c41c83f50aa60fe406d87b50faa0e7c5b48055136e159a1fcc6b1118e23443d9880b10461f541a684ca87932f7c1e48310805f129c09f885f0abe18cc103820f023e0b4c41c86b107f211942d8847504c200bc2e88297082a01541b887d48b631ac425384e10a1a152c0eb849f0086163a1fcc4a70cc2098410f8a51153a11d2169ce4517ba1c5c10785a507060dfc15382d3014a02741f1812f07930e7c3da413f82420f5c2348671113e16ec09f848913ea165c2a98e4507e6081c1058211041e1afc08f872f0e0a0f242be85810816181c11183130cbe092c3588332827f16c4338889f096211a409f80db0faa112c600874b104504fe463880b062204bc103820f0092047c1fc813f049916c644884b108d21dbc2d888eb07f61ed4024812e8b6316c411189e1046a202a3b7c8910ce2227c25884690c66011c2cb855307f20fc4024839f11d6248c2df820b0422083c722812f025a1ff436186bf04c2047c07f876f0e2e1c142a084810b9220e23dac0d501b61f8424347b3913e231c1b88b4b10160cac0ca479b9c8a1e6a3d7c53500363254007479b9c9e04323c9c37905ee378c50d8174821b21e4647856c8207040c086428d8066200210dc21b0ef1097612e828c8f1f098c04b451f8a3e094239cc207053d00d60448971104a00d461c45c98b2e154c2e445f3841608442a9859705fa235c35f87170ed21c1424085c986fa0dfc5f580a117b512064c580c183fa15fa00cc597182a154c60089c312460c44184873905f6030446b80f10ed225f4238848101a615fa007c019001d15663e187cb0f76154c2cb82f708f6285a046c01b0e121724390869d0682053c2f9400f802e003c04687a2834b32543b0402b834a00aa175c55900550ba6175802a84e70ba40154201840200aa089c1130055043e139810e83ff07fc01540ad815a00aa00ac27300291df6538802a805b00b40154315862a00aa3bbc895005506560ca802a8ebf1d7c01547759c2200aa3b0cc5f00551d5e517802a85370a6c015475384e637c214ec29d00551d4640d802a8e972144015474584e6220a21dc43b00551c8642b802a8b1b1634015441f883e00aa312c62500550a46148802a8c5b18b401547198eee00aa04fc09f00551c3e6d4802a8c0b181401542db84e60b6a384cc8d00551bee3e0802a8ddf342c015428f851e00aa370ca8900551b5e54b802a8da737a401546c19a3600aa35ccd9100551ace471802a8d431ae40154347868e00aa34ecca300551a6e553802a8d071e3c01546699ada00aa1dac3b50055195645d802a8ca3326c015464398ca00aa31bcca5005518c6641802a8c4329b40154619950e00aa307cc4f0055080e13982028c172c8c0154603908200aa300c7f7005517f6529802a8bf728ec01545f5914200aa2f9c7450055175e54d802a8b931b84015459193ee00aa2b9ca35005514fe514802a8a6b298401544f393c600aa1d2c99300550d4e4a6802a86a324d4015434f8c0200aa1a5c90d005501b6036802a80d701ac015426384c600aa133c26700550a4e149802a85ff17d401542e784e6180a039c07300550996132802a85c70b8c0154299853200aa03cc079005501de03b802a80e301c401542e58bfa00aa14bc2970055))) (q (q (ReplayFast.packedGroup 6 0x1b5a017c055008100b601687b7005e22940db805305ee27942ef80a70d120dac1858029074219e433b820b01ae2312016c1b7034e00b4444804103ba0a2c05380070d62056c41c41a7805a069c003833f113e2224053828b0081069e01681a703ba010444481b6834f00b45068839036e056e02988c701aa2224589887b0082056c411411b8ca20102016c1b71112010444380eb023620e419881db1202217c0e985a51046304c016411b834e06dc4448041024203ac08d885f0eea014c444804105ee270c185887b0422082c411897d0ca21b7a08dc053111201040e9811b1046270c003801b0ca2081c539875b00e630b43a841a788ee014a08dc053173a21bc68b8b4316ea2e646434053910e046c0d388391016078c3db803303da217c029804113b206f44d38aeb09b619dc41882a710fd014e16b81e30f6e03ac08d880b03da217c19781d31802208c2eb894700360d3c3ad81d900da13cc029847f0da507b640581e30f6e0cbc08d8063147e303c44f88890082381c60080eb10461dd42eb875a83c7069c41c811b005e070c467800710e60e0c5ce82a716d62dd444b41a78236202c00487b7005e001c2908c09173a01044578e4500aa179c0d3416581b632144d089ab15e20a9c2d4411b82361edc017800702ca217c7228b75067e227c1b580a7047625fa0b2c11b0f6e00bc00383d713ca06da08dc80b065e046c0b2889f111201040ee848501d6221a0b2c11b027a202a08dc11b101600cc42f830b13fa199c33582fb0d12109448c8039078e24ec2058b310075046e06a811b10460cfc44f8889180201040ee815b8c6213a4443414189d2010208dc11b036d04f60198489096e018c2f788c082372224225410783aa050c09e805d0601033e06d804080fb078c02040698b2e1684043800680c3164c2cb85a1000e11bc043865e808301843e9845f0f9e0aa41c487bd00821e6400487bb1626105412f85fa80830c8402080610fa60aa422f83890f7a10541a1404180c21f4c154845f07121ef43e78069116e0cac629832305c610541188165064a034402040698242046c3dd845f0f9e01a460080610fa60aa422f83890f7a1f3c3e482e3082a01f43ea81070f96129c25084a3099a23f41e285fd019e2d8427384f9090e0e7c5b484310e7223d203ec06105521abc40782da80d31eec03087d308be1f3c2d0807d0faa177c5898e6b018e01a426480d711260f9a034c0610fa60aa422f83890f7a10541a082670b821f3c2ef8e6b0b420de424d860700d21aa44b2851b11fa1f1c04b80bb082e026451840c78a1218fc15282a714f501f6090811b0f7601843e982a908be1f3c2d083790f921a4408380c704d61f2c25284a1078a12a43e18457127a24242ef861105a21912030c0610faa050433a86890baa01f43de83210682099c310834305521bec20e81ed053e055c3b8806b00ee056c04b41ed80fa1ef419081410c420d0c31982a9040e0864184877110b61e4a0a0c07d0f7a01843ea845f0f9e0aa4495841480fb117c3e780610faa019e17c816080c3117c3e78067048a117c3e7807d010e165c30385530afe088c154833500c220ac3dd406188be1f3c03e80870b2e181c03087cb0aa615fc11189b31a92189c03382a90d5a1a441bc82f7044e089417888990f3205044dd845503da025c0c3884906ea070438f812901ae1b0a122c7bd03cb232433d868914d2043203ecbd10551018615486ad0f9201f43e18a5f19fe1f1c0308093011223ea03ec2a905e21ab452f83f90a2e07943e3807d0f7a0c8420a8195043e0bb40388245053d0fe632482a880c316ec25488eb08c625541fd8061012d01f6033845f03a61f3a033c2a905e210f43dd87c9080e01f427b850f0a221f2c0a0849900ce35242c340678d5a12c42348ab71422019a03ec2a90d5a117c3e787c912821a9c0eb8607010e26cc1fc87cb1a9212c403e443d855210f41958576887b0bc415443f9887a10fc02142db8d5e0b6c30e83f8890339142ae81ea8553125c240845f0f9e32fc15444978902117c2f587ce8903117c3e782a90aa6165c3df8585182a15640868b9d191e1c1c39f87430e361d9c24b8a0112a21a3c18485df0416172412184811302213c29880a50e29125e22f87cf0f361e646478b9d021a0aa42cb84d1092e1a144e8856994d20fca24bc45f0f9e30542b982a90aa6165c3e48569063e159c3448bdd073e292c33280bd090e0f5c25584970f95156622f87cf182a161415485530b2e16742ac85670d1e108439d45598b0a167422f87cf0f7e305415485530b2e17542ef85e90fa61cec39f874314021c2c38d87670faa00642e486ab041612044888339062615622cec57308be1f3c15485530b2e1f2433c868b09a21304261866f060e248c1f9839f0f12121c25387ca8b0b03542b9c7bf08be1f3c15485530b2e231c1858311182a1eec333866d05f60bf4108897f17ba1afc3e985f30e2e219437587050b92102c1b283c50ae61e640828033006e125a2b9c2a908be1f3c3df88c706220c2c60a866712fe17cc17e8bdd0e2e172441d83630aab271c72444fb92c619d434c89ef0982299224bcd49092d120e43788288867084c0aec00501c1055e1a083430b8205740ab80970bfa10ec038829e8837166c0e5c2cb03950f26598873b083633ba0e4c1c90747) (ReplayFast.packedGroup 6 0x343c0a882508217042c003887b0156205c02086251a7a1c8400d877900e6086412f8d4d075a23a4154817b02aa180a085c3d7016a00b41bc811f04760bdc113887d06162e744e18c15021a323c108820b118a1cc41e58d7281f3006444040b58ce603e40858c450169042e66180f8816b02d413683790d2203e431986b5024e048433a83610ffe04542ca849d0602006c29a87af056e042a08ac12113b2070c020838300361ebc160810b85ca0e9207cc363016a048433a869106f2001c07c89d90d6e200c0208197024d03e600380b5022a06e408f826d0a0203e4090810a837302d40dc81d19bea20ea0dcc0b502d30dfc4d081af0391045600380b5037e0dfc05a812106b6205c08a804102d2065e280826d023e03020b4cd47016904562bc80b482170c04060c7af00360e9205ac0b50182065c00387490ffe00cc19784890efe00e40238063006e16241a840c181821d243ff40c1816a065c2af867506c61a2c060810b09f60d9455088be82170b0433a86890d1610941b18197000e17741648033065e16dc52689e716be27bc3bc82450216301448f8115008103061be8365070619d4344868b084a0d8c05a80c10bba05a460281b882d319d434480b5018217741c1868b084a065c003816903a22e742618033123226643c48047006e214a0e8c6750d16168c4f941698a46162a060c37d06b6205c1c181a90cea1a2c26881d106fa0e0c33a868b06c61a2418981970abe30140b4890b14ca19ac17d8707018224620cbc6750d220de431986b5024e1a243a483630bce1ffc34584d1032e0df41c183650352281c0e8c04100360c520cbc5e50bb219d416786350d2e2934019412b84ce174a07cc37905b6205c340868b0d221ad4319835b0ce6157c27d40cf8d5600b2034c3a3117d00663cd801880c304bc57882a7013a22fa00cc019061601840674019982a300409083790cce19ac17d82f712a225fc34485c70baa17a4034831101b61cec25f84c101f200b400c86ab010e1d5c32e846514be003a07cc68912fe27bc34b836506c60c4406e8e451c9e21843b489c7120a0e0c2cb809d07e604b407c896a80d3199c344895105f630546008e4504220c1c72787fb098201a4016836313de155441d40698cce1a242ea837912fe171c17b8c1518021a4435585f30535018660a8c011c8a058c22583790612115409586630cea19e401681970d1e1cec2108567014e16942cb80690b8e1d5c355823b00c20d3c408419784161fea095cc150d161a242f4856118f21cea028c679173a30144bf804103a21a2c26886890bce04ac06a819707fe014415081930ce2205c114c01b0ebd065e33c868b02560374261887306fa0dfc16381af138e21845c588d7161104ae33c897f0d12179c722868b0982130c439830b0622231c33582fb0d760084014812f025606bc0cb837d058e18e431a863b138e268c1f18707092608a42bf8ac0832f19e44bf81d106221a242f38e4506160bec35d8021025603d433588c700a210bc1578ddb0ce21e343ff405187fe19e44bf81d10d12179c34584c1098621cc1fe80510622231c57885a90d2e19c43c840519c8a21cc06e843f0cd60bec17b80d313da1b3439483a710c21b240d7819705021ccc1c1849500a218e431a863b07b6339a21fc66f061207e435d43ff8cf225fc34485e70d1613141ff82f91192234419e835701ba07dc1fbc21304b61c3437e43cd8a2200b20e8c881079a074440e42e994161a220e8c679097e1a242ea85e70d162e7460284d10082194400d855705d21d840e883750eb90f3633f88c90c9a0d5c1ff82f90cf61a2c26284c31bfe19bc19e81f908890d66389873c800b19fc46481630cf619346ff80050d76035c468400586ae0d6417c800503ee0cf40a386f710e61b721bac43b0d3903ae0408a0b06ea03ac0204375941631ea1a4c4b5079903ae1a688c31039020604083790692010460b890305ba03ac44e42dd85e21ac416e43498102076c1988349195a22721a4c1db01d7258c2f385fa8103002440282f7066204841bc802d07ee1ab4357889d0692058c0ed888101d6240442c8cf3118e0c245ce802516ea2e6420086bd05c21c0c39186cd0dc626fc0708049009e001405f8139010201fc10982f506e90d261fb86af00820d2421ec9db10390d261fb86af0082136c00488050d5a22741a48859134a231c5ce8be10352037c0f585fa869301041fb86af11021ab444e83310692035448088bd1c7e1bea1a4c009118e2012101c32304060d22205cc95008104ee554813a880f1c840204185830a0102201c4e309590fee33a8b2087f3139402043e785ee15ec46843b984421fe21c4c55b1ae1098e13185d2867f11bc0f08550865b272c0eb419990fa03fc3ff40f9878e26e42d2832d033203e40514321903a222c4898804860315e402042ed88d2197a059c465016615aa16ec1e9127d0b6e093882c85af0cc416e838e855310ec10c8294851711dc3ff407580ea0ee2135c01b00e61a6a12fc2190d81069635c81a4835706ac1af8383180a25d43d441b9837220a2122c9e90bda258a11dc46908d906ae6fc837f134206ac2634227895e018c2dd85b3079e100c4bd897883db154c3c241e38b8a1c420eec1dd008106de121819b0935069e02b839c82b7134426d848700ab03ac020405381de)) (q (ReplayFast.packedGroup 6 0xae015803f011a140408f865100361c8434e8778811b00743ff8477000500ae0098003003a1ffc020803f134e2bac5a188c713860b041ae844301b2037c10380310056166c2cf8007117e214c28086a10132018c41e834b00eb0e1414c4031988e0422015c01d0ffe000c02089c3118e037c06c8aeb134e004c01f855f0d76156c112857f0c0e000c0de801d0ffe02d401684db0e2a029453f852c803b00ac3d5803100561eac00e803f04da000c0e1837905b6205c00980b5011a0e0c559837f11920d5c0fb807510a616e42a7867b092224a43198db50dea16fc26888bf107e05145698692811b205c01f855f05f20c2c06e80d70d76232203ac59f0a9e18cc2db8423117e0e7c04e8c5a8057004c015803e803b004c01f801d0f5600ae3278d0f13320cbc019804706460c943a6822301ea1de43a080b710a50076009801d000e000c05a8b750921007600e811f05e6343c01887aa803b00ac01f8003003a17dc03a87ab006210341368077811a010203ac5b70c9e0cbc2238b5f0ef100ae05a802d000600fc20985f10c3e174c354826700621eac68789990112147200ec03f0b6e000c41f802b003a00c43d5832f088e2d7c4214031816a1d4c016402b84da1d2c5428041004330243d5401d816a00b4101832f0ea61eaa001c03f016a00b400185b70d56297c55286a51146143c13f883e800702d4016802100621ffc009803f000e106c136801d00061024172802b04620c1435186a90efa14f428a8539011a025c020809900e2284c055402b8026106c01f802100621ffc00e800305ca09b41918329065e00ac07a87ab0182010460c8e0a803b09b413282048007004c5ba841b0b3600c43ff803f00ea01043298c051406204c3a1870704d201dc00e800301be1de40fe830b0c9e199c33587ab0d1215fc12189d50c6a0e0a03bc7010abe235c109830b03ea07e42218581006604f46c34075804200fc03a8d3d0f5d00c60108013007e02d4016831300ee09b40188007146e231c02080d500361944539877900e61b0414e8193080608a2018c26d0b6e1aac280811f0d420ce4148827f077e00340188239049901de46389c302d601dc0d58051804a08241ae805080ef02d401680130836001c35587530f56231c4e18025041225f4488887d008e35cc01b8d8680a3036425e404580360102010c013007e157c05a802d06f2205c16d86ab000e19ec17c88d108361a242ec85e50fc60624464892906ae0094503873b09861314337833d0ab60fda009c03f016a00b401083d500ee030c5ba80f90026205c17c867b119224a405788c2802703e401f80c316ea01dc02080210026006c02283530f56064c028810309a21cec11485e501aa2ff2081c26d0036194434785d514e626bc3bc40f9807e030c5ba863300ee0104010801306f2153c4378b9d024e01143d588cf15e6225c1638b6a818701dc0208021002602d40168007010e0edc2d686ab01f2205c35480c30e1103e62208006815f081c2ea85e50ade1cec1d584bf098a20fc16a833c80ef01dc0038013016a28dc3ff8d41022a02ae0b287aa80ef00fc01080130abe02d401686330b5633641e285ad0d56136c0de89f118f61a2c33b8a230ec5008601f80b5005a214c0108007010e02ac03b81bd085501de01f8853016a00b40108007002616ac1e88087008201dc40b86a90ca2006c28d8a7304d61de203bc853016a00b401081fb000d0086009803f0abe0de43198b750042205c16d82f90cf623240c489291186153c2f287e306ae281c39d84c3098a19bc19e81f906b2096a010c0770ffe00fc00980210622035405780758ca2006c03a8a73043500862d380770ffe00fc00980f906160bec17e855f0d761e1c0108029172103e610380d500ea02be08a844280ef00fc009887b1386231c51b8817040e035402080758ca2006c3a587090a6a0d4c539883f029e1de403b82e5012e01d4057829e802700fc05a802d06f203e442987530f5624643ff8013000e1d1423a401385ee004c055822306160c0c6fc8b4304f2270a07cc03f016a00b43a987ab01f21bcc4b0822f089103e601f80b5005a1d4c3d589190ffe0bdc1ea84f506f221f414581d5096e09ec003874501e21e0430381030bce28dc1c18df9124e1902078c2f7142a0902055c5ab07a60f42022c6830e4219443bc403f807e3004440403f910203e43d5810b0b2e154c0bd8045000e047c05587ff10f6205c078865100361de469e8057043201cc34e8b5d007d02ae08f8553065e00cc223877900ae086412480ad0446109c4294045910203e43d5810b02f618cc05587ff088e01140ce8040808b0cbc3bc8d3d00ae086403981ff007e04d447481510c1e212c1f68044815705ec2a9859710f602ac40b8041003619443bc8d3d00ae08640398d4d007e2d741ba417b8b2e05ec32787fe82f721ec40b872101e303c4020410b81f21eac44081150ffe05ec07c87ab110202d401681150ffe042c003811f07ea27340cb877900ae086413788c6837302f4374410b81f21eac44081150ffe042c43d88170156189402087791a7a006c03980570432353401f837508620ef20bdc0bb02f6001c0cbc0b5005a270c5ee810d04f505ee08a87ff10f602ac2038816822b0cbc11a8d0f064e022402e86190dde1de2085c06307b2042c3ff832f046a) (ReplayFast.packedGroup 6 0xb1e1718a5a81830da406042b7906600bc040429d91020504419807d005e188414dc29b0367039c077875c81831ec433a80c0826b0adc00287b103ba06cc0a084b300aa07e42a5855109ee10a414e881d058e201456e80050f6200646898169026a02da163c2b7000a1ec40ee81b30282015414e887b10390a7608d829a8367000c15b40e983ba011431080e903660a6a074c96701d21d7214dc04502fe06140a9829a836b33b42cd84b70a9615440b4801908c20a720d9c045036606d4161cd130bfa099c3ae834500e6053c15442b79066090e017807d013d03660a084b300aa090a060cac31116129c39b403182d6231c4e1835f01b2037c0184051870605ac46380511385013e02780c0856b0cc40ce817f029e241a152c0c510390a8e1ca853b0cb90a7609e8d128253064c03c81848137026c5718128853701cc3ae42758686053c04b41c581fe0c720ddc313103a22040dd832082bb0e4c0d585f5072102860d28096813322743198b4301320df41bf80a1043902663a4863304ea20740ae8099038a0e0c0528e13005a044404b8e0f03b105765a1835d0db21bfc37288c71386009400287150206269c0ae421d94f628741be4149853620140a4821c8537001448c87b084bb01b404b4189810e06241858309004a081c1fa878b043a2ed400287b1173a07ac05d875d00ae16bc12e8804831300143d882f712322012095c29b02561d943a488048257258c2ea8459125604ac31981890e921d943f9429b9066019c600862d101904062828503149a1b2c2f48def02010a4609f81e905170e5c1438281828e00fa13ec3830cfa1a4c45f427b828e0a1a13cc3cd007d09be08585d284d709d4402426590f6201212dc005105d0966043810702d1094609f8396849300345b782b516bd08fe0a9834283130be4340835b11960df40c488db12b6028411f4243848607e2122c4191495090e5b481848483054c0bf423b83d21ac4506422d8ffe08a66dd87aa823b0f3408e421d819e05a210dc5bb08d21ac447f41e787ea08d4125400f801e2af20acc01702b2236201ac035104a0e1c1e181e68427234440e4205866206741cc4203888e33da0fdc22d00c629643344027810e253a00fc027003e03020fcc0550282121a0f0c02d0ae20d020efc1530809050e132877a80b30164074814283b71c9c4228af10135016e0228343008a053c0a9843b0c421dec02d807304be025c0df846b017105be2d28c0503b6198c2cc8c15180221b45f0820b02dd076e60a8c050d161a2426e881314d221b20ecc045029e0d0a0e8c8a31775073e1308776839b04440b441c98c0e150c04341c388d20dbc2dd85470346006445189d711d506062588cfd104d058e06780870cad03ce0b180f280f7058c03d415f82c6057a020c181008105f60be804082ff05fc02041bf83c201020dac4eb008106ce2718040835f073402041ab839e0102036c06d008101ce039804081d303a402040ef81de01020d2c1df0081067e0ec8040833b076c0204197869a0102071c0e30081039e073804080f301e4020419389da01020aac155008105de0bb8040829f053c020417182e201020a9c1530081060e348852082f71a4435b402d8d5200b20b4c6a300590596353802c828f1454016413f8d5e00b209ec48b005904d6315802c824f145c01641198a3600b208ac4bb00590446313802c8217187c0164087810e00b2084c69f0059041e356802c82070bdc49c403585e600d207cc553063d030e004813e8183169c4df40b7865e041a011c0230e5502d61788540815f047c370406b80d61b4a055c00918dd027610e89ae811f000c416406985f20014151830b06121b9c3808025086501860c98040800b000c338800480a729fc01640198a1e00b2002c019000a014c0e1838306fe391451680dd05a5014e0298003096200140308df5176a02343198069005a0d8c33a8a0113e6271c260838306fe1a5c1648258811b227467981ca80d31a4402980051bea1da45da8003094e222c258885900c218cc238827b1b1e0cdc1e3866307921a2a029c0610082000c27480530c6601a40478005011a0b240e8408f800a023416182c902d102361be8053000a01840208df50c66000c2748383037e20ec034c02d161a2a9419f88b880a70184002889d059626d443988a7035e282c0e48df50d121a3c155827d0ad9006e08c851309410016030804100320014722801b103a19ec17c8ae511a2232449488c301ba1aec21281f7067a131426f81470df21d3a00dc00309d20232002c01900c2010400181c307060b0451680d5000a207400d865114e61d2c3ae821900e6006c14a829f0b9e344c21a821f0bf2060c0cf8052800b006451680dd1c8a070c1c188cf054e2e7403080410cf62acc17c88c906aa001435d806903ee07e404e8693067a19bc246812c811b006c3288557034a1d74039870f04be064a030c08f036a036c1c189a1011a0182047c579036a036c1c189a10616193416482c305ee023a046cdbb036a036c1c188730af2268418582c705f2023a029c073052a014c2e08a668113037c06c88c4807f1a94016403d8ab6376a015c071087200f414f401d811210ec0358219053d004e18c82a50365000e00e87ff000621ec40b40038056001c00e87ff0006004c2cd811117322dd45ce8b430905)))) (q (q (q (ReplayFast.packedGroup 6 0xe602b801518121ec40408415087900c602b801509b620cc00281bd0f6200c40198c7b17c21a2c4fe853107062bac33280df014a18ec16982a709aa22fa018c833002a201423b8833002a201404c8a3700ad005601886750072014403480090656030408482e905e21ac410d81f3057a022c110801482130cac20a832d058d030602b803900d200241b887b080d3014401c8833000a1ec41978063133201a401b8047046a29643b9406980d2178c018406980a200e4034883280a300e4018805710b2014441980090f62036c5008be10616137426b82f905f620741888a6b082a1aec16381a9183d014642c80390062015c00287b100660cbc5008be109ba135c4b1805101822ed440984ef04d1030631987630b861dfa028c0510073201402b813b100a00c406080390476042201cc80500ae00e409dcdbb0f6100e6402803101820bdc02b8081082a20741b48929118e059c53e4031806200e441980ed865604fc145808d86560cb201cc039006200143d88033065e018c25b84891102303c04680ed113a00dc3c180470762021c11b875c81db001409d87b0811b00e40188069800a1ec419780631102303c25b806903f607fc3ae80ed016d01a610a82190eb900e60188057007220cc004832b0f62036c034808d05e215da046ca0b17f901a60188039106600243d88057027e0cac171819506e100e601880050f6200cc42c8051065e01a401c817680a3216400287b100660cbc189805719e61dfc19280f507dd00c6402808d006220cc08482f100a1042602b8a0b10e10236018883305c601464638833027e015c06d87b10662240c1cb403180ae00c451b8b0c8063015c046803100a1023600287b1110212cc04681090672018c51381c30f0504260468859007e05a427b83cd0c0e021c22d888a811b015c51b889c80d3021c0a4405780ae01a40a2808d021220cc0048188821302340a2858900d1023602b8069011a0424265819703e22072084c109028902360a28057062601a44198881000a1ec40ee8033065e0154244890107a2216404687850de202520c4c81f0f61051602b8069028a002419587b1032220744e58197029b09d40d282ef071d0516440805700d220cc00287b100660cbc02a81450312053448088591b1e05de192832301ea088c208414d9066015c00287b1065e067c0d78abe828b20cc02b80050f6201a444e813b88362462069c13f00fa0cac145405781a6201403480570c121ec202bc069100a015c06980c10102065c15240d380ae2014034813b0f620014419807d0bc6034c0dd413b80ae201406083310102065c40e888100aa08f407a89528213178c03440c18e9220ca02bc80500d2015c3d886090f62001441982f700d204fc03e888102820304319836f10b203c440e8109138608341048e451b86049412c8769008604d408e888a826b03fc4dd83c713162d4a084cd8f04b103c603e80d3832e09da060c0051066050403e813f113a00144198069131a0c2c40e80d5032e05fc1ca814f050d015e0348881018220cc02b84771009015e440805503ba12cc0a081f901a62274586836f0ad6152c5b483c1079a05f402b813a81a701a44028881018220cc259814103f20774319841b039602342c9834901e2192c06581b502120f942a440c180d2067406080d3113a04ce0838a0c81a718cc07540c1833a015409f84b3028207e42a8854b0852006468980c1113a042c0b440c18c660cc44b78485051101a60a280d3000a1ec4060819f035e025c09a881d00d209ac46482071ab604cc0ff40c1826a207406980050f620514034826b029a034c0608003026a2074034826b113a051433d80050f620154464868b173a081c26c811f1202079c46188590b861d8a0a6c99b1115051609a881d01a600143d88069065e09aa034c135103a034c03480c0826b034c00287b1008a05140cf81af02690516069800302360a6c1fc8045000a1ec402a81291a26099c02285fd068a1d740a78177055103a60cf81af012e01141a940d3828a19d441980c101d206cc40e82f903c606741c5838d034a06ac3d880970542060c18486330d160c2c5ce820709b2009427880d71186201406980fb14ca079c0a68d8f0afd078e0f181b381d220cc01781b3071a06940d58213012d03a60a28833005e03a440e82f906120c2c278880506560572109c5c1068a054c0b8825f0b221d720a2c833053a041c44e802f018205140ce81a503561ec404b8353103a0be433d88d1119211445ce8e4516ea0374462873f03ee1be45884145828a084c0d9c881106600bc31081b305550516419829d020e227401780c101aa0aac40e82f90cf602043d8830901ae03743458b9d09a213640bf814516ea0cf40fb88c4855720cc01788810252188414d83f905850a76419829d034a06ac04b85f501d2207417c802f0612081c46185d5052e0aec0b4429d81d2078e40e867b05f220cc01782b70f620c24345830b004a134406a80d702fe0514461833b067a0aac0fb81e281d320cc017862101d209960d281ab026b0d4c04b40e9910220cc017839505360fe40c985f51a26053c1a340c1818200143d8813500aa12cc074881d03ba09941978bbf1a1d04d600180c081d3030400280e90f61030609a8833005e01f409f8881053a207415b80c1058e2012164c0d502fd) (ReplayFast.packedGroup 6 0x47c1898333021a231c4e1820717ba06e412540278b2e164c01381bd09b6001c043811f021e31ea013c0070b4a165c2c9811f004e158c4e18309119225442688031065e05244cd80a4806302e43f9402780aa009c461868f0d1213443338309040e00c40594027823e270c10382110416231c4be80870f1602ec1818223004e069c12640138006001c08f8039011a004c04085d507e6081c0868a690cf601dc3cf4013800e00e4040808d00261a142b4810c802702342ea811f125225441848207002601dc059c7f310220cbc0564013811a17a42ed8951173a1d0c0b5884f0e2a004c6ab408d97fe1a3c344821109b2134c33186771496159a01cc007023e00e404685e9016617540e982850f3e081c03b408d811a02ce26d81bd134e2bac46e8c63054e066c45f408d8072030463185e90bb6175400389290d16254433183090b32081c2b2808d021a047c3688d2d00ee1fcc1978033078e079a046cb9d168608741ae8828807300e463d88c30f3e046c2478e6b17fe082c60a8c8f130e081c10888c50ace02ec1cf87a300a201cc680403998f61a3c4c38567073e056c2558c150d12199c185866517fe084426c8e6b1186204c39f86e70e4a00e407080bd051a125429184ff07060dfc1538376807339ac200876d0d8a1d5440987070dce1d0c5ff88c704160bdc4278b43130e0844070816b00260c0c153898b04fa08ac19b850a80630114018401386f6004a015c00b002a18cc2a785a10bbe2ffc05386891456084433c867709b2042c525402980160054047808d000e02cc0908c0901d200a42cb85a50c5a209c01c819307f2003a014cc090242243c003802b104e00a42688039808a14fc2058051157a23ac036821f167900a64138007008a00a42ea853f0816014455e88eb00da064c59e40299c5a01147358b83131e00a452584170a7e102c007402b9812011401c84d1018214fc2058051157a087c233802a81831a144e840399812011408d80390baa14fc205834300a22af40a9801d0809023600586330a9e00542d080b3011e3024074804502ee209c046853f02d20d4c060860700a20c1423e81510701023604684d9104e177c7358c09024216843fa833305ee031c22a81810aa6159c525867712fd06063fa804502420f640c0844f105d06060e28223018205a43598607030e126a046c5df1cd616845c1898f1c5a00a4525808d08a607040d88131826219120bbc00b002a177c2d0810b88ae042c31e410f8a62175459640b3810202cc3d0808f021e03a20a4c4b500c616ec4ef8c0f02b6051e49b88e4821f001c05c819307f22af4300826104dd03a60f2880c8173011402a80308167023c6c687a100aa177c2d088c3101a01140748051006204a40a8806d09a20fe4300868d0c6d024e17b80c7038e06340c5831a806303a4018408d9cd614c471682451705020e04b8d05017101c609f80b304f6060202bc8b1105100d60a480148017002c01a832b011a094417182f1033e001a01ac00b027e00540c8800705e2020c01a81f311da0e5c049811100fa059429d810f027e0bc432e81650032073c02b4035802a06440038c0100160cc4178813f02ee00d40eb838702220594151801904c2015e10f8d191b762b1a01ac00b027e0bc40bb801501062e0433d827900160bc409f8177066200d40b28195133a11a4513854c806b002c12c801505e20cc409f809f02ee2e0427b8035022205f41b887ad0f3a1e9436a83c713720c5c24c4035828e002c12c804706620bc409f8015012e11bc02b8071032a12c401a4195802a0dc43d681c90f4901c63bb865f05262b5202bc46f0032051c12c804705e204fc2a88d6f144e015c3bb8661048e08040388ce50392333a0c8c00b002a06540418190833f00542d0800b027e0e5c1608287028e05943038518810730040414195827e065414381470165065649e8176832327245c04189810200520c0c07d032e0e520bec1110435020e09f8415010505de03e8167805e0e520a2c4e70ad502ce09f803e801702cc0028015011e002c600814482c708d407b41458102112c0a0879f091e0114028806d0289002e00a8c01011e12cc00a8163000e02040054163814e25fc515839f0cce13444d88486828b06fc0c2410b8c0e05a2075cc01002902961e880a90149033e303802c80a3011402840b3802a03ac06780eb002a17ac0478167041e060467e836b131225b441388370b2605143b2846902c60b7c17380b309ce13845138abd0216195a0b3c01501d62c4c3fa41498b42001a067c0cf127a001a075c015010203aa0a2c0cf0b26165c2d2808705da209a075c08f002a03ac077413b85ee071407f822302ca2eac4a740ef88962032075c11b008a05041a981d90686025c0a9806d037e1dec07781848183046c022821900d708fc3bd40399186203408d8045131e2e0c3438e2d040e082c108839f074219e446280bb0ef603bc039806b0d8200e2052c235004d0206040886d041608446028c15118a02246aa4099980a0222045c9c90f3d020626e85e90d1d01a610f800e80af042c0a38533039d002e25981f900aa05040ee80cf06de15ac2a580d916d20f040a38019008a002c0be405186a600e60ec8096806307641a9825d0309005602b8015182e00c400a805718121ec401c80eb020e261447381cd012d)) (q (ReplayFast.packedGroup 6 0x2c00182dd17622212001c00f011e0624075803b0006013401a4003801e1eac01d80eb011e04243ff80370016062403e8003002a2974268804d110a006c312805501aa011a02ac08f005e06140bf807302a61de2023c2f708aa24941058046809b01f43588272808f031c0ed8bcb09fa04ba01dc00f001600540338816806f003c0c4808f00fa03ac017827702e500ae01786b1083a01f41ca400f801e00545d8800a8037005400585a10bbe19d407585530c1a298c0db8ada801f001c075800b002a047c045800f0966006c23485bb00c600dc3c183c5073e0ea41d8803b0056107c1cd80e5025614ac270858f02b2075404b8549010601b427b84cd15ba0a3c5c0402b8aa6165c49182071ab2093200dc01b001e002c07580150102058401580451bc500ce00a87f502f2002a015c1dd01b1006e00784b301d6001c08f832f003616ec03180ad181e051c3c1401b801e00cc244808b000e00541e881ed00361e1419780330242002c00a80a9012a02044dc833705621a544e0401b802a00cc24483d103da0cbc2598827040602dc150823100360fd4267816c8037002c00a85a5096619d41e380950afa184c080895f073e05bc0fc400f8016022c00382cd001e006c0158047000a0b32023c82f00161fd4489880d01d6062402d402b8b7611a41eb80eb023e27d401d800b002a165c2a9867500562c941b08c670c0e184c32d85d50d0e159c07c84c10842292a01dc015001603ac040806700b6203200dc00b01160b3400280070116003c00d83130b7612c423480eb023e20bc01d823501a218940c48141008a190c035403b801619d400a85530b2e011c1f8839f1246159c2ea85db0bd2196c3038c670afe1a5c0fa8503007607f200dc00b059a001400a89f50b2e154c2dd84b108d2002c075811f01020504033880d008a14fc00d83c50b02088c1948643022e046c1ce401b89622f3c1f8850d11d5003e0458007001e006c02a800b059a00542a980050099006e04d83f5094e002c33a801b00562c941b084f718ce128430380f51b5a03da00dc0eb023e026c00582cd01a2189400a801b010201a402283430b1e054c0a78097073a11bc036884a8137010c0688069894e03ac00a8081008a218c251405587ea0f4400582cd04b6015401583610bc1015600582cd07ea1fd417b836d03890136413882f0fea0f1c19b80ff014d006e3fa8dbb00a9003e04580eb000e047c00d800f056608d407583f500160b3408f8015094e001402680d1010218940a080450c861dec0738240801f0c4c00582cd0cea00542a98597001e034419a825b000a209c04083370b320f1c30a8613079229742f480690a06040440980a311ae1f32034c3c713de1e2424c847901fa0dca007c069002a002c16680430cea03ac25384a3093e03d427b850d194203440028081008a026c29f80d50252003a034c0430a8a14f424f81308037022c003801b0eca01a415984a7028a003c270828280d3001c045801b046a03ac08f804d81d60054068808100c2133c077401b80160b34075811f0cea00542a98597008601a400d825b000a209c04083c713720cdc15886070c260f2452e85d50bd2197422683e1009a0404156401b801603ac25381450036128c24f84f70a1a1a5c007860704c2073c23782631aa101a6005804301d6047c33a806902630054068800b0aa60b34075825b000a209c04089b9066e0184111860701df170415f40d180160b3400a800506e203ba034c0eb0016129c00d849f09ee14ec28686970c0e19740e78068814f126434a8ba28117001c35880eb002a02041214087801605e400a407f879e172a02ac58f00c1014611d80068083258c005402385c6105419288b706860e3c0d081e1099a03440af40138362070429381308017022c0058c09011600540758013001601040868007004600bc163836b035206ac0d28207012e356c6e481fe80470434003837900460b8c0a640418016005400980eb011601540178379008206ac0d2809706560dac10380230d8217040b883448083004c19580150016022c00980eb00aa0dac1038633005e0de4171802302360144036829f052a099c2ff8435085a010442581de80a303ac00a800b00260de402880238bbe16844e487f31bc6031c22a89890416021c03f83dd03622c2c545867d0046029a043c49b010e070422e8bcb029604b2043c727010d0156003810703ca05440d481ab034a025c088816509ee14bc226832b034a06ac04b8111083a041c32e821f039e0594017837902ea015440a825903a2049c0238811027620620a8c41d020e059a086c02f020e10741c8408b8312022a085c1110cb1022e0758013002a04340858107000e02e4171808b029b00bc0a4838e821b002c00980eb005e005408687ab021e07943cf814902520d0c1a0815504ce34620a4c02f04c9043e06a88d1091d04361988012821700bc171839081c30b1c0d581a5157d02f61ee867c813f00bc04f40b9833a02ce01785fa814b00bc1718204814306ac050408d832e0cac4e5814c810f212469586d880ef0bc402ac107032e07341ca803f0346028201cc7a51b761fe2018c2f1020e0e5a015c0050f39004e075801280530f6438e4027824e18a2009c029000a00a400580150056000c0098027000e165c04385930062058c3ce4031800e) (ReplayFast.packedGroup 6 0x1eac06d803b110a258c18588c70bce0be43ff80478212205a01dc061006300c400784db0066018c0708c1700762814003403b802a0cc400482f1020e073428f4031801e00960058020801f0094007803b00fa034c01880e880770164007c00f00fa006400385e712c61a2403880808033002c05a84690d621754513808700d2153441f89630031003e00a8047000e166c1bc807f0cea183453186970336003c2ea84b8801f039403f803300b600ec007806e808f015405a403186561ac44ff4025804a03840048047032e00c400385e7012d0206005867b102d00c6040819d00160cc403182f10ffe205c01880c9126e0da43bc80e30271011e0ce808f008e001a04bc00b153d011e00a859b0bce00cc198806305ae147c1608287030e011a047c19d07bd0176323810b012d0166017803305c60394195824b04620284163404783de0052012c00b004a1eac075804c804b00543d580eb0ffe0bdc02c88171c7219ec468892906ce2e74722802509b203443d3822503ee26a44e98047067901663d580eb001f005401982e301ca1bec007811b047229d200ac00b011e22dc00a4017819a03ca00ac05d00b2005c00a802980161ffa00ac00b011e096400380150bce21c200ac00b011e00a40eb813f002a08a2048c05501350176005808f00b2005c00587ff00ba08a411d80e880bb0b8c07280c100161ffc1148331015a094c111823300ba213440b84150a6d018635882f11876267202cc00b011e005c02c800b00c201c40414061802e04fc0148061013d01660058059011d01ae03e80b280b301ac02c8017001619d4041802f14420272035c01700b201ac0cb807d0016311413b888480d7065c005806b01390166005808f002e0164038807f0016020e0f8881680ff04fc12140598016023c005801700b2024403f87fe80b301f40608331096e018c06680591136020c403407f8182002c40b87ab06d22b0c03f887c812330ec00b8091016a03a2048c00b011700d4035c067010a03dc41f40178082002c00b87fe8053045405d4017802e0bdc0058029173a0c2c184802503d62f8405f819705ea205a014c00b004f00bc20a89db102d005e00582f7002e009c43e802913862e74185802503d60c0c6b98223078a02ba014c0c1001600a442983d1013a02a404885d51972001a014c2e3001621f41bc80e104b21eac00389bb03320c7411182af011602bc3258049078a0fa43038ba7025a251406c81c10a4a17541688640804f0bdc0058259000e009c30485e70f56263418588710d1e029440b402784b2001c17b800b00d617540338085107e049c01388530b4e115c067863c804f00a4537802680d7039417180c10016036404e8297045e16f4014806b057204f43bc815704e1005e00b80418016023a00bc0170202010400587ff05ee305c0cb8a010616029626880d50569010600b800b01f1005e0058137014a002c00b8067010a20fa00bc017008101be3ff83e7102d0106077809c802f005c05283d90b7a00a415e80ef01ca0b8c06c8297008217440374017814a105400b809d8016039417180f501b1005e20a862101ca0b8c06c809d052e01041cd8267002d029607e80ff019603f402a81830149032e07e80cb01ff03fc080c00b018b305c3ff80c5102d03fe0058675182e06740cb81550ffe0bdc345830b09a20b2201ac02f01ca0b8c01a40fd9876002c06580f981d61eaa07bc1970815032e07784130016030407282e301b20a7c14b8afb182e102c4c880cb07d2022a04dc09b01eb2bec14f40ef982e00ba05dc23301750116022800681d72e7424040a5982e0292074cc45000d000e12480028023004400140e784fe000a061c0c300050396136800281c30bac00140d98b1a000a06bc3b50005001600282e081a3001435d40c996be000a063c005020503061f5800281771e0400140b7800a0c3a057c623000502b62ba800281531814001409d813a000a053c0af0005028e35080028137108c001409586a2000a045c34b0005021e2f88002810b0bfc0014083842e000a040c5b5000501ae1d9800280d317dc001406785ca000a02fc3bb0005016e2b7800280ab140400140458b6e000a020c3ab000500ee1d78002806716e4001401d919a000a00ac2e30e69002e3388002800b157c001c0030016305c020803b0066002c00a801d000a0b3402f85971231007600a80330baa00ec2ef85c7003a165c2a980eb0006047c2f485db001619d40bd831300ce03a402d80550b320114166858304ad0116075804500761754001800b002a021405d82fd01ae0c34103829f052e01cc0a1401d81d600ec001800b02f61c6430384cf0076000c00580eb002a0fec41780e9008a18943c68d51022e00743bd403380820054019859700bf01a4005405b802a17a42ed85d50016000c075882700be181c4d98b3718ad00ce020803b001600cc166805b00d30154500405b802a177c00385d50b4a158c005800302f603ac38c860707f6270c3fc8227100100ce01d8005006500ee01d80eb0099015600184d909a6002c33a80150bb603042b48812809b0cac01780e0808f0324556403b801619d400a80eb005e0de4043897f02e900de01b812902fe055468c403783260fe468c4035853e01b4007401b88162b1a007c02f0df609d2001c00f0312023c075802f002a))) (q (q (ReplayFast.packedGroup 5 0xaa007c0090016009a002c005001e18cc00b80090656004471f802313b630243cf4011801e0014004808d009a2634075879e800b003c0028011002602e40088121002a166c2f38b9916ea2e740c786890e86291433386cf0e5a0c2405b820d009d004e00a84570b36136c5cc8b75173a276443385310cc606b44148beb16cd004600187f9002238fc2f3898d118e1a3c40880d509a2065c15a40118006039417180b913b6136c408868f082a175401985fa800b003c00b80150006166c1bc8011000a00c422b82c501d61e742f38b9916ea2e740c78093017a20a2008c0150b36136c0128c09173227645ba8b9d10ce26943ce8663035a015a002c011000a004c01785d5010a230c3d5879f0292043c01b4013805e0b8c072829704aa004c01a879e802719ec4688b7510ca1bd400f80bf1af9001600a801300322d1c3f9845111a223245ba8b9d1c8a219400f800501f621dc3ac4019805e00d403380850035004e00a8457005e0b8c072859b0c660de400c804b003a20640098015053e0a5c03680790ae200b409381190f1e205200ec01508ae166c1bc80350027175431e860700a6005422b859b0cfa004c294401180061e943fc80190022204200cc01505ee19ec46888c911862e645ba8b9d1c8a219406e87fb01f608940e28758802300bc17180030022019c042840b199d004631080e5053e055c0398746801f003c004800f002e001c00a810700060cc402282f1026602c408888bc801f005c0078007020e136c34785d5007e004427b8c2e801f003c0038017020e000c195804505e20e5c05580a0801f003c00c84db173a2f844fe80df03d50066003800f002e1e4c184830b041a01dc5ce80eb03d61e7c05f82f4801f00644468019002e003c01081070039009660487a4803b0154001832b008a0394053801d01ae11ca00cc017001e001c195810c801f0094003802f008a003c00c4033852e170445e4027802a000c1988007008a0bc407280a300aa092c57d80748033000c00382f10031005e00b8003001200cc003800b05e21eac0758027003100ce00a8003002e002419586330306305c01980310bce252a019c0ef02b900c607587a4802f002c60b803101f203146228197002d00c60018c17005e01bc1718265003218cc0c183948033039400380450121005e0478006801f00541788003005e015405180e5053e017c14b806d070a019412640038032002c0048015006207a425b800f00660cc403184850006005a00cc03b0016003c00c80598c661eac06d88c706161ffc33382f906561a2440b85e70045006601d800b006222140be81d7003100ee0058031001e) (ReplayFast.packedGroup 4 0x49409a897c802f00542cf879f176a04d2008c2790021004e00a804310320474041400d8006002c4294009800e00140008055027e0114053846f05020172000c005001a004c0288c4503d2005c00a80090cea166c306812100062b6c28185050bf600bc20a8b750ca6378c409872d0da21bb438080b700321fe41e38c751a5a00040824017800e005420e80550d620114053802b00120cc4072811301ce11bc125807b00e9004e00b8013001a001c002804505e2003c35880030cea258c5008bb50baa17b432c86070d2e140c00e801b0e7500764b185ed176a28044e188c70412022439d401b802a1e743fc80db1cae0cda00cc015018e089401e400d800a003400c8c4500d6005433a860d0d2e2a04500819b09ae13742838b7505b100660068017988a004e00980050016306446387ab0ffe32140234013800a002c017807d058e022c037400f8006030a006c00d000a001c17880450d6219d43458963176a10942ea86590c0e1a5c34c84c1033610da006c00f00190046005887c801b00540088007000a000c009800d10a9004e00a8011000a001c009800d8b3e005420e80550d62011405180a701ca1964073839f089a11bc1f18049012a09341958385057a08e414c800d00f5004e35880030f4a036c05388c708de0ee2008c007000a)) (q (ReplayFast.packedGroup 3 0x400183310521000e002800101da0054003859b0006001400080430012194c5ba8059023a00e4005879d0f5a231c4e183c707120262005c0151b76036c400830b13fa19b41274009802a001c2cd8003000a000400485e7131a1a240058123001e00343cf400f800a01c2006c0150cce0c2410687f313d611ec009400b800601c44084009800a01f4000813f013d001e0038005001e005400280010012000c021800d0022002c08e822c801700542cf800b0f3a200472280db078e0c2c188866b05f60834207400b9b76002c3d540118f26001c0148015027e0c24104820d061603c42cf8011078e35cc6e18769002e) (ReplayFast.packedGroup 0 0x41000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454422 : (runProg 6 (evenMask 217) (s2454422,get4 s2454422 0) p2454422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h42 h44 h58 h59 h60 h62 h64 h84 h95 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2454422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z843 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R Z2801 u126 126)⟩,⟨⟨(R u7 Z305 7),(R Z4134 u42 42),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1103,(R u122 Z2157 122),(R u57 Z3118 57)⟩,⟨Z509,(R u57 Z1250 57),Z2392,Z3491⟩,⟨Z702,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u90 90),(R u37 Z1910 37),Z2836⟩,⟨⟨(R u7 Z342 7),Z4158,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R (R Z2219 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z546,(R (R Z1388 u89 89) u95 95),Z2435,Z3610⟩,⟨(R u71 Z736 71),Z1724,(R u60 Z2658 60),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4086 u42 42),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1004 84),(R u37 (R u7 Z1973 7) 37),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u1 Z395 1),Z1182,(R u37 Z2278 37),Z3321⟩,⟨Z597,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2478,Z3689⟩,⟨Z776,Z1761,(R u37 Z2703 37),Z3967⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4114 u42 42),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1051,Z2048,Z2911⟩,⟨(R Z462 u42 42),Z1217,Z2356,Z3390⟩,⟨(R Z651 u69 69),Z1560,Z2548,Z3813⟩,⟨Z799,(R (R Z1843 u44 44) u164 164),Z2765,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z869 26),(R u101 Z1892 101),Z2807⟩,⟨⟨(R u71 Z320 71),Z4140,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1107,Z2170,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z520,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2406,Z3505⟩,⟨(R u7 Z707 7),Z1647,(R (R Z2641 u113 113) u123 123),Z3920⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4068,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1932 101),Z2843⟩,⟨(R u71 Z362 71),(R u7 Z1139 7),Z2251,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3632⟩,⟨Z758,Z1749,Z2674,Z3950⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R u84 Z1017 84),(R u101 (R u71 Z1999 71) 101),Z2890⟩,⟨(R u1 Z402 1),Z1196,(R u101 Z2304 101),Z3327⟩,⟨(R Z623 u5 5),(R (R (R Z1499 u89 89) u95 95) u125 125),Z2483,Z3742⟩,⟨Z780,(R (R Z1787 u3 3) u33 33),(R u37 Z2714 37),(R Z3971 u42 42)⟩⟩,⟨⟨⟨Z284,Z4118,Z284,Z284⟩,Z1060,Z2054,(R u57 Z2926 57)⟩,⟨Z477,Z1222,Z2368,Z3420⟩,⟨Z665,Z1566,(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨Z803,Z1848,(R u62 Z2770 62),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z884 26),(R u101 Z1899 101),Z2815⟩,⟨⟨(R u71 Z328 71),Z4146,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1119,Z2188,Z3211⟩,⟨Z526,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2414,Z3524⟩,⟨(R u7 Z716 7),(R Z1654 u95 95),(R (R Z2646 u113 113) u123 123),Z3928⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4072,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z948 84),(R u101 Z1937 101),Z2856⟩,⟨(R u71 Z367 71),(R u7 Z1148 7),Z2260,Z3310⟩,⟨Z574,(R u84 Z1437 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z765,Z1753,(R u84 Z2680 84),Z3954⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4104,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u84 Z1021 84),Z2023,Z2902⟩,⟨(R u65 Z424 65),(R Z1203 u20 20),Z2329,Z3353⟩,⟨Z629,Z1540,Z2487,Z3752⟩,⟨Z788,Z1813,(R u101 Z2742 101),Z3975⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,(R Z1075 u69 69),Z2058,(R u122 (R u121 Z2980 121) 122)⟩,⟨(R Z487 u90 90),(R u84 Z1226 84),(R Z2378 u126 126),Z3430⟩,⟨Z680,Z1572,Z2594,Z3854⟩,⟨Z809,Z1865,Z2780,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z902 84),(R u37 Z1906 37),Z2830⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,Z1125,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z538,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2424,Z3550⟩,⟨(R u7 Z723 7),Z1658,Z2650,Z3939⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4078,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,Z1957,Z2872⟩,⟨Z386,(R u71 Z1167 71),(R Z2270 u124 124),(R (R Z3316 u124 124) u126 126)⟩,⟨Z593,(R (R Z1469 u30 30) u157 157),Z2469,Z3665⟩,⟨Z772,Z1757,(R u84 Z2689 84),Z3961⟩⟩,⟨⟨⟨Z182,Z4108,Z182,Z182⟩,Z1032,Z2029,Z2907⟩,⟨(R u26 Z446 26),Z1210,(R u62 Z2343 62),Z3384⟩,⟨Z638,Z1556,(R u57 Z2499 57),Z3757⟩,⟨Z795,Z1819,(R u62 Z2755 62),Z4001⟩⟩,⟨⟨⟨Z293,Z4130,Z293,Z293⟩,Z1088,(R u57 Z2076 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z497,(R u57 (R u26 Z1242 26) 57),Z2383,Z3449⟩,⟨Z688,Z1606,Z2607,Z3898⟩,⟨(R u1 Z821 1),Z1869,Z2792,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4043,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R u101 Z1889 101),(R Z2804 u126 126)⟩,⟨⟨(R u7 Z314 7),(R Z4135 u42 42),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1104,(R u122 Z2159 122),(R u57 Z3123 57)⟩,⟨Z512,(R u57 Z1251 57),Z2394,Z3495⟩,⟨Z703,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u37 Z1911 37),Z2837⟩,⟨⟨(R u7 Z343 7),Z4161,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),(R (R Z2220 u105 105) u123 123),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z547,(R (R (R Z1389 u89 89) u95 95) u123 123),Z2439,Z3611⟩,⟨(R u71 Z740 71),Z1728,Z2659,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4088,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1006 84),(R u37 (R u7 Z1974 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u1 Z396 1),Z1184,(R u37 Z2281 37),Z3322⟩,⟨Z598,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2479,Z3697⟩,⟨Z777,Z1763,(R u37 Z2706 37),Z3968⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4115 u42 42),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1053,Z2049,(R u57 Z2923 57)⟩,⟨Z467,(R u84 Z1219 84),Z2359,Z3412⟩,⟨Z652,Z1562,Z2554,Z3816⟩,⟨Z800,(R (R Z1844 u44 44) u164 164),Z2766,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4049,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z873 26),(R u101 Z1895 101),Z2808⟩,⟨⟨(R u71 Z321 71),Z4141,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1108,Z2181,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z522,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2408,Z3506⟩,⟨(R u7 Z710 7),Z1651,(R (R Z2642 u113 113) u123 123),(R Z3922 u42 42)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4069,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z940 u3 3) u20 20),(R u101 Z1933 101),Z2847⟩,⟨(R u71 Z363 71),(R u7 Z1143 7),Z2253,Z3298⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u84 Z1425 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3633⟩,⟨Z761,Z1750,Z2676,(R Z3951 u42 42)⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,(R u84 Z1018 84),(R u101 (R u71 Z2000 71) 101),Z2893⟩,⟨(R Z410 u137 137),Z1197,(R u101 Z2311 101),Z3328⟩,⟨(R Z625 u5 5),Z1528,Z2484,Z3745⟩,⟨Z782,(R (R Z1788 u3 3) u33 33),(R u37 Z2716 37),Z3972⟩⟩,⟨⟨⟨Z285,Z4119,Z285,Z285⟩,Z1064,Z2055,(R u57 Z2927 57)⟩,⟨Z479,Z1223,Z2370,Z3424⟩,⟨(R (R Z675 u30 30) u142 142),Z1568,(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨Z804,Z1852,(R u62 Z2771 62),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u20 20),(R u101 Z1901 101),Z2817⟩,⟨⟨(R u71 Z330 71),Z4147,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1122,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3226⟩,⟨Z529,Z1341,Z2415,Z3525⟩,⟨(R u7 Z719 7),(R Z1655 u95 95),Z2647,Z3930⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4073,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z950 84),(R u101 Z1938 101),Z2859⟩,⟨(R u71 Z368 71),(R u7 Z1149 7),Z2262,(R (R Z3311 u124 124) u126 126)⟩,⟨Z577,(R (R Z1443 u90 90) u124 124),Z2463,Z3651⟩,⟨Z768,Z1754,(R u84 Z2683 84),Z3955⟩⟩,⟨⟨⟨Z178,(R Z4105 u42 42),Z178,Z178⟩,(R u84 Z1022 84),Z2025,Z2903⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1205 u20 20),(R u62 Z2332 62),Z3359⟩,⟨Z631,(R (R Z1551 u90 90) u126 126),(R u57 Z2490 57),Z3753⟩,⟨Z790,Z1814,(R (R Z2748 u113 113) u125 125),Z3976⟩⟩,⟨⟨⟨Z290,Z4123,Z290,Z290⟩,Z1076,Z2059,(R (R (R u122 (R Z2998 u90 90) 122) u124 124) u126 126)⟩,⟨(R Z491 u90 90),(R u84 Z1227 84),(R Z2379 u126 126),Z3443⟩,⟨Z682,Z1574,Z2600,Z3866⟩,⟨Z811,Z1866,Z2783,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4058,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z903 84),(R u37 Z1907 37),Z2832⟩,⟨⟨(R u7 Z339 7),Z4153,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z540,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2427,Z3551⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u60 Z2652 60),Z3941⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z997 84),Z1958,Z2875⟩,⟨Z387,(R u71 Z1171 71),(R Z2272 u124 124),Z3317⟩,⟨Z594,(R (R Z1470 u30 30) u157 157),Z2470,Z3666⟩,⟨Z773,Z1758,(R u84 Z2692 84),Z3963⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4109,(R u84 Z183 84),(R u84 Z183 84)⟩,(R Z1046 u5 5),Z2030,Z2908⟩,⟨(R u26 Z452 26),Z1212,(R u62 Z2345 62),Z3385⟩,⟨Z641,Z1557,(R u57 Z2503 57),Z3773⟩,⟨Z796,Z1828,(R u62 Z2758 62),Z4002⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4131,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1089,(R u57 Z2080 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z499,(R u57 (R u26 Z1244 26) 57),Z2385,Z3469⟩,⟨Z699,Z1614,Z2613,Z3902⟩,⟨(R u1 Z823 1),Z1870,Z2795,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4044,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z859 u89 89) u113 113),(R u101 Z1890 101),(R Z2805 u126 126)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4136 u42 42),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1105,Z2161,(R u62 Z3166 62)⟩,⟨(R Z514 u3 3),(R u57 Z1253 57),Z2401,Z3500⟩,⟨Z704,Z1643,(R (R Z2620 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4066,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 Z1913 37),Z2839⟩,⟨⟨(R u7 Z344 7),Z4164,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),(R (R Z2222 u105 105) u123 123),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z548,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2444,Z3612⟩,⟨(R u71 Z742 71),(R (R Z1734 u33 33) u42 42),(R u60 Z2661 60),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1011 84),(R u101 (R u71 Z1988 71) 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u1 Z398 1),Z1186,(R u37 Z2285 37),Z3324⟩,⟨Z599,(R (R Z1497 u95 95) u125 125),Z2480,Z3701⟩,⟨Z778,Z1765,(R u37 Z2710 37),Z3969⟩⟩,⟨⟨⟨Z189,Z4116,Z189,Z189⟩,Z1054,Z2051,(R u57 Z2924 57)⟩,⟨Z470,(R u84 Z1220 84),Z2362,Z3413⟩,⟨Z653,Z1563,Z2560,Z3817⟩,⟨Z801,Z1845,(R u62 Z2767 62),(R Z4008 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z881 26),(R u101 Z1896 101),Z2811⟩,⟨⟨(R u71 Z322 71),Z4142,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1109,Z2183,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z523,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2409,Z3517⟩,⟨(R u7 Z713 7),Z1652,(R Z2643 u113 113),Z3924⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4070 u42 42),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z945 84),(R u101 Z1934 101),Z2850⟩,⟨(R u71 Z365 71),(R u7 Z1145 7),Z2254,Z3299⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1426,(R (R Z2459 u64 64) u176 176),Z3635⟩,⟨Z762,Z1751,(R u84 Z2677 84),Z3952⟩⟩,⟨⟨⟨Z159,Z4102,Z159,Z159⟩,(R u84 Z1019 84),Z2011,Z2895⟩,⟨(R u65 Z415 65),Z1198,(R u101 Z2317 101),Z3351⟩,⟨Z626,Z1529,Z2485,Z3746⟩,⟨Z785,(R (R Z1791 u3 3) u33 33),(R u101 Z2729 101),Z3973⟩⟩,⟨⟨⟨Z287,Z4120,Z287,Z287⟩,Z1067,Z2056,(R u57 Z2928 57)⟩,⟨Z481,Z1224,Z2373,Z3425⟩,⟨(R (R Z676 u30 30) u142 142),Z1569,(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨Z806,Z1856,(R u62 Z2773 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z891 84),(R u101 (R Z1904 u69 69) 101),Z2824⟩,⟨⟨(R u71 Z331 71),Z4148,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1123,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨Z531,Z1353,Z2418,Z3545⟩,⟨(R u7 Z720 7),(R Z1656 u95 95),Z2648,Z3932⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z952 84),(R u101 Z1939 101),Z2863⟩,⟨(R u71 Z369 71),(R u71 Z1161 71),Z2264,(R (R Z3312 u124 124) u126 126)⟩,⟨Z579,Z1447,Z2467,Z3661⟩,⟨Z770,Z1755,Z2685,Z3956⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4106,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1023,Z2026,Z2904⟩,⟨Z440,Z1206,Z2333,Z3372⟩,⟨Z635,Z1554,(R u57 Z2493 57),Z3754⟩,⟨Z791,Z1817,Z2753,Z3979⟩⟩,⟨⟨⟨Z291,Z4124,Z291,Z291⟩,Z1080,Z2060,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z493,Z1228,(R Z2381 u126 126),Z3445⟩,⟨Z683,Z1577,Z2604,Z3868⟩,⟨(R u1 Z814 1),Z1867,Z2786,Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4059,Z35,Z35⟩,(R u84 Z906 84),(R u37 Z1908 37),Z2833⟩,⟨⟨(R u7 Z340 7),Z4154,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,Z2214,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z541,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2430,Z3608⟩,⟨(R Z728 u143 143),(R u101 (R u65 Z1698 65) 101),Z2653,Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1000 84),(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u1 Z389 1),(R u71 Z1174 71),(R Z2274 u124 124),Z3318⟩,⟨Z595,(R (R Z1472 u30 30) u157 157),Z2471,Z3668⟩,⟨Z774,Z1759,(R Z2694 u124 124),Z3964⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4110,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1047 u5 5),Z2031,Z2909⟩,⟨(R u26 Z454 26),(R u84 Z1213 84),(R u62 Z2349 62),Z3386⟩,⟨Z644,Z1558,(R Z2511 u33 33),Z3774⟩,⟨Z797,(R (R Z1839 u44 44) u164 164),(R u62 Z2762 62),Z4004⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4132 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1100 u30 30) u150 150),(R (R Z2086 u33 33) u42 42),(R u57 Z3116 57)⟩,⟨Z500,(R u57 (R u26 Z1245 26) 57),Z2388,Z3488⟩,⟨Z700,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3906⟩,⟨(R Z833 u145 145),(R u37 Z1875 37),Z2798,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4045,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,(R u101 Z1891 101),Z2806⟩,⟨⟨(R u71 Z319 71),(R Z4139 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1106,(R Z2165 u105 105),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z519 u3 3),(R u26 Z1296 26),Z2404,Z3501⟩,⟨Z705,Z1644,Z2626,Z3919⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u37 Z1914 37),Z2841⟩,⟨(R u71 Z361 71),(R u7 Z1137 7),Z2250,(R (R Z3262 u95 95) u123 123)⟩,⟨Z557,(R (R Z1391 u89 89) u123 123),Z2450,Z3613⟩,⟨(R u71 Z746 71),(R (R Z1737 u33 33) u42 42),(R u60 Z2664 60),Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1016 84),(R u101 (R u71 Z1997 71) 101),Z2888⟩,⟨(R u1 Z401 1),Z1191,(R u37 Z2291 37),Z3325⟩,⟨(R Z621 u5 5),(R (R Z1498 u89 89) u125 125),Z2482,Z3703⟩,⟨Z779,Z1773,(R u37 Z2712 37),Z3970⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1058,Z2053,(R u57 Z2925 57)⟩,⟨Z473,(R u84 Z1221 84),Z2366,Z3415⟩,⟨Z659,Z1565,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨Z802,Z1846,(R u62 Z2768 62),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u26 Z882 26),(R u101 Z1898 101),Z2813⟩,⟨⟨(R u71 Z327 71),Z4143,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1110,Z2185,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z525,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2411,Z3519⟩,⟨(R u7 Z714 7),(R Z1653 u95 95),(R (R Z2644 u113 113) u123 123),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z947 84),(R u101 Z1936 101),Z2855⟩,⟨(R u71 Z366 71),(R u7 Z1146 7),Z2258,Z3300⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u84 Z1428 84),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z764,Z1752,Z2679,Z3953⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4103,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u84 Z1020 84),Z2022,Z2897⟩,⟨(R u65 Z418 65),Z1202,(R (R Z2325 u105 105) u125 125),Z3352⟩,⟨Z628,Z1534,Z2486,Z3749⟩,⟨Z787,Z1799,(R u101 Z2736 101),Z3974⟩⟩,⟨⟨⟨Z288,Z4121,Z288,Z288⟩,(R Z1072 u69 69),Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z484,(R u84 Z1225 84),(R Z2376 u126 126),Z3427⟩,⟨Z679,Z1571,(R Z2590 u113 113),Z3825⟩,⟨Z808,Z1861,Z2776,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4056 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z894 84),Z1905,Z2829⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1124,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z535,Z1358,Z2420,Z3547⟩,⟨(R u7 Z722 7),(R Z1657 u95 95),(R u60 Z2649 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4075,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R u101 Z1940 101),Z2869⟩,⟨(R u71 Z370 71),(R u71 Z1165 71),Z2267,(R (R Z3313 u124 124) u126 126)⟩,⟨Z581,(R (R Z1468 u30 30) u157 157),Z2468,Z3663⟩,⟨Z771,Z1756,(R u84 Z2686 84),Z3959⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4107,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1028,Z2028,Z2906⟩,⟨(R u26 Z443 26),(R u84 Z1209 84),(R u62 Z2339 62),Z3382⟩,⟨Z637,Z1555,(R u57 Z2497 57),Z3756⟩,⟨Z794,Z1818,Z2754,Z4000⟩⟩,⟨⟨⟨Z292,Z4125,Z292,Z292⟩,Z1083,Z2061,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z496,(R u57 (R u26 Z1239 26) 57),Z2382,Z3446⟩,⟨Z687,Z1579,Z2606,Z3896⟩,⟨(R u1 Z817 1),Z1868,Z2791,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4060,(R u1 Z37 1),(R u1 Z37 1)⟩,Z909,(R u37 Z1909 37),Z2834⟩,⟨⟨(R u7 Z341 7),Z4157,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,(R (R Z2217 u105 105) u123 123),Z3245⟩,⟨Z545,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2432,Z3609⟩,⟨(R u71 Z733 71),Z1712,(R u60 Z2655 60),Z3944⟩⟩,⟨⟨⟨Z87,Z4084,Z87,Z87⟩,(R u84 Z1001 84),(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u1 Z392 1),(R Z1177 u95 95),Z2276,Z3319⟩,⟨Z596,(R (R Z1494 u89 89) u95 95),Z2476,Z3670⟩,⟨Z775,Z1760,Z2700,Z3965⟩⟩,⟨⟨⟨Z185,Z4113,Z185,Z185⟩,(R Z1049 u5 5),Z2034,Z2910⟩,⟨(R u26 Z457 26),(R u84 Z1215 84),(R Z2351 u42 42),Z3388⟩,⟨(R Z647 u69 69),Z1559,Z2541,Z3810⟩,⟨Z798,(R (R Z1842 u44 44) u164 164),(R u62 Z2764 62),Z4005⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4133 u42 42),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1102 u30 30) u150 150),Z2154,(R u57 Z3117 57)⟩,⟨Z503,(R u57 Z1248 57),Z2389,Z3489⟩,⟨Z701,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3908⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),(R Z2800 u126 126),(R Z4041 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454422 ok2454422)
