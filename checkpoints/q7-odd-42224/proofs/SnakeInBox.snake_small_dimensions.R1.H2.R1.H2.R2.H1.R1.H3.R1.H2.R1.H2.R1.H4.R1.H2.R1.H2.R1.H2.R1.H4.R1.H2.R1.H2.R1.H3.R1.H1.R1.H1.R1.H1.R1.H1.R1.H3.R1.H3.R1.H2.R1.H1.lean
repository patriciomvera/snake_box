import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2459265 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912449603) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 7315529805) (lf 974931)) (node (lf 647185) (lf 11879702699) (lf 6241869851) (lf 3285391)) (node (lf 10404368998033204142098) (lf 12819308711) (lf 141302345490593) (lf 3211615)) (node (lf 11476967587) (lf 581699) (lf 7315742763) (lf 98967589650476))) (node (node (node (lf 4630683653) (lf 15302516836) (lf 4630683653) (lf 4630683653)) (lf 58827831877675) (lf 15906480269) (lf 8523849851)) (node (lf 5436088337) (lf 4362477615) (lf 53332555767885) (lf 3195163)) (node (lf 88521223348365) (lf 4501284809600976371738) (lf 6913024035) (lf 3219847)) (node (lf 29139809902597) (lf 97926681079912863791333380) (lf 59930565189677) (lf 12080144436))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 26941055082509) (lf 6510223433) (lf 141304224653533)) (node (lf 1946329107) (lf 97318390276241) (lf 139103053766813) (lf 3309867)) (node (lf 35736342749213) (lf 11732417495893935505438) (lf 55531914428452) (lf 17046683655)) (node (lf 99517413531813) (lf 43985364631620) (lf 139104127590605) (lf 13893058618))) (node (node (lf 1155085) (lf 792728653582860428) (lf 46734814781461) (lf 140754602934462)) (node (lf 10470203524) (lf 12148170915) (lf 17114603743) (lf 3195211)) (node (lf 106113677893777) (lf 4362584112) (lf 1071984270166999238) (lf 139648446742556)) (node (lf 56627600613411) (lf 745539) (lf 140203773452463) (lf 138551351017536)))) (node (node (node (node (lf 1335429) (lf 13422420040) (lf 1335429) (lf 1335429)) (lf 26391030841352) (lf 5167947789) (lf 1007667)) (node (lf 647215) (lf 11745452199) (lf 14832853203) (lf 3178761)) (node (lf 14631256219) (lf 104465954128038) (lf 141302345375905) (lf 3342687)) (node (lf 15235113123) (lf 1630403) (lf 16040960235) (lf 13087637548))) (node (node (node (lf 10000343173) (lf 16913129596) (lf 10000343173) (lf 10000343173)) (lf 96218878664867) (lf 647239) (lf 8523833451)) (node (lf 10805715085) (lf 35737416605713) (lf 53332555702301) (lf 3178785)) (node (lf 720662262378037388) (lf 104466155454634) (lf 15369789603) (lf 12080021511)) (node (lf 55528894341157) (lf 125907840311429) (lf 7315693613) (lf 13893009460))) (node (node (node (lf 2751602697) (lf 139653412798566) (lf 2751602697) (lf 2751602697)) (lf 3984712917445207425036) (lf 101553310987325458780586000) (lf 16980476124)) (node (lf 46731190509587) (lf 797232803100295312) (lf 139103053652125) (lf 3277119)) (node (lf 53330676293663) (lf 106115691405487) (lf 1062977070778040516) (lf 102265050841116)) (node (lf 125906229469349) (lf 110514274869385) (lf 1135037413930598604) (lf 126456320278586))) (node (node (lf 9887797121270329483268) (lf 1062944631225090188) (lf 46734747664404) (lf 141304359002305)) (node (lf 2147647496) (lf 1482805) (lf 53332690051153) (lf 3342667)) (node (lf 105563922071696) (lf 141300197744817) (lf 1071983720075411622) (lf 105564391079976)) (node (lf 11342766243) (lf 1679555) (lf 1144045712428351662) (lf 647235)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 8560118009301034123428) (lf 14027432133) (lf 549504032302579762)) (node (lf 1695919) (lf 16040583343) (lf 999920078253867162) (lf 3244301)) (node (lf 3394345040695296950284) (lf 106115288703145) (lf 9445746397716005126304) (lf 3178861)) (node (lf 29139809902627) (lf 46734412161093) (lf 16040943787) (lf 11543412780))) (node (node (node (lf 11074117765) (lf 15301640276) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 1695943) (lf 8255135803)) (node (lf 11879587985) (lf 4362477609) (lf 68725718556701) (lf 3227941)) (node (lf 990879889489035404) (lf 1564735) (lf 8634112179769926238370) (lf 13422362631)) (node (lf 88255274378863047984037892) (lf 12027628456416746422278) (lf 68726792429645) (lf 126455917625396))) (node (node (lf 79791760605864921497911300) (lf 97318390292621) (lf 123709085524113) (lf 572024230805094494)) (node (lf 5704491029) (lf 1466419) (lf 69825498701915) (lf 3195205)) (node (lf 35736342732817) (lf 140200686117039) (lf 1062975421309026468) (lf 109961632350236)) (node (lf 125905692565637) (lf 8560226109437932765320) (lf 8523735147) (lf 13087801408))) (node (node (lf 95118293082253) (lf 3288719399) (lf 1728711) (lf 141304291885248)) (node (lf 2147647496) (lf 29140413874196) (lf 53332622934096) (lf 3293521)) (node (lf 2617548835) (lf 869299194036617376) (lf 128108474212521) (lf 11274936360)) (node (lf 15503532199) (lf 1925327) (lf 7315529777) (lf 688195)))) (node (node (node (node (lf 1409392645) (lf 1695828) (lf 1409392645) (lf 1409392645)) (lf 8560118009301034107016) (lf 15906480325) (lf 15168323762)) (node (lf 2214731785) (lf 35737416622125) (lf 53332555816989) (lf 3244303)) (node (lf 88521223397517) (lf 549473243359494186) (lf 6913040483) (lf 3309935)) (node (lf 55528894275619) (lf 55530236715013) (lf 7315742821) (lf 138550008840236))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 1053944579064422562) (lf 53331750395977) (lf 8389607532)) (node (lf 1812111379) (lf 97318524526761) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 6375858207) (lf 69823350956079) (lf 55531981545509) (lf 15033171975)) (node (lf 125905424130211) (lf 1646665) (lf 110016824868412175078228012) (lf 12482797626))) (node (node (lf 110512261177481) (lf 130303739125901) (lf 6107603027) (lf 572022031244836926)) (node (lf 29139004465157) (lf 3959840803) (lf 12913153249393756454942) (lf 3211591)) (node (lf 6509830161) (lf 17114325167) (lf 531485236082262086) (lf 123155772080156)) (node (lf 8412490009117514285188) (lf 745549) (lf 8523735087) (lf 12885590080))) (node (node (lf 918820095555379332) (lf 7449468971) (lf 15034163400) (lf 3187075)) (node (lf 50031738724379) (lf 828761849185206420) (lf 53332488618016) (lf 3195229)) (node (lf 2886000675) (lf 9445602264933327044768) (lf 128108407095464) (lf 125355600674856)) (node (lf 1035923583082487970) (lf 1053962173398220994) (lf 7382630448) (lf 15301640259))))) (node (node (node (node (node (lf 548869) (lf 16913031292) (lf 548869) (lf 548869)) (lf 26940786647049) (lf 5436448781) (lf 974899)) (node (lf 253959) (lf 11879702695) (lf 6376087579) (lf 3293443)) (node (lf 10404369013426501148690) (lf 1564857) (lf 141302345474265) (lf 3244383)) (node (lf 12013838499) (lf 680003) (lf 7449960547) (lf 102266124582956))) (node (node (node (lf 4630814725) (lf 15435874383) (lf 4630814725) (lf 4630814725)) (lf 58827831861283) (lf 8707854109071898083468) (lf 8389615723)) (node (lf 5436219409) (lf 35737416605737) (lf 68725987057749) (lf 3244315)) (node (lf 121506840682645) (lf 105015911211163) (lf 106993846205060452603936802) (lf 10469212167)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 68726792478765) (lf 13087703092))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 59926672416805) (lf 53331750363153) (lf 140754468831452)) (node (lf 3556941843) (lf 106114751766673) (lf 139103322218701) (lf 3178801)) (node (lf 53328528793629) (lf 11732696719620923834398) (lf 59380406452260) (lf 92369446043676)) (node (lf 95119098552453) (lf 40136872591368) (lf 139104127590573) (lf 12482936890))) (node (node (lf 24740957888517) (lf 1062946280693907620) (lf 51132995510293) (lf 1153061708313116862)) (node (lf 12080873621) (lf 1532083) (lf 17114587355) (lf 3244363)) (node (lf 123705863938193) (lf 4362584096) (lf 1071984270166999206) (lf 94569274638376)) (node (lf 56628003282983) (lf 876635) (lf 1144045712696983758) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 13893173320) (lf 1597573) (lf 1597573)) (lf 26391030824968) (lf 7315628109) (lf 811091)) (node (lf 9961593105864873607174) (lf 12819226795) (lf 14832853147) (lf 3211529)) (node (lf 1286173) (lf 12953526453) (lf 9445746397716005191888) (lf 3162467)) (node (lf 8338730055520019054755) (lf 1728707) (lf 15906726115) (lf 109962706092076))) (node (node (node (lf 11074084997) (lf 17046683727) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 778319) (lf 8523833435)) (node (lf 11879456909) (lf 4362477613) (lf 68725987057693) (lf 3211553)) (node (lf 990879889489084564) (lf 104466155454618) (lf 15772475619) (lf 12482723847)) (node (lf 55528357404677) (lf 918844288368394372) (lf 8389501005) (lf 12080283700))) (node (node (node (lf 4899086345) (lf 139654889193596) (lf 4899086345) (lf 4899086345)) (lf 486415151055323148) (lf 123709085556937) (lf 140754468831452)) (node (lf 46732801122323) (lf 864788446912544912) (lf 1135030266232520908) (lf 3309887)) (node (lf 2214830097) (lf 140200686117051) (lf 1062977070778040484) (lf 105563585773596)) (node (lf 125905424130181) (lf 128107668971721) (lf 1067481769849749676) (lf 138550948364346))) (node (node (lf 9887797121271134789636) (lf 1062946280693858444) (lf 50583239688212) (lf 141304358772929)) (node (lf 262164) (lf 3557179428) (lf 53332690051105) (lf 3178833)) (node (lf 123156108116112) (lf 141300197744801) (lf 128108608659657) (lf 11274838056)) (node (lf 127004935774371) (lf 1794253) (lf 7449976913) (lf 1695811)))) (node (node (node (node (lf 1409359877) (lf 138551887888456) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 14832771277) (lf 1859795)) (node (lf 13825851536) (lf 8781505959783715651750) (lf 1810525) (lf 3326221)) (node (lf 414348759850500116) (lf 105565532881064) (lf 9445746397715736690848) (lf 3244397)) (node (lf 55528088969251) (lf 55530505183301) (lf 15772442795) (lf 123156845821996))) (node (node (node (lf 13221601413) (lf 15435874388) (lf 13221601413) (lf 13221601413)) (lf 129205167022243) (lf 1827023) (lf 2072701)) (node (lf 14027071633) (lf 3288670225) (lf 68725718491165) (lf 3309861)) (node (lf 2214846491) (lf 35738356244527) (lf 1876069) (lf 647175)) (node (lf 88255274414894044026257412) (lf 12027736546106338197510) (lf 68726792429613) (lf 138550545711156))) (node (node (lf 92918464454789) (lf 130304007577771) (lf 1008921229322191048) (lf 572024230805094462)) (node (lf 3556941829) (lf 3959857203) (lf 53332690034719) (lf 3227973)) (node (lf 53328528777233) (lf 12819325103) (lf 1062977070777794724) (lf 10469629980)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 7449960495) (lf 109964048269376))) (node (node (lf 112710479126669) (lf 4228259887) (lf 1827015) (lf 141304291655872)) (node (lf 1269787) (lf 3557064724) (lf 53332622934048) (lf 3342673)) (node (lf 2885984291) (lf 1153027620231119024) (lf 128108541542600) (lf 13892911144)) (node (lf 11745419427) (lf 1794243) (lf 7382859856) (lf 1597524)))) (node (node (node (node (lf 2483134469) (lf 15033172047) (lf 2483134469) (lf 2483134469)) (lf 1400875) (lf 13758931085) (lf 1040503)) (node (lf 3288473609) (lf 3288719405) (lf 68725718605909) (lf 3260687)) (node (lf 121506840682651) (lf 549473243359494170) (lf 7181475939) (lf 3342703)) (node (lf 29140078370853) (lf 55531042086981) (lf 8389501035) (lf 139649520484396))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417261) (lf 5436448841) (lf 8389607516)) (node (lf 5570207763) (lf 106114751783085) (lf 105181121531399715324264476) (lf 3326247)) (node (lf 423372451981025306) (lf 69823350956063) (lf 59930162274341) (lf 15301640199)) (node (lf 99517413499043) (lf 44535120453701) (lf 139104127639781) (lf 13087752250))) (node (node (lf 92368641532036) (lf 97318390243469) (lf 5704933395) (lf 140203773386943)) (node (lf 46732801187861) (lf 3959840787) (lf 12913288357382577569822) (lf 3227975)) (node (lf 6510092321) (lf 1144019871287689390) (lf 531485236082262054) (lf 125354795368476)) (node (lf 8412526040113757855876) (lf 876621) (lf 69826438291503) (lf 123158187999296))) (node (node (lf 918828891648401540) (lf 4228243495) (lf 1794139) (lf 3195139)) (node (lf 50031738740763) (lf 99517749035156) (lf 141302345490653) (lf 3277149)) (node (lf 3422871587) (lf 1153027619828400288) (lf 1925227) (lf 126455112319016)) (node (lf 1384489) (lf 1679437) (lf 7248412720) (lf 15302418532))))) (node (node (node (node (node (lf 286739) (lf 17046683715) (lf 286739) (lf 286739)) (lf 26391030841380) (lf 6241755205) (lf 1007715)) (node (lf 385055) (lf 12819243183) (lf 4501428942933745877018) (lf 3326211)) (node (lf 120409073885339) (lf 1515687) (lf 141302345474257) (lf 3277151)) (node (lf 15235063971) (lf 811075) (lf 7449960491) (lf 105564659515436))) (node (node (node (lf 2508919334607006007301) (lf 15436734566) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10994736874783114616866) (lf 1695823) (lf 8389615707)) (node (lf 2951695242168969035784) (lf 26941055115281) (lf 53332555767837) (lf 3277083)) (node (lf 121506840682637) (lf 102816351084699) (lf 15504023779) (lf 11274616839)) (node (lf 55528088969221) (lf 125907840344261) (lf 8389501029) (lf 109963242962996))) (node (node (node (lf 2751537157) (lf 139653278580836) (lf 2751537157) (lf 2751537157)) (lf 216197523944275980) (lf 5436416017) (lf 17181941996)) (node (lf 5704425491) (lf 106114751733905) (lf 123709890863261) (lf 3162431)) (node (lf 4362346527) (lf 11732696719070832476190) (lf 130307497681093) (lf 94568469331996)) (node (lf 125905692598437) (lf 43985364631560) (lf 130307497500845) (lf 123157785346106))) (node (node (lf 42334217805837) (lf 8707655931444491223180) (lf 50583239802948) (lf 140203706269886)) (node (lf 12080816260) (lf 1466531) (lf 1144037465621479630) (lf 3260747)) (node (lf 123708011454621) (lf 35738289045536) (lf 1044962122311188646) (lf 98967321215016)) (node (lf 10846892702916925472774) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 13422362691)))) (node (node (node (node (lf 1597603) (lf 13422461000) (lf 1597603) (lf 1597603)) (lf 97318121824421) (lf 7315496973) (lf 811059)) (node (lf 1433745) (lf 16040452267) (lf 14967070875) (lf 3227913)) (node (lf 18143888236565) (lf 12416622761) (lf 8302034753247350751392) (lf 3228003)) (node (lf 1351717) (lf 1859779) (lf 15906726059) (lf 11543371820))) (node (node (node (lf 13221568645) (lf 17047347326) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 909391) (lf 8523833403)) (node (lf 10805715081) (lf 3288702993) (lf 68725718556749) (lf 3326241)) (node (lf 990879889489084556) (lf 104466155389082) (lf 15504007331) (lf 12885426183)) (node (lf 55528894275589) (lf 1026932878448541828) (lf 8389500973) (lf 123157382692916))) (node (node (lf 40134926016521) (lf 486415151055273996) (lf 114912724066449) (lf 2089087)) (node (lf 1946329093) (lf 864788446912512144) (lf 1008927827197264028) (lf 3350935)) (node (lf 4362346525) (lf 12953575599) (lf 8707908163813707907236) (lf 10469531676)) (node (lf 99517413499013) (lf 8560262142083443769540) (lf 1957999) (lf 139650460008506))) (node (node (lf 86321394720901) (lf 1433647) (lf 1777875) (lf 141304224555201)) (node (lf 163848) (lf 3557179412) (lf 53332689952801) (lf 3211601)) (node (lf 123158188531856) (lf 141300197695665) (lf 128108608659625) (lf 13087604776)) (node (lf 11745435815) (lf 1925325) (lf 7449976881) (lf 1597519)))) (node (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 8560118005452542083208) (lf 15906513101) (lf 1859763)) (node (lf 1187857) (lf 1450033) (lf 53332555817045) (lf 3162383)) (node (lf 414348759850500108) (lf 1531963) (lf 9445746396616225063072) (lf 3211631)) (node (lf 29140078338083) (lf 55531042054213) (lf 1071986469458690218) (lf 125355869110316))) (node (node (node (lf 11074183301) (lf 16912449620) (lf 11074183301) (lf 11074183301)) (lf 1053937981860438178) (lf 1958095) (lf 68727732019293)) (node (lf 14027202705) (lf 4362477585) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 4228128799) (lf 35738356244511) (lf 59930162520133) (lf 1695751)) (node (lf 95119098552483) (lf 15503794375) (lf 59930162339885) (lf 139650057355316))) (node (node (lf 110510650499205) (lf 95119232770189) (lf 941365585509941392) (lf 572024230804963390)) (node (lf 5704425477) (lf 3557187619) (lf 69825498701855) (lf 3293509)) (node (lf 53330676293661) (lf 17114325179) (lf 1892455) (lf 13892812828)) (node (lf 6641602578041397330052) (lf 647245) (lf 8523735143) (lf 12885549120))) (node (node (lf 95118293049477) (lf 7449485359) (lf 122060287918278) (lf 141304157438144)) (node (lf 32437673631771) (lf 101167217918116) (lf 436900847076114464) (lf 3227987)) (node (lf 3422855203) (lf 1153027620231119008) (lf 128108541542568) (lf 11274977320)) (node (lf 15503515811) (lf 1925315) (lf 7382859824) (lf 15033172035)))) (node (node (node (node (lf 4630618117) (lf 15034081376) (lf 4630618117) (lf 4630618117)) (lf 32438747504683) (lf 15906611405) (lf 974951)) (node (lf 5435957257) (lf 35737416622121) (lf 51133398294557) (lf 3293455)) (node (lf 86322065875085) (lf 549473243359428634) (lf 6778806307) (lf 3252619)) (node (lf 24741763391493) (lf 55531042021381) (lf 7315742765) (lf 102266661453876))) (node (node (node (lf 73735) (lf 138553498501216) (lf 73735) (lf 73735)) (lf 26941055131685) (lf 6510223437) (lf 68727664902236)) (node (lf 369322658980069395) (lf 106114751783081) (lf 139103322218715) (lf 3162411)) (node (lf 1318945) (lf 69823216705583) (lf 59380406698052) (lf 15435874311)) (node (lf 125905692565667) (lf 40136939708425) (lf 130307900350637) (lf 109963645616186))) (node (node (lf 109960827576452) (lf 130304007577765) (lf 12470404363979179180050) (lf 140754603065566)) (node (lf 46732801122309) (lf 1482931) (lf 15101321435) (lf 3342663)) (node (lf 53330676293649) (lf 1581121) (lf 531481387455791142) (lf 126454307012636)) (node (lf 1368103) (lf 745551) (lf 110621361574202983892762670) (lf 125357211287616))) (node (node (lf 253969) (lf 7449468967) (lf 6376104027) (lf 3227907)) (node (lf 50031738707987) (lf 101167217803412) (lf 123710025212065) (lf 3293533)) (node (lf 3615787041520735256611) (lf 1597507) (lf 7449976939) (lf 138549740404776)) (node (lf 26940786663461) (lf 5436448837) (lf 1007735) (lf 15435874371))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542538801160) (lf 7315497029) (lf 1007699)) (node (lf 647199) (lf 16040468655) (lf 14967087323) (lf 3350935)) (node (lf 14631010459) (lf 1466535) (lf 141302345441441) (lf 3318163)) (node (lf 11476983971) (lf 1614019) (lf 4501501009324950700074) (lf 11543273516))) (node (node (node (lf 9463472261) (lf 16912449615) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318601250) (lf 663631) (lf 8389615675)) (node (lf 9731940489) (lf 3288703017) (lf 68725987057741) (lf 3326235)) (node (lf 121506572181645) (lf 855786745484361882) (lf 15772459235) (lf 11543085063)) (node (lf 29140078338053) (lf 125907571875973) (lf 7315693645) (lf 12080242740))) (node (node (node (lf 4899020805) (lf 138553901154406) (lf 4899020805) (lf 4899020805)) (lf 486415151055323172) (lf 6510223377) (lf 17181941980)) (node (lf 29139004465171) (lf 864788446912544936) (lf 139103322218653) (lf 3211583)) (node (lf 6509830175) (lf 12953575611) (lf 130307766132933) (lf 98966515908636)) (node (lf 99517145063557) (lf 43985364615176) (lf 139104127393965) (lf 125356808634426))) (node (node (lf 9887797112474236461060) (lf 1062946280693907596) (lf 50583239802900) (lf 141304359002337)) (node (lf 2214764553) (lf 12550824099) (lf 1843297) (lf 3293515)) (node (lf 123708011454609) (lf 4362469408) (lf 1071984270166769830) (lf 102265856147496)) (node (lf 10847144907794593103878) (lf 1695949) (lf 1144045712696787118) (lf 13423370312)))) (node (node (node (node (lf 13020446852) (lf 123158724870216) (lf 13020446852) (lf 13020446852)) (lf 6789194545579406164104) (lf 3984911095072614285324) (lf 679987)) (node (lf 1695889) (lf 16040452263) (lf 14698569883) (lf 3178765)) (node (lf 51129505521685) (lf 12953526441) (lf 9445746397716005191840) (lf 3309923)) (node (lf 24741763391523) (lf 1613893) (lf 16040943843) (lf 13892943916))) (node (node (node (lf 10000375941) (lf 15033172052) (lf 10000375941) (lf 10000375941)) (lf 129204227498147) (lf 1712335) (lf 8255266875)) (node (lf 11879456905) (lf 35737416572945) (lf 51132995575837) (lf 3178789)) (node (lf 990878240020267148) (lf 102816283967642) (lf 15772442787) (lf 1597447)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 7315497005) (lf 125356405981236))) (node (node (lf 4899282953) (lf 97318390292645) (lf 123709085556881) (lf 69826438225983)) (node (lf 3557007381) (lf 864788446778294416) (lf 1826911) (lf 3178821)) (node (lf 6509830173) (lf 17114341567) (lf 1044961022799544484) (lf 13087506460)) (node (lf 125906229502117) (lf 7969930299079227113608) (lf 7449960551) (lf 12885450816))) (node (node (lf 95117487743109) (lf 3288719403) (lf 1827033) (lf 141304291885280)) (node (lf 262152) (lf 29140413874196) (lf 53332555735073) (lf 3244369)) (node (lf 1335331) (lf 141300197695649) (lf 128108608430249) (lf 109962437656616)) (node (lf 127005338443943) (lf 1794255) (lf 7449747505) (lf 1695939)))) (node (node (node (node (lf 4630585349) (lf 688207) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034123400) (lf 14832738501) (lf 1728691)) (node (lf 1140957193) (lf 26941189365801) (lf 68725987057755) (lf 3211535)) (node (lf 88521223397525) (lf 279255615845777434) (lf 1859683) (lf 3285391)) (node (lf 55528357404707) (lf 46734143692805) (lf 1941613) (lf 126455380754476))) (node (node (node (lf 13221666949) (lf 17046683732) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430763) (lf 1712209) (lf 68727664902236)) (node (lf 7674638256168252833928) (lf 91880723694654925561987088) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 6375612447) (lf 69823350956091) (lf 59930162520101) (lf 688135)) (node (lf 99517145063587) (lf 1035941177416278210) (lf 68726792233005) (lf 105565599039546))) (node (node (lf 110512261111941) (lf 130303739125925) (lf 1728595) (lf 572024230268092478)) (node (lf 5704687637) (lf 3557187603) (lf 69825364451359) (lf 3342661)) (node (lf 4362346513) (lf 140200551866543) (lf 61029808365607) (lf 10469670940)) (node (lf 8412526040113757855906) (lf 630851) (lf 7449927727) (lf 13893107776))) (node (node (lf 112711552966797) (lf 4228243499) (lf 15101272265) (lf 3162371)) (node (lf 32437539397651) (lf 101167217918100) (lf 53332622835744) (lf 3178845)) (node (lf 6644080675) (lf 1153027620231053472) (lf 128108541313192) (lf 123156577386536)) (node (lf 15503581351) (lf 1925339) (lf 60480387940400) (lf 15033983072)))) (node (node (node (node (lf 2483200005) (lf 15301640271) (lf 2483200005) (lf 2483200005)) (lf 32438613270563) (lf 14832738445) (lf 8523800679)) (node (lf 3288604689) (lf 3288719401) (lf 68725718605853) (lf 3326223)) (node (lf 121506572230805) (lf 549471593488007194) (lf 7181492323) (lf 3187075)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 68726792478821) (lf 105565196386356))) (node (node (node (lf 319495) (lf 139653010145376) (lf 319495) (lf 319495)) (lf 59926403964965) (lf 5436448785) (lf 8389492828)) (node (lf 1220629) (lf 106114751766697) (lf 123709890977949) (lf 3195179)) (node (lf 2214846493) (lf 69823216705567) (lf 59380406698020) (lf 16912449543)) (node (lf 125906229436579) (lf 44535120437257) (lf 139104127639725) (lf 12482895930))) (node (node (lf 109962438189188) (lf 130303739076749) (lf 1794259) (lf 140754603065534)) (node (lf 99516339626117) (lf 12550840499) (lf 140202833862875) (lf 3162443)) (node (lf 87046201075363972919820304) (lf 35738356162593) (lf 531485236082032678) (lf 138548935098396)) (node (lf 25841275035683) (lf 876623) (lf 140203773485287) (lf 126456722931776))) (node (node (lf 385041) (lf 7449600047) (lf 6241869907) (lf 3252619)) (node (lf 10404224882845128286226) (lf 12819308723) (lf 141302345490641) (lf 3162463)) (node (lf 11208532131) (lf 565315) (lf 7315742819) (lf 139649252048936)) (node (lf 22542605918217) (lf 6241787981) (lf 974947) (lf 15436636262))))))
set_option maxRecDepth 524288 in
private def p2459265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28cc4734a4b81ae292625889d69463035c3eb8a1305d228c4523c86d0f6d28c61a9809300e228c4522c131148700d40724677800e06c433b871f0d5d290625188ba947f14fc51ec60d05dd28ee0c689a8941b1f5c3ea87cf0e5a128c4d886070c6e165c2cd85ab04d2282c1158a0d0ed1239e4738131025a0984082858d01ca0fe40148a39882a02da465c26304d608b403a800e84a3094403a88ca946f040418f4a35845a0ca2519c07504b2232e465832891cf239c13046a3845e062a33fc101000e19fc3514a31825a28be1918260945b107420f82669457124c31d4a2989c21992513c0db13ad285e21287350fd620b43b980d7142e286a512c5ab1415288e24988ba94430b8c50fc231065128760c682ea9437188431b4a199362181c31b8a178b56166c5054a1581ae26a2509c4931423035c4eb4a0f857228361608092941726a423381a10322116c22c885c94131184232490f921e022a503c5250ad1243e34a871f0d511c5e487808a8d371c5c34d4a0584d6165c31b4a03883a132a500c437075e0f424ffc48b06550eb61c383ac93fb0d2c1bb49fb827a0dda4fcc8cf01260aec1bb44618c1611842a0454d838a14942a649f7892627624fac4350862159a4f9c1ed061127c619889ef8b9a194a4f6c489090e11d24a4c61b129122162e6888493d70d3404949e98352066c3bc49e7858a22ba4f2c5ad0c7d278e31d89e18c0e11924efc2c5012527761fb84ca93b711042fd487991d621e2485c05712152766310863a93af23ac17649d586aa19824e9c591046927461ca8958939f06d41168260939b08b40c549cb80b2085a4e4c6210ca9271e38f8677000d1b4e38e86d2938b15ac2b0468d8e3a1a324e1c0db134f269c17649c18c4e26fe255863a937b0c4417e46e98dd20f924ddc2df05f526e60d1820a936f165c32449b581ae03c24d9c347061126c62518466935f181c2334965872a25924d6c04f135711041e349a985de269e3078466934b0dc4361c2c30576024a15bc2b70d86022a4d1c14f09f1268616980bf05d91a5e34b808a933f02fc075499d855625f24cdc5190ab126661c783c2932f10844cac1090259264e03b826893230a8c1b3498f83ba0c224c6c9890fc5262e04586eb0e3e1a524c4c2b1110d261e2e38930930b05344c1c2ab06cd2606186897f83e20c224bec15506cd259e0e0896690a3201c428497b86160bd24bcc03501c125de0e4831105e925d60e4896692e7073c17d4971883615424b7c0d112a125b622084f892d71b8c1f24969829a0d8a4b3c30d05e9259628c853c92c70e542a1496183ba08124afc0d712bb056c075495b8a3216a429f49598a82182c234495785620d9a4aac14f01d5254e1ca846a92a3053c4a6494f871e11aa4a6c04f01e1252e0d488629293187442449478f9a2516169894381ae0bb24a0c56d0a9524fe03b8130927b035c234493b854e24e6027820a926f04f41b3493583d20c22499c19d04151b9637d868187ca1a04372493180ee09aa497c14d01d524b602780ec92570e9c2a7463d8c7a24a6302853e924f08c4134492585a621e2491c1cb042a152c2a78419005a0eaa490c4410789247e29283b50ad6159248ec56d0421246e29f86050c711b7e21e844707ca019c36f871f0d1d246606b82f2922f0b8c0edc3470655075e0eb800903b52456245810692270b7c17a467981161a5433c86eb009e1122488c08b068a243e34d87170d9124362d286389217072c10a49098162024a483c1d1037a003a482c56b0a9d240e05882870125240633c86df07c923fe28c853e91fb0ad447dc4470bf523e6195848d0cc923de310863891eb16242f38291051a0ca2479c09b01320d92478c0d711df0bb432cc60f08d1029e1098027014e017232bc6590bfa195a476c62d063123ae304863a91d3024c46fc22b11bd239e115809291cb17542f948e38cd21912470c5290a951b8637083e491bf0d4c19448dd83920be246dc3570125236633388d789c2198246ac3b50f61234e116832e91a30d2404948c98656232419748cf86a2024a466c4a309f1232e173800e91930a2c04948c78a4a1522462c1bb05f5230e0e788c18b86152a45fc1bb05e922f631085b30c7122ee313863a9173181c31d48b78a32150245ac34f0cbd22ce142809291630af40f68216915f0af404948ad836e0bd2455c34b065522a617082f4914f0ed42b248a5894a11aa350c7210d41228e15f81c10622083a450c5c30c891afe39086be913f07043ca47f38fe6003a44ec81901251eee3dd800e9137199c3ed489988be186244bc2dd05e9225616e82fa9127175c2e7889181160f9434b888f8e421b82428c85105e92236292856d0ac5222e2ea85f491130a8c443c14d06cd22162678650910712c431d4881808603ba43fc08b00a21a5438f868890fb01c4135469f8dba1a1e04586870d3d21ee25584f290f3066c175487783520baa43ac161012521ce1c7846890e302fc17b486f83460baa436c2d305d921ae0ad836290d30c441b94867800e022c33d87210d2d2196003867f8cfe19f2431c2d305d5218605f82fa90bf0e6c42ec00707ca19f438e86e290b7189c31c485981b60bb2361c6950e3e1b0a42bc32304cd21560b1809290a705941bb4851836e071c00743f587ea003a427c43d095213e2426c2ab06c1) (ReplayFast.packedGroup 6 0x2a763eb8a9c95af15a44124a8580162a1256ac03d01d92b4e0cd893895a30ce419d8682959f056c1b34acd8b8216ec54fc7a9153d2b2e0cf853e959302fc0764ac78b121792562c15b029a1d62561c1bf03a61d3a560c0d1094a119a55fc1d312552af63168aa89577073c17a4ab98ac2159414785e6956f0a9c2d489da956b0a1c2f24ab3892a12843744ab1866e0d82557c5d10dc12ab629285fb0bf2165c2e685490ac20e3c555c3af07812aa630f85d50ca52a1e0058a86954f134426a8890954b01240ac80f0954701141034a9180162a42550c45b08cd2a7e006800b0e5d2a76006800b0e9d2a6e2d4896295330b843b64a9781be04c254ac43d11212a4e00386c104492a46006870a951f184c23a4a8d8b2e17ea545c2b106c92a261518360950f00343dd4a85801a1c7a541c04f12412a0600687f294ff1c1426c4a7d833e23fa53dc39708d529e615385fa94ef10a434f83b294eb067c4ad4a73855617ea538c54f0a9610641d54a6f833e082a536c5df0ac129ae3b8876b10cd29a63fa881b0e72219a533c2a10b362242532c6870e11298e17383f294c3041448b4a5f85aa0b5c4324a5d8c3625240fa870e94af0b8c1aa8328900f014c05b48038a3618423ffc51d0c211fee2d287788fef18fc31c849f0966188c4b547ef85ce0cba3f6c74303461d6a3f3c819045a08c400587f28fa308ac11686ff01251e8e01980788f13271c43286af12d616c40d843f98fae08c4005822d0e9d0ede21883b6876710a41d943b188520ec21d9c38107650ec61c083b0801b00341fc400b80160fe2007c7f7001d1db6401800e8e9f1f44007472f8f46003a390c7ff001d1c7e3a7800e8e3b1fec007470f900e003a386c76d001d1c2e3c4800e8e0f1f9c00746ff8fde003a37ec7ed001d1b36397800e87e70fcc00743898712003a1bec37d001d0e2e1c5800e87d30fa40074387870e003a1c6c38d001d1a1636686848d771b3435d46ad8d9a1ab2353c6cd0d4d1a4e366869287cb1c1c1f2408b8e0e022a003c707000d1b5638386d48df31c1c37e46f18e0e1bc234ec71d0d39117638e845c8d6f1c7435b46b18e3a1ac236dc71d0db51b8639086e08cf71c8433d46f58e421be2368c7210da11a6638f86988d2b1c7c34a46c58e3e1b1235ec71f0d791b9e38f86fe8a471c3c291469d8e1a148a34cc70b0a45117637a845c87cb1b9c1f2408b8d3a022a34ac69501151a0e34c808a800f1a0c00346858d0a001a50cc5250c311b7e21386de9247002c49148e985c623a24e9c0d713a123d621a88f490ff00f443f454d8ada1532493c5bf124d237e17188de918b0b8446248b1861e22c20f3c03f03cd079601f81e488bb0e0c22e4523870a148a1d0c37f0741177621685dc89b710ac26d44d9885613621d1c37f07450e7e1bf839e80a300f402843b380820eca1d8c041076111262138448922b0d543324903886a240a45fc2e1117d0eae1c383aa88ab10bc22a4453885e114a2f2c4350bc9139621984e48bc710d42f145e7886a179a2f4c4350bd114c61c68530876f0e241db467d851a274a08fc11f1229094633e82511431294e2ea8a4f8a32156a512c9af0c75286652589450e9109465258251068e0dc41878377062a19f43a180d714321d8430d862101ae1d4c3a68723144928663a9874d0e4619ac3718758942f0ed42b048e78afa194234dc69b01151b8e2518a188cfb239c06b867d10da1f0233ec8e701ae1fac39a8425086610d41288315068e0dc418787730cca20b4310861b142e19f4505859b0dc5239e47389478c06250a473c25105d2284c4738a5306e20c3c52b83770cd6251c4a286210f721cac3df876701ae289633e8a0b0b362894371ca4f05da0bcc3718a5985ae0b540d088649417194c2fa829f14b119f606b86210ba217642ea867d0e3a1b8c527846b0c6e101c5054a4f8936293a33ec0d70cfa1adc52e860f05ae0b5449e800703ce0114011820694bb1c3433e82ef034206440d180070a46296e22d861094b319442fa813905661c5e38b834094a70d344f58071025a04c40728109001200d41fb8a5294af239c4a287c514ab128c50848e784a2284c174834711ce0b8c00580e5026201c4474488f89b20f9444787008cf719ec0034a5384720982528c053041d293e25683e4949b0e541e14a478be617ec2e882b3112129161178262941b133c33248cb894618da193c4a31351094612883270fae0ba406b8a47116602c452248b3816222ca128ca0d120e1f444658a210fae284c1938251025a04141fc813105c60ba40728037148a02d4211825306512916171809305720a0c51dc313061128c625189d89197232c506ca4b0e952816294818a9197232c483c9450f6d232e193828506621f5c509863306aa1f8c049861b0ce202ac05a8131017e272426785110fb6128c51d8a0c864f035c5238a0514961d2c51880d70fae1f4417188cb09461f6c42a822b064e04641308267120e06342cb8a3f0fb928ce306853e9197292c3a58a0514420b8c51887d70fa228540c688cb14660984116832b020a045c1fc800f083200ec05688e8940b035c5238a3114961d2c3eb835506a61f8c04988550c4202a43ed84a3142a06345024a3181ae1f5c3e88a1305d2292c3a58a31148e239e1718a2111ce291403b825507f2041419348e79196)) (q (ReplayFast.packedGroup 6 0x12542794b7f82b62a2a5bbc03d01dd093606880bf16a219245bb82a704992dde5bf86690ec21e6c5bb813096ff1d2c44a878504be04c2126c0d116a202fc1264b7d81ce2dee1058b79831a2252126c6490d5209325bbc8c516eb01d438746a985ba0c2c17b424d8b2e1d2c44a8131031a018412f824d0f0905e658b86a902f201245528b7311361a9e0ab80f082f31a9c5b9817911352dce334866d107d226e44d87e282f30ac45a0817916db109c21685f896830cd45a041798562291c5b683d916ae183c303845b01d605e41b04b718bf62dbe1ff83fd08d505e60a68ad506661a5c3508101063e03b4022867b02e605e41024b6d96920ac456a8695125a1bac22489b70bf52dae25b86fb0d36174c34046a796d62b6c3534b6b8b022d7e0ad8b608d4f257435346cb87160e3430c46a796be18045ab846908ce18742fe86030d4e1a741ce8397053e2d32353cb6b06860a7c353434395aa1a540458a770d9e1b2c1a18b6d15060e825b6caf50b320c642c285f5040603b25b5cad515e6291c37089010d2e1b3c5ad83a10afe2da614f85f90bf609f429d820496bf2b6c5af4b678dd2240434286cf16cb0b643ff83a096bf25745af4b6386660d925b0c427085613da5afcaf3148e1604111829f0d4e00043708b5d887a12842fd8b29880e11aa000cb5b0002181c5944b5b853e013c5a9c44104122cae13e85f896530a7c2338b290afe17e2594caf3148e2d5c48086cf08d20a7c34e83a108ce09f4102853b0bf615fe27780ea80031c0414f8ad515e6000422d84db01da2d64022857e8d4f174c2c1c9b70be915fe5798a470dd2240436786a715e6291c34281df041208140278193074222940808b2a80030a7c56a8af3148e11a45ab80010d3a15fc30882d910ca271c4b586cf0ba617e42fa84410b320e822bfc29f0b0615fa34ec0450046082a2c1c1df02ee0812000c29f000a000416d86110aff1a742c1857f0be91a7614f890112d61b3c34e85f90bea110429a83a08d3b0a7c2eb827d0d3a14e41024581905619a43ea422395aa2bcc52386970446181c3178b570dc1088e56a869b0e0a1a5c350808b0d961ae434a86cf15e6291c5948b530446183c16c846708d22b045ab83430cf6008c08086e1008a081c07881e709de173c2f985810639088e56a8a4716522bcc26d8b590dc22d2c3508ad515e6291c33d822316b625bc1d088a496b704041a1832096b310f425084f096a7001400082db16851aa630d862d15aa2cfc354835d066e195459d8b3316a52d5e233840508d12d5634086fb096d2cd65998b3496a7186c3168b1f0c9a2c54339869b09ce29fa354cb250d512c6e35a81e68d532c6c075861b167e18b458f8ad5162a1a6c38286950d521a5c0af8b450c3618b456a8a47163e121458787dd167e2d4a242c45901f21274599848496a7186c26c892d0ca21f4c2e685d50fbe14944e2c3b513892d1e59984d8968b042c4bcc2dd06160bdc4bc82f49637193427380eb11ce19ca523c38306fe11a2473c14f0c362b5459f862d163e2c54579869711ce0e0c30786a108b60404076804516362cac1858b4491cf2bcc58f846708d2128427784eb06fe291c47386e0968b0014080831b063e0cc40bc8371052a081258bcb17168e035c3da8b450cce1eb45a8c15b12ad2d1e5a3886d0f6a199c4ae87ac969f051419a8362969b2b5434a86cf07422d2e02280ec96930a741998360968f21b45a2c7b50cd21e7a5a1cb1d15aa24b45914b3f8c5a2cde59080ea962f186c58b833712d22a244a287290f421d1c3c08b3b166e02fc06280d5026201c403a8b3d0cf62cfc5a0c14515152cfe3d487290c5a2c7c34b826d01252cf60b7872e966f0cdc59d8b39166d2cee157815706c92ce60a280ea966f186c31683370caa2ccc4a28729163e257458a8b358d3629fa599c45908fa119a598c15901dd2cbe59480c501aa2c6433d4b2995e62c3a58bc61b0c5a2c7c4a287290f3e19b43d68aef162a2ca405f80d1018a03543a3813100c22c5c34b80a582b2029258bc62d0f5a02fc09580f3165a1e843948b1f0cf62c5c58c8781164e1eba596c459092a13442424b2b85b205cc18f4b298c362c543d68aef0f421ca43168b1f15e62a9434b8b0f0f5e2c5c3c08b278b861922592c04901d92c8e34a86970d9e19ec22d846708d210141d04b21826a04dc32a490f921e057a58fc42d0856194258ec383070a184258dcaf30d2e19ec22d8467094213ac37085d10ca1029602482b3088e029258cc2d916312bbe31684d515dd2c660c9851d08c2184258bc2a7155e16742d786e0955f17ec2fa843d155d2c56316833d0bb2194a587cb0f0c1e0b6416d8469073a19ea587cb1315ea2c3c4ac4b138326069433d845b0c2214e42344b1195ea150c587c39b0dc12c3649687d2960b1dcc5824b0b8262231403a870c9613063417a4b078b4e25aa582c00b001a1c32581c33715792c063cc81cd03761db257fc6b703cd2bf62ea861f0ca11bc622486f10d712bee1da856895f303940984af789ee17bc32b4af58b32146c29f4af388b212542334af18ba216642fa4aef867e1952576c0d101d52bae271865c95d30e942b5854895cf03444ae4ae580ee2652571c04301e12b862dd86489503002c5404adf866e25a256ec5f50662173432f4adb828e03aa56cc6c306f5) (ReplayFast.packedGroup 6 0x209c400873f09ce19bc3268bd1119e2f242cb8421010a01f40a38715179e06940c988650d2201a44ca80f50ebd2f4622c8af3158202fc49f875e979b14cc3f0882710021cfc51485c908f6233c41e866b1096186c21f8bbf967e2dae05f86a8887f2bc45df8af10c362c540d2819316f617ec21f8ba701a22daa21fcb25087e031442e4b6b8d062dac0628864919f20a4273866f1792051c3618bcd031a233c135875f00c203d606884a501ea04425e7c0c501d51c5657a85f511fe2c4438a85dc919f20a4361818d04d601c44678b9e97932f245e6c20503ba2f2e16e830b069e0c225e4c82710021cfc0d2819316f617ec223882710021cfc2fa85fb087a05e422d80c50afe119a4cbc07b106a1f2c41388010e7e0d741588b410cea139c443875f132e210c0e78895017e037c5ca8ae58eda05bc170852917922b9451485bd0c32154422b8872979311ec30c845708d20e3c34e85510b2e2daa595cb2b178b11640ef4bbd82ae03ba07ec63107b2013c02484490dde1bac432869505b603f4199827906412dee2d385990a761ba4342845b018a11a24cbc53300f61f2c41a82b1110e1d7c1ae86710c9a19d42738b411052209c400873f132e2ef423d845903be063444a80df0eda2b945e2800c83bf18c41f183d9056224e4102820b008a01242ab85f908921bbc37586950666077c5bd886505b603f405e455784fa022c34187190bba18742ab81e10c222f1e16d8864931717d42fd827d131611225e2c18d112a02fc06f84690eda14ec297822f178717d45e0c5cd0b292ef61588bbd15ea2efe49c820504160124595cbbf0b4e1b84376869708922caa5dfc5f5162209f434b4bbd856206340d28193112a02fc5ca8bbb96d6169c2cc853b120211ac37b84b696d717d42fd8b6f16d62a840bc4a2990520034005876c932f19c433a85970bea173451485c907d6265a514c58d0b1628a40dd8b3b839a0fd2514c89501be1db4170818b05ea0c04514407b80f62cec3234bb5819e0bb25d8c86f106127162e689c496771f0c5da8bb10f56192441b861b162a24943c882d3102e1fc439b85970b86171c2df88311502068c59d847b05de14fc3ec80c301a614743368865105e2bbc55782b30d052ec63e18bb10c912ee61988b9e976f2b945404bb1976a20dc30d88170fe21cdc2cb8bb110622b842e185c10f222a04153847b170a1f64336882f162a2bbc5574bb18b2e2ed441b861b102e1cdc5db8791170a067c3ec8bb10a8619b44178aef054e17ec49c869d087a111c1cf86d30d052ede5da88370c36165c40b87f10e6e08ec2e385bf162a2cec3ec866d105e2bbc540847b155e0acc34b86870d7e2e7457a853f0a861ba4306851d080a10f411284f10be6193c4764a8190322a0259dc61b162a18b41ae8337056219cc1b28b3b0caa17ec57884e7028a1a543758bb71272150c1fe8448976f1a6c38286970d7e1a0c31681a50326219411282db064203f426c4bb58cd2199c3ec8b51105d01ee03d8646854b0a941054bb3925a0e820a5c049029603c25d8c62d067a0a5c329827d04092ebe0ee855a975b01241054bab852a0dda5d4cb470ca92e9e56a86870de61a5c523862d0bf617d45b784490ba225343708485121d2e863c085c70b7e2a7a5aac5f50b9a22d2584c2a705621e1203dc07b16aa1edc58480bf01ae1aa43ce4b0996aa1edc33487cd0cda1f14584879d17420a9c3c186490b2e170c3e38ba5834628fa5cdca5f12d52c263db866d0f8a19a43e68af3154a1efc3958b9b17420a7c3248b090d2e13540a38af696130a9c3c187bf0f72165c2e187c705ba0c2c5848b1097432bcc2c185d915b62e825d1c1930a7d2e863df87b90e5626dc5574b9b8f6e19b43e28aa506622b6c5cd8295173f0c2c1b84b9b8f6e2e6c13d8205173b06344bdc2dd12f52e6e3df872b0e2d2e4e06f87ba96ab2e4c5aa879d01ae2e543df87b90e560ac44a1891906c22e6616a82d703422e6a5aacb9316aa02fc06880c501aa22543a4813100622e625cdc86515a12e660c687bf0f721cac158820516f6082c13d833b00921a5c33d816f0f752d565ca864d06ba1efc3dc872b056219cc2738b55151605144db861b0bf617d45b785d10bb21a5c59a86e10c5619525aacb950f7e1cac4db8b54972f063449c4b5586720ac42fd85f516de17545aa4b9580921a9a5aac33b05622b4434386b70de61124027893916aa08225c9c7cd0cce2d443e24b91821603820a9c15309f12abe2fd8aaf088e1a5a5c7c1bb126200325c6c33717170ac41b04b5582e2079a58bcb3308ce0f5e5ab8b54849b081400a820882f319ec43286970ba625aa03dcb1702f202fc06880c501aa09341eb807a971323145c3c1cd001d2dee10580e706c90f5e05f83d700920acc5bd4b85866e2a221ebc61b162a18b458f80bf07ae1aa45c382a70c5a1d2c3e788950e5a04c40c68031040a2e1433d86b50d2e079c19f8aa8970b05bc3a743d7817e0cdc15888951516063412fc0e7041501ee5b9889b05622d045c281310c9222541eb825f084200c404a807a970b1d64333876087af192444a8597031a17ec2fa893904160814213827d007a1a5c34a808b0dd61c6422483d707b619ec0f085dc849b139c5c2824c970f1d2c44a8785026200c4462874e970b02fc354864d0ce52e0e02782069703))) (q (q (ReplayFast.packedGroup 6 0x1fc439b82b10c4e24345a0888706ce20c43ab8157169218e431d86830d2e16b42d5859b0d621b843c882dd08f611fc0ef81cf05f62edc06f852707ea05bc11781b3031607741264ae58562189c4868b4106ce055c5a486390c7616b42d5859b09362db449980d501ce0824105803f02e21a0c35881b292672b545238890920b1e343938787112123ce44a8551017e21ca473c81f0ff21cec4484719837e1c32030c00100c21d9a353c34f11ad018603086470ef908761568aae80c301843ba4085866e0d8a030c77d00c21da4334866d0efe1ddc04280bf01ae1aa43b240858ed202144a28764810b021407ec15901d50216579861b15de2c5439287710d2e03ac0a787430ed61dc418582dd0d520bd406f818d0e1a233c0df877880c31c944a28765010a02fc06880c501aa1d0c5858131112a1d8c030818d055624141b3824502ae087410f8a6a810b0d743be87250ee20214326861b0c5a2c5419b89970ce619542738b3511e61a9a042c77f0cce25743bb407b8b9e1562000c00100f61f2c07e80848dcf21f44f54455808a24ca042c835010a186c3168455067e2bbc5908655107a03bc267804f0a1e11dc40944558c362c54316882708aa1ecc06b82d305de2c940d0819103462d0a22ac45516d61f822ffc6af0365155e18582fc88ab209c39f861b162a2c9434d87050c5a1f842ab8ba9066211522abcb250fc2239c0754085906a212c04287e10a6b0d3c22ac30b06e903f603d8835000203f21a1c1570d05088e294855081fb1f2c15888870ebe2d044a287b3104e200439f80fd017e031406a81310686210c2ff82230f3201c406a80c51052209c400873f012609b429a83db80922ef21a1c0bf056222540c681cf04161e6407389828447186c42580610562221c3af8b41104e200439f85ff0f3201dc0388075044620f427085110a1e11dc22a422385622d0441388010e7e029437383430d0503f63e58b41104e1cfc5ca80fd0c3618b458a833712ba1c6207ecb950f960ac4443875f168225143d9882710021cfc2ab895d01fa210c1118799039e225406f8ae48447209c400873f07b503f64ae82b1044603f4587c045034a082a07ec92d172a0ac44438b4101fa2bd4595820481fb0ac40c98bbb07b211642348b690a7617d44c580fd0411088e4ae8b9516821a1c58c8b0f044611640d281de9633181c317863116ae1ba2111cb9516821a5c341895d161e088c5e2455790962e541588b41104e200439f85fd0c0211a434e895d107a1384288850f086e11dc2fc85fb102615f4027855704112c4e0a78aec9623082c0b88208932f186c59f4905866a05141b243438686219238ccb350ca91b9e0ad8b628a6b1a1c34188650a3a064c58c85410c5e18c41cd86e8890b079c104434382de1db2111c193178e2c4a000c07b106a1f2c0008085928a1eca000c07b106a1f2c04287990e321f8429a87e116d61cfc40088270bfe0a9c3738001109619bc30d862d162a2c9427386950d0e2e9c367859d0dd211642428469121e1a744a683a080030a9c373873f1002209c2ff88430fc21934335883d04462bcc5ad8813068600042ce85d38ba617d21a1c61d0686211c0c68961123d17fe15385a9033e17d449c8205041614fc2a1827d009217fc302839b0d2e2cbc4c54719854e209c400873f06ce0f6c38ac0bf16f910fe0c6820a87b70a9c443836702ae2d245a086950d1e0f6c5c2808b0e3210fc367868716a21b9c374845903be11a40ce8bb28dcf16bc5b843db854e0f6c2ce8221048e092c0ce8066887f0a9c2d4819f0bea23fc57a85dc810b01ec41a89970fc21f2c413873f0a6a021442181cf0dce10fc425866f0c3618b458a8b2509ce1a6c3828ba917720db444b443f8fc2209c39f864d0cd620f45798223053e10fa373c0bf01a20bec3af82e1026201d43b6443f8c9a210c3f0882710021cfc1118b5b10260d0c5ae843f00031b84000443f96ba2d6c326843f0ebe2294252814f0d3a0e8427986cf0dce136a21fc26d1052174c2fa85970d8621f404943438c0218742348847071e14944824223954a088c300861d16ae11a45a68a77150502163e587e10a6a209c400873f010a15ec21f8295053e0acc34d86830d2e1c141a1884b0cde186c3168bb909ce1c521a1c535104e2004326866b107a0d0c37084db16b114d629a884b0c362efa29ac66b162220f221fc7e1104e200439f8bc9109619bc273843f16d6116430d8b150c5a2c9459a8ba708d2022c328853b0a6a1ae42ea82050c220b640f34bc98cd620f45e4834396d62bca042c7e10f96209c400873f010a0a5414f82b3068620f4335884b0c3618b45df869b0d061c145dc87158e2a2ea2587c6830d2e2c3c38ac0c501aa2c64432434385660a7c3f0882710021cfc273866f0c9a2c4434386830d2e1c541fd8bd10dd2233c31785990a3606940c98b2f0a7a2194301861d018a0d0a38ac82710021cfc514847b0e292c460a3899596d603aa38ac2b3053e1a5c38a88cf95ea2c442d386e08e2b0a7c1598683034a064c1018865018a03b2042c7e10f962f34042883d0cd6212c30d8bbf0c5a209c400873f087e1c5406884848e2b1cfc4008827087e116430d8b150c5a1d7c03b8131017e037c5928469166a1db40458ba70ca205bc35c853b0baa03d60f38204810b0fec1f5823b0f96) (ReplayFast.packedGroup 6 0x194a616c1c105e9305e60b854898571a543478066984318a46104c298dba1b6c3438ad10bb2195a613c33905420d92583c599160d30961d983c09847175455486570c522a9a610c62b1121307e1c983c0983b010c1e24c1b94be0bba490c04d0db60ecc4904c198c56194254ac447152925460678950982f00e41d54c158742304e34286d6982311042fc4c0f8b5217d2606c0cf05e5302e0ad83649813013c0774c0786a22b1a457cc0713d622bc1b94c0782c20b141bd4beb872a035c5f54c05838e06dc3dd4c038a4a1592241c1c9137900662418115022600640344c0182920d8a5ffc67b17fb1b641d84bf585122fd25fdc02312792fe60d682ee97ef1db451ac2e714692fd60c3823497e707044894bf196f614f25f5c1a3147a068c2a0469f8ab615640f1869e932f166442e469f8d3e0ec2022c045019a03c22d0c5a1132d2f8e172838697c30e7c368868a97bb181429e4bd78b4a18fa5eac53d0c1611925e9c49b0c752f462d6863896c7074c5b14bcd85ee0bf417081cf03a61c2a5e4c1d301c12ede3ae80df0e412d2e22381591199224e2fd85f5088e10f444948f38b4a232a1e5c5110796143a38ac4b113b106ce40d8bc880fb018403e87c317d601f447980610e2a06ca572c0d110bf12c451247158e2a217c2d6878293f30b0c43e471591ee27e20d9c06103661894311860700fa1edc3e187bf0f721cac38a863513c6119c2038021018a1ba43428ae50f060a8c5db836695cb01f439587c300c206cc30387150c6a119c4f180210f7e1ee43128623080e1ba4062868502de03445f087488e2b01f45ee41b380fa1f0c030863b095a126c31c87b707b61efc3dc872b03661e0c15185a30b660d9c1b0845512021ba40a286cf11221c5413d8209040a013c0c78b430d0a2ac622d8468836701f403087c30c7612c43a484ad093618e43db83db05d21efc3dc872b0476166c48086af056224341b383610f8e05145e68891172609ec0b7824d036527e629a87cc932f146c565485f8f822ac20efcb2f10bd01f603e806117ae0184479807d13f22514313863b09461eb4256849b04b61d1c3d486390b3616b43c0899703be1ed24cbc7470f021e9c3d086e906ba265a56cc0750e5d077e1a781df10a506ce0d9820493f32f4c39b87f1102e2f543d541df858627e2099c33502660d8a03ec8f300c201f40ef885b103216b43c88ab186162b620efc07d00c2077c3ec47ff81be1fca16cc2d90ffd077e1588b511562077a03ec06115ca01f442d4a5b8dae0e82441c2db14b509f613e82750409096e313888280fb01f42d680d10b4a096a03ec62700fa18ea355c1cf0aa101f652385ab0b5a16942cd835d05d2189c25884a309362f8c1f286810d561b0435986a500fe01f402482b31622082c11281b3146e1a7423446ab948e1b840758b4b0d5611a40af860f026a04ce099831a96972d2c5e84be396fa207a5e8ca4712022f8a595c51b0a79096e05f825a8bff271c2ff425b97a2096c5be875a84b72df4410825a8ba70a7c2e94ae580c22b945954bef81be1bf25f6c96b0a3a21925dec7230e9a224251bc60f08b628da572c6270c760ba457285ad0f0a16943ee81cf0b2e12c45de874a9657216c03048f380c22cac3e188f317d71e7406b87b90e560bcc4a189d7034206440d1860f05ae12b44e3893d17c71b3c5d948f396561f0c03088f317c616b42d28b7d0f8d2f8e47b863f0f9a128c33587c491e72f8c59587c300c2169447987c697d30a8c56748f38b2e1edc15885ad06ce1e0c0a681cf0e9222544798b9297cf0a7419c836097cb25ac36d83b097c72cac5eec7c317ba01825f0cb93026201d43dd4bdf8a5a07d42b14bdd8f6e1efc3dc872b17b70ac42fa83db0c7218fc1b383610c461894256814504fe22425ecc2f505fa0b845c946e78dce0dc259ec39d034a2562595c06116562cf45ebc7370fe2205c3d58bd705a6189c492886d05d622ec31c80c301a60644205800710ca1b044b58481063e0c6c13b822497ab1f641698b49169e0f6c43682eb0d2e030c0698bd497af189c2cd863897ab064433d4bb98452098a59ec627174e2f4c1ae89450c7218ec3d087a70b5a166c25884a309361e043a387ad0dd219ac3da8997932e02fc06280d5026201d459e49978c362c543708bb9132d2cf63d08729167a1a125e9c94515ca1e7a5e8cb7d0f29096e12d8130932f1ba4356899702be03aa5e6c1cf11292f2639c87f511212ea60ab8366965701845958ba90fb2189c31c85ad0b4a2df4418425b80e20c2c4f5825a978f0a542fa4bbf82ee18425ddc5d10ca51b9637284b49753189c5d3890d0c7218ec2cb85ad0b3612c4251849b177602fc06280d5177e1f7440f875b0ff21cec3ca86e9026204ac34280f305b22ea418d4bbb97762efe5be8bbe978b1d6406f800e977f1e143a581cf177b225406f874f11e70b8429488f308ae18625ddca470fba207c41c86e10cd6211430d8b15132e239c5dcc049056603c45888209014217e42ea8b1a976f039c5884ba986620c2c12dc2fd04b60dc25d3c4ad174716ac31b4b7d86160b745b8c2f516d3074c0e78b63837e1c2a5aec427085613c25a6c38306fe11925a1c69d07412d06213842d0be52cbe28e8ba2965718cc1ae86750ce2139c32681de96331494585c56b0a95077e1748ae5102e)) (q (ReplayFast.packedGroup 6 0x23fc4234d639ac22e2c3ef4d61999e2e2c3f14d5f8ef21df4661877a9abb1dfc667877a9aab06f46aa82689ab70ac43b24d558b7a35526acc07111d1355e2e385bf001935562e2800c9aa716942a14d5180720e1a6a7c645083a191a4eec3ed13b9353616f82f69a97036452f48d3820a298c46948b181ae2fe445882ee9a93035c2334d4781aa2cf26a2c0c51541350e159829f154d350631584d10ca217ac278436f86de01f2103c04f1272081c47f8543165e0a7c1cc8b1b8cf62c6a69fc349065934f626386468dbf1b7c1244d3b90ca317a11fc2d3063e0bac11f86389a73069c52f4d37872a329a69ac105025934ce251846a9a6301d41354d2f8caa09fc3284d2d84560982695c105065534a62c683288f13068c3c44d278b623496253863e98b70bcc1758c5b19ed348e0d0819110c92736173852d036a273267ac10509212f9630985488bdf109c2f7498b807e262a58bca47162d28de22c8a36859f0e045f242c7858e02341674b6786fe2d9a505cb1f1415311e15a8c469647291c591498b96da262a59ac42b1669224e5b68892962f10ac58b4179885a05e2646cb61191928de3038a3699af0dfc67a4c43885a310a54ac42715292a9e2158aa6914f0c3c4534be588562f924efc30f13bd22be18788ae992b0dfc64a4c3d801230f25dec753177929ae3928a6a9247242c4914cb38ada32ca15ec30f0579312614f8c4897a718945e94b7385a62ed2522c5bd14892cb62b88cd695d318ac5964a918a4a2ba253bc04114ed226e5b9889a94db14ac5364a878f1e2a423d1c7c1150d106e20d87a2948b06f45224d2196ea04c268fc36106ce0ccc0ae86829a2720b40058d1280f7116422d868500f534760c381f880f71b7437483b100f5346e15882049a3316fc3224d1788820f0268ac399035a1502689c82d001a1c3a688c5bf0c9511ce03780390056093c12b832b016e108c08d810688df11cc23783ce9a1f0d241978181046934360f88c02997b0b1465e4d0b8b8609aa528c2c514a134261a38cd185c60c22453c9e703e215bc66888a697cb13445f2490b8ae2242a668c61503e215bc6684d078b520a6c2fa4d0585c6263a601c56d1805340e2dd8644994b145c30588730a9d22c60cc8ca4857b22c40f682bd1a0600ac1084d03811a01744584d019972017410a435385c607b41a9830899ff13243254cfd861233ee30b8474843306a44ad4053858a014c10c4cf9838e003a67bccab18bd110e22183c699eb0e4c1cc885c99e700dc1d54cf18c421942677c75b01be1c72676c3550cbd33ae2e782210b0d33a6016820e99cf06dc0e3876c99cb0d5446b4ce38bfa18e2670c44119bf053c25584f88597084465c82ca99bb07b41ac8308842f0844015821699b70b9449a4cd9858221f266bc057074e0f4266ac5ad11ed334e02183d099a30c2410b805913d5277e1718347061207b44ef8cc6910b0ed450b888508e9176e30f83390bb6194a667c621155122b617088ac999b169447b43ad88320eb2665c7d905561e42664c7df05561e5a663c87506e133161a383729987169447f4cc18c3e294a65fc4350866197265ec0590431219e0ae835f063205cc137886699770b941c44cb9842202bc10a4cb7820e0cba65ac621137d32ce29281cb03720e242b24cb185be0caa542c7551509159e2b7856692e310844b848a9837e22a2657c9af0c6d32b60d182d701860bba655c6230b3e18e2654c60f05d9329e234860b0a79329629d8b7b08b211a2651c49909a213ca650c44109e12fb628d8bec993f17542ad4c4198821f14630c0cf12a9315625580cf13ad310639587b90f7e31043e58c9d033206b462a82ed018e21943fb85b10b3e25ac24fc49f18c1315630488eb14be315264ec2f305d6031c06c860905aa23ac4328c558c72127c2598c54993706a42d98c9985d6182431c4c41925e1edc33680cf05e606640d687c30c8e1f0439587b90f7e124c26184bd08ce11ac543845b08b20e6c6204c978926192a51ec38f017e28f42a04c95938e1b3c1cf4c938bc20d4432f4c91894a270a647c09b1221323613984f909e6028c09c868299171adc3414c89818e2192138c27504e2156a497c0cf125d21be306886e990f06640d68a5f0cf6321606382ec99070bac3068540990306644324c7f8346150a5ecc30d17b1159e1da856697b330145ec4c7d813602742fd4c7b869e0dd4481837298f304f40754bdd97ba18e263bc60d0ab531d60ca8c5898e705c417549b18c46168c31c48b9894622e44d84a67856a16ac5334c71831a153a637c15b18db128c2794c6b8b4a14f2634c0c501aa19ea633c49b1121319605f80e898c7125c630c6250c75317e31d86390816125c4b54c5d85e60bac62dc0d314bd316634b86830cf6297c06182ec98af28cc1754bf182c227ac5f84c35986a14f262ac59f12d5314e10483db06ce0d8413d8145122131462498466989f068c1024c4d831a0bca625c33906762242624c5d70bf131162cd8c44988f0a845338891188b188c31c4c438bb217444484c418af6217261fc44111c930f60e1807504d609842c6823890f7053c43d4c3b85da29641794c398c3e17544cd4c3787b62b4261ac6050c6d30ce251863e9863063417d4bf18d860dca4e9c39513a6066449e860b08b22fc2617c44109ed17be2f78a950c52) (ReplayFast.packedGroup 6 0x37c08b87d105922e7a4eec09107e22772437c2df065202441f8886f13bb06046b1823490df1f5c158808f03f60244166821b040e18cc3f58735084a0fbc083810b10de1e3c2d689b1049617ec31f8639159e2f6c20186250dc921be04783f107ce1f4403a80df04d635bc2e4466386620d1c5c587d68813343c1954207905227743eb8a3b105a081c3d4897b0d5200d4070882913ba1f5c4bd86a9006a02fc0c686630f82186c58a87eb0e6a1094217843314ba207440c86ff15de2a940df869715e6233c41042078cc61f0430d8b1513ba1f5c41487eb0e6a10941f783f1085e10cc1f38b7305a62494542878f14ba20745778207092628f440c845b142a035c6918aa50d05081e3f58735084a2c9c41081a3195a0bbc06b80d31b0231fc5978207192a219420480a50d05198e4ee87d710521fac39a842507de02441f8842f086610d418a8663068e0b8c416832b0652086c52c87a910de1e3c11a82a7033605bc102820b020e042c52e8bc1103a01246548d87104a17540f185f50b5e308a654c19b054e081413d820b13ba20a43f5873508aa01246b38adb09aa051c06184f710ca10f434880670c9209262cb824890df27743eb8a590f5221bc51e881901ae32a2437c8290c922c9c2cb8821034621bc29f4bc18926285440c4a59868e0b8c1948091011e0fc44bd86a9030200d43e8823493bb20a45c583f107de0f9c1988d85105a0cdc3d182e30652360c15887eb0e6a10941ed898906ce2b44542813d098e20645e087a9128629644ee4bc181220fc432485970bea17544128d87046a09645e04d87886210d40c481870ad1352e6a582f2911f18a43158401111d322e64581e69b0b10cc21a86649b070ac4567881c9b03165c2d28649105135fe59781e69afb348c4b54d7b837e074c1c54cc3886610d448a4ad7831a10c421a882103b2330c0bf818515ad05f628e817c9af306fc0e986fe9aef296448c4d7598d21a5a6b9c19b05e527763f58735084a27745684d7185be02441f88329065608d408f818105f535be0e789ba9a63070c6984d6d838600bc1354d6b838226f26b3c735084a1c5a6b2c61b197e20b26b1c1cd03761bfa644cc8912d535861f783f108660f9c21a86270c4235543d14bf3861a2fca6afc33106c1225e18688969abb0b74469831105ea071c37f4d5982ca14426aac91510592f0e0f889f4978304c457dc0df0dfd2be626484c1001929763368165098e1442331c34b0cd2198a51ec4931a92206251dc669197d234e18888ac84bb0974142c2850bc70cc451a45158efe222c3bd4301999a1de2149c0d710610a166ac822d1ad6295c14283ed139e18cc00488d31aaa178c14983010376098413482950b2e107420a86710a2a28ea3f7c13d06c914563f78845106e25241b2813d0262145405f883f094632ba3f7c62115522104419894906ca232c09e851510750c063f7830094771f7c66787e293bb0bac17980dd14bd1fbe6ae8b8b13b90c063198d631abd0a4e1a3822d1ab21b0c13081bb02fe0a145168009052621d457c42858012234c1168d59001a28d4297830104ce1654142825d14750c066ac8d6b06021fbc5e0876893bb063413086c30fba068c3cf47ef860228d419889cf045a2f0412e87ef0fbd0c066ac8d6b146a273c180825d066208b452b8d5c939b21040d187b08fdf295c6b0430184ba0d7400488d3001a165c6ac822d1ad628d44e786331aaa27741ae8597045a1fbc198852f0c660b9c0dd8261031623d405880b5012a295c180867105fa047c158800914ba0d942fd85f5139a144428a84cf139221124e6c57b139a188450d86550bb22c841ff84ef08fa06ca4e6c837139a20fa28ac5110a2a133c4e48477106e21244b2881493bb359c6b249cd8c66139c25189dd026202fc65748f584c2062c14182cc82f3126c0bc425d939a273c00488d3045a35646aa8d6d045a23d414a800911a635646aa82e70a5a07d40c5818d14ae2f044e7825d10621f74422862111ee166c2d58b8b06ce2f9c105863b0676026424d88e684bb273c11682e70a5a07d40c588f504ba2f0c14a8a57147a0a1c57d4bc3845a0b9c29681f50012234c6ac8d55139a15e42b284710c3123d6173822d14ae273400488d31ab235541338bc30af223d45ef4bc3845a0b9c29681f51ab2099c52b83b511ea15a25e0c34714692bfe06b80ea947b16945e14a3b94ae17a2143c2870bcd273e1168a570012234c1168d591aaa05bc51e8a3b139e099c13085971aae06340dd873f104e1ecc421884b0efa186c158820b040a35a447f8c7f0bf617d43028d6f013a176457f8ad094770a545e081bb036a05fc6b882e71ae60cc451d4d73852a0d8451e4bc18012234c1168d5905ce09a42cb8d57109617d42ea88470a5a07d40c54a3d9ae20024469822d1ab2355417387e10fc61f7419483311ad61da46ab826711660a1416680b504d206ec30d87e10f3e068c51e800d1ae614bc5e04d738ca618241754a3d8992108c51e81309ae30024469822d1ab2355436189cf04ce09840dd8d570f66210c3be886f1ad135be32a82b106ca313c10585fb01422c841df83fd09da262a4e6c1eb139935b63fd88f714ae1dfa6b5ca0f139d35a613382610b2e063429f4d678662359c3d987b1199e0d543da4d6783462e2c3ee4d6586620d546af8d631086)))) (q (q (q (ReplayFast.packedGroup 6 0x20da57cc5fd1219283e4a387d893eb31ec45a49eb828e29da4f3c82f098e1d5a4efc83f098e1d824eec6470b7e274e2608a80939f251c40649a5928e1dd2484c525038a153a474c3311419236e41a88a10f2123462498d489193133c61748b3834e31d2013c02715f10976013825c850b009c14248a7804e229a457c0271aad1b9e01386e690eb009c4e7486f804e331a42cc0271211215601389de905b009c4574829804e2fc2412c02710e920860138b8e903b009c4d2400b804e002a40cc027141d0036013800c9017009c4f547eb804e22ca3ebc02711b51f0601388c88f53009c47447a3804e2342049c02701251e3e01388548ee704a4098848b02111d5603b8261145a00d409847358b8a07441d485528d8715b436146ff804e279a361c5251966248c680463181861a12241c60303460bba21ac4dd07e312fc1f7c45f19e90eae019897107550f9e01386c280b702b402d435b806e0f3a080c791164e20c2047c6010c06035c49e82ef071e31c2013c027090620a46b2861b105a19a46c286670fae0cc4435881c804f04043d48027011d024600b887e811f120c414808f07e20f9c18682dd185a192417a81c90b95009e241882902021ea4013808f07de0f9c21a830d05ba02444168cbf0cce13344568afb05ed02463e087d701221934581835b0f46209221ac7d70ee60aac11d8d5f1ae110ce0ad8982884b066462c41019032009c3eb8101066236144168339067610921e8c38f07a1109606b87eb0e6a10940bac9431232183c0ba846900463164218c2b51751040640c81010f82009c2198435122a18c441080d7086a10cc48a882d004e1f5c1b082ed0862182430686530bda14f2318c82d0fae21343c7886f104a18c455487550c122162318c48310522c9c45084c70ce510c601387d70fd61cd42128433086a0bb4179836106c618240ba82d700460ad4150891510ca1a0c590882c885f17442c343bd82ba0c1e15a83668203009c3eb886305a621b400f80bf01b6032c0808331066e361441641018eaa120c414842f08660d841b1813d0202207426385110256199c079882d0c5a0c6a080c2a1056a1fac39a842502921a5c43386a10cf618c40808173062d009e0138307069e20b20a9c44702a50c1e0138331011e1fac39a8431084a10d418387a9077a1f0455e882510de27d40f888210ade15a440585171a2a274c40c43bd868e009a183cd5d011d009e6c2882d011e0c3c3d188250baa336c218842f004e0774527855b0abe208430583070dfe25dc59687a91016206406b893d077a03b2013cd85105a023c18787a3104a175466d843101220fc42178d09061208e416e86ff0f52009c4108b2d0396202c241882913ba0a542fa85f90b2e1104322866d10392776047830f041e0dc4021813d01dd009e047851904321e3c15f81c31ad2009c10747a3811e10c421a81f1061218542b44483890620622f1c0c301a61a12241c483105a1e8c3eb85e30c4e096c3aa863b090620b43d187d7085e10cc24984a3103a19ac6ac4483903227743268633090619bc27386210fd610945d389d9093621bc4128aa915fa04e426c8701188a1b8256bc2bf04a1120e3d187d7011e2b5c3d4831110322e7c5e0881d178620844548afb09052f0e31088f297832b5c3d487a30fae2e7c04783110c4210bc219816506f6144415f84930f1e16b431b4b9f90321c543aa4ad795ae186c3d187d7011e2e7c168860d05a61f041a3830903ba07c464f8824973f250c40c4ad78f461f5c187808e9573001c35981ae8ee71dcc3c74a5d861a0bf23b9cbf3011f023c3b94a3d86360d84099863b0902311a4fac08f17861dca3d1c7a313ea208416e808f12ea1dca4facd6112191e8e3d187c10c4e27d4486882093eb27d4412886f811e21bc3b949f593ea1e8c3e08627086610d431c863b147a0cc43324a598c2214840d84a3d8f521e8c3e082d30c4e04cc3f58735084a0c6c1b0848114cd28ee313890c93eb1e8c3e08b0310591e8e661882d14760cec19c882d13ea209447b882d0b56166c3d186210fd61cd42128afd06ce18ec23e8a668f4720b41ae87eb0e6a109409e87a3103a0574448849713b128ee661882d0c422aa441289f5811e1dcc21881f118062776666882090df07c42b689f48f4720b4319842f086619c44fb8510840f16ac69241f98b5618fa047c2070fae023c1f783f107ce07e43d182e317160cc419541f9840e1f5c219843517162e3419881f88cc70cc45c54207840e358404786630f52245c3e082d3011e081c3f58735084a0fbc1f883e70c7216ac2cd886d05d622ec05f81910342124c4378a850256059440e80c31a7521be10387eb0e6a109424f8c888cc7081c0fd86a912f600d46b18d7915ad12ce2d584b30c7d178e1f883ef07ce1e8c2198435069619920fcc6651059023e1f781090cc6023c661882c811f081c310864d0b5a1e3c047886f104a07e42f18aa883f307ec3d4820713ba02440fc8621104a2aa457e81390baa186c18a82ed066207ec168860d0ab609ec184831306ba03b40248d6693bb035c40c486f840e169441085250aaa20b4310861b08620fc421a8569157207742b5880b009e0824159829f0bda17c43298651078a04e453b4663840e10cc21a88f71aa9023e33183ef020e21bc16f832903f6024404789dd0aae) (ReplayFast.packedGroup 6 0x36b624986469b57171c54e4da98b8219226d3c0750e9d36961ce8a5e9b47297c22e86109b4326c45cd457d881615f40d9c49b036534e638a87589737275c176849b173534d64a18d391231338e38484d8991b16fc1188262986f130469a4af7873611aa44ec4a1087a13e2347cc2706ca361c26a8af68b0f30844488c430a36161a2f7c4c90293171c3244085829217bc27c406980d230dc41787370fe2205c41a815b06ce338c04282950f8621ac47b868f0b2e090c0c6879104c621f4115889c986f01a44af881b0fea1ce441e80d705da1884508860f05aa0b5c24d84ad05e624f447b80230a76297c4e3896b0d5e26c42be81b1186e194a591c01501ae068c024804f03222c8a034c069105e30f606b88b3134d2c5e3038629162d01a603488b389262f0a43ac09b002a3162347c15b18ba2b4404d80ee80d330741c1868f16ba021443a8c890eae056c4358c3d06ce328c19c806890eb0e0c3478b5d010a307464487c302b621ac1b384f906620ce414a8c8d014610dc171832b020a21d43c888b318b9322606b89a6990f297c175487585c6237c44e863310ea28841948a810fe6171c239887c97e318ac268865487070e0c1bf893d0fe11a96202840b0a851a3e4af87368483050406c41158a4e3222081c56d0a9d01e62df8231124e098c160807881b31a5c3418c8717e101a627c8c8d01462fc434d86950d4a1a3c0818113022a0364201824100d1367e05f82fc9b3b115c23a414989aa05226cdc0dd17f136660e382fc9563032c5584d97885a10ac32b4d95857234b26c9ca5f032a0baa6c8cbc5170e0bf26c7c8b70fbd36365438ae10f29362e1d385529abb17546ae4d8983a21d3a6c3cc431842194a6c2c6570caa18ac6214aa181962a826c1c46317da15026b2c1a51ac936060e687209af3073417d4d71839a1c7204bc0971855230e2b58525118532fe0828cbe9ad30b7c30c4d678b7e002c3834d65873a150250ec075026204a401d848b14391c660e987189ac72b0c17d4d61872a22da6aec55b0c0a2bf26acc5270b290216436808510c5322e6458c71987a31c2645cbe7190a0d8c64583669aaf101c64a4d558dba0ec25c0c4d11701352e0f6820e99f306dc67c4d3b8cf61ad40f24d25836e071c3a746a7836e071c3f94085803e0b4c19b862d0636021435383609a3b20e468ac1d3037e003a687c2e3065234061848cf585123472671c757196a20d266ccc210c21331e2648d1299870aa41b34cbf898204aa649cc410f8d322e1578ad0990b05040a8868298e3348c5f84c3d85ae321260ec33b18012fc66a582ea978719cc3234a0980ea1fca4d2c3951412254a0a4c14909e5219e2968866884b18540f8842513491a9e05c86a6978300fc6454b2d827a25b250ec4170995273e0e885509183071446049238016003438e486783ea1592353c14910cd180e1588c10884b15b4491408f811e1a9c212408f8c06023c30e89431065251e66c87a8811f180c4a38b2d011e250c3ec408f811e07c4212860309c22a3c57c8a1d011e07c460183af011e15b430189cf05da0bac671818d0b2e154c1c783c30782039c2f8836695f3250c41a4a1d95f20a4c1764947965a2874198835506b2251c21284e70bfa180c44e87c305da02fc06789e70eae0c6c0b180f302552a3e23b856f076a2a3c2b24a1d91b21092507c6671a79109630e8425141d27d633489f4884b1094047860303e20c3c50e89430bfa20d45e1890d0d8620c250ec08f03e22cb4212834f061e180c3348c930dfe024c1bc80ad143a083a212c60317e218742128a0f928e20ca212c08f0bfa07c42128a0f02b6251c41a88170fe21cdc5e1880d12ba034c0618bc1106215b460183af086611043c88367038a0a5460e82129787247c63844258c06250c212833110d61f62212c60312861f645e187c302b6023c5968425139e30f43ab80cf01d510960ad87370fe2205c2fe860312da124c176898306ce040406982b5054204cc21282ea987b07c42b783b50ace15942f0852d13060d9c3c8838d052a30f25e1c15b165a1cdc40b808f0c360c5417180eb019e1d5c1958a57020a2f0c4e78367056a0a841b18c2f027224425e1c1f10ade0ed42b38bc30aca29b42f086490a5a2a042e3823499530b042e3887c991316ec2a84c7b820a2f6a4d2c1f11976300a047c08f134931c6486883093d721b43e4408f811e27ac353c6a71659316e06b82ee8d4f19ac3534bdb8016003400749eb928e27aa5d8c19b127527ae5ed8603105e27ac5da875693d7180c5d8808f0c3a20cc2fe853318b620d4638880d009e11044f58a83078e034c1d986d90da20e8c20384a70c6d31c6292856b123e0ed450b81f703ea29b44128c7114c2295c3f98a810e6a19f2638c7c3144601f262dc34f0cd222d43308d4f0bbe138c5404b5b921a20e24f5cb5b13d62a0a616c00d00161c825edc61b106d27ae55289eb12992c364fc87a8890714a430c408f8c06023c4a18774811f2f6c5968c2d0fb2035c586847709c218743ef83b508ea184c3ec80d709061f742b5808e985b187430182b116da2e2c1b382ed07b60bac09a80e70322082401f827b19152f6e3018bdb17e3250c4174bdb941e2d444d24bc38eae0ed426484c114da2a025e0cc5b190233da5cfc00d0e0d2e3e1718618965b186c3018afb9286)) (q (ReplayFast.packedGroup 6 0x35c47b8b1f0b3616ac50883db093624ca04eca53013a1df415883610f660cdc3e5833b06720cc41588847104e1cfc00e84e713120f6c1b38ad1027a1adc49f87991376210c2928485009e303c40989c50bf126ee2d48300927f1d7c16f825d14421a3c5cc84c5127d0c0659785fb03ce303c104409d8c420274392876b0eca1c5466a8ba70ec60c040e789bb112a1d9c05f83370caa2ccc6c04b3b80a203ba04ec62114a60ac404e8b1f16760d825decb1118d12cee19d83390c422e9c66a898912ae276462283db027a124c24d893300fa2ef448280bf1ade2b6204ec621163e2e9c5c5809d0f5e18845d38cd513120cdc59d809d85620272142c2850f912cee68d87c6813b2bc419c82b10b4a286c6548b2f0bf6126c37486bb03ce082401e809d17cd294e00e84e714a62cec3be873f1002209c15885d50bf217d420085db0c0a18a4315855b0dc2078c0d983668bb7175415885f50bf210045548afd0bb60cec33c8b1107b635d459a4b3b8c422cec3b287151552335419b87630ece073c4dd4b3b8baa18841588b3b163e2aa419c833b14d22e9c2fa859b07b6319c4ec4a53999a0074273877d0e7e20044138843056217546a38a5315e217e42fa81e303c210046c1862b12d61b8443281b3179d360e2008aa915fa0cec5bf853b16f6116423e8464999b188466687790c722e2c4ec89570b3616ac19c833b0936055c4734d8186c6194c0a28157188535de2e285bd153d06ce0a281b284830d841b182b5054209026b3c5c1150d2e7e0058b9e915f1e2c4578d66850b1d741428796868705141a14485962212126b8c5ed06c134e60c789bb9b7e26ea68dc75b0f2a09746778d71137532a61bf83850a79303e01e80e716de19e256cc25d15b204c25f3c2b115e2312a5e1c04f04112e666958a28971335dc4a14b878046297a5c2c3db12862e6448c4b7f8562346c10581e30cf3012433c4b3b807a00fc1044285850a2edc6c089ba80c731145cd404780161314098402580c606ac023802495130aac607495b831a256c0c74a6987020e142ac48e1831a367a459cd691226353401a838a8e331d0c0e3871e8afb072438c418f831e0a760e081b7038e1c2a0c7c763039a2dfa00ec2af031e1ddc326835d00d21eb400e829d0216370214ecac506c50076157818f0eee19341ae80690f5a0cdc3e2830d053a20f45c2801c853b1c546e041b382ae1a5a0c7c18f15120d7432682af031e07ec03487ad0f2606cc41e801d02f606343ac8b3b112a1f145e2829d004e0d9409e807c83670d7432682af031e01a43d686211a721c5432981b30f8a27645a78be707b615f431c41b384ba2f1412e8b87112906760df88e0831f22cc0c6864d06ba01a415787ad066e1f1416f833b06722e243c981b3033a063c17d8bc3017e124c5ca8d4514d12e261ae864d055e01a43d683370f8a22cc0bd818d0eb209745e2889491670abc326835d003a20f419b87c500d21eb438a8759116606cc12e8bc51add06ce41e833b06721e4c4ec83db136212b40d948b386ba1934157801d107a188419d83390fea1ce440d883911662e544ac839b0c76126c448851b0b3e14fa459c35d0c9a0abc00e883d1072351c3fa87391036031445984ad0936360a459c35d0c9a0abc00e89d910790abe4358b890c9a0d740348a310f660abc45987a71b652e06171832b144204143d48ca9153d0abe0ad8b81055d36a63698b429b3307fc0784027824e130401388af045e09a266cc8ad0d1f1a3c3af4b89855e063416e8b8898570c343be4b8990c225725c2c18d12252e06077820306cd0abe326835d055d2dfe0dd870c881b070c39742af80d20074157840d10d60cc4518830d19b625743b680bf1b311a3e06f876c881b00742068b510efa1dc42518db2881b00740ad8b7716fe1df43b587710c42232c32a85ab09a21a3a157ca310f6509162648da8803b00740bdc14d15d900766da8b8117121ce440d82dd1b821ddc15782a3170a0cc419d83390f8a0ca410d817b172a091c1228597081a19246158493003a11aa0bdc7770e721fd440d80bf01aa031417d8181001e074c41c8205041611840248a69165e14740bd85b519b1370616e830d115a2f1417b42af8e721fd440d86330eee0a8c1b28157028a37046e180e7162e0abc3294dc384161dda6e0c6550c0e18a4315820b01ce0f5e1eb89ae9b2322fc6c84b3b85be2cea5c4cdb50f262e0416e8b3b0f8a0cdc6da8b810f260b7459d87c512ce1ddc3ac8633053a0d9409e8001098213245ed85bf0ce61912157c20b04fa039c59a429d8c5a19543c989670eee1ce4157829d171202fc59c8b3497131e4c16e8b8905f52cee3ac825d178617bc5e284c105f62cec5ed437d8e9a037c1be4dbf8e861d8c12e80df0e1936f601a870a9b7700d43654db985ba0c3417b424985be0ca4324821b049136de16f83289b6b22cc6da886a92cf0b744b34db582b62d840ad89571b653416231839d10fe03c261ec0bf18792e0603487ad02b62e0468287a70f421ca444e868f116636ce19d815b184e13e44b6844701de03ac009887e8d1f0d9415a868e87df13041f74d0580d21eb40fd831303f6056c6ad836506620cdc1028d050f3930f61868d4c80d301a43ed87d9187a29543f04d7d81ae2bcc6a28d7c9b6309ec2ad4c3d80d230f43ec4daf9912) (ReplayFast.packedGroup 6 0x23c626289228b1b1634197488f8346218a430cc7518b91fbe1718974872f035c47883971b41168e2db85a30dd11aee28f85588843317469180c31875103612e87ff1add0d6e0ee8cc0807b010401e83c484931c8412e879683830a841a1418785fa0bd417087fe81eb09743ff409d808200fc2ae40978d761c6a048c0f50122035c4b48248812303d40488097013a18cc3d087a70e521e74316861b003a2aa427387b1162a194c32a8b9315be17343a38249098e061c1ad814503661a1c634870903e222343d781c105b10d6e07a8362830f356c3f7806081eb024404b833b06720cdc3ce87b90e561efc0ba4091812e02740bd861b003a02441248d97017e035c06280d50e8e131c07a878115b2237c3c740f58e521e845c982ab136e0d9409e8145197e2c5c3d78a890bb21a0c43281970a3a14fa048c33b0672024430d80d715aa0e0c4a180f502e90246198817b013a025c3a3818701221e0412e8301881a2e02048c18703f6025c04e861b003a05ec3a384c706620b8c6958b170f5e1ca43d387a106720cec15589b7151217ec2e685d50f6207c404885670f4a2a6c22281971ae9061e04b809d0c3600740bd8747098e0cc41718d2b162e1ebc19487290f4e0ce41ae83131ab61d9418481dd19ea0a240c3820919821e3c049872f0602010c03687a5026211dc1da845106b503d63048b1e812f025c0bd80f50842092405f8db888430cdc5ec874881eb05ec04b861b003a03d404e86330e861d9c263833700c2092409e80bf06ca2254155818e812f05ec04b8421187a092228ac37f070a15043fc424995aa291c12444218c36025c5c9817b013a007407a87250ed61d0c26386490b2e092405f80c501aa225469c82ab06ca10842ec85f4884304f40a2813114d600c40b7870c8493186c5c98d97003a139c1cc888e812f05ec28a809d05be186c00e80f506620cec19c898105be1dc43928743098e34ac3248d390b2e34a41558b0507f609142108779012202fc06a88950262063409e8249012e03ba048c0eb01da329c69b81570121145604e861b003a03d40bd82df0c9a14542c9c30d05ea0bdc4568dba8a63164c0c485308a2b1d0c26386491a72165c155851481eb186c15880f506c1176e05f8b788603013c2ed4285822a00dc17d40f5803a0ac404e8633066e03d40bd8749098e24dc00040f5850a155419c833b0662007427382dd056207ec04e8329149a2db40bd85db009e012434a86eb138a173407a83010a4a35a422b8861017e22540c6818103a608141c481dd140d0c062738d1b0eb608ec2638649136e34a42e585fb07f619e207ac2b116da2b4435b809d06720cec19884e701ea0d9c5cc89b70601176e07784850d6e0d0a142c337050a1cac2ed87c8850b0cc400e82dd03f60274142817b149a176c3ae84c71a560914570892780160034365428583f60cc416e832904360cdc158817b149a176c4208285033e16a41234861972a11a45ab8da915a1176e1588b6d06720cec00e84e705ba175453485f50bf2176c2008b7f184206344308b94813b186c04e4079924e00bc03c48c18ada23025bfc42716fd11ce1f58472804b03340124b8192ce2e0233cc4270cf108fe313823e973716745cd460185be2aea03dc60100f52c8e6cb8d8687af00f459143998c420f5a012c399004919e601e867892b707ec4ad436f83f60dba03cc3ed00f12fb61c28bec981f09746904b9b8c5e33aa03ec1fb00f9040e2928102921315b448448c18a4a23025ccc4c7098612f43a28a2115092ce66c682450f292c5e566864881eb29d42d48b2f033e03d2564c0cb151f0b5c1764a4d807a00fc39282b1041127162fa85f90802112221dc2b502a305441b3409d803a139c4e2873f1002209c04e80d708762e4c4b483d7111f2ce45cc443b904e200439f8339067605d606b8174813b271404e87b28383116426c409d813a27145cd830d162e211c0f881c106ca05144238b93104e200439f801d111e195432b8d851852181c2e68b570766159c073881308760f12447c847104e200427384cf151e204c52686530bea223c2fc4a4d908e1cfc2e685d9111a29dc59a884301ce29320e0c29505561e640e0820f05fa010c5644b17813a0c344e28b9b003a139c2ea8aa90cae0d841b182ab029a1e6458b81c11b3d2e6e0fd801d09ce0cc419b833906761f2c61582df12fe211c2ea882710021cfc1a983090126077404a855b1aba1a6c34b85210e0a31a45a34a118a4218424e2c9c50c42035c1768a110c1e12b458f891915aa0e0c2348c4500462e6a4e2c9c5137529760e08a5c97f707ec186818f05be0be25f3cb39166624ca5c9c157056a0d924e2c09d06620cdc38a8cd5138a1e743a48783061a070417e8cdb1725271604e8be70f421ca43108ba7163e0cec4ec8c45138a126c1b3815718952f9e3108ba719aa2c7c19d833913b2126c5f98c450e4e1e1c4828b85988e2ea24ddc6210ca635c431c409d803a139c04e89bb0efa1cfc40088270562322c5c2836501ae05140ab8b9907af18a431583d69733194c32a85d916690f5e30383d6970b1cfc4138801170926ee04e89bb17161c943b587710c4227645d3849b06c20d8c5908c46937726ec392876b0ee2294e06b806385da284430784ad00c62fec48c49c58c4218e4533849b13b126ee19d83390c42))) (q (q (ReplayFast.packedGroup 6 0x39c180c45908cd0b1e0e78973004e0b1a10fcd450d42115433d821f162228dc0738466815f0cc416e88d90006255c18080af072e2b9c3a1439792ae1dc41cb8493099213044b689270af60d9c15a889d09e62f9c2fec0ef01aa21fa1cbc95700c219244c187630bde16fc49384e308be12440c7811711290c0616e830d19b61b2c0e3899f05f109960cf820482271d7c262883c80db000c3d98007066a0ccc18a833106ba01b4273815b0cea197c16e89570efa30ac4c08cdb19ba024c2f2876d19ce16442c4898306ce1e6414a806f04c901b61988003107a138433285cd1002209c39f8113027a05340ab835f03661a54375806d0efa27140278bbd125901b63af82dd061a336c66e876d0d1e024c036877282270b744ab80898b261df2003c0030662001c3d9879d11b21eb40ad89570eca10cc3c08a3502f60c043a3404789c60fba003c0030662001c3e588d90f8a056c4ab876712ce260c3c14007808e0b7c1988091011232c42c98007028a055c0ad835f10361ce43bb891104fe09ec10285f5031a165c44a811f0c91001e19882df0b2632c407980af02260344003411392ae260c69c40af92ae1dda044c003066220f40ad82df06520d7433a89570cbe1df42c8828d13021792023c0030662024446b84e10cce19942e688270e7e0b7c1948591051a17944c0877d0562255c09e814d127e2e64629867d1512013c2fa81810a5a210c40985971615001e25281128007001c00180910f6a024406b880510561d040314007800e011c52a87390fea206c52940478006001c3d6863306620d7433a8661099e31ba003c04701ae024417689d70c120b4c16a82d7095a24640438ad5070623bc31c80230a7619ec00389c70d8e1acc36783450742022413d8273072e2f0c0d84087826a03aa023c0030f421ca43d384e70662138433285cd008e0d9c5e98c4503f21b840d9800317a61e9c3d081f9188a1b843768367029a1d1c394809100fe09ec199879d010e02bc3b24087810e18142fe85f50ab6165c31a85a50b5a1ec44f187af0f020e3c2a64087921a18e43d785970b5a1e040e28946808f000c198829504e60aac6ad878115ca1d1c02383350f3a0b8c3d48a2104ba34ac0b18071153e1cbc2278806808f000c3d087290f4e011a040cbd310b9006e03e813d12ad000e00d809100061f341998335012220144158741008d000e00d808106660cd40018157027a189c16e890d17a618ec31c8c4503f2239c24985ad120a01f44b98593010d000e0018366810f02fc3b889328007189c16e863916ee000c4ab85930ee1000e15a804712ae17c434a838100060dfc34483c11675020600d87bf01021f140ad8acf04e6021c09c8c6c810f128c048834517b21b22040c01b010e020403f827f04f609cc27387b90f7e0b745e98c4503f217e437086ed0892164c5e18766810f006c198813515ca1d24270866505ba255c3b38981061a336c66e80930bca30143dd8367130616242c8806d052a09943c1408180361ee43df872b008f2f4c62281f9170a224200dc01b0662011c5af881a808f024441583df07ba0f540448087010210b421384e10cca1fec482804719621d4c079814d01a212c4089404785be34ac194828d0b22024c3c78a3500e22fbc02386fc8ff70aac2d685f683131234083407381be35e200dc2df066202443fd813d029a056c00d832903120cc404887fb027a05340ad801b06be055c0a2831518522444136827f00e5143647c810680e704f40a6815b012230a416f832902ae0c541ae8073158a1d343a2823109c224542f28bd3188a07e44c086e10e861bb4057cc53009e2712039c2df065218cc6958073146a1ea4038850d178a003c09881cd14062874057887c8a1b0b7c6958a35065208c43d480710bea1694163897311e204c2163c0df0d9501ce16f879309c219940498c4b0b2219f41848a8700120c34262844f00e60b1c28680b708ee017a614c2df06521c9c3918739146a08c43d48d2b0d9a01c406f804680371fec1af8157029a0b7c19880910652086c6148805003531ae06f81d305f530a616f83310652086c3fd835f02b6055c0a6813d18521d3400d4c2985be0cc4194821b18521fd400dcbd313622a5c00d4c2985be34ac194821b04761384332828d0b2219f4006809307f613140398131017e291c5e989b100371ba434985ad00352a5e2568c288497037c3874189907e1e6c3b08a35046234ac689870f098a01dc54b40678312186200dc24b048e006c0334c4b8b222fd261ec27f0be930a62db863e8ff70d9c1558ae50ff609cc1b34bf38b4a246a3fdc7fb01d52f665e9863b0c7e278c5a68623080e1a023fdc3311896020c09c80d5018a0d9c6368bf3017e0b7c5ec863f05621fec4b9876297b302fc249895705be1d0c61e877702c62f625f9cbf31852319e256839b13c530a65f98bd318ce1694231863e97e72fcc6144c6797da31aa625c31501220c1c5bb891083f312b40fc4c3d8f521d8a614c7ef0f29305e04d89b4970f2e1c48c4bd98e861d8c6958a21026201dc5824b99927e1e625cacbed0a812e4e568834319852e060cd891896ff24643c04b7980ae00ea145c28b01252db603a8268962f04bc03887c095bf124c0c68a1495b3305c2a54a6b8926270a503c0dd1377069c17949759b26219249bc61b1375) (ReplayFast.packedGroup 6 0x1cb43ea87cf10f2129c24b82eb05e626c416a82d701a621721e5cceb0fba1f840fd8cc30fb2035c43687b707961f4c4a6813d07e22e043c243f184ba0fc43a7807503a204b40828c0507f209a413584230456113c16643f1999a097401b874e87971f6406b87e119d61f7443687b719321e1412e83cb074e1d3a1e5c7d901ae1f8467587dd10da1edc64c878504ba10d42b583cb06aa138463a8d890c2a15441f88c04879733ac3ee856b0fbe1f843ec80d710da330c39687d50fc619c43108aa915fa04e426783cb027a1e3c4da826d00921c5a21ac0d710da1edc12e8d890aa610d46024cfd83220b541754c9983363262547c0c3151d02065648080993316b464c4ceb834624643ec4ce58b4a18f2666c25d1b4e04c2661ca130fb132fe16989430c4e0b4c04788bb195618e420586e50a6e323e23f861096db1edc52087e087f309741fc8b6d0e9d25062928940952f26c454b8bd312d532062b88d8a962f023c169862d0c212a4e14f82b30d3528f625589e491db04140978b1700ea298a2c2ca3d003e23b418d86530b0a05cc05c8a9298eb138419480af0cc90546622849f09662244623815098df2f643c24c6d83ce1b561cf86d50d71314e00f8c58987b175c0f1855e98570acc1044c29872a1f4a602c5c50b7a2a725f7c19b04092cc60258b3097cf165c6984bd98b7e36aa5decd570a8126966a389a513a203142314a7b81aa29ea5ccc2b3053e22425cac6230b3e18da5c3c6d30ddd2e1619480af0cbd2d7e3ff8756967b090c2fc4b3b936218fc253896a8d77173c35d4b0b893e0d841b18141188d2b9e11883e704cd2b4e412822b1a7d237616e830d11b92b163c28b0915a52ace119832894cb000c41b4a5381ae1f6251ec33d063209e43294a37806a1d3a132c2a704c928766608c3915522bf40ee83af0662133c67e4a0f8ca2195c1398c208367056c279813916c22ddc0d94a0d82b612ac4ec8acf04e62ddc4e0887b09f22d8409c80a31221277e06080f093bb063c4bd499f8b66246a4afc7dd0f0a067c3b4494f8fc21e143db87dd128f16cc42d493f9b1e1f7248ac6271479060e0bf8183061124160d18b3d183523e616e830b061123c601a80310251239e09a80ee8f5302ec308467d8f52069c62e45f780060d7441a88e70cea000c3c885ad06ba332c27387f1102e138433e87ab11e21f0c1b389b10c7218fc48a814d0c4a173437283ff0bed19f627087910b5a0b7418686390c4e1f0c1aa891519b619f419448f19362189c11f88bb16e618e424085b70dc9239e00188350f22239c219882e91cf339446cc7c311af189c5e845ef8bde277432248af8b4a20c2428c1c50229201e0b98864837306e410847fb87020dfc68b87e48f7f25ac3128c5e8f53297c3d447b987fe1b923d4c2ed018625d2375c1ad190119ce06f870a8b271e0c4b3876689b70b8c2c94463894212542318b94858f24b4409412b825e02a4095417b892632ba001c091000605ec3da880510561d04339417b8122000c0bd84db0efd05ee0488003000d05d6304890c81131e2c2e388ae800705ec04482c70dd6199c4af80030fea206c39c81748dd70b1c6d780888c6b36b44d343d189422bda163c2c7000618d41638747141e0222163c2c700062e2c43583d089a717d459785d709a51b2605f894e89a7219442e84d30d050b1e04486671a7a000c5c583610e86259c15587448113022416387b31002209c39f8673800605d61b082a106c605140ba463590d61eb2163c08900060b1c06b894306c2182416a82d712322b5447783830c720aac011853b138e1abc15881b0858f1e9c39487a100060b1a1cbc1930cf5022616e83970112136e0018b8a87a337043bb439780062e2c16e8003109a0e5c186818f05e90e5e001884d0e4a1dac3b88d39072e1d9a163c36306c20514163439780060d845a782c783f22f4c623421f80860f42003c2dd061a2142001c0070122000c3da84db0b2e035c0488007100a20ac3a082ed11de2e1c1cb834306be30f2001c0070122000c42582c709b619042cb882b0e820b742c9877f12ae04f40a2815706be018418a821e8bfb124c32444db858e0d7400384db0b23139c33944db800e0244001884b02f6277c32442c7800e024416387b510561d0426d815b072d136e0038091058e1ed4415874109b605341cb44db8122001c41f8003109634f43b042c78122001c163883f02b60b744ab85930efd0b1e00380910006212c69e817b0ec1001e163833111b20b1c04884db06be056c0ab8145000e035c39c881b05da269c1698493122226dc61e44db95fe001a1cbc0d701220e5a163c003104e1cfc00380d701220b1c41e815b072f0bb41b382d304e6021c64789b4858f000c40088270e7e001c06b833109c2199417685cd0c1e0b5416b893d16ae2464043802302ea271c1398c3d0d9e14ec1d080ed077e17e2146c5f909ee1734506421f987a24420d9ca6509b502be2c8828d0bc901b62498000800f02440368007066a0ccc19888d9015e1e9c39487a10f5a056c4ab83bd08661a1c3c087090366124c24a8ab3164e136c3d78c2f0b32341459541b392da13cc26d85fd15e502be19888d9066a0ccc18a800305ba02bc09e814d02b60d7c56287f50e72206c0d985930eee01842498d45043e1e4c1638839161e19ec0c98b11119e)) (q (ReplayFast.packedGroup 6 0x1d54135885704560c94239809291d7135459084f28f1332ac5478c9b11d618ec31f82eb089e18940cc8788934f03cc4cbc3311961264600187f292830a9c2fa45558aaa2ad2390c5550e4114c62aa8530815f1554057401d928200724c0c555170924fe2aa893e92ff1554563491f9302007248ec97f00392426686801c9183230400e410382060072482c5551a1d230e461801c911b223400e4425884a0072463c9090039219e433801c914f155467a46c38d860072442c8a7003921de442801c8acf159c00e484798060072420ccb3003920ee50b801c9067231c00e4823952200723fecb1900391f7e5ef801c8f9329b400e47b1955a00723cbca19003915362a6801c8ef7247400e475d923e00720fbc1f7003907be0f7801c83d707ac00e41f583ea00721dac3b5003917862f0801c8bbf177c00e452d8a5a00720f8c1f1003915b62b6801c8adf15bc00e456b8ad600722f2c5550bc915a62b4801c8ac7158c00e45658aca00722b0c561003917a62aa85e88a5714ac00e45258a4a00722bac5550ae915ce2aa8572876f15541db45778aaa15da39ec34b0cbd161624d8300889f034c5fc40978cd2191a031c0970bb90076419801d00c6211a00ec0030fbe007441d866d089d097e0cd899104be0bca227c44f1b5e1ec2031c44f0f62035c41187fd0e7a018a1afc62d0b090bc643b81a90b5228ca157c31301370d1c171832880d3111c15985fa803b0074249844f0f623224419401d9066026c420890507a2113c3d8809b108223bc1af8905134e06640d68af310461ff439e801d194e2ac44cb401d855e1d74423844f0f62023c273864d00d2063404d884103521e5c4e6877b057e261c00e88230ffa1cf429d85390c9216fc61688ed0f92023c3168b1515de220c1788aaf02b2305a4d3caf312b20e6c56d4905889e035c3d848ef89462f5a424c1c31b290d7e22787b10136210406b884906be211a424c4a309d71694657435f9092000c3ef844f0f62035c334864b0b2e28fc0d487971a22171c61684e315d6301c33042f18d0629e444842af889e31843d842498746008401182f0843b0a841af896d185e125c09c88908137026c41941438336303204dc0030fbe113c3d8809b0eba29544a288470f922b843248a610b8230b208ec0dd11de008c17940e38dfe0dc204dc4a5089e270c3d8401d803a113c05f87b101362124071875d13d608ec419844f0f62092400187df17020fe408e866907ce094442340e3889e1ec4071877b1066007405f84a51352292c48240e3889e038c04d8849089e1ec4419801d00061f7c15f814317022b5c4fe8669108d050e22780bf13d61ec204dc833089e02fc3d8808f15e6007411d84e70c9a01a40a184eb113a269c10e84f9094a1d74517884115b627343bd844f0f62023c27382af017e2bcc41187fd0e7a21543e482d3162a03c44588aaf01360ada56dc44f0f62208c3fe873d15ea25644b5839d183528be5938846843b20cc10e80bf09d2119c3078a2e94f31bac57a4a2f9066113c4a187b0934f0f2c41944eb9066113c3d880bf043a13ac4d34905908e2c9c4e6421d8286113c3d8808f106602fc57988230ffa1cf45ac821d02b2310c3288a0f135e13bc2fc421d9066113c3d8808f16b2050c273864d00d202fc579801d10461ff439e84f309ee128c2528447108e1d7462186510c5a18a459387c912d621044828a78828702fc56d407f894a050a00ec833089e02fc3d888230ffa1cf43cb8bb7145e00745d988470cd221244db808f15e62b6c03f821d1986176469a8682998717cc27489a6843b2d6463a407f80fe087263acc43141e17d25d9c44f17661ec25dbc833017e113c3d88647108e2ece25189d6803b113c3d8808f0f2e139c411873d0fbe33241b3801d077a21344d38135122213bc13f85f8945f113c05f886d0f6104760718b81023a03941f38035145e0dda5c0c11715a52db61bd837505861e8a53cc8550ef526ee17286189347202c1b8443585ce0d1c21a41b983d206e24cfc82515a608ac08c826692d30b4c18f4949811e368a49ac0d3137509263cb8075049121d61f889908f73189424b86368b1b16b453c4455854e1152204c02b016d047e16f8d4d1226047c2c684088287050c279424f894a268a11ac24f050208d2390c2dd0652136c68046078dfe0dea227c6070d52181c185844f0f920d1c489803503061c82227c60712f6113c01a8720889f02fc419860706161ff439e800901c2042c22788a9031a060c4208331069e202c4248949012a2564316839b01d619543298b211666310a303c6070fbd1e3e0aa89568c0f000c419444f85fa0bd41708bb6886b0c3c49a43f995a604b21f8c5ad188a18e431f85fb0c4a13bc3dc43a9833e267a0efc14d019e25a4176836706760ce416a82f310ea03c20e7c6eb18b90706568836303820d82097c1cf0fc21f64251812f0f3e1cb43ea87cf1196181c3118625195e351423280bf01aa0ea40ef87dc839f1f840e785ad0f09073e097879f0fb21f842d287dd039e22541e5c0bf11710ea65618894825f0fc43f083cb0fb633ac3ee872d0f9e1f645b68a1309462a8421a812f017e0c9c657846b0342064420386850dae2eca097c25d199a04f427c84370e9e01d40978105180a0fe41d48422886b09746c443f187961f843c287db0336) (ReplayFast.packedGroup 6 0xd2440b842708520f041ca881f071e035c1e28771189a040a2fec597168116060e2801c896b17f427843c58852109c1e243df89462d721e2c04f07890f762d285f287ab000c3ea410f821e0bb21a4c8170692002434686010a32207c216842716ba17e42f984930946165c4138b270c861e3415585808693139c30085190a421814306842d084e1d4c3ea83490bf217cc15587e907be0f741ea873305d60bb400f81b10d5e1acc35889c70df21c4c06580c7096a18ec2dc47538d1a20ac300860d085a109c335834f0bf20a544298bb50ea51a3604786010c0a2c7a300c08f06490db60018816869310b421382b10bf10c96214842d0ab10aa60ad8367043a18fc2f884f8843b0ef424b84a702b62d845bb836710d625743df821d188e034c346805111cd095e0ad836710d609cc60e8b6116ee2e4c0ad836705522d845bb895d01a62182129c229012507fe0d18c9c805f16940d1891a801320bc004836c801f30ec69180dd190d002645587c5069220fc004834b146a003c0ff882f04a61d6425888ab0f8a002412b8325039a034465785970b4a09ac41c802f1add0c960ff882f04a61d642588a270f59095e1f3800884a722ac3e2800904ae2c3445587c500120d2441f834b146a003c03a8257064a08ac118867d03fe18cc129860114c2280a33ec82507ce34b212bc8ab0f8a0d2441f8009069628d4007867d04ae295a33ec009006a0f9c03a899f026223c408d87c08c03002403a813107f200a4082809314722f6a1a4c82f01221f6c0ff864d001218cc33786010eb20d241f387ad0cfa1ddc45587c5001220bc06b82e314c20d1c1bb8a1f133e2f6c2cb85c5174a20e21a4c349105e024418587da8c03206c0ff434983fe20bc32686330cde22ac3e2800901221f6c1a487590962292c50d87ad0b4a180441c434996da20941f3834906e522ae41788ab128a1eb2455c009142e1f6c0ff862706160b7455d8b5a8f8300240948ae718f519f60ff867d0eb21f043e2825b105d21d615f886890371c5441747c18cfa1f040b58a170fb6002418782bf068e0dcc171891d144219f4046881b107e22ac424c5e50a19206e0ff86330c9a19ba3e0ca170fb6002415f87f5142e0d1c3ed467d8012285c3ed810b0cfa1f1412e881b10921f043d6484980122f146b5481b801209744128ad30232212400747c183fe00243ed82bf04a220ba33eca170fb620b43e0867d0f591f0650b87db1342206c1b587c0903707fc42d8009142e1f6c15f87f50012285c3ed82bf0b2e34c4412800f036a2ee23fac30f06e11f060ff80090f8201c440547c1944604c2095c12b0f811e4e171835513011e262d2800317e618e40d681990c0a14f45478789080a325233ec967001110d611885bd04d1002633e87ad001233e43bb81ff0cfa1eb400484350f25155e1fe839f170e112221ac3a91a39002600481ff0f2616b441e882e81c312c46574009801219f43d68bc5105e19f43d680030aae1f6a004c67d0f5a07fc3c980091a2a33e441c83a90eed002600480e10eee19f43d687f5103607fc3c9843512f61f6a21ac2a7000621d2070c1ff0f2616b431988f70c7220fc31387c50bee10d43ed40098cfa1eb408582e10012038417d47f7815e199239cc571125519f60ff879310361fd439c85ad19321ddc33e87f7136218e431f885b0eb218943e2896b10aa0ffc53987da907b12c431f41ff942e1f6c0ff87ad12f228bc4dd8777105e20f40ff87ad142e1f6c085830b0d5227d45e2883f1152286441c4a2f8f2628bc50b87db03fe0c2c3d64a2f83fe1eb450b87db168a364250cc19f0b52150c1cd82a70bf6067c39c87f50c36258c102820b1596150c5978c7d0c0a0e744c5c98b08922c843778bcf10c926ee4dd8a170fb526ee0ff87ad19f225ea4ccc91d06b60c2242cc52d1375203e118809a81b31464047814101b20ccc13883608d8f17340b881770ab5050619a814106c5122e1558add109907fe41781ff06db000c3ed41ff905e035c179836d0eee07fc41e81a3033620e44508792883f1e8c195436d905e035c0ff82ed061e0b4416987c5068e0ca43038cc506830a0442c41ff905e20f450b889b14320d041698c5b01ae07fc41e836d0baa29e21b6c08f162a18b439c881b0ca2194c19f83d718562cd20ffc9250f2620f40d188390b8606340478b150c5a1ce40ee81fd03fe107c19f836d0ca217e44da80a116690db62e685d50a4a1ff41b6441f9552194c29287fd0b9a0db62b48551101e0ebc4cc4341905e035c50b87db107a1f1444d8a19068e245c517836d15220d040c681a3033620e43c985c314422c9c135841f09162f6a1a0c5d501ae023c39c881b142a0bbc304860d0c1e2aa457e855b16ae021c13d8b3306821c5c363814b0dea12da548c0d714f203b40ff891894f329b43c980d7125a203c48c818d034620e42e187fc94db0a9c5f74a2f85c60d1c18481dd01d604f41b8881d052a2fbc3c94a19907a285c3ed889b105e023c3bb80d7061e0bb44a282d10c1a1f141a3891d061217545d74a17800620ba4fec5d71b6127c62c488b493d727c418449cd956203745f6485786ea0a0c42c45a3845a097465b432587ce098214cc29905522ea211fc6270c7222ec11f84810b450a6616982eb032a0bb45a78c5306660a641b0411b8826107403a811b07ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f640aac34706160f9c1b9408583b620dc16f87370fe2186c24388350d36191c2f7847b13fe124c25e8757066205541b282a10109121e0ed8837090e1cdc3f8840d0eae24dc19c833b02a1121e45788f683b727540ed84e1106e121c26786f7132e186c4e441db83b6121e41a869b090e191a0edc1db0cb6133c41b87d90c36272450686fa83b71bdc16f81da9223059c04946fb80e61d5a32dcced0cb60b7c19586f7891a01cc083469b906a19146a785bf150112ee23e862b07b211ec41a849302161bdc34d86fb17d212ea34dc2a30c361cdc418819f0caa34bc105833b00921a6a37bcae1048a2a0225cc4b90dd21bda458c6670c8e353c458490f8b6623fa480c16506ed23d61a587a989c2198202cc0590425148e04786eb0a6e0b5c30880bb05d911ce28087748833023c35d8c3b14be0c8e1f2881f0a461ea2059c22b0fce0c8c04980b3015a11cc01d841904d501ce12e82df00e61fca478c25d141204c20f4c1e9140923764f386468257041409548cf897a130c0b648b1897a2a02455c80b0126227e0fb88f88a2f145c30cc2dd0c3122661cf88918da61aea445cbe100a122261b381350b5a17d41f8827f02a121fe368839e8f7f16b450d45618b9a158204cc0990ee106fe0df87be83ff06fc0ff4789837e1e2206cc1bf01b121a60df89cc83bf06fc0ef41c1837e0702371c1bf0dc508fe0df823e853306fc14c43f1837e0fc2430c1bf178102060df808090bb06fc59d4853837e2a4a41fc1bf152d20e60df8b06905f06fc5cc482b837e32fa414c1bf141d209e0df89a482a306fc0a84823837e2c2a410c1bf1229134e0df84d288c706fc231481f837e2172120c1bf04810d0e0df8342873306fc1cc4587837e161a40dc1bf1af90f5e0df83d6902f06fc6104809837e322a3f4c1bf17d91c5e0df87168fb706fc642407b837e01ea3eac1bf11610ade0df82b68f9306fc68f47c5837e33da3e0c1bf19ad1eb60df8c228f4f06fc62f478d837e316234fc1bf0d3d1e160df8b7a8eef06fc5574771837e243a3acc1bf15a11d4e0df88908e6706fc5b346e5837e1b92381c1bf119d1bf60df893287cb06fc1f246e9837e2402340c1bf0d011b860df86e08db306fc3744687837e1a1a34dc1bf0d351a5e0df8696811706fc0454695837e1a5235dc1bf12d51a0e0df86828d5706fc5334601837e24422aec1bf10fd14060f8888c89bb0b4c62d442d82ce202a213c0d11259088e06789430ead05ee3ec875711121e420b6ca9d024700340058990824320a4033c3e706f5009e1ee8003084e1da406f874f04ba06ec05f822300ce009c3f0817b00f9019e033822301be1d3c0dd812104ba1edc1298bd90c010486090822301be1d3c17081bb02c6024c1148261052a1fac481842d0a5a048c33285010cbd048e44587e280cf037c3a782e10376117c2ae8123022e019c26e849080cf048422f816d0162019c13046018fc2189c465455d8ed2037c3a781bb0aba04bc013c25d004e18022aec55d0ed1180631980608abb037c3a784bf04ba01f2216c12102c6024c11488f48853123c30c4253824209ac12982688447165c3b480df0e9e0b840dd84290fc216943ee852904461574093841704d610b4006812f097d157629482e1113214a412e82e10376180421681090ab9180652288208abb00344b8899304a604b2216c6a3045e0a0c1348071059910a606f874f0376009c324442792ce0f721efca2b00f9094e058825287bb000c3c24053869e014a1eac1c9113d0db62eb829b0bf10d260df87030e021b6c37083b10d75014e37f82dd12ee23e40f488690cd2014c251831111de1c740e38d9f1449014e0df88f903ba07a416e831119ba187440088430126293c28c895b0eda173c2ae8d9f00a62bcc2b983b907621b641e886e0801311440b38008864b0c340db81e919b6202c37f8059041d06fe0df836d06921e9c1ea8816837f0db41a487a70c3a06fc192881e86db0db41ee43cd88ee11d21e2c3b508ee0f321b6c52507be20242168771078a1e9c1b688270852109c1e0858d16820e3c3c685970d5506fe0e981be885b0f7c40483c50f4e14942b681c914e2153c215c03711b90f7e1b683df085620aa1efc3b5102e15ac1b68827085a109c3e483df0be611dc270859708ea2f9422f83a50c010f761ee881e864b146419241bf837e1bf21eec36d104e10b421383dc8857209c215842d0c4217f2285c50f0166142a389c1c712f51be6158893887ab25ec1ea46b190160dca2fec61b0ca10db62fe836d0fa917f635885fd0c891ac633686b1136e2d02359cb4118e919d61ae8ad68a1b0d54286466f807e34ea303c30f0c0d139e273866e88f3139c23c416b89ce05aa0b6c4e702d9133627384cc8997139c265451389ce19d2229c4e708a5139627384e48013144c00445118a220022287c50f0011142e285800882cf059c00444dd89ba002225fc4bf001112f625e80088a0f141c004447788ee0022282c50500111426284800888a3114400444fd89fa0022280c501001113fe27f800889bf137c00444e189c2002227dc4fb0011131626280088987130c004444b889600220b1c1630011131e26380088a07140c00446678cce0022335c66b001105960b280088cdb19b400446b189262d72346c5c110451806006800b0df915961da8564878b) (ReplayFast.packedGroup 6 0x7c4684424b9152092c38781d305f90c6e5ca8b2f0c6e181429e8d650736207a12ac2c300de09aa08dc80f02360f9c12a8b810636344c08283f900e201d4531841e8637097403b870f006a1d54014826b0456105405b809284ab046c1f3825d181e2b4c0b2899f0232041433e870f1a2607340e885c70f6a2114425831b106d046e08d841d14c2344a08dc11b07ce0f2208dc34702360cb412a840a8237041408d8d1288170f9c4cf840a8237097408d870e8817097409480350e1d0f2612e8b7504d50c6e25180d70b4a26bc4654319834a2a8a183c04918550a2e2608cc6818f1d042d28bf3033206b431c86090c0a188c31282ed0a7a18fc41e80c7080a1f0464a426f80061f8a0f5c1eb0a5a1592110c64907da088210ac80b13e6024a0abc3950a7a34dc2a18b2b0c16147400f80c908ca1a1424e84af0db1008e011802105e503662a185570bf5025e00d87c30f561cdc3f8809701b21dd4158836716920d844318335034206440ab878c81b3006c3d587370fe22d3c4318a8f031a0364199821510620a6446d885b0b2e007210ac6eb06860c1c34140d980361eac54788630e6e1fc405d862706c20d8c42688db05420d0c375883081770b4c18c836106c6218c4368a8f04de05cc1a1801f10c9025e00d87ab0f860b4c39b87f105da2c0c4318837003e025c05d883101b2031c0a0828b08760852145c01f06c20d8c150810d0fb6201c18b421580361eac04787370fe20cc419986970cf61b1c32f40d9906a085400d87ab10c606343ab88db13ce1324260884d124a0aac54083310eea149c2dd854b0cbe15c42e68c11101902ee3e1801b0f56025c41a82d305da218c00f87370fe2066421880d90176279c1d5878d05422b3a05dc01b0f561f0c43181a90f22066428c8097106a0b4c176801f0e6e1fc406c8d110c96165c2e3853d150211ec05d862f151e207c5a7878d07fa0a842fd40bb85a6023c0998611017619fc33d8969063609dc34b42158c86165c2e1848b0f21025e00d87ab0f860b4c176808f10c6007c39b87f10c4e235c45d885b121a04cc20588210666025c15882b50d561a5423f86af14b1025e3e1873700361eac169808f0fe2216c45d840b10420ccc1458627026631141768863003e0d9c56781570dca1e3423f8a1080371cdc3f8801b0f2202343ec8ccb012e20d407cc88906c1025e04687d90036332c567869b110e1d5a046c30b010a193c41a86471a9e19142dd8a8107920a0c0468373012e0dd2046c0850c9e20d432386450b760a0c6a78a810792085407c855506f605ac04685e5116a1f0c198865a8aab193c07c87c3066208542aa865b957a20da2aac64f106a021432285bb042a155445a464f810a006c3c8864f0eea0724188891311b1193e00d8791054e16b410a88d70f8617d42e685d50e7a20da10ac2150c9e20da1f8c1630125085610a865b0d3620d400d879102161fc435c87d919960fc44c146b9842a196c34d883500361e4446b88f50f851a6e08588dc8cb70854042801b0f221d5c32788370d3620d44c287d90cb6238a34dc64f106e085400d879111ae1f0c1aa87a88cb716ec458464f80361e443278cd51069193e10a86470986021432285bb150212f4323442b8a4a10aa10ac01b0f22193c41a8215147a1d5a10ac01b0f2208543ba82a70cb6021429ac30b0a69193e32780850a4a191c6a78a810912186232dcacf0fb1193e042864f1a0620d2327c2150eea006c3c880850b5a0a9c29285fb0bea11042e6880d085715ac41d4215842a02121e4c4c10c8d0856215880d061a0724292856d0a9e07c410a83c9108d10ae0e485250ada153c1dc842b14e1172610285f5031a165c3fe45358d5222a43ff44bb86661d4a1bcc49300f90a0e25e84c31501047e261864281f3006c41a8645023e191a042c0850f86006c07c8347061633141ba80b10dfe0b241418cd081f302143e1883100361e442d487370fe21f6466580f90eea17ec2fa85cd19da20dc30d83bf117a302c4ce88fd02b610f4327833b0eae1acc25d84f281f302143e1830d0d4e244a045c6ff06f102164188085011603e429a87750b0f202c0b38606830f1a9c0c340f9906202142c340f781ee03e440f45358a6a1dd42c3c01b077e1e4229ac31107d71bfc1b943bf8b52067c153820b0a8617ec63e8017077e155a045c08500361e443ec808b11ae237441a408b803626143c840859062006c3c880850eae10cc3ec88d7106a022c41b88e31a9e27c42e5408b80361e4421987d907d61cdc5778b150a6a20b435486b90eea02fc552808a8a6b16a4416877514fa35fc13243eb8c36187441b8535069e227c412408580361e44085899d029e1f64042861b106e0c2c29a834f06e6025e058816a810b042c418801b0f221cdc3f888d7106a021441b809711c6353c2e5822187ee1332042c84f0b522bbc58a8ca30eee0ab42c382210ea5006e1f585970036191441a401b87d60b7400d830b157622ba00dc7d9010a259c3ba87c30c4e18ec249801a87570cd4600428b82820544199882284c714943fe83ab0aa102a6135826301520a2a1f5c5c907d620d22e4c64507d620d42e185c70b7e20c454086470bde12243ab89670eea145c0c6897b13121f6228bc5170a7d121e188818687d7021442d87c283b70fac1fb85c882430c2c0904085810a)) (q (ReplayFast.packedGroup 6 0x136153804d0c8e1914263859713b501360cd87370fe219a43368837054e11041058c110bf6013413e85d10b2e16bc55384b484931f6412484438f56101e188818684931cdc3f8808f07d60c3c4fa883708820bc414482ed05d6034c0ca85e30dae21543e18b1515de1e34156804b088617ec2d7824885130c3c16987c305120d1c07143dd831a24ea1eac76507a7067c49d439f8352150a1b7c4450bf50d7e3ea8340869b2bcc40f434181ae34da193c2e715650b4631088f70b3e16c417589d90a4614dc64786ba851b16945ee415d812a0ad40ae84470fae0a32164c39f0042005c07842af8cda192a126c5970a8e15142b085f2841b14f459585190bb9063e31180b58c4a1aea055c5f50df617ca015c7870e4e0f743c8802b061e0c2c3b1878101ae02d43cc858501562e2408e84ad165102ae3c883dd00560c2c3c080d7016a1e640558caf094619ac47b879a816b0f74015830b0f2219f4187876301560dbc17183150f02023c06b835d0e4e19b4334879b122e02d45d287950c9219cc530848f0f2e1d142ea84a5135e282a05ac3dd00560c2c33e89b681570f74015879106161e0406b867d0c8e1e642c2830f0ec61e1c39380ab016a28546a2846b1a46101c08ec59b0d7502d6055879100560f74185878101ae16143c38727095a0bb4564811d05aa166c40f40ab8f2200ac1ee830b0f02023c06b8a490e8a21b43c1830f055e0d1c2c2867d0f0e1c9c65784a3095a059448082950502024c2fa8095016a17342888ced099e1e6c4e480870d6500ae1ee824d068e1e0c198820d0f3600ac1af87808057063c015878b015606343c883dd05921d8c1f583d50f320e546a942c9841a1e6c30d824d06620f741a387830c5a00ac3c58653031e0d3448880ab031a01f449c8493052a0dec33687990bda286a126c18f049908360c7879107ba0d3c335820d0f0227d41ba879902ca292c3a2420d87ba0d3c0c7866b03af02f447c418f81560f740c7879b069e060c0eb87811b7a1aa20ebc3dd031e1e6c055818d0f22035c19389f50f31063e1ee81d70f0634240ee80ab031e060c015878b031a1e443858b830ec607c40e58d610f29075e055818f030600ac3c5818d0f221c9c106876303ae209c385878103a61e520c7c61b00561e2c055818d0f220f743c3872706620d1c4058783012a18b41068763031e05bc3298aef125a31a413e8696841b02ac0c681fb0d72075e26e8790831f0f74015878b01561e443b1818f05d225bc32d418f831a218c3c0402b859202ac1ee81830e16354401a802b031e221410686a9076a075c2b583d308da1e5a106c0ab031a0b4416e82eb0f01063e30e82c9015606340c7820d03ba08141a08b630f2a146447f85ed0ab50d06055818d16fe1e42106c0ab031a1e441ee88f906121e041688c5a831f0b240558341031a1e441ee8763031e1e0462d82d10c1e0c24560820d03da21bc3a246b9831e1e02164c3dd10161e4435c813d02c20b2235cc3dd069e1e6c1a387830c5a0d0419880ab15520f741a7879b068e1e0c316861b10160254198818d0f221e1c39384990ec601f433e86530caa2bbc2688b630f2a09f43818696868302ac0c683dd049a0cc41a783470f361e0c35c866d0f320d7c3c0834109262d8c67287948d730f74126880b08ee002426783dd069e1e6c1a387830c5a186c1988654849b0f7412686b90f35093605581830e1600c401a879107ba1cf433687990eaa1e0433e87150e8a093409847558156060c38580350d520f7239ec79107ba0dd409e816505910d061ee8331069e0d341a3879b12221e0c03e862d0ec62aa424c42c995da1d12055c3dd01560d3c3cd83470f060cc41af897b0f0102ae39e80aa849b1e44079c13d15fd02f642b837281570f743c0879101561d1406d80bd06e60dd4079886d0f0503ce1a0809a817b1e443a280db07ba29243cc8c910cd902ae1ee87810f221e1c39387550f060b8c48b809b01e61f041448371052a1bfc14087630fee0b243cc867d015604c405f85850dc619ac3cd8621174e0c240ee8bf5040a09342bd81910d76207c52f845b01791fde3aa878305c60f7414483710dfe1d8c14a8a610f0219f459c898f189d0a2604d82e3104a0a244d947c186e60dd414088248eab1e0416989430f211cf64bd83dc86bf0b4c04787870e4e218c1af886c893307c42b784988e7317d42f982730df7028c15b46f78c42023c42d8a0a8d8f19b432346b98cd61ea2355c4b3093e31c462286ba8d37077452781f0877714642ea8c390a7a0eec2f9468184fe09d41b0467f951e19bc16a8c7280470bac6418c5705aa0b5c0118d5687bb0f743c841eb8ade07aa33ec7810f22284c3cc84930cfa1d1426084c9098e2a1c550857b0f0e1c9c06b8a1515e611ac0c6838f022a1e541e886eb0d7519f653587908ce716ec6b3465b8f021d1433986a88c9f07f42fa4039807233a224cc30f10161bfc4e5431d8a56165200cc499003213ca18bc3170c120c722c3c35505c60ca419581890fed155e16a811d0ced0ae615c8d4a8aab18142ad454b9a6a20fa097c12f0e95122e0e58738814313cc05084f0883f18b430d865509a2194c2e68aef0e461d3455481f1162a17445918a77152a159c60f875087d70c3c336858707d50266075809901d9102e3408a7e87f31a0438243c9861e) (ReplayFast.packedGroup 6 0x95612a802a82ab055401540a9815200aa11dc23b0bed05ee11d817a886b10d4015425384a600aa2d1c5a3005522c611d8cca90332064015406780ce00aa43ac875005516062c0802a9147231c015454d8a9a00aa450cd190055227e461802a9113261c015488791da00aa43ecc05005521be11d8ac4847f08fc015485d8476253a42bc23b12bd214652e802a908f3654015483f90a200aa2f7c5ef005520a6698802a903b08ec625407980f200aa407c8c10055201e646802a84bb097401547f79ad600aa3f3cd6f00551f464b9802a8f9335b401547358e6a00aa3e0cd1100551e6e51a802a8dcf1b9c01542cb84760b2a3cccbf700551e5640e802a8f2327e4015478b84762c223c3c7e700550f9e1f3802a8f071f440154781945a00aa388c87d00550946128802a8da3288401546a3926200aa350c8df005519d6462802a8ca3228c015407180e200aa037c06f0055096612c802a845308a401542bb857600aa118c231005508be117802a8b7f16fc01545bd8b7a00aa2e5c23b0b9501d603a802a845b08b401542bf857e00aa0ecc23b03b1075611d81d4846f08ec11b426984d200aa133c267005501de03b802a8b8b171401545c78b8e00aa135c26b0055170e2e1802a8387070c01541b5836a00aa0ddc1bb005507360e6802a83a3074401542c1858200aa161c2c3005518c61a380bd1a1104ae260812a854b0124152456993de15a2315c3111a9915862db8975031d085665e821489eb0e7440f423f8a5e1a8a0cac2d305d621b411f8195034e18c2268c67500550986450802a845708ac015410d84c200aa07fc4470bf2027c27a40a188b2134431583d90c3619442ec8ae911d61584579842b1942028427986830da21a84010810d017221945b280fe8b731ba438885b88c5318a45dd47638cce175441b475580361eaa3a2c5970b861d142fa46f38d0e1bca3a2c2a700551cf654a8b3d0bc514b62ea851f189217e427884f9056604dc34143bd868e28d44bd830b0e4222cc0e6852c87570ef41d587c905421a0a212c49908490dbe156836e8e4f142c14880928e33165c2d68b690aa11c2e0e9856b12550ce619c89368df7149430c46c3917e00aa35cc8f7199e16ac2cd83390676054457e89d908fa1b9233ecb27005509d62fd82750be51816001879e8ab318744cd451f8baa110421e8465059e194430286290ab21b845fe42cf8baa1104223843d09aa1a7c28f8aa7059e30f2019c1d10aa200cc685467391960f9c2cb899f04a1044e25f8112837b06f40154389801a002c1c4452d8a5a0e3232dc80d0946204a0e2c1c50055195e1f483f30995044e32b84c30225195e51484c71509180e2d685f48bc72a542f945dd8a3e2e6a2aac61d0aa91096212891c8b3f14040f8842513d50f1e2d385990c36110402783c70a7624e42f68d43056630bc32b81351051125e24b8d410f7115ce2538ba287f316141fc8b468ac334bc05086968abf14840f08c9e8a8f273c015454583e21b0a26ec5cd0c050c6e2518d450f720c6a20fc22305d9085e4b3802a82d714641ca839b00f502363ad808d14761d7a046c08d0eb501662b78058811b07ec046874711a61c644bd408d861e252c01582bf13ea0fac3b0841f06e205ac046821682d70c3c0f88cdb0e3e05ac0e18a50883f0cc44058095083d085e66081dd0422085c0da871e811b15142b882d307d614c430f862d163a2bbc187835d157a2c54198808d00560afc59384dd06e2124c5968750811b0b4c11d886d05d625140698195011a1c8c3a88b310f1915161f585310c3e2bbc187835d0a8a1cec3ad85d5157a2c541988cdb0e3a151c11d89450119151e1ae81fb005602ac15f8be68a8b15cc1dc82d307d614c430f862d163a0d740fd894b0c3e146404e8aef0baa2c5461c846501560ec436d88388a6b2dcc6494531861e27d425a87cd000e1ed41698afa89bb0c3c15f81c50b862c9c68581250dcd12d618782e3068e026c1848531096a2fd429384dc8a63026c1e4853109bb0b8c48b8855085310a408344b5964e0b8c1a3891710aa27fc083448786fe22441d14443888613e2002c00503c911962688c18888711f427b442b892a1192203c46508b6116440f4289898e2c9a124c85d0c7225d430481a705d5091615688fa811b1f64124802b0512101c416802b048a20c43ba808d106e0a9c2d48b54811b20c4015808d0f560a9c2d483bf04ca26e45978c7f0bea10ac2fd44078fb20914418808d04321eaa144c7d9051220c42d4840711fe086453e818d0f56121c3ba44078cd220dc33685a9080e1dd4153819f04ca2cbc2fa85fb0416150c215c5d9087a005c63644078886252c42a87c285131f64406842b080e0a24442448f8b5e17ca144c669106e17543d581fb0c361cdc3f8885505121f0c4368b1505d6034c33f81950abe178c6aa442b8fb219a441b848f0b9a1754215448f8eea0a9c2fa85f90b2e192424987750cd220dc33684470b5e1674153861b0e6e1fc429a87ab033608140ee875d1a8207840f186d90f5a2a542f18086849300ac026c7d90fe21cdc1248775009a0914334866d106e110430d82a7182217ec2e885d90baa165c2d786490926350465086bb12422a9a026c7751062013455b866c88db0a9c2d485fa809b1dd4046804d0f550a5e14b8b1a848b191c1228d0313a5))) (q (q (ReplayFast.packedGroup 6 0x4c401b474787ce0942260c4c1006d044e08980368e8707dc2b14547874e151a3a0c7b314761e72399c8c70fc11c8e54782f301a625d2270c4e1000d1c8653080368e3f034406787aa86830ef4001879f06821f4a387c30903ee024a348c231196d157600188308aaf0e541cd839d0e650a2e5b98766851312f42618a9c84df1e0c3e9424b812e1f62123c387031a068c45f871c8227042c089412f825e1da2114c1c3108d08763b481b380061dd20b2c647097a31bc32240b598fa157200cc15918fa26d2003c0070f6a08a43f18165109602d400c880502b621ac218836718c609cc0d98c45043908a60b2884b016a00643bf80070f6a139c62a882d006d059641b826f003214c43bf40bd861e02f2063c92f006d02d600c80b50efe0fac12540b5800e1ed440287411096031c40a8a8f188a05944228bf3051a243437583930169059600387b510962a3c00c88050e8214cc41b854b1286155c48c40c7800e1ed442580c7006e292c41b40c78496212c00c83b9018e21143bf81650452235c42a4229861e15c40e282bf197a268a063c0070f6a20143a08789018e2fcc3f18037105606a446e41f3819e00da00cca65003105261308591051103860f982291409006600c80e10fc5046e249867c81c300dc00387b511be035c41b4019800e1ed400c88450346303200cc0070f6a20143a08c7100321f8c5c5895702360cc43ed8b4904f61f3453686d08033001c3da81430292201400387b50e8231c412386bb01c2212c130867d0cda124c3488153029e0062123c0e11096001c3da857b02361f8c123867d14d620da123c0070f6a2494153819b0b3a1f34123821b0135046e070884b000e1ed4402874118e21e3c5c5895706621f6c5a4827b0f9a29b4171867d13fe046c6894149800e1ed40a489c3106d0526257883681c3001c3da88050e821aaa003c0070efe05244c6828b01c105260a480368def0a2401b428b8516092c336883702922c4c01b41498496238c0a4428b8292191c6a78d030516344c01b8837162612f21bcc9ab0cd9092e53287e2829321145328149000e09f43bf41498fc60c2c4bd86c30e1d04860b2803681c3001c3bf80e1106d046e261814881c3212c18582dd023621145b885ad0d52092c05f80e1006d046e42583a90b4a046c41e80368237212c090811b09ce1f340b2862706f218da13ec2a70b52067c47f85f500c716a40cf826504fa1684597806303cd18be4478c408c470f9c1bb452d8cf6325435a8b8312720a7c0f34483856e17ea214c03503b10b4630d82d305a109361c78aab04990b86170848284932a3c49a8248806f00dc3ab41ab8a7e14f40d5819719290a8e36882e30d42212419540f9855603e212fc2a304bd0eae1d58a8f0dd5088630d8b1483f3258c4708d3681e7188c2cd88ca801f2b245e981f9188a003c35d4037844200dc001874b122e0b8c0798525085103ce0798747044200dc001874b07921fb2212ca7715050d6e317880284431d2429680f3800625e43a540bd884a1512046c52512f635ec30c4037806e23b2029c6650cc225fc2f282210ccd00de0798747061603cc3a3803700a61d6c3548bc912f5014e046875f117a014a01bc0370e9203cc3a3805316fa34241ad875a806f00dc046885b0ebd00de2cb80f30e8e02343af85ad0b4a1d6c4548bcd0e3e00d401b82f50c2a1542029c761017a02343af80f30e8e1d3439180530e861c845be86f70eb51c863b080bd011a1d7c2d68c328def169418d450d828e1d4a05ec0f30e8e0c2c33580f30e8e0d3c05e8bca81e702343af874d0e46152c286808d0ebe03cc268450d811a1d7c28686210e860d743a6872301ae16142ea86f70b362e9c5c486ba8a1b25143a4876105c6026c48b80af0a190236046874912f214b64a28746811b02343a3834706161c82046c08d068e14b43238d031a9e2a1417189fe8a5b12d43a1808d0c3a1d3439186690cda1d842ea87450c92124c550852d1a462852046c75b0a3218743a687230ea219a433687610baa11943d68749011a18b43a188830a3e157c6b28865107223923d6c75b0ea219b433487610e9a1c8c10084b50e851d463a88743011a12d43a447938622244a3a8c75b0f261d445f58747173a35823c9c3b903f61d6c30e874d0e4629d43c987611872157c3d6874902aa1d1c3f6c7ed12311eb66a385190c5a220c5ff479393ea1e4c18587490e8e0b4c3f68c5a840318742ea8cc10a3e11940f185f911ca0acc10085990b4e1eb4473875291db000c3a547e982ee1fa433b485590aa1f32387c1cd0e1d238e185824a849309244d889750ac21e9a46fc2f310da066c46ec11b0f99236e4148990839f2a3c0e741238da234ac09141cf839e1f163e28d27031d236609184e30cc1231e00188348f07000c406471190ca051c34145958e2220a43c183288a5f14bc1178594918b170408f48c38c8e353c68184bd1539032622d80c908cd23065b488bf8b86154245ac1cd0fe50ef61de88308a832da414e877882d70e740b5446395ea150c4ac85410b4e118c28e8406877b000c3ee402784b6009c3a5402b877a00aa019c033005519ce339802a916735dc01542b9857200aa144c28900551036206802a8237046c015407380e600aa059c0b3005503d607a802a8293052401545f791e200aa090c1210055) (ReplayFast.packedGroup 6 0x20d404b80470f56136c5a88774808f056c03c80070fe21cdc051824115160d9401b8775052a09743f980750386043444480470f0d028e03c800702ba0cc43cd80b101460a8413d827f12fa313c2fa80370eea165c24187f2816301e400383310f36056c18a8139010e13cc05f80cf05c6295c3508493006e0cac091812b0126051403b83e9016202ca051c31500f21cdc3004097906a025c2cb8079000e0d74125866702b6192424984f90be22b3a04bc079000e0d7412586670f861cdc04b877502ea1f0c3f887370756315a04bc8fd02b60ac460585fb0bea276c19a8333087a1a5434386cf0e360b241064073906201cc51d87c280e703b43d5809700e603b43d58079000e00dc05189890ee9028e16f8587123d025e03c808586aa001a03cc079012e20c40768084812f01e40518cd5012d028e49b8078812f1cdc3f88079010a028c3ba81c506ba18cc3268671012e188419880f50d72140406c82e30da2048c14380e881eb0b8c4df815b006e0d9c091829501d3171435140d983be00da05dc2e30d46048a051c33907b610841a1875906c502161ae80790c661934338875480f301e404287ab01460bc441840a380f220d407a835d116203643ba80bb0f86028c2ea8367029a279c2c140a385c62424238879680f303643ba8175022200dc05d87c3106a03d406c877506ba01e44188101038a03a446782c1107e106c21a407985d201e43f88737029a1c7c1b380a30369044641a80d90eea06cc08888191111044605d87c3106a03d41ae84c700e61eac0bd81010362070412e80d90eea1fc439b878702da16fc08841c181761f0c6af8d2a836302ec17187c281eb20d432687f106ba03d404287ab0b22095c2f741878b8e33fa0a4c30d030d03d601b87f10e6e077c3d5808581761f0c06c84db0ee901e603c8149010a1eac06c82170ee90216042807901ea20c432687f10e6e0d741748591056a05ec01b871f036905ee41a80bb0f8603643ba80f5106205ec0d987370fe20a540d882b511122a0444380bf036b070454786eb05e506ce0da81c3132106c62df864882f70ba414a80bb0f8620d41ae81b2810b01e407a829501761f0c41a835d010a1d540a4817b036206ce46789e7100e1c7c62641b18c8e20d20bdc0790eaa20d40a480bb0f861fc439b815b03be13e427b80370926133c3e0864b0b8e0fbc540414986ba22c207ac29501b21dd441a80bb0f860d7445880e98c9a098433e81c5100e16444674079959e20d405d87c306ba01e43d585fb0bf2165c2e685d501d220c417880f482230ca419882411032236c01b40e981b211ca03cc35d106a03643ba80bb0f8601e43f7883080f317ec2cb85a90c920a745fd88cf098e01e206cc83501761f0c1ae81491062036400d82b102f60efc07485fb0bf2165c2e6876301eb19244678231063903a60a4883101b205ec1df80e9039a06ec4c840e981761f0c0a4883101b20ac40bd83bf02220b7c17d80bf01ea00dc0a68365184e0cec33c80e882230b7c2d385fb07fe100c0b9818d05f602fc07a8037029a0d944d3811082f7036400d864d06ba16420bbc18d0406319417d417387fa10042a140d98f56052439b87f10c9a202401b8831034620d41ae82b105e21be44dc8b0f0bde01242c889e7136e03620a4c64d106a1fc439b835d02e61eac404803704be05220b9c83501761f0c326835d00360b7c2c881770c922b842e08a8102e631ac4c8852908be2e3a0b9c35d106a02ec3e1801b0c9a16440bd817282ef0b7c46784bd098e32dc11987f303a60a120b9c2df0cfa103446784bd0d2102ee18a83370c5a1fc439b81730eea213405d8175842e1eaa0b9cb8d0f8503b60b980ed02b62ddc0e740ed81da05ce1bf828c81db05d417681f3011e32ac085800305d603b431285a50c7e1b94202828c81db32ac31d86390b6214dc64786e4802b18941f08003011e318c486855d151e18e42cb85ad092a0054069873701da06cc0b9868104f616042ad860d0a4219dc17541458bee1f0a076c0030c4a023c31d80150e6e034c23f843107c20d841b182a1028a0d0c3c68c5d14be2efa00ac3e118c6189448684950c7216b454782ed05e62b5416a8677002a03b20b9c17303660f846318625121a157424a86390b5a165c31d847d08fe10c41f183d9000605dc56a80870c021ae42c041778b2e2a3c04784310006034c0bb860d05aa19fc0d886890d9e0e8c39b878d0d0a051447386dd06ce01442f685f10ab630920d8c6c5138e020c1a28afd0b0105de047861105d605dc0d886770d5e020c362869915fa0d120b9c3e118c6189448684950c7216b431d848107c60b4c431886d063e0ccc06981730362089435e86ae83670f8463181b3092b10c40fd82b11716255c52684210dde0d0c340827b17862712241c819105101764088441011e07ec1ae873b061e12d44fa87c70a6a001c24a82d3162a2bbc01b867305de063402e8597090620c202ec2bf061e1b9c4148791104a017415c44838032120a24ac293092919ce24a835d009a21b433944958f5e1c4c24a4673896a1f1a24ac7af11a61c72026c0cf01ae013401b43cf86ba188465a83ce8143125405045b7895a16dc31b43f78ba2180a1f6c1c713790f3e3398036859b34ac01b4281876a0f3a11cc26b05020b3411c80b107da0fdc3b984cc8263)) (q (ReplayFast.packedGroup 6 0x7d4677803105f90dd62ea860286cf15743ee834706cd0dce2ae87dd06ae0d5450d81e886b3126407643558aba1f744bd855d0fba0d5401a83590366060c38e435986ae18cc11a43558aba1aa43ee403183b21efc018835486af0d5c1ac436791ae1f1a03cc1b300f10d661ac855d0fba046c3e389c106cb019c0b083e70d610d8e0b0809286b315743ee835705760d64033436185fa02fc4188ba7030d0d662ae842d0fb90aee1b98375057624421abc55d0fba16b408d885b0f8d06de0e381b70e39072e0e58308866b021414c8329103a0c220ebc1d706690d56249813086a3053c279434f8c2a2afc54c4065887201921a5c4e104050d1600180e88687013c537433b80de1074209840904d509560e885c504a90ce602a844d016d0cde58082fc866b08ac194433398c21eca197c48b07150cae03880750f461e62191c3fd028904060808768839f073c049431d8366080a189c1b303e501962da84a900ca0e4c20742e985ee0bd401a8b90859f090432542b582221eda152c0710259099632c82ee82e7067c30d82a51a8e16a454d82a704ca11b44948b2f02e6262a158c61b15de16a41538b1501421dda155c6490982090454e81df0a5e09743a781cd11290aa624982530a0613ec0688467076a3672151c25d00e204c2080c2a302021f72151c5330f9e1cb407480d719fa24b454780d71232250c0d0860f0d0a11a45ab8a5a8203068c010c10105e5004e010801313550a8604281f2815f021414c80af065104461168111020a0cba14cc085000d08262e684cf04110a3657287e084af090412b428781ae206c4d440dd85e60bac06e82d5103d0a1627082088453050403d4057820a2064088874f00ae01d4114809302c6114405b425f80ee09aa12ec0df0e9d095e2608a9c82d32c74191410b82161332094c10b02d1041e0858106806f04a401b412d825a00da0b1c163006d094e26380368497131401b4247897e00da038c071006d04960928036824f049c01b407580ea00da06fc0df006d045e08b803682c3058401b407780ee00da120c4c9006d041608280368233046401b423b8c9a164211ac64d09cd08ce32686708447193427242138c9a17a2106c64d0bcd001e33280068413197400342038cc2001a0f9c65f000d07a6335800683bf177c00341d786ae001a0e7c351000d072e1ac80068383178400341b58696001a0d9c34f000d06c63348006831310943b84187948e0fe203dc60b00f506065a6840681332b5404c417b813a1a7a0bac61f0a3d057630f82ce82b70e341234151870a1fa2019c5c300650536016886e829318742ad414586fe22620a0c61f0abd04d622c842a826716a41cf412b802e222a091c6210ca503860de80e082370c2c318411185ce168a086c5250e1502a63f580a8820300b452940f9897a1b1a07ac1cb190103b616e891e8123060411a401181220042074c0110fb103662dd8d58818f17e42fa84410b5a204a05dc3f1006d02ce45d87bc8163137c003407380e6001a051c667000d01e618581d680a72bcc17789591b4a1aea023c81900de070c135402d80060046016877505622b3c008402d805a1fcc02981fb008e05bc05180790f86011c29987f10e6e1eac16982ed01a6030c33b88628147014c3e180470fe21cdc14c87ab00f30c34454402d805a00440ad8053008e01e4186898316e101e602381cb0022056c1ae824b0f861fc439b87ab05a60a6417680bf044601d403c880d074e2de203cc513023625b2016c01102b600b4023861505ca1fcc245880d076e11e44648cfa80a700b41ae81fb0022011c03c80070fe2028c0588053106a144c3aa8c450551014e0e2835505c6170c2ca832b0d42062402940b188660042051c011052a2b3a00ac4e3000d004605188350e6e02c43f880f9008e005405980d9002217140e28079000e0d5440c80bb018d03660e282e3045a07a2008c0b1014620d462287370fe203e406c80370966127c35d80e900221fca074c7f10e6e297c20f40d980f2001c00a835505c6048a051c079000e028c00a40b3805a02c41748079000e00541ae835506262412051c355014502c600a802d008e01e400387f10e6e1eac3aa8667106a03e420683550545005603c80070fe21cdc1ae87c30496199c41a80150f561f0c31387f10e6e18e42cd85ab016200dc24f88230876050425d40b1808e1f0c313863b092618e42cb87370fe203e45b482dd042e1f443ba87ff04a601f200ac62705a618e42cd85ab104204cc45d833302a20054372402d808e00b42b585250eba20ec0ee85cd01621dd424581eb0fe502c615885c8805b2034016877512ae2e2c09a82b1009e0f6c1048b1104f62182016c047016601e4003850103e217342ef802d0162213433388c506622362016c56d0a4a0714451801d14e200b42cb8bc7042502ce406804701661dd42b684410f620aac0e288a3049a0072059c80d09ba01e4003835d08820ac44ed85970166144c324849306c223a427840b380f2001c331865e816301e411d8006808f02cc01b80b10eea011c41882f102921eaa059c985008d02c602388310b5201e4544819f012f23fc031407386aa1b42023c83100e620d403c80070fe21cdc04b80470cce1d5405883310fae090401b89e7030e1f040b18071186e2a02058c079000e028e33387a8808f) (ReplayFast.packedGroup 6 0x110461782090be5016617180ac808f011c1f4403b802a085c040851300621f8400a879f011e315401d81290fa601cc15082e30d420f642e680ad0bca1a6c16080588253020401885a508820f5c2f94127842e1e7a01dc7e10f9e1cb43db862707b6218a01cc075038600e401d4015802a087208bc5c702510056018827d0029017606b825a802b02045a8808101d22c4c1a2803101021cb43e780e900a61e7c16e83e3055615d400a82570c8205dc2bd805d031a0bec12e8127045e09a202ec14702b2187401885190f9e1cb449f882711fe0e6c0bd85ed0bae082c3a980e715e5005602e86490b2e31bc47f801508be0634248811705f505de018889d0e5a1f3c029879f1a8e124c12b896d09f23514279857b0fa6111c1d7819302ee060429d84d2875f10dc018893f11fe0e3c2f585f10ab2082c1d78cd285570b74155859718de117c42c851704ba30c21f1c6470c8a130463740538346285406b8af50942014a1f0c08505990d1610e83450fc22d440404345868a0f82191c7b909f22e541918c3485931ee431e85430a7e129c28d889105910f86040812f138221ec3db84cf010a144c10143db8f8a148c42d428d851a04ba0f9c1c103e50a160f486ff05090e160728130866b07a427e8622851331043ce4081836e0202142c12106ed083e0ef81f283b704840f481b30c45042608481db04d502061a2808083af12c44f240978b4a025a056c1d70125025e5648ca918ae18fc31c86eb095a063a040c03101020cd404b80a30fc216cc41e80e8812f0cd40408097006203a41de87e109c20a141018291010a1edc0498b730f3e0c3414486430b1225fc2e581f1082a144469280ad0fd6083a144c031066a03a41de87e109c2080c04287b716e61e7c14280d109260a242c7861908ae119a19ac3850fc200c4040809719361e7c16e830d10ba138419a408181021f840518164839707b40e543d984be070c3a7408181d202041a1c4b1068600c2040c0e9012e00c4040885104ba009c12f87b6810303a43e7872d0f3e24646338199035a32ac0404097812e0872094c5bf1609025e0948989012d0f5e2e682a0825300c404b83d70fc203a405181650b52067c4b18a7d0fa61384142847703be0a2409443d78062025c1de80e88253143c2858128877b12c41a1c0d109d5096e0d182f2812f08741a2803104b6025c3f080a304a61e2c1a184e1050a1f4c10184770e4d025e018825b0f16067c30185b3012d096e1a2825a873f037c4c8425b84b60e16051836984a6191a151ca3318b5096e3f0803106d203a43cf85a50c7e124c5f9818d00ba058c049825b0f6e009c44a41fd8b9a07042fa861d03fa293a02ec07d04be0a8c02e4369805e00c20d7c3951a6e150c29e8b2b003e147443486e90d5e06ba149c25f0e5d017612d809280630174421829306d200c462a87ae86d30174421839f0c420e141de836917a20eae187834706aa0d4c4884369852600c41b487ae873f00b43ee81b783d206da1c2c7f900621ebc02e884305261de439d86aa85270174421838519aa0a4a1c2c29300ba210c01887af0ff21cec1c283bd03660c3c0ca87c7058b0d4c0498161058a0dc21c2c38500621ebc02e884305261fe439d877913d221e42538723136206fa1c2c385077a022e0f4812103660c3c04543858526017442180310f5e32643bc433b832208b6622881e806f01c40988037020a132c3c0833b045a195a149c05d10860a4c418803114aa1eba149c02d052620c21aac2bf0fe90a4e3ee812100ba210c01887470f5d01761de805d00620d543368c610f5d017601887af00ba12d43e3829310d901761aa80310f5e19b402e87f90e761de44f4893b08aa20c4088c0d718b6285413282d505ae128460a405d90620d5401887af0cda06c408887c70442023c57782d30c661fe439d80d705de01b43bc82bf061e01740d08c7906e106861988abd093101761aa866d006201743d741258c8209ac0928071134501b606b8aa5034206441eb8683136a219409e806d15410446171809b0d421c84088823101260f9c38e892306e701c40b0824104b200d4098429380620a4c3d742e78b16162441d425f85ce044212cc5c704bd04b608282a5025a1e8c12c832c86d32dcc3e34367836a07ca1abc5cd06250d5601887af052618d441842e9891a0f9c15281cf06ed06de270831c816302c418e4031806206dc3bc40318aba1f74018884306aa19b4185811b05ba07ec17482bb84a60484030406780ce10b415d43558aba1f741aa83670ef21aa4185897b017e33bc361818d02fe05bc1538aa5040a0d5c68481830f8e06cc110861b15de21820c4c96d02b206221b3c55d0fba234c67783ed0e390d5e153855d0fba00c4421835706c306c403c43578ff21cec2ea82f582ea17e20dbc2dd0aba1f7418881b705e90d562ae87dd05bf053c4ca40318aba1f74185803084b70b7c0eb4137812605841bb4099966e0262018c55d0fba00c441884b101a20dcc2d6825b0f8e0d1c63c879480630d5c1aa80310aba1f741b38369101607a43108331155201c41a381210c36048c4e48629070a1de42a087f703e20d8405f8651026e2b8a1c2c07d0926141450d80b70b2e17b4021843f04d50d9e018855d0fba0d540908794806315743ee835502420d5c0f4836706e20a541ba80ed11f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa401a80bf03b224a40c1833108da195427680ea808b008c01687cf0e5a014c0744023802e005430d80310b52008c022876f061625ec354818d006a1c340c2817f11fe24a40c183b5066215a2022c0310b5225ec0e3818d11a623fc4428706804700b43b480e900620054016872d0f9e0284011801705ba0c3400a802d0fa61f3c30d803113320cc431486bb0db60ec461c856f03e2159c69282910595005e0188017026a0f540168017026a1e7c3d983eb0f421ca400a861b006216a42208c3f048a11b413a85fb0be61d9414a85d107920c3c3ce8aef008a0e4c53b83c0808b2a9c6c284f7066204f41b840178062005c09a8045077e1ca43d0803102e60052022c1350eca00b43cf87b307d6005e02280170e521e843d58053854e00c40cf80150b52028401182b1165e16842a183e512820914236839d0d8217646218aa7044e01fc36f40178062005453a82a70b52250423685d9087a313c4dc8b2f195204cc01f8017174a2c6c0f380cb0da90116018804505e21e92022c045002a186c01885a9026a1ca43b287b3096a1e745778b15048a1a0c35b8053032e0794660888480a700c42d488ff1109011601681350f3d00e641d82e70aca0a3c106402f802a22f40184025831a225c42b4023894216d40bb40158102005401782df010200e40188025002a008c01785a5186601142d287b903660c2c47c863f05fa0774253818d0632354c57a8b83028901162d28c33195202fc06f8ad50fe6097c3e1892d01d6051c0294039802a008c4ee802f8062009404080390956053c0178045077a16944b68322805f00940408039095600bc00a80310eca019445d828880cb0b8c1e48917015e1234083403981020094017803100721ca43d085a506361eaa029c5a50c4e18dc2b980690f722cbc18d8053034a0274032829f0ba617d440f827904fe0b6c19080b901d502760ac84ef04ea01963a9869710fe2caa01cc015004600bc3b282bf03660c3c04e8355027a058404981ed01d603bc01c872e80a716943dc82c900ca2bd40ac82750ea500be0298031004a008c00a80cd005e06cc07b82e3015a05843ca40f794761d9c1aa8bf3027a05840c6809311020ae2066c025006200bc06640f182320cb2066c081004a00c400a88ef061e1dd2060c161015900960118015010200c4012820b01820c2c16e80cd029e21c407540cd906a06cc47c830b066e077418c81fb10021cfc05f868f07a224b4075816f04be07d403d813d18a20182060c023004a082c10b877c813b06cc66d404380ee108a01cc0bf008600e2028c52b03be158a012c02500a21ecc029cc610101014601280810062014c02887ab0e6e033c0d1814f195a2e94177804512a2183416a8bbc80a301440124053802a0144298877480a3020400a81b1094a0c742678350804b008c00a8081006200943d9873f100220d406b80530efa06cc63c8354804b008c00a80310362014404e81b3063a083c0f980250182017454085c7059d00960d884c1004903065d082cf153d0276040803100a200540d88023013a1eac0d188ff0b2e192c24981b3063a133c27983e713f502760188519002a06c4040805d0e521e846a38313063a1734267814903c6078404e8c970b2e25fc0fe88fe813b351407f871109e5014600a81b10046014429881b3063a083c0f9809d09820904582409d8362192c012811680a3020400a81b10062146429887650ed61c943ba80d7123206b40cc8af30aea1e144b2853d03660c4c18e876f071e05ac2e684cf136a13dc2ac8043140100ee2608a80804b0d8c174402380460a9c018819f004a00540d9896111f1008e04080310076008c3be85b304f9008e00a8023004a06cc076403b8416009609a8031002a009401d83a90f6500ee0d885a906ae2502012c135004600540188765004a0f243a04025826a1d9401287a10e52008c00a8081006206c42d4814f109e091409487a50ade00ec07580ef019a030402881ab0d16147433d403b829e1294068824f17aa03c421b88d5043d009609a8023006200ec3d9809d0b66009204ec13500761ecc00a876511ae06a43ce40658c7a13bc1644063836a0d9c0f985cd0c060a5409b403b826a008c00a8031013a16a4012c0631281008e0188a75006208640118015010208bc01d85a90e7e20043be814f02560c4447f8441004a06340cb8065122630bc22182450be617ec13a87cb0b9e08f407b875302720c5a117c0810062005401182190b5208bc4a3825b04fb30cc3ba425b986606a43e1422f8b521df418888ff031a26f4347883503f20c9440942198046082e1b080148413037c1fa4023802a0204018802304321ecc487803b128e067c3ce8765035306d418782c482d704f40a38377052a224a011c03114ea008a064c4a501a203241a64023802a00c4011809d8a621d92011c61d0a320d740d4891905e602740268022825714642d4814f11fe065c29e884f048a05ac0d5812b13bd05ae0b58ac0807716cc255863e802b00b401d879f002a0c346dc8897115a28da01dc03b026b0bc4018403b805a00ea023c395026a2f5425081ae807703a4040803b002a011c093404b872a110409a89ab0782012c1d98a770db620e413a404798c2241c12f82e307c201cc0568c6f008e05b20bdc39d035a22da0bbc39b17a900ee016803a8253) (ReplayFast.packedGroup 6 0x54008806100621edc02d862d1219016e0308015002201140fd8029002e1f8402e82530f3e000416e8165027a141c284809700b602642cb83ad0102302414087d2813300a41298648812f073406f82fa80c3014c022806100bb01740184061805204840228017012e000403082531001025e09083470da2044c04e830b0f2901860188015008a351c01481210c36000424982530226351439f87b30f9615ec3168b1500c202045978bd5163619ec342839b060e1b6434b833f1642135c07d813a80c30c2c39f801700c202fc19b40618062169c00a861b162a2cfc23583010dfa20bc29d8bac80af186c1cc8098808b005402b8045002201843cf872d012e00c202bc061002a004400b80290fc2094c022879f0ed21cb43e780a9015e1edc35080b50682015c1528092816b00c43ea860f127a14ec48c40af808a005400880610f3e035c01487cf0732186c58a80988153011400a801100c21e7c06b8031002e00a439687cf0c3604f405d89b504da1a843db82d3167e366c3ea835f0169018600a80610052048400b8045006200442d28a1b093612b405487470ec902a601880610b4a32a400a80290242005c0228355075613443ce8729034206bc3d240618052048400b80a90efa094c1578117025a0182054c015006200a40908017008a0fac1aa83ab0e7e20043d987cb03420b4c1af8812813b04843d982af025a2e82022c0150022011401480170ed20c3404e40658176019204ec29d05fa22b412e4089802e0afc14e8355101601c408482a4808b005402280170052019c3be87f706223362033c2530d8d00a601480890f56033c0188067005202243d587370fe207fc41a862f002e02740d182ef0c1a0d1c29f86d10b2e0a0c15740898052027400d866d00a620d2033c0150052019c022883480ff0eac3e14067813a00a41f5877480530d0c04480d1013a01fc05489af08d6119c1c784570616005c0578017002a00c423b8a1d00ce0ed419b8b9108ea00a427f846e8153027403f80a9061603b2054c4af093a005404483b901a200c40548a4702962b546a380fe81db124c00a80d1006202a45238d47013a005c03f859905ba019c0838795095e1274068814b15aa24440b3826d0e1e1d4c0a080ec820f0d1c1b5800081130344018809d002e022408389528113204c044866d01f2130c4508b9e820f034401880a9148e2b546a3809d002e124c24e808913a2055c0c987848113204c07c8089055d02a61a180a8815f19b403340a9813a005c054866d01f21b1c45084c307d62c12054c07f002e1df404e83110062005406880af12a602a423b89af143a0d62054c8130ede19b407c8089015102be04e84930d8e005401880af013a005c03f877d06220b741d587cb03422662054c29d057e0c4443a80a906f502be249809d015e00c424980d1013a005c03f8ad5148e055c2cb82af0efa1fdc15f87c9172102be363881280ff0d0c018807f01a2291c56a809d002e02bc3d9866d00ce0f9c18189fb01d503fe59780ed188617cc2fa8449053e1bca03fc119013a0344018801501fe2b546a28467148e26bc1808af70c160fac3b2828b142a1bac083809b00fe1aea08cc11901ff027400b877d01fe1eca08cc4930d8e027207fc3ab0a69027600a80110e5a1f3c0748031002e034404e879f16e61edc0578769020e0d0451f8ca7035a06641cd86a101fe07c408d849d01da046208dc72d0f9e2a84180881f0af608342b34119802a004401880e90f9e1cb404e879f015e041c0688a3f035a0664653849d006203a41cd801500221cb43e7861b002e2a3c40f85d10e7218a207fc0e9002a00443e7872d013a03fc3cf41078b4e16643ea860f05aa0b5c6a4893d093a13d207fc031002a02bc660817b128603de30482d505ae2aa413d866e815f03446a38ba5034632b42d385990faa285416a849d103d027600a8011002e027410b8768813b005407480310022027400b87e102ca03446a380af0926119c2358af718521cb43e783b904520aa2057c01501d200c4008809d01a2052c6a387e10e5a1f3c30d8017015e0c54324859718de2cbc653847b073602e4076c0d10c3604fc066c087179e18a440f40b98e5a1f3c6218a0b0bea0a7c40b40af81d2034463c8000813b005438a80e8810300c400a85d511fe193c660407f843610ba032c13100ea1d3a029c015008b18844868030807f0cc41aa403b93da088c23a403586a600be1b18354804b090401d4023812608ac1964017805e00c401183d3002e009401a877d19ce25ea01ac0250046005c01885a9006a00fc3ba89630bb634da01fc66d002e008c01885a9062207e400d4035804a008c1dc8017006216a422080350be6173401f857912f61aa43ef8428807f00c42d48023002e0c440fc86a712f5009601280e8806b005401885a9077500960188023005a1da42d4801712c6063444b4023802a00c42d48023004a067c15383bf040a32a401f8172804b008c00b8025006a1df43368b4502360aea01ac0250046005c01a881306b220d40188519002a17542d488ff032e330429e85f50be6341c0f2839b055a1bc201ac02500460faa012c02d0fa6005c00a802d0ed2009407681f10ade15942b3852b05220832012c017005a00c42d4802511fd008e00b8023008a00c400a819f03f6186c2d4830b12f6)) (q (ReplayFast.packedGroup 6 0x7ce3b289ad0f49079e02783c2838f318c12441658ae6311467e87a702ca004c61d401d803a071c05441e5861a05ea01cc1330071078e086876c83c30c2c16e8a3d02fd077e16e830b19aa05fa000c34f0001076612a800083a70cbc00041d18df60002088c90b000100160028110839b1bdc00041c98a8e000206cc0d90001071e1268000811b023400041c5918600020e1c2e1000106f6460800081c3038400041bb83a200020dcc83f000106be0e28000835b1d1400041ab913e00020d2c5c30001068e5b48000833f203c000419d8a9a0002019c033000106661308000832f00142dc4193837a00020c2c7190001060e33e800082ff2dc4000417d800a17fa0bdc54500010436086800082ef167c0004173916600020b8c797000105be002848682d7340c00041698a0200020b3c26300010596002841882b300140b44157891600020aac68d0001054e2b68000828b2234000413f9212000200ec01d000104ee2928000826f20cc00041358ffa0002099c56b000104ae3ae800082531dec000412583720002081c1030001046e6bd8000823321f400040f581ea000208bcad9000104560ce80008213358c0004107822a000207fc7e7000103f639a800081f72f9400040f1994a0002076c8a900010336420800081972b8400040c99586000205ec005168502d6566800081632df400040af8b7a0002055c5bb000102a62a780008143074c000409d874e000204cc0050741025600283a28113171400040838b820002040c549000101d62a8800080d3154c000405d8a52000202dc5270001011e0e48000808b0e9400040318ae20002015c97b005315f4000401983d202c200bc0bd000100560da8284800b14cc000c0050002318401440058032005c07487ab061625ec36188b48003006407480190fe20064014801500621cdc0028201002a186c0188029000a006439b80450c66005c0158b2f00d2011c18a8aef04422184341831910ca32b43d5804912f61aa400081bb04120092024c1611155011e0158031000a011400b8047012900ae00c80450062001439b8017005200542cb8049078e1f0c406834700561a84390809b0da201040498787004a0f9c03883390709001600c87370052005430d8031008a0d7400b8775096a085c3e187ab15de088402d85191982175458b8465015620e435b800508b9016e022801500321dd425a87c30c3600c4014822115de005c1878365057e1cdc02e85a7136e016c012812519b6070c1fa405d80321dd40f88045002a12d43e1861b0052088457780170e6e0d74055805d0b9a0adc2fd84410ace2032024c0310b32169c00a861b00520884577862d002e012435f86e108ca35042f6847f09022c3c16c867b044a0b6c18f406582b225b202ec15918fa03ba02dc029002a186c198880b17e2016a029c3311551012e3de84b50edd011e0d18c57006101160298019106900d61878347006901060b083e70f46024c11580f104cd006601880150c3600a400b805d008a01040088769042e1e7c06b83d10e5a028405a801905460d046538081033206b429c87b701321a8462186b30be602ac34d85f509d209c408d40458ed60e0c10b87a08083017400a80310052011402080830e4a30e4442804b0e61011600a861b006200a400880a1008a12940a780d1158222940a989af109e183c1ce88eb0102310c329871704f609cc13b8af10bea032429d817c808b017400b89dd006200a400b805d008a011c03a806507a203f4040c0150c3600c40148aef162a028402e8011002e0adc578875280cb011c02e8765002a186c0188029002e011403a8aef01aa03140328ab902e2330402588850f49019606280d5002a18b401480310142186c0324075811201d42c94047808a00a401880150142017430d8011002e035c05a83d100320a8c653818d033206b429c80810132310c0238b150155026601880150c3600a41e880a1028e0332023c0310052005c00a861b00ba011c3de87670142004462180ab0bea09c44424081868e12d4368872107ce09645824045802e01740228029002a08d43be830f06c901d603a8dbf053a1e4a03ac62b1a71017600a8029008a004400b805d0fc208ec58983e280bb0174040807515aa2dac394408180ba1e845ce851480eb0174014801700ea02045898095811225ec01581bb039a1eea044c79d068e1a84368879b0e42024c1f3872f06e62a7a040c0450052005c00a82350f6605543e54075802a186c0188029040202846a38b1515de0124381807503261e1422d80c505b601a41ad83d10df9012635a869700920acc2424075872e1c0a032caf508c2155c231406185ae032c177405b812a2c8a022c0150c4200a44798030805300c402d8029008a03a409087f10e6e005400b806100ce20d44578a1b01022cbc2498065034632b463f853f0d4a1834227852c80cb1eac12f8b5f00c9018602d8029008a03a4090801500c220d403e8493115e286a030c0e90242094c03e405b808a1dd402d801700c1019609880750fe501861d580e880b701143ba801500b620d43f8873700621f0c03082d10f550186022877500c2016c41a80e90052048400a8a1b09260222030c04500b622bc41a405b808a0fac074404580a600a400b805b008a005403080110fc20174129879f04be1a8412e806480b7) (ReplayFast.packedGroup 6 0x20d43d980c101ca047c409877d12de2dcc0f487cb0542050c0e0824881cb04cc44280db0efa2dcc3e5814318c20922060c0630f6601b40d980e5003207a4045820f0efa28a406088131762076a072c7b3033a20d4400873f077222143be80e501d711540cd800481cb04cc06d8363036604ac182879481b704ec0e0874280c701b403181b300d207a41a540c182660652034c14f0e3e03aa031c06d00d206dc03180c114aa04b2060c0630706047c06084a3117602e2060c063023e20343ba807318c60592039c2e30e4201cc0568a8102c200de16181d901ca00da031c11f03661e943b280c1003207a4107806281831eac251804f0e520d744b6814703120a7c5a9408f85c61c8403980ad153e0764149406980da06cc0478069036d018e09081e90eca2a7c125807d00c6086a034c885094601a41c188bb0172071c43c87248173029c3b3872b01ae1b8a053c35d05c603043a34069910a04cc1dc87a10eca026c034879d0c4e232c2cb8133035501a639080688137128c2d684550b1a18dc21e818f044a08a2034c17300d20a4a047c8850f561dd4123808f00870484021810500f9023e3d588850eea023c39b809b0f860b4c313886d18c633f41038c4501a6056204dc721032501b6008806d013603a438a87e0813701b404d811f014e1ecc409820b0ef9029e38a811f0f5620341058774813701b404d88350f66036c13c8347110a1df4099813b02861b4409581f7041a20ea04dc88501361c54126409b8f5612c450d8597045901b60368011013603a43f0879f0f9e1cb406b854b10da1edc05c87d3014e24b43b440a783e205a40a98239035e02ec48180a7108d02e6008879f01d2035c30d886d0b0a188439687cf02521da45d38b2502ee021c05c811d971204720bbc61b0246176402b412983e204aa04dc06d024204a40bb81790136067641a881301ae047c496877c8137026c13b8cd509a1026e310861b13b2124c03e809b0ee905e60bb81210c361ecc310809b0401027e30d89391812027c590877082ef0f24011817704e60484008827482ef0f2401183150022186c3d087290f661d943d28621009e04c42db892d01de031406a8b210b5a0a9c3df8a0b06de2c440bc41318e420d1c09081730da22a7c1258130804720d43d582470f561c841a3812100461b44540823f026301dc1f38131148609aa094c06d024222140bb819d04d209dc094427990da1f2a13bca1300fa25143b34269824222140bb87b304031d944fb807c835701a4134419d82661eac3e1877505a601f411f82eb031a0b9c09a417782ee06743d98721068e0804442877d0336035c400826507320e3c01c81330c3603ec0d5419d824200440ce827599aa1d1a0cec721068e0b8c099822d1a522a7c0cac04508960f120bbc885106a1eac12380438e420d1c01186d1150208fc022844b008501b60f5806c823f07c40a982bd061e047c049406d80da0654036861b033a20d4133862101370c3c0bb406d833a01b41e4809b14621ecc139c81304e31df4136c0d71259026e0ce83c9068e026c30d806d0fe21cdc41a87ab101a1dd40e386d115020fec0448041046a2eac24b89ad13b61a742cd816e81370674390809b032b28c40c8c7b3025325143e5411f819a32e204dc19d0e4211ec3f88737106a1eac3e1811f032a07c418781af057e04a2036c19d110a064404d8267146201b2134c13311aa219c3974069813a06ec0344267906a318c08f409b833a04cc09d8347032628c4100883b0256207404d42018266087c3688a29008a03f41008068845b04cc09d88d510ce1cbc04e8080832704cc3f88737106a1eac0e386d11502011404480fd00d2064c3f94191833a06440f5ccb50665064623d88850e42047c0c8806d8266186c09d873f10021ecc3be87cb01ae0b4c3168aef05de01b441d833d13dd064623d88850e4228c408fc7f10e6e20d43d587750f860b4c17582ed13b2007c0c880c3094e08b2041c083023d074e0f581d2816b019c3368645016a191a131c0670cda191c130816b0926270c14140b5892612f44e180b484c319b43228647097a02d212ec66d0331096e1cf825c84b300443a7425592761c1a126c7f10e6e1aac3ba42499222086a123cc990ee908fe123824b0226284c54040af848e092c54f4023811202bc0118a80847b03a411cc81904a1074e09d84e1076a074c1e6422f90b61e720d5c13b08ee21da011c2470045042e244810a82cf117c0b840ff827606940d181bd0356060c0b3841719e609a433a80ff047108ae0c6838f00e908a625189e11195089e6a7816b0c8e130454f41658e6e1fc43e1862702c908963698098828b07040a2422393821f0a073c46b01ce0de20fec1a50f4a1d941ee81fc833b03a401687e10f9e1cb43cf828d0c42152c4658597033a0e3c06b8d32825b1fc439b81c70f5504162498a1311761f0a011c105025a05843d18022807304ec01c41ef8f561e944b78764819719240658083124d02ae04180ab02d905160f78144843f02240578a28843707a40da8622843307d40c9823f0019079e1bf838103ce1f9210bc13b011a1d943d281f3071e24ec0c680748417033c49642059762204a100c1930ed907fe0c98d50803b11040a9813b003907e622089ad054e0e3c0fc41fd83e61e943b2838f054e11040fcca8d00e9))) (q (q (ReplayFast.packedGroup 6 0x2dcc3e5802f0efa050c1a386d1008228a41fd80430006033c30489af0aaa316c0878d988087000c30e8aa915fa021c5998349168d01061a383e70f361a841f989110126114402a806f016d00be001801500122dcc2ea861d100207ec0178a07128603dc63b402f8f9600641d54009805e00640f48477001100be0ef802e8073000c258862115522bf450d81390b3616ac0688186805f00640db89d90032005425887ab0e3e093447b82ed0b5a0b4c03f400989c200240e782028033005400c814f15da20d200cc015003200bc0018cb5036623e44538db715ca088a017c2dd061600c402382148033005462a8b130f55005600c80150072000c01580b1054e0dd400dc1e900f1005600c83b9002a1cfc40087b300361df4020819b106a035c62d860f05aa0b5c132845516ae00ba020c01500321ecc0ed80030c3a20d406b880106ba17541cc8653066201043e58b1500ad0106390832b0da2087c0898a2908960114211401b8006200430e8121106a035c045830f0baa0e64329833101c5005600c80150036326400c80150036000c15385ad06ea180c11781e907ad006e09083b90036010c014c35d0e8d006e09087a10e521eac098807d0f3a124c05786270af62e9c00d81b303d20cd4101401b8006351457e8aa9028204e40c380d50d0a00a40c040158032006c0208015009a1c943b5854a809b33540454015808200543ba404182420d7400e80378e8e1dd200ac5ad11ee18e400a86270f85006e001801906ba1e84394876500361eac04586210b5a0dd457e8aa914360ab414d81390e2e126c25685dd0ea5006e00e87648033006c00c803700730c2c35480ed0d1d00de1e586a8806b185402e80970719006600c801b0322006c52a801b003229043ce402f98260262014c6d70131007601882bf035e0c3c1088cbd03da202c0174019803a006c1dc801f00321cfc40087b301d61df200cc3b900321e8404d8764803f06a4187835306c608d430340198946006200ec01b068e1c84368801d043e28a4002c0410009007600e83cf014d0076518808e8037006c18586a901da2d7a00dc8350e6e1fc43d581c700361f0c431886d1176216c6318a8f003e129c2cb801d06761dd200ec031057e0c3c07a81250fe5006e00188350f561cdc3f881c7068e00d403987210da21dd45408089008208d42ea8175175617e200cc87913ae18fc31d876b0e4a030c0698560802f185402d8926800b1a8401b80928007000c002808d01d2005c00c80c1043a109c13740198182023416e821d04de0064129801a803304ec07f878b172e07e200bc133000a074422b808d01d20b7409d802d0212046c05f887301510016016800501d21e7c06b801716e61edc171817108ae11a41c78101123206340814017800603a406b801704de00a400c814d0ed207c40a9813f02f6014400e80a30696020c17f816707110076626801c805303a439687cf034a067c0e68649043a26b42498257072215ec143401781d2000c09d8133002e006406d8029020207c409f815700a2039411b8171071603340c54029826604ec1718085065220ec40e812a803303a406b80030032094c43687b705c6006e0b8845f0195006607480d7000621b43db82e302e2115c11d8dad1a91005e0d2864915be04d2002c003002e001438f80190036013405a8c9103dd006e001895504b900660028003002e04ec0998155003600e40d981b1041e018400c802880c301a4002404d8f56050c3ba401b82aa04cc09d81a504ba060c09b81c902162f8c0b84005800600b400d8063002e019c04e804d03ce018422a800480c3005c09d81fd042d001606b819b15aa01840028c5b12722e0c16a8296809b005c3b2876f009a21b43b382e30e4205c4065845711a102763d5880d17621dd2031c067002e060c24984c10482018c172821880c7018c03681bb0016041c1c781f301ae11aa036c72f0e1a056c50a4063901a1dd43f98a81135a06ec024c38f020d006e0018017027604cc0aa801b007206c40b58647098200a6006800b005100e601c81f5025500e60018017003604cc09d8029013a00e2014c1d5070e02a200dc133034a04dc0ff81348007000c03180c10052006c41a87330efa034416382dd03660c2c18481f503c5006e031800300362b94074401b80520b74185817f03c207a40eb801a805300a407487150e6500a606081df106a1df406882c703be043409581f50ed9000e0368063005203a439980490006030410e8091822a1e2c30188d70b9a1edc27082988093018c03680290e6603a409d84a31866278c1c7818480530c2c02481b312f61aa403c80ed06e2028410481e9012200a432b8db700f901b6031801100da03a439987cf0e5a1884060821d020a09bc0278ba7022a1e2c3df845507ee2c4424d881f018a24b208ac0e905ba068c44a825b004e0ad2082c06d021a04cc39988f70b2e045412c40c183e204ac0f2406d85ba0c2c17b80ed01be1b2a01cc0390101018e03180e90e661814525806300da03041378105023e0874074826d0c09047e07486050e660e0c0a280bb01d200b406b8ad50a9608f2082c063018209bc07486050e6600b4251812f0f9e1cb42a58b2d0471030603180e900da03040e9800301d2040430240fd81fa002a072c15719750306031802d025204ba031c06d00c6) (ReplayFast.packedGroup 6 0x1754008861f024621b419887b705c61b44166811902da01dc40c826a801300043e7872d038e1e7a002c7330003001416e830b02fe0004015897b01da06340508254800f0bec05f8a24800b001c00281b6800f000c00381fb000a000400585d50aee004c15385f50b2e005433686430012020c25e8016802b08143d94013800209743d9881304160974009862d0f961c8412f83470da203f43b6401380060d74000825d1026013c39f85d50c3a194c57e88e7106a035c4da8b470e0a1c2442986ad0bf211140af400b8002001c0f380050026002c66a81210c4218cc0fd802900460f7a009c003000e188466780010282079c319800506ba1ca43d28013002a04843d581310f3a01f419e849314f635140be809e8017000c31085d50c3a048c57e849f188a12cc00c400780061754005861d000a001c00d80cf05da18243068aa9029227f453482f3034e19fa00dc0670006175430e8a6919aa20d406b8399005e32242fe8aa908fa04e426c84b70dea1c02003c00b000a0974003801b0efa292c126401b800e001412e800b0036188431d84b116e601fa00dcb7307561f2a003c00504ba002c1ae8121000e00dc3be40078006048412e801b100220d406b8399000d006e00181210c42001a00cc1390815002e005800504c2004e39480130f65002e002800b002b001412e87b300721eaa005c72900ce1ecc0058013800616b4310837515522bf450d829b055a04e423e868719c5002e03387b30c4204840018765000f00fc5544005800a009400f8001000e002c00a801880171ecc67087a4800f000c00087fb003e15dc00280070016004c220803d1762071c3be4013801600043fd801d00662514009801b1069004e220803d0efa189c4368863040e31146318a8f037e004c0a88948806700043fd87670f9602e400dc9ad088200f4103801a803b06cc00082e30e421a84368879b015a03f41b183e700e2017c1f48453016d002e00087fb10261cc43b7800b003a1ef44368207188a318c5478cfd01a6207a00ec1b300021c84368879b01fa1c1a003c0030002007c2bb8005076e1ca43d987a50eca07cc003844118920e3c047879d0c4e15cc019801d0946232c23c84f10b2e133c07d8474803b013c04a86d70da61a4c03580a5003a1a0a019c0131259006e001844118923114631801b002605ba00fc033003e3154199401f80660004002801f00760104220803d0ff6010c46b82d315f1010e0e387ca8083000c18781b300020edc15f8371027a0d8c61781cb099e185c23c84748077007c00088130f7a196c45d403380020c3c00281b30f661e942208cdf003e1e7446b82bf06e204f446687aa802b254400a4007800600043d284410e521e842d6836d045e17cc12287b9036a17342e78007099e30bc2788147094e1d4a00ec14701dd006e4a68aa50a19006662a8812802b31543be4009822e105c04040058006001400c801b0c3e17542328a69001200742208c3f007a005200ec0010e6203ac06b886d009500562fc85af0b3a2b2412180dc8013001400c801b0012110412780148013000c0c184930c3e17545348001002a2dcc004804a8037000c30f85d508ca29a400087a5088230fc2fc859700021e9422087290c66093c1138649092609042608ca109f2019454f84d501ce15ec1c887530536065a00cc003000a187c00085d5046a29a400c801b0016031c61f82431231006e0018005046a187c2ea8a690032006c18781eb06c9006600185d50c3e000439487b30f4a00643108ba719e203cc5a58441061e2a9c2fc829f0ec9006e00d827109460f3c45d82770ece04f406b894c80370004409865b079e02ca002c0030002203400283b708f21754220801d0bf2060c14a8493007625b4309814f0066006a002c041106a1eac65a87f10e6e071c13383470e421b445408089000901060018001061e187c2ea823514d2119400c81eb06ca002c0638441187e0a6c156803d0b5a16bc2ce8aa70972328200cc00300021ecc3d28441187e337c2d683648017204c3f28731038d0006000801900ce19b4041804101f205ac0058b910d51010600c8263000100be5b7848e8033000400c836100322d1401740318006175430e814f14d22ddc17a402f8006175418586a9005602c4076837d01be0a9c36682f48033000400c8025804a06c40a7831d099e06c46d684f2804b06c4113864702d6124c6448024803301a400180010032007401780d71912124c32485970afe2392017c0030c3e17545348729006200bc3b2403180061ca430f85d508ca000418784b50f3a068457782210bba336c2f1872f0b2e03d200ec0030c3e175453487370f5600743e184b50eea00be0ba82a70bf10076001861f0baa11941698aef0442177439e82ea8033000c00081a50306007424984c10482005c0e4801b002a01b400c8a9e8037000c0d280250fe6006617280e1042614ba00ac0d7034a060c24984c104822854235818d071e005c03a40098006053c1a884f916ee0572000c019005e006c001802f0012200439f8019002a0ee441a80d100021df418582dd02fe052c2ea82a7028211542fa89c50b5e1bbc03d86d3017a11a2000c003001220d400a80d1005e00c4023831100020be42ea80f1029207740888b90805f00640db8003002a00243d980cf100200641dc88350baa)) (q (ReplayFast.packedGroup 4 0x26000879f0012035c3f0886d0f6e0b8c1f080cb09263222003c00101d2049c00080d7000e060c249800b04ad001e00088b90fc100160038005130a00040018005000e1f3c39685d500221da43c5803101d203440a0814b08aa17e42fa802f0b3a24b4001844900f61bb4233849d0dc100460028007001a261400080030baa1f3c3cf80cf05da18340a48d7305e6069c07b4005805a000400387cf0e5a00443b48005034603a406880130e6606943248199092608ec2358049119d004e001803902ea337a002c00100061cb43e7879f0d5600145b987b70332060c11d86a1119e084c11880d88023000400380e901a22b940028199030608ec24988cf001711ac1c781b8800f002c003802d0006000466a80050baa1da40d686490c8a08ec129400b80160036023889680170004001800719aa001407480110c0a1f3c06b8c8910da124c3db86470c9208ec17180ab0732014c16640078006000430f80e900221cb42ea80130e6608cc31081230bfa0cc4267800b0f3e068c01a8015043a04bc44a82dd004e096c00387b7141603841938493059a061405d800d0822144200ac0010022049c005c001000603a400987330c422e9c2ea80110e5a1f3c30f80d70b0a21b4005821d023a282a009c001039a08ec0cc400b800600040d780e901ae) (q (ReplayFast.packedGroup 3 0x1e0008003000a001c3b4800b001202443f0400b8002001c3b4879f0016066c010400b80021e7c003876900061cb43e781cd0fc2003c0744007801a0004001872d0f9e00143cf80e9000e152c3f0800991360da2003c001000a000c3cf80e901ae21b43db8059000207343f0816305820942001c00101d22c4c00080e9000a001c09780090192000400180050f9e03a40038769025e0024005878b112a02fc12d8af300ba070c0fc845708ce11a45ab8493017a192436781ad0b9e1ba2005c1a3006a060c44a81bd09261b22004c0010f3e002406b81a50306124c12b8a1508d6016c1154007800203a40028007001a) (ReplayFast.packedGroup 0 0x168001000a000c00380e901a2217c3f0889b0389)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459265 : (runProg 6 (evenMask 217) (s2459265,get4 s2459265 0) p2459265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h94 h106 h107 h122 h125
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459265 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4099,(R u1 Z5 1),(R u1 Z5 1)⟩,Z976,(R u37 Z1908 37),(R u57 Z2921 57)⟩,⟨(R u7 Z306 7),(R u71 Z1158 71),(R u37 Z2285 37),Z3324⟩,⟨(R Z621 u5 5),(R u91 Z1372 91),Z2471,Z3752⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3999⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1032,(R u101 Z1941 101),(R u57 Z3106 57)⟩,⟨(R u7 Z343 7),(R u56 Z1191 56),Z2340,Z3443⟩,⟨Z689,(R Z1473 u157 157),(R u57 Z2503 57),Z3868⟩,⟨Z878,Z1735,Z2760,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1088,(R u56 Z2028 56),Z3198⟩,⟨(R u12 Z441 12),Z1220,Z2365,Z3524⟩,⟨Z761,(R Z1574 u27 27),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3937⟩,⟨Z901,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2796,Z4055⟩⟩,⟨⟨Z247,(R Z1123 u94 94),Z2126,(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R (R Z488 u73 73) u76 76) u106 106),(R u121 Z1270 121),(R u107 Z2414 107),Z3663⟩,⟨Z798,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2641 u123 123),Z3979⟩,⟨Z921,(R u37 Z1882 37),Z2850,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨(R u7 Z316 7),(R u71 Z1167 71),(R u101 Z2307 101),Z3351⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R u91 Z1389 91) u123 123),Z2481,Z3757⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2729 101),Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4129,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1050,(R u37 (R u7 Z1971 7) 37),(R u57 Z3116 57)⟩,⟨(R u71 Z362 71),Z1196,Z2344,Z3469⟩,⟨(R Z699 u94 94),(R (R Z1495 u94 94) u125 125),(R u121 Z2523 121),Z3903⟩,⟨Z882,Z1757,(R u56 Z2766 56),Z4024⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4161,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1099 u150 150),Z2033,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z447,(R Z1231 u120 120),Z2375,Z3610⟩,⟨Z768,Z1581,(R Z2588 u122 122),Z3964⟩,⟨Z905,Z1848,(R Z2800 u120 120),Z4060⟩⟩,⟨⟨(R Z270 u5 5),(R Z1127 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3294⟩,⟨(R (R (R u12 (R Z567 u11 11) 12) u28 28) u140 140),Z1288,Z2437,Z3670⟩,⟨(R (R Z805 u76 76) u79 79),Z1641,(R Z2646 u123 123),Z3984⟩,⟨(R u91 Z945 91),(R u101 Z1890 101),(R Z2857 u120 120),Z4081⟩⟩⟩,⟨⟨⟨⟨Z35,Z4108,Z35,Z35⟩,Z1018,(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),(R Z2325 u125 125),Z3375⟩,⟨(R Z674 u142 142),Z1431,Z2485,Z3810⟩,⟨Z866,Z1723,(R u101 Z2742 101),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4134 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,(R u101 (R u71 Z1997 71) 101),(R u57 Z3124 57)⟩,⟨(R u71 Z368 71),(R u56 Z1200 56),Z2348,Z3491⟩,⟨(R Z704 u94 94),Z1553,Z2537,Z3915⟩,⟨Z887,(R Z1787 u43 43),Z2770,Z4029⟩⟩,⟨⟨Z164,Z1105,Z2055,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u12 Z453 12),Z1235,Z2385,Z3633⟩,⟨Z772,Z1588,(R Z2592 u122 122),Z3968⟩,⟨Z909,Z1867,(R u56 Z2808 56),Z4066⟩⟩,⟨⟨Z287,(R u7 Z1135 7),(R u107 (R u75 Z2211 75) 107),(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3694⟩,⟨(R u1 Z814 1),(R Z1653 u94 94),Z2689,Z3988⟩,⟨(R u91 Z952 91),(R u101 Z1896 101),(R u56 Z2875 56),(R Z4085 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4115 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1022,(R u101 Z1937 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u7 Z339 7),Z1184,Z2333,Z3385⟩,⟨Z680,(R (R Z1469 u30 30) u157 157),(R u57 Z2490 57),Z3824⟩,⟨Z873,Z1728,(R u56 Z2754 56),Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1075 u69 69),Z2022,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z392 1),Z1209,Z2354,Z3505⟩,⟨(R u7 Z725 7),Z1562,Z2551,Z3925⟩,⟨Z894,Z1818,Z2778,Z4051⟩⟩,⟨⟨Z186,Z1112,(R u57 Z2070 57),(R (R Z3236 u64 64) u191 191)⟩,⟨Z457,(R u57 Z1253 57),(R Z2404 u43 43),Z3644⟩,⟨(R u12 Z776 12),(R u91 Z1597 91),(R (R Z2615 u52 52) u179 179),Z3973⟩,⟨Z913,(R u37 Z1875 37),(R u56 Z2815 56),(R Z4070 u106 106)⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1145 7),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3318⟩,⟨Z609,(R Z1338 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3743⟩,⟨(R u1 Z823 1),Z1657,(R (R Z2699 u120 120) u124 124),Z3993⟩,⟨(R Z966 u67 67),(R u101 (R Z1904 u69 69) 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4100,(R u1 Z7 1),(R u1 Z7 1)⟩,Z982,(R u37 Z1909 37),(R u57 Z2922 57)⟩,⟨(R u7 Z311 7),(R u71 Z1161 71),(R u37 Z2291 37),Z3325⟩,⟨(R Z625 u5 5),(R u91 (R u75 Z1373 75) 91),Z2473,Z3753⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z4001⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1041,Z1957,(R u57 Z3110 57)⟩,⟨(R u7 Z344 7),Z1193,Z2341,Z3445⟩,⟨Z691,Z1487,Z2511,Z3897⟩,⟨Z879,Z1737,Z2762,Z4021⟩⟩,⟨⟨⟨Z141,Z4156,Z141,Z141⟩,Z1089,Z2029,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u12 Z443 12),Z1222,Z2369,Z3545⟩,⟨Z762,(R Z1578 u27 27),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3960⟩,⟨Z902,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2797,(R Z4056 u106 106)⟩⟩,⟨⟨Z264,(R Z1124 u94 94),Z2135,(R Z3262 u123 123)⟩,⟨(R (R (R Z489 u73 73) u76 76) u106 106),(R u121 (R u91 Z1274 91) 121),(R u107 Z2420 107),Z3665⟩,⟨Z799,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2642 u123 123),Z3980⟩,⟨Z924,(R u37 Z1885 37),(R Z2853 u120 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1169 71),(R u101 Z2311 101),Z3352⟩,⟨Z652,(R u91 Z1421 91),Z2482,Z3765⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),(R u101 Z2732 101),Z4005⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R u57 Z3117 57)⟩,⟨(R u71 Z363 71),(R u56 Z1197 56),Z2345,Z3470⟩,⟨(R Z701 u94 94),(R (R Z1496 u94 94) u125 125),(R u121 Z2525 121),Z3907⟩,⟨Z883,(R Z1760 u106 106),(R u56 Z2767 56),(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4167,(R u12 Z159 12),(R u12 Z159 12)⟩,(R (R Z1100 u30 30) u150 150),Z2048,(R (R Z3210 u94 94) u122 122)⟩,⟨Z450,(R Z1232 u120 120),(R Z2376 u106 106),Z3611⟩,⟨(R u12 Z769 12),Z1583,(R Z2589 u122 122),Z3965⟩,⟨Z906,Z1861,(R Z2802 u120 120),Z4063⟩⟩,⟨⟨(R Z272 u5 5),(R Z1128 u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3300⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2439,Z3689⟩,⟨(R (R Z806 u76 76) u79 79),Z1642,Z2676,Z3985⟩,⟨Z947,(R u101 Z1891 101),(R u56 Z2862 56),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,(R u101 Z1933 101),(R u121 Z2942 121)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1177,Z2329,Z3380⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1446 u76 76) u124 124),Z2486,Z3813⟩,⟨Z868,Z1724,(R u101 Z2745 101),Z4010⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4135 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1067,(R u101 (R u71 Z1999 71) 101),Z3158⟩,⟨(R u71 Z369 71),(R u56 Z1201 56),Z2349,Z3495⟩,⟨(R u7 Z707 7),Z1555,Z2541,Z3917⟩,⟨Z889,(R Z1791 u43 43),Z2771,Z4032⟩⟩,⟨⟨Z179,Z1106,(R Z2058 u120 120),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u12 Z454 12),(R u57 Z1242 57),Z2386,Z3635⟩,⟨Z773,(R u91 Z1590 91),(R Z2593 u122 122),Z3969⟩,⟨Z910,Z1868,(R u56 Z2810 56),Z4067⟩⟩,⟨⟨Z288,(R u7 Z1137 7),(R u107 (R u75 Z2214 75) 107),(R (R Z3315 u120 120) u124 124)⟩,⟨Z599,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3696⟩,⟨(R u1 Z817 1),(R Z1654 u94 94),(R (R Z2694 u120 120) u124 124),Z3989⟩,⟨(R u91 Z954 91),(R u101 Z1898 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z4086 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4118,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z340 7),(R u56 Z1186 56),Z2335,Z3386⟩,⟨Z682,(R (R Z1470 u30 30) u157 157),(R u57 Z2493 57),Z3825⟩,⟨Z875,Z1729,(R u56 Z2755 56),Z4016⟩⟩,⟨⟨⟨Z87,Z4148,Z87,Z87⟩,Z1076,(R u56 Z2023 56),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),Z1210,Z2355,Z3506⟩,⟨(R (R Z728 u11 11) u143 143),Z1563,Z2560,Z3927⟩,⟨Z895,Z1819,Z2784,Z4052⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1114,(R u57 Z2074 57),Z3257⟩,⟨Z459,(R u57 Z1254 57),(R Z2408 u43 43),Z3645⟩,⟨(R u12 Z777 12),(R Z1603 u79 79),(R (R Z2616 u52 52) u179 179),Z3974⟩,⟨Z916,(R u37 Z1876 37),Z2824,Z4072⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1146 7),Z2276,Z3319⟩,⟨Z615,(R (R Z1339 u94 94) u122 122),Z2464,Z3746⟩,⟨(R u1 Z825 1),(R Z1658 u94 94),Z2700,Z3994⟩,⟨Z970,Z1905,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4101,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1910 37),(R u57 Z2923 57)⟩,⟨(R u7 Z314 7),(R u71 Z1163 71),(R Z2299 u173 173),Z3327⟩,⟨Z635,(R u91 (R u75 Z1375 75) 91),Z2475,Z3754⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z4002⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4123,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z1046 u5 5),Z1958,(R u57 Z3111 57)⟩,⟨(R Z360 u136 136),Z1194,Z2342,Z3446⟩,⟨Z693,Z1490,(R u121 Z2516 121),Z3899⟩,⟨Z880,Z1750,(R u56 Z2764 56),Z4022⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4157,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1097 u30 30) u150 150),(R u56 Z2030 56),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u12 Z444 12),Z1225,Z2370,Z3606⟩,⟨(R u12 Z764 12),(R Z1579 u27 27),Z2573,Z3961⟩,⟨Z903,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2798,Z4058⟩⟩,⟨⟨Z267,Z1125,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z490 u73 73) u76 76) u106 106),(R u121 (R u91 Z1276 91) 121),(R Z2432 u79 79),Z3666⟩,⟨Z800,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2644 u123 123),Z3981⟩,⟨(R Z938 u27 27),(R u37 (R Z1888 u5 5) 37),(R Z2855 u120 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4105 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z997,(R u37 Z1915 37),(R u57 Z2927 57)⟩,⟨(R u71 Z321 71),(R u71 Z1171 71),(R u101 Z2317 101),Z3353⟩,⟨Z653,(R u91 Z1422 91),Z2483,Z3769⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),(R u101 Z2736 101),Z4006⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u37 (R u7 Z1974 7) 37),(R u57 Z3118 57)⟩,⟨(R u71 Z365 71),(R u56 Z1198 56),Z2346,Z3475⟩,⟨(R Z702 u94 94),(R (R Z1497 u94 94) u125 125),(R u121 Z2529 121),Z3909⟩,⟨Z884,(R Z1763 u106 106),(R u56 Z2768 56),Z4027⟩⟩,⟨⟨Z160,(R (R Z1102 u30 30) u150 150),Z2050,Z3211⟩,⟨(R u12 Z451 12),(R Z1233 u120 120),(R Z2377 u106 106),Z3613⟩,⟨(R u12 Z770 12),(R u91 Z1584 91),Z2590,Z3966⟩,⟨Z907,Z1865,Z2806,Z4064⟩⟩,⟨⟨Z284,Z1129,(R u107 (R u75 Z2200 75) 107),Z3306⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2444,Z3690⟩,⟨(R (R Z809 u76 76) u79 79),Z1650,Z2677,Z3986⟩,⟨(R u91 Z948 91),(R u101 Z1892 101),(R u56 Z2863 56),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨Z334,Z1182,Z2330,Z3382⟩,⟨(R (R Z676 u30 30) u142 142),Z1447,Z2487,Z3820⟩,⟨Z869,Z1726,(R Z2748 u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),Z3166⟩,⟨(R u71 Z370 71),(R u56 Z1202 56),Z2351,Z3500⟩,⟨(R u7 Z713 7),Z1556,Z2547,Z3918⟩,⟨Z891,(R u107 Z1799 107),Z2772,Z4033⟩⟩,⟨⟨Z180,Z1108,(R Z2060 u120 120),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u12 Z455 12),(R u57 Z1244 57),Z2392,Z3639⟩,⟨Z774,(R u91 Z1592 91),Z2594,Z3970⟩,⟨Z911,(R u37 Z1873 37),(R u56 Z2811 56),Z4068⟩⟩,⟨⟨Z290,(R u7 Z1139 7),(R (R u107 Z2217 107) u123 123),(R (R Z3316 u120 120) u124 124)⟩,⟨Z602,(R (R Z1336 u94 94) u122 122),(R (R Z2459 u64 64) u176 176),Z3701⟩,⟨(R u1 Z819 1),(R Z1655 u94 94),(R (R Z2695 u120 120) u124 124),(R Z3990 u106 106)⟩,⟨(R u91 Z958 91),(R u101 Z1899 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4119,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1025,(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z341 7),Z1187,Z2336,Z3388⟩,⟨Z683,(R (R Z1471 u30 30) u157 157),(R u57 Z2497 57),Z3854⟩,⟨Z876,Z1732,(R u56 Z2757 56),Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4151,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1077,(R u56 Z2025 56),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R Z410 u11 11) u137 137),Z1213,Z2358,Z3517⟩,⟨Z758,Z1568,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3929⟩,⟨Z897,Z1822,Z2786,Z4053⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1115,(R Z2086 u43 43),(R (R Z3258 u123 123) u125 125)⟩,⟨Z460,(R u121 (R u91 Z1265 91) 121),(R u107 Z2409 107),Z3651⟩,⟨Z778,Z1606,(R (R Z2618 u52 52) u179 179),Z3975⟩,⟨Z917,(R u37 Z1879 37),Z2832,Z4073⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1148 7),(R u37 Z2278 37),Z3321⟩,⟨Z618,(R (R Z1340 u94 94) u122 122),Z2465,Z3747⟩,⟨(R Z833 u145 145),Z1659,(R u37 Z2703 37),Z3997⟩,⟨Z971,(R u37 Z1906 37),(R u57 Z2919 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 Z1911 37),(R u57 Z2924 57)⟩,⟨(R u7 Z315 7),(R u71 Z1165 71),(R u101 Z2304 101),Z3328⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u91 (R u75 Z1381 75) 91),Z2480,Z3756⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R Z2722 u181 181),Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4128,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57)⟩,⟨(R u71 Z361 71),(R u56 Z1195 56),Z2343,Z3449⟩,⟨Z696,(R Z1494 u94 94),(R u121 Z2519 121),Z3901⟩,⟨Z881,Z1754,(R u56 Z2765 56),Z4023⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4160,(R u12 Z156 12),(R u12 Z156 12)⟩,(R (R Z1098 u30 30) u150 150),(R u56 Z2031 56),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z446,(R Z1230 u120 120),Z2371,Z3608⟩,⟨(R u12 Z765 12),(R u91 Z1580 91),Z2579,Z3962⟩,⟨Z904,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2799,Z4059⟩⟩,⟨⟨(R Z269 u5 5),(R Z1126 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3293⟩,⟨(R u12 Z557 12),(R u121 Z1279 121),Z2435,Z3668⟩,⟨Z804,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2645 u123 123),Z3983⟩,⟨(R Z943 u27 27),(R u101 Z1889 101),(R Z2856 u120 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4107,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1017,(R Z1931 u166 166),(R u57 Z2928 57)⟩,⟨(R u71 Z322 71),(R u71 Z1174 71),(R u101 Z2320 101),Z3372⟩,⟨Z665,(R u91 Z1425 91),Z2484,Z3773⟩,⟨Z865,Z1712,(R u101 Z2738 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4133 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1056,(R u101 (R u71 Z1988 71) 101),(R u57 Z3123 57)⟩,⟨(R u71 Z366 71),Z1199,Z2347,Z3488⟩,⟨(R Z703 u94 94),(R (R Z1498 u94 94) u125 125),(R u121 Z2532 121),Z3912⟩,⟨Z885,Z1765,(R u56 Z2769 56),Z4028⟩⟩,⟨⟨(R u12 Z161 12),Z1103,Z2052,Z3231⟩,⟨(R u12 Z452 12),(R Z1234 u120 120),Z2382,Z3632⟩,⟨(R u12 Z771 12),(R u91 Z1586 91),(R Z2591 u122 122),Z3967⟩,⟨Z908,Z1866,(R u56 Z2807 56),Z4065⟩⟩,⟨⟨Z285,(R u7 Z1132 7),(R u107 (R u75 Z2203 75) 107),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3691⟩,⟨Z811,Z1651,Z2683,Z3987⟩,⟨Z950,(R u101 Z1895 101),(R u56 Z2869 56),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4114 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨(R u7 Z335 7),Z1183,Z2332,Z3384⟩,⟨Z679,(R (R Z1468 u30 30) u157 157),Z2488,Z3823⟩,⟨Z871,Z1727,Z2753,Z4012⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4139 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1073 u69 69),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z386,Z1203,Z2353,Z3501⟩,⟨(R u7 Z714 7),Z1557,Z2548,(R Z3921 u106 106)⟩,⟨Z892,(R Z1814 u67 67),Z2773,Z4050⟩⟩,⟨⟨Z183,Z1109,Z2064,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u12 Z456 12),(R u57 Z1245 57),Z2398,Z3641⟩,⟨(R u12 Z775 12),Z1594,Z2607,(R Z3971 u106 106)⟩,⟨Z912,(R u37 Z1874 37),(R u56 Z2813 56),Z4069⟩⟩,⟨⟨Z293,(R u7 Z1143 7),(R u107 Z2254 107),Z3317⟩,⟨Z605,(R (R Z1337 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u1 Z821 1),(R Z1656 u94 94),(R (R Z2698 u120 120) u124 124),Z3992⟩,⟨(R u91 Z961 91),(R u101 Z1901 101),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1028,(R u101 Z1940 101),(R u57 Z3010 57)⟩,⟨(R u7 Z342 7),(R u56 Z1189 56),Z2339,Z3390⟩,⟨Z685,(R (R Z1472 u30 30) u157 157),(R u57 Z2499 57),Z3866⟩,⟨Z877,Z1734,Z2758,Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4152,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1083,(R u56 Z2027 56),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z440,Z1219,Z2359,Z3519⟩,⟨(R u12 Z759 12),Z1569,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3935⟩,⟨Z899,Z1831,Z2788,Z4054⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1121,(R u121 (R u107 Z2102 107) 121),(R (R Z3259 u123 123) u125 125)⟩,⟨Z483,(R u121 Z1268 121),Z2411,Z3661⟩,⟨Z782,Z1614,(R (R Z2619 u52 52) u179 179),Z3978⟩,⟨Z918,(R u37 Z1880 37),Z2843,Z4074⟩⟩,⟨⟨(R u7 Z305 7),(R u7 Z1149 7),(R u37 Z2281 37),Z3322⟩,⟨(R Z620 u5 5),(R u91 Z1368 91),Z2469,Z3750⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1666 1) 37),(R u37 Z2706 37),Z3998⟩,⟨Z973,(R u37 Z1907 37),(R u57 Z2920 57),Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459265 ok2459265)
