import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2481744 : Store4 := (node (node (node (node (node (lf 286739) (lf 3557187619) (lf 9076843046387410583718) (lf 286739)) (node (lf 29139004497941) (lf 55531042054213) (lf 1007715) (lf 29139004497941)) (node (lf 123705863954585) (lf 51132995624981) (lf 3162371) (lf 123705863954585)) (node (lf 22542538801160) (lf 139103053717661) (lf 3285391) (lf 22542538801160))) (node (node (lf 1122313) (lf 101167217918116) (lf 15906726115) (lf 1122313)) (node (lf 118208171548823) (lf 179226167279687) (lf 17114783959) (lf 118208171548823)) (node (lf 1351717) (lf 1108007568553853078) (lf 3244303) (lf 1351717)) (node (lf 1053937981860438178) (lf 1843297) (lf 1409068) (lf 1053937981860438178))) (node (node (lf 9887797121271134789636) (lf 4501275802401721630746) (lf 8389500973) (lf 9887797121271134789636)) (node (lf 102815008776339) (lf 1925339) (lf 17114816731) (lf 102815008776339)) (node (lf 99517145063587) (lf 6376087579) (lf 3244331) (lf 99517145063587)) (node (lf 1062944631225090188) (lf 13060772241828668530722) (lf 139652204838996) (lf 1062944631225090188))) (node (node (lf 10805715081) (lf 11658617006051033448476) (lf 8523735147) (lf 10805715081)) (node (lf 6375596059) (lf 6510223377) (lf 69826438225983) (lf 6375596059)) (node (lf 8412490009117514285188) (lf 68725718556701) (lf 3227975) (lf 8412490009117514285188)) (node (lf 16040452267) (lf 130307497435301) (lf 16040452267) (lf 16040452267)))) (node (node (node (lf 10872832132) (lf 3959840803) (lf 128108608659625) (lf 10872832132)) (node (lf 46732801187861) (lf 117111747322053) (lf 67076786634802) (lf 46732801187861)) (node (lf 123705863905425) (lf 14765695186) (lf 3252619) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 9298154428528259072156) (lf 3219847) (lf 6789194545579406164104))) (node (node (lf 40134926016521) (lf 12349513892) (lf 9224444023324234498218) (lf 40134926016521)) (node (lf 87971199107208) (lf 15436792007) (lf 8389615723) (lf 87971199107208)) (node (lf 55528894275619) (lf 712777) (lf 3211543) (lf 55528894275619)) (node (lf 59926403964965) (lf 141302345474209) (lf 139650460008506) (lf 59926403964965))) (node (node (lf 112711552966797) (lf 1126004372998078618) (lf 68726792233005) (lf 112711552966797)) (node (lf 1286173) (lf 6241755205) (lf 2072701) (lf 1286173)) (node (lf 125906229436579) (lf 14698569883) (lf 3178801) (lf 125906229436579)) (node (lf 4228259887) (lf 15772475619) (lf 4228259887) (lf 4228259887))) (node (node (lf 1543675923) (lf 4228341791) (lf 69826438324327) (lf 1543675923)) (node (lf 3468267126628559306774) (lf 5839167571) (lf 69826371108926) (lf 3468267126628559306774)) (node (lf 3154452519) (lf 139103322218715) (lf 3260747) (lf 3154452519)) (node (lf 1450033) (lf 1062975421309026468) (lf 1450033) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 128108407095464) (lf 2483200005)) (node (lf 1677910035) (lf 125907571875973) (lf 2056419) (lf 1677910035)) (node (lf 6644080675) (lf 1761367) (lf 3326211) (lf 6644080675)) (node (lf 10994736874783114616866) (lf 69825498701855) (lf 117657945423896) (lf 10994736874783114616866))) (node (node (lf 110511187370117) (lf 3355754518) (lf 7315742765) (lf 110511187370117)) (node (lf 1269787) (lf 44535120437257) (lf 8523833435) (lf 1269787)) (node (lf 55528894308389) (lf 696345) (lf 3195163) (lf 55528894308389)) (node (lf 97318390292621) (lf 9445746397716005126304) (lf 1835104) (lf 97318390292621))) (node (node (lf 1433745) (lf 33539064504349) (lf 139104127590605) (lf 1433745)) (node (lf 121506840682637) (lf 15906480325) (lf 68727664771132) (lf 121506840682637)) (node (lf 99517145063557) (lf 68725718605909) (lf 3326269) (lf 99517145063557)) (node (lf 7449468971) (lf 55531981545509) (lf 7449468971) (lf 7449468971))) (node (node (lf 3025491222364862709779) (lf 8523341871) (lf 140203773452463) (lf 3025491222364862709779)) (node (lf 10671579287) (lf 14430150867) (lf 9445881521099734106302) (lf 10671579287)) (node (lf 6912598055) (lf 123709890928845) (lf 3244369) (lf 6912598055)) (node (lf 3288670225) (lf 60480052543558) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 13221568645) (lf 32988906012708) (lf 7449960491) (lf 13221568645)) (node (lf 5838659603) (lf 954875284611965060) (lf 1859763) (lf 5838659603)) (node (lf 11476983971) (lf 1108007568553951430) (lf 3326217) (lf 11476983971)) (node (lf 102815948431523) (lf 140202833862815) (lf 139648178307096) (lf 102815948431523))) (node (node (lf 110512261243017) (lf 12416516248) (lf 8389501029) (lf 110512261243017)) (node (lf 102815008792731) (lf 936859236700815496) (lf 16980599019) (lf 102815008792731)) (node (lf 55528894275589) (lf 1794139) (lf 3178789) (lf 55528894275589)) (node (lf 130303739076749) (lf 6913040483) (lf 2080894) (lf 130303739076749))) (node (node (lf 3288473609) (lf 33538661785629) (lf 1135037413930598604) (lf 3288473609)) (node (lf 120956816408716) (lf 1712209) (lf 140754468946140) (lf 120956816408716)) (node (lf 125906229502117) (lf 68725987057741) (lf 3195205) (lf 125906229502117)) (node (lf 11879702695) (lf 55531914428452) (lf 11879702695) (lf 11879702695))) (node (node (lf 945853788618670227) (lf 140200551866527) (lf 7382859856) (lf 945853788618670227)) (node (lf 53328528793625) (lf 14430134419) (lf 9408965512754617893054) (lf 53328528793625)) (node (lf 95668787273890) (lf 123709890863261) (lf 3211615) (lf 95668787273890)) (node (lf 97318457376912) (lf 131407277777063) (lf 97318457376912) (lf 97318457376912))))) (node (node (node (node (lf 141839281831940) (lf 3557187603) (lf 9076870068535266164902) (lf 141839281831940)) (node (lf 29138736029701) (lf 55531042086981) (lf 1007667) (lf 29138736029701)) (node (lf 88521223381137) (lf 6241820693) (lf 3195139) (lf 88521223381137)) (node (lf 26391030841352) (lf 139103053652125) (lf 3309935) (lf 26391030841352))) (node (node (lf 22541666164741) (lf 12349513906) (lf 16846266603) (lf 22541666164741)) (node (lf 117658348617879) (lf 127008023060679) (lf 16577781975) (lf 117658348617879)) (node (lf 29139809902627) (lf 9076798001593970114710) (lf 3260687) (lf 29139809902627)) (node (lf 1053944579064430763) (lf 6510338141) (lf 102266661453876) (lf 1053944579064430763))) (node (node (lf 95118293082253) (lf 4501284809600976371738) (lf 7315497005) (lf 95118293082253)) (node (lf 120409073868947) (lf 15705260236) (lf 17114816699) (lf 120409073868947)) (node (lf 125905424130211) (lf 16846135515) (lf 3260715) (lf 125905424130211)) (node (lf 1062946280693858444) (lf 15504023779) (lf 139652339056726) (lf 1062946280693858444))) (node (node (lf 11879587985) (lf 11658900734477227884572) (lf 8523735143) (lf 11879587985)) (node (lf 4228112407) (lf 12396644407632368042000) (lf 69827176546398) (lf 4228112407)) (node (lf 8412526037914533249156) (lf 68725718491165) (lf 3342663) (lf 8412526037914533249156)) (node (lf 12819226791) (lf 1062977070778040516) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 3959840787) (lf 128108608430249) (lf 1089541)) (node (lf 46732801122309) (lf 125907840344261) (lf 2056439) (lf 46732801122309)) (node (lf 1335331) (lf 14295908548) (lf 3260675) (lf 1335331)) (node (lf 1400875) (lf 1826911) (lf 1245208) (lf 1400875))) (node (node (lf 40134926082057) (lf 4228177943) (lf 1941613) (lf 40134926082057)) (node (lf 101165808427158) (lf 1646665) (lf 8389615707) (lf 101165808427158)) (node (lf 29140078370853) (lf 5839069209) (lf 3227927) (lf 29140078370853)) (node (lf 2213825486369090469900) (lf 1153045214564942032) (lf 1638472) (lf 2213825486369090469900))) (node (node (lf 918820095555379332) (lf 1126004372998013082) (lf 139104127639781) (lf 918820095555379332)) (node (lf 51131384569883) (lf 7315628109) (lf 68727731888189) (lf 51131384569883)) (node (lf 99517413531813) (lf 9224371956933029675162) (lf 3326257) (lf 99517413531813)) (node (lf 7449485359) (lf 15504007331) (lf 7449485359) (lf 7449485359))) (node (node (lf 1812111379) (lf 8523341883) (lf 13503584176538450182190) (lf 1812111379)) (node (lf 10805829787) (lf 6107603027) (lf 141304358887647) (lf 10805829787)) (node (lf 56628003282983) (lf 123709890977949) (lf 3293515) (lf 56628003282983)) (node (lf 3288719405) (lf 1062977070777794724) (lf 3288719405) (lf 3288719405)))) (node (node (node (lf 4630683653) (lf 12550824099) (lf 1925227) (lf 4630683653)) (node (lf 2080579607) (lf 125908377247941) (lf 2056403) (lf 2080579607)) (node (lf 3615787041520735256611) (lf 5839052823) (lf 3350935) (lf 3615787041520735256611)) (node (lf 10994736881380318609451) (lf 12913153249393756520478) (lf 123155503644696) (lf 10994736881380318609451))) (node (node (lf 110512261111941) (lf 4161060886) (lf 68726792478821) (lf 110512261111941)) (node (lf 32437539397651) (lf 114912455614661) (lf 8523833403) (lf 32437539397651)) (node (lf 55528088969221) (lf 794697) (lf 3244315) (lf 55528088969221)) (node (lf 95119232770189) (lf 1153045214564843680) (lf 1867876) (lf 95119232770189))) (node (node (lf 1433759) (lf 68723570860085) (lf 139104127590573) (lf 1433759)) (node (lf 87971467575436) (lf 13758931085) (lf 68726725247036) (lf 87971467575436)) (node (lf 125906229469349) (lf 51133398294557) (lf 3277119) (lf 125906229469349)) (node (lf 7449468967) (lf 59930162274341) (lf 7449468967) (lf 7449468967))) (node (node (lf 10403111059) (lf 8523341855) (lf 131407344877742) (lf 10403111059)) (node (lf 12819095707) (lf 14698586323) (lf 9445881521099733975230) (lf 12819095707)) (node (lf 10847144907794660253730) (lf 139103322218709) (lf 3342673) (lf 10847144907794660253730)) (node (lf 11215841098488869093392) (lf 60480052543526) (lf 11215841098488869093392) (lf 11215841098488869093392)))) (node (node (node (lf 13221601413) (lf 32988906012692) (lf 7181459499) (lf 13221601413)) (node (lf 10256777031044749778962) (lf 1026932878649892996) (lf 1728691) (lf 10256777031044749778962)) (node (lf 12013854883) (lf 999917328870719638) (lf 3244301) (lf 12013854883)) (node (lf 129204227498147) (lf 140202699612375) (lf 1277980) (lf 129204227498147))) (node (node (lf 900812294115631236) (lf 1531963) (lf 7315693645) (lf 900812294115631236)) (node (lf 102814874558611) (lf 1044945627757707400) (lf 16980599003) (lf 102814874558611)) (node (lf 88255274378863047984037892) (lf 6376104027) (lf 3227941) (lf 88255274378863047984037892)) (node (lf 792728653582860428) (lf 7181475939) (lf 116561655005256) (lf 792728653582860428))) (node (node (lf 5435957257) (lf 68723570810925) (lf 1135037413930401964) (lf 5435957257)) (node (lf 120957017759884) (lf 6510223437) (lf 139105000063196) (lf 120957017759884)) (node (lf 125905692565637) (lf 68725987057693) (lf 3227973) (lf 125905692565637)) (node (lf 12819243183) (lf 59380406452260) (lf 12819243183) (lf 12819243183))) (node (node (lf 29138736029715) (lf 105015844126878) (lf 7382859824) (lf 29138736029715)) (node (lf 10625756950164884652056) (lf 14698569875) (lf 141304359002337) (lf 10625756950164884652056)) (node (lf 1384489) (lf 139103322218653) (lf 3277151) (lf 1384489)) (node (lf 1466419) (lf 128108608413863) (lf 1466419) (lf 1466419))))) (node (node (node (node (lf 1335429) (lf 483379) (lf 9076870067985174806694) (lf 1335429)) (node (lf 46732801155093) (lf 55531042021381) (lf 811091) (lf 46732801155093)) (node (lf 123705863938201) (lf 414377900465750036) (lf 3219847) (lf 123705863938201)) (node (lf 26391030824968) (lf 9298167940976811344076) (lf 3252619) (lf 26391030824968))) (node (node (lf 40134925950981) (lf 101167217918116) (lf 15906726059) (lf 40134925950981)) (node (lf 117658348609682) (lf 14362935495) (lf 2056315) (lf 117658348609682)) (node (lf 55528088969251) (lf 712789) (lf 3326223) (lf 55528088969251)) (node (lf 1053944579064422562) (lf 141302345490653) (lf 1474612) (lf 1053944579064422562))) (node (node (lf 112711552868493) (lf 855786745484361882) (lf 68726792429645) (lf 112711552868493)) (node (lf 981871590655615122) (lf 5436448837) (lf 16846250171) (lf 981871590655615122)) (node (lf 99517413499043) (lf 14832853147) (lf 3309867) (lf 99517413499043)) (node (lf 3288719403) (lf 15772459235) (lf 139653278580836) (lf 3288719403))) (node (node (lf 7674638256168252833928) (lf 1564735) (lf 7449927727) (lf 7674638256168252833928)) (node (lf 6375596055) (lf 123709085524113) (lf 69827176546366) (lf 6375596055)) (node (lf 1368103) (lf 105180088500219139439820828) (lf 3195211) (lf 1368103)) (node (lf 16040452263) (lf 1062977070778040484) (lf 16040452263) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 128108474212521) (lf 2483101701)) (node (lf 83418980732527781374738436) (lf 125908377215173) (lf 2023635) (lf 83418980732527781374738436)) (node (lf 2617548835) (lf 120960574963908) (lf 3285391) (lf 2617548835)) (node (lf 32438613270563) (lf 69825498701915) (lf 109961363914776) (lf 32438613270563))) (node (node (lf 9740205143287027277828) (lf 4161159206) (lf 7315742821) (lf 9740205143287027277828)) (node (lf 101165338640520) (lf 40136939708425) (lf 8389615675) (lf 101165338640520)) (node (lf 55528357437477) (lf 794709) (lf 3277079) (lf 55528357437477)) (node (lf 3984712917445207425036) (lf 1013431976714698912) (lf 1736788) (lf 3984712917445207425036))) (node (node (lf 148437157003280) (lf 1126002723126591642) (lf 130307900350637) (lf 148437157003280)) (node (lf 121506840682651) (lf 14027432133) (lf 68727664902236) (lf 121506840682651)) (node (lf 95119098552453) (lf 1810525) (lf 3244349) (lf 95119098552453)) (node (lf 3154468903) (lf 15772442787) (lf 3154468903) (lf 3154468903))) (node (node (lf 1812127763) (lf 69823216705583) (lf 140203773485287) (lf 1812127763)) (node (lf 10805829783) (lf 5704933395) (lf 141304358756543) (lf 10805829783)) (node (lf 6912548903) (lf 139103053766869) (lf 3342667) (lf 6912548903)) (node (lf 3288719401) (lf 1892455) (lf 3288719401) (lf 3288719401)))) (node (node (node (lf 4630814725) (lf 12550824083) (lf 7315742819) (lf 4630814725)) (node (lf 5838675991) (lf 117111747289221) (lf 2056371) (lf 5838675991)) (node (lf 11208532131) (lf 47834326425623) (lf 3178761) (lf 11208532131)) (node (lf 10994736881380318601250) (lf 140202833862875) (lf 125354526933016) (lf 10994736881380318601250))) (node (node (lf 92919001391241) (lf 101716973658265) (lf 59930565189677) (lf 92919001391241)) (node (lf 50031738724379) (lf 128106595147973) (lf 8255135803) (lf 50031738724379)) (node (lf 29140078338053) (lf 794649) (lf 3326235) (lf 29140078338053)) (node (lf 130303739125901) (lf 1153045214430625952) (lf 1884262) (lf 130303739125901))) (node (node (lf 11678236816) (lf 68723570860077) (lf 130307497500845) (lf 11678236816)) (node (lf 120957017759898) (lf 15906611405) (lf 1153060609606910172) (lf 120957017759898)) (node (lf 125905424130181) (lf 68725718605853) (lf 3350935) (lf 125905424130181)) (node (lf 7449600047) (lf 59380406698052) (lf 7449600047) (lf 7449600047))) (node (node (lf 12013756563) (lf 11732696719070832476190) (lf 139654017663150) (lf 12013756563)) (node (lf 14966579355) (lf 14295916691) (lf 9445881521099197104318) (lf 14966579355)) (node (lf 127004935774371) (lf 123709890928797) (lf 3342675) (lf 127004935774371)) (node (lf 97318524526761) (lf 56631426072614) (lf 97318524526761) (lf 97318524526761)))) (node (node (node (lf 13221798021) (lf 29140413874196) (lf 4501501009324950700074) (lf 13221798021)) (node (lf 87421443301523) (lf 1630279) (lf 1126035161941164210) (lf 87421443301523)) (node (lf 12013887651) (lf 1108007568553951382) (lf 3162383) (lf 12013887651)) (node (lf 129205167038635) (lf 1144037465621479582) (lf 139648446742556) (lf 129205167038635))) (node (node (lf 1155085) (lf 4501284810151336230954) (lf 7315693613) (lf 1155085)) (node (lf 120407060603027) (lf 181426532859980) (lf 16980598971) (lf 120407060603027)) (node (lf 88255274414894044026257412) (lf 6241869851) (lf 3326245) (lf 88255274414894044026257412)) (node (lf 1062946280693907620) (lf 6778806307) (lf 139651399532616) (lf 1062946280693907620))) (node (node (lf 5436219409) (lf 68723570810909) (lf 1957999) (lf 5436219409)) (node (lf 1302559) (lf 6510223433) (lf 140754468831452) (lf 1302559)) (node (lf 125906229436549) (lf 68725718556749) (lf 3293509) (lf 125906229436549)) (node (lf 11745452199) (lf 130307766132933) (lf 11745452199) (lf 11745452199))) (node (node (lf 29139004465171) (lf 139650795946142) (lf 7382630448) (lf 29139004465171)) (node (lf 88521357631641) (lf 981902380739747986) (lf 17249059068) (lf 88521357631641)) (node (lf 26940786647049) (lf 139103053717709) (lf 3318163) (lf 26940786647049)) (node (lf 434227) (lf 9076870068535266394310) (lf 434227) (lf 434227))))) (node (node (node (node (lf 1335443) (lf 417811) (lf 128108608659657) (lf 1335443)) (node (lf 29139004465157) (lf 11953868503918762827780) (lf 811059) (lf 29139004465157)) (node (lf 123705863938193) (lf 120960574963908) (lf 3227907) (lf 123705863938193)) (node (lf 101716168335497) (lf 9298167940976811278492) (lf 3187075) (lf 101716168335497))) (node (node (lf 22541666230281) (lf 12148162724) (lf 16040943787) (lf 22541666230281)) (node (lf 1253401) (lf 15436677319) (lf 8523849851) (lf 1253401)) (node (lf 29140078338083) (lf 794711) (lf 3178773) (lf 29140078338083)) (node (lf 1417261) (lf 141302345474257) (lf 1523770) (lf 1417261))) (node (node (lf 95118293049477) (lf 1126004372998078634) (lf 68726792429613) (lf 95118293049477)) (node (lf 981886983952621714) (lf 7315529805) (lf 16846119099) (lf 981886983952621714)) (node (lf 125905692565667) (lf 14967070875) (lf 3326251) (lf 125905692565667)) (node (lf 3288719399) (lf 15369789603) (lf 3288719399) (lf 3288719399))) (node (node (lf 1204243) (lf 4228341807) (lf 8523735087) (lf 1204243)) (node (lf 6375858207) (lf 114912656949392) (lf 69827176415294) (lf 6375858207)) (node (lf 2751782947) (lf 123709890978005) (lf 3244363) (lf 2751782947)) (node (lf 16040583343) (lf 1044961022799544484) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 12148170915) (lf 128108541313192) (lf 4630585349)) (node (lf 1237015) (lf 117111478853765) (lf 2023603) (lf 1237015)) (node (lf 2885984291) (lf 14765695172) (lf 3293443) (lf 2885984291)) (node (lf 10994520702001000833058) (lf 69825498701911) (lf 116558433779736) (lf 10994520702001000833058))) (node (node (lf 92919001325701) (lf 4161159190) (lf 8389501035) (lf 92919001325701)) (node (lf 101165808427144) (lf 44535120453641) (lf 8523833451) (lf 101165808427144)) (node (lf 29139809902597) (lf 696393) (lf 3326231) (lf 29139809902597)) (node (lf 3984766962290204639244) (lf 1153045214564941984) (lf 1753174) (lf 3984766962290204639244))) (node (node (lf 1302673) (lf 33539064504365) (lf 139104127639725) (lf 1302673)) (node (lf 121506572230797) (lf 14832738501) (lf 68727664902204) (lf 121506572230797)) (node (lf 125905692598437) (lf 68725987057755) (lf 3277117) (lf 125905692598437)) (node (lf 4228243499) (lf 1876069) (lf 4228243499) (lf 4228243499))) (node (node (lf 5570224147) (lf 69823216705567) (lf 140203773485231) (lf 5570224147)) (node (lf 12819112095) (lf 12470404365078758055954) (lf 9445881521099734106334) (lf 12819112095)) (node (lf 6912532515) (lf 121510733455517) (lf 3211601) (lf 6912532515)) (node (lf 3288703017) (lf 61029808365639) (lf 3288703017) (lf 3288703017)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 7315742763) (lf 11074084997)) (node (lf 2080563219) (lf 125908377182341) (lf 1859795) (lf 2080563219)) (node (lf 11476967587) (lf 52232641372183) (lf 3227913) (lf 11476967587)) (node (lf 102816082665643) (lf 140202833862871) (lf 138548666662936) (lf 102816082665643))) (node (node (lf 110511187435657) (lf 12416614568) (lf 68726792478765) (lf 110511187435657)) (node (lf 10404368998033204142098) (lf 128107132035269) (lf 17114833147) (lf 10404368998033204142098)) (node (lf 55528894341157) (lf 598041) (lf 3244321) (lf 55528894341157)) (node (lf 130304007577765) (lf 1859683) (lf 2064508) (lf 130304007577765))) (node (node (lf 1187857) (lf 68723570860061) (lf 139104127393965) (lf 1187857)) (node (lf 990879889489084556) (lf 15906480269) (lf 140754468946156) (lf 990879889489084556)) (node (lf 99517413499013) (lf 68725987057749) (lf 3178821) (lf 99517413499013)) (node (lf 11879702699) (lf 59380406698020) (lf 11879702699) (lf 11879702699))) (node (node (lf 14161240211) (lf 140200551866543) (lf 7449976881) (lf 14161240211)) (node (lf 14966579351) (lf 14698602707) (lf 9445881518900173848766) (lf 14966579351)) (node (lf 127005338443943) (lf 139103322218701) (lf 3277149) (lf 127005338443943)) (node (lf 97318390276241) (lf 60480052314150) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 882795696314450053) (lf 32988905898004) (lf 16040960235) (lf 882795696314450053)) (node (lf 118207768879251) (lf 56630687899719) (lf 17114783975) (lf 118207768879251)) (node (lf 8338730055520019054755) (lf 1108003719927611542) (lf 3211535) (lf 8338730055520019054755)) (node (lf 837765199746654370) (lf 1144036915530088606) (lf 1376296) (lf 837765199746654370))) (node (node (lf 24740957921293) (lf 4501284810151336230938) (lf 8389501005) (lf 24740957921293)) (node (lf 120409073885339) (lf 1925325) (lf 17114816747) (lf 120409073885339)) (node (lf 95119098552483) (lf 6376087635) (lf 3309863) (lf 95119098552483)) (node (lf 1062946280693907596) (lf 6913024035) (lf 138552693194836) (lf 1062946280693907596))) (node (node (lf 2951695242168969035784) (lf 68723570745373) (lf 7449960551) (lf 2951695242168969035784)) (node (lf 2080595991) (lf 5436416017) (lf 2089087) (lf 2080595991)) (node (lf 6641602578041397330052) (lf 51132995575837) (lf 3211591) (lf 6641602578041397330052)) (node (lf 12819226795) (lf 130307766132901) (lf 12819226795) (lf 12819226795))) (node (node (lf 46732801122323) (lf 1613893) (lf 7248412720) (lf 46732801122323)) (node (lf 123705863954589) (lf 1744981) (lf 17249059040) (lf 123705863954589)) (node (lf 26391030841380) (lf 121510330736797) (lf 3228003) (lf 26391030841380)) (node (lf 3959857203) (lf 9076870068535266394278) (lf 3959857203) (lf 3959857203))))))
set_option maxRecDepth 524288 in
private def p2481744 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x169c2ed83030d4d040e2a381028367066412341038062040c0d981b4820700c408141b58c8a01241d38645008e06d4367c635048a091c05f84228c8b035c32281ba874f070c02186ce8367035406d81b3017e012402383a705851b4626282468d9f070c0de867d008e065c0cc819d0c6a015400482c30172027417d80788d9b066c08f410f84a612b40fe822f047a08fc2ed8219021e01b406f850981160e1605b80030a1214ca0e6c1cd070a1b120e6c265034e0d441ae83850b4e07f40e64385870a00c426481030c9213f21c2c3850a8f0cb431c438584ca00c42a38384839b07341164547864a0ebc2d7838b072e1adc2dc41cd895a094c11e8219099e043c0e684170322144e15e85130a8d1b2e01c80ae8d9313140ce82468d8f129c26646c58d4e169a31ec25d0bbb02242e8411b82361272282c505009900c60188593865e16aa190c3c707d10c6e18d848d0641148e25182a3064109d620383e2849707b40f882750a460132122c24b092a091227bc42b099913d619683310b250b060fe8674819f07f42ee4031842e0b042cf8237019e02142c580890b3613dc2d0834d070a0de41b58105058602bc0558031011e07f411786a704ca169c0ce83a7898a18d412340cf870a13dc2d080cf074e1a742d943a785aa10ac1a6844d05860dac2cd825d09a5033e27b85a1069a18740678121026212441a185b307d21a9c16784230b4d0b0616084f70b420d3435385a709ea16e425384d104ba166c1d3832d0b62033c1bc836b0847131416143a7869a13d42dc84a709a209742cd86a70b4e0b0427b85a1070a02142c5803906f20dac161819d098a108c1d344f5869a1a9c2d382c109ee16842618385019e0224042859b0b160de41b5803905860e9c0ce84238c6a011c0a681c0819f0d3435385a703fa086c30e825d0242166c1bc836b058606740e08047019e18d412643a783fa02242cd836b0c7a0b0c047819d045e09941234389813e0c72160c4f70b420d3421582d5058216cc22682c309a609742cd836b070b0cb42d842c185aa10ac27b85a1069a0bfc26483cf08b20b041c4841f08460e141d086a7099a169c25385b9064a0cc42d7858b09420e5c31c84f909de09dc13c83a700aa07dc02184f48d8304ac34f44f7869a1b0227ac03500c9122e27b848b09e90e2615f83888d83096c36046c385ba11fa360c44109a51afe047831c884f109c0d046bd827e06640dd46bb8332047a35cc64f04351ade25384e68207010c08180da8d6b161c28080028ab716142ad45178b0a145a359c4ad0d630d6c26846af8ada0af2356c20d044d1aae098818486970db41a546a986ea0c3a353c2530c411a96185849b044d1a8e112849b06151a8601c82ba8d3f07f42a945d7812602442eb469d826218722edc2530bb51a6e04a822e8d330a7c1fa451d83e6147402646978b9e19ae31b84930cd51a56128821a8a3f147c026469387720fc2348c2d106191a3e25b85b881eb03d4063468d80920702345c09f00f11a260f786708d0f0564113468585a60fa22b3c56705790a0614083da8d0710241f24681810a087233fc24f043515de14983e88ad315dc286c2bd0a1a15a233ec0490385099e0b48267045919ee14883e68cef093c33b4679833a070233bc1ff0bc119861e184090cc119d60b6822c8ce70f5c24084ce8ce305b40bf466f82da0602331c36d0cc5154e12d82188443083411045238a4616042a9466d8872133a293c06300a90236001808d0a02161c293466b85260c1a334c3c3051a101c1f3466782aa0a5c1f3466582420862331c2f3060d19860a183e48cbf00c414782ba8cbb0ee41eb465b8552102c1524659894e133a0d9c1b3032e036c07ec10301fa015232bc4b30479195624184e68ca709ac1174651885606fa327c48309a119160cb86448c9b0a341f1464b88c611e2191c2a3064515962b282bc8c9309dc13c80548c8f09ac2dc464581720152321c199049919061c0863f85e20c2231ec1050151144e289856c8c67092412680ef0c6506be0fa8054835706ac0d78417032918ee24b83088c7304142d84637897212ec1614635842a084c004463383be0152318c2f109420c7a317c3c307c518b60a282268c57114c1f24629828a0882313c2a309460c7a312c4a7088e133a311c2f50615188625684d08c3f0a341f3461d83fa087230dc1db01de015230cc28d0c160f9a30bc43d08fd18560a082208c2716d4308c3b907b1183e17983088c1b135c26e84b90b9d182e24b830a82c3045c0b045318b1214c2304c43d07b5181e22984d68c0b125426d4603846a1692300c2f500f113ee27d85b08a8716042a145ff846a167a2fec3cd093917ee13584e68bf3013415e851f0b1215922fbc375061117d610882228be712f424e45f1878610241ff45ef8702136a2f6c16d07e517ae17883188bd30bd418445e786c213422f2c3f3090e08c22f1c2350451149602685130a49178609582188bbf04dc10c45dd826208622edc1ff0435176617d849c8baf000c02685030b12147a2eac0030a13142428345d383fe08622e8c1fd0435173e1b6837d05850146027805104f5173600182bd0a0e16142b3438985820e222a4c4ad099d147628e85870a91172e08b80088a0b147c282850302ce000a0b8c17108ca0fca2e4c327066a16422e3c28d060d) (q (ReplayFast.packedGroup 6 0x65c0dd46d1884a1b423d2c34d0d8d0e2617c83888f4704bc09185d48d77084c1e5813f0d751bde0b286f688b30a5422c46b383fa1a0222cc01b08b11a4610986908d43095c359469583fe1a5213ac3c304e91a2e17c868a81e312fc35040a5879203c2030c781014900ee030803a8f430674126479f851a0c2a39bc44f09ad0b3616682e6871f0e3c1c6873683d710f40f5847a8e8b10243a2479d8896135a3cdc3cb02ea0ffa3ccc3b90d31062600c81888f2f10f43cac1370cb91e4e17a8791093608923c8c14102a2002237ac6f506151e3e1858309059e0a6a3c6c21104491e2e22086588c2b083c30a478984d61b9a28fc7050a3e0e44273468588721b1a2d4c25d0b6d149e25386b081d703ac29344038946102c15184028a9b16a412b859c83c7077c0f1811e85af0b5c342454383fa0862242c28f0d490716223825b026e1d920c9c48507a9044e0fe80cf0c3a098c03f808b0a9a153c2ea85430de2059c1de811302fe07140c9478783fa1dae12c85de8ec30d6c35cc25d01021ae2327c25d0f0e04a409c864f043601f42ea8575088a10cc2b3835586aa1daa327c25d0906193c2c087608f0f097410f821900fa021c24182010c9e17543b0c4cf06aa0d8c3b047858aa61e0e24184ce8aaf1ad42ab82868f0302bc07680ac8eff01f410d477d825217523bdc13107b51de602c805b08fd1c360fe870c8eef19d40b6848707e51dd62548437099d1dce0fe869a8a0b05a428247678ece13423b8c23107ea023c14e831e8edf083c10880088edb1404200434f869e1dae25584d08ed312041ea4767869a0c223b2c30304311d3e21c874e8ec71d6c1ea47618866159a3afc13102fd1d7621784a9099d151e10f854704351a4e23186928eb7120426646f584fe0f521f8c53309020fc214fc29f07ed10b621686f48eb30bc418346e388c614cc27484af0dc51d5e047831a8eab0db418447538962138a3a8c28f06151d3e098865c8e9b0a7c1f8474b89760db426c4749828e056c004474788a20b0a39fc2250d460844107873e8e8b0f0c2004743811e0e2c2c2474189360c221f0c30d07c2136a39fc29700111cf6118822d0a16038c296809a8abf140c2af82a08e7704e410e41b3842606ca39cc2150176092239bc2a10ab2159a39ac49b0bed1a5604086948e57120c2724435886a1caa344c12d0d1114d622386e8882f07940bc406d847e01b411e823f082e02dc29a86ae8e6711042674731844608a4108820f0e5f0574004472d840a09ac33a42fb85f6084424e472b87761ba229cc3310b59082e10585388397074c0e5817e8bcf12b412b85e684cf0814133472985da081c2444727808e036a392c26b0a651c8e24c82268e43081438e471f84a6169238ec26b048516ee19b85ba8ad3118427243658ad20d9238dc0df047d1c661ae843f09991c5e135822c824b0ef409247158786101c1f2471384d61392191c4a306451b3e11686cf045d1c46049820504d208ba387c45d08511c36040821a8e171a3c26c46d78dae1682384c26509e11c1e0f785a08e0b09cc138851e824b04941eb400d82fe00340c147038422089a380c23904511bfe27d85b88dfb09ac11f46fb88a6136a1c2c57907250a2e1a0838481cb12cc072828a870b01b41c246f9896609b423384e48def11741ff46f58876159a379c46309c51bc621683bb07ad1bbe230842d08f50a2e13784e684eb0a2c13a405380a6013c0fc46ed8972112c26d46eb88a2112c16146e9825a0f5a373c4b30a651b0e0f7843d0d851b960b683b907e91b8e1c683910bf1008e01181808dc3115c22782c28dbf10f414046dd87160a7418d46db88321b66001854503211b5e26c84dd097212ec22b82c28dab125c18c46d38242089a367c1690d9d15ee2bd83928d9f059c2eb40f1893e11b41fe407381e201cc05246c989260c220c3c0a9030e02aa350c46d079210a222cc297003a11640e1469183321b441614601842a1b2416145bd866e16f22c4c335066616322c2c31b063a128c15345818402080c2ea457f85aa1a422bec2150c01027610a82f5013a030403c457589a6133c1aa83630952159a2b5c2130499159624d830c8ac307f41174555833a0b0a1a5c4bb069514462aa85108aa315542a8454b8aaa152a29ec5550a7914d62aa85348a5f155429745198aaa146215ec57d0579000e2be80028abb15f42ae450b8b02142a1e0c585078114ee2c2853a8a57161429545598b0a1582290c5890ac9140e2c485028a1f16242ac43c18afe0f02177c57505dd0af62b582bc809b148402640038a1e000a285c50b00051446288800286970bcc1a54679889e19e2329c20f0c5918a61028652884f083c31441e183c2109a322c4630c370ee41f9458789460a8c1fe456d85461a822a3c203040204bc2ea453985da1222281c503000514ce23184e486af0d5c2664507895a094c267450182ca106e0fe822c874f018c30d4303890e0f5a0e6c003027614042c385388207040c31e859a836b07f412e821a8207040c08741b180c6036a087c3310b15040e06481cd0206169c12984ad03fa086c3538301021e1222081c1030362151c0da41b1809206c402386ce836b00c406d410f8bb601fc04581fd04a6086408880030a0e161429985110aaa15b4256835106ba043c15e8269083602dc12041038206) (ReplayFast.packedGroup 6 0x16120ecc2f106120db4178830b04fe08341138121003a172c2d9878f03b2184a2e5c20d05e21f7c3f2809d013e0e742c243498fea01e42cf82f106120c2c1b6837d058608cc19985ab051a033e06785b28467166c12c87c70b42113c27f871a80f31fd41a4807903730c9c2d740798b6e167c17887f90b4a0c24185837f06de0b0c0dc826504d6169c03c820d098a089c123801d0b9506e617886b707161fdc35f81b90fca089c2da82330fc51fe617885b7094e1fec13585a70ecf0bc42db830906161d9c1a6837f06de1d3c266855500ae10ac3fc47fb83fa0fcc16081d90b69015e03c805700111fe6023801d03811c5e02b849b09260bcc17a8009048e1c5c2aa40c5848e031412645f38796084c2f943f3845e1d0c35b41d98c4e0a8c0ec431b88c60fca174c2e905da026a062c0f301890286050831a8bb308542ec47a1842a02ec3d082c28feb0cb42d6475782da0fdc2f2829d0ead06e60b681b902261fd230dc16d0c351fde17c809f00f2161431385a70e5a16d2395c72b04591afe24786be8feb023c18d829d07e91afe0fd849b0d7e08ba3f9c00d005908ce151852303b3023c2518233045e0594241865509ca0e2c22e81d88fe31ee418647ef80360a6a3f6c0090fd7055c2d04079842a027c03c47e985960f6a08ac40107fa045420b47e788a61c6a3f2c72f044d01e617c80788fc71e3c00e830a8fc304dc10f43f387e6120437947db8fb6166a15dc039051a103415d47d7890608623eac3c508510d261c086c90fa90bf61a482fc8eff1dfc3eb47df82ba052414687dd8c4600223edc70f0a4d1f6622983208e5f052439747d78f4615ba3bfc2030efd15be2b782188fab13fc26c471b897a135a0f4c1e9037501b638d806c8fa708940a8878e80f302ec03c47d1897e130416147cf889a0fa239cc4c30e711f3614b87cb82b60fa2315c14f0c5500d605580af014200d402a4037806e01522ddc3310b75196e202865b07fd1f2610b85b70e3e169a3e3c5a704a2166a36ec08f0db91f1622583e88f870db416147c185f212723dec25304311ee614982c28f6b0f1c24e471786fe1c5a3d9c27f069a0c3a3d6c21500111d7e17885c68e9f16dc12d85a08e2f0a54187470f8b52166a36ac27f061d1b3e146830e8d7b016c23e469d82a208a2348c2970615192603d80830a21190e22086c68c5b10fc2694363887e0d8c269457f86c21b1a0e7c1cf0db115de044869c8adf1eb410f456b85e20c2a2a7c4bd09b5145e0a4815d08ab0bd40044119823205e21d1c12b043d0cee016851700990b560ac86ac83b31b5420241b982da08ca0dbc25d0a4d06c60988180827f01a4118410b840e024411840f1840a1c5a002c0050d760f2c07881b90332084c19d8145037607040ec82d50361001607881990372001408583a3074e115409f857f038202e40db4455800a167a1d1c6bd0b3d042e00281990372091405c8454800b00140a286ac800b00143218199037215dc3a7810a81e3042c0028643033206e42bb83a3038205142a7874f074606640028643058615ac05c80f08a9f06640028643058615ac05c81b908ab15fc2cf43a384260664002864305860f3419d8145023e059434881b903760e9c21582650216036c1a684cd090608b219dc33b0b4907e609982850f6107660dd811f03b207e219dc0570216040c2d64263806216b20dfc0850d3903c60cc81b9037e001432182c30d2203c43d941b785aa035a089c4870459042e0028643033206e42bb85b30216084c0cc84c3048e06e413c857f00ae001432181a7047616dc37081c1024205142cf80c90b5a044c2d241b38a0615bc171410b800a190c0cc81b90aee069c109823b0b6e16e42d984bd048e093413280f30afe167c37081bf03d20e9c0e081450b6e03242d281310de2042c16181b3079a1c3a0d9c47b09ca10ec24184b1043214342a7826282170e0c06d40578f7216dc109862d0b4a00143218199037215dc22a86bb0b3e06dc0d981bf0856099417f80c900ae129c36386b709ca118419d81bf085616cc3bd82c907460d9202bc4550d7606e42cf821303320014321857703660f2c3af811f024206dc0df842b04ca0bfc08580c90b72192402b85b303fa18742b0877b00d2004c367808c836f084c0cc845507961d7c08f81b3037200143218577036e0e9c3da80db069a0dfc3de80f105851ef62dc87bb8d0a16ca3dac7b90b6d1d7e22a86bb0372167c109862d000a190c0cc857702ca04540dd81e90b4a1d7c2d941b3800a190c348837f0d9206ca0dcc0050c8601240dc86908d7705d435d457f8d7a06be0fb81ae88ab06643da81b309220014321869108aa1ee4024837f092615fc18681c104fe04842db87b10b651ed60dc87b90f6a001432181990aee084c31687bc8f6b06e435e81f7074e076c3dd87b48f7f16cc21c85b68e9f1d3c2da47bd8b3e16d42db874f8b4a1d3c2d94577828e078c0e04455828e11542bb47b58332001432180d70ad60dfc16141e3889a1ed20dcc199000a190c109804900860b0c32483cd0ad61314079827d03c6079c0dc84288f7703cc02a47b9800a190c25e83810f6f1b8426d47b588aa0b0a3d9c1db04f91ec621c83da8f5f135c16a84d88c0b181411347ad810e1602321c0bf098e18d432147ab84aa133a3d4c149044d15ae262856a8f4f))) (q (ReplayFast.packedGroup 6 0xc040b142038cc60b0a0f4c307064201e417987468317078c1904157825a19ca0a0c20f014b05041134017802e1fd2035c5a10ca61c040ab804b801208e42fa401f8472088a00bc0170b4a16dc1d0817b066a0c9c199806b0b1616bc2d585b305e20c24185836f051209fc3fc804b0b6a007c3d0861080970a8c052804a803f0bc4185827f0ea2194c0048703013e04843138612802f005c2d9801f0b620cb403585ac82c71054244406b864e0ccc2d785ab00570bc43cf401f80d60cc42d6806b0056007c09780830c3900ae03580170b66048c0b185ab0056059c0c04163851a1aa200fc0170b6616b403585b7063e0e84360818b020e007c2d085ad0192058c2d3800507e207f410c812103d20a5c31a8009017618ca0f4c30d092e0bcc0e7c1e307d1062e2db80c90b420d1c2d387c902c71a9c25681ff0eba03f4267843f06ca0cf412081cf047d03f603d820280d716dc18f83a1002e16cc0bd80c90b1618e406680fd024204ac09781230b420d1c2d381ff095a133c215843f085e176c26881050b5a02341b28735061e18ec033806b06721954364828d05260f9400482410586103c0c586cd07f210a2082c6b70ea9033606687c881fb0e8431c85b7063e174c1a385a10e9e11043c240cd868e1d3a00bc1310b6e07142e985a1002e162c0668347069a034621c8766819b07142d08131066216b407e834d01a203341bf836f0aaa09143b383a70ca103f609883310b5a10e436a83da802f04c42db85d3038a16840028017020a18e407e804b04ee065c2618739048a091c00480cd017e1fd424d8005079e085c0bd856502c609fc14a82d308561dea00bc005042e05ec1a380310b5a0dfc1b782fd0aaa00240238237015e008400b81e90d550d1e00280db01aa011c05d8008863f00c41ba85ac85a70014211855505a6002215ac3c30d050a261a682f106160a342d982890d0a16e2144c2f106160a2415a84a10bd60e6c3fc87d105e21d4418582b5021a002410785fc845b1dd431682090acd03d61a380f4821b0be404f831e813708c411680e3013501a63ed801104d618a4078865709ca01a408686da88d3084423447f985120b0a30cc619081a199c0a180088dc304dc1ed45f78dc2168200fc74f0f921c3c3fc800506ea17dc18482f5001207dc0238019003e0e9c06d47f98d521c3a3fbc1f10305148e13585228e2712cc38947f1825605fa2e9c5a70f92174a2b8c1f103da17e22adc44104be134a219c4a908661332137c55b0ae10386137823f01c2139a1acc77509a60d642b347ef83fe04dc3f4c24f04311f7e21c87d68fb709b411e81d109c91f6623b86708faf1f5c26747d38856153a3e2c25f09a10c6e231816d0f8a0c6c36e83f68f8b118c0b685e48f4f12f425d80c68ce7111c339406180c202b23d0c5b30b4204b42cf477d8b6e168412a85a688b316dc2d085a70b6609542238548803f011c00f8459033a06ea288c44d0a211db609c877c8ecf1d6c1eb40ef81de09ea3aac2090b991d0e0ae82268c5b0d7422484d28c2b0d743164209895618520c6c209031a195a2eac4c50e850b4e02381c080370b4c00d421f8b02022c09a821e8b0317542c081270aa51d0e212824c8e57112421b86ae8bef1c5c2fb416382c6007418645238966148c3144619881a186232ac297061d07de00e8008804b00940fb42fd86de108a017c039005e1e3a15cc14b0d5901de03b82fc806f00dc15c416988ce05a439540df81c2037c32a822e83270a0c21d81928d7f102435f456d881615b237bc1470fb10fce1d083f28d8b0b4c3f7411983ba046235fc3c30c551ade03f82038406086a352c47b08fa0b1c171444586ba1114266469d805a1464171466582ae1ab21e8c3d10609190601581828847108c3d0419383260c1230ac35109a10a6607886f709c9006e00d82988b9706b40c582468ae70e0c22884da8a3314642b94585897a13622b0c55b050d06f6227819d037914461e283e488af115c26d45058b02086227ac2c90fd10fce19a84f50b1d012e02585b887e3124c26384c50fe10bbe14682ef0cd10cfe14686a505df145c185423382421ab20fbc0290a09012e02585b083b3118c1f84079878a1f12025c0790096015e11a81d880971fd42d2804b064e16bc02b826b0b4e16dc25381b70ece166a02bc1fd0b6e16bc17883f306160c243a8828d069a16cc0fb823300ae1b12119c7db0b6d07de2d0874f02c304dc2a1404b809606e2037c2f30ea9012e3fa864105e207f417f807906160c241b6837d058608cc2938751051a16cc037826b0b4e199402585df0b4101be1888543024204e409481370b42012c2d384b302c201bc2da84a305460f243b6406f83fa0ee4244856109ce01bc19f851105dd058620581608097113c0ce8679037a07dc0254527866616aa119c233058511a611281530fa5107621c85b2869311a420e434381161cea0fac6030b4a076630a85f50d3a00220b0c6e70b69045e0fa87a680f316c43fa807902c206e42cd85b7036e1694178830906160b3c1c385270d420d141a1825f0b4e168410686ad0d16093408b8157001105860dc87f50b3e0bc41a485a506120c2c1b6837d058612e40ec826504d6169c1068227048e00742e5819d02c1148e3a184e683b30bc40ec85a70966081431484e70cea023c1c585b50a46) (q (ReplayFast.packedGroup 6 0xa842b18559045a192c23d805d05b6149413986e2845b10c4221838f0ea6159a079c0f30b5907660f7861681e70ccc0794151841e002206bc4b301ad03ce1c082ab0b4207642f7822d045e0afc37685b303ae167c07985a502120a6c0a88741044d0426186856505ea1e4411340f3885604dc3f7879507b6169c13f830d0aca123436885d5021203cc0bb827c845f0764117458385be11fa117c5ef070208bc299c06f058508be168830e83b30e0436440f988c614cc24181d9045e1b7427440e981f209cc074457b8da60c0a2b9c4390ed2133a1c8c7f3030503a604980df072203a2116c37b045912a6178841486cf0dc41b382c2840f12a42558566827f081c09f451d88f6147423c456b800e18ba28ec05d0a39157612e83630a3f09741aa877f0eba159a27dc4fb0741143e1b9828f86120a3c18744dd88021372286c7b30999062600e818889a30e8c214422d89f613620e6c6990f320efc0e641098746107c2f984d0820304240808054843f087c116428f85ea0a3c00444dd879605d409d44bb86e617a200bc0170b3512962ff858a82ab05542b5449187360f92235c50d0af50eae10887c0853309742a141338d1e0a6426b40238266008a013c0270fed0e0e206861e85bb08d4316421f8d6e087a0d2c38b03490b5e0838054848b110412242b1800e1362143c0070f3909d61bb84d484df09bc34481ef025a10f40eb847f08f606140e5843507b60b7416d800f08d60a1c2ae858284df07bc096843d03ae05a423f81850dd20f6c16e82db05c2003c24082870a1e147a059c0b3016a17320ebc43d025a07bc0c283db08fe1de400782b104dd070612b8354834b0b641d5415f86d203ae1bb82c280cf0bcc1b385c680c71bb42b982c2804b101c17885b0800f001c25e8063004a05240a181470b4e16842d286770b3d018e0038121097a056c0ae80eb0b4d009603184b909761a3c16181a504ea16ac00481c10b3e18cc2d684bd0b4e019c0038121096e057c0ac870702fe061431480e50049057e2cf812102bd070625e85a7000e04840e041a5897a169c0038121034a167c0e0c14f02a603ae2d080eb0b49057e2d2815f03fe1a042c585fb0b360e0c02484dd01b613fc31c41a5897a169c396868e81d707fc3f4406389761baa003c6330c0a12ec25c84bd09221294161859f0b4a16b42d3845105ae07fc1f482cf0cee1684003821b0112166c33e868d01b203ac06d4007897212f43e381c30382014c0eb81a5000e018a252c68f097612e425e84a5058611443264605892218dc22883e9059e1812326c5a70e4a0ad2319c4b90d2d0e0e1c1801706f118b60a9878c8c4b0bcc1b383088c170ffc1cd864c8b630a8c18c43a186e6136200ac4390029038625980e0870f0e841c344ff874213fa1cec3a107390ece1d985b0875b0eb42d843b1876216c21d7c3af0b610eae1d585b0876b0ed42d84109821216c207fc0ff0b61040608085b086d70dac2d8436986d216c21d4c3a90b610d9e1b385b085cb0b942d84399873216c21cac3950b610e5e1cb85b0874b0e942d8437186e216c21bcc3790b610dde1bb85b086eb0dd42d84107820e16c21bdc37b0b610dce1b985b08c13112c326455788a209d22a3c4930972182209dc40705460f0a008c5d10432004409d45058e2e0c2214cc7af09b2113c3e140d784d60a62031c7a700aa018c06b42ad855a184227bc28d0c150ab633782ad0dc9016609886110c3a004c02c429789320a5c2b283e9069a13da171c27f0f61094e21c81310fad022e2a387a301161412082c25303fe0412164c2c90aad09be162828704de0b8a2bac4ad0f55158622e83fc802b133c24083d507ae134c1b18575002a0d842b0456b881a19ea036c4a7040a095413585e70c521964104862d00d90aee12d862485530a3415d856b05510f1e1e380088c5f0e6c24e410d85460432313c27f0bf9184e12c870c8c13173c18445fd826e1822034c2510bf601a410d45fb83fe094410c45f58ef609fc33140eb83ae03aa19dc2590fc10b060f787f083630254314405982da07f411882c101c619c40d881c900b20cea062c0070332001406245f385e2101c24e45f18d3e17442ba813500fa16022dac1ef08f506d604081b4856b0ad42da4299853216d22e9c79b0b69161e35f85b485df0bbc2da456d8be616d208ac1150b6915562f885b48a9315b42da44d18cb616d2191c3230b69128e35d85b48807100c2da449f8e8a16d2239c5870b6911c631785b484eb09d42da446d8e2a16d2217c6610b69108e33485b4882b189c2da417782ee16d21fdc3fb0b6905d60ba85b485470a8c2da43f987f216d2207c4710b69102e23685b487970f2c2da4409893e16d2203c4a30b69101620485b48803102c2da43ff880e16d21f6c3ed08e50ff620285b487930ffc2da43c3880216d21d3c3fd0b690e8e1e485b487370f0c2da42a987da0aa2153c3ed054d0dfe1f6840e86cb09442ee434782b20f143e7408381061cea19ec25d04310c8612b8548820b04140978218820b12b416984cf0246041214ac4ad05290c7e12d878a80d312cc034430783fe19fa180c78304350bf612c83a285a707fc3de424183fe0902138c23302fd05a61388168859712cc2fd429584aa1cca144c25f0cd9091612f865882c710ac32c41058bb607fc26882cb020a) (ReplayFast.packedGroup 6 0x3622a8308800b0dd4002800d0612115402382d3061e02ac00e81da85631bfc34782b082671bfc099439180c605821c7c007071d0c5e14686230c310b8e12c85dc80c70964031859a842b0dd42cd40ff81fe166a104c12105c5073e2d381310bf5072612b8620838f10e4253835881eb03d423d81c70392106a061c20f0f6903061798316808b08541238249020a030c0608055039e06bc022819681171adc10486150eba022c2b343718a6a111c3ad426184c21544357405b80b61f6432e41e783ce04021acc50d0ef505160a2830a827f051c09f434f862612640ee433f842207720cdc3cd033610a2174c1c100120ba42d3431d8366173a186c56503be0c3218dc7eb090905163f5814508a90c5e24982e9018a11520efc1c1044e1fac22a41db83be076c06c41a786e20b0a0cfc1a7033d018e0d3806281e7069c07940ff81fe168215cc2b90b410c5622b85a086271f342d0413382661682174c6650b41031606285a0835f06bc2d042d589461682169c7270b41078e0f185a0855f1edc2d0412f825e168214fc1a70ef90a760d3845884fb069c3d04117822e1682134c5110b41092e3f385a08477161c2d041bd837a1682118c6f70b41087e0d3874e83e718ac2d04005800a16820f6c2d50b41077634385a083ab1d242d041d3834e1c1a0e7c6010b41040e08185a0838719e42d041c18ca61682021c0430b4106760ce85a08337066c2d041bb834e116a0d9c44f0b4106a622685a0808f011c2d04199833216820d0c1a70341068e0d381a2809301242d04045808a16820cbc1c30b41062e22985a0829b05342d04145828a16820adc15b0b41052e0a585a0830706a42ba819483030dcc184417d84ba17c20acc1530e7d04f60f383ec825f0f3436640ad84b6087a03dc25b03fa08641a7821b024e01ec324872b0159048e0a98220822701fc284411186b21682082c1970b4103d60e981d5083503660dd85a0812b101c08682a30802137432f8008811b118c02d4027895e15a2006c17d0b4100060068001002e166c196827c801b0004196800d02da00041028231011e03c42d285ad0a4e0cfc2d986e5053a062c0dc400d80020034053816d04a20c9c0c0400d82da0004078800d0002009c0b68205066617241f9858d09420bc43b883b90f3e1652013c3350001008e19a858a80330cd42cb400d866a1662000c2050cea191c000816d040a19d413280f100b6117400c848b001a0e5c010c3250b5d006637f85b6801b16b42db84b709f50006102816d0462016c25680d90046029c00c8257038219b4267875d052a0d8c23b851f0a421abc0bf800d0a5214f409e80010222026c1fa83150911006605382050462023c01385a50b5a166c1ba8639061e02a42f48021003200240c186530e0d009e2ed82d3025e048c046402381b2081433a826902da08c40788267047603d42cc85c1004616742a681c10eba009c1b185f8804702542e18375004617143af85bc81eb05b410282310b16023c04a85ad0b5e0bc4250839706390366102816d046205ec06c81050b1608e42d280230e6216ca06cc05b040a19d41328269095a06cc0e780a70bce05b4118823b0b36117c38c80f5052a122406c85a081eb0bac174852f0d5d036622e83b907de16cc0ac86870ca61c0c24784950012044c27c8047074a03d406c41cf820a16920d9c2050c8e19d20c0c1fd03e6048c10c405b83ba016c18d875701c70e5c2dc4093874216b202dc61b02da016c0c185af039e07b40f881810eee17940718099009a1e8c19285a50b5a16ac19f85b280b7077404980a702da016c1fb81b308fa0abc1c885190d49016e30d805b03ba07bc2d085af0b6e16cc2298007071a08b619285ac839f05b414f41b383e21af20bec3750a09016e0b6877707ee179407185ed077e12041db861b03ba16bc2d9829f01320c5c2d584e300b606040c18121039e1c1a02dc5ab02fa11ec23e800d087e016c0d9417d8e0e092c0be82d30b4a05640e7c3250b5a0a3403381ce83e707f410c85d1025e0c4a0eec32d02da0fdc14e85e5011e06e42f684810eae0e2c271818b8b5a18c42dc413f83161682085c42b08a607ca049c22d012605b404a85e4812708b419b816d004e042c2f683f70bca0efc09f82a1012607b40ee413f8c8200342af408d827e0232189c13f0e790b8610787a8845b186c2ca822d066617241f9802b0b1908b60b685e507ee0c4c2c8831b0eae0e5c2cc41f38b6a168209ac3b908c61a4c0b88135054208b42b185590a9610b423c847b05c207ca0b2c0f109ca05942b042b189b2168439b815e850f0ac4143815e888705642d0443182ba0ffc33d4427884e16821a3c3470b410e3e37d85a0871b0dcc26d4147828e1682011c16d0046009c21c81250bae07b4232847a86b3001c303414f829e168216dc30b061209fc1a6876283c31f2c2d0411387ee0fd422e87090225069625384cd08f2138c1a681a483bb1564026419f83c2067c0ee83c885af0bc42914135871a1d4a07fc00706f61bea056c359099e16042418135043102ae07f82d6807702ac01d80ac857f0bc42d7406381e6018c2d5429b83fe12cc37e40638b5a0e042d0827d0a8e17bc03185b30536143c0a081d70b3d0a6e215829b0b49018e2a3838100ce018a14dc6d50dc109f62d68381045f18fc0dc422d88c6)))) (q (q (ReplayFast.packedGroup 6 0x169430182730069037600e84848107019401ac061003e1e4401a40658f0e1692030c5ad003e00cc2d980610b6e108416981f480c3007c01985b300c20cbc12f801480c316cc19785ab012607142d240338066041a01ac17b0f1a0e543c98225005e0c2424a8061015e0d9c071803507520192019c033003e020c2d9843902960c84068c6ad0b4d00ce041848b0065020e04180a18b4a193c2d94083806616942d980a10b16169417f84c9087207f40418337000a1f7c2b984d301fa04a416440a18066085426485b3003a0334212827f0ae500ce01985a50b5a007c02b810e806716b4019825d0b660cbc00a40338b5a16cc00f832f0b5616b4019810f012705ec00e85ff0d9500ce21c85ad0992169413185070b4e10c40198043821e007406a401f803e167a01bc355058d007e2d9801f0b6e1a3c37f8093021e1bfc0ed81d3025a1a3c19285af089a0fe40f3815f0ce2102a00fc5b3008600dc21c82090642169c106801e806f16cc0218209006e02841a682ff03ae0efa050c5b301a210e411984d300ab095c2d340378b66010c10485ad06c2034421c832f04fa16ac192803705b20b9421c83610bce169c1248763099a10cc23f8055050612ac06e8570806f16bc2d583610bce169c10681970ec6133413f8283040e156415086e50546028401b4209841216dc37f868f0b4a15dc04941e78dfe1a3c07183f9075e079c23442098aba1692021c59f0086162c2d9820904c30cc40eb4209884216dc021858b0b6609842d2810f0b5a085418682090e0109862d9843902621f5c06884cb06620d642d640438842010c2db41f98dfe0e82083c2b10b6d02e6204844f020d010e2cf804304fa16cc22384c9003a074c36080d10b4a0d3414e81d9041a10c416c80db076a0eb401e84590b95010e2cf849b003a169424585ad0b6610e419781f9099e134c256834d0b4e036c10682490172010a0fcc4390b4a04940fc801d04c20d341a8835d0996036c02384a30772186c394845f0b99128e2d58021021a12860e0800884c31d8c2668433050612ac25682608937167c00e85b3026213243ef80d1069a0332159c2b30759121610a848488430dec37f870a8427108420f84728333084c0cc40f381e6086a249c37b0b0909e61bd84d880e701cc06a4249841a065a05cc43104f202e20cbc43104ee124a05cc0b90491010e021805481430e6405040d9832e03621fec4090816113c1b783fc8933011c06d4493820a091a0aac2f902aa0022247c0bb049112162428424855f01bc157448d88f612f4136871b0e9606cc16140a586e6143c3a080a4891708541df44858d8a036a241c0bb01a9022e045859e87f3038c226846e8797038c22685ea871716ec197858c85171e4c3f186a282370f2c08d42438966090c14584e68647015c2cf430f887215ec34d412f8716023c19140cf842a0c22045c5d1019e16b4044812f011616dc1bd84830a8504be3fa80cf819e04bc12984850b9e112c305852684a716dc2ae8016825f0c3c2db86c104a616cc2ae8215084a11f42f487410d9219543dc81e300120754248819b07f204ba187c06f06e61b24187827f091616cc246843d0ef512362fb838c89170dcc242c30f00de1bb43dc4483826204ac1c785b282f309dc0bc4481885611040a783e488fb0c043074425842a0c3a0cbc425032d06660cc80c5017e09321cec42b0bea17da07bc6c503850096254802501ee01bc1ce431d8dae0c7426b43878176002203bc0770939045e05f80d480ef01dc12441078746102c23783fd01c60a92032c45b08dd00ce05c80bb017e06bc06280090066011c08b8055020e0b94032413d88de04f423440c981920e1a069c0d30b35041e083859a86f70dec2cd437986f2166a1b5c36b0b35010e021859a808f011c2cd43818702166a024c0490b3502fe05f859a817302e42cd40bd817a166a05dc0bb0b3511ee26f84fe88ef137c27e439d89be0e7223ac4df08e90e7e26f839e88df13bc2dc446989e616e2232c4f10b710e661cc85b88817102c2dc445b88de16e213bc2770b7109e613c85b8881f103c2dc445989da16e222bc4eb0b71102620485b888a713042dc444f897e16e2226c4a10b7110c626185b8802307f4008418383060642089c0890225001610f8004819b033438743e18cd60f8220dc49b0fc90fde25384e484e70bd423440df84e6037a1fac4c70bb10676262819c818b084c06243ef873610c21e2c3c50c110f3625c83cc81830834060410d880e04321f6c3370b5503ae07584d4879b112c3ea4395891e17fc112431789ee0c5a0e8c1d10db502ae055859a862b0e542dc426d86fa0c520e5c4b3039609b427242c7810e01f42e6419d833a1342162c2c5058e0f6a079c081010a03cc2cd41df8936077a1dfc3090e82077a06dc0db0b35035606a859a86df0464214403b813e00ea180c36f0b35059624684970966059211fc4410601078614881e0847b085431f40b5847a08fc0c880b50a25047e181868081db05d408f40a381da18fc0514035820200d21d2c25b0cb10e5e1a6864287271d4429342638b4a098c2db43778d8e16da1bac0170b3d045e0a681168677082411340b7840a0e4c2bc85310a4202dc20c871c827f0a34033813e85a7022419d41db8dae0ddc1b486370bee135a00ec6390b3500163e480050e1d) (q (ReplayFast.packedGroup 6 0xcbc07a85ab0a3a100420a82a308ba125c1d3405d8b6604a400a876d0a0617342168461004e1bbc23c805d0e0902ce0fe85b3002a004c2d683b908c619140b880b305da1ca403884af012e08ac04c8521070a13a2059c5b3077204a400180150eda17342a0842d095e063c1a440af802616b42d980af0aee1692057c093002616b400a8003011a0cbc19285ab0b5e0a8c08680b305d1024e0098038805f0ae42d3401f800600542d983b908c605c428e4013803e00bc001848b0026169200fc02f0b6610e400a87a50b6600bc049801e814b0b0c26280c48127000c1df408583e2160a009c0130b66071c00a40138b3e005400980030b6600bc21c80850126196404dc05509161c7c2d14093802a132423b85b30872000c363834d034a118c16a85a506360032042c5b3005e10e42648015000a1962017c5b70a8e0dcc00182ae8027000c2d98065010a10e40098235051600bc3c980af0f021e3c37a8101035e06241dc8176802716940428217002502162db8373010a153c2d38015025e09ac16b82a502ca0c22042c0030c1e17da032c3ed0b1500f606d80d5008e0e1a009c5b30b4a193c06e400f823e169a001c5b300ca004c2d98065025a000c00a843d012600f4042858f0502003a042c5b304c20192007c0150b6610f40018093001e019201ec0150b6610f4001809300ca02141b8812d09ea10d4092815704aa097c1a681ef003a036c01e81ad032a151415e83510b59004e17f801303ad024e25383570b59019600a8003094e16cc21e859f00ca024c14a86c70cda169c1a6825b0b4a083419d810881270cbc2d640658b3e005400185b3087a019404980390b561b1c1a68141051d024e2cf80650026005400184a70b6616ac144809280cb000c00a85b305761692009c0030b6610f400a84a706ae16b4363834d045d000e2d98013000604b436f806480070054009859f014a000c2db80570b16026c2d682ab026f047c09b4085802a02142d941378b4e0834113818105ea1e4208fc1b105ae16ba052c33300270294009800e814b000c2db859f0b56004c04d80a50b59026e08783230005004e09c8012810b119c0f54013802a0c9c2d985b70b5616bc09a80250fe9000e00180130b49019636181d6802716cc09b86df02c2018c2db400f83de16cc096843d04de0cc40ec818507b60b1400740038b4a01942d9843d026e000c0f781d7023e076416286ab0bfa003e3bc800f0d39000e03285b3026e07f410c876b0bfa09fc0018063084a16fa001c5b3026e10f41eb83bd0c3a17f400980f503fa1e5c042807f064a000c285853f0a5a05cc04d4139828a16ca032c5b3087a16942db85ab026e1974032808b065a018a032c5b3087a04dc32e832700ca16bc3138548825f005413586e7002903de23982130276079423a40c188ba13842808402805f1e4c01740b384d60b2c3148165025d01be151811480cb07f42d985b70b16019403185de804304c4010405b839a026a02cc4090746102c1e44021855a016200ac0150296162a00ac05b00ae16cc0cb80150b4a008417f8390804316cc00a85a5026e016c2d686df0b561e5c2fe827f0a92008200ac015066a0054193806e813b1a3c0ce826d0a6501be2c581b900b6065c02b85a5018216b42d980150b5e113417881fd037e0ee40b8877102de01bc2d382510bf6174409c807d0c7e0c2c3b685cf04fe150420983d5032210ec21680b3036501be2d9805b018216b4178819700de05343a88309061603dc2e7406f8d1e0bc431f830b00de173c13f80c50c220024090809d035e06f20dfc58b012b16bc04a85268373065c06085ad0d1e0e0415741b3896a09020cec1b30339065e2d98015065a16b42db8439064e0afc16d405b8b3e016c0a5c335002903f60538239037e16942138223045208443f6405b80b6030413785b281830cb400a405b81fa162c0608015032e1fd400a80c10b661a3c0e081df061609fc0e2842b09b6173c02d81210372089a02dc5b300b60f64204840b0746052c2148211023200241e487510821071613f83d5029606e610883930011065e2d980150b4a0cb42d68197085604c434784db0b9e073c02d819d881606720cbc5a502620cb42d6865d08120ccc2d581b905e21d4409881cf0cba15b4086800881fb00542d980fd028b0cb413740fd818200542d980fd0fea0e041df40fd8d1e169419685ad07020e7426d40c181fa00541ba85b7002a167c2d9835b0c9e1a842d285a706e210c410680c1046605140a5c3b70772102424e414586b60dc432785a50d42169c35683d904fe051207ec7f5002902a6129859e81071024227840b08c901ce22783670d91018621c86b70eca134c267876d06ba081a019c14b0bc5007e32785a4802b00cc2d98061003e01cc37f801480e701cc34783a100c101ce00f8061006616cc00ac5b704be111c00a857309a609fc1a68759006b0ca42d7401f806a1bfc00f403580c20854385801f8b6600cc2db8061042a00d42c5801f038a169414e863f086208342d7830f044e0994247879080cb04dc3594061806a00e629c858a806b018400f80330b6600d4032831100721e1c0fa40398072085400e80730151019601a8061003e00cc2d985af089a038c1e5838901fa020c0bd85ff00c903f610a801d0566109201ac0610066007c2d980dd0f0e) (ReplayFast.packedGroup 6 0x35411c8221001d03560828136815702ac2c580d5020b050c033812f01360b0a079c0b10169035617f85ab0b4a018c0fe80f281970e040a840ab82e2050c01583730b16153c007407b831e1282032c4c9002a019405580d480cb035403d80a300ca03d403380ca81b704b4204811f00d60e9a06ac0e900c901ee00a807b02421a7c30e858b029e02041ba407b802a035403d858a81ab00542c580a90ec2047c096819c8197053c08f80cb00d202d4227840b06de0162015c5c900561622051c5b7002a028c00281fd01b604d406a80db020904d60fe81a9020b058c09d40db825a022a051c015063e028a06ac1210aa5028e00a80a30242053c14c8374814700540db8327023e028c0d2812d06e9028e180863f0b5d00f600a858b0b6e0cd401e821f0116028c055c1210d3d028e092842b074900f62c585b7007a053c0a3815b011600242d487c90176085406a80a30af900f625380e9001e06d410a863f01b616bc0cc8773007a09940558105048e04d431a406b825a047c0928099083e01ac0dd41a98242051c0ad8455067a033a0d2c099019202d20cec0c9013211f405a40038902000a0cdc3c7000505560aa800281ff03fc001419783c2000a0cac3cd0005064e170800283230d3c001418f867e000a0c5c317000506261438002805700ac001413f827e000a061c0c30005056e0ad800282b30564001414f829e000a0c1c4f7000506060ee800282e70754001410b8216000a0b8c18b00050596221800282c308ec00141118222000a0aec3130005048e091800282af092c0014147828e000a0a9c347000505461c78002829b0fbc001414b8dd6000a0a4c41b000505162b580028287182c0014007800e000a033c067000505061c18002827712440014139878a000a009c2a9000500460098010826b0a5c00141318e86000a097c557000504b62028002825315540014125856a000a08fc39b0005043e2388002821b10bc001410988da000a07ec49f000503d61ff800281d3108c00140df8d9e000a06ec1e90005036e1f88002819b1cbc00140cb83c6000a064c2690005031632a800280f301e400140c18462000a05ec691000502de0f98002816b1ee400140b387c2000a058c6ed000502be00983c0814b199c00140a18352000a04dc44b000502661f38002812f0f74001409587be000a049c143000502460ae800280ff052400140738522000a038c451000501ae149800280d30f8c001406187ca000a02ec3e9000501561f58002809f054c0014031851a000a00fc40d000500562db85a5006200540018409073611042ba801f0b4d005600180310b4a00542c5805503da013c0398625009e122c00184430736078c2d3831307d21ee420581c903360d34006404f86ea1a842d340318006169400a858b006201741778477048a189410a801d084a18fc1da83af059a013c1cf405d80aa09141ba405580060e6c2028667046a054c02e40318006129c2d280150b1607b403080550916026c2cf85a704ce03c43ae8363040a09ac0184055894e0dd402a86b080c3000c221839b080a199c11a805d85ba0544112402583da000a010c2950b4d007e001820d0862089c28b849c8033000c10a86ce802b169400182ef07d9004e1e7800380ba16b400c80210b6e000c00f85a68007004c001848d0029008610b80a100fd007e00a81fd00fe000c03440198032004c00a80030b4a0c9c2d782f10c7e0c2c167801f0c6e11ec18e401f8c7e0bc418582cf00fe004c00185b701921a841a285a7041a1a2c174401980260fcc00c8013002a16cc00f8061064e1644199858d004a008409a401f8026005403f8061036e165a00cc01307e6000c2d2801902f601aa00cc0150026162c074801900e2007c23d842b0c1901c600a8013064e16bc01285268033004c00c801300fe0d6c038407f80ba16b40098003002a01fc1c0847b0dad01fe3df85b300fe0ee42db801500ba16b436387b307a901fe0098017002601742d680610b16167c193809480c30cd4009405d865a004a018c1670169004e00980310b59012617383b08063005403f805d01260074018800301221b1c1a680db01aa0124058809700c2169a04bc03d017e0292030c5b3002a1b1c1a88125094e1114001809703960f6c1eb8303050a0eec15e85450322018204bc015094e099c38987210832144c0c14091883a01fe02e8093003a00c42db837b0006025c2d380990b4a07fc2d98131002a1be405781250de20d0c10e807f0121026604c81c101b603542fb8047017a0022057c0030856026606d84db009218da049c5b30062162c0bd800301f9024636c80618c5209ac0728242806316cc04885a50132018401884c90126033204cc01500ba16dc1bd80910b4a167c0018093012e169c3c482cb0e260cbc19285ab018216ba04bc4bd033200f2049c05d003a043a048c0030b3e00cc087408f83621c4431482cb0e26024405b40718f76005202ec093002a004c2d685b3015e167c19185a5011207f430e83650e7601c419281930b5e025c02e82ed011e0c1405983d301be007a04bc0150b6612c417583d10911023e1768305065e09fc2a485aa80e3004c2d985ad012602bc19185a50c7a02241b285a703fa1cec2e8861d0b6e167c001834d06a60d7c06580b300ba0bb4038808f012e02642d784070fa6))) (q (q (ReplayFast.packedGroup 6 0xbc2d68039004e00f2017c03d0046162c01783ec807b00e4011858b0b4a020401e8259047e16dc023c015007500f62d280390046162c00a803d0b5a18f434a85b70b4e1bfc0ab403d8046005409985b70b1600e40da85a480771bfc0c440158006005401e401b800e0e3200ac58b0a7200e400a858b00760fb40278723003500ee30985a4802b0054007c00f0b3d00be0188067027e054c0d3828e802b00bc2c585390b4a162c01c86950b4e00ec00a85b68077000c2c585a50072020423187610d7209741a6803b0436037c243874d0b55010608584da805f0034017403d811a167a01cc0390b16008c00c83ec8077000c253846307ee1bcc1aa875d06c6039c235402b8182065c3ee402982e201940c781910335006e0278140801f0234001400d8f12000a005c07302b60152001c03b0016003c0018409001a1bfc03480a907f6006a006c6ff008e167c00682c28037102c02c81190329003637f800706d20c5426a803d08dd000e00780030b5a164c00685af000608b2007c03b0016006c003811f02c200ac038809b0052102437f800f0082068c025804d001205341618369062a11a402880ef0091013600382fb0295012e027811f041e03b2020c58506d2052a014c01b025a047c02b858b0052169c06b81b1080e16ba014c04f0d59006e01d800b003600a402086ff000e012c13c40418dfe001c0b8804109aa0da4075404b8b4a096404540298dfe011c2048007001e012c014827b01de0e64237840b05860da41d7404b8dfe124c0b080030b5a0b8c2d24047800e01c413a40298dfe1024003846901060c54161401b8076002c00d80290b49010e08b814a8053000c0fe85ad05c600a42d3826b049e0a6c183818d059603841a081128053001c1bd84db029602fc021401b8006047c0b8816101fe16b42d2808b01121874128812102a2169c084805d02be006c0e1400b8b6e000c2d6800b06c2156c03b8029001700ec03b800b00960134023805300be01dc01d804b009a0084023405f83260074204811f08620834098822700d6002404a83ab05f6120c152837907fa0b0a029c0770076002c025804d008e053407a8193001208440358020808f0594012818f0382002400e80470932034c1b58379018e0b0c02980d8809b01dc02582390e02088c048876e809701dc02785e3000600ec03b800b0b5a00ac096811f009e026416883250b5e012c16182130715012e00185ad0812114c17b80c300ea0e2a005c5b700ee000c253800b0b5a0d843e28029800616b4013c1650bce0342005c05f00ee00ec026800b004e01fc048804b003a01b42d38009072e120a013c00b00ee0134113820d00da169a005c07700be00ec2cf804d094e05940b48701014e07040c0802503f608442d3800904d603c4314871300160534013816701ca090c0e885ab005202bc105405f8b6e01dc02f8003005610ac2bf85ac80bf01dc01d80030b5a129c015804f023e04b404c82d10856017c01980c90b160b0c1bb833906ba023c017405f805610ac02786590d5a0a7a026c0030b59010608f840b089e02841b780a88053146c29b804d01f600a416f81f1010a017c21f804080ef000c2d685b70b4a02b408140758812047c07182a302aa0c62035c409023e10c424e800300d501be35080250b4d01ae0c9814905f202ec03b824d04ee05e402c81a0807b1174085400f8812103c055400d801e003201dc0030fe900ae0278124801f047c07a80f6801b101c08f80f5054604540844003801e0034001807b054a00ec015803d06fa0b0c034c11f01360ff201ec02b0006001c26d80b1007900ae03d800d000600ec00782a50812001c179836d0056136c04b86628057047c015403b801a000c03d800f054a102408f812d074e102c01d80b5021e00f603882c2807700342048003023e04b4052800f00f60a9407e817508aa05141d3800706da002403a834b08ae1362007c00d0812000c003811f05e202f400783ab01860022007c00f0006047c006840900de01a417880bd000e17cc01e863500d60df4161809b081610a404e811d046e00ec004409d823e04b4086819e80d703cc3ac4069831601aa006c003013a0dcc062806903260032034c003013a01a401e82ff0b4a018c04540698976047c09686250296049408681f700d10276001800708f61d2c0a584d680570f0c08d802a80f701ec001406f86da18fa035c11f01ea01bc074403d800600f408f806502c2032c2d2808b04a2169a01ec003013a000c0b88007071a000c23d8110802b05c4003815708f60e32001c03d002a001404585b7014600f400a80030812003c34f809f0242040403580ab82ee04a204fc11f025a0294007818b08121a7c090806b01b604a42e982a50012027c0c340a9817203d402c403d8006028c2db8015007a1104059403d802a02a42188409023e04b4052803d00d6024c22a87ad093900f608f83a7031602942e9803d0549000e2db801500060014045811f025a053c31281a48007005405180ab0152047c09680030167141c2d340ab881202a408f812d014a053c16a81a507ea002201ec7ad0be500ae08f83c3082e0e9a007c00f007a001c01581f880f700c407a812f0272080a032c17102ba01ea01ec0650b6d003e01e802b06e602ac007807f01221154059400f807a00ac05581050b16) (ReplayFast.packedGroup 4 0x66a008c5a50b6e00440568004802316dc2d281030009002619680058b5a000c00b80050c4a004c00484bb06e6037c31d837f019a052c03040098b6e004400482950b4e000c00881ef000a05b4138401180220012009c0210029004601184a502b2167a004c003000a009400085a6800b005c31280050296006a002c003002e1894002817b0b4a16dc2ae86c1019e006424b82f506fe05cc0d240058b3e001400b837309760314004809301ba18940794005804e005c2d280050b6e004c3ae836306aa159c295853b0ade000c01181fd00521744008808700fa05bc02d402982fa174421b8449006e049c34f4027802e004c11e8034804308d40ac40178006008400b8029004e167c0f7800102da09c42d34027802a015c0104017802e16da010c2ff004e00840158003004607bc2d2802f0256018c17e85e10cee15bc1608185010e01f4100854102d61ad40d58515007e0ccc016402b804e00bc29381710062060c0154021804e00bc1c0822e802f008400b835b0ab600e4010806f002f132400b40218072008c00a84a50b3e048c010803280731324013802f84a61692013c33300270054001859f002616aa011c0a7002b162c29c80270072008c2c58015008e16dc12f844109a60d3406f8003054e16ac1e5832b0b5d009e0118015020e)) (q (ReplayFast.packedGroup 3 0x240e980050002169c106800680130014004859e800f00242cf82270242001c0bf4003800a063c0b2822900160ba4000c0010005002e01184a48013015c00a400782da000a002c0070b5e0c940024007800a0044004800b0b3e1694006808905fa00540018007001e1bfc071844d07f20e2409e845b02e6040403c80c907660adc1bf400d802a0dec0098003000e118c020400b8012004400680050b4a0b8c005400d8076005400e837b0019004e22681e6801b000c00387890b4e010c26d400b802200240b8800700161bfc26b400b800a000c0a78171000e0c9419785af0b5603e4006801f001609942d380b7008a) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481744 : (runProg 5 (evenMask 217) (s2481744,get4 s2481744 0) p2481744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h27 h28 h32 h33 h44 h52 h56 h58 h60 h64 h74 h94 h96 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481744 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1244 57),Z2644,(R u1 Z15 1)⟩,⟨Z452,Z1726,(R u57 Z2923 57),Z452⟩,⟨Z791,Z2124,Z3317,Z791⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2374,Z3823,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,(R (R Z1336 u94 94) u122 122),(R u101 Z2732 101),Z141⟩,⟨Z526,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z3037 121),Z526⟩,⟨Z864,(R Z2221 u108 108),Z3385,Z864⟩,⟨(R Z1072 u69 69),Z2435,(R (R Z4002 u32 32) u96 96),(R Z1072 u69 69)⟩⟩,⟨⟨(R Z272 u5 5),(R Z1472 u157 157),(R u56 Z2768 56),(R Z272 u5 5)⟩,⟨Z637,(R u101 Z1901 101),(R u121 Z3143 121),Z637⟩,⟨Z892,(R u37 Z2291 37),Z3521,Z892⟩,⟨(R Z1127 u94 94),(R Z2511 u33 33),Z4139,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1521 u32 32),(R u56 Z2808 56),(R u71 Z365 71)⟩,⟨(R u7 Z720 7),(R u56 Z2031 56),Z3231,(R u7 Z720 7)⟩,⟨Z913,Z2348,Z3645,Z913⟩,⟨(R u71 Z1171 71),Z2586,(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1253 57),Z2677,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z459,Z1749,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z459⟩,⟨Z802,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3322,Z802⟩,⟨Z1017,Z2380,Z3868,Z1017⟩⟩,⟨⟨Z160,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2748,Z160⟩,⟨(R (R Z594 u74 74) u108 108),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3110 57),(R (R Z594 u74 74) u108 108)⟩,⟨Z873,(R u60 (R u44 Z2231 44) 60),Z3424,Z873⟩,⟨Z1083,Z2477,Z4064,Z1083⟩⟩,⟨⟨Z293,(R Z1496 u94 94),Z2773,Z293⟩,⟨Z652,(R u37 Z1910 37),Z3158,Z652⟩,⟨Z899,(R u101 Z2320 101),Z3545,Z899⟩,⟨(R u7 Z1137 7),(R u121 Z2525 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u1 Z389 1),(R u27 Z1565 27),Z2817,(R u1 Z389 1)⟩,⟨(R Z728 u143 143),(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z728 u143 143)⟩,⟨(R u27 Z922 27),Z2358,Z3666,(R u27 Z922 27)⟩,⟨Z1182,(R Z2592 u122 122),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),(R (R Z2699 u120 120) u124 124),(R u1 Z43 1)⟩,⟨(R u27 Z496 27),Z1754,(R u121 Z2939 121),(R u27 Z496 27)⟩,⟨(R u1 Z821 1),Z2170,Z3327,(R u1 Z821 1)⟩,⟨(R Z1046 u5 5),Z2392,Z3952,(R Z1046 u5 5)⟩⟩,⟨⟨Z182,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u56 Z2757 56),Z182⟩,⟨Z599,Z1831,(R u57 Z3117 57),Z599⟩,⟨Z879,(R u60 (R u44 Z2239 44) 60),Z3443,Z879⟩,⟨Z1105,Z2485,(R (R Z4072 u32 32) u96 96),Z1105⟩⟩,⟨⟨(R u71 Z321 71),Z1506,Z2796,(R u71 Z321 71)⟩,⟨Z693,(R u101 Z1937 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z693⟩,⟨Z904,Z2335,Z3604,Z904⟩,⟨(R u7 Z1145 7),Z2551,(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R Z410 u137 137),(R u27 Z1571 27),Z2850,(R Z410 u137 137)⟩,⟨(R u71 Z742 71),(R u121 Z2093 121),Z3259,(R u71 Z742 71)⟩,⟨(R u27 Z935 27),Z2366,Z3691,(R u27 Z935 27)⟩,⟨(R u56 Z1201 56),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2716 37),(R u65 Z65 65)⟩,⟨(R u27 Z509 27),(R Z1760 u97 97),(R u121 Z2943 121),(R u27 Z509 27)⟩,⟨(R u65 Z849 65),(R Z2217 u108 108),Z3359,(R u65 Z849 65)⟩,⟨Z1054,Z2418,Z3959,Z1054⟩⟩,⟨⟨Z187,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u56 Z2764 56),Z187⟩,⟨Z628,(R Z1866 u108 108),(R u121 Z3136 121),Z628⟩,⟨Z884,Z2276,Z3488,Z884⟩,⟨Z1121,(R u57 Z2490 57),(R (R Z4078 u32 32) u96 96),Z1121⟩⟩,⟨⟨(R u7 Z340 7),Z1517,(R Z2800 u120 120),(R u7 Z340 7)⟩,⟨(R (R Z703 u74 74) u94 94),Z2011,(R (R Z3207 u94 94) u122 122),(R (R Z703 u74 74) u94 94)⟩,⟨Z908,Z2343,Z3633,Z908⟩,⟨(R u71 Z1161 71),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R Z436 u74 74),Z1595,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),(R Z436 u74 74)⟩,⟨Z765,(R u121 Z2106 121),Z3263,Z765⟩,⟨(R (R Z964 u67 67) u91 91),Z2370,Z3752,(R (R Z964 u67 67) u91 91)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2627,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1245 57),Z2645,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z454,Z1729,(R u57 Z2925 57),Z454⟩,⟨Z795,(R u44 Z2130 44),Z3319,Z795⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2375,Z3824,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u101 Z2734 101),Z155⟩,⟨(R (R Z544 u67 67) u91 91),Z1799,(R u121 Z3039 121),(R (R Z544 u67 67) u91 91)⟩,⟨Z866,Z2222,Z3386,Z866⟩,⟨(R Z1073 u69 69),(R u44 Z2436 44),Z4018,(R Z1073 u69 69)⟩⟩,⟨⟨Z287,(R Z1473 u157 157),(R u56 Z2769 56),Z287⟩,⟨Z644,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3144 121),Z644⟩,⟨Z894,(R u101 Z2310 101),Z3522,Z894⟩,⟨(R Z1128 u94 94),(R u121 Z2516 121),Z4146,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1524 u32 32),(R u56 Z2811 56),(R u71 Z368 71)⟩,⟨(R u7 Z722 7),(R Z2033 u39 39),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z722 7)⟩,⟨Z914,Z2349,Z3651,Z914⟩,⟨(R u71 Z1172 71),(R Z2588 u122 122),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1254 57),Z2683,Z35⟩,⟨Z460,Z1750,(R u121 Z2935 121),Z460⟩,⟨Z811,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3323,Z811⟩,⟨Z1023,Z2382,(R (R Z3945 u32 32) u96 96),Z1023⟩⟩,⟨⟨Z161,(R u27 Z1358 27),Z2753,Z161⟩,⟨(R (R Z595 u74 74) u108 108),Z1818,(R u57 Z3111 57),(R (R Z595 u74 74) u108 108)⟩,⟨Z875,(R u44 Z2232 44),Z3425,Z875⟩,⟨(R Z1097 u150 150),(R Z2482 u108 108),(R (R Z4067 u32 32) u96 96),(R Z1097 u150 150)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1497 u94 94),Z2784,(R Z295 u69 69)⟩,⟨Z662,(R u37 Z1913 37),Z3168,Z662⟩,⟨Z901,Z2325,Z3551,Z901⟩,⟨(R u7 Z1139 7),(R u121 Z2529 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z392 1),(R u27 Z1566 27),(R Z2832 u39 39),(R u1 Z392 1)⟩,⟨(R u71 Z733 71),(R u57 Z2070 57),Z3245,(R u71 Z733 71)⟩,⟨Z924,Z2359,Z3668,Z924⟩,⟨(R u56 Z1186 56),(R Z2593 u122 122),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1279 121),Z2700,(R u1 Z44 1)⟩,⟨(R u27 Z499 27),Z1755,(R u121 Z2940 121),(R u27 Z499 27)⟩,⟨(R Z833 u145 145),(R u44 Z2179 44),Z3328,(R Z833 u145 145)⟩,⟨(R Z1047 u5 5),(R Z2404 u39 39),Z3953,(R Z1047 u5 5)⟩⟩,⟨⟨Z183,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2758,Z183⟩,⟨Z605,Z1845,(R u57 Z3118 57),Z605⟩,⟨Z880,(R u60 (R u44 Z2240 44) 60),Z3445,Z880⟩,⟨Z1108,(R Z2486 u108 108),(R (R Z4073 u32 32) u96 96),Z1108⟩⟩,⟨⟨(R u71 Z330 71),Z1507,Z2797,(R u71 Z330 71)⟩,⟨(R (R Z699 u74 74) u94 94),(R u101 Z1938 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z699 u74 74) u94 94)⟩,⟨Z905,Z2336,Z3610,Z905⟩,⟨(R u7 Z1148 7),Z2560,(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u27 Z1572 27),(R (R Z2855 u103 103) u120 120),(R u65 Z424 65)⟩,⟨(R u71 Z745 71),(R u121 Z2096 121),Z3260,(R u71 Z745 71)⟩,⟨(R Z940 u3 3),Z2367,Z3696,(R Z940 u3 3)⟩,⟨(R Z1203 u32 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2719 37),(R u65 Z68 65)⟩,⟨(R Z515 u3 3),(R Z1761 u97 97),(R u121 Z2944 121),(R Z515 u3 3)⟩,⟨(R u65 Z851 65),(R Z2218 u108 108),Z3375,(R u65 Z851 65)⟩,⟨Z1056,Z2420,(R (R Z3965 u32 32) u96 96),Z1056⟩⟩,⟨⟨(R Z190 u67 67),Z1447,(R u56 Z2765 56),(R Z190 u67 67)⟩,⟨Z631,(R Z1868 u108 108),(R u121 Z3137 121),Z631⟩,⟨Z887,(R u37 Z2278 37),Z3491,Z887⟩,⟨(R Z1123 u94 94),(R u57 Z2493 57),Z4105,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z1518,(R Z2803 u120 120),(R u7 Z341 7)⟩,⟨(R (R Z704 u74 74) u94 94),(R u56 Z2025 56),(R (R Z3209 u94 94) u122 122),(R (R Z704 u74 74) u94 94)⟩,⟨Z909,Z2345,Z3635,Z909⟩,⟨(R u71 Z1163 71),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z443,(R (R Z1600 u91 91) u96 96),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z443⟩,⟨(R Z781 u32 32),(R u121 Z2109 121),Z3293,(R Z781 u32 32)⟩,⟨Z970,Z2371,Z3754,Z970⟩,⟨Z1235,Z2630,Z1235,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 (R u27 Z1248 27) 57),Z2646,(R u65 Z22 65)⟩,⟨Z456,Z1732,(R u57 Z2926 57),Z456⟩,⟨Z797,(R (R Z2142 u58 58) u170 170),Z3320,Z797⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2376,Z3854,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,(R (R Z1338 u74 74) u122 122),(R u101 Z2736 101),Z157⟩,⟨(R (R Z545 u67 67) u91 91),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3105,(R (R Z545 u67 67) u91 91)⟩,⟨Z868,(R u60 (R u44 Z2226 44) 60),Z3390,Z868⟩,⟨(R Z1075 u69 69),Z2464,(R (R Z4019 u32 32) u96 96),(R Z1075 u69 69)⟩⟩,⟨⟨Z289,(R Z1494 u94 94),Z2770,Z289⟩,⟨(R Z647 u69 69),(R u37 Z1906 37),(R u121 Z3149 121),(R Z647 u69 69)⟩,⟨Z895,(R u101 Z2311 101),Z3524,Z895⟩,⟨(R u7 Z1132 7),(R u121 Z2519 121),Z4157,(R u7 Z1132 7)⟩⟩,⟨⟨Z386,Z1553,(R u56 Z2813 56),Z386⟩,⟨(R u7 Z723 7),Z2055,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z723 7)⟩,⟨Z917,Z2351,Z3663,Z917⟩,⟨(R u71 Z1174 71),(R Z2589 u122 122),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2689,(R u1 Z38 1)⟩,⟨Z462,Z1752,(R u121 Z2937 121),Z462⟩,⟨(R u1 Z814 1),(R (R Z2168 u74 74) u122 122),Z3324,(R u1 Z814 1)⟩,⟨Z1028,Z2385,Z3948,Z1028⟩⟩,⟨⟨(R Z163 u3 3),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u56 Z2754 56),(R Z163 u3 3)⟩,⟨(R (R Z596 u74 74) u108 108),Z1822,(R u57 Z3112 57),(R (R Z596 u74 74) u108 108)⟩,⟨Z877,(R u60 (R u44 Z2235 44) 60),Z3427,Z877⟩,⟨(R Z1099 u150 150),(R Z2483 u108 108),(R (R Z4070 u32 32) u96 96),(R Z1099 u150 150)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1498 u94 94),Z2786,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z682,(R u101 Z1932 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z682⟩,⟨Z902,Z2329,Z3601,Z902⟩,⟨(R u7 Z1141 7),(R u121 Z2532 121),(R u7 Z1141 7),(R u7 Z1141 7)⟩⟩,⟨⟨(R u1 Z398 1),Z1568,Z2843,(R u1 Z398 1)⟩,⟨(R u71 Z736 71),(R u57 Z2074 57),Z3247,(R u71 Z736 71)⟩,⟨(R u27 Z926 27),Z2361,Z3670,(R u27 Z926 27)⟩,⟨(R u56 Z1189 56),Z2594,(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1280 121),(R u37 Z2706 37),(R u1 Z45 1)⟩,⟨(R u27 Z503 27),Z1756,(R u121 Z2941 121),(R u27 Z503 27)⟩,⟨(R u65 Z840 65),Z2185,Z3351,(R u65 Z840 65)⟩,⟨(R Z1049 u5 5),Z2411,Z3954,(R Z1049 u5 5)⟩⟩,⟨⟨Z184,Z1434,Z2760,Z184⟩,⟨Z609,Z1847,(R u57 Z3124 57),Z609⟩,⟨Z881,(R u60 (R u44 Z2242 44) 60),Z3449,Z881⟩,⟨Z1112,(R Z2487 u108 108),(R (R Z4074 u32 32) u96 96),Z1112⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1509,Z2798,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z701 u74 74) u94 94),(R u101 Z1939 101),(R Z3205 u122 122),(R (R Z701 u74 74) u94 94)⟩,⟨Z906,Z2339,Z3613,Z906⟩,⟨(R u7 Z1149 7),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z430 65),(R Z1577 u32 32),(R (R Z2856 u103 103) u120 120),(R u65 Z430 65)⟩,⟨(R u71 Z746 71),(R u121 Z2100 121),Z3261,(R u71 Z746 71)⟩,⟨Z947,Z2368,Z3706,Z947⟩,⟨Z1209,(R (R (R Z2618 u52 52) u59 59) u179 179),Z1209,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2722 u181 181),(R u65 Z71 65)⟩,⟨Z520,Z1765,(R (R u121 Z2945 121) u122 122),Z520⟩,⟨(R u65 Z854 65),(R Z2219 u108 108),Z3382,(R u65 Z854 65)⟩,⟨Z1058,(R Z2432 u103 103),Z3979,Z1058⟩⟩,⟨⟨Z247,(R Z1469 u157 157),(R u56 Z2766 56),Z247⟩,⟨Z632,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3138 121),Z632⟩,⟨Z889,(R u37 Z2285 37),Z3496,Z889⟩,⟨(R Z1124 u94 94),(R u57 Z2497 57),Z4113,(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),Z1519,Z2806,(R u7 Z344 7)⟩,⟨Z705,(R u56 Z2028 56),(R (R Z3210 u94 94) u122 122),Z705⟩,⟨Z910,Z2346,Z3639,Z910⟩,⟨(R u71 Z1167 71),Z2579,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z446,(R (R Z1604 u91 91) u96 96),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z446⟩,⟨Z785,(R Z2112 u97 97),(R (R (R Z3312 u96 96) u120 120) u124 124),Z785⟩,⟨Z982,Z2372,Z3756,Z982⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2641,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 (R u27 Z1251 27) 57),Z2676,(R u65 Z31 65)⟩,⟨Z457,(R Z1734 u33 33),(R u57 Z2927 57),Z457⟩,⟨Z799,(R (R Z2164 u108 108) u122 122),Z3321,Z799⟩,⟨Z1004,Z2379,Z3866,Z1004⟩⟩,⟨⟨Z158,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u101 Z2742 101),Z158⟩,⟨Z546,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3106 57),Z546⟩,⟨Z869,(R u60 (R u44 Z2229 44) 60),Z3412,Z869⟩,⟨Z1076,Z2475,(R (R Z4050 u32 32) u96 96),Z1076⟩⟩,⟨⟨Z290,(R Z1495 u94 94),Z2771,Z290⟩,⟨(R Z651 u69 69),(R u37 Z1908 37),(R u121 Z3150 121),(R Z651 u69 69)⟩,⟨Z897,(R u101 Z2317 101),Z3525,Z897⟩,⟨(R u7 Z1135 7),(R u121 Z2523 121),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨Z387,(R u27 Z1564 27),(R u56 Z2815 56),Z387⟩,⟨(R u7 Z725 7),(R (R Z2060 u103 103) u120 120),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z725 7)⟩,⟨(R u27 Z919 27),Z2356,Z3665,(R u27 Z919 27)⟩,⟨(R u71 Z1175 71),(R Z2591 u122 122),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1270 121),(R (R Z2698 u120 120) u124 124),(R u1 Z39 1)⟩,⟨Z493,Z1753,(R u121 Z2938 121),Z493⟩,⟨(R u1 Z817 1),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3325,(R u1 Z817 1)⟩,⟨(R Z1044 u5 5),Z2388,Z3951,(R Z1044 u5 5)⟩⟩,⟨⟨Z181,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u56 Z2755 56),Z181⟩,⟨(R (R Z598 u74 74) u108 108),Z1825,(R u57 Z3116 57),(R (R Z598 u74 74) u108 108)⟩,⟨Z878,(R u60 (R u44 Z2237 44) 60),Z3430,Z878⟩,⟨(R Z1102 u150 150),(R Z2484 u108 108),(R (R Z4071 u32 32) u96 96),(R Z1102 u150 150)⟩⟩,⟨⟨(R u71 Z320 71),Z1505,Z2788,(R u71 Z320 71)⟩,⟨Z687,(R u101 Z1936 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z687⟩,⟨Z903,Z2332,Z3602,Z903⟩,⟨(R u7 Z1143 7),Z2541,(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨(R u1 Z402 1),Z1569,Z2847,(R u1 Z402 1)⟩,⟨(R u71 Z739 71),(R Z2086 u33 33),Z3258,(R u71 Z739 71)⟩,⟨(R u27 Z932 27),Z2362,Z3690,(R u27 Z932 27)⟩,⟨(R u56 Z1195 56),Z2606,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R u37 Z2710 37),(R u65 Z64 65)⟩,⟨(R u27 Z505 27),Z1758,(R u121 Z2942 121),(R u27 Z505 27)⟩,⟨(R u65 Z843 65),Z2188,Z3353,(R u65 Z843 65)⟩,⟨Z1051,Z2414,Z3958,Z1051⟩⟩,⟨⟨Z185,(R (R (R Z1442 u91 91) u96 96) u124 124),Z2762,Z185⟩,⟨(R Z621 u5 5),Z1856,(R u121 Z3132 121),(R Z621 u5 5)⟩,⟨Z882,(R u60 (R u44 Z2243 44) 60),Z3471,Z882⟩,⟨Z1115,Z2488,(R (R Z4077 u32 32) u96 96),Z1115⟩⟩,⟨⟨Z334,Z1510,Z2799,Z334⟩,⟨(R Z702 u94 94),(R u101 Z1941 101),(R (R Z3206 u94 94) u122 122),(R Z702 u94 94)⟩,⟨Z907,Z2341,Z3632,Z907⟩,⟨(R u71 Z1158 71),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z431 65),Z1594,(R u56 Z2863 56),(R u65 Z431 65)⟩,⟨(R u71 Z749 71),(R u121 Z2102 121),Z3262,(R u71 Z749 71)⟩,⟨Z950,Z2369,Z3746,Z950⟩,⟨Z1220,(R (R (R Z2619 u52 52) u59 59) u179 179),Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2729 101),(R Z87 u74 74)⟩,⟨Z523,Z1773,(R u121 Z3036 121),Z523⟩,⟨Z859,(R Z2220 u108 108),Z3384,Z859⟩,⟨(R Z1070 u69 69),(R Z2434 u103 103),(R (R Z3984 u32 32) u96 96),(R Z1070 u69 69)⟩⟩,⟨⟨Z261,(R Z1470 u157 157),(R u56 Z2767 56),Z261⟩,⟨Z635,(R u101 Z1892 101),(R u121 Z3142 121),Z635⟩,⟨Z891,(R u37 Z2287 37),Z3505,Z891⟩,⟨(R Z1126 u94 94),(R u57 Z2503 57),Z4138,(R Z1126 u94 94)⟩⟩,⟨⟨(R Z360 u136 136),Z1520,(R u56 Z2807 56),(R Z360 u136 136)⟩,⟨(R u7 Z716 7),(R u56 Z2030 56),Z3211,(R u7 Z716 7)⟩,⟨Z911,Z2347,Z3644,Z911⟩,⟨(R u71 Z1169 71),Z2580,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z450,Z1712,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z450⟩,⟨Z788,Z2117,(R (R (R Z3315 u96 96) u120 120) u124 124),Z788⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2373,Z3769,(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1242 57),Z2642,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2481744 ok2481744)
