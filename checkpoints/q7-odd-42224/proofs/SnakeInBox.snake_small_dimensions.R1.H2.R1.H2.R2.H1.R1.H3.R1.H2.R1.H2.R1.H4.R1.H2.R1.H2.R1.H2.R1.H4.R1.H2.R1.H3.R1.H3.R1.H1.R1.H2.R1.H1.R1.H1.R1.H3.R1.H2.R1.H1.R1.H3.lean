import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2425602 : Store4 := (node (node (node (node (node (lf 155653) (lf 105015911211163) (lf 128108608430249) (lf 155653)) (node (lf 14295474323) (lf 44535120453641) (lf 8523833435) (lf 14295474323)) (node (lf 53328528777241) (lf 9076798001593970114710) (lf 3227941) (lf 53328528777241)) (node (lf 10994736874783114616866) (lf 140202833862871) (lf 2064508) (lf 10994736874783114616866))) (node (node (lf 13221798021) (lf 69823216705583) (lf 1024045) (lf 13221798021)) (node (lf 86871620378770) (lf 6241787981) (lf 16980590812) (lf 86871620378770)) (node (lf 2617548835) (lf 14832853203) (lf 3227973) (lf 2617548835)) (node (lf 96768634421388) (lf 6913024035) (lf 96768634421388) (lf 96768634421388))) (node (node (lf 110512261243017) (lf 140750240546976) (lf 909417) (lf 110512261243017)) (node (lf 102814874558611) (lf 123709085524113) (lf 17249067233) (lf 102814874558611)) (node (lf 125905692565667) (lf 53332555702301) (lf 3318163) (lf 125905692565667)) (node (lf 26941055115281) (lf 1892455) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 2214731785) (lf 125907571875973) (lf 2023603) (lf 2214731785)) (node (lf 2080595991) (lf 121510330785989) (lf 3162383) (lf 2080595991)) (node (lf 127005338443943) (lf 139103053717709) (lf 1277980) (lf 127005338443943)) (node (lf 12550824099) (lf 57731273498665) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 1204357) (lf 1126004372998013082) (lf 1925227) (lf 1204357)) (node (lf 14295474309) (lf 468414498119122952) (lf 16980599003) (lf 14295474309)) (node (lf 10625756950164884652048) (lf 123709622509769) (lf 3309867) (lf 10625756950164884652048)) (node (lf 129205167038635) (lf 140202699579551) (lf 125356808634426) (lf 129205167038635))) (node (node (lf 40134925950981) (lf 11732696719070832476190) (lf 1957999) (lf 40134925950981)) (node (lf 2147688470) (lf 761933) (lf 69826438225983) (lf 2147688470)) (node (lf 11476967587) (lf 14698569883) (lf 3162443) (lf 11476967587)) (node (lf 7449468967) (lf 15369789603) (lf 7449468967) (lf 7449468967))) (node (node (lf 95118293049477) (lf 1613893) (lf 663601) (lf 95118293049477)) (node (lf 120409073868947) (lf 5704933395) (lf 3187075) (lf 120409073868947)) (node (lf 125905692565637) (lf 105181121517887267174711324) (lf 3244399) (lf 125905692565637)) (node (lf 11215841098488869093392) (lf 495453140528414758) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 5436088337) (lf 1630279) (lf 1859795) (lf 5436088337)) (node (lf 6375858207) (lf 1761367) (lf 3293455) (lf 6375858207)) (node (lf 1384489) (lf 9298167940976811344076) (lf 1376296) (lf 1384489)) (node (lf 4228177943) (lf 7047274569) (lf 4228177943) (lf 4228177943)))) (node (node (node (lf 1089541) (lf 68723570745373) (lf 1126030764498763946) (lf 1089541)) (node (lf 1237015) (lf 8560262138234951729288) (lf 17114816699) (lf 1237015)) (node (lf 15100813471) (lf 123709622493337) (lf 3195197) (lf 15100813471)) (node (lf 1417261) (lf 53332622934048) (lf 139652204838996) (lf 1417261))) (node (node (lf 40134926082057) (lf 17114325167) (lf 7449927727) (lf 40134926082057)) (node (lf 10805780631) (lf 14832738445) (lf 69826371108926) (lf 10805780631)) (node (lf 1351717) (lf 53332555817045) (lf 3293515) (lf 1351717)) (node (lf 12819226795) (lf 6778560549) (lf 12819226795) (lf 12819226795))) (node (node (lf 385041) (lf 46734143692805) (lf 1007667) (lf 385041)) (node (lf 51131384602653) (lf 14698586323) (lf 3252619) (lf 51131384602653)) (node (lf 3154452519) (lf 121510733455517) (lf 3219847) (lf 3154452519)) (node (lf 11879686313) (lf 9076870068535266394310) (lf 11879686313) (lf 11879686313))) (node (node (lf 1812127763) (lf 179227241136199) (lf 17114783975) (lf 1812127763)) (node (lf 12819095707) (lf 51682885648406) (lf 3277079) (lf 12819095707)) (node (lf 468400752277356552) (lf 69825498701911) (lf 102266124582956) (lf 468400752277356552)) (node (lf 4161060886) (lf 7047258153) (lf 4161060886) (lf 4161060886)))) (node (node (node (lf 1122437) (lf 1564735) (lf 1024101) (lf 1122437)) (node (lf 5838659603) (lf 1925339) (lf 68727664771132) (lf 5838659603)) (node (lf 15100813469) (lf 1794139) (lf 3211583) (lf 15100813469)) (node (lf 97318390292621) (lf 9445746397715736690848) (lf 97318390292621) (lf 97318390292621))) (node (node (lf 110511187370117) (lf 17248542905) (lf 140203773485287) (lf 110511187370117)) (node (lf 50031738724379) (lf 53331750363153) (lf 9445881521099197104318) (lf 50031738724379)) (node (lf 55528088969221) (lf 68725718605853) (lf 3162463) (lf 55528088969221)) (node (lf 1450033) (lf 1044961022799544484) (lf 1450033) (lf 1450033))) (node (node (lf 11678236816) (lf 11953940565911115702276) (lf 67076786634802) (lf 11678236816)) (node (lf 990879889489084556) (lf 50583239802948) (lf 3350935) (lf 990879889489084556)) (node (lf 6912598055) (lf 123709890928797) (lf 102264782405656) (lf 6912598055)) (node (lf 1466419) (lf 9076870068535266164902) (lf 1466419) (lf 1466419))) (node (node (lf 1728659) (lf 15436792007) (lf 8523849851) (lf 1728659)) (node (lf 18144022470681) (lf 8191327264458147414166) (lf 3178785) (lf 18144022470681)) (node (lf 8560118005452542083208) (lf 69825364418591) (lf 1753174) (lf 8560118005452542083208)) (node (lf 1531963) (lf 7047028777) (lf 1531963) (lf 1531963))))) (node (node (node (node (lf 286725) (lf 855786745484361882) (lf 128108474212521) (lf 286725)) (node (lf 10537345157) (lf 44535120437257) (lf 8523833403) (lf 10537345157)) (node (lf 53328528777233) (lf 123709622509781) (lf 3326245) (lf 53328528777233)) (node (lf 102816082665643) (lf 140202833862815) (lf 2080894) (lf 102816082665643))) (node (node (lf 1122313) (lf 69823216705567) (lf 630829) (lf 1122313)) (node (lf 117658348609682) (lf 663629) (lf 17181941980) (lf 117658348609682)) (node (lf 6644080675) (lf 14967070931) (lf 3211591) (lf 6644080675)) (node (lf 3288719399) (lf 13060772241828668530722) (lf 3288719399) (lf 3288719399))) (node (node (lf 900803498022609028) (lf 140750240481440) (lf 909393) (lf 900803498022609028)) (node (lf 120409073885339) (lf 123159329734856) (lf 17249050849) (lf 120409073885339)) (node (lf 95119098552453) (lf 68725987057693) (lf 3228003) (lf 95119098552453)) (node (lf 3288703017) (lf 61029808365639) (lf 3288703017) (lf 3288703017))) (node (node (lf 3288473609) (lf 125908377247941) (lf 2056419) (lf 3288473609)) (node (lf 6375596059) (lf 121510599237829) (lf 3211535) (lf 6375596059)) (node (lf 127005338427555) (lf 121510330736797) (lf 102265050841116) (lf 127005338427555)) (node (lf 12550824083) (lf 860263) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 1335429) (lf 1126002723126591642) (lf 909419) (lf 1335429)) (node (lf 85772108710020) (lf 468418346611163144) (lf 16980598971) (lf 85772108710020)) (node (lf 10805829789) (lf 123709622509721) (lf 3178801) (lf 10805829789)) (node (lf 102816082649251) (lf 1144037465621479582) (lf 117661166649416) (lf 102816082649251))) (node (node (lf 22541666230281) (lf 12819325103) (lf 7449960551) (lf 22541666230281)) (node (lf 1677901832) (lf 14832771277) (lf 69827176546398) (lf 1677901832)) (node (lf 12013838499) (lf 16846119067) (lf 3195211) (lf 12013838499)) (node (lf 7449600047) (lf 15772475619) (lf 7449600047) (lf 7449600047))) (node (node (lf 112711552966797) (lf 46734412161093) (lf 60480119504944) (lf 112711552966797)) (node (lf 981871590655615122) (lf 6107619411) (lf 3195139) (lf 981871590655615122)) (node (lf 774711505958748292) (lf 123709890978005) (lf 3285391) (lf 774711505958748292)) (node (lf 97318524526761) (lf 468430992672604198) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 5436219409) (lf 56630687899719) (lf 1859763) (lf 5436219409)) (node (lf 3468267126628559306774) (lf 47834326425623) (lf 3326223) (lf 3468267126628559306774)) (node (lf 468400752277372964) (lf 1826911) (lf 102265856147496) (lf 468400752277372964)) (node (lf 4161159206) (lf 7047274537) (lf 4161159206) (lf 4161159206)))) (node (node (node (lf 2483101701) (lf 1423171021246398492) (lf 876645) (lf 2483101701)) (node (lf 1677910035) (lf 8560262142083443753096) (lf 16846250171) (lf 1677910035)) (node (lf 10805813401) (lf 119311307448473) (lf 3244349) (lf 10805813401)) (node (lf 4094042157) (lf 53332622835744) (lf 138552827412566) (lf 4094042157))) (node (node (lf 9740061028098951421956) (lf 17114325151) (lf 8523735087) (lf 9740061028098951421956)) (node (lf 10805780617) (lf 1712209) (lf 9445881521099734106334) (lf 10805780617)) (node (lf 24741763391523) (lf 68725987057755) (lf 3342667) (lf 24741763391523)) (node (lf 16040452267) (lf 468429893160960036) (lf 16040452267) (lf 16040452267))) (node (node (lf 148437157003280) (lf 55531042086981) (lf 811091) (lf 148437157003280)) (node (lf 414348759850500108) (lf 14295916691) (lf 3260675) (lf 414348759850500108)) (node (lf 56628003282983) (lf 139103053766813) (lf 85772107743256) (lf 56628003282983)) (node (lf 97318390276241) (lf 9076870068535266394278) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1237139) (lf 127008023060679) (lf 17114783959) (lf 1237139)) (node (lf 14966579355) (lf 47834259308566) (lf 3326231) (lf 14966579355)) (node (lf 6789194545579406164104) (lf 53332690001951) (lf 1523770) (lf 6789194545579406164104)) (node (lf 34088216215574) (lf 7047258153) (lf 34088216215574) (lf 34088216215574)))) (node (node (node (lf 13221601413) (lf 4228341807) (lf 827469) (lf 13221601413)) (node (lf 5838725143) (lf 15705260236) (lf 140754468946140) (lf 5838725143)) (node (lf 10805780625) (lf 6376104027) (lf 3277119) (lf 10805780625)) (node (lf 792728653582860428) (lf 1859683) (lf 792728653582860428) (lf 792728653582860428))) (node (node (lf 110512261111941) (lf 17248542897) (lf 140203773452463) (lf 110512261111941)) (node (lf 10404368998033204142098) (lf 5436416017) (lf 9445881518900173848766) (lf 10404368998033204142098)) (node (lf 10773348923200854310916) (lf 53332555767885) (lf 3211615) (lf 10773348923200854310916)) (node (lf 26941189365801) (lf 1044961022799544484) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 1187857) (lf 125907840344261) (lf 2056439) (lf 1187857)) (node (lf 2214846487) (lf 6174711890) (lf 3178761) (lf 2214846487)) (node (lf 10847144907794660253730) (lf 139103322218701) (lf 109961363914776) (lf 10847144907794660253730)) (node (lf 483379) (lf 9076870067985174806694) (lf 483379) (lf 483379))) (node (node (lf 10403111059) (lf 1646665) (lf 8389615707) (lf 10403111059)) (node (lf 53328528793629) (lf 9076798002144061571222) (lf 3211553) (lf 53328528793629)) (node (lf 8560118009301034123400) (lf 12913153249393756520478) (lf 1835104) (lf 8560118009301034123400)) (node (lf 4501284810151336230954) (lf 7047028777) (lf 4501284810151336230954) (lf 4501284810151336230954))))) (node (node (node (node (lf 286739) (lf 1126004372998078634) (lf 128108541542600) (lf 286739)) (node (lf 14295474329) (lf 468418346611163204) (lf 17114833147) (lf 14295474329)) (node (lf 53328528744465) (lf 119311441764553) (lf 3309863) (lf 53328528744465)) (node (lf 129204361732267) (lf 140202699612375) (lf 109963645616186) (lf 129204361732267))) (node (node (lf 22541666164741) (lf 8523341871) (lf 8389238829) (lf 22541666164741)) (node (lf 1253401) (lf 6241755205) (lf 2089087) (lf 1253401)) (node (lf 2886000675) (lf 16846151899) (lf 3227975) (lf 2886000675)) (node (lf 4228259887) (lf 15504023779) (lf 4228259887) (lf 4228259887))) (node (node (lf 95118293082253) (lf 1153025970560958624) (lf 909361) (lf 95118293082253)) (node (lf 102815008776339) (lf 5839167571) (lf 141304291885280) (lf 102815008776339)) (node (lf 125905692598437) (lf 68725718556749) (lf 3309923) (lf 125905692598437)) (node (lf 3288702993) (lf 61029808136231) (lf 3288702993) (lf 3288702993))) (node (node (lf 5435957257) (lf 125908377182341) (lf 2056403) (lf 5435957257)) (node (lf 4228112407) (lf 14832804037) (lf 3244303) (lf 4228112407)) (node (lf 95668787273890) (lf 139103053717661) (lf 117658213859356) (lf 95668787273890)) (node (lf 4228276247) (lf 7047274569) (lf 4228276247) (lf 4228276247)))) (node (node (node (lf 1335443) (lf 68723570860077) (lf 876587) (lf 1335443)) (node (lf 116558434287748) (lf 468418346611146760) (lf 17114816747) (lf 116558434287748)) (node (lf 123705863954589) (lf 119311441666201) (lf 3211569) (lf 123705863954589)) (node (lf 129205167022243) (lf 1843297) (lf 138551887888456) (lf 129205167022243))) (node (node (lf 40133852274697) (lf 12819325087) (lf 8523735147) (lf 40133852274697)) (node (lf 17593863946248) (lf 14832738501) (lf 69827176546366) (lf 17593863946248)) (node (lf 11476983971) (lf 9224371956933029675162) (lf 3244363) (lf 11476983971)) (node (lf 11879702695) (lf 15504007331) (lf 11879702695) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 55530505183301) (lf 1007715) (lf 918828892453707908)) (node (lf 981886983952621714) (lf 5839151123) (lf 3219847) (lf 981886983952621714)) (node (lf 1368103) (lf 123709890977949) (lf 3252619) (lf 1368103)) (node (lf 11879702701) (lf 495453140528185382) (lf 11879702701) (lf 11879702701))) (node (node (lf 7674638256168252833928) (lf 179226167279687) (lf 1728691) (lf 7674638256168252833928)) (node (lf 10805829783) (lf 52232641372183) (lf 3211543) (lf 10805829783)) (node (lf 468396903785332744) (lf 53332690034775) (lf 109962437656616) (lf 468396903785332744)) (node (lf 4161159190) (lf 57731273269289) (lf 4161159190) (lf 4161159190)))) (node (node (node (lf 4630585349) (lf 1423205656064114716) (lf 1024107) (lf 4630585349)) (node (lf 2080579607) (lf 876635) (lf 16846119099) (lf 2080579607)) (node (lf 10805813393) (lf 123709622395033) (lf 3277117) (lf 10805813393)) (node (lf 4094009381) (lf 53332488618016) (lf 139652339056726) (lf 4094009381))) (node (node (lf 9740205143287027277828) (lf 140200551866543) (lf 69826438324271) (lf 9740205143287027277828)) (node (lf 14564139161) (lf 6510223437) (lf 9445881521099734106302) (lf 14564139161)) (node (lf 55528088969251) (lf 53332555816989) (lf 3342673) (lf 55528088969251)) (node (lf 12819226791) (lf 127558718603460) (lf 12819226791) (lf 12819226791))) (node (node (lf 1302673) (lf 55531042021381) (lf 811059) (lf 1302673)) (node (lf 88521223397517) (lf 14430134419) (lf 3285391) (lf 88521223397517)) (node (lf 6912548903) (lf 123709890928845) (lf 92369177608216) (lf 6912548903)) (node (lf 11879686289) (lf 8781695141208057757862) (lf 11879686289) (lf 11879686289))) (node (node (lf 1269907) (lf 14362935495) (lf 16577781975) (lf 1269907)) (node (lf 14966579351) (lf 51682885550102) (lf 3195163) (lf 14966579351)) (node (lf 8560118009301034123428) (lf 69825498701855) (lf 1638472) (lf 8560118009301034123428)) (node (lf 12416524441) (lf 860233) (lf 12416524441) (lf 12416524441)))) (node (node (node (lf 1351813) (lf 4228341791) (lf 827437) (lf 1351813)) (node (lf 10256777031044749778962) (lf 1679437) (lf 17181942010) (lf 10256777031044749778962)) (node (lf 15100813465) (lf 6107586587) (lf 3350935) (lf 15100813465)) (node (lf 96768634470564) (lf 6913040483) (lf 96768634470564) (lf 96768634470564))) (node (node (lf 92919001391241) (lf 104465954111648) (lf 131407344877742) (lf 92919001391241)) (node (lf 10404369013426501148690) (lf 6510223377) (lf 9408965512754617893054) (lf 10404369013426501148690)) (node (lf 95119098552483) (lf 68725987057749) (lf 3244383) (lf 95119098552483)) (node (lf 3288719405) (lf 125909249589412) (lf 3288719405) (lf 3288719405))) (node (node (lf 1140957193) (lf 125908377215173) (lf 2023651) (lf 1140957193)) (node (lf 4228128799) (lf 5704925252) (lf 3211529) (lf 4228128799)) (node (lf 96218610196643) (lf 123709890863261) (lf 138548666662936) (lf 96218610196643)) (node (lf 417827) (lf 1908841) (lf 417827) (lf 417827))) (node (node (lf 10537345171) (lf 40136939708425) (lf 8389615675) (lf 10537345171)) (node (lf 53328528793625) (lf 9076770979996205891734) (lf 3326241) (lf 53328528793625)) (node (lf 8560118009301034107016) (lf 12913288357382577635358) (lf 1867876) (lf 8560118009301034107016)) (node (lf 4501284810151336230938) (lf 128108608659657) (lf 4501284810151336230938) (lf 4501284810151336230938))))) (node (node (node (node (lf 141839281831940) (lf 1126004372998078618) (lf 128108541313192) (lf 141839281831940)) (node (lf 14295441541) (lf 360328107062231048) (lf 16980599019) (lf 14295441541)) (node (lf 10625473221738958618640) (lf 119311441764505) (lf 3162411) (lf 10625473221738958618640)) (node (lf 102815948431523) (lf 140202699612319) (lf 116560715481146) (lf 102815948431523))) (node (node (lf 40133852209157) (lf 8523341855) (lf 13429788190295175299116) (lf 40133852209157)) (node (lf 18143619768329) (lf 630853) (lf 69827243663423) (lf 18143619768329)) (node (lf 11208532131) (lf 14967070875) (lf 3342663) (lf 11208532131)) (node (lf 7449485359) (lf 15772459235) (lf 7449485359) (lf 7449485359))) (node (node (lf 112711552868493) (lf 140749837828256) (lf 7449747505) (lf 112711552868493)) (node (lf 120409073901723) (lf 6107603027) (lf 3162371) (lf 120409073901723)) (node (lf 125905424130181) (lf 68725718556701) (lf 3178861) (lf 125905424130181)) (node (lf 3288670225) (lf 495453140528414790) (lf 3288670225) (lf 3288670225))) (node (node (lf 3288604689) (lf 954875284611965060) (lf 2056371) (lf 3288604689)) (node (lf 6375596055) (lf 990910679573217476) (lf 3260687) (lf 6375596055)) (node (lf 126455515504802) (lf 139103053652125) (lf 139648446742556) (lf 126455515504802)) (node (lf 3422871575) (lf 7047274537) (lf 3422871575) (lf 3422871575)))) (node (node (node (lf 10872832132) (lf 68723570860061) (lf 16040943787) (lf 10872832132)) (node (lf 116558702723204) (lf 8560226109437932765320) (lf 17114816731) (lf 116558702723204)) (node (lf 10805829785) (lf 123709622493385) (lf 3178813) (lf 10805829785)) (node (lf 1053937981860438178) (lf 53332622934096) (lf 139651399532616) (lf 1053937981860438178))) (node (node (lf 40134926016521) (lf 17114325179) (lf 8523735143) (lf 40134926016521)) (node (lf 2147688456) (lf 13758931085) (lf 69827176415294) (lf 2147688456)) (node (lf 8338730055520019054755) (lf 1810525) (lf 3260747) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 1876069) (lf 11745452199) (lf 11745452199))) (node (node (lf 253969) (lf 55531042054213) (lf 1007699) (lf 253969)) (node (lf 1286173) (lf 14430150867) (lf 3227907) (lf 1286173)) (node (lf 2751782947) (lf 139103053766869) (lf 3187075) (lf 2751782947)) (node (lf 11879702697) (lf 128108608413863) (lf 11879702697) (lf 11879702697))) (node (node (lf 1204243) (lf 179227241021511) (lf 1126035161941164210) (lf 1204243)) (node (lf 10671579287) (lf 51682885648454) (lf 3227927) (lf 10671579287)) (node (lf 468400752277372936) (lf 69825498701915) (lf 1409068) (lf 468400752277372936)) (node (lf 3355754518) (lf 860261) (lf 3355754518) (lf 3355754518)))) (node (node (node (lf 4630814725) (lf 1423205656064000028) (lf 876589) (lf 4630814725)) (node (lf 5838675991) (lf 181426532859980) (lf 2072701) (lf 5838675991)) (node (lf 123705863938193) (lf 1008925627771322520) (lf 3326269) (lf 123705863938193)) (node (lf 2213825486369090469900) (lf 9445746397716005191840) (lf 139653278580836) (lf 2213825486369090469900))) (node (node (lf 92919001325701) (lf 140200551866527) (lf 13503584176538450182190) (lf 92919001325701)) (node (lf 7969822190145161576584) (lf 6510223433) (lf 9445881521099733975230) (lf 7969822190145161576584)) (node (lf 24741763391493) (lf 68725718605909) (lf 3277149) (lf 24741763391493)) (node (lf 16040452263) (lf 127558718603428) (lf 16040452263) (lf 16040452263))) (node (node (lf 1433759) (lf 11953940561512800755716) (lf 679987) (lf 1433759)) (node (lf 14832345243) (lf 1744981) (lf 3326211) (lf 14832345243)) (node (lf 6912532515) (lf 139103322218709) (lf 1245208) (lf 6912532515)) (node (lf 11879653521) (lf 9076843046387410583718) (lf 11879653521) (lf 11879653521))) (node (node (lf 1466515) (lf 15436677319) (lf 2056315) (lf 1466515)) (node (lf 1318945) (lf 9076798002144061571270) (lf 3326235) (lf 1318945)) (node (lf 8560081976655523119240) (lf 69825364451359) (lf 1736788) (lf 8560081976655523119240)) (node (lf 12416516248) (lf 860201) (lf 12416516248) (lf 12416516248)))) (node (node (node (lf 1613957) (lf 8523341883) (lf 1024077) (lf 1613957)) (node (lf 118207768879251) (lf 5436448837) (lf 140754468946140) (lf 118207768879251)) (node (lf 15100813457) (lf 14967087323) (lf 3178821) (lf 15100813457)) (node (lf 96768634470540) (lf 7181492323) (lf 96768634470540) (lf 96768634470540))) (node (node (lf 110512261177481) (lf 140750240546992) (lf 139654017663150) (lf 110512261177481)) (node (lf 102815008792731) (lf 12396644407632368042000) (lf 17249067261) (lf 102815008792731)) (node (lf 125905424130211) (lf 53332555767837) (lf 3277151) (lf 125905424130211)) (node (lf 3288719401) (lf 127558718357668) (lf 3288719401) (lf 3288719401))) (node (node (lf 2214731789) (lf 117111478853765) (lf 2023635) (lf 2214731789)) (node (lf 6375612447) (lf 6174711876) (lf 3326217) (lf 6375612447)) (node (lf 127004935774371) (lf 139103322218653) (lf 139648178307096) (lf 127004935774371)) (node (lf 417811) (lf 7047274597) (lf 417811) (lf 417811))) (node (node (lf 14295441555) (lf 57729796874311) (lf 8523833451) (lf 14295441555)) (node (lf 18143888220177) (lf 9076798002144061472918) (lf 3178789) (lf 18143888220177)) (node (lf 1400875) (lf 140202833862875) (lf 1884262) (lf 1400875)) (node (lf 4501284809600976371738) (lf 128108608659625) (lf 4501284809600976371738) (lf 4501284809600976371738))))))
set_option maxRecDepth 524288 in
private def p2425602 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9b2363c1af0d8d193e0f0864e8d8f04b40c746c584da1b0e292852c89d70f241e3815309d518fe054863f072113ae275826c81db03b405046c1804a02ba35fc45109591af60ee81df09951aee04b81f08d730dc4255440d85be19e412585b6817706dc0b2407183fa01c40fd81fd081a02ec27b85328d6f0af408285d48ceb087c33a46b583b6087c2ff46b381b6039c1c841a78352069c0b545a788fa083c2d3421b83b6086a27fc4530795131e26384fe8d0714ac34c86830b6d1ac604a80a88d5f0b240ef845884ab095409c83b283ff076c0ff41718056071c0b841ff843e07fa356c43509591aae07e809501591aa601882888d4f10b425646a581c207f2351c03105151a8610f81ea8d3f0e941fe83b68d3b087c25645e388ea178a303c69d099e0094303469d8266053c0b5454f83d6153c0f644ff89fe04ea0b8c171024205ba34dc09503b60ec610e81ec85bb106c20983b10a66135c16482dc8d33089c11284e28d2f040c1ca469582d6004c0b74693806205b2348c33107211a3e1d083ca8d1b0a9c16f46898d120dea345c4bf0b051a26163831b05b5088e24180e7044513e606e80df095d042627c81088d0f120c1ba82228d0b105c211852a8443120c1108683886612b2340c4130766094c295467f88520f4a33ec41b0a5919ee21784aa811b01d40464679858e0cc416d4223844612ba28dc25b0a3519de24384a08ceb120c2ed467389061952338c3d107ae06dc21f466f89a61494137466d849e0eca335c36f06ea16da334c02b0ccf0414057466580620fe40b84663815e02a401586248cc30b2416d464d856a16da325c36b0b9309a417c44f580e202ec27a809c8aa300c4301454f82a2053c312454d84a20b7a2a5c14f026605b2077c4eb04e101ee077807b014515160e881f50479150e0c3864d053515060f1864b05350806100823b033d0bee17c82fb08ea09da298c1e303c2003a28ec4950a3a081a0e6c1cd03aa14c229cc4610b9114c62e28059017e080a22ec1e104150f561ea845d07b11476064800e89af147426b45178a3a145a281c51d0a0513f628e84fc89ef147427b44f38a3a13ca26fc51d09bd0a5e2a0829680a7150402940078a96001a272c54d09c914062a6850089df153427745258a9a1492295c5510a55132e2a884ca8a23154428844e18a9e1382283c54f0a0d13a62a78538874715141d144e58a860e8a14bc531052d014e274805289c3138402944d389ca014a003c4d3000d135e26b800686430ffc1904039862600e22f5c1db0bd5168e0d785a28cbf10bc1cec39d0791197629484988cb711d413983d08cb30b1404b82f08c5309cc31443b98772014a2f9c09d000e17cc276465788ba0ef2265c4cb000d195621784ac8ca705540b644c5871a1312328c33d0931189e16286268c9f061c102464d89260812325c49303120812324c2c705b5133626680528c8f0dac1c7464587520ef227cc4f900a5190e029810709f313842a784f885ff055421783cc85f30be422f82fe8a370ff41da44e7837e071c233c2290a36014a1dcc54b09cd082615e81c70895080e104846704050c860a283a507710c7e190831f05ed16b621485ac8b87075c2e144bb807a01b225cc4bb08b612e2320c479093118fe048836b05f518f60a383b68c77061c097463985960db4177463788f212ba263c54f098e001a290c54d0a4118d604b80aa8c67024c055463188fa18be1a184988a6714cc14b462d865e1282315c2b9051518a602082908c4f0cf416d4625812a024c2684623856e0a32310c09703d9187e0ea81cd00b1142e0e4850b00a5187608083948c37040404b80a889c7138c0294619873a0f1a066c0f30199185e16282da8c2b0adc1ca452d8a5a0a5a309c33f0c250ece1d9845305b9184e12782de8c1f0404307461184920b7a307c031015d183624285828c17118c20183b68c130ffc1db4607826e05c2297c53709ab0a5c26a852e8437054410d81ea8c0b00c405543bb84c20eea2fac3a507fe17d2301c3f9056e0a2a300c3a508ea09cc1fe83d68bff05540f5417587fe05d22fec4790bb5146e273854b0a3517ee13182e68bf30e9412e83fd077517de0a38265077517d609f83b684bf0e9c1da40398072097c1484529889e0b6a264c4c90a520a5a2f9c551099517c616282f08bdf0a2403282848bdb114425745eb843e07b22f4c451093106d60e7823d036a05ea2f3c25d0769179625f85b48bc709cc180452b8a560a5a2f0c33d05bd177e0c3820a8bbb16ec2bc45c5845617122edc371095d176624384890535175e0bd812702f9175619e83948ba70e941da45d1865e126a2e7c2ad09351736139847505f9172e23e84988b93116c10345c784ba0eea2e2c22d00b1170e0e780588b830ea42de44f589da154427a45bf867e0b7a2dec07f001d16ee16282dc8b73087c25745b780a60a5c27185510a5516d6242849c8b67122c23745b1874a0ffc1e945af81de01ec05045ad86d612aa2d5c2cf05f516a616782f68b4f0d1c24c4023804602b22d2c3c908aa07ba275c52709b3014c26c84ea8b4704b40b344d1800e014c265855109c5133e00384d1099d16861a7836186c20a6a2cfc007052e133c2a6852c8a1713842a7850a899b138c26684cb029e001a2cec2f108ae07b22cdc2b506820e522ccc25d05cd) (ReplayFast.packedGroup 6 0x10e42bf43ad875a15fa238c4710afd11d623a857e87ff0ffc2bf4401880215fa1fec3fd0afd168e1e085a282cf0f040b343db87b615fa1eac3d50afd0f4e1e9857e87af0f5c2bf43d187a215fa1d5c3ab0afd0e961d2857e84f30f0413c44058782101213bc3c104ed101e1e084068c93090c12081d103ed0cde19b8648855f0554157470382d6018c0b646538062194a056c10501591bee1e281ee8df31934358c1050729033603a80cc8d5b07d43af824103ae1712352c0ef0aa110f615b86fb0e920dc41a083930d4a03ec0bc843d08950c4e189873a8b7f01040fa817c81bb1b9c06dc0dd01b516e6123824103aa171228fc1f50ebd00de01b8702886703f4358429f844a10ca141c4830b71095e254870c81f3025407c80a880cb0cfc05780a90b7e19e429483910c3a0a0c0328095002a0a7c12b851f09d21384264837d044a1ab230ec33f0c39182637c80d8864f0e9430440cd864e03323b0c1bf038e0ee204fc2d5013e0bf23afc247047e046c2e240ed83de07ac072809c816302c403980ec8ebb10c40a983cc8eb700bc3acc1c702dd1b3610f86cc8d3b120c34e431d87da0c723abc075040d1d4624987508eab071c0df85b68e7f124c237417f83b607ac0fd814d02fd1cc6215873e8df31be40c1822a831b063410245d385e20bbc04d866e8b9f10bc0aa83e708f61cf432583cc88f710bc1f381550b4910f625584b1034a1b72207c26b07d20f2a19dc0dd0e61094e19d82528593173c2e942af87c60f220d9c40f036610f20aec47b059104be0ae812e80370abc00d46d58daa0eda3a9c1eb03da05640ab86248daf0dc436b45b38e8e16ca310c1db0c4116ce2d981e3001d1d4624a82628e7f0e7c1e346ed812e1bb2366c4830d9a17aa376c6ed0c4111b604b846d0e7e07c235fc4030b82171a010c021001d0b9e2328493092a098c17344cd80521332236c6bf0c41036e06d84f908a207b2219c43302a211b2071c0e301c217b40f643d98afe0f642ba462987fe1d420d7c401035d0f860a08644873b0f841ce41af861a18a2096c1af02591d461d287328cff0fdc0b7449988960a8c15f431d806205ba164c337093102f618e82c90179099e350867f0959006e00d82668e9f1af42a74287850e0a341f482708a6b137c29a40ad8dea02b23a6c1890339094e12982de8e970e9c1db44af89020dbc25745c1810e1702266c02f09991b9621786e48e930dc437546cd8d9a12ba065c2050196082a3a3c3ad03c216ca3a2c2690c551cf6217873c8e8705e436e84ac8e8312c4257848102f103c616282c90139032e07880ca873b05541ce446d8d7e07aa01ac6950069049e230846c81770f5c1e88127017501ae033806a8e7f10a40a683d4894f116425383c88e7b0f24226867a8e431c84178473b80820974201829082ff05fc097473981ca0bc239bc6f502dd01ae03583928d230dbc34847078d720f0c22c46a582061c1a038c6a500e11cd6077828484cb09940a483bc821f046c08780588e6705141db464b8122192a131c26305351cc607280ac86370e5418d837c8e5f0b3c3974677803e0b9a338c3a50cee19c2192c32508dd1cbe182859885430e4415083928e5b01942254697857a1a5a395c1130a891ca622185d48087010c0b9472784d60bba302c0970c0904a609482068e4b122c24e472382aa197a390c44f0cf5059624584a0825b04b40b2471f86861c7610886408e3705540f8471985d60f2a38bc1df012607ba350c1db0d41029e053816e8bbf11540f5443f8926124421f4543830e150c0e6819e8a87002c2ef804b0e2e150a31dc15f0c751c5e02285c48c5700bc31545df8186125429885de8e2b12041b784ab0e27110c1c7422b8456080a388c2c506e20bba22ec18d08b91c3e25781ab09551176249845c8e1b0e441c9842d0666193231dc1e1075a04f431d467f829a19fa1a7c60d069d1bc601586f08e1700b431546f7867a19022d6c4750b5909860a382608a8707842a14631841e18c2374c1bf0dd11b6e10685728a3b0ff437b4009892a002228dc3a50a3506c60aa86ee825308ac1058129031d002606481e3001a002414c851d0362082a1f2c3e504d61b6c1794261880609841df46c586e20dbc362470988060ed212fc25d0113100c12f408181120204007446d88da0bda383c2b907251c160808343072913fe27f82f28b5b09cc32d85ad05ed1c0e0a3817c8e0311e432a4673843e19ca0d8c1b1031d1bfe34c84e306ea12ba1e7c3cf04ed1bf61a3861687b311d4200827307b10cd619a836f07211bae15b838e86730ce437546fb866a0dbc1c746f9822a042c02c46f7874a180405d865a8deb019403083928de717fc0aa845507911bc608280ac899b054426646ef812e09ac0f786ed88ae0bca375c47b09310db61b9836d0b6d1ba61f386e882f310cc21685b68033006400e81788dd310c4225461987ca09ac14543df87be10bc30c465f87be197a373c2b70725028617e82f701ea01cc05046e58caa11341e346e384d60f3236ac6d507691b7623f86dc8dc30b14177467d882619f236fc42f0caa12c423f866a8dbb12042db46db88a60f1a36cc4810955193615e864c8daf025c310845705e11b5601082668da70adc1fc844a869f0d3c24f46d1889e1ae2367c1d7048d1b36048836b05f51b2e26586c98a46)) (q (ReplayFast.packedGroup 6 0xca419641cd87c610bc32a844d0791056e0208315016d04961b8873c82430a9c1518284821f0b4c0074103875a057c35140c7844a0a1a029c0c70405013e03486430721000e0298003044a089c10f8219094a16042b98479009e15d42628749065e0d0c2b086b904ae03dc12181cd015b10842b7405f839e043a027c0530b0209ec02f8577009e01ae20c857c80bf11e40018225044e0dc4162833d01361c4438386e100d219ba027c3af04f60b5c2bd80530b0211e4001837105d209e402f804f012e026c17a86fb0d71017e001837102aa0fac02f809b00d5014e0ad80ad00a6000c1128227043e08641b8812500d20af419783930206048410a81650ab10486001821f06e2056c113822500a602b40928069065e04840b2856a842b05942b1872b0ae210742c481e58602128203bc0770ead056e056805300060894113837108821ae4227848108fe0bbc0ad806907ea1a3c137415b8cde1b7413f815a832f051c1dd406980d20e42090c3f7024105e61d283b6824302b40298497000608941138371024a0cac0e382bd03d2112c1c785f105e2102c15482cb09aa14dc090412586e2049433785d30c721b4421681790c9a056e150838f0682190a092c371087a111a090c38f0726040c1a440ad86e2025c17a800300a60bc422786b9044a089c056866f05961d2415481788137115c0f282f080d701ac0f7405f86e2114c02f82ee80d71c64253405f889a0f0c35c405380060dc439083e303d21cf2027c5770aae15a42ba83130af9000e36b83710b3a176c25885ed01360264227848108fe10a40f582ef029a06a413483c507aa19341ee838f009e138402985d30dba136c28282a5051a1334019800302b5013e1b885db090212c423f859d013617b40f581a9089e0bbc1e2864d071e0e4c0a6842904d20f541ee80990bfa19d4027806b0dea040c02f828d054a14cc26a84c90a5a145c29b85470692093c1288427099e04840928215032d01a6034838e809f013c1b885db089e120423f82ef0c9a09bc1c7868f8a460aa429544478c861b9a195c3710e6e01ae1b8806a850f02a419580aa8363135429f4139812e025409c858f00620fdc0df81c701de112414541398b1e00c41fb816902aa06c420383ed063a00ac09881bf0156025434784d90272005c2938597050e111c1e4839b076d1a3e2c78169080e05540df862507da0e8401883f7026204d42cb83c9088e0a3412483be8867025c04a84d30c4a149434743f183c6150c062805885bb0fc412a843302d604d433c82dc8867104c33c825308661d52015c02b0eb1171e20185c6835b06b40b34117822e01623a1c5c504091ad602d87528673083c19c461988ea09cc18f41118222047c02c460d8c1a1272297c52f069114860aa803107da0c742a5813703760704312451b8232090a25dc473070212da244c03f02ed121e2dc823f023e1712232c2d1069616621e0c475059e0f02179c5210a590b3613582b70c320bcc17a8027059a0dcc268432b80c20422180c60d06020cac24586b50ae50c06244848705360cac306848b08b6119414e84bb0a3615cc2ba821f07f6086c2f586870cea0a0c048857906d60dbc18087450e8517ce35085eb0cea053c2f9432b86561762338c25b0e110cae2b4860d091611dc2b9867106560ffa338c48b0ae612ec306848508ee116c23183b504920ab412d857507ea0adc1428269065619c23adc3f50ad912ee26184ba8cbb0adc142828d005e03ba329c4c309450cae10f86548117033c04541e788aa079c1e5432588aa079c207432386460c92194c329065611ba218c431037a112a2f3c33d0cb915ee1fe83a50bcd0f0613983c089770d6c251449f86ae127a032c10100c90fb61f6865287f30f9c3ae438d87f21d6a04fc30d013d046e08d84ba862f0e3418b4369871a0da2161c38d05850e2e1c6838a87330e642bd4397872e15ea08fc11f0af50436086857a822304442bd434d869a15ea1a5c34b0af5047608e857a86070c0c2bd430b861615ea184c3090af50c5618a857a85830b042bd4383870615ea1bfc37f0af50e061c0857a86ab0d542bd435d86ba15ea1adc35b0af50d661ac857a822f045c2bd435f86be15ea188c3110af50d5e1ab857a898313042bd4119823215ea261c4c30af50c3e187857a8e8f0b3c3a346a388ea09cc1eb460787f61a8a133c09705e9074e10f826682ff087c0bf41cb83a6072c02c45ad8c0e05bc01584d2884b10a41ed43bb88060eea106c4010b5901c623c81db041a087c2d385eb02ba109403846bf8d7e04fc0a385bc8c130e9423741cd839a187c0cc80bf0c11027e139809e8b9b0c142e6474788ea09cc05045438b8a081a0c5c0970bd504be0f0818b025d12ee0eb84ba8197101c1db400d801a061c2a180ca8e770b3c23a846e8d1f09b4347457f86ea13e41c843c1860a0bda0d9c3c103650c9e193857e85930b242bf45b38b6615fa133c2670afd11b6236857e8c5318a42bf470d8e8e15fa05dc0bb0afd16c62d8857e835f06bc2bf46718ce215fa2f1c5e30afd18ee31d857e8b5b16b42bf465b8cb615fa28ec51d0afd146e28d857e8d3f1a7c2bf4321864215fa2fac5f50afd17e62fc857e82eb05d42bf46018c0215fa2e6c5cd0afd058e0b1857e82c305842bf415f82be15fa139c2730afd10ee21d857e8873) (q (ReplayFast.packedGroup 6 0x4a60c8812880130644004418983221b1a0c3c5410add06162a2856e8307187c2b7416d840215ba022c0450add052e0c2856e829306642b7404d832201320a1c1890add0126024856e827b061c2b7413b83a215ba09cc191029504de0c8818e8267067c2b7404b809615ba023c0470add04960ce856e824706842b740f1828615ba056c13d0add029e0a4856e812b07542b7402582aa0fac38b8001014e02540b68703034e0094219871b03de1af4056409582aa1c5c09b81330996148c04a85df03e20f2c04b826c812b04cc0aa8717026e132c0d580ad03de025431281c10b5902b60d585190a4611540ed83cb04da196425480e90451029e0aa803107da148418e854b026e1c6c0e081bb099e0cec26940a3830615ba04cc19b0add00e623a809f04e610040818039001d01ee217800080c313242a3842680ab11fc353404f80f6028c02a85428057076c000815507d6086c2ff8219043a02b401580a50132029c030804f01e21ca42c0404f814a00042148485097e12e41b585d1009d03c6015835b014f026405685e50c621602034c6170cf20b6c07884f109de0ee429e837d00d100ae015855680c3190c030806702dd00ae056815503b607bc04b85ff043a1a8410d800107d600ac1dc853f0886111405380d0815b05543508583015a160426085b4815b076c0aa81ef00020fac23e80ad024a02941ad833908321054210841f088a14ac299816b0d2a13b4281813b000a048c07683cb05d61162092c0ad03b617fc10e815503de1a8410d800107d604942af85910272159c19c841500560f1209cc0970b2a05541ac84190b2e1cbc09c831d0b1d04960aa81db03de17fc10e8219043610a40aa842b0aae10842b7802b024a0ce41e240ad83b617fc10e821902aa07bc350821b000210a42d380ad083e10842b78125000210ac0aa83eb0abe00ac0cac3370b6d049626084b907020e0c30f851b0aa6025c2b240ad83b617fc10c8001085202b404c40cb858e03c42798532815b047426084b9070602b430f8242813305543508582800302640ca80cb023a0004185812504320a042c1838109760e5c1cc848d091e0aac14d4281832a032c000830b0b9d02660ca80cb00020c2c26085cf0b0500d603980b680030fac0aa8035000205ba01ac0cb032a02940aa83eb00020f3404c844b050200d429a849880030654065811d000206e409282190486130c2c0414189861272000c15507d60f34000814104d615e20a0c12502aa0fac2d280e501320f340ca80a5019605040df84d90a4e06e408e821904da0bb439e8243032713042c141418132112c20f8281057e14d401a4099838e1cb2000c19507d6055405281250b4a039415783a108aa0e740b6816f0386071c3b081bf09a613c4280809901da000409d409987d605540b781bf024a169407281c709a605b409882af07420e6c1ce8099099e005c2dd857d0282054e2bb825d077905062bc86e30ae904961f586f281a30c6c1c940cb87d605540928193024a0bcc157845507d61bcc0aa85a501ca0f340ca80a50ade032c0988141029205ac3b084f101a203b4037800e81a3039417680d08197049417982af07420e6c1f586f302aa169407283cd073a065405280cb01320bb4068816b0d2a131a068c1a5038e11241c7839301a2190a065c3eb02d2054c0d281c709b2149c136827b0195054e369844b04da0af429384df00690496157844d032a0dc417982af073e0e6c1f586f302aa1694072819502d2160418085e5093a160c1c8833102a60494186844b060e101c3aa829d0da90dc6328862f06b715dc042c0850ac10bce1ce857c832b155c0aa83eb0e2e0abc2d283cd00560e8404b8095032a06fc26986250a4a0094136816d002e11241464195863a1a543654193832a064c0b54285850a0bcc13843578d4212b40a68424861f0d5c25142cd83b6116215ac4c30946130c1ad85d9093908b61878598828b100c0a285be82a70f9c21782b7057a0ad4198822d0e7a12c42558153089a113c23f86dd078e14ac16686c8845b0f9c21782b7057a0ad41b8837509d60e7c33586c507f1014e116805281b70dd411386b301c6036c075443d86ea18ac26c43df828215ba1d6c3ad001d0f560a2856e8793175c0b3433388421602166c3730e7106c61998714802b0adc29585b70a4609c42f7828b002a018420c85d504b1056619b81b10d11055e135870b0dde025c0ab815905990f1620f85b684af1d3c271408181021582092c3e702aa11ec39e812504ae02441b585c90af10f0e30a858a822f0b3c08b42f38a4a19f212cc2f304b10eee18185a886630dbc36c42d986620b6208bc3030d990436086811682ff120c0bf42a1827e0a821c8c57900061a2a1bdc0030af1074e24181d2831b124c0f0818c80bf147c02f86ac8693040431f434187c60d021a2c3df04da1494209841b0cfa1b14240867a868310bc32a84510dca07b432584b0862703f41138312865b104c341432b8202185204dc6bb013607ba194c30f08c900d601a867e86270254071837501d50bfe197864685eb0dac39342f183ba1a642a742ef895612b4113837a85970d1434642a787f61a4a152c3010c110a8e261849e8207100408142a18752171a13fc36f09021a4438780690afe190a137c3ab0e7d095e1f382fe842b0a4c1828278839f) (ReplayFast.packedGroup 6 0x4ec067819b05360bb40b24033878e15f417d83ef0026095414f82dd029e03f2009c557006602fc17d857d0c26004a019c2fb078e15f41f78013067e19e412a86970cc2000c08180db053e1342009c06b078e0bec009848304421a1c34e8283043e1954216836f0aae0f1c17d8003017e19342be83ef049e0a12009c55705e601ac2b4813b022615cc0c285c5007a011403682b3078e15f417d83ef043201540cf82530cf214ac26e80bf049e0a341d98013006502fe1e382fb000615f41a285690af206bc2ba406b817e0bec1e38221090601ac179800303b61a8434e8283043e17ac0a7842d06de03840ff81fd0302085c283850e817f0b041e3857d05f60fbc179855704aa094c33c80bf00060aac081c3ef01da04d434084ec81db053c0ee80ec817f01bc04185730916003400740a1817e060a00fc30904e611d4050846905aa040c00f800e85fb0d7c32942fb80d60ad42c042ab8afa104c2cf417f841e05fa054c2ab015106ee2b981bb00fd0bde261830e853b0c7c17e82f685230d9c17d420d8dda09a4236410388020c241398103041a0a4416a803b001d06be0d7801f05390b3634c863681fb0f0407e8662857f120c166425984e6087c14185eb057e0962123c52b0d3108fe19c835106b60e12101c22f031d035606a820283e708fc04a8247030501fe03f8087001d02de122821900ae00f40b981f3016d0f261178184878f15f420c83b0878319a41298679082616da120c05704810eae1a983ab06fa0f4a1d8c0ff0b010eb610c86b500ad0b1e163814d07b10bee176829a8557024404b82ab0af10a4e30b8578848f015c0858240847f08fc123811500ad0a3e117823c83e702440f94237822607d43458241046e0bea13cc29304f20a3a0f9c14d03e50e761b284a0858f0fbc12782b7058e0a12021c123024a011402485a300850066235801884630d5c11840eb832603ac1ce82da811b023406c439b87de15f21bbc33907350db609d82da83ab04ec0ea40cd819a0362075c19306420e1423080ea85e710742be42db8232090a160c06b0b010a1e1a9833b06fa0e0a05ac0b5072d02c618182f3050202c41cb4235832608bc0d34019846a006402c41f186a60cec1604195864200320a4c119032608bc12040bf817e05220c5c38504860dfc0c1400d83c2003207fc68b0c1903e60d682b70c2a092c1c7810506da0422049c5b70b3e024c37840eb86420e04102838503660d4a071c4150329034e11384f901c603ac0f8805506ee053c2cf40a9850e13e405440bd883e062c10f869b050601540ac405d8b4e0172057c543017e016202ec479068e105420f80f9066e0b6c341853301fe13dc05780bd00ba034a0cac6b703290e461b5839081731a840a78415083e02e208fc11f0d9d08de0eb8056846b0c8411b83ac80330c8411a8018875b02fc103426784ce155a0a9c5770b82054c1ef81d10b790e86303838f04e20dbc361439f8d0a138a1cec37f0b850e6e1798384835b00c416c403786a60df419d812d07b5006605182048017002c00c81ad006d0c8e0018344813f021c07a83c1013e11d429883ad06450e6618280390e8d0e4e30c80f487170bcc19c838684670bcc19c83ba84630d4c1c14137807a015e119823100b1014e14c8057026e014a07ac2ab01ea0f0217dc1f50226091a140c2cf06060ce4179828105f509e6186827881b3011406c425986d602442f1414981b20524101400d827a0034061820a804f09642db80270ccd0bf617e80f581ea0e2a1c8c42907010b061d5837d070e0f6c1798274807f00fc160804500d9033e0258122811f033c047404d819e013206cc0d90ac10d7e1af856086bb0d742b0434d869a1582085c10b0ac101160228560809301242b040d781ae1582041c0830ac1045608a85608227044c2b0436586ca158203ec07d0ac1012e025856086c70d8c2b0436786ce1582061c0c30ac102fe05f856081ab03542b040c1818215821c5c4a507150e2625e8582870f12cc2c14385896e160a1c1c4b50b050e0625c858286ff0e0c2c1437d8872160a1b8c3870b0508d611a8582846f08dc2c142338466160a118c2310b050d6e1c2858286b30e242c143578876160a117c22f0b050d4e238858286a3123c2c1433b891a160a19cc4730b050c86248858285030c142d541098502042216cc3f50c4503161ef80c4858f0b1c16c431d88f212b2071c22701c500360f0800c86370e9c0e8409f88ea027a04dc09701350436086856086170dfc2c140e181c213d2179c3810b05067e02d85c5033e158419f8696842b0854147412d825a1042176c3530ac10bae1a88560857f117c234848306ad07ee1aa85fa817307ec0fe818101720a5c28442098a92134c21b8208853b11d414e42af86b2158208cc1190ac1072e0fa8568830f083c2e540c984321c02062c645027a07843a88743012a0492023c1e3040a081c05180c9018a01640c381cb008e048a155c2cf0b99051609d8144853b040c04f800e850303bc2a8864284cb145c2994229894a13120a5c14b00b108761e4817a8403076c35983b0828b05142b741d5890e15ba0e8c2650add0036006856e8397072c2b741c1864215ba0ddc63b0add069e324856e834316e42b7419f8e5615ba0cec6290add066e3a6856e83330f842b741918e6615ba0c7c64f0add)))) (q (q (ReplayFast.packedGroup 6 0xcf423a82e902e21a840e9825904021a741ee85750352102c20f801480e315dc2c080710ae501ae2ab85750aa215a200dc01b024501662ab85750c1e15a2026c47502e204fc13980bb028d00de03581530d160c3c0a98087009a01ac345819702e201e413a849b069e00dc1b0404d80d61a2c1a9809f032e04ac0b8817f02f603ac11b827502be0f5c02683d1058606dc08d837d00ae016414d83710709021e095808700d6054c3458353013e065c03c8575056e05e42b481c30da610a424d82ff070d05e6345819702f608dc0af804d0586046c02b823f050e0a6a0a9c06b032e0a8c1bd812b060e054c0bc812b060e0b3c0e3c6cd0ae505e6035819705460dec09582cf010e05e204fc09f00d505e60b884750b65027e07f81970546027c095416182c205e20c5c1f1027e0eaa08fc11d032607d408f824082eb047409ec193064208bc0c54139856e107c20a83a0825704ac07f806a825701ac17b806b02ea04f40e38003032e05c4095873b0af104ae095801d027104f60ba813d02e206b412480be82eb01ac0ba800301aa05c40bd80eb032e003c2bc84750e76078c0e98572838f0ad40ec81310aae01e40ce85690aea000c18982a70cca068c0e386a483b30ad40b880bf018a0f740ce80790492000c08a832f06ca076406d85550ab60adc14f86970e69076619782e305c20d9408083c308ea18fa0d6c5690aae06b42ba41d187f61aa20a9c3930209004e1fb875a8017002c009403982a6004a013c039004d073e18d8012814f029c00941cb87aa004a0a2c145002507062e0801283770704009419d833a004a030c03900c1069e1ef8012833f08b4009419b8542004a0ccc2a50025065e180801283230ca40094181832e004a0bfc6bf002505f6338801282f70ffc00941798b62004a0bac327002505c61d2801282cb17d4009415f8592004a0a3c69f0025019601c8064827f0ff4009413d8bf2004a09bc51d002504d630080128267098400941178e96004a08ac1e50025043e0cc80128217064400941058e5e004a081c25f00250226044801281fb1c2400940f580721392078c039074503be32b801281db18f400940eb8bee004a070c60b0025035609f801281a3051c00940cf876a004a062c3b7002502fe1de801281730efc00940ab8752004a054c3a70025024e12d80128123097400940858806004a035c58100d6155c2108013012602a405c8311023a064c05f80850122021c2988573030e0cbc1cb807f06160f7c062409180260d4c1d2809103a203141ef810f08de07ec05540c580260e941de817904c600dc1e781f0817f004c1ff83d5027607d40be8137048902e600983a50172021400986310ae6074429840b980260d4c1d280850c6215cc190822f08de063c05f40b386a202ae19d829a8153004c05585f8812711e40498569053e021405980a903b2021c2988573041e087c05c40b3802602ae1ef807e8153004c04283a500fe05fc0628572813f004c1d280030af20b3c183808700f21b342b985310e761d440cc807e8127004c1ea813b03ea05d40af807e80d701ac2c0409186a20c2c1a582d1039d01ae049806b0152027c03c85750c0a15e40188281012202aa04fc0790aea00c431a85790842004c18182cf022e11d404f81fb0ae60d2c14d826f063614c2054c343065601e42ba406b814a05a40fb806b0152064c21081f281530abc23c829f015215d4018809f0c6a15e204fc303059e045c33b85730a62027a035c06b00f215d40188551056e1aac0588635016502fe16981d1001d02ce13880ef0a4a041429e80d0816305440df867e80d70fdc0d8829f00060c4c20f857900d615d420a8014815b15a42b9822f01d5028e0c982af016204640c980a5046a069c2bc85730432188204fc013074a0c0c173873a81271084009819d0ad101e62bd801280db125414d406b802603d4175872e80730ebc009c01300d500b609e80ad0249004e00982c1005a00e41e387230af900e61e382fb000615e4167830708ea00e436685730e1a01fa01cc2fb078e027c12c8572805b0bcc00982fb078e15f40e58569000604ec2bc8307005a0d1432f834104f6053410c840502f602cc0c2402d860e0b3c17983c700721b340dd4013802615dc2ab802d05f60f1c2be806d02020cd436083f306260a7c2cd841300b716dc0b88092805b155c17d806d078e0b04189802d00b610bc195869d065e05942b9405b8afa0f1c19182fa805b0f1c17d80030af215a40368101066a0e641cd85750b3601b417d832b065e0f1c001857d0826128402d8477005a1a0a03bc029051101b6009857700ee0f1c2be806d05f60b04179807904421a1c20d84130e2a1be42db40798ae6122c006808080ef0b041b283c70afa0bec24b80130552104c0b2852f095e0f1c10f857280eb10d418e4073821604540c185c500b2028c06a813280db01ac042855680d7004c2bb405b85f60adc2be828b05b209c412686c2806713bc07684ce8027004c1e382fb00660cfc08086970a52166c2bf82fb078e15f433c832c8067016c1e3857d05f600cc2b480030d3a1a842bc8429085e0b1a02dc2f3058200cc00983c70afa0bec1f785690ae6000c189848b0af20034129806b026203c4336800f0a620d142ba807900ea01cc03b85430bc6086402d836b0e8101ae17980330ad2) (q (ReplayFast.packedGroup 6 0x119a011c56900460082016c581004200140118003068615a4012833900560004190822f08520e241b58712804710840a24021805a00842ae85930c360012010c02d0042001401680230aee0d0c1494023810a001401685570006024408087050af20acc04b8023042900b62c0800505d200b42ab80650aed00b6002802d060a0b3c019833906860d242ab4033800601ec2b4402d860a0b3c002802d010a02440e580b8805b0d0c2ab871f02020ce431f4029865e0232002c581084200140148169004a00340154029884205142b4402580f6000a00cc673000500162c080050032006e001816903ee00ac03d81488033001421080030ad20464014813b03961c0410c821f0ae604cc070802d008e003a002c333000a05140158003028a15a403d800c800b001400d80190b021b6c328847d0ae50066002801b005616040e58085017209242f04005800a006c00c80030aae00942b440198032160406880d50012003c29880c100660a6c094846302f900ce0018493040e0864380822e80330024042804d010a045c14d40098012006406a80d1001d006600180c300120a64042801900a6003c2e1803b02ee059c0c4822a8033030c24a8299010a02ac09781e1015e075c2448189041500162c08003003600cc0fb856907d605540008073000a04c40b5807b03720a3a002c2d7034200d4002836905620ab409180bf0452025400c403583f20c642f382130596102c13240338276072c0178003010a0314231846b003e030c019401b803615da019c20b0a86168c244402f83960214026401b80360204010810506c60bac06b829b08ba00ae0018569005615ca010c37b0006155c2b4857900560554000809701361bc438d83730356119a00fc0a90535006e0cd8080802b0884343839e800b0684010823d0b8a01140b680d88007000c15a8004802700d4047400789861c92002c00500061604003819306a600dc2bb85a70ae60c8411784210462044409e4007800a00dc2bb8581068e001c2b480130aea198420a841f00ba185c1a3833705be14b41288032802704fc01b8577068e05c416f8249019d001e0028581006e15dc1a3871d006e15dc00d814500ba155a002c0050026001c2c0400d832a020c03e800e800f1084001811903260d4c09e81f303ee001c05a811903260dfc066818300ae0b6a003c171069a0d74059829b06fa04b40c54005801a004c00185810aea15a400f80a5084200dc2bb841f000a087c2f586a100aa088c065814f057e03c419b8296800b11e400282c5007e084c28985150a2200bc00a800708b2105407a403f88f2107c20a815d0a560a5c2998015005e135c07886ae805f07740a7838d0d3207aa00ac2510b7500161fd8479005e084c289850f0a4a13a4138803f0066001435780f5052a0052017c3fb08f2107c14f841502ba14b429585330a4a14ec13882ef007e110c145802f0d320b3426c80e703da077c069400783ba077c003403f84a201da00fc0130b0200342ba8003084215a42ab80370aee00c431a80bd006218cc00f82130a261444292827103a2181c12882bb05e2133a00fc479083e10540ae852d09aa149429f827105de110c303400d8666007c0064021812a1714050401f827e05c40a380cf034e01f4010400d8006004c09f80370aee155c01f801f001a15e201fc1710aae15cc10f820d03a611d42bc401380260ccc00d4015885a0bba009c003002600540868581084200a60c9813b06da00fc02b40138006004c2b9803702f600a40388144805300dc2bb8557003e09642bc401f812e19641068379018d004e04385810006046400981330a6207d418a8041035e056c01a804f001e0354070401388f205c40b280fd0492007c2ee400d82e204fc09b865b026a00340b1843e8007000c07f8013000600a2026c093017100a62c084210b0200dc2bb833d052600dc2bb8569067a0d4c174804d0aea0fec30a82b7082a0e3c1b580df00b2029401486310d2e15cc190822f071210a436981bf081900a601482710a4e149427e820900a2041a014c6030c5600a4084810702a206fc27d86d30d7a06ac0f540598aea15a401b8577035a0164035855704fa02c407c404d85d200dc2bb833d0ad204dc09a814d009a016c31885730642080a02dc1950ae6076c10d820100d207ba026c065032a15cc10d869b083e038a00ac35306ae0582009c3330339000e00a804d06f6029405d808700ea004c00185750ad219e415b829f00b6070c03c405b853e11d40018171022a0cbc06d865d0492094405f810f014e003c03782d50be6027a026c37b002a00dc05d808708ea013418b8013032e155c2ba805900d615a40d68679062609a414f82510496128418f805b06ce102414d40bb82f605940b880ed001e0dec0b8847505aa074c04fc19903c615ca043c0370aed01e6225842d084614b4299852b0a4a09c4315843d01ba138a03ac1af00990056199837b002a021c17480790b0207e40528479003600dc2bb8569067a15fc03a8679082a0a7c34b83c480eb00dc2bb827f00e900562b9801506de0a0a043c2e900f2160400d80370aee155c2ba8569067a04e200dc037039604ec00d81ba80f306740264075806e15dc2c085750ad21bdc23c83fb0426144c28885170a4a09c431581210d321bfc03a8532802b15cc2c080370aee) (ReplayFast.packedGroup 5 0xe341f686ab02de005c27382568017002419c81cb0276002c0018123024a011402581b300ae02cc1c1400b8012000c09d81cb067200140218123024a08e4022804b036602cc1c4835b06b2052c14d400980260024001842f06620f8c0028575056e112c0058557002a000c21783e3000a15d415b844b022a0cbc375839506ea03dc0338003006601ec0c2850b0432068c0e6400b800a15d415b8197092e1874250832f06ce0bb4375800b05360dd416f8409049616dc0de80608027000c00283e30026108400a858c80270024001842f06620f8c00285810aea11e419e841f063a105415b857f0a56112c2ea850d034a1d5403381c880170ae435840098012002c00285770aea0dec019801300060fa400ac003085e0cc415b844b0862108c20b81c5048e1b7a009c003059e0c1c0028277022a072c14e82e501dd002e004800b032e00142ba85570c5a0caa005c009032e0e742bb40098066000c0b480050b0215d423c83e9085e0adc32a81b10032107c114844b044e08942b98415084206e428580630a3e0b640138556800b001400482b4800f001c00c857280130024005800501fe004c0168003085e0cc41f1827b06f615dc174830d067e0d0434b80db044a134c292826d0e62108c2db40138066000c0fa8041010a044c00281b5043a075c0dc802d085e0f8c0cb833108960acc15e84a1093a04cc13c832f0476092400a82df032e161c148818d07e2003a005c009000a05fc005868b0e4a00aa005c00902fe00ca004c005032e050400280ff06f60ba40058003085e00142ab85770066019434e85730026002408a832f06ce0a6c308808880270214002810b022a00bc176801e801700cc002837b0206168408240058b0200740098035000600840c9811d000a10842b4802b000205d411784290a72090c1c080f3030500160018021023a0c54002808503ea002a01ac2d7084200e2009c0350039002e020800b002500d6210802d828a00ca011c00308f2195433d80e9083e105437e8158803b0084011801d000a15dc012c3470326061c2b986fd045e0c841bb8578804700740028023003a0084174800308f21c0420a841f0cf603a40ac8576804715e437e8576803b00840c88005004600741978355053602cc0c384210ae6073c11785310286081200ec021012200140cf846905a6022c00e80be804700940108191000a00b41aa8022805b067c23482d3011606042b440238536040c2b440218b0200140168021004600d42bc86270aed00d60b48631068602440e0803504220dec0158321045e063c03f40358006055400083eb0c8217a42ff81ef017e06ac07281310e06))) (q (ReplayFast.packedGroup 4 0x2e00180050012001c0c982770aea155c00680250aee08cc2bc826b012e1bb4133800b07c900360018557000a15d400480070326046400d8569015a10840ed836d0146015c1d68577002200a42a6400b84320e42003c00300f6000c0048005000e003421783e300160054007856c802b000c1f1842f000a0054261805f001e000c3398584802b000c217858d001f09ac1f2800f0dc9002e004800d0842047415a800a801f07a41e6400b800615a40058580801b001c001842f000a15d42ab809707c9002e0648184800f002400580070665002e0018009001615e42b482b50b0211e4006811d0caa08640c2400d8006002415a858108f2001413b86550cf6008c10c836b0aee0c0c16783bb05f2049c22d85af040e071a005c2fd0b02108417e858108f2000c2b4813b0396195410c821f0ae60494091800d0286012c0364009801203fc005400d831e04ec0e58123008e0124007400b8006002400285810aea0adc00580a5002a00ac2b481f908421ba40aa838d001a0d0c1ca80fb0772119c27885ff0e36077c192809c802b00142ba82b70842004c1a18187072a15cc07b83c88027000c09d81cb03ea044c0c28057007a01140b985a30131002e00180050aea0adc1f180090aae1c140ab85790842002c0158569035a07e4374803102aa) (q (ReplayFast.packedGroup 2 0x65c0aa800108520e2c006400b8012001c08f800a801f002400580070006064c0028575001e15a40158155000208bc190842906ee00360068578801f10840fa8193002604ec0e581d50ae6076c0fa811d032602dc2d383110aed003600183e904d613fc0f381eb081e086422982f50701002e00580070761) (ReplayFast.packedGroup 0 0x9000e064c002800f0016000c2ba85810ad2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425602 : (runProg 5 (evenMask 217) (s2425602,get4 s2425602 0) p2425602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h3 h26 h27 h28 h32 h33 h44 h54 h56 h58 h60 h64 h74 h90 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u96 := (R (R (R Z4019 u26 26) u32 32) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2425602 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1487,Z2683,(R u1 Z5 1)⟩,⟨(R u74 Z473 74),Z1825,(R u57 Z3117 57),(R u74 Z473 74)⟩,⟨Z771,Z2222,Z3491,Z771⟩,⟨(R Z1046 u5 5),Z2414,(R (R Z4032 u26 26) u90 90),(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z71 65),Z1568,(R u56 (R u54 Z2768 54) 56),(R u65 Z71 65)⟩,⟨(R (R Z540 u67 67) u91 91),(R u37 Z1907 37),(R (R (R Z3209 u94 94) u118 118) u122 122),(R (R Z540 u67 67) u91 91)⟩,⟨(R u1 Z814 1),(R u101 Z2307 101),Z3635,(R u1 Z814 1)⟩,⟨(R (R Z1128 u94 94) u118 118),(R u57 Z2503 57),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨Z187,(R u96 (R Z1655 u94 94) 96),(R u56 (R u54 Z2860 54) 56),Z187⟩,⟨Z631,Z2055,(R u96 Z3300 96),Z631⟩,⟨Z897,Z2344,Z3756,Z897⟩,⟨Z1194,Z2594,Z1194,Z1194⟩⟩,⟨⟨(R u7 Z339 7),Z1754,(R u121 Z2938 121),(R u7 Z339 7)⟩,⟨(R u7 Z716 7),Z2148,Z3382,(R u7 Z716 7)⟩,⟨Z950,Z2372,(R (R Z3962 u26 26) u90 90),Z950⟩,⟨(R u121 Z1279 121),Z2651,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1497 u94 94),Z2700,(R u65 Z21 65)⟩,⟨(R u74 Z484 74),(R (R Z1842 u44 44) u164 164),(R u121 Z3137 121),(R u74 Z484 74)⟩,⟨(R Z782 u32 32),Z2254,Z3524,(R Z782 u32 32)⟩,⟨Z1058,Z2427,Z4059,Z1058⟩⟩,⟨⟨Z157,(R Z1577 u32 32),Z2806,Z157⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R u54 (R u37 Z1913 37) 54),Z3231,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),(R u101 Z2320 101),Z3661,(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),(R u121 Z2523 121),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z290,Z1712,(R u56 (R u54 Z2875 54) 56),Z290⟩,⟨Z644,(R u57 Z2074 57),Z3318,Z644⟩,⟨Z909,Z2354,Z3821,Z909⟩,⟨(R Z1203 u32 32),(R (R Z2616 u59 59) u179 179),(R Z1203 u32 32),(R Z1203 u32 32)⟩⟩,⟨⟨(R u7 Z343 7),Z1765,(R u121 Z2942 121),(R u7 Z343 7)⟩,⟨(R u7 Z725 7),Z2170,Z3388,(R u7 Z725 7)⟩,⟨Z970,Z2376,(R (R Z3981 u26 26) u90 90),Z970⟩,⟨(R u27 Z1358 27),(R u60 Z2655 60),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨Z35,Z1520,(R Z2748 u118 118),Z35⟩,⟨Z493,Z1868,(R u121 Z3144 121),Z493⟩,⟨(R u96 Z794 96),Z2262,Z3599,(R u96 Z794 96)⟩,⟨Z1076,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4139,Z1076⟩⟩,⟨⟨Z161,(R u96 Z1588 96),(R u56 Z2813 56),Z161⟩,⟨(R u74 Z573 74),(R u101 Z1940 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u74 Z573 74)⟩,⟨Z864,Z2330,Z3668,Z864⟩,⟨(R u71 Z1169 71),(R u54 Z2560 54),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1727,(R u57 Z2925 57),(R u7 Z305 7)⟩,⟨Z668,(R u121 Z2096 121),Z3322,Z668⟩,⟨(R u27 Z922 27),Z2362,Z3868,(R u27 Z922 27)⟩,⟨(R u96 Z1219 96),Z2641,(R u96 Z1219 96),(R u96 Z1219 96)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u121 Z3036 121),(R u1 Z398 1)⟩,⟨(R u71 Z745 71),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427,(R u71 Z745 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2388,Z4001,(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u56 Z2660 56),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1553,(R u56 (R u54 Z2764 54) 56),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z509 27),(R u101 Z1901 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u27 Z509 27)⟩,⟨(R u96 Z800 96),Z2276,Z3608,(R u96 Z800 96)⟩,⟨Z1105,Z2486,Z1105,Z1105⟩⟩,⟨⟨Z182,(R u96 Z1639 96),Z2843,Z182⟩,⟨Z609,Z2029,Z3261,Z609⟩,⟨Z880,Z2339,Z3750,Z880⟩,⟨Z1182,(R Z2590 u118 118),Z1182,Z1182⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1737 u33 33),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z702 u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3328,(R Z702 u94 94)⟩,⟨(R u27 Z935 27),Z2368,Z3944,(R u27 Z935 27)⟩,⟨Z1235,Z2645,Z1235,Z1235⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3106 57),(R u74 (R u65 Z422 65) 74)⟩,⟨Z759,Z2218,Z3469,Z759⟩,⟨Z1020,Z2401,(R (R Z4026 u26 26) u90 90),Z1020⟩,⟨Z1447,(R u56 Z2666 56),Z1447,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1494 u94 94),Z2689,(R u1 Z6 1)⟩,⟨(R u74 Z477 74),Z1831,(R u57 Z3118 57),(R u74 Z477 74)⟩,⟨Z773,Z2250,Z3496,Z773⟩,⟨Z1051,Z2418,(R (R Z4033 u26 26) u90 90),Z1051⟩⟩,⟨⟨Z141,Z1569,(R u56 (R u54 Z2769 54) 56),Z141⟩,⟨(R (R Z545 u67 67) u91 91),(R u54 (R u37 Z1908 37) 54),(R (R (R Z3210 u94 94) u118 118) u122 122),(R (R Z545 u67 67) u91 91)⟩,⟨(R u1 Z821 1),(R u101 Z2313 101),Z3644,(R u1 Z821 1)⟩,⟨(R u7 Z1135 7),(R Z2511 u33 33),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R Z189 u67 67),(R u96 (R Z1656 u94 94) 96),(R u56 (R u54 Z2862 54) 56),(R Z189 u67 67)⟩,⟨Z635,(R (R Z2058 u103 103) u120 120),(R u96 Z3306 96),Z635⟩,⟨Z902,Z2345,Z3769,Z902⟩,⟨(R u56 Z1195 56),Z2606,(R u56 Z1195 56),(R u56 Z1195 56)⟩⟩,⟨⟨(R u7 Z340 7),Z1755,(R u121 Z2939 121),(R u7 Z340 7)⟩,⟨(R u7 Z720 7),Z2154,Z3384,(R u7 Z720 7)⟩,⟨Z956,Z2373,Z3964,Z956⟩,⟨(R u121 Z1280 121),(R u60 (R u56 Z2652 56) 60),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1498 u94 94),(R u54 (R u37 Z2703 37) 54),(R u65 Z22 65)⟩,⟨(R (R u74 Z487 74) u90 90),(R (R Z1843 u44 44) u164 164),(R u121 Z3138 121),(R (R u74 Z487 74) u90 90)⟩,⟨(R u96 Z787 96),Z2256,Z3545,(R u96 Z787 96)⟩,⟨Z1060,(R Z2432 u103 103),Z4106,Z1060⟩⟩,⟨⟨Z158,(R u96 Z1581 96),(R u56 Z2807 56),Z158⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,⟨(R u65 Z845 65),(R u101 Z2322 101),Z3663,(R u65 Z845 65)⟩,⟨(R u7 Z1149 7),(R u121 Z2525 121),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨Z293,Z1723,(R (R (R u56 Z2884 56) u64 64) u184 184),Z293⟩,⟨(R Z647 u69 69),(R u57 Z2076 57),Z3319,(R Z647 u69 69)⟩,⟨(R Z911 u90 90),Z2356,Z3823,(R Z911 u90 90)⟩,⟨Z1209,(R (R Z2618 u59 59) u179 179),Z1209,Z1209⟩⟩,⟨⟨(R u7 Z344 7),Z1773,(R u121 Z2943 121),(R u7 Z344 7)⟩,⟨(R Z728 u143 143),Z2185,Z3390,(R Z728 u143 143)⟩,⟨(R (R Z992 u28 28) u148 148),Z2382,Z3983,(R (R Z992 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u60 Z2656 60),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1521 u26 26) u32 32),(R u56 (R u54 Z2754 54) 56),(R u1 Z38 1)⟩,⟨(R u27 Z496 27),Z1870,(R u121 Z3149 121),(R u27 Z496 27)⟩,⟨(R u96 Z796 96),Z2264,Z3601,(R u96 Z796 96)⟩,⟨(R u54 Z1091 54),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4145,(R u54 Z1091 54)⟩⟩,⟨⟨(R Z162 u3 3),(R u96 Z1589 96),(R u56 Z2815 56),(R Z162 u3 3)⟩,⟨(R u74 Z583 74),Z2011,Z3258,(R u74 Z583 74)⟩,⟨Z865,Z2332,Z3670,Z865⟩,⟨(R u71 Z1171 71),(R (R Z2565 u58 58) u178 178),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1729,(R u57 Z2926 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z674 u10 10) u142 142),(R u121 Z2100 121),Z3323,(R (R Z674 u10 10) u142 142)⟩,⟨Z924,Z2365,Z3939,Z924⟩,⟨Z1220,Z2642,Z1220,Z1220⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1799,(R u121 Z3037 121),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u71 Z746 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3430,(R u71 Z746 71)⟩,⟨Z1017,Z2389,(R (R Z4018 u26 26) u90 90),Z1017⟩,⟨(R (R (R u27 Z1367 27) u59 59) u155 155),(R u60 Z2662 60),(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R (R u27 Z1367 27) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u27 Z1564 27),(R u56 (R u54 Z2765 54) 56),(R u65 Z68 65)⟩,⟨(R u27 Z512 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3205 u118 118) u122 122),(R u27 Z512 27)⟩,⟨(R u96 Z801 96),(R u37 Z2278 37),Z3610,(R u96 Z801 96)⟩,⟨(R Z1123 u94 94),Z2488,(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩,⟨⟨Z183,(R u96 Z1641 96),Z2850,Z183⟩,⟨(R Z621 u5 5),(R u56 Z2030 56),Z3262,(R Z621 u5 5)⟩,⟨(R Z889 u26 26),Z2340,Z3752,(R Z889 u26 26)⟩,⟨Z1183,(R Z2591 u122 122),Z1183,Z1183⟩⟩,⟨⟨Z334,Z1750,(R u121 Z2935 121),Z334⟩,⟨(R u7 Z710 7),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3351,(R u7 Z710 7)⟩,⟨(R Z940 u3 3),Z2369,Z3948,(R Z940 u3 3)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2646,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z1818,(R u57 Z3111 57),(R u65 Z424 65)⟩,⟨Z762,Z2219,Z3470,Z762⟩,⟨Z1021,(R Z2404 u39 39),(R (R Z4027 u26 26) u90 90),Z1021⟩,⟨(R Z1469 u157 157),(R u60 Z2667 60),(R Z1469 u157 157),(R Z1469 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1495 u94 94),(R (R Z2694 u120 120) u124 124),(R u1 Z15 1)⟩,⟨(R u74 Z479 74),(R (R Z1839 u44 44) u164 164),(R u121 Z3132 121),(R u74 Z479 74)⟩,⟨Z776,Z2251,Z3505,Z776⟩,⟨Z1053,Z2420,Z4053,Z1053⟩⟩,⟨⟨Z155,(R u27 Z1571 27),(R u54 Z2773 54),Z155⟩,⟨Z546,(R u37 Z1910 37),Z3211,Z546⟩,⟨(R u1 Z823 1),(R u101 Z2316 101),Z3645,(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),(R u121 Z2516 121),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z287,(R u96 Z1657 96),(R u56 (R u54 Z2863 54) 56),Z287⟩,⟨Z637,(R u57 Z2067 57),(R (R Z3311 u120 120) u124 124),Z637⟩,⟨Z903,Z2346,Z3773,Z903⟩,⟨(R u56 Z1198 56),Z2613,(R u56 Z1198 56),(R u56 Z1198 56)⟩⟩,⟨⟨(R u7 Z341 7),Z1758,(R u121 Z2940 121),(R u7 Z341 7)⟩,⟨(R u7 Z722 7),(R u74 Z2161 74),Z3385,(R u7 Z722 7)⟩,⟨(R (R Z964 u67 67) u91 91),Z2374,Z3972,(R (R Z964 u67 67) u91 91)⟩,⟨(R u27 Z1353 27),(R u56 Z2653 56),(R u27 Z1353 27),(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1509,(R u54 (R u37 Z2710 37) 54),(R u65 Z31 65)⟩,⟨(R (R u74 Z490 74) u90 90),(R (R Z1844 u44 44) u164 164),(R u121 Z3142 121),(R (R u74 Z490 74) u90 90)⟩,⟨Z788,Z2258,Z3546,Z788⟩,⟨Z1067,Z2435,Z4112,Z1067⟩⟩,⟨⟨Z159,(R u96 Z1582 96),(R u56 Z2808 56),Z159⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1936 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z849 65),Z2325,Z3665,(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),(R u121 Z2529 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R Z298 u69 69),Z1724,(R u57 Z2923 57),(R Z298 u69 69)⟩,⟨(R Z651 u69 69),(R u57 Z2080 57),Z3320,(R Z651 u69 69)⟩,⟨Z917,Z2359,Z3854,Z917⟩,⟨(R u96 Z1210 96),(R (R Z2619 u59 59) u179 179),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨Z386,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z2944 121),Z386⟩,⟨(R u71 Z736 71),Z2188,Z3424,(R u71 Z736 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2383,Z3987,(R (R Z994 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2657,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1523 u26 26) u32 32),(R u56 (R u54 Z2755 54) 56),(R u1 Z39 1)⟩,⟨(R u27 Z499 27),(R u37 Z1885 37),(R u121 Z3150 121),(R u27 Z499 27)⟩,⟨(R u96 Z798 96),Z2267,Z3602,(R u96 Z798 96)⟩,⟨(R u54 Z1094 54),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4146,(R u54 Z1094 54)⟩⟩,⟨⟨(R Z163 u3 3),Z1594,Z2821,(R Z163 u3 3)⟩,⟨(R u74 Z588 74),(R u56 Z2025 56),Z3259,(R u74 Z588 74)⟩,⟨Z868,Z2333,Z3696,Z868⟩,⟨(R u71 Z1172 71),(R (R Z2588 u118 118) u122 122),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z320 71),Z1732,(R u57 Z2927 57),(R u71 Z320 71)⟩,⟨Z680,(R u121 Z2106 121),Z3324,Z680⟩,⟨(R u27 Z926 27),Z2366,Z3940,(R u27 Z926 27)⟩,⟨(R u96 Z1222 96),Z2643,(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z3039 121),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u71 Z749 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3443,(R u71 Z749 71)⟩,⟨Z1018,Z2392,(R (R Z4022 u26 26) u90 90),Z1018⟩,⟨(R u96 Z1437 96),(R u60 (R u56 Z2664 56) 60),(R u96 Z1437 96),(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R u27 Z1565 27),(R u56 (R u54 Z2766 54) 56),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z515 u3 3),Z1905,(R (R (R Z3206 u94 94) u118 118) u122 122),(R Z515 u3 3)⟩,⟨(R u96 Z803 96),(R u37 Z2294 37),Z3613,(R u96 Z803 96)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u57 Z2490 57),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩⟩,⟨⟨Z184,(R u96 (R Z1653 u94 94) 96),(R (R Z2855 u103 103) u120 120),Z184⟩,⟨(R Z625 u5 5),(R u56 Z2031 56),Z3263,(R Z625 u5 5)⟩,⟨Z891,Z2341,Z3753,Z891⟩,⟨(R u56 Z1186 56),(R (R Z2592 u118 118) u122 122),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R u7 Z335 7),Z1752,(R u121 Z2936 121),(R u7 Z335 7)⟩,⟨(R u7 Z713 7),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3352,(R u7 Z713 7)⟩,⟨Z944,Z2370,Z3958,Z944⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2647,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R u74 Z467 74),Z1822,(R u57 Z3112 57),(R u74 Z467 74)⟩,⟨Z765,Z2220,Z3475,Z765⟩,⟨Z1022,(R Z2408 u39 39),(R (R Z4028 u26 26) u90 90),Z1022⟩,⟨(R Z1470 u157 157),Z2676,(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1496 u94 94),(R (R Z2698 u120 120) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u74 Z481 74),(R (R Z1840 u44 44) u164 164),(R u121 Z3136 121),(R u74 Z481 74)⟩,⟨(R Z779 u32 32),Z2253,Z3517,(R Z779 u32 32)⟩,⟨Z1054,Z2424,Z4056,Z1054⟩⟩,⟨⟨Z156,(R u27 Z1572 27),(R u54 Z2778 54),Z156⟩,⟨Z551,(R u54 (R u37 Z1911 37) 54),Z3226,Z551⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),Z3651,(R u65 Z840 65)⟩,⟨(R u7 Z1139 7),(R u121 Z2519 121),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨Z289,(R u96 (R Z1658 u94 94) 96),(R u56 Z2869 56),Z289⟩,⟨Z641,(R u57 Z2070 57),Z3317,Z641⟩,⟨Z906,Z2348,Z3810,Z906⟩,⟨(R u56 Z1201 56),(R (R Z2615 u59 59) u179 179),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z1760 u97 97),(R u121 Z2941 121),(R u7 Z342 7)⟩,⟨(R u7 Z723 7),(R Z2164 u122 122),Z3386,(R u7 Z723 7)⟩,⟨(R (R Z969 u67 67) u91 91),Z2375,Z3979,(R (R Z969 u67 67) u91 91)⟩,⟨(R u27 Z1355 27),(R u56 Z2654 56),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1510,(R u101 Z2742 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R u74 Z491 74) u90 90),Z1867,(R u121 Z3143 121),(R (R u74 Z491 74) u90 90)⟩,⟨(R u96 Z790 96),Z2260,Z3598,(R u96 Z790 96)⟩,⟨(R Z1072 u69 69),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4113,(R Z1072 u69 69)⟩⟩,⟨⟨Z160,(R u96 Z1583 96),(R u56 Z2811 56),Z160⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R u101 Z1938 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,⟨Z859,Z2329,Z3666,Z859⟩,⟨(R u71 Z1167 71),Z2541,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z304 7),Z1726,(R u57 Z2924 57),(R u7 Z304 7)⟩,⟨Z652,(R u121 Z2093 121),Z3321,Z652⟩,⟨(R u27 Z919 27),Z2361,Z3866,(R u27 Z919 27)⟩,⟨(R u96 Z1213 96),Z2630,(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨Z387,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R u121 Z2945 121) u122 122),Z387⟩,⟨(R u71 Z742 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3425,(R u71 Z742 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2385,(R (R Z3999 u26 26) u90 90),(R (R Z995 u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u60 (R u56 Z2658 56) 60),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1526 u26 26) u32 32),(R u56 (R u54 Z2757 54) 56),(R u1 Z45 1)⟩,⟨(R u27 Z503 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3158,(R u27 Z503 27)⟩,⟨Z799,(R Z2275 u124 124),Z3604,Z799⟩,⟨(R Z1097 u150 150),Z2484,Z4157,(R Z1097 u150 150)⟩⟩,⟨⟨Z181,Z1595,(R Z2832 u39 39),Z181⟩,⟨Z597,(R u56 Z2028 56),Z3260,Z597⟩,⟨Z876,Z2335,Z3746,Z876⟩,⟨(R u71 Z1174 71),(R (R Z2589 u118 118) u122 122),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1735 u33 33),(R u57 Z2928 57),(R u71 Z330 71)⟩,⟨(R u74 Z685 74),Z2117,Z3327,(R u74 Z685 74)⟩,⟨(R u27 Z932 27),Z2367,(R (R Z3942 u26 26) u90 90),(R u27 Z932 27)⟩,⟨(R u96 Z1225 96),Z2644,(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3105,(R u74 (R u65 Z421 65) 74)⟩,⟨Z758,Z2217,Z3449,Z758⟩,⟨Z1019,Z2398,(R (R Z4025 u26 26) u90 90),Z1019⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),(R u60 (R u56 Z2665 56) 60),(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R u27 Z1566 27),(R u56 (R u54 Z2767 54) 56),(R u74 (R u65 Z70 65) 74)⟩,⟨Z523,(R u37 Z1906 37),(R (R Z3207 u94 94) u122 122),Z523⟩,⟨(R u96 Z804 96),(R u101 Z2304 101),Z3632,(R u96 Z804 96)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u57 Z2499 57),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨Z186,(R u96 (R Z1654 u94 94) 96),(R (R Z2856 u103 103) u120 120),Z186⟩,⟨Z628,(R Z2033 u39 39),(R u96 Z3294 96),Z628⟩,⟨Z894,Z2342,Z3754,Z894⟩,⟨(R u56 Z1189 56),(R (R Z2593 u118 118) u122 122),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R u7 Z336 7),Z1753,(R u121 Z2937 121),(R u7 Z336 7)⟩,⟨(R u7 Z714 7),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3359,(R u7 Z714 7)⟩,⟨Z947,Z2371,Z3959,Z947⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u56 Z2648 56),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u74 Z470 74),Z1824,(R u57 Z3116 57),(R u74 Z470 74)⟩,⟨Z769,Z2221,Z3488,Z769⟩,⟨Z1023,Z2411,(R (R Z4029 u26 26) u90 90),Z1023⟩,⟨(R Z1473 u157 157),Z2677,(R Z1473 u157 157),(R Z1473 u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2425602 ok2425602)
