import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2480750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640199) (lf 155653) (lf 155653)) (lf 3154452519) (lf 1053962173398220994) (lf 57731273498665)) (node (node (lf 139271) (lf 1695924) (lf 139271) (lf 139271)) (lf 7449468971) (lf 414379549934632980) (lf 16040960233)) (node (lf 963857191810515078) (lf 4161241114) (lf 6241869851) (lf 3162371)) (node (lf 10625756967207516225552) (lf 112713432342661) (lf 436899747296051232) (lf 3162443))) (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 14832738445) (lf 128108474212521)) (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 35737416622125) (lf 423386749323493398) (lf 1153051262549885104)) (node (lf 972878685320454294) (lf 69823350956079) (lf 53332555767885) (lf 3326221)) (node (lf 123708011454609) (lf 127008023060679) (lf 7181475939) (lf 3277149))) (node (node (node (lf 1122439) (lf 15302099044) (lf 1122439) (lf 1122439)) (lf 3154485291) (lf 53331750363153) (lf 1941613)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 53332287348761) (lf 16577781975)) (node (lf 120957017759884) (lf 35738356162593) (lf 1826911) (lf 3244315)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 59930162274341) (lf 3260783))) (node (node (node (lf 110511187370117) (lf 12081004588) (lf 110511187370117) (lf 110511187370117)) (lf 59927477755949) (lf 6107619411) (lf 1957999)) (node (node (lf 1243006692703223812) (lf 125358553464916) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 4228177943) (lf 119311441764505) (lf 69826371108926)) (node (lf 12819095707) (lf 1153027619828400288) (lf 123710025162911) (lf 3309867)) (node (lf 95119098552453) (lf 8560262142083443753096) (lf 56631493189671) (lf 1474695)))) (node (node (node (node (lf 1106053) (lf 17046683655) (lf 1106053) (lf 1106053)) (lf 6912598055) (lf 7315529805) (lf 7047258185)) (node (node (lf 253959) (lf 15302295652) (lf 253959) (lf 253959)) (lf 11879702699) (lf 121510599237829) (lf 16040927409)) (node (lf 18143619768329) (lf 4362575917) (lf 423388948615282714) (lf 3227907)) (node (lf 106113677910169) (lf 125908377247941) (lf 123710025113761) (lf 3293515))) (node (node (node (lf 4630814725) (lf 139648178307096) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 663631) (lf 7449976939)) (node (node (lf 2214731785) (lf 14228676692) (lf 2214731785) (lf 2214731785)) (lf 35737416605713) (lf 8191327264458147414166) (lf 2023651)) (node (lf 1269787) (lf 1040447) (lf 12839366271999406669900) (lf 3260687)) (node (lf 1335331) (lf 1646665) (lf 7181459491) (lf 3293535))) (node (node (node (lf 1122313) (lf 12080971816) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 14027432137) (lf 7315693645)) (node (node (lf 1204243) (lf 14362001487) (lf 1204243) (lf 1204243)) (lf 12953460905) (lf 53332287332425) (lf 7315628093)) (node (lf 6375612447) (lf 35738154827808) (lf 69825498701911) (lf 3211553)) (node (lf 24741763391493) (lf 128107668906183) (lf 486445941139210276) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 11543371820) (lf 110512261177481) (lf 110512261177481)) (lf 97318390243469) (lf 14430150867) (lf 13503584176538449985582)) (node (node (lf 47830433718291) (lf 125358687682646) (lf 47830433718291) (lf 47830433718291)) (lf 4161060886) (lf 123709622493385) (lf 140203773386943)) (node (lf 14966841503) (lf 1859779) (lf 140202699579551) (lf 3309873)) (node (lf 125905424130181) (lf 745551) (lf 468430992672604198) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 7315496973) (lf 15638257893)) (node (node (lf 647215) (lf 109964048269376) (lf 647215) (lf 647215)) (lf 11745452199) (lf 120960574963908) (lf 17248919729)) (node (lf 396334361072549896) (lf 1564735) (lf 14967070931) (lf 3293443)) (node (lf 106113677893785) (lf 7822338331541218279556) (lf 9445746397716005191888) (lf 3244369))) (node (node (node (lf 13221601413) (lf 12886179904) (lf 13221601413) (lf 13221601413)) (lf 128105521160357) (lf 1712335) (lf 7449960491)) (node (node (lf 5436088337) (lf 15436636262) (lf 5436088337) (lf 5436088337)) (lf 106114751783085) (lf 9076798001593970114710) (lf 2056403)) (node (lf 120407194837147) (lf 8523341855) (lf 123709890928845) (lf 3277077)) (node (lf 6644097059) (lf 3837319128084159971396) (lf 15369789603) (lf 3309923))) (node (node (node (lf 22541666230281) (lf 11274936360) (lf 22541666230281) (lf 22541666230281)) (lf 129204361715875) (lf 123709085524113) (lf 15906726117)) (node (node (lf 5570224147) (lf 15301640271) (lf 5570224147) (lf 5570224147)) (lf 12148170915) (lf 48933972287513) (lf 7248511036)) (node (lf 6375596055) (lf 106115288670369) (lf 69825364418591) (lf 3227941)) (node (lf 10773096719422698307588) (lf 128107668906181) (lf 1062977070778040516) (lf 10201653272))) (node (node (node (lf 7379454313395251101828) (lf 123156845821996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1062946280693907596) (lf 14430134419) (lf 16040943791)) (node (node (lf 5838725143) (lf 126458870415456) (lf 5838725143) (lf 5838725143)) (lf 101716973658265) (lf 1008925627905638600) (lf 9445881521099197104318)) (node (lf 53328528793625) (lf 55531042054213) (lf 1843297) (lf 3227973)) (node (lf 125906229436549) (lf 1695949) (lf 9076870068535266394278) (lf 1105999)))) (node (node (node (node (lf 1597603) (lf 109961363914776) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 14832738501) (lf 15638257833)) (node (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 52232641372183) (lf 1153052362330144944)) (node (lf 119309428072601) (lf 8523358271) (lf 1810525) (lf 3211529)) (node (lf 123708011454621) (lf 56630687899719) (lf 9445746397715736690848) (lf 3277139))) (node (node (node (lf 73735) (lf 1695900) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 1712209) (lf 16846266603)) (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (lf 12953460911) (lf 5973401685) (lf 1728691)) (node (lf 87971467575436) (lf 139650795946142) (lf 1008927827197329612) (lf 3277079)) (node (lf 11476967587) (lf 3837319128084159954952) (lf 1876069) (lf 3244397))) (node (node (node (lf 79790579942186610048679940) (lf 123156577386536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 59926672416811) (lf 1728595) (lf 15906676909)) (node (node (lf 14161240211) (lf 17046683727) (lf 14161240211) (lf 14161240211)) (lf 12349513906) (lf 6510288921) (lf 8523726942)) (node (lf 10805829783) (lf 1153027620231119024) (lf 123710025195735) (lf 3227943)) (node (lf 99517413499043) (lf 7969930299079227113608) (lf 1062977070777794724) (lf 11275395112))) (node (node (node (lf 112710479093893) (lf 12886376512) (lf 112710479093893) (lf 112710479093893)) (lf 3288719403) (lf 51132995624981) (lf 140203773485287)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 105565532782744) (lf 1008925627771322520) (lf 17249067201)) (node (lf 53330676293657) (lf 11953868503918762827780) (lf 436900847076180048) (lf 3227975)) (node (lf 1368103) (lf 1925327) (lf 9076870067985174806694) (lf 14362001415))))) (node (node (node (node (node (lf 286727) (lf 15301927012) (lf 286727) (lf 286727)) (lf 6912548903) (lf 1679437) (lf 7047274569)) (node (node (lf 253969) (lf 14228553812) (lf 253969) (lf 253969)) (lf 4228243495) (lf 396363501956268052) (lf 16040960209)) (node (lf 1253401) (lf 34088887336986) (lf 6376087635) (lf 3187075)) (node (lf 88521357631641) (lf 125908377215173) (lf 123710025212121) (lf 3195211))) (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15906480269) (lf 15638012073)) (node (node (lf 1695919) (lf 13423370312) (lf 1695919) (lf 1695919)) (lf 35737416622121) (lf 119311441748167) (lf 811091)) (node (lf 972878684850667656) (lf 69823350956063) (lf 6510321749) (lf 3162383)) (node (lf 8264866511433774596240) (lf 7896134315035445444742) (lf 6778806307) (lf 3211615))) (node (node (node (lf 1237127) (lf 15436316774) (lf 1237127) (lf 1237127)) (lf 3020251171) (lf 12396576851988690042896) (lf 7315742821)) (node (node (lf 14027071633) (lf 139651399532616) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 5973401673) (lf 17114816747)) (node (lf 2214846491) (lf 35738289143856) (lf 53332690034775) (lf 3277083)) (node (lf 1351717) (lf 119311039013063) (lf 486445941139456068) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (lf 59927477723173) (lf 5839151123) (lf 69826438324327)) (node (node (lf 1243039678052057092) (lf 126458065109076) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 507942) (lf 123709622509769) (lf 140204578824415)) (node (lf 14966579355) (lf 1614019) (lf 140202833862815) (lf 3326251)) (node (lf 125905692598437) (lf 647245) (lf 61029808136231) (lf 12885426183)))) (node (node (node (node (lf 1204357) (lf 17046757502) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 6241755205) (lf 7047258153)) (node (node (lf 385031) (lf 15436513382) (lf 385031) (lf 385031)) (lf 11879702695) (lf 990910679573217476) (lf 17248936113)) (node (lf 18143619751945) (lf 532541) (lf 14967087323) (lf 3252619)) (node (lf 123705863954585) (lf 117111747289221) (lf 141302345474257) (lf 3342667))) (node (node (node (lf 11074084997) (lf 11275567144) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 647239) (lf 7315742819)) (node (node (lf 3288473609) (lf 14362894422) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 9076798002144061571222) (lf 2023635)) (node (lf 6107127827) (lf 8523341871) (lf 123709890978005) (lf 3293455)) (node (lf 2617548835) (lf 44535120453701) (lf 13060772241828668530722) (lf 3318163))) (node (node (node (lf 22541666164741) (lf 105564391079976) (lf 22541666164741) (lf 22541666164741)) (lf 96218878664867) (lf 15101206733) (lf 7315693613)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 11879653521) (lf 6510288981) (lf 884828)) (node (lf 2080595991) (lf 106115691389105) (lf 53332690001951) (lf 3244321)) (node (lf 55528357437477) (lf 119310502125705) (lf 125909316706469) (lf 3187075))) (node (node (node (lf 110512261243017) (lf 13892943916) (lf 110512261243017) (lf 110512261243017)) (lf 130303739076749) (lf 14698586323) (lf 13503584176538181550126)) (node (node (lf 2080579607) (lf 126458199326806) (lf 2080579607) (lf 2080579607)) (lf 4161060886) (lf 123709622493337) (lf 9445881521099734106334)) (node (lf 8191210140627843104918) (lf 1613893) (lf 8265145767599913156766) (lf 3326257)) (node (lf 99517413499013) (lf 876623) (lf 495453140528185382) (lf 13422362631)))) (node (node (node (node (lf 1335431) (lf 12080840728) (lf 1335431) (lf 1335431)) (lf 783718705347707014) (lf 14027432133) (lf 128108608659657)) (node (node (lf 9961593105864873607174) (lf 12885549120) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 120960776315076) (lf 17248886961)) (node (lf 396334361072533512) (lf 532543) (lf 14967070875) (lf 3326211)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 8302034753247350751392) (lf 3293521))) (node (node (node (lf 13221798021) (lf 1597596) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 1695943) (lf 7181459499)) (node (node (lf 5436219409) (lf 17047249022) (lf 5436219409) (lf 5436219409)) (lf 11879702701) (lf 1777753) (lf 2056371)) (node (lf 120407060603027) (lf 140200686117039) (lf 123709890928797) (lf 3326229)) (node (lf 6644129827) (lf 3837283095438648967176) (lf 15772475619) (lf 3342691))) (node (node (node (lf 40133852274697) (lf 13892911144) (lf 40133852274697) (lf 40133852274697)) (lf 95669055742114) (lf 14027399313) (lf 15906726061)) (node (node (lf 369309464572100627) (lf 15302516836) (lf 369309464572100627) (lf 369309464572100627)) (lf 12148170899) (lf 5973385241) (lf 7248511036)) (node (lf 6375858207) (lf 141300197695665) (lf 105784551419033653416149022) (lf 3309861)) (node (lf 10773348923200854310916) (lf 119310502109321) (lf 1062977070778040484) (lf 1277959))) (node (node (node (lf 1207006482650996740) (lf 125355869110316) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062944631225090188) (lf 14698569875) (lf 17114718439)) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106115288604825) (lf 1008925627905638552) (lf 9445881518900173848766)) (node (lf 53330676293663) (lf 46734143692805) (lf 53332690051153) (lf 3260741)) (node (lf 6641602578041397330052) (lf 1794253) (lf 8781695141208057757862) (lf 1695879)))) (node (node (node (node (lf 873787397950718084) (lf 10201194520) (lf 873787397950718084) (lf 873787397950718084)) (lf 22542605918217) (lf 15906480325) (lf 128108608430249)) (node (node (lf 1302663) (lf 123158187999296) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 423386749323591750) (lf 1071986469257216176)) (node (lf 119309428007049) (lf 4362592303) (lf 53332555817045) (lf 3227913)) (node (lf 106113677861009) (lf 12027664488512367419398) (lf 9445746396616225063072) (lf 3342675))) (node (node (node (lf 188423) (lf 14228357204) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 53331750395977) (lf 15906726059)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 48934106603545) (lf 1126035161941164210)) (node (lf 990879889489084556) (lf 1581121) (lf 1008927827197329564) (lf 3326231)) (node (lf 12013838499) (lf 114912455614661) (lf 59930162520133) (lf 3309933))) (node (node (node (lf 79791760533807327459983364) (lf 125355600674856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 59926403964965) (lf 5839167571) (lf 15906480301)) (node (node (lf 945853788618670227) (lf 17047347326) (lf 945853788618670227) (lf 945853788618670227)) (lf 101167217918116) (lf 5973286937) (lf 8523726910)) (node (lf 12819112095) (lf 1153027620231119008) (lf 140202833862875) (lf 3195179)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 1892455) (lf 11543085063))) (node (node (node (lf 112711552966797) (lf 1597620) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 46734814781461) (lf 140203773485231)) (node (lf 118208171532435) (lf 4228358187) (lf 1794139) (lf 141304358772929)) (node (lf 53330676293649) (lf 11953940561512800755716) (lf 436900847076180000) (lf 3260743)) (node (lf 25841275035683) (lf 1794243) (lf 1908841) (lf 14362402902))))) (node (node (node (node (node (lf 286739) (lf 15435874311) (lf 286739) (lf 286739)) (lf 3154436131) (lf 5436448837) (lf 7047274537)) (node (node (lf 385041) (lf 14362771542) (lf 385041) (lf 385041)) (lf 7449468967) (lf 414379549934518292) (lf 16040960177)) (node (lf 18143619768341) (lf 4026875930) (lf 6376087579) (lf 3195139)) (node (lf 106113677910173) (lf 117111478853765) (lf 123710025212065) (lf 3244363))) (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 8707854109071898083468) (lf 1049465172316979368)) (node (node (lf 927837191354318982) (lf 1597519) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416605737) (lf 122610110881991) (lf 802898)) (node (lf 7969822190145161576584) (lf 516143) (lf 6510321741) (lf 3211535)) (node (lf 8265006124671624773776) (lf 8486430125394151096454) (lf 7181492323) (lf 3244383))) (node (node (node (lf 1368199) (lf 17046929534) (lf 1368199) (lf 1368199)) (lf 3154468899) (lf 12396644407632502292496) (lf 59930565189677)) (node (node (lf 14027202705) (lf 14227767375) (lf 14027202705) (lf 14027202705)) (lf 11879686289) (lf 48934106505241) (lf 17114816731)) (node (lf 2214846487) (lf 35738289143840) (lf 69825498701915) (lf 3326235)) (node (lf 24741763391523) (lf 128107132035271) (lf 486445941139456036) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 13087637548) (lf 92919001391241) (lf 92919001391241)) (lf 2213825486369090469900) (lf 6107586579) (lf 69826438291503)) (node (node (lf 1237015) (lf 139652204838996) (lf 1237015) (lf 1237015)) (lf 507926) (lf 123709622509721) (lf 140204578693311)) (node (lf 12819095703) (lf 1630403) (lf 140202699612375) (lf 3178801)) (node (lf 99517145063557) (lf 745549) (lf 495453140528414790) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 10470227992) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 7315497029) (lf 57731139051561)) (node (node (lf 385055) (lf 17047126142) (lf 385055) (lf 385055)) (lf 12819243183) (lf 120960776315090) (lf 16040730801)) (node (lf 396334361072549908) (lf 499757) (lf 14832853203) (lf 3260675)) (node (lf 123708011454623) (lf 125908377182341) (lf 123709622460577) (lf 3178833))) (node (node (node (lf 13221568645) (lf 11544002604) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 778319) (lf 7315742763)) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (lf 11215841098488869093392) (lf 9076770979996205891734) (lf 2023603)) (node (lf 1270064574955216914) (lf 8523341855) (lf 123709890977949) (lf 3326223)) (node (lf 6644080675) (lf 40136939708425) (lf 15504023779) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 13087604776) (lf 40133852209157) (lf 40133852209157)) (lf 129204361732267) (lf 14027432081) (lf 7315497005)) (node (node (lf 5570207763) (lf 15033172047) (lf 5570207763) (lf 5570207763)) (lf 12953460881) (lf 53332287332377) (lf 884796)) (node (lf 4228112411) (lf 106115691389089) (lf 69825498701855) (lf 3326241)) (node (lf 55528088969221) (lf 119311039013061) (lf 128108474179749) (lf 3219847))) (node (node (node (lf 6198790635083801870468) (lf 116559775957036) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 792728653582860428) (lf 14295916691) (lf 16040943847)) (node (node (lf 5838675991) (lf 139652339056726) (lf 5838675991) (lf 5838675991)) (lf 106115288703145) (lf 119311307448473) (lf 9445881521099734106302)) (node (lf 1318945) (lf 46734412161093) (lf 9371954918371161129118) (lf 3350935)) (node (lf 125906229502117) (lf 876635) (lf 131407277777095) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 1035923583015338118) (lf 14832771277) (lf 128108608659625)) (node (node (lf 1187975) (lf 13893107776) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 1761367) (lf 15638077617)) (node (lf 101715631349911) (lf 4362592303) (lf 16846119067) (lf 3350935)) (node (lf 106113677893777) (lf 8412670172895966150788) (lf 9445746397716005191840) (lf 3342673))) (node (node (node (lf 882795696314450053) (lf 13423050824) (lf 882795696314450053) (lf 882795696314450053)) (lf 8560118009301034123428) (lf 1827023) (lf 495455339820105770)) (node (node (lf 10805715085) (lf 13422420040) (lf 10805715085) (lf 10805715085)) (lf 106114751783081) (lf 53332287348821) (lf 1859795)) (node (lf 119857371898002) (lf 140200686117023) (lf 123709890863261) (lf 3211543)) (node (lf 441375855776923683) (lf 3837319124235667931144) (lf 15504007331) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 116559507521576) (lf 40134926016521) (lf 40134926016521)) (lf 128654538793122) (lf 15101206673) (lf 130307900350637)) (node (node (lf 10403111059) (lf 15435874383) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 6510288969) (lf 2089087)) (node (lf 3468267126628559306774) (lf 141300197695649) (lf 105785658228184424664121374) (lf 3326245)) (node (lf 99517145063587) (lf 128107668971721) (lf 1044961022799544484) (lf 1278087))) (node (node (node (lf 95118293082253) (lf 126455380754476) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 1744981) (lf 16040911023)) (node (node (lf 87421443301523) (lf 126459138850916) (lf 87421443301523) (lf 87421443301523)) (lf 105565532881064) (lf 977398781112287384) (lf 9408965512754617893054)) (node (lf 35736342700049) (lf 55530236715013) (lf 53332690051105) (lf 3342661)) (node (lf 8412490009117514285188) (lf 1925325) (lf 9076843046387410583718) (lf 14227767303)))) (node (node (node (node (lf 1089541) (lf 13892780056) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 13758931085) (lf 15638241481)) (node (node (lf 1433735) (lf 125357211287616) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 423386749323591702) (lf 1153052362329948336)) (node (lf 828750302635278472) (lf 4362592287) (lf 6510321755) (lf 3326217)) (node (lf 123705863905425) (lf 12027736546106405347334) (lf 1859683) (lf 3178845))) (node (node (node (lf 319495) (lf 14362574934) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 44535388905489) (lf 16846250155)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 53332287348809) (lf 17114783975)) (node (lf 120957017759898) (lf 35738356260913) (lf 995415378645057692) (lf 3162395)) (node (lf 11476983971) (lf 119310502125765) (lf 59930162520101) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 126455112319016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538393350181) (lf 6107603027) (lf 130307497500845)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 12148162724) (lf 123709622509781) (lf 8523595838)) (node (lf 14966595743) (lf 1153027620231053472) (lf 123710025195679) (lf 3244331)) (node (lf 125906229436579) (lf 8560262138234951729288) (lf 57731273252903) (lf 11543830572))) (node (node (node (lf 918820095555379332) (lf 13423247432) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 51132995510293) (lf 140203773452463)) (node (lf 711652314142883974) (lf 4228358171) (lf 6376104027) (lf 17248821441)) (node (lf 10625612834976808763408) (lf 117111747322053) (lf 436900847076114464) (lf 3293511)) (node (lf 2751782947) (lf 1925315) (lf 7047274597) (lf 15033171975))))) (node (node (node (node (node (lf 1161947396767268868) (lf 15436144742) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 6912532515) (lf 6241787981) (lf 57731273269289)) (node (node (lf 647185) (lf 15033860192) (lf 647185) (lf 647185)) (lf 7449600047) (lf 119311307530437) (lf 17248936169)) (node (lf 13745439023113) (lf 4161093658) (lf 6107586587) (lf 3219847)) (node (lf 123705863954589) (lf 125907571875973) (lf 123710025179297) (lf 3260747))) (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 1695823) (lf 1925227)) (node (node (lf 1187857) (lf 1695939) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 9076798002144061571270) (lf 2056439)) (node (lf 972878685320454280) (lf 516127) (lf 6241820749) (lf 3244303)) (node (lf 8265006124671624741008) (lf 8486466157489704943750) (lf 6913024035) (lf 3277151))) (node (node (node (lf 1630343) (lf 94569274638376) (lf 1630343) (lf 1630343)) (lf 7181000739) (lf 123709085556937) (lf 7315742765)) (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 5973401625) (lf 139654822969562)) (node (lf 4228128799) (lf 35738289045536) (lf 53332690034719) (lf 3178785)) (node (lf 55528088969251) (lf 114912455614601) (lf 468429893160960036) (lf 3342703))) (node (node (node (lf 110511187435657) (lf 109962706092076) (lf 110511187435657) (lf 110511187435657)) (lf 3984766962290204688420) (lf 12470404365078758055954) (lf 13503516619794991923246)) (node (node (lf 1677910035) (lf 123159664394326) (lf 1677910035) (lf 1677910035)) (lf 311318) (lf 119311441666201) (lf 140204310257855)) (node (lf 14966579351) (lf 1728707) (lf 140202699612319) (lf 3211569)) (node (lf 125906229469349) (lf 876621) (lf 495453140528414758) (lf 1597447)))) (node (node (node (node (lf 1597573) (lf 92369177608216) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 7315628109) (lf 7047028777)) (node (node (lf 647199) (lf 13087801408) (lf 647199) (lf 647199)) (lf 16040468655) (lf 118761551708356) (lf 17248919785)) (node (lf 396330512580509704) (lf 4362575917) (lf 14832853147) (lf 3285391)) (node (lf 88521223381137) (lf 8412670172896167502018) (lf 141302345441441) (lf 3211601))) (node (node (node (lf 11074117765) (lf 1474716) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 909391) (lf 7449960547)) (node (node (lf 3288604689) (lf 15302418532) (lf 3288604689) (lf 3288604689)) (lf 11215908654132681342992) (lf 9076798002144061472918) (lf 2056419)) (node (lf 87421711769747) (lf 8523341871) (lf 121510733455517) (lf 3227925)) (node (lf 2886000675) (lf 44535120437257) (lf 15772459235) (lf 3195235))) (node (node (node (lf 40134925950981) (lf 109962437656616) (lf 40134925950981) (lf 40134925950981)) (lf 129204227498147) (lf 15101206729) (lf 13429720636300764741676)) (node (node (lf 1812127763) (lf 15034081376) (lf 1812127763) (lf 1812127763)) (lf 7084346957107568115856) (lf 5973385289) (lf 753724)) (node (lf 4228112407) (lf 141300197744825) (lf 69825364451415) (lf 3178789)) (node (lf 55528357404677) (lf 114912455598217) (lf 130307497435301) (lf 10200743943))) (node (node (node (lf 7379382255801213173892) (lf 117659287601196) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693907620) (lf 14698602707) (lf 17114718443)) (node (node (lf 5838659603) (lf 125359358771296) (lf 5838659603) (lf 5838659603)) (lf 106115288703129) (lf 123709622395033) (lf 9445881521099733975230)) (node (lf 35736342749209) (lf 55530505183301) (lf 9371950412022486253726) (lf 3178821)) (node (lf 125905692565637) (lf 1486246157188972620) (lf 9076870068535266394310) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 15906513101) (lf 15638257865)) (node (node (lf 1302673) (lf 116561118134336) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 52232641470535) (lf 1153052362330144976)) (node (lf 119309428007063) (lf 4362592287) (lf 9224371956933029675162) (lf 3178761)) (node (lf 123705863938193) (lf 1630279) (lf 9445746397716005126304) (lf 3227987))) (node (node (node (lf 1105927) (lf 1278031) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1958095) (lf 16040960235)) (node (node (lf 11879456909) (lf 13893173320) (lf 11879456909) (lf 11879456909)) (lf 11879702697) (lf 48934106603593) (lf 1859763)) (node (lf 121506572230797) (lf 105565935485086) (lf 121510330736797) (lf 3227927)) (node (lf 11208532131) (lf 3837319128084159971336) (lf 15772442787) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 8265082710607389065360) (lf 15906676941)) (node (node (lf 12013756563) (lf 15436734566) (lf 12013756563) (lf 12013756563)) (lf 101167217918116) (lf 53332287234073) (lf 69826438225983)) (node (lf 10805829787) (lf 869299194036617376) (lf 105785658223678075989245982) (lf 3211559)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 1062975421309026468) (lf 11274616839))) (node (node (node (lf 95118293049477) (lf 139649520484396) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 51132995625029) (lf 17114718383)) (node (node (lf 118207768879251) (lf 139653278580836) (lf 118207768879251) (lf 118207768879251)) (lf 101716906541208) (lf 1008925627905540248) (lf 17249067233)) (node (lf 53328528744465) (lf 55531042021381) (lf 53332689952801) (lf 3211591)) (node (lf 8412526037914533249156) (lf 1794255) (lf 9076870068535266164902) (lf 14228185172)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 57727649128487) (lf 15906611405) (lf 15638241449)) (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 26941189365801) (lf 396364601467912214) (lf 1153052362061512880)) (node (lf 972865490711134344) (lf 8523358271) (lf 6241869909) (lf 3178765)) (node (lf 123708011454617) (lf 12027736550504854511622) (lf 6913040483) (lf 3244381))) (node (node (node (lf 581639) (lf 15033663584) (lf 581639) (lf 581639)) (lf 1400875) (lf 53331750395921) (lf 9224444023324234498218)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 11879686313) (lf 6510288983) (lf 17114783959)) (node (lf 120956816408716) (lf 35738356260897) (lf 1008927826794610844) (lf 3195163)) (node (lf 12013854883) (lf 128106595147973) (lf 55531981545509) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 139649252048936) (lf 92919001325701) (lf 92919001325701)) (lf 59926672416805) (lf 5704933395) (lf 1067481769849749676)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (lf 12349513892) (lf 119311441764553) (lf 69826371108926)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 140202833862871) (lf 3260715)) (node (lf 99517413531813) (lf 8560262142083443769480) (lf 61029808365639) (lf 1474567))) (node (node (node (lf 918828891648401540) (lf 1474639) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 414379549934633028) (lf 9372022478413690945710)) (node (lf 963857191877664902) (lf 4161241130) (lf 6241869907) (lf 141304291655872)) (node (lf 10625756950164884619280) (lf 125907840344261) (lf 436900846807679008) (lf 3342663)) (node (lf 56627600613411) (lf 1925339) (lf 57731273498697) (lf 15033491552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x208247dc3830915 0x22f247ec4bf09b2 0x22ea47fc8e70986 0x23fe47f84bf09aa) (w 0x130607684c1093d 0x6a480c20305c5 0x6641ae43fd87fa 0x65c0c380a49207)) (q (w 0x1b0c3628400920b 0x1c8c3e58764920f 0x1b32484c093055a 0xbcc1b0490b8616) (w 0x1c38a8712921b 0x8f40db8214921f 0x190436649118476 0x1c243e487849227))) (q (q (w 0x12c248ac00707de 0x1c2c384491788de 0x1c92385c0070e13 0x1c04987050f9a) (w 0x2c00a81f49233 0x8f405f86a09237 0x171248ec61f0596 0x24862cf891f8396)) (q (w 0x9d2491c2ed06b1 0x11542cb492580ea 0x24a60bc8344924f 0x9d413881b904a9) (w 0x24ae14e86a08373 0x24b632c81ed0ba5 0xb2405280651221 0x9641a14911866a)))) (q (q (q (w 0x2442497c2ff0d9a 0x11a4258491185e6 0x24ce32086d09263 0x24d60c681a10149) (w 0x29249bc2c306b9 0x6f410a4939832a 0x24c38a872c9277 0x1b2a396c77f0e2b)) (q (w 0x1464369493d8a32 0x1c8c3e58716927f 0xd7a4a0c09300ba 0x23024a1c2c90312) (w 0x11b424649458c0a 0x252623484a6928f 0x1a824a5c4c71175 0x196416282750172))) (q (q (w 0x253e10185e6929b 0x17c24a8c1610a2d 0x150436c49538b5a 0x57c06a80fc92ab) (w 0x80c302822692af 0x256e16982d892b3 0xd0a4aec4690959 0x14cc246495f863e)) (q (w 0x1ad424385d492c3 0x258e3e68782890f 0x259604983ef0e4a 0x1aea4b3c3290db9) (w 0xb2434f49698b6e 0xbc40f3823892d7 0xbc4425496d8c42 0x13b4091496f85de))))) (q (q (q (q (w 0x25ce30e888892e3 0x4924bac2c90d31 0x1d7a4bbc4ef033e 0x36a3afc7430f86) (w 0x113c2cd497988da 0x1fdc46380a492f7 0x25fe35a848a92fb 0x21e2454c8a90035)) (q (w 0x21ca4c0c2f105e6 0x1f343ad498383be 0x78c31082368eb7 0xafc1648862930b) (w 0x77c1768232930f 0x1f3439f49898576 0x262e35f84aa8e7f 0xb0c22786fd0d41))) (q (q (w 0x116c241498d8cb2 0x123a4c8c4b9131f 0x104c1ca49938d6a 0x12324cac3df07ba) (w 0xb4416b499788d6 0x266e0ea82d69333 0x29215ac2b50149 0xf724cec28d02b6)) (q (w 0x6c4cfc36306ca 0x167c2fe85c69343 0x26961c185d49347 0x269e44f89a31139) (w 0x1b324d4c46d091d 0x1b0425649ab8c96 0x1f0c3bd49ad8742 0x77c15f823c8ef7)))) (q (q (q (w 0x26c618f86da935f 0xb724d9c1d905ad 0x16b42e849b583b2 0x11a435f84ac936f) (w 0x8ec0db823c9373 0xccc19a80a49377 0x26fe35a848c937b 0x4724e0c4ed023d)) (q (w 0x16742e349c38322 0x271e2a486dc938b 0x12124e4c4690919 0x1ac425549cb8a46) (w 0x273e19488a0939b 0x27462af86bf0ddd 0xd5a4e9c44f0b25 0x18cc18349d58592))) (q (q (w 0x275e311823a8c67 0xfba4ecc1e705b5 0x16c42e949db8f06 0x277e1d084b093bb) (w 0x78c4f0c6590bb1 0x17424f2c38313c7 0xa5c11d49e78706 0x27ae28c849093d3)) (q (w 0x226a4f6c32905c9 0x1a7a4f7c1910326 0xec24f8c677056e 0x12724f9c3b5015a) (w 0x144c2b649f588b6 0x18bc2e149f782c6 0x1f3438249f98c52 0x27f62cf85c493f7)))))) (q (q (q (q (q (w 0x1c0e381878107dd 0x27fe060828f0149 0x292500c4530149 0x1bb2501c2cd0572) (w 0xf72502c5ef0d5e 0x1742503c061070a 0x282e3288a098b5e 0xd12506c2b70149)) (q (w 0x16cc2f74a0f82da 0x158c3794a118cda 0x1af434f8a03066a 0x157c1d14a138ce6) (w 0x1af448385ef0dd6 0xe342ea49078ce6 0x184c2ea4a1583d2 0x122a50bc5ad0706))) (q (q (w 0xbcc1af4a198712 0x8a250dc19b058e 0x89a50ec2030c0e 0xb9a50fc6010406) (w 0x8d2510c03b007a 0xcd449c4a238c2a 0x17d249cc35906c2 0x16b436083a10c26)) (q (w 0x289e1c385d4944b 0x28a602b84db021d 0x28ae100832505c5 0x1c1438387250126) (w 0x1c1e07380eb000e 0x1c3e1f7870f0f0d 0xc241a147878f42 0x28b60e4822c8f43)))) (q (q (q (w 0x1a82517c3890bad 0x18542e94a318c46 0x28d609a813c9467 0x134451bc0570225) (w 0x28ee1b884849473 0x28ea51ec371131d 0x1a8c24144c98992 0x7e41134a3b8b8e)) (q (w 0x29062ba810c947f 0x11fa521c59f0b85 0x1e141f74a4588b6 0x291e18989288f0b) (w 0x174a524c3131201 0x10742eb4a4b8c22 0x293e0f682dc949b 0x79c16bc2ed05ad))) (q (q (w 0xdfc30e85d094a3 0x295622d848094a7 0x44c08680510e0d 0x295e18982e28e0f) (w 0xd2252cc1630269 0x167c2f24a5b854a 0x1c96392809294bb 0x29252fc6610d39)) (q (w 0x17a2530c2c10562 0x3b41724a638732 0x299e2a084b094cb 0x2462534c3711485) (w 0x1202535c0eb01ce 0x169c48a4a6d8a46 0x1ac1ee4a6f8b4a 0xb6c35c848e94e3))))) (q (q (q (q (w 0x29d635a85f894e7 0x29de24786b905b9 0xf2e25583cb0961 0x1b3a53cc3c1091d) (w 0x11041db4a7b8616 0x11a426f848c94fb 0x2a06355848a94ff 0xb7a3c5c78b07dd)) (q (w 0x11a427b4a8385da 0x17ba542c4910926 0x1c6a543c6bd0ce6 0x39c087471b8f92) (w 0x2a2e035823a9513 0x1dc2546c31105c5 0x1c0400347718f92 0x150c24d47018f96))) (q (q (w 0x16bc33f4a8f88c2 0x16b45434a918b5a 0x2a5607284aa9527 0x14ee29f83f30a75) (w 0x254a29fc2c706c1 0x23c435e86730c22 0x254e171890103f2 0x127a54bc3ff0a71)) (q (w 0x10c434f4a9988b6 0x16bc2e94a9b886e 0x2a7e30f8a9d8ca2 0x1bc637986a70de1) (w 0x227a15ac2c70569 0x17ec30286970ce6 0x1f6430787ec858f 0x25164a2884e8de7)))) (q (q (q (w 0x2a861b1836507ad 0x2064413844f1425 0x1f4440e860f0c0a 0x2a8e2fd86fb101e) (w 0x2514307860310b9 0x284c2258906928b 0x2a1c02283650866 0x1bec30885ad0be2)) (q (w 0x2402483c6730d7a 0x235c3788aa58622 0x2a9e21b843510a6 0xf5a554c66112a9) (w 0x129a555c419082a 0x292286c50d0a16 0x198436d4aad82ca 0x1002558c311155f))) (q (q (w 0x1a7c350841f0c6e 0x2ad630f85d89567 0x2a3255bc5190d9d 0x3dc2554ab983f2) (w 0x1a8c23d85c69577 0x2afe2dd86a4957b 0x11fa560c24f0c7d 0xb1a561c45b0972)) (q (w 0x273437742c7889e 0x273635f855f09c6 0x1bc2562c04907bd 0x68449a89bd0cee) (w 0x194c34e49358b0a 0xd72564c66f158f 0x19cc34f4acb82da 0xc441ae4acd8c2e))))))) (q (q (q (q (q (q (w 0xe561b18394959f 0x1a72550caa11565 0x134c4114ab38cb6 0x19043654ad18996) (w 0x28163398a0495a7 0x21d2394c7c30e51 0x2b560fc8203144a 0x2b5e36083a1095d)) (q (w 0x12a625486ab095d 0x12be021804112ed 0xce24bbc6790dd9 0x1d1a56cc099012e) (w 0x5f456dc7230f96 0x1ab42584add8126 0x2b860fe81b495bf 0x2b8e2d686c10bf1))) (q (q (w 0x1a6256dcadb0125 0x1742572c6f90ce6 0xd72573c5ad0c22 0x2af423f4ae98df2) (w 0x15442a7896495d7 0x105420f869c95db 0x2bc633786ec95df 0x2082579c06b024d)) (q (w 0x1ef257ac4b909a6 0xfbc33387830f9a 0x2bde2a086dc8f07 0x4b400387090e81) (w 0x1c4c3b687b28e13 0xc12389c0070b56 0xacc0524af9825a 0x1a343784afb858a)))) (q (q (q (w 0x1b2a57ec5630b2e 0x138c2c84aff8a46 0x193a580c55f089e 0xfbc3c087cb0f6a) (w 0x1ed635785f08f03 0x1722060c0c11339 0xdc41d8499d86e2 0x2c1610182289607)) (q (w 0x2bfa583c3710769 0x1bf41ae4b098c82 0x1c1638280069617 0x154c1f789630f45) (w 0x2c3607682e692c7 0x1f1a587c0750281 0x3cc333873b0eda 0x24042a486290402))) (q (q (w 0x1b7436d82e305ca 0x1c4fd87349623 0x1ca404949fb81e6 0x29c61d08a708e53) (w 0x116c589c0ed0939 0x1b041d085ee962b 0x2c662af8594962f 0x1e0a58dc59f0bcd)) (q (w 0xb8c36d82010c5e 0x1bf448183111202 0x255e02189569207 0xe924fbc43513ed) (w 0x10dc33f43a586ca 0xe8e1b283a28cff 0x15aa1d3c365074d 0x10d42b7456b886a))))) (q (q (q (q (w 0xe4e1b183928adf 0x15b21c7c363071d 0x11410a456d886a 0x84e0228212842b) (w 0x3fa49dc2911275 0x10c07e40ff8086 0x406021810081fb 0x1ba22bc43108ad)) (q (w 0x104036406f8082 0x1c6020807080db 0x26ca1c8c3630721 0x10dc4ff49b385a2) (w 0x2a4621b8a9093ff 0x1112079c03b01e5 0xfc1cd44458852 0xe7601f839c8737))) (q (q (w 0x1621cfc03f073d 0xe402d40598072 0x17601c805c80b7 0x154a2aac42d0aa9) (w 0x10b42ab4553885a 0x199e21786668aaf 0x19a2221c4290885 0xf41054669885e)) (q (w 0x19ae217866a8417 0x26324b6c06b12d9 0xb444da498d8c3a 0x27f62fe89fc936b) (w 0x250a503c4ed140d 0x12ec58a494385e6 0x250601c8940962b 0x2652490c6011241)))) (q (q (q (w 0x12e452a4995933e 0x1e0e2178782933f 0x284a49ac6fd1269 0xec5354a138df6) (w 0x29ae54d8aa094ab 0x1a386c70d000d 0x1c9c04940078e22 0x1c8e39180928e23)) (q (w 0xfba049c72b0125 0x1e6423343ef8f12 0x1cae3cd84668e4f 0x16aa233c79708cd) (w 0x1ecc2d547898f5e 0x16ae3d885aa8f2f 0x1c8a39ec7cb0e79 0x1f343db47238f96))) (q (q (w 0x1c163e687048f33 0x1e223cdc7cd13b5 0x1f243bc47898f9a 0x1cbe3e4872e8ef3) (w 0x1d4239bc7c90e6d 0x1f243ac47518f92 0x119e3e484668eb3 0x1f023b9c7c30ee5)) (q (w 0x1f0c38647af8f86 0x1df63d5877c8e1b 0x1e4a3d4c7ab0f51 0x1eac00347938f56) (w 0x24e3d58092800f 0x1c721f7c7ab07dd 0x1db4390471d8eda 0x1cce3b687328e43)))))) (q (q (q (q (q (w 0x1d1239dc76d0e75 0x1db43a647458eda 0x1d563b687548e9b 0x1daa3b1c76d0ec5) (w 0xda400d476b8eda 0xd8e1b1801a86d3 0x6a1b3c3670035 0xfec00d436586ca)) (q (w 0x1db63f3801a87f7 0x6a3d5c8a50035 0x228c00d47b1914e 0x1ede432801a8f67) (w 0x6a3e0c84d0035 0x22bc00d47c39166 0x1f2e419801a8f93 0x6a3e6c8b10035))) (q (q (w 0x21ec00d47e79156 0x2136447801a9067 0x6a40bc8170035 0x5c200401b915a) (w 0x3e0078400802f 0x100200cc0190801 0x10ac1cd44018fd2 0xe76215839c8737)) (q (w 0x1ec21cfc42b073d 0x10cc1d247b18fe6 0xe8e21983a2874b 0x24ea1d3c433074d) (w 0x11c1b247e9808a 0x1db601b876c86cb 0x10023d5c7f10f55 0x1fb43d944018fe6)))) (q (q (q (w 0x1ede3ee87b68f67 0x1f0a3e0c7d90f81 0x200c3e447c39016 0x1f2e3ea87ca8f93) (w 0x1f9a3e6c8070f99 0x1fdc45447d58ff6 0x1fce3f088328fcf 0x205a419c7e51099)) (q (w 0x1ffc00d48178fa2 0x213619989108037 0x196400c800f03ed 0x2196138826d0ca6) (w 0x124203ec03100f9 0x5c3f3487b86c6 0x17cc35485f6911f 0x228e35c84908be7))) (q (q (w 0x1a92452c6b1091d 0x168435248a78b46 0x107c20d84909153 0x19c22980c69157) (w 0x22be2d786ba915b 0x12a425586c10749 0x136426a88189163 0x208c26d88bc9167)) (q (w 0x136c41049119166 0x252c40c493b8986 0x136c461493b9276 0x136440b494b9052) (w 0x131c3ea49db8036 0x13544674aa1902e 0xb0c5854b1d916e 0x2c7e3d589189617))))) (q (q (q (q (w 0x2c8633c85b30c7d 0x2c8e46687fd1231 0x402592c6b10919 0x216206ac15f01aa) (w 0x17ba0afc8ef0c16 0xbfa593c6bd0cf2 0x106c1c842418482 0xe7a594c5d50ba6)) (q (w 0x8a2396c42b0e5a 0x1212595c1fd038a 0x7f452a437386e6 0x2cbe3a0812c965b) (w 0x1bba120c3250481 0x299458a83110a82 0x2cb61008b2c9663 0x1f2a447c019111d))) (q (q (w 0xb8a599c019002e 0x2cd619489ed165a 0x1eda59bc2a50f41 0x92259cc0170032) (w 0x2cee31880070ec2 0x17ba583c60d160d 0x1f143334b3d8d6a 0xc1c14086310126)) (q (w 0x1d7c1244b3f8db6 0x3c419475f825a 0x1fca5a0c019002e 0x2d0e00c8017001e) (w 0x2ce25a2c45f0901 0x39c0694b39801e 0x12c1144b4788be 0x29d653a84b09693)))) (q (q (q (w 0x2d2e02881770225 0x2d362a2854d12c9 0x9245a7c12d060d 0x18341b88a3a96a3) (w 0x2d562cf85e896a7 0xe725abc2030c02 0x2d325acc7110ef2 0x1e2a5adc4410876)) (q (w 0x171a5aec51b0a42 0xdc41dc4b5f86e2 0x2d0e4408b4296c3 0x1e325b1c319138d) (w 0x43a5b2c4430e06 0x2cca5b3c03b0072 0x13445a94b33801e 0x2d0644a8b4096a7))) (q (q (w 0x17c2447c00f111d 0x1714113859d03f2 0xdfc30985d096d3 0xcb619686dc96d7) (w 0x2db622e851b0901 0x3c00c80170f81 0x2dc618c86dc96df 0x17c25b9c1eb05bd)) (q (w 0x214c5b74b758cc2 0x1a942df848296df 0x168c55e86a496ef 0x15341964b79838e) (w 0x10bc21686d896f7 0x2dfe067870896fb 0x1b725c0cadb0301 0xdea5c1c1470292)))))))) (q (q (q (q (q (q (q (w 0x117c24084830816 0x1c8c392876f0e0a 0xcb60a8832c970b 0x14225bfc50516fd) (w 0x2e1e22e851b0a8a 0x2e2622e84fd0901 0x2e2e1558175068d 0x2e365c1832d0219)) (q (w 0xd0a5c7c7a30aa5 0xd1218ac2a3062a 0x89a5c8c16f062e 0x2e242a94b93853a) (w 0xca453286dd172b 0xca44808b3e972f 0x1cfc0964b9996fa 0x2e763d18b969737))) (q (q (w 0x120a5cfc7050ead 0x2e863cd84810816 0x2e8e02580290459 0x15fa5d2c40d0909) (w 0xdea5d3c429085a 0x1c0c487876f114e 0x18cc352476f8f16 0xd9c1b486ba8c67)) (q (w 0x2eae02581129753 0x101620384050909 0x16025d6c2f905bd 0x70c5d64baf8886) (w 0x15ea5d9c22d1763 0xe40884bb58a8e 0x169c2f44bb78076 0x2eee5be8b3f1773)))) (q (q (q (w 0x8a25dec51b0af5 0x9fc36d4bbf80ae 0x2f0e31883069783 0x23ba5e2c319166d) (w 0x8aa5e3c87103da 0x4325e4c2270042 0x71c2e24bcb829e 0xb9c083822a979b)) (q (w 0xcbc3924bcf83fa 0xc443764bd18662 0x2f560bc834897a7 0x2f5e03a89bd06b9) (w 0x165a5ecc4e31131 0x112c2cb4bdb889e 0x2f7e153822c97bb 0x12cc5688b1915e9))) (q (q (w 0x223e463888e97c3 0x136445c897b11bd 0x2f8e067830492f7 0x1c2a5f2c32705c9) (w 0x37406f8be796f2 0x109603d842497d3 0x170a5f5cbe70e21 0x18b42d0863308f6)) (q (w 0x8aa5f6c3070492 0x1c2c5f7c22d0356 0x12c0e6822c97e3 0x158c58780a497e7) (w 0x2d8602b8b6097eb 0x99c132841100e5 0x175a039c1c50486 0xe6c2f442658b62))))) (q (q (q (q (w 0x10463a781d284cf 0x2fde1718b2d05c9 0x2fe60e281fd044d 0x2bf61ae8afd1405) (w 0x1c2c516c04b1459 0x2f3c3854bfb97f2 0xc941ae8711053a 0x1c925e7cbf70622)) (q (w 0x27b40738b991736 0xb8c10086dd1712 0xc2452d4b898652 0x277e36089de97fb) (w 0x16525ffc46f0d75 0x20044b24c0189c6 0x1f6c4b24c0391a2 0x2d9c4b24c0590d2))) (q (q (w 0x16b430985d2980f 0x2f362d18bcc9813 0x8a2605c5a11229 0x15e2606c2e7020e) (w 0x21da607c429085a 0x302c2e14c1193da 0x302e3f1889d179a 0x2592609c057076d)) (q (w 0x12c5fb8327064a 0x52c1804c1580a2 0x30661708300982f 0x1fd4089804b0e0d) (w 0x1e1c2944707918a 0x306e26d88b88f0f 0x30760b880eb0221 0x307e47786f711ed)))) (q (q (q (w 0x2eb2610cbc71759 0x1bdc43b8c2383da 0x190c4d88c1f1842 0x236260fc6470c52) (w 0x10bc46689b10dee 0xaac0ba8348984b 0x30a63fe8964984f 0x258a615c80912c9)) (q (w 0x4144b2803f093e 0x30ac18c83450dba 0x301c23c8c290dee 0x307c5c88c25184e) (w 0x1b3c291840f0a3e 0x134c18583150d9a 0x134c5c68b8892c7 0x170c23b86a49713))) (q (q (w 0x2eca612c5a1183f 0x2e240288113015e 0x2ece26987e31126 0x37c23e8c231815) (w 0x1dba605c89301ba 0x154c22d899101d2 0x43408986dd0096 0x301c0c0832b1472)) (q (w 0x1e2c3a684d3171a 0x2eca074c79b0f46 0x226c37b88a11816 0x1b2c291851f0a4e) (w 0x155a616c30d10c6 0x110c2c0857902e2 0x13243cd878f0f46 0x134c5b6899f1696)))))) (q (q (q (q (q (w 0x93c2db863e985f 0x2d04419866f0d86 0x110a127c131025e 0x4443cd80570f1e) (w 0x15ec2c081510a8e 0x3742698beb02e2 0x11fa3c7cc2f01be 0x17043c58beb88ba)) (q (w 0x2cc5f7822d121e 0x1e3c02881770b02 0x1ec12780a504ee 0x50409e807500ee) (w 0x1b5461780dd01be 0x224c26985710dfe 0x19043f288950fc6 0x1e3e0578112849f))) (q (q (w 0x3a4487805117de 0x117422f83770f16 0x30c62698481090a 0x153c4488bd913a5) (w 0x11fc28483710a82 0x243c094878b08ba 0x37406f8b79027a 0x226c37b88a11862)) (q (w 0x22743218649049e 0x20c461686c91846 0x224c269830d10c6 0x308c44e424f8fc6) (w 0x191c321886313a7 0x134c5c68b9c97b3 0x5340964c2d8f36 0x1a940d9830505fe)))) (q (q (q (w 0x37406f8479121e 0x2f643c58745185a 0x147c44d86f71142 0x1b343678523081e) (w 0x258c44987e3049e 0xc1c5cd8b9c8367 0x9bc11f832901ce 0x30940e188ef0cb2)) (q (w 0x44c08780af045a 0x23cc5c68b8900a2 0xfac43886f90586 0x2d3a127c4d316ce) (w 0x93a5a7c6310e7e 0xca4319424f8dfa 0x4f437c812911e6 0x93c23c86fd107e))) (q (q (w 0x23cc5c68b96849f 0x23343cd86f90f46 0xb725cec6fd09a6 0x6c5e38c3185a6) (w 0x5040d48bcd00ee 0x20fc43887850e16 0x1bf40d4c7fd119a 0x93c5ce80dd01be)) (q (w 0xc34291851f0a4e 0x1f0a127c6cd0d96 0x1dc16e82d305a2 0x23dc43b814103da) (w 0xca436d4c33908a 0x30de37c8c33186b 0x93c18686290c86 0xcac12283069873))))) (q (q (q (q (w 0x2dec4878965025a 0x1eec3278c2f06ee 0x2d2c3c583ef0e8a 0x117c2068b9d181e) (w 0x2d9c240848508ba 0x2afc23f47bb89a6 0x1c2c3c28c3b88ba 0xbf436e4c3d9012)) (q (w 0x8aa5c3c545170e 0xf4040808b055e 0x1e2c3b5890f0072 0x2de461e8b870117) (w 0xc3419d86490df2 0x1da41574c3d8d92 0x2cd2620c093187f 0x10242c08c4382ee))) (q (q (w 0x1be46198b870f02 0x3742698c0f187a 0x1b2461c87bb01be 0x2fb2619c24f061a) (w 0x1d8459a8329010a 0x4f45bc8129000e 0x1ff4466883f11e6 0x37c06e86fd0df2)) (q (w 0x30f6194830697db 0xb0c1378129047e 0x21c45e388f3027a 0x2fb437e86f9107e) (w 0x1b2461c87bb1866 0x1eee1278641061a 0x1bf437c8c3511e5 0x2de44874bed8c52)))) (q (q (q (w 0x1ff4466878b1867 0x10bc3c04c398dfa 0x37406f8c39186e 0x90c1824b9d973a) (w 0x37c09e890f0252 0x23cc3c58c2d01ba 0x1be43fe88cd107e 0x147c5f68b9d0dfa)) (q (w 0x1eec3678523081e 0x23820d9c1b3049e 0x190c127c86d1846 0x225c18586cd0c8e) (w 0x1bdc5b888e48f77 0x1e2c28e84fd11be 0x1b3c38a840f0f76 0xc545c88c270d9a))) (q (q (w 0x23143fa88970616 0xca45e186da8f77 0x2e7641d813d0252 0xc1c04281fd0491) (w 0x4a41948b9905c6 0x2e743c58763027a 0xc34292851d1076 0x23143fa86cd0d96)) (q (w 0x2f2459a4b9d96f6 0x2f0e462828504fe 0x24c3e289010ccd 0x18a446287f51786) (w 0x80c1154bc38652 0x10fc059878317db 0x21402881770b02 0xca436e85451786))))))) (q (q (q (q (q (q (w 0x2dec3648c350c52 0x30e63148c349787 0xca409e81290601 0x13645ce8bc31076) (w 0x1bf437c88df11ca 0x21e20d9c1b30f76 0x92c13747bb8616 0x4c43f980a503b6)) (q (w 0x1dc03d8b430266 0x22240a0813d00ea 0xc3443086270c86 0x190441788810fc2) (w 0xcac0fd8bba8497 0x301c1cd812d121e 0x2d2c264845f06ee 0x2dec2408485133e))) (q (q (w 0x1ddc3c5874509a6 0x37c6194bbb8f36 0x1e043c58bbb01ba 0x1da41578bee9777) (w 0x30ce39280930e0a 0xcac36d8665167d 0x42c09e81291866 0x160406e80df02ee)) (q (w 0x2eec2068409090a 0x2dec3658b870496 0xb0c443888d0a46 0x21fc41786fd0df2) (w 0xc343dd88610fbe 0x259259fc4d30616 0x2e4461389b10c52 0x1bdc43c888d062a)))) (q (q (q (w 0x103c28f88870dfa 0x1b3c3ef887f0a46 0x6cc4418b3f0d9a 0x2e0c15589648367) (w 0x26c41a283430c52 0x208c37b88290632 0x1b3c291840f0a3e 0x206c3e783150d9a)) (q (w 0x27b259fc8150616 0x117c3c5873b01e6 0x12144cf8481081a 0x32c5884bbb9036) (w 0x2eec4f683291623 0x1b3c3658b871872 0x208c414852316f6 0x1f3c37e86f915a2))) (q (q (w 0x73451d4c459036 0x311459f4c4786ee 0x25920d9c1b3103e 0xc841a14b3f850e) (w 0xa945ea4c458546 0x312e170822a9893 0x3002626c5230d9d 0x1ec0a04c018abe)) (q (w 0x12c2627c55b1682 0xedc23780e5072e 0x2d0435f80571452 0x113c22584f51122) (w 0x313c2cb85950872 0x2b241598bf49453 0x16bc2eb42b38b2e 0xdac1b8889d03da))))) (q (q (q (q (w 0x113c44880570772 0x28a432982b30872 0xace3f2889509a6 0x302c1598bb31141) (w 0x149c43188311136 0xc2c18685230a3e 0x28a60d986cd0d96 0x30825d9c45f15f1)) (q (w 0x148c4668c290c86 0x1a92605c5270a3e 0x2d9c39487431766 0x4a41824c2189a6) (w 0x190c6118841027a 0x120a627c6c90c5a 0x2ec451d4c51957e 0x2ec62698c5108ee))) (q (q (w 0x2ec65d88c231805 0x8ac12483410605 0xf40018bb70ec6 0x4a44b2878b0072) (w 0x1f4c4b24003827a 0x2b3446a40038006 0x70c134844f1346 0xec45d68141116a)) (q (w 0xc214842b106e 0x2ec423e8c231806 0x302c293851f189e 0x1b2461383151722) (w 0x37457c426989a6 0x18b43a183039842 0x1f6c60287290c56 0x149c28f86c910d2)))) (q (q (q (w 0xc545c882691763 0x1c2a134c6c9184e 0x171c605c7850b46 0x2eb444e81c30c86) (w 0x37406f847d1846 0x20c444d88630566 0x6cc13488930fc6 0x149c28f85231452)) (q (w 0x149c28f800284d3 0x134c5c88315184e 0x10bc4d888d88007 0x2ec462780029843) (w 0x1b2461383151722 0x18a44d840039842 0x313e32189d29763 0x1e043c28be91859))) (q (q (w 0x1f8c43188a1189e 0x28a413480031126 0xe293851f0a46 0xdac30e83b11169) (w 0x2352134c5d70ba6 0x10ac2ce85ad0bca 0x10a41344c2d885e 0xc4c59b42698856)) (q (w 0x134c60a8112989f 0x37c039870a98a7 0x60414f8c5301ba 0x1d3439087850e2a) (w 0x50c18047218f16 0x314c3a6c1470287 0xc140a682fe98ab 0x37406f870b0486)))))) (q (q (q (q (q (w 0x43a0a6c78518aa 0x243c06e8305019e 0x2fbc116825b0392 0x5343908051054e) (w 0x313c44987e30f16 0x147c29380030c8e 0x28a426986c90a46 0x7ec12281b48007)) (q (w 0x117c2e0870b0487 0x12042428c470d46 0x71c2d18242848b 0x37406f870b0487) (w 0xacc44d4245848a 0x134c5c688a1185e 0x3745f342b39126 0x25941578bf30566))) (q (q (w 0x1dac3c288630fc6 0x8b2159c8930f16 0x121408985c1015e 0xacc5f4876b80a2) (w 0x224c2698785048a 0x1b0c37542b38fc6 0x226435f8b8d8cde 0x226c2a285431142)) (q (w 0x2d04284854117b6 0x50409e807b0252 0x117423f83711122 0x190c32482b309f6) (w 0x20c44318c23113a 0xc367830b061a 0xe26981b31452 0x1c9438285a90d49)))) (q (q (q (w 0x14261938bf68567 0x1c042084a298566 0x2f9e5f7822d0823 0x243a5f4c6a30bd1) (w 0x30be5e6878b1442 0xe6c2f4866b0c69 0x26440fe85a9048e 0x1f1c025837b170a)) (q (w 0x44c51c877f0eea 0xfac19d8b810e2a 0x1422123c4d316ce 0x3ac5f2463587d6) (w 0x2e161928bf68cd7 0x28ac1234c5587d6 0x2d9c1f58b890cd6 0x39c380424789a6))) (q (q (w 0x27325c4c1d30e9e 0x200c45f88e9137a 0x230262bc8ef11a6 0x315c4a9898d120e) (w 0x23cc4c688c292a7 0x2bf24a9c95311ee 0x21ac4388877137a 0xb8410189530fba)) (q (w 0x2e245d189910772 0x8b45f780e509a6 0x2d3c36d49538456 0x2e5c17080e70f46) (w 0x2c4057822b12a6 0x29c028810f0226 0x2d9c61282470106 0x16842e1424789a6))))) (q (q (q (q (w 0xed44c687ea9323 0xe43fe87db1002 0x315451447eb807e 0xa745674a2987d6) (w 0x74c096822d0c66 0x1c04385874f0e82 0x20c02886a50b52 0x11e44c887eb1452)) (q (w 0x91c06e80df08fa 0x113c566424789a6 0x236445a88d50586 0x301c60288cd0b53) (w 0x28a60488b848e03 0xccc4de8bf5124d 0x2b3e46c89279616 0x109c3f888cd106e))) (q (q (w 0x19ac5148c07180a 0x2df40744a2989a6 0x311c5b3833b1452 0x2ddc11640e989a6) (w 0x44c38580af08be 0x3a404380510f0a 0x134c5b38bcd188e 0x7b432c82689453)) (q (w 0x301c6018c05185a 0x2d3e3358a2b09a6 0x409682e1060d 0x8b4115824903a6) (w 0x1d4c3a180af17de 0x1c3c08781130ec2 0x214041805107de 0x134c5148b4f010e)))) (q (q (q (w 0xec436c85a89453 0x10bc21688690b3e 0x30bc2e184290856 0xec44c688b48b53) (w 0x10a4215886911a2 0x2e1613f878296ef 0x6c40d68c150451 0x2ddc3c2870b0d4a)) (q (w 0x11e40d485a90fd6 0x28a406e80df08fa 0x148c28f8527048e 0x134c36686cb061a) (w 0x1d243a681808353 0x134c5b3879b18a6 0x30b40f685d6848f 0x1dba2d4c86911a2))) (q (q (w 0x71c51d8b5308ee 0x2a2223bc4d3000a 0x11dc074870b00a2 0x134c6238b670f0a) (w 0x11dc04380e888ef 0x192432185230a3e 0x301a074c1a90c96 0x2d9c3c282450cd6)) (q (w 0x134c240845d0ed6 0x2df42f28700848b 0x10bc0478091181e 0x11741b882450856) (w 0x1204242876b0d46 0x190c32584d301d2 0x2eda074c1a90c92 0x204044c0890302))))))))) (q (q (q (q (q (q (q (q (w 0x1e143a48b790e16 0x37419d84d30f36 0xc44180424581be 0x233409e8b0b0252) (w 0x147c122883710d2 0x192432186c90a46 0xb0c5eb42458c96 0x9fc11344778282)) (q (w 0x30ec0454701850a 0x3743218b790676 0x192c12280df0c92 0x22e26980e90352) (w 0x303c4348acf1199 0x2df421387f1106e 0x192c07482450116 0x1a92045c4d30352))) (q (q (w 0x1cfc5d940e988be 0x91662a82b30e4a 0x6043a4873f15f1 0xcec122804b0226) (w 0x254a122c4d316ce 0x44c05880af186a 0x29c02882b3821e 0x18ac31680e9048a)) (q (w 0x19ac5b387810c52 0xfac5a7424589a6 0x1c2a122c245010e 0x43c12d81c917c6) (w 0x2bc0288bef045a 0x2d9c3c28c53048e 0xc4457e424789a6 0x2df409488d90602)))) (q (q (q (w 0x1fc441b88cd027a 0x9143238247084e 0x1b24291851f0a4e 0x91604581a90676) (w 0x1c5402b877506f5 0x1d3631a8c551866 0x8a4075827b1881 0x12c5d18029021e)) (q (w 0xaca3a6cb670e9a 0x1d3405380511696 0x10342d487810c52 0xc3422e845f06d6) (w 0x9143678481090a 0x6a4320833b16ce 0x1a92122c08b09a6 0x2ddc46642b38c56))) (q (q (w 0x1c82159c2b30f02 0x1d242698089029a 0xa9c5f840898f36 0x1e14044808100a2) (w 0x1a84166807e8103 0x7c430e844f14a6 0xec40a08269116a 0x20dc4688c2d119a)) (q (w 0x191c04084290856 0x11f423c82b304ae 0x1b24291851f0a4e 0x37426986410676) (w 0x18d45e7414d81be 0xc1c0fe87088567 0xa741ae831105c6 0xacc041805117ce))))) (q (q (q (q (w 0xace1f6862d1442 0x5c40bb8a21179d 0x37c06e84090b02 0x6c40d682288b53) (w 0x288435281ad8e16 0x1dc423f837b00ae 0x193c3c087b908ba 0x1b3c18682b30b52)) (q (w 0x2f3a0d8c0dd01be 0x1d745a8437b8a12 0xb8c0fe870b0e82 0x2f9c14e835d0622) (w 0xdec042808300a2 0x3743c0840d0fd6 0x6b43dc450981be 0x1a941bd864f00a2))) (q (q (w 0x142451083e508ba 0x37c06e82b30362 0x9a20d6c6cf061a 0x21a44688c2d03da) (w 0x534367830d035a 0x6a4320808b048a 0xe0d984d30006 0x140445382490609)) (q (w 0x190c325896509fe 0x24c3b0840f0616 0x8b2045c7f5118a 0xc14084814d84b6) (w 0x1cc38241a981a6 0xc14085814c80e7 0x140451680730352 0xa944b2834909fe)))) (q (q (q (w 0x1c94045824f0c8e 0x1c7c36686cf081e 0x231461383150e46 0x225c1858b910fea) (w 0x12cc26d897a80e7 0x1ce00180728117 0x43a0a6c12d0c65 0xc444e641a98096)) (q (w 0x2fdc45c88dd11ca 0x15c07280ed166a 0x2314089810d0096 0x119c39e814c835b) (w 0xf9c294879f0f3a 0x1ebc3d3414d87da 0x53427e85530cce 0x23945ce86dd0db6))) (q (q (w 0x8040a08075137a 0xb94171890101ce 0x19ac1ae831114ca 0xc34436883b0586) (w 0x1fdc46386cd0d96 0x21b41888936829b 0x6c6316864705fe 0x1b24207851d12ca)) (q (w 0x2392122c8c50fea 0x2f0c436883b08ee 0x28ac12286cf061a 0x5343fb88c70cd6) (w 0x6b2127cb4b048b 0x237c46287f51702 0x8aa0d6ca2b0cd6 0x1e1c05785011832)))))) (q (q (q (q (q (w 0x6b4028810f0226 0x2314364840f0362 0x263448341ad8676 0x190c36d88e111ca) (w 0x14145cd42698c52 0x8fc33383070f7a 0x239413786dd0db6 0x29c11689bd0386)) (q (w 0x1c1c5c080af0212 0x39c0fe88e304d2 0xc4417282e31202 0xc3443682c31616) (w 0x19ac51581ad0d9e 0x23143fb88c70fea 0x93c46f86410676 0xb8411441ad829a))) (q (q (w 0x4a40718301004a 0x44409e873301ce 0x1440bb883b0f16 0x6b446282450a3a) (w 0x53436481b1081e 0xca457e88e4835b 0x6c63fb88c70622 0xc04094813d1075)) (q (w 0x1b240d688df0362 0x1ef433341ad829a 0x92436d82458eb6 0xc1c47281fd0c5a) (w 0xc444de82e31202 0x4f41ae80750252 0x21b441d82c30282 0x28ac0d686cf061a)))) (q (q (q (w 0x22c0a687f7118e 0xe0d9800300e6 0x191c4128c231021 0x50c1a240738c86) (w 0xc4c1a1408b862e 0x1f3c4b282ab0287 0x1cc045881b062a 0x1b3c293851f0d9a)) (q (w 0x1ce40f88150616 0x1eb20a6c54116e1 0x116c07985530e76 0x240c19686a501d2) (w 0x208c49388290dba 0x1b2c57f851f0a4e 0xd7418882e51036 0x6b640e87d10586))) (q (q (w 0x7b4308894d1379 0x190c61c88251052 0x93e408881d0fa2 0x18444b286491049) (w 0x19cc4de8699014e 0x207440d87cf0fa2 0x2c445dd42698c82 0x206c3e782691052)) (q (w 0x240441382e51456 0x2044161835d0622 0x5140a8857a84d3 0x9c2dd87128567) (w 0x2db423f86a50196 0x1f3c159826908ba 0xb8c0fe890105ca 0x2044161835d0622))))) (q (q (q (q (w 0xe7c1b889f284d3 0x1de438a8495104a 0x1f1c40c84f50c22 0x2f6c2ca86990f7e) (w 0xcb42a086610cce 0x249c41486dd0db6 0x1b2412782691046 0x240441381ad0c82)) (q (w 0xb0c1ae831105ca 0xc34408880d1456 0x206c3e7881f0fa2 0xc4458541ad903a) (w 0x18b432382ff1022 0xca457e8828849f 0x9a640e87d10622 0xb94067814b0259))) (q (q (w 0x1e2c3a282690602 0x147c2938823049e 0x6b436786cd0a46 0x259a0d6c81b103e) (w 0x2f842ca88290a82 0x1cc0d684b315a2 0xe0d98003103e 0x1cfc315862d0605)) (q (w 0xc545c8872512ca 0x21e428f8527184e 0x1b3c36687df10fe 0xd82039c8830f76) (w 0x6b643082c305ee 0x6cc0018073061a 0x37406f8080849f 0x148c3668647048e)))) (q (q (q (w 0x6b436785270a3e 0x1cc19d824f10fe 0xc44181b30006 0x247a001c0031026) (w 0xe5c1db40738b42 0xb04492408180ae 0x6ce21c8b60835b 0x218c32c81ed1811)) (q (w 0xc3444e8891113e 0x16b449642478616 0xb0644e889f049f 0x19cc34b430392c6) (w 0x22fc47a815f089e 0x2ec447b437b8bf6 0x308c468837b0f02 0x149c32082c10606))) (q (q (w 0x1b3c36685230a3e 0x181412385fb04ae 0x2a4a160c60b0c1e 0x239c45e88f10742) (w 0x91c36643038dee 0xf9e305860f0c0a 0x50223bc9631139 0x294c0f8850980fe)) (q (w 0x2242d68c09014e 0x227c418886317b2 0x149c4b188931122 0x313423b86410a3e) (w 0x181412382c107ce 0x1b3c001860b0c1e 0x182c3078605048e 0x138c2cd44778006))))))) (q (q (q (q (q (q (w 0x23cc46188ed089e 0x16a64668c288a53 0x1a6422a828b059d 0x16b433985f10d2e) (w 0x2244163889a8c67 0x191c2d442c78c1e 0x1af4319463590e2 0x201432389648c67)) (q (w 0x18d4319887511aa 0xb1c61383151722 0x183c30585fb06f6 0x21da163c6410c0a) (w 0x30aa1bdcc051762 0x30841bd8bc50c8e 0xdee61383151722 0x1a5a31ac6610db1))) (q (q (w 0x113c5ed87079552 0xdec44888a11136 0x190430785fb058e 0x148c28f852707ce) (w 0x182c3078605048e 0x91c16084770d9e 0xc305860f0c0a 0xb1e62688228583)) (q (w 0x2f14414437b8dee 0xdee40a837b07cf 0x150423bc3110de1 0x208422d849b166e) (w 0x19cc54383970742 0x20441bd83e717c2 0x209c40a85ad125a 0x91c16088251032)))) (q (q (q (w 0x1814307860b0bf6 0x4144f642478006 0x10e42068581090a 0x1984314869b0f02) (w 0x1b2c3208b87186e 0x134c46888f70d9e 0x148c16182570df2 0xdee35b82dc8583)) (q (w 0xb041f3c1ed125a 0x2f1c32c8c088583 0xb040af88bd11e2 0xb0637e85fb04ae) (w 0x21cc38fc30d0d9d 0xb8c56a886e8e43 0x219c43b832914ca 0x1c843678733861a))) (q (q (w 0x29c28447418a46 0x294c04481f10e93 0x1b3432086471812 0x1b3c28f8527107e) (w 0x22f4478830d0b5a 0x1d0443888cd02be 0xcec37c86fd0582 0xb06305860f0c0a)) (q (w 0x198433986db11ed 0x23d457f86410d32 0x16bc14982548e9b 0x24b432c826f0b62) (w 0x18d447b475d83da 0x2f6c509869f0a82 0x23d43a6815f089e 0xc443ae8803117e))))) (q (q (q (q (w 0x17ec161835d1536 0x1d361dd86968c6b 0x16b433985d1150e 0x1b3c186886710ea) (w 0x1d043908aff0c82 0x2c5447447218a46 0x2f6c2cd854109c6 0x1d0645f815f089e)) (q (w 0x21d4438844f1425 0x1d763ee886b10ce 0x1a640ee82b90425 0x19cc35e85d30be2) (w 0x1ba434b476b8b5a 0x235c2278bdb15fa 0x1dac4a288f1100e 0x1d7418686cd0c82))) (q (q (w 0x18a44aa475d8bf6 0x21dc438878117b6 0x2223b7c86910ce 0x226466883f0e92) (w 0x1fc36c81411089 0x1a5c2a082cd0cc2 0x2242278bdb0d42 0x174c0f8833b14a6)) (q (w 0x1d2620e81408113 0x7c404488350722 0x19fa044c5d10ba6 0x113c35086970572) (w 0x16b42d7894511e2 0x149c3b786470112 0x1b3436786410a3e 0x1c843a0875d0e66)))) (q (q (q (w 0x182c2fd82c10c6a 0xb1a044c6050c1e 0x2bdc41442c18dfa 0x208c5518bdb04d2) (w 0x204418682c1189a 0x206441385ad125a 0x17ec1238089104a 0xc302860f0c16)) (q (w 0x1fc0538b988113 0x1d14064812d0282 0x1e2c0f881dd06c6 0x191c60485d114a6) (w 0x20ec5bd86cd0c82 0x1fd436785250a3a 0x21b418688c50fee 0x1daa123c5ad125a))) (q (q (w 0x91c47286f91226 0xc3445c8c49112e 0x238c2d6892d10da 0x19442ad888e848f) (w 0x1bdc3198bdb0cae 0x9a45e288e484d3 0x1b72134c86d112e 0x2f6c47285410362)) (q (w 0x113c13486fd1426 0x16b4496824711be 0x207c47088b911c6 0x17ec04488c70fee) (w 0xc302860f0c16 0x6c63dd8c4c8113 0x126c1818c011109 0x2ecc1ce8555111a)))))) (q (q (q (q (q (w 0x1dfc3d6873f1362 0x1c5439286290c5a 0x309c18a8b9112ca 0x21e4443840f0a3e) (w 0x1b3c3ef887f10fa 0x1eec0d888890d9a 0x1814307860b0bf6 0x37c62141b189a6)) (q (w 0x103420484850b02 0x22341258b870f02 0x2184161865915ca 0x2bfc43f8523061a) (w 0x222c62684d31112 0x21f44c68886848f 0x2232125c30d10c2 0x284c33085410db2))) (q (q (w 0x113c37e86970b2e 0x21f444588870c82 0x92c36687e11102 0x17ec0d882471112) (w 0x204c302860f0c16 0xe00180891106 0x22619383250e21 0x1a920d8c329138d)) (q (w 0x12ec4c742478c5e 0x9a60f887b68497 0xb7c16982d103da 0x147c36742c185b2) (w 0x4b43a2878a858f 0xc0e17f83010c5a 0x11fa18ac301019e 0x2782319c5c30d46)))) (q (q (q (w 0xa64109463583da 0x1cce325891e8e43 0x29523a0c2c306c1 0xb9c11581c9054e) (w 0x181c1018a1d1656 0x152436c475d80ae 0x19845e982e28ed7 0x1bb23b7c2030bce)) (q (w 0x157c4a4467b8cf6 0xe0c4c985d48f3b 0xb142268ab28f3f 0x11842318914858b) (w 0x1ce3228072889b 0x191645284191649 0x1eb61cd87790f09 0xe6a3dcc2cb1419))) (q (q (w 0x17a43ddc7050eee 0x1bb23f5c45b08be 0x3ca3fbc2970532 0xb8c386814f0e72) (w 0x5cc1a2483785ce 0xd8a481c31d114b 0x13b42474907871a 0x249e0f38a82924b)) (q (w 0x22c24a9c6b90919 0x241a4b1c0e50a82 0xb6c53982d305a2 0x25ee1018b0c920f) (w 0x19fa4c6c0330721 0x263e3508697051e 0x1aea506c385091d 0x1a8c2f24a138b66))))) (q (q (q (q (w 0x2a6e07284a89453 0x126a551c4690915 0xfcc1c94aa988b6 0x26364c685d09567) (w 0xb72567c5410afd 0x7e42f54af98386 0x9b431d82549617 0x1dc5a7c2751623)) (q (w 0xcc11c4b5183c2 0xdac2484b53805a 0xc84191896496c3 0x2dde1c1849296cf) (w 0x2de62a5854312c9 0x2e1e155817b0691 0x240c18d817b12c9 0xd5a5c4c3430692))) (q (q (w 0x1e125cbc31102da 0x1b342078b998a3a 0x14743674b9b8d9e 0x2ec6355848e973b) (w 0x71c1558a5505cd 0xc6c114822b039a 0x2eee62581109767 0x2f0e06e80df0e09)) (q (w 0xe6454c4bcf821e 0x71c48a4bd381da 0xa5c1094bd78c86 0x281454385f70b6a) (w 0x148c2bd42978ce6 0x5943774bd9899a 0x12a4358847101fa 0x12b25f0c55f094e)))) (q (q (q (w 0xb9c2f480e5072e 0x2f9e0b380fc97c7 0x2d825f8c21b021d 0x7f448c4b618a32) (w 0x51c53249198402 0x15525fac0ed0222 0x1e9c2ab45558f46 0x191c3664c018e1e)) (q (w 0x14943c582ad180b 0x1c8c3b286cf0a3a 0xab618d831d0e2a 0x126a603c2bf0d31) (w 0x4c428b4c158732 0x308610185ea9833 0x15fa5f4cbe90935 0x1bb2612c0ad0152))) (q (q (w 0x19cc35e86eb02d2 0x14742928b889853 0x1baa616cc050d9e 0x2a4a617c55f0dee) (w 0x30a45004a938c22 0x78c2e94a01959a 0x2c5a619c5ad0cb2 0x30de2d68a250e42)) (q (w 0x4f409c842100fd 0x30e60c280a48843 0x30ee33685b30be1 0x310616482ed0469) (w 0x310e33685b3162d 0x93a61cc1951871 0x130c1cf424f8c22 0x179a1d9c3b90766)))))))) (q (q (q (q (q (q (q (w 0x1c42625c27f04f6 0x16042bd80b302a6 0x5640914c5384fa 0xccc3764c55824e) (w 0x302a33ec6bd0cfa 0x1a8c2e14c0b8b42 0x190c3664c578906 0x2fc65f882e698b3)) (q (w 0xd9402186bf122d 0xb6248bc3fb0faa 0x31761698c5b85de 0x29324ccc1dd1331) (w 0x1afc5ff4a4d8846 0x135c0894bff8d8a 0xe842fb4c5f80ae 0x2cca2fbc6c10c36))) (q (q (w 0xd942fa48399072 0x2cce2d681e903ae 0x8d611a80bd0471 0x56005801503ed) (w 0x17e20fbc02d0729 0x1bba1cac5b30cda 0x124a630c55b0d8a 0xf242fc4c6389da)) (q (w 0x5e462f4c658be2 0x1d0c096830098cf 0x1ac11e4c698e52 0x10dc21a86ea98d7) (w 0x31be169883298db 0x2f44392854d0db9 0xccc33b86ec98e3 0x31d61d083dc98e7)))) (q (q (q (w 0x266a63bc30f1355 0x7943e1499b85a2 0x7a411e4c7983aa 0x31f633286da98f7) (w 0xc344304c7f8642 0x320e0f0823c9903 0xe4a642c2d305b5 0x321e247848d0832)) (q (w 0x32260ea81e506cd 0x11b464486b905b5 0x1bac0b4856a9917 0xccc61c4c8d8dda) (w 0x115a647c36106b2 0x1a6434f84170186 0x324e4fb84b09923 0x32561b783751229))) (q (q (w 0x2e6a64bc4410771 0x167c5314c9998b2 0x5ec2c04a638bfe 0x17fc5aa4c9b8882) (w 0x16d410785f096ab 0x327e35c84a6993b 0x328611a806f0471 0xec21d1c0470745)) (q (w 0x18845044ca386d6 0x15143d64a098706 0xf2425547ad8a92 0xdc424143c98962) (w 0x329e35485d2994b 0x1f0a514ca29093d 0x32a646d8019002e 0x32ae29585310031))))) (q (q (q (q (w 0x1c2656c383091d 0x31540804caf8176 0x32ce0f282da9963 0x32d611e828b0429) (w 0x2d7e2cf85ff16bd 0x32a646d800f1951 0x4dc183823f04e1 0x11c1d241378252)) (q (w 0xe9e02383a6874b 0x2ce203ec41d00f9 0x16cc5934b3990d6 0x2c863618b20964f) (w 0x1cb2621c6171885 0x12e44fa472d807e 0x294e32b8a5293eb 0x292a5b5c5ad16d5))) (q (q (w 0x1afc6174a4b8b5a 0x31ce37c8c72985f 0x30da534c5ff14d1 0x1af45024c378c26) (w 0x2f4e25b8bd2940b 0x30aa599c6151665 0x345a84c2b91b2 0xa5e35e829696a3)) (q (w 0x1eb2619c6111865 0x10b45a647ad885a 0x1db63b68b1e969b 0x2462576c42d15d9) (w 0x10b45bc4919807a 0x2d6e2168b5a963f 0x314a57ec6fd15f9 0x1a8c3f54b79974e)))) (q (q (q (w 0xab619e82ac8fd7 0x314e21984370be5 0x32de02280470be5 0x264a5a3c0dd168d) (w 0x174265cc38309da 0x1ad42e849939326 0x2dd60fc8b749977 0x80c02b8bb31201)) (q (w 0x5fe56d817e9767 0x1abc2da867d0425 0x2b6e35e85f30bde 0x259265ec0570221) (w 0x1b3436786490a3a 0x14943694cbf98b2 0x18043994cc18c92 0x2aee2388aba9987))) (q (q (w 0xd6c14680bd1559 0xb62556c04106c2 0xac1fe8cc585a2 0x331e02082df12b6) (w 0x1c7a664c6411279 0x1b0c5784ccb8a32 0xd6c16689bc95e3 0x24c3e24ccd86c2)) (q (w 0x5dc0288110999f 0x1b7414386d899a3 0x335603b827499a7 0x1b4266bc30d1899) (w 0x19bc3784cd9861a 0x228c16e4cdb8df2 0x337e0ee82dc99bb 0x18241b884cf18ad)))))) (q (q (q (q (q (w 0x338e30f823699c3 0x32ea672cad906b9 0x32ee2488a850c3a 0x1a62673c3a50961) (w 0x31ca20bc69f082e 0x70c16f4ce98d8a 0x2d1606e8b4499d7 0x2a5a676c0df188d)) (q (w 0xca41714a9787ea 0x4fc05a807e99df 0x15453e4cf1827a 0xdf429b848a99e7) (w 0x9c432d886499eb 0x32f60768cbc90cb 0x28be0ed865d145d 0x33de42a860b11c1))) (q (q (w 0x29d267cc5230da5 0x1b044984a758d82 0x39c17349319196 0x20e40cc859699f7) (w 0xfc4365851919fb 0xfdc1fc8431086a 0x3406188834299ff 0x1c92681c9fd11ad)) (q (w 0x34163cd82a10552 0x310630f81e71881 0x232a683c30f1225 0x1b32684c329138e) (w 0x34363208d0b861a 0xaa44b24d0f90d6 0x344e06582e69a23 0x1b341858a831129)))) (q (q (q (w 0x343c440864103be 0x342c4354d0f90a6 0x314a68ac6410cb2 0xcdc37a4a3f947e) (w 0x190448588949a2f 0x234c3058a3e9a33 0xb0c43581cb1a06 0x10c421b869f053a)) (q (w 0x33ba51fc8d30c82 0x7e46774d038406 0x340c46b8c531a37 0x346451f86f911b6) (w 0x236a51fcd0f1a2a 0x235c1018aa719de 0x233a68ac21718a7 0x10d41f88aff19fa))) (q (q (w 0x14641fb83f90862 0x232c65e881c87ef 0x137427584b302da 0x10c421a85910b2e) (w 0x271c0728930997b 0x32f4467832913da 0x1b2c28c83f7118e 0x343c3478433086a)) (q (w 0x28fc30b88b70c82 0x1abc0fc85f887ef 0x1af41888c6d05c6 0xfdc46d86f11263) (w 0x10cc21a84371a2a 0xfde6878a3f0d1e 0x346251fc6bf17c1 0x2e5c2bd43f787ee))))) (q (q (q (q (w 0x235a5cbc549138e 0x7e407288cb14ea 0x33bc4f689c71202 0x10cc21a84370652) (w 0x1bc44988aa69197 0x10dc46588db0df2 0x232e10b8433086a 0x2252498c64b13f9)) (q (w 0x184462948cb9196 0x33fa553c6fd042e 0x1bf455388d30c96 0x1bf434e82c310d6) (w 0x10c421b88cb119e 0x2a0a465c89507ee 0x7943d84aa783be 0xbb44ad8a831336))) (q (q (w 0x1ec642988951102 0x1ec20f0c1e119a9 0xc2c4af47b19196 0xba25f0c29d1197) (w 0x2f8434e4c538406 0x10c421b86d50dfe 0x15c43d8833b07ee 0x31b6185834297c3)) (q (w 0x10d421b86f10622 0xb7265ec29d0d26 0xe642ab4cd583be 0x5ec05985e50afe) (w 0x1e8c3de87150cd2 0x2e243c5879b1896 0x240c367851d0a4a 0x167c3f7842718b2)))) (q (q (q (w 0x235c45b8b1d0616 0x187c30c862311a6 0xe4a45bc5710bf6 0x12342e6803307a2) (w 0x1ac468b48d38922 0xfc421b88d30d56 0xcec05180a1086a 0x2f8446d830b156e)) (q (w 0x5ec38a43f18f62 0x9bc168825491af 0xd0c152886b05ba 0x28c1fc83f10626) (w 0x32f445b830b10a6 0x1ec41fb8be111b6 0x28c62688c68147 0x3402051c7b10616))) (q (q (w 0x1bdc34e86f1053a 0xfdc2188435086e 0x2e0c057896487e3 0x18a413f840f09fa) (w 0x1b6c36686cf068a 0x236c18f895f0dba 0xc2c3f7842707e2 0x28e3d880a3119e)) (q (w 0x22021f8c3111251 0x228c16c40a38146 0x225414e8c6c87f3 0xb0c44a83130586) (w 0xfdc21884370d36 0xc3c61647b18146 0x233c14e87ef084e 0xb64440442790d6))))))) (q (q (q (q (q (q (w 0x10d425386b90fdf 0x3422429cd090866 0x335c46348b789c2 0x21ac4678853116e) (w 0x214c35687ee90a7 0x22541a986f911b6 0x1a5c34d87b1084e 0x10dc21883f70146)) (q (w 0x225446588da884f 0xa7421386fd0dee 0xfdc05186970d36 0x12c2213c4370862) (w 0xc2c44a47b18d62 0x10dc05186970dfa 0xa744af83f70862 0x1bdc46d86fd112a))) (q (q (w 0x10dc051869b0d2e 0xd223f7c3f70862 0x21ac14e8179061e 0x1ae42588d0890a7) (w 0x256c07e82d90d5a 0x220421980a1086a 0x22541a986f911b6 0x286467881d10a6)) (q (w 0xb0c44a830b17a9 0x284467881d053a 0x28c34b869b0fde 0x109c21b843107ee) (w 0x28e0de82128143 0x7c40dec46d06cd 0x1c6c02d435383ba 0xfde234848e80b7)))) (q (q (q (w 0x89a213c19106ad 0x1dc09f44318506 0x1c3a981d08867 0x10de0f282de886b) (w 0xe6a38dc90f0efd 0x101c2bf47538ef2 0xe5c1da47ef8af6 0xc45268390903b)) (q (w 0x21ae26f88fa90a7 0x220605f80c50475 0x124a44acb331445 0x143c09a438b8716) (w 0x31d245bc1390282 0xe7a031c0630702 0x19644f343818e36 0x28448248c78b5a))) (q (q (w 0x29605080a49197 0x24e2426c0a11099 0x28450148cf8142 0x24160508afa91b7) (w 0x26f249ac0a11269 0x28406049398142 0x6605080188183 0x5a4afc0a114c1)) (q (w 0x28400740178142 0x26f60508afc801f 0x30e23dcc0a10f71 0x2845004a038142) (w 0x29360508caa9403 0x323a530c0a11999 0x2844324afb8142 0xad605082b490cb))))) (q (q (q (q (w 0x21aa050c0a11559 0x13f42ab486b88d2 0x2f9c2534aad8b02 0x2c7633985f095fb) (w 0x1752599c1b70425 0x4425eac5ad03c6 0x11c2564be1829e 0x643d94be78086)) (q (w 0x30b61c284928f67 0x1a5a61cc617150d 0xe2a625c6730c2e 0x185c56d438b8a6e) (w 0x31b637c83a10ce6 0x1f3263ac5b10d75 0x323e00b8019001e 0x32ae00b801906c5))) (q (q (w 0x32f61c683890802 0x7ca666c4430af1 0x182c45f41f3801e 0x10e434e4cfd8c1e) (w 0x23c463688e699ff 0x3c00c801a9a03 0x138c2cc4d09802e 0x34561c6848e9a1f)) (q (w 0x3c00b83651291 0x293629884dd149a 0x33d268bc4710d75 0x175267ac46909be) (w 0xef42484d19997a 0x16cc2fc4d1d891a 0x1ed46174d1f8cf2 0x29362958a4c8f6b)))) (q (q (q (w 0x306a3dac6190f69 0x19cc3da4c1b89a6 0x2e163148b848f6b 0x292617c18f024d) (w 0x19c6174d2180ce 0x19842a086f080cf 0x22bc65e4c2f8622 0x1a5c0628698915f)) (q (w 0x348e2978cbc818b 0x3c00b80190f91 0x63e0c780a49a4b 0x49c07c80650149) (w 0x5c40b4d278242 0x34ae10880a49a53 0x34b636285650dd5 0x321a603c619180d))) (q (q (w 0x10e41dc4d2f805a 0x66c0c480a49a63 0xe340f785d69a67 0x34de20c85389a6b) (w 0x34e636285650de9 0x25da69dc5690149 0x1cb41db49778d86 0x34fe32a85d69a7b)) (q (w 0xec26a0c055076d 0x350e1b5869b0872 0x626a2c5190af5 0xed26a3c6c30d8a) (w 0x646944d49873e 0x34ec3774d29801e 0x352e62688549a77 0x1661da89f300b1)))))) (q (q (q (q (q (w 0x353616d81e5190d 0x1b6218acc170629 0x1c260bccd30f06 0x56c08e8d4f8056) (w 0x2bac2644d51812e 0xc244304d5386e2 0x355e1858c4c9aab 0x89a6acc5750db9)) (q (w 0x271c4374d5b854a 0x2d626aec343054a 0xc8c4524b598856 0x22960f5886e8647) (w 0x357e4e38d5711b9 0x35860ee81f11065 0x358e45b81610271 0x34826b2c90504e9))) (q (q (w 0xe6441a4d218082 0x35a63a5817c9acf 0x15ea2efc5df0d49 0x220a19fc6dd067e) (w 0xaac0bf4d6b9aae 0xcfa6b6c343068a 0xd1219fcc4d0a46 0x77400d4d6f8aea)) (q (w 0x5342584d7183e2 0x12c26b9c6b9029b 0x35d622c8af795ee 0x21ea0c7c183031d) (w 0xa840bf487b86ce 0x35de1a28343015e 0x35e60ea81e50035 0x19a219fc549067d)))) (q (q (q (w 0x142c09e4d7b8f7a 0x2ef26bec9f70ada 0x178c36c4bbd8a8a 0x35566aa8c4c9aff) (w 0x357a6c0c0b30afd 0x18741eb4d5f8632 0x167c6614d838706 0x361602a83b89987)) (q (w 0x361e311845307bd 0xf726c4c0410245 0x362e03583830c42 0x7546448363091d) (w 0x48c16d8cb30086 0x79c0de8c869b1b 0x17c02082db03aa 0x148c56141bd80d6))) (q (q (w 0x321c019848e9b1f 0x2bde35c8af69b23 0x364e5278309108d 0x324e2388c9301b5) (w 0x324c3db82031ab5 0xb740e181f103ba 0xc643038af7149e 0x356c57b8d929ab7)) (q (w 0xc7c4804af78632 0x35d4291847e9ab7 0x215442d831f06e2 0xea41d28af71ab6) (w 0xc644808d9295ef 0x21545af885a9aeb 0x70c6ba831f1202 0x2bde57b86ad05ba))))) (q (q (q (q (w 0x212a6b0cd6105b9 0x2bde57b8d759a06 0x364e0f881dd0f81 0x2bdc6ba8d5b1a95) (w 0x45c25983a909e2 0x356c4274af785ea 0x139c6ad88569a97 0x139c44c4d4b9a96)) (q (w 0x2bde57b8d4b1122 0x352e527830910e9 0x21d26b9c6ad1ae5 0x352c1a182a5149e) (w 0x70c2918d529a97 0x352c47a8d9585ba 0xe9446089451ae6 0x23ac47184e7063e))) (q (q (w 0x12cc57b885d113e 0x2d8c57bc2f5022e 0x8043c14d4b9aea 0x352c5b8889e9ae7) (w 0x171a57bcaf70a92 0xaac3924d4b95f2 0x1b6c3cd83470e02 0x354c2d085210aea)) (q (w 0x15342a283710b8e 0x365e2bb83469aeb 0x12c4571804506cd 0x2b9a571c6c11926) (w 0x1b1c1fa86390722 0xd9435d80db0a2a 0x1b6c3308ae30946 0x1b042d68b710a82)))) (q (q (q (w 0x21ba251c11709ce 0x7c40ee84a30612 0x21b2184ca4f05ba 0x293c1a182a5189a) (w 0xdc443344a38612 0x35d45b8451590e6 0x21cc3ed886910ce 0x32c2404ae399fa)) (q (w 0x2b9e382845f05ca 0x4e401a850f1a6d 0x171a649c0770282 0x3cc1724d3786ee) (w 0xedc10e82e29aeb 0x313445c8b710aee 0xd0c191817b0e5a 0x139c67e8c45068a))) (w 0x6ccc5db0966 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8117522247922920652841),(3,1823976541990731780),(7,128657491853445),(10,1026919682362613907),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(44,5354813653491273922465216791248900),(45,14647039066893768007684),(46,9740205152083120300036),(49,574474001664461018863875989637),(51,7969898764533234868369),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,481942341511651369),(62,108312365498509),(64,60147896844955885601366041),(68,1783468337620189190),(69,4362567711),(73,14942214005766452543494),(80,9445602261633181343881),(81,95668988608679),(82,95668115996806),(96,105015240040582),(98,1153052362330144913),(106,14362566807),(116,6577365011),(121,10256777031044749778962),(126,86871620378770),(127,117658348617879),(128,117658348609682),(155,71334777610872353639850046),(161,4362567728),(166,74356870952116172817948737),(175,1026943871617933408),(191,237708063293524588112805756934),(199,783714856385847430),(212,3246811618302975180805),(214,8707732492637753811089),(216,8523620439),(217,517490372219237601657057779737),(220,8707917141872414662796),(222,534854479060395826285521346697),(240,8707655931444424056965),(249,579421832369809290518511001762),(251,1026937276964839561),(261,10847144907794660253730),(265,95668787273890),(266,126455515504802),(282,8560118005452542083217),(288,4026916909),(289,55528491655203),(290,1346637318593495086),(291,7449960530),(293,391859901389021204),(295,127008962420909),(306,1062975419295498403),(307,98531291685284252786163750),(308,69217681669002059599462444),(331,9445881511203122495656),(342,240183944073206741898822287366),(345,436899747295649815),(346,869292046204256390),(352,125906430894124),(354,1153052360249286801),(355,6107603004),(363,869294245831581860),(385,269898132273188612243697418258),(388,1557188345161633643803128594336191648945971799523110404157),(394,32946549349754469268029463),(401,572010483352567839),(406,8523079703),(415,4685909892270431838273),(425,8449568168490229342342),(433,887298196832829572),(434,109412279795844),(435,950348591616016516),(436,1022406185653944452),(441,3394597273063909392389),(445,15235195044),(448,30830781559927988446871556),(453,972894631258988677),(455,1026937276964864197),(456,954875284611965060),(457,1026932878649892996),(458,1108014716453175462),(461,179226167279687),(462,179227241021511),(463,179227241136199),(465,14362935495),(466,15436677319),(467,15436792007),(473,98531291680770756681695240),(484,74357535088955371766227094),(485,74357129229057803381031049),(499,127558718234797),(503,1824016129241759820),(504,860240859504279577),(507,118761685950660),(508,990909029164712117),(509,986377388634980484),(510,1058434982672908420),(512,128657491853447),(514,396363501889232916),(520,30224768970496094926585860),(523,1153052362061488304),(528,6346400623618463760516),(530,71334740861516989100040349),(531,7121298997547969519769),(536,3837206520499544596516),(537,990887036314665093),(538,13299659921938696804286468),(539,101167217844357),(545,1513254010118275088),(546,1513262256791060496),(550,262469585527588075253608267780),(555,1008921229187940496),(563,14647120165776485146642),(571,1153061708313116735),(579,8560320693827207323812),(593,12756486923564102810035229444802081988165401031244461405356073),(596,999917878962077846),(599,8301940162809621061767),(608,436896998114246681),(612,3726679202636424093716),(644,66498447125093785481117828),(646,9076793500193768792262),(650,8412616112100734443564),(660,633902075020948267349203140680),(669,123160135106716),(671,9445602261633785397393),(681,12913153249393756520478),(682,14462814860124271362078),(683,12913288357382577635358),(693,1008928926708973726),(694,1144037465621479582),(695,1144036915530088606),(724,554629177676250378731163729936),(725,14905446649199623692322),(751,61029808226375),(761,1071984270166769830),(763,8781690628810659405990),(793,32644834507276465109377092),(794,1044961020786155693),(802,138003206545613),(819,1648378493627318318),(820,1648386740300103726),(821,253977),(829,77380661420849021597499567),(830,9445881521098727104687),(831,1144045712696983726),(888,1153061708313116862),(889,109962438172777),(896,499956736397221924),(897,1751958535203831884),(898,1769933346462285828),(899,9445795942809665667199),(900,27202085455049002116497412),(901,1787947744971767812),(902,1805962143481249796),(903,1806001730732277836),(904,14610172612439680614406),(905,262474119626695481120495026180),(906,15089787958356128956422),(909,1472695771055833092),(910,3350793),(911,753709),(912,131402915176610),(913,14351918195407746891782),(914,14462598659850004201478),(915,14757800630218742456338),(916,14794640053176776130566),(917,15052948535398095282194),(918,3763523139640452431888),(919,3252501),(921,468429893160771625),(923,3252503),(925,3350807),(926,3186971),(927,3219739),(928,1153027619828375712),(930,3350811),(932,990904631185113245),(934,77380034168492421826535621),(936,3252517),(937,218258830065735),(938,3350821),(940,3252519),(941,3219755),(942,31132717875940264524455961),(943,2150158261098418866108090116431890),(945,3350827),(949,69826371133527),(950,3286111874179291240596150509764612),(951,633902378359595112902865731625),(952,3252549),(953,3285317),(956,3252551),(957,3285319),(958,3318087),(960,32947139744651717431099436),(961,4095654622005155168302),(962,1783483732595425356),(963,32040076413534074370113612),(964,14499618279578013556770),(965,1837526928123871308),(967,3246847647099859902472),(969,3318097),(971,15053020601789300105250),(972,3219821),(973,1769972933713313868),(974,77078097811945552831226054),(975,8560320693277451428004),(976,35738289045549),(980,3318111),(981,89070240825423),(982,38387305919409498479984711),(983,3285359),(984,9261373532570748764310),(985,70730204146716229030150216),(986,77078097838972098397413542),(987,774708206148550700),(988,97318121750662),(989,25994561772635407880601604),(992,756693807639068712),(993,1144003375592931454),(996,1026909785281298532),(997,89070912028804),(998,1035916984536039526),(1002,963859390498111574),(1011,954852191243370580),(1012,15436439719),(1013,2109625640120602663034315274764292),(1015,436900846807654432),(1017,98966919331972),(1019,9445881521099733590183),(1035,729666712316706840),(1038,7342272564081059201032),(1049,864780198695960640),(1051,25993307227399711860244484),(1052,128657491853468),(1062,631419546219453162339865665670),(1065,69219342056131922356371597),(1074,65893098789592479042961548),(1077,1031445275377049801),(1085,8117526748223073468548),(1088,8560230603689764896913),(1095,1053962173800874068),(1098,609136323243927384943985213586),(1105,120960574849203),(1106,7896021705798877626412),(1107,6778667043),(1108,7181475922),(1109,130306423800013),(1110,7416383839136856023180),(1111,619044377030187124733630783666),(1112,67103352950441143751065734),(1113,109961364119641),(1115,720662812335161484),(1123,8560329707623531749549),(1125,1013405584475791494),(1127,633902376256387104910263689350),(1129,8597173647378755453093),(1131,1012664271464551554390421651462),(1133,106114751643782),(1149,8449599696438547857609),(1150,117657945514073),(1151,123159665246297),(1152,6912720937),(1153,53330676514847),(1154,97318390186118),(1155,69218973125745250625945734),(1156,193133457167108237248782532614),(1157,884801),(1158,9445602257235738886297),(1159,1841990940500213764),(1160,123158725328985),(1161,1941564),(1162,262470492037476315198321115140),(1163,77077212341178725563400278),(1164,23575566291156192439959556),(1165,1026915284316102803),(1166,77379960349964539169898641),(1167,3984965149814423920681),(1168,486445391383207977),(1169,9445602264933125718185),(1170,959382182841319577),(1171,125907034874025),(1172,436884902144081945),(1173,1153051262549884977),(1174,1044961022799421613),(1175,35738289143853),(1176,56631627194404),(1177,15905554492),(1178,9408852909017017884806),(1179,1153027620231028896),(1180,1148524020670529670),(1181,117661167190105),(1182,1810540),(1183,14831943740),(1184,193140408490553001469529890820),(1185,9445602264932320272537),(1186,126457260343401),(1187,120960776315027),(1188,9076798002144061595846),(1189,1144024266716463193),(1190,9445777926758532939921),(1191,495453140528414761),(1192,75566055071195379099230367),(1193,120960776315059),(1194,14966317166),(1195,10403119255),(1196,56628070391844),(1197,12349513875),(1198,9076770979996407218326),(1199,869292046472691846),(1200,1013428677710069917),(1201,65289927305007552445276183),(1202,262470492037476321796196270086),(1203,1040478),(1204,9224480051569819533475),(1205,9445804950007913652393),(1206,8449514108801221181593),(1207,833265447134036008),(1208,7859218300090709098632),(1209,128106594992228),(1210,9445804952208547520681),(1211,9445881518899972595902),(1212,959364587500781715),(1213,56630687637529),(1214,954858789118541908),(1215,1022438076189417668),(1216,101716168220736),(1217,8412530542063915925548),(1218,69218419556783805007446152),(1219,97318120980524),(1220,7121258459103539544200),(1221,9408839395470833500310),(1222,584377824689863854081204355237),(1223,77380624464303882124443856),(1224,486447590608248900),(1225,8707908163813036957892),(1226,574473094970082794893887996036),(1227,120960977666261),(1228,125906430894243),(1229,101167217844387),(1230,3984965149813551734820),(1231,50583374045204),(1232,574469467638996418572978274436),(1233,56631627382820),(1234,8560320698775009566884),(1235,8486529200179114410020),(1236,118761551593619),(1237,6778486829),(1238,8523368657784919367830),(1239,8560118012050081652872),(1240,8523726913),(1241,101167217877155),(1242,12148121763),(1243,1062977070912282820),(1244,9408812373323179147414),(1245,8560118009301034098824),(1246,77077323026163812831330438),(1247,124809335472341),(1248,7859218286896569565320),(1249,7121271961105254760584),(1250,1022374296796299300),(1251,69825498636350),(1252,120960776331477),(1253,436897548071370772),(1254,77380661308241986201305238),(1255,139650862153791),(1256,9445881521098324631742),(1257,58035117842071987956777024),(1258,869299194036560032),(1259,7416419876731041923208),(1260,1031425481885761705),(1261,8264871011734195830873),(1262,1062977070777532579),(1263,8523395679382683590806),(1264,1044961020786090148),(1265,1044961020786090153),(1266,8560320691627378450601),(1267,8707908163813708046537),(1268,70124745022643749386526856),(1269,117112082825309),(1270,1040406),(1271,725165861937872960),(1272,9445881511201578803369),(1273,3837319124235667931153),(1274,51682885672982),(1275,139653010940059),(1276,499958389490360388),(1277,212935963733464875089856086020),(1278,59380540940324),(1279,1076457628526428294),(1280,633902378359527612239668691078),(1281,869290396399935622),(1282,9445881511203122495678),(1283,8560248627436069265541),(1284,8707921674611717644457),(1285,129208187396292),(1286,972894631594893445),(1287,88515048620092),(1288,1108014716520554694),(1289,9224480051571229081778),(1290,8560320698775009304709),(1291,1040457422299799716),(1292,8449599696438547857613),(1293,9445602264932320223377),(1294,463910896545333256),(1295,463926290177925156),(1296,7),(1297,69823915520289693616095396),(1298,1040457422434017446),(1299,8560320698774203957381),(1300,33249297426088779860983830),(1301,385065),(1302,3837138964855463813125),(1303,8449626716386507464867),(1304,9445795929614049476777),(1305,8707903660214080315556),(1306,8117549265122504188050),(1307,3246955742287815188500),(1308,3136275277845557878804),(1309,31435797948646748888268820),(1310,3726638667490998689812),(1311,77380661308242536896708760),(1312,29319956425911907836411924),(1313,486445941273698372),(1314,414379550068875332),(1315,53330676514841),(1316,6912745513),(1317,129757876101284),(1318,74357571995958167096451285),(1319,125906229543085),(1320,1031430429688086697),(1321,125909249663177),(1322,23575750736076182955098116),(1323,532518),(1324,122610177499282),(1325,292766964148150304),(1326,495453140528439366),(1327,1153051260939010159),(1328,9445881489759491326086),(1329,463926292795432998),(1330,5838979097),(1331,9076766473646993752159),(1332,486445391383535689),(1333,633895425966095133300089233584),(1334,436897548071485460),(1335,255045572327589054522597621764),(1336,574474001664461016664517189785),(1337,7969952814327645249700),(1338,71939609662749817773015190),(1339,972894630655205540),(1340,7969952822025367642249),(1341,753729),(1342,31435650374687562276151304),(1343,120960709206217),(1344,1112510068736827588),(1345,106115020169380),(1346,8265132254051312369816),(1347,1148545463832297670),(1348,396330512446283784),(1349,70125113957525223174881433),(1350,1564710),(1351,436899197540294726),(1352,1144045712361414830),(1353,140203236565190),(1354,9076798002144061571095),(1355,129207650459860),(1356,396364601669238806),(1357,999917878962077719),(1358,129208187396260),(1359,129207985578148),(1360,7895936130260004798553),(1361,990910679707459780),(1362,12818636841),(1363,106115020202153),(1364,423386749323616326),(1365,8560284664479895593158),(1366,7099155351487940967603626408411166),(1367,16040058942),(1368,16040583295),(1369,1026941124987101316),(1370,1062975419295539364),(1371,1810492),(1372,1564839),(1373,9076798002144061104275),(1374,3837377677628765667349),(1375,59930162380869),(1376,75566645439072129009426595),(1377,50583374045252),(1378,8560262142083443769353),(1379,9445804951657180954797),(1380,9445881512850846253229),(1381,1153027620231053345),(1382,9445881510651823202480),(1383,1004356049123803168),(1384,123155503587413),(1385,1941596),(1386,69218936178207301413707815),(1387,8523395679932774949014),(1388,17047216273),(1389,633902377916810274564417790120),(1390,193137990638882247014325813254),(1391,8191322758108935512214),(1392,441375855978250275),(1393,2542557207107005804488164737978107489681743908),(1394,9408902454662783312048),(1395,973048679419169829570079670276),(1396,1148524020603682976),(1397,257522056942901639629253148693),(1398,314468810017979606454432301062),(1399,1153052361323290800),(1400,1153061708850094270),(1401,7969898764534040232089),(1402,117657945448533),(1403,345765104640349376485311438165101106946145),(1404,12148162597),(1405,77380661164109754017226886),(1406,609131789255712101704511185042),(1407,7248552021),(1408,9445881507354093740233),(1409,31435797948646749693878342),(1410,468430988847120392),(1411,30528623955072464741277704),(1412,15905595477),(1413,752161617890566214),(1414,5838782489),(1415,990887036516016273),(1416,71635348849802178288959628),(1417,423386749323591705),(1418,51682885672985),(1419,8781695141208057897161),(1420,77380661308244735987212448),(1421,495453140528439334),(1422,9408947490659057287334),(1423,262472608284899501993025994758),(1424,1148547663124029610),(1425,554626153516774707917492453380),(1426,138003475005653),(1427,1148547113166889158),(1428,70126147164364328548991108),(1429,468399103009906696),(1430,23575566291153443996434436),(1431,1783474932475453458),(1432,77380661420849011664527385),(1433,95668787273893),(1434,4685824298034827231236),(1435,35738289020969),(1436,1053962173263740972),(1437,274836592991787141226437853188),(1438,9076870068535266271430),(1439,2251609936497372893389286937853958),(1440,1053962173263904832),(1441,128657491853492),(1442,414379549934166035),(1443,46730989215763),(1444,3837107435809445978117),(1445,3579064689608527872017),(1446,314468810091802611546289471494),(1447,6494037635399687618700),(1448,6494037635400023122053),(1449,8560176560494236450949),(1450,463926291855884326),(1451,56631627399209),(1452,30830265051100522454581254),(1453,314468810091802614296880726022),(1454,15053020599040051159118),(1455,463926292661215268),(1456,117112081981509),(1457,69825498636353),(1458,32039854998555396720361488),(1459,2576128490155799620173544684650502),(1460,40878588658345829868817308748528033828),(1461,1062976521022054601),(1462,436899197540278292),(1463,1053962173263708200),(1464,8523595841),(1465,101167217877125),(1466,9076843046387409870887),(1467,1031445275444158665),(1468,980477830959744093445263982598),(1469,8523620383),(1470,1040463),(1471,28713242729567288920424452),(1472,237708063957665923211175526406),(1473,8523096095),(1474,4095668132804037279793),(1475,436884902009708561),(1476,2150175605558407404425704022343686),(1477,292768063391211537),(1478,1153061708850094302),(1479,14462679751585358856222),(1480,35738154688537),(1481,797194311400996900),(1482,866587045224714681586307809300),(1483,477900472245684983484025339991),(1484,14610298741271021862988),(1485,1783483733065187388),(1486,6510305340),(1487,1328580582979977220),(1488,973052910733338980513516994580),(1489,3837233542096906035205),(1490,4021804587618616844308),(1491,53332220174368),(1492,75566940325728392431321220),(1493,3246811622151467204613),(1494,864790645533081752),(1495,831925026245498467605738160144),(1496,135804183290052),(1497,257522661737807797677067673625),(1498,3579082731499056005151),(1499,48380659310599),(1500,468430990793293859),(1501,257518126863896567632514719752),(1502,4685909893919766388768),(1503,3837251552646923583513),(1504,69823149514799),(1505,14499523666597409628166),(1506,69823350808617),(1507,8264956587270854148140),(1508,468400752277372933),(1509,3246910701343672049684),(1510,486445941138989091),(1511,973047470382440046575881355270),(1512,14462819353826145992710),(1513,463918596079820825),(1514,8560329707622390669481),(1515,18112780188792231515967891750195871748),(1516,436900846605959193),(1517,9445746397716005068960),(1518,9445746397716005101728),(1519,3837125451857222836232),(1520,3246910701343672049672),(1521,609131789255712050024175910950),(1522,253974),(1523,1108004270019068039),(1524,31435871762646292033486886),(1525,414381199403425860),(1526,468430989316923400),(1527,468400752277348360),(1528,3246811624900246290452),(1529,3837377657284981891077),(1530,396364598044991496),(1531,2877971321217253244932),(1532,468400752545832995),(1533,982955825034992034229461860358),(1534,35737148137504),(1535,1148542164492017842),(1536,311992929939422362203222278174),(1537,564532698138107373520033136656),(1538,7181140013),(1539,9445804952208480247977),(1540,1062976521022021796),(1541,250093812170447533423001124868),(1542,3837107435809445978133),(1543,53332488683599),(1544,139649519812630),(1545,31435318297265438485454873),(1546,3800452665933491224649),(1547,4685950432364129370188),(1548,75566055071195379098968221),(1549,116561655046169),(1550,436897544447139848),(1551,3984965149814424313941),(1552,495453140528185385),(1553,8449473576404843298968),(1554,436900846807162889),(1555,292766963879583761),(1556,1153061709118496927),(1557,628911625031406149845175746576),(1558,990910679573143685),(1559,1153061699789250623),(1560,12148048019),(1561,127008962355369),(1562,1040494),(1563,8523427204579470934178),(1564,1148544913740734662),(1565,1108014716520554662),(1566,8523169818),(1567,14905257468874591666192),(1568,1031430429688012966),(1569,129208120172745),(1570,571992890830872617),(1571,31435797948646747076198405),(1572,3578961117263801163801),(1573,9445881513402145833161),(1574,6510256188),(1575,4362444841),(1576,4021845120015263219732),(1577,56629009915926),(1578,972878685253345416),(1579,32644834507274265884655636),(1580,7181475900),(1581,106115020243097),(1582,106115020038291),(1583,3578997135614587117588),(1584,9445881518899301408958),(1585,990909029500354713),(1586,74357719596934553291792550),(1587,3578997148809330630676),(1588,1825610001715342877975810974810118),(1589,70125113957525223174865049),(1590,9408879927316784357544),(1591,7084364974254185283648),(1592,118479416232120429242875910),(1593,1148555360443310255),(1594,9224480048271284650147),(1595,6778527789),(1596,9371761233896812986494),(1597,70126146975193350909526149),(1598,69825901084719),(1599,69825901109295),(1600,12081004605),(1601,70124486732196270763475077),(1602,101167217803411),(1603,8412688192243150422148),(1604,7785341243557791547526),(1605,7859263336088862007430),(1606,633902378359595186578265948374),(1607,1053968771273293926),(1608,77380034150473625203245217),(1609,554661217051602066314928128133),(1610,2150185509078721673959301611405318),(1611,31435650374687562141933576),(1612,1783480984286117948),(1613,3579082729848782200849),(1614,9076870068535265927331),(1615,9076798002144061472947),(1616,574464631308560197744541761668),(1617,7268485587786690797638),(1618,3726638666391285735444),(1619,1112518865903722660),(1620,1144042962843959422),(1621,8634058123378244501636),(1622,1031443076219551945),(1623,900812295256481924),(1624,65289890294399977332555912),(1625,828761849185247365),(1626,574473698252207308013107953800),(1627,130857454854279),(1628,1031449123533430937),(1629,71335072974976157388144792),(1630,1053968221517553861),(1631,250093207264734787054222835718),(1632,55531847393340),(1633,56631627194409),(1634,12349513891),(1635,129204965777545),(1636,1941725),(1637,1810477),(1638,831925026319303464896424378384),(1639,13540261456164526620678),(1640,3579064689608527888401),(1641,8523595823),(1642,99517749108905),(1643,6510256173),(1644,7248511021),(1645,1148547112495489214),(1646,990909029164687524),(1647,125906229543075),(1648,486444290798067732),(1649,8449401512213265809544),(1650,9445876986159327084689),(1651,74357424408490929508909206),(1652,1148553159608115375),(1653,12349513765),(1654,31435797948646747076239365),(1655,1040422),(1656,8117486221324723634308),(1657,31435650374687562276347921),(1658,968391031631978653),(1659,1026937274548166740),(1660,59380138156092),(1661,2550341651),(1662,125357748199465),(1663,1153052362329686097),(1664,631417127297902764157481779286),(1665,8523669545),(1666,2150158270771006113733280071401478),(1667,15905333293),(1668,1053965472738410592),(1669,884781),(1670,1941549),(1671,77379554490086765215948960),(1672,17614096554156082083703030895683551238),(1673,2550308883),(1674,1031443076219551877),(1675,9224480046622352752787),(1676,70730720768154582065520804),(1677,1368191),(1678,990909030104375495),(1679,9408947492308324499622),(1680,905319193217540233),(1681,8634107672321068671133),(1682,1053967671761666148),(1683,534855083523274103454310801542),(1684,1053962173263577112),(1685,8523156962210663760006),(1686,9445881518900173824215),(1687,68916741670855888258769033),(1688,7711207445555250233352),(1689,869290396399902854),(1690,8707894651364685750405),(1691,3837377684775725465605),(1692,9408947493956786774206),(1693,5192928283521803664847668568522886),(1694,17282032968886920589289217169884839944),(1695,8671001163216125796516),(1696,31435318297265438485454865),(1697,4827797863492606607893446817030214),(1698,995348850271780896),(1699,140204578537635),(1700,807168341448910074680627986440),(1701,6678523052597913075780),(1702,4624924244112600568749783971676329),(1703,900812295524974729),(1704,495233748711197223085636001942),(1705,257522057127387096415266742308),(1706,810742497436934209),(1707,6510256193),(1708,572010485231632417),(1709,69825901109289),(1710,529890325310296066335707725865),(1711,963886877013450817),(1712,8449473576405178662976),(1713,860275500295274636),(1714,8707642415697001283718),(1715,900805694293991495),(1716,14610109554898071912464),(1717,116560312934465),(1718,15952318138319020976258692068065607686),(1719,3579096243395906486332),(1720,8449617691592382103648),(1721,33551602663466231138689063),(1722,10256777048637338484754),(1723,1947304460244021115265403127529478),(1724,8264956589474239889504),(1725,1765480330611736622),(1726,9371954918367268421789),(1727,572013783833698343),(1728,3579091737046426058769),(1729,8449581680390435315910),(1730,31435318297265438351237137),(1731,7969898772230621503624),(1732,972878684850667655),(1733,69218973125754597615673497),(1734,4381527892462762608930990872215688),(1735,53332153114692),(1736,8412688192243150422181),(1737,8449424029661579591720),(1738,448188095257658194737928773705),(1739,3579096236798836719664),(1740,21102972469318365162614824757667151776032647249961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480750,get4 s2480750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cdc3ea80c91ae9 0xb7438889b503d6 0xd140b98d5d188a 0x366446487f9170e) (w 0xbd425181030616 0x324c43644a395ee 0xb4c6ab87e7166e 0xb5408d811905a2)) (q (w 0x2dc46cb83b88237 0xb8c571821b0432 0x86667e851510ce 0x1ae435683650299) (w 0x128a0a6c2d105a6 0x46e18c82f50236 0x128e33081f90be5 0x46a571c1eb05b9))) (q (q (w 0x313208dc31f138e 0xc7c57b82f50612 0x82a184c11b10aa 0x1e1436d82850eb2) (w 0x146c2d085a305c6 0x17246a985c7081e 0x216c3048af906e2 0x176c4288855063e)) (q (w 0xbd457b84b30612 0x46c42b84e7109e 0x27e45ad83b08613 0x17ec308885b06e2) (w 0xa1425885f1072e 0x2dc436d85410cc2 0x1adc35c82e303f2 0x139c360884f0612)))) (q (q (q (w 0x2bdc08b84b310ae 0x46c42a831f0fae 0xc0208dc31f138e 0x35760948309861a) (w 0x293c23880db10c6 0x35cc36d4d759ac2 0x354c290851b05c6 0x2272290c1cb00e6)) (q (w 0x225c2598d751b2a 0x2d726b9c3290c1e 0x31c40748ae70c5e 0xe5c67987151232) (w 0x7e40fe86610bf2 0x28ac5bd801d0db6 0xb44419832919de 0x183c6b986b705a6))) (q (q (w 0x45c27386c11122 0x12cc44b87e31126 0x2d760578d8095cf 0x2b9c6b9c1b11131) (w 0xbd457b811b1096 0xbd60fc82e28237 0x198425886b50bf2 0xc7c36e86db0a82)) (q (w 0x8741a14ae78d82 0xdc41da8cef0616 0xe5c3088af791de 0x356c478831f15ce) (w 0x12cc46f88bd0c1e 0x2b9e27888591136 0x15043308b3d0961 0x2cf636086dd0db6))))) (q (q (q (q (w 0x1b042d68d1b0be1 0xe5c36d866115ee 0x23c418f8ae7167a 0x237c45e860f1ab6) (w 0x13c442c889b0966 0x17bc0db872095cf 0x103c2e447218bea 0x2cf618f82e295ef)) (q (w 0x2cf4100830b1ad9 0x233436e8551167b 0x216444d831f0ffa 0x2b9c2738d1b91ce) (w 0x45e081811b022e 0xe4208dc9011115 0x1cc40704ae783de 0x73422f80e18e1a))) (q (q (w 0x354c264847f038e 0x2b9c4db470d86e2 0x1e043088a4b0806 0x19042a286291112) (w 0x2bfc36e86db0e1a 0x355443e82570a46 0x12cc08187df10fe 0x183c43e411b8236)) (q (w 0x15dc36e411b8236 0xed41d8821d068e 0x15de64d82b30e5a 0x221208dc11b1105) (w 0x1c6c1ce4ae7938e 0x46c2738ae69aab 0x139c4e388988237 0x46e08d887895cf)))) (q (q (q (w 0x7c40f58b370431 0xb7c17280e5029a 0x7ac436414d85b2 0xb7c16887e7166e) (w 0x13c40a6895b05b2 0x2cdc452414d8966 0xb6416f82d10faa 0x53427389c712b6)) (q (w 0x53618c81170236 0x7ac44e852110c5 0xb44480883303e2 0x183c16f895b05b2) (w 0x86457388908433 0x53444b81170236 0x215208dc3290966 0x46c425814d9aae))) (q (q (w 0x2cdc0f588708237 0x256c16c82d10036 0xc7c08b888705be 0x45e08d889b10b2) (w 0x221208dc0310725 0x13c65b1821989c2 0xc2c5158b87197d 0x93c4748b710a9a)) (q (w 0x24044758b3710de 0xc7c27088c90ff2 0x215a278c4f116c6 0x13c627084f116c6) (w 0x45c2708d73022e 0x40c08b84e11a36 0xec01e82e8822f 0x210c12788408a43)))))) (q (q (q (q (q (w 0x20d430789010e1a 0x2cdc41e882d09ce 0x20ec18f8523067e 0x12cc081882f0fa6) (w 0x5cc46b433f822e 0x45c19f882a82e7 0x45c41f81171062 0x80c531433f89e2)) (q (w 0x45c19f883089e3 0x327a08bc117107e 0x1c043c1433f8d5a 0x7740f887cc914b) (w 0xaac10e8d3c91af 0x2b9e2ba8573068e 0x2b5c5b1c0e505c9 0x1ae454a82e4993f))) (q (q (w 0x32fe6ad88e2952b 0x15dc1b788a91699 0xc7c171820115ce 0x326c25584590a9a) (w 0xb941008ae701ca 0x150424a831f05c6 0x293c436436f8a9a 0x2dc42a08a95166e)) (q (w 0xdba2bbc6c1063e 0x150464f88b909aa 0x15dc67b88e10dba 0x1fd465f85db0d82) (w 0x35ac18f81171aae 0x15de0e68d3686df 0x22a64ca803307b9 0x12a44cac3970bd1)))) (q (q (q (w 0x18041018c5301ca 0x1ab454a4ae78b3e 0x5ec1548346952b 0x5361b7814c9937) (w 0x357a1b7c09700fd 0x340c44f414d829a 0x11c407b88b1135a 0x358443c4cbf8fca)) (q (w 0x152444c8a95197e 0x1cb268dc6dd0a82 0xec41dc80551456 0x224438683710ae6) (w 0x2264573889f193e 0x1b742a0854d0a92 0x40c68d889d0c16 0x2b9e44b84cb0fc6))) (q (q (w 0x2b9a58dc2031635 0x53442581170652 0xb9c1cb8a9a829b 0x2a6e10186050bd6) (w 0x3ca386c60d0e19 0x2dc2573c45b08be 0x346e18f86cf1ade 0x346a69bc51914f5)) (q (w 0x2d8c4d64d1b8616 0xb944b186dc9a7b 0x1f1c21f871492c7 0x1fa21fc6670f06) (w 0x327c6c84d5f883a 0x24046b082dd113e 0x1b742a08cbf152a 0x212c43c832908d2))))) (q (q (q (q (w 0x346c0a681171ae6 0x181c1cc8be8829b 0x7641b244bd897a 0x2d8c16e84a903d6) (w 0x23c43608abb152a 0x21c436e85411ab6 0x2cf254ac31f166e 0x1b742a887fd0206)) (q (w 0x2a5447388cd063e 0x226c42c8117110e 0x12440e4117829a 0x1b7a0a6c2390bea) (w 0x276236fc42f085a 0xbc416c481d85e2 0x256c21b883293b3 0x6ac10544379336))) (q (q (w 0x132c3048d52952b 0x29762fe8a5c967b 0x2925b1c30f1899 0x35325f4c06718aa) (w 0x363423682db03ce 0x18244fc41bd837a 0x327e68d887898ab 0x327c68d82f1086d)) (q (w 0x5140bf4437822e 0x256c6bc82de828b 0x32fe44382f1193f 0xb6a21bc437022e) (w 0x1ddc1ce4d1b8d6e 0x15602a89189a9b 0x123a6a6cd4d1531 0xe0c53b835386a6)))) (q (q (q (w 0xe0c1a98a169aa7 0x256c63c82de86a7 0xb7a6adc2f118f3 0xa8c6154d6b83e2) (w 0x23cc6ab88e49adb 0x2e226b7c4371142 0x35ce4818c051a22 0x35b26bac3850f85)) (q (w 0x2e246ad885f170e 0x10dc53d88a0970f 0x30141528b8894f7 0x228c1c687c29adb) (w 0x7b45278c3105a2 0x356c42f8d6d10ee 0x35b618588d91012 0x23dc4818c59170d))) (q (q (w 0x1464292851d1ada 0x35bc446830b14f6 0x23cc45088d91012 0x34145c44437886e) (w 0x2b4440f49039206 0x102c57b4a7b89b2 0x2e1e2a286dc95ef 0x1c66382871900b9)) (q (w 0x2e2622e845f0259 0x103c314851f0b51 0x309661281108b53 0x1e52682cc051a21) (w 0xebc221805d0e3a 0x160408980ad080a 0x33321d7c4cd090a 0x101638a8b4d0f2a))))))) (q (q (q (q (q (q (w 0x1eda266c2950cfd 0x8fc183479585a6 0x344614a81b8999b 0x1b2a6b6c6490d95) (w 0x183c1164d6f8c86 0x19643504d7980ae 0x2eae06f8baa9b03 0x27726c6c0310721)) (q (w 0x2dd436d49dd83ba 0x16a43664b7599de 0x1b3c5c88c45184e 0x208c18c86db0616) (w 0xcec36a84371aae 0x2bc13f89088b53 0xc2c5c88343068a 0xc643fe88cd0db6))) (q (q (w 0xcec2d484371046 0x34122d4cd570daa 0x1e841a282a102de 0xc3c36785270a3e) (w 0x10dc41187fd119a 0x16a46ab86d50676 0x7643e0416f8632 0x1eda2d4c84703d6)) (q (w 0x16a40ef81d503ca 0x2e460f38d928b53 0x3052613c5a512c9 0x2d4a622c45b096e) (w 0x7b416f4b53996a 0x364e02b822a996b 0x5fa6cac5050f05 0xa143c1417f8292)))) (q (q (q (w 0x366614e86989b2f 0x1ece00b800f0f65 0x82a25bc4b71479 0x168c171879b0eae) (w 0x1d1a3abc5c31322 0x1a5a39ec12d0e7a 0x19545a147478c82 0x149c6b64a3d8cba)) (q (w 0x32d665a88749adb 0x46a051c2910145 0xbbc16f411b883a 0x347e35e8d1e8523) (w 0x34b24bbc6bd12ed 0x1afc69c4d2d8d7e 0x29ee2b88a7a9a73 0x231a517c5b1145d))) (q (q (w 0x18545ea48c78c22 0x32ce1788cb297ab 0x28326c3c0691b0d 0xfc5ac4d9b89da) (w 0x298637c8a6096b3 0x29c2031c61b00c5 0x1afc3da4a7189ce 0x2c6e3008b1a8f6b)) (q (w 0x3542001c2170005 0xbc40de416582ca 0x10fe217843e837b 0x35ca5d9c60d1765) (w 0xc3c6824d51861e 0x101660784049a0b 0x2672538c61b14e1 0xa84682499d8c12))))) (q (q (q (q (w 0xd0c057817e9a0b 0x52c172417f868a 0x36764cd87ca9ae7 0xb4c6cfc5a905bd) (w 0x2ea24ecc9d905e2 0x33325d4c00f0032 0x19242e14ccd8252 0xfc01e85e89b43)) (q (w 0xc0e20783029b47 0x321e035805f190d 0xd8a02ac04f00a9 0xe342494da58066) (w 0x36a6310879e9b4f 0x3b436d84a305d1 0x128e08d814085d3 0x1b626d5c6d70bcd))) (q (q (w 0xe41db4dad95da 0x1d143954039807e 0x195c2e84daf825a 0x1c8c3c684449b63) (w 0x1934323878a888b 0x301420787869b67 0x36ca6dac6cd0d9e 0x14dc2484db38a3a)) (q (w 0x103c27e8b849b6f 0x17625c2c6cd0d9e 0x255c28b4db98cae 0xc40a049578962) (w 0x1b4015879e9b77 0xe0c1ee83d7017e 0xf7629387808057 0xb94104820714a9)))) (q (q (q (w 0x2e3c60b4dbd85c6 0x26ba5c7cb7d0f36 0x5bc40f49af80d6 0x5be36a833b086e) (w 0x36fe0088009102d 0x1a7a6e0c27f02fd 0x147c5f54dc38c46 0x1b6c6e0834297d7)) (q (w 0x15c429086df0dba 0x5be18c816f0616 0x1b7e44583a11109 0x26be1788623135d) (w 0x174a6dcc37f1b71 0x10746c6498d931a 0x1dc0f58d649b1b 0x2f5c2e14d658012))) (q (q (w 0x2f5e5f58c0b0b8e 0x1b2a6e0c1d505b9 0x31a6e2c6a50b76 0x302c2e340c780d2) (w 0x37262a08b149b8f 0x259429386490da5 0x1b4a6e5c2c718b2 0x373629386d38c9a)) (q (w 0xb723fcc7f912c9 0x183c6c94dcf83e2 0x374e0bc8ba69ba3 0xb62063c7b9018d) (w 0x335666a8dd585f2 0x23226ebc6730de9 0x376e2158dd99552 0x1a9c35889cd19cd)))))) (q (q (q (q (q (w 0x19dc46549cd8abe 0x112c29a86f10b2e 0x19cc02189cc9197 0x1bdc2af86f11196) (w 0x339e4d5885a9197 0x2f2a3fcc8c90ff1 0x10b46ed4bcb828e 0x2ea600b8ba89bbb)) (q (w 0x2ea26efc45d0901 0x311443e4ba98802 0x9ac099813e988b 0x2f7629a8bdc84d7) (w 0x2ea6375866f1752 0x6bc31682590ebd 0xb1c36680e704f6 0xb8c18082ff0686))) (q (q (w 0x18b6189866b05ca 0x1d7e5ed84f50b29 0xa5edc31314c9 0x187434b4de1956e) (w 0x71c3824de38cae 0x1b3c1ee86cc9bcb 0xf76163859f0b4a 0x1bdc227855f1a1d)) (q (w 0x379e1e886a09a1f 0x1112580c6f71601 0xdb61da83b706da 0x255a6f4c5670ddd) (w 0xe924abc46f0aca 0x28c21e4c4b10792 0xe7454c4deb88a6 0x4c18787b69bdb)))) (q (q (q (w 0x16a26f7c0110012 0x37ce10b8df1861e 0x37d629a852d0801 0x30626fbc30b0c59) (w 0x1d40524c198ace 0x13743ce4df98372 0x37ee2b28cbc8f3b 0x37f629b852f1a11)) (q (w 0x27926d8ccbd1b61 0x137458c49e58c46 0x26415e8b509633 0x12320abc157034e) (w 0x16a215ec48f1a46 0xab44944b5192b6 0xc3c0bc83490552 0x1b142968956855b))) (q (q (w 0x2f74687888f074a 0x2e341a2883b02da 0x7e435f855f0f6a 0xc4c53282e311ba) (w 0x237c436830f0206 0x1fd446282ad1bee 0x1a825eecdf710da 0x1bdc46f4d238cae)) (q (w 0x21b43fa88c5055a 0x1ed25eecbdd1bee 0x5641d284551a56 0x293458c8b010b22) (w 0x1afc5f3879d171a 0x13742af84691316 0xc6c15087a08f3b 0x1e8627e849c8543))))) (q (q (q (q (w 0x21ba3dac313125d 0x1e7418587b517b6 0x334352479d97ba 0x262e18787b4925f) (w 0x262c438830b148d 0x291c438479d8f3a 0x291e36f887c9317 0x29362178ccf0cd1)) (q (w 0x262a58cc40b0b85 0xc2c3ce87b50dee 0x11a426e89608f6b 0x11a426f8d3c9317) (w 0x2f860a38be097bb 0x333e1cc86030bd1 0x2422695c4eb024d 0x22c1a1827904b2))) (q (q (w 0x4d212cc6cd05fe 0x145a484c46d08d6 0x1b0c5094d3d8d8a 0x37fe18689aa9427) (w 0x2b8c1b24e01913a 0x7c41b24e03936a 0x1242702ca1703ba 0x14bc69e4e078a16)) (q (w 0x17f43e44d3d88d6 0xc344314e098f9a 0x5c09a4e0b8616 0xb72706c6c50d86) (w 0x7741b34e0f8066 0x384e1888b369c23 0xdba70ac6570bad 0x4f40a08909005e)))) (q (q (q (w 0x385e274848c86df 0x50a708c1f11c21 0x292465a4e19854a 0x1af43904cb59c32) (w 0xc4c64d82589c33 0x211c42887d710b2 0x79c0f6830b196a 0x10c02089c29937)) (q (w 0x326c4ad8da51066 0x38640ee803309d6 0xe8c0f385cd0b96 0x4d22e5c4e107f2) (w 0x5044e1c13f0306 0x46c1c983f312b6 0xfe61fc80330b96 0x212a2e5c6730bf1))) (q (q (w 0x326e44e88630396 0x36221fcc3f905bd 0x32c40914cb58086 0x25c484813a9963) (w 0x46c65880710176 0x6f40198cb51c22 0x251c35c846905b6 0x2ee1fc8493091a)) (q (w 0x2a1a1fcc6bd0b95 0xb45a94d898c32 0x386610b87b496a7 0x38a70dc4eb12c1) (w 0x434088801f125e 0x360630f8d809c3b 0x27d424d80ef1aa9 0x127a6aac4b908b6)))))))) (q (q (q (q (q (q (q (w 0x24543bc80ef073a 0x116c6aa854f0f0a 0xffc32f4d558972 0x1af458e4e1f87e6) (w 0xbfc14086da963b 0x55c5d64e218656 0x1dc21981eb0282 0x388e2b18cda82af)) (q (w 0xd0a712c5490941 0x2e1636e86db170a 0x2372713c3190616 0x114c34f4e2992f6) (w 0x45e08b88a09c57 0x38b64ad89991065 0x1282717ccc310c5 0x3b45328a29185e))) (q (q (w 0x19cc58d889e985f 0x181c6c94e318cc2 0xdce06f83729b27 0xe740288bcf0eed) (w 0x80c100815316b2 0x2c541738a6503fa 0x127e076845b093e 0xe8a5e7c4df091d)) (q (w 0x5dc08844a5894a 0xca44b14e3380a6 0x86e10d8a9492c7 0x212c44f89211139) (w 0x28540eb8364952b 0x362e6d486211b16 0x32aa33dc6c30cf5 0x3ca655c38506fa)))) (q (q (q (w 0x3ce17382e3029e 0x11842268c951b41 0x105422b4da988c6 0x7c468d85d69c6b) (w 0x13c1db4d1b871a 0x2594392843b0e0a 0x3dc2564e3799e6 0x144c52c4e3988e2)) (q (w 0x7140e4891494b3 0x373416387849c77 0xb444b44e3d980a 0x123c1df8e3906c6) (w 0x351c2348d9b09c2 0x38e42b288331956 0x366c3f286bf1292 0x1384247837d077e))) (q (q (w 0x386c41843bf88d2 0xefe23483bf086e 0x9524b4c5ad1465 0x1dc13a82730512) (w 0xb444198c4d1c16 0xa2644d82dd05a6 0x28ce035861b0471 0x32b270dc4b91551)) (q (w 0x22644488e3f88d2 0x390625984bf09aa 0x70c4d689a3113d 0x26d44198c3101ee) (w 0x11a4247836b1b36 0xe8459384369b37 0x366c64d89a29c87 0xdac6558e43113e))))) (q (q (q (q (w 0x1234247852f077e 0x2264448889d08d2 0x12fc26a8e41102a 0x85c3f284b309b2) (w 0x38ba720c8790ae2 0x2274721889f1b36 0x123c2b88383077e 0x123429b852f1682)) (q (w 0xb9a1dfc87909c2 0x12b41018d9b81ca 0x227c1d281170d7e 0x45e2708571042e) (w 0x35940c780f9023d 0x382c3208b21049a 0x20cc01686cf0d96 0x10dc50982d305a2))) (q (q (w 0x1b0424785710fca 0x14bc5a083bf022e 0x138424685190a6e 0x28c1ca411790f2) (w 0x19042788273113e 0x227444883a31c16 0xc450686cf0d96 0xb444198da5071a)) (q (w 0x85c3f286ad05a6 0x2d0428c848f1132 0x63e24685370a5e 0x269a1dfc6bd1425) (w 0x10ec59f49a795f2 0xec42f5854b05c6 0xe6425e8cf3151e 0x80c4d383831122)))) (q (q (q (w 0x63c1df889f0c0a 0x14bc1b58b410c4e 0x224c246848f0a6e 0x226472088790fc6) (w 0xa1c0778e36831f 0x169c2d282e305ce 0x333c54785eb0a96 0x183c1018399097a)) (q (w 0x4642d684a2897b 0x1b1424880bb0d76 0x269e35e84ed0a5e 0x2ec20e81190281) (w 0x284e27685370922 0x3234051868f0c7d 0x16cc33c8b271a3e 0x2cfe35e8b410d86))) (q (q (w 0xb4408c8dbb1065 0x269c24880bb05a6 0x227c5098b3f0a5e 0x13b444883a3097a) (w 0x45c44c8437031e 0x15c410b87e31126 0x7d208bce4110f2 0xfe403d8079036e)) (q (w 0x14dc16e8d610282 0x11b435c86b50232 0x11ac59f85370176 0x15c423484370746) (w 0x2ee32585c880f3 0x26d444e8c9b10c6 0x124c419836b0712 0x2cfc29b80790716)))))) (q (q (q (q (q (w 0xe8c30784bd113e 0x85c3f188931122 0x15c421b846d08d6 0x11a444c8e4110f2) (w 0xdf46314079822e 0x192c365418f8a6e 0x380c44e88630717 0x85c3f28b3f06a6)) (q (w 0x10dc236846b0d72 0x45c23488790ae2 0x63e03c818f09da 0x1ae44da8ae31065) (w 0x358444e49a788da 0x14640c7889f1986 0x1e423686b918c6 0x21e408b89a710c6))) (q (q (w 0x326c30580ba831f 0x63c1b58383113a 0x45c03c89a710c6 0x21e203cc879042e) (w 0x85c03c86b91baa 0x1b2c5b085c88177 0x95c44e8c9b0c96 0x63e101872c822f)) (q (w 0x2eb40f882f91c59 0x1e405d860f022e 0x269e448821710f2 0x19044f3c61d13cd) (w 0x2d042d78a138d96 0x124428c85370a5e 0x182c08b4b3f8706 0x2ec4d38b3f113a)))) (q (q (q (w 0xf346f340bb842e 0x256a08bc48d0922 0x2eb40f5883305f2 0x1e405d8863136a) (w 0x2f5a03cc879042e 0x308a05dcd6d06e2 0x8b21e6c571086e 0x5dc02885810166)) (q (w 0x2d340b88bd8934f 0x10c259fc523080a 0x10c638086db04fa 0x2f5c2e089a7167e) (w 0x33b46b68d6f0176 0x2d141e6889d0c16 0x224c4508437102a 0x15c443c82170fc6))) (q (q (w 0x1e444b85230996 0x1e440858bae879b 0x7ec48a870b16da 0x269c5a28227045a) (w 0x2db44cf8c0083f7 0x132c2bc85810216 0x1e440da870a967f 0x9ec1148b3f0886)) (q (w 0x2d1404681fb04f2 0x6d62658523134e 0x1c8c3c98171175d 0x2cfa0fdc7650ed2) (w 0x9e6265858102e2 0x2db4391810b1769 0x9e42218b650f1a 0x6d40fd82af045a))))) (q (q (q (q (w 0x2f5c2dd85c1134e 0x148c265860b168a 0x1f8c449881513a6 0x95c03c8897042e) (w 0x6d61e686d510f2 0x324a0fdc61d07cd 0x1840f58d650306 0x9e64da88788307)) (q (w 0x5f4114805b0e95 0x16040a480af1232 0x38c434d84390af2 0x22620a4c29d1126) (w 0x24541cb83a1151e 0x7e40fe889f0be6 0x38c40a48227143e 0x20cc0648bd70b82))) (q (q (w 0x148c3f1889304f2 0x19040c18103079a 0x7ec44e860b0ae2 0x225c26588791122) (w 0x16c3df414980f2 0x1c0411486690156 0x11fa02dc203143e 0x16c0e385c10fd6)) (q (w 0x185c44f8b1b0406 0x7ec44e860b0292 0x132c3f181b50206 0x21e403c88970a46) (w 0x16e44883cd0daa 0x28ea0a4c1fb1139 0x132c1bb81cd15d6 0x182c03c88970a46)))) (q (q (q (w 0x5f4324805a82fb 0x224443c81490c86 0x52610b8bac80b7 0x324c1ff8a971385) (w 0x175c144802d00ee 0x293c4da86b71066 0x15c40f68c310292 0x52643c8079112e)) (q (w 0x148c26581030e19 0x33b45a280ba82fb 0x52444e817d102a 0x1f8c449805b0c1e) (w 0x1e444b85230996 0x98c6bc405b8c82 0x313444b414984c2 0x16e02d8e0b00f2))) (q (q (w 0x16c03c8aff112d 0x180c1cc8c2e80b7 0x5f61688dc080f3 0x60e3678db30d99) (w 0x6d63288657001d 0x323a13cc62d02dd 0x502144c6c50d86 0x91412443cd80ee)) (q (w 0x9121f3c1fd048b 0x7f418386db0c62 0x1f32122c32919de 0x16ee4ad89b316e6) (w 0x18b60f581d90f99 0x29403a8b110359 0x18b416e470d92be 0x33c28083028c5b))))))) (q (q (q (q (q (q (w 0xc0404586cd0d9e 0x22e185831305ca 0x262c421430391aa 0x21d46ff88f48e97) (w 0x235a3c8c1d903ba 0x1e4e47a82df12b6 0x365a3dfc6bf0dd9 0x21d23f5c6db1ade)) (q (w 0x1cb22ddc5bb1bfe 0x16ec3c948d784f6 0x343c49a8b008b77 0x24d626e8a3e8f27) (w 0x1bec2af89cd0ddd 0x1d2c47149c38d7e 0x209c26384d311d6 0x2e523a5c5bb05de))) (q (q (w 0x1ef43e28bc30f52 0x146436586290cce 0x6644c588e30006 0x1b7436d81fd1086) (w 0x20143358a2b19de 0xbb442e82ef104e 0x12543a585bb0ae2 0x29c0c7836c8f53)) (q (w 0xb8c07289c31272 0x238c3358a2b05ca 0x23044a2893500ae 0x1ea447c8793074a) (w 0x209c46a8807100a 0x15c4176885d05de 0x12543a586fd0b76 0xa24465884286db)))) (q (q (q (w 0xc4419488f913a2 0x29921b6c6fd06da 0x388c647474b8622 0x26f446d852d0a6a) (w 0x1bf4403819906ba 0x209c1b688eb0e96 0x23e442185bb05de 0x1ea607689ec8f27)) (q (w 0xbbc413836d11d6 0x18b21b6c5bb0f26 0x1c32135c2dd04d6 0x9ac35682d518e6) (w 0x30641868875136a 0x1b3423588070512 0x18b632085bb191e 0x1b744c88b5b0771))) (q (q (w 0x23d4460894500a2 0xe145158b350652 0xb443e6801d071a 0x217446a880505a6) (w 0xdb447884d905da 0xdac2dd82ef104e 0x9ac2e78e1e8f27 0x18b447c879305ba)) (q (w 0x238c421846b0922 0xdb44788ad30a46 0x9ae6478cc90c82 0x24e407687bf11d5) (w 0x28ac4b280a719a2 0x235440388050cd6 0x23c426c82ed10ba 0x16ec177882706da))))) (q (q (q (q (w 0xca433386da8c5b 0x1f1431688f91456 0x2b4c292851d07de 0x9ac31386390c6e) (w 0x23c4176885d11aa 0x2422135c5bb06da 0x504455813f030a 0x23c429188e31086)) (q (w 0x1b2c211841f06da 0x2d92135c26b0c82 0x191c0a48263134e 0x133434e442389b2) (w 0x21d403d82c304e2 0x1b2c36785fb0846 0x235421c8573131e 0x23e42a2840307ea))) (q (q (w 0x9c414981b8899b 0x9ac03d82c3126e 0x2592316c84307ea 0x191c13182270402) (w 0x5dc316887504c2 0x1b2c367858102da 0xbb442e88d5100a 0x209c1b688f109b2)) (q (w 0x18de20185bb05de 0x33d424883890c49 0x146429188e308d2 0x16ec17685fb0c6e) (w 0x1e4e421836d11e2 0x18dc2918a8511c5 0x10542248413128a 0x23ac2668793131e)))) (q (q (q (w 0x21742a4854d0a8a 0x209c1b688f105da 0xfd413585bb05de 0x15fa20ac8f91086) (w 0x133621c86951596 0x105647c841512cd 0x238c47a83891975 0x1b3c62689ab0a32)) (q (w 0xbbc1b688f1061a 0x133231bc26b0b76 0x105c34e84cd8a82 0x9c41a682950de2) (w 0x1ec161862d0372 0x210c20a863710ea 0xdb447884d907ea 0x9ac2dd82ef104e))) (q (q (w 0xb743c88252882b 0x18fc04f8185126e 0x1efc35486ad0ad6 0x9ac1b68cdb0dda) (w 0x1054647866f0512 0x230402583b684a7 0x10e4229872d14aa 0x1a7405381fd0bf6)) (q (w 0x299417282e30d32 0x94c188834b1272 0x23544038c8f0cde 0x28ac335841504d6) (w 0x209c1b688f109b2 0x16ec176885d05de 0x21d4186818284a7 0xccc0538df90e2a)))))) (q (q (q (q (q (w 0x20141a58939066a 0x1bc2144c8d5100e 0x19dc34c869d099a 0x238a266c35d1406) (w 0x159c1868d3d189a 0xb0c46d88750262 0x94c1ff8289099a 0x28ac335826b100e)) (q (w 0x209c1b688f109b2 0x16ec176885d05de 0xf141ea84a88263 0x1a740ca825388ae) (w 0x21d2144c35d0d32 0xb0c46d816b1aba 0x5ae403828906a2 0x2b6434c82530d39))) (q (q (w 0x1504330816b0696 0x1b7436d80e511d6 0x23e419489ed138e 0x16ec1b688f10262) (w 0x4c6421841504d6 0x14942c081770e29 0x15142a6843f0f06 0x1b2a0b5c6670f8e)) (q (w 0x36bc18342538a3a 0x18bc3188aff0d4a 0x39c2a2816b0c52 0x27b44e389670db6) (w 0x23e43358a2b0652 0x23c426c81310df2 0xbb4413885d06da 0x235440285bb05de)))) (q (q (q (w 0x9ae16989788263 0x4c60988303113d 0x2672144c31105c9 0x13b43cf43038c96) (w 0x1be416184cc86db 0x11a4270848c878b 0x10fe02f8c7a882b 0x159e35f89391a75)) (q (w 0x16ee03582f30479 0x1f2a098c1311115 0x18b600980090022 0x18be08f81930f95) (w 0x4c00480430022 0x6443e546378082 0x1aa623584008d2b 0x32d2396c6950239))) (q (q (w 0x259c405479185e2 0x12a42a0855f0f27 0x12bc17787e08f8f 0x202c36e831f0fca) (w 0x1f4425485410abe 0x134c3fd87ff0fda 0x1f9c25c84cb099e 0x4c00480430022)) (q (w 0x18da257c4b3008e 0x15043c946378966 0x25743e6c4a90d7e 0x4431b8aa10fff) (w 0x11c00980090086 0x105231bc4af0966 0x12a435f856d0a16 0x276c25f87fb12ba))))) (q (q (q (q (w 0x12cc25786370036 0x4c00480430022 0x296a257c09b008e 0x201a31bc7dd1bde) (w 0x293c40189a30b96 0x11c02282dd0386 0x1ae435586370b97 0x26fc249848d06d6)) (q (w 0x292409846378fb2 0x14dc29784011a3e 0x20cc21b81a50c6e 0x47c3ec82ef02da) (w 0x443f08791196a 0x10400980090086 0x26c04a8047008a 0x246ab8832834b))) (q (q (w 0x6943f380130022 0x4c00480110036 0xbbc34a8124834b 0x240208043034a) (w 0x6963f080130022 0x18de58a80ed1481 0x1a5602380430ffd 0x1a543c8c5230fcd)) (q (w 0x4c00480110036 0x1f7637c86ee8d2b 0x12742a487ff8f86 0x148c4be848d08b2) (w 0x25400980090022 0x201628c809d0136 0x2540d389ed0ffd 0x2400887fb01da)))) (q (q (q (w 0x1a5404d856b0622 0x1ffe00981a51b7e 0x19bc0a0841d0801 0x124c18f87c30dea) (w 0x20143e5897d1066 0xc4404e80950a46 0x3b404d856b0ffe 0x12bc28c86950ff6)) (q (w 0x4400d81a51b7e 0x1e423ffc0130012 0x6c28c87ff132e 0x1ffe00980090022) (w 0x240088b250f21 0x1fea402c5190026 0x12343c8482794ca 0x201441387ff0d56))) (q (q (w 0x4400d85190d2a 0x4c0d28dbf0012 0x152437c87c28d2b 0x4c0048011162a) (w 0x1f623c8cdf70fca 0xb6409882ed0406 0x2cc43ffc6ad0d7a 0x1f94076879105ce)) (q (w 0x15243e187e11bee 0x4c0048011162a 0x1f763ff87dc8f23 0x2400887910035) (w 0x1e4600981a51b7e 0x1fb42fa83990261 0xbb40fa8b770b9a 0xb6416e84c10b96))))))))) (q (q (q (q (q (q (q (q (w 0xdac35c84590d56 0x244df8493091a 0x7d602380450026 0x1f641868aa70f6d) (w 0x4c417382030d9e 0x14dc29784011a3e 0x11c02287cb03ea 0x1a5400480110036)) (q (w 0x4c0d28dbf01da 0x27404d879112fa 0x6c440541f5812a 0x4400d81f50b97) (w 0x200a0fac0130012 0x7d43f047918c22 0xc4c17241f58fca 0x6946df80ed03ea))) (q (q (w 0x1bcc11441f58026 0x42c3ec83d91232 0xbb40e1836b004e 0xb6416e847f0902) (w 0x1f9c35c8459168a 0x35f435f895d095a 0x5b404d80410fe2 0x15e421c817102ee)) (q (w 0x15ec3e581790fca 0x11c02184a90a82 0x6946df84af0d2a 0x2400880130036) (w 0x6960fa87fb0fc2 0x1fea0fac6c30b95 0x10c35384ad0362 0x200a1ecc0470d62)))) (q (q (q (w 0x293c22d8ac3157e 0x19143f087b70fce 0x100436786cb061a 0x7d41ec87c30d8a) (w 0x1ac435384ad0ff6 0x10c34a81a50d66 0x24008801b008e 0x36dc3e541a58026)) (q (w 0x44362840106fa 0xf6635880130012 0x319409885e305cd 0x202c3b58e250cc2) (w 0x1abc35381f507b2 0x1f620fac0ed008a 0x2d6465b8cd10c36 0x1dac2f18661100e))) (q (q (w 0x3894197833105ce 0xf661d480ed14ca 0x32dc2b583d11c0d 0x19cc35e809b0dea) (w 0xc440d288070b97 0x27f401485c28c8b 0x20160bb8c248d2b 0x2f2c5f0801f0e31)) (q (w 0x249c3f24719806e 0x171c0bc87e11006 0x84011810d104f 0x209a421c4af003e) (w 0x43c0888025004e 0x201438c876d1086 0x177410182070fb2 0xea424a84a10c8a))))) (q (q (q (q (w 0x6940fa83d90f86 0x4c00480110036 0xa0c23186a308b2 0x12bc53280ed05ce) (w 0x1f943ee87e08bbb 0x2400887c302f2 0x19162a083110026 0x44400f891900b9)) (q (w 0x1c8c38b8645021a 0xa0c25787f1006e 0x172e2e581a480bb 0x27e42e1840f0899) (w 0x12441b583831006 0x11643f880371452 0x1242226c5190d46 0x81c2268e090706))) (q (q (w 0x160428c85cb0262 0x434088801f015a 0x152c24b805d02ee 0x299417383110bba) (w 0x3b424a845908c6 0x7d41ec87c30752 0x24008801b034a 0x20ca02ec4af0026)) (q (w 0x278c3f08c410f6a 0x181470487d90706 0x4c00480110bf6 0x1aa2226c5db008a) (w 0x32ec24886510892 0x5dc05685810a32 0x210c310894107b6 0xa0c2f082030fb2)))) (q (q (q (w 0x1043f8838305ce 0x12742a583a9008e 0x1f0c02e84c1089a 0x24008801b07b2) (w 0x69424a84f709e6 0x4c6df84af01da 0x200c2cf86a4889b 0x13dc279805d089a)) (q (w 0x4c6df81a5092a 0x201c35e8dd6889b 0xf643e18311089a 0x17424e854103ea) (w 0x69424a84f709e6 0x6c2578dbf01da 0x299400980090022 0xb9a226c0131b7e))) (q (q (w 0x152e0768a650c8a 0xb9c141820316b1 0x4422e5c0ed14ca 0x17424e844d0a96) (w 0xf6427980ed03ea 0x36fc0d2849509ee 0x2400884af0036 0x2f0c0d4405d8026)) (q (w 0x26243ec81fd1232 0x313418687e10f6e 0x240088523168a 0x12bc02280410026) (w 0xa0c39281790fca 0x5dc3f88171006e 0x1fec0d284df0fce 0x4400d8dbf00ba)))))) (q (q (q (q (q (w 0x2b7a0d4c0130012 0xbb421082d914b2 0x2402180111312 0x25402380450082) (w 0x1abc3df41f588d2 0x35f433986f907f2 0x80c40386c10962 0x11402181f50fb2)) (q (w 0x1f940b6809b008e 0x4c00d87cb02f2 0x1fec23480090022 0xc440d484f90fc2) (w 0x1740d282e505ce 0x201a0d4c0131b7e 0x275a1ecc803144a 0x11402082ed0592))) (q (q (w 0x33b45128802889b 0x8a41018b2d100e 0xf62279c0450fe2 0xf66022860b0c0a) (w 0x17a435185a51741 0x1c54392877f0736 0x2404101822b04fa 0x8aa2a5c7f1006e)) (q (w 0x24645fb8a5504fa 0x28944018ced038e 0xf64279854b100e 0x1f9c5b6844d0fb2) (w 0x1143f883a909be 0x1743fd84af034a 0x5e43f2817102ee 0x39c00480110036)))) (q (q (q (w 0x36fc0d48109020a 0x2a12226c7e10026 0x13ce29b8141083a 0x152e04d80111469) (w 0x17760f685af1a7d 0x1f143348b1b0261 0x35f404989671a3e 0x1ab42588a2b0a82)) (q (w 0x1143f880370086 0x1786313809b008e 0x287440386c10729 0x200c2f082dd0386) (w 0x11c022807f0bba 0x1fec2348009012a 0x10042a58489116e 0x1fb40b881770136))) (q (q (w 0x1743fd81f50fb2 0x1f2c0d284f909e6 0x4400d81790fca 0x5b40098dbf0012) (w 0x144c56f8a4e83eb 0x2a1409e807f0236 0x13cc0fa852f0282 0x1f8422684f908d2)) (q (w 0x5b43e581a90212 0x4404a80470086 0x4c6df81a50012 0x8a20d4c05d0ff6) (w 0x15c6bc8a1d11ae 0x2fdc397808883eb 0x11040fa802501c6 0x30741dc83b501ce))))) (q (q (q (q (w 0x1bcc02b8c5f0222 0xdac1c989270fb2 0x6c3f88037150a 0x4c6df80090022) (w 0x1fb423a81a9095e 0x1743fd81a509be 0xc4c1a3440187e6 0xa746718bac889b)) (q (w 0x1045428393089a 0x1fec0d284df008a 0x44004883300ba 0x200a226c1a90026) (w 0x183c30484899722 0x446f844f38022 0x63c01383b48a27 0x319c02b8b8b1232))) (q (q (w 0x3ac22684f30a26 0xb941a3827b01ce 0x20cc18982e3068a 0x4400d87f10802) (w 0x12bc0098dbf0012 0x69426f87ed0352 0x9ee1f9805d0ff6 0x4413d852f0f95)) (q (w 0x2c1213dc0130012 0xbb43ec840180ae 0xb6409881c309e6 0x12c435686c105ba) (w 0x10c28c857b0a82 0x137c3f68469008e 0x36fc02e87fb034a 0x24008801b095e)))) (q (q (q (w 0x24c4401444d8026 0x4c42008b910b52 0x13cc0e180110d82 0x10044d184888a27) (w 0x122627981c30022 0x2a4c2fc89c51005 0xdac24488070ce6 0x144c258856d150a)) (q (w 0x11402181c309e6 0x1fb4234809b008e 0x1743fd81a509be 0x113622680131b7e) (w 0x15b4339837b0bf1 0x11402186c10962 0x1226234809b008e 0x19ac5158c270edd))) (q (q (w 0xb7454186b30fb2 0x1fbc22086f90a3a 0x15042b6857b0afe 0x1fc401b80430962) (w 0x4400d809b008e 0x4c423480130012 0x1ab416e44f38912 0x4c430184f30a27)) (q (w 0x4c6df844d0912 0x137c3f681a9095e 0x9ec02e87fb034a 0x26c51a87ca889b) (w 0x122600980090022 0x15ec16e854115bd 0x11c02184890a32 0x11a40d484af0036))))))) (q (q (q (q (q (q (w 0x2413d805d0ff6 0x11340d380130022 0x24a213dc09b012a 0x202c17c831f1be6) (w 0x12c435686bf05b2 0x10c28c857b0a82 0x20cc2348dbf008e 0x122600980110012)) (q (w 0x107408d81ed00fd 0x12243e58141150a 0x4c00480110036 0x1fec0d284df095e) (w 0x26c04a81a700ba 0x1f840d4844d04f6 0x9ee48c8c0c834f 0x6c0d38c4d0fcd))) (q (q (w 0x107600980090022 0x302c1ed861d1005 0x11fc35280df06d6 0x1043f880370902) (w 0x2c6a226cb45008e 0x1f6440189010dae 0x1eda244c6230c3a 0x200c1ec842303f6)) (q (w 0x70c17689a30fb2 0xf6c1b582dd05b2 0x12c409886ad0912 0x1024226845913be) (w 0x10c00886cb0a8a 0x1043f880130012 0x12bc6fb87e5008e 0x7ee21c85410a46)))) (q (q (q (w 0x269c5fb815304f5 0x70c17685fb0fb2 0xdac16e82d907b6 0x1164240847f01be) (w 0x1f0c35f84b10d72 0x2d142a0843903f6 0x10742918bd90b02 0x11c02087f10086)) (q (w 0x13e40d4805d0ff6 0x1f9c6fb87e5034a 0x6c6df84af034e 0x1f8400980090022) (w 0x10c177872c80bb 0x44009805d0082 0x1fc4045405d8012 0x4400481a59066))) (q (q (w 0x1763f0805d0026 0x69e11380ab0451 0x10c3f082ef0239 0x17ca0d4c1910082) (w 0xf6a0fdc8070cda 0x9ee0238041089e 0x9ec3f68bd303f5 0x201a0fdc047008a)) (q (w 0x9ee5e983710f22 0x1f6201bc037093d 0x9ec3f680370c46 0x37d4561836b03f6) (w 0x1f2c0d48dbf0a32 0x17400980090022 0x1d7c02e4037895e 0x2c542a0849508ea))))) (q (q (q (q (w 0x66437e80131b7e 0x4c3e581a9006e 0x69402e80090022 0xde00980090022) (w 0x13940cf82ef0249 0x364a0d2c0410086 0xb243ec81a98406 0x7ee37e835d053a)) (q (w 0x12c435c86b11751 0x157c35f86fb122e 0x2402180110f86 0x6643fd80470026) (w 0x1140218a7484f7 0x7ec09843d9808e 0x12a427187ed07b2 0x259c61a85410cc2))) (q (q (w 0x26c02380430672 0x66413d86d5013a 0x36fc00480110f96 0x1fec3f28013034a) (w 0x1f1a0d2c05d006e 0x6946fb87d109ca 0x11c02180370ff6 0x1f345f3403780ba)) (q (w 0x11c021846909ba 0x26c01b897d00ba 0x1fb20d2c095013a 0x67c6df80791c2e) (w 0xdc4be84af0026 0x1fec04a809d0136 0x7ee02e86fb034a 0xbb46df897b0fb1)))) (q (q (q (w 0x36fa13dc01305de 0x9ec695835b0e96 0x25f4020801303f6 0x25404e809b006e) (w 0x17437d81a50ff6 0x67c1778d2a83f7 0x318468f8cbc84f7 0x12443ff88070236)) (q (w 0x6640a084e903f6 0x11431689610a66 0x11643c986fb008e 0x127417382e50622) (w 0x9ec6df80ed095e 0x27404d803712fa 0x4c020805d012a 0x1bba022c1a50ff6))) (q (q (w 0x1b1418887ff0df6 0x4d453282e70f86 0x14cc0cc813d13da 0x4402285410c5a) (w 0x9ec6df80ed0012 0x26c01b897d0fca 0x10402e8095013a 0x1160d287fb0026)) (q (w 0x1140d28bdb0ff5 0x1f44275862e808b 0x4401b897d008a 0x10400980090086) (w 0x17404e809b012a 0x147c6ef40098fc2 0xd6c15d82f68023 0x187c350401386ba)))))) (q (q (q (q (q (w 0x194434b40378592 0x10e30881308083 0x19fa022c5db0749 0x176c1d340478bb6) (w 0x2562d6813080bb 0x4c204dc5b30261 0x17bc098409d8ce6 0x7ee2fa8130834b)) (q (w 0x4c213dc5f10261 0x17e409843398be6 0x8562ed8214874b 0x4c21d3c5db0fd1) (w 0x184c09843d98c2e 0x10762ed862487b7 0x4c2211c61b0261 0x1864098444d8c2a))) (q (q (w 0x12be2ed884c8913 0x4c2279c6c10261 0x17b4098454b8d7a 0x16ce2da81308b5b) (w 0x4c22dac66d0261 0x19d409845dd8cf2 0xe861d081308bc3 0x4c2107c20f0261)) (q (w 0x26b409842118422 0x17be51281308bdb 0x4c22f8ca230261 0x2a1c09845f3942e) (w 0x17e656681308beb 0x4c2308cb270261 0x2da409846139642 0x185e57281308c2b)))) (q (q (q (w 0x4c230ccc090261 0x2a4c098461b96d6 0x18b661481308c4b 0x4c2317ca4b0261) (w 0x310c09846459876 0x19ce61b81308cdb 0x4c233ac9b70261 0xa5c0984679940a)) (q (w 0x19fe58b8130852f 0x4c2354ca010261 0x176c4c746bd9866 0x93e12781308d83) (w 0x4c233ec67d0261 0x17dc0984395872a 0x1bce4ef81308bef 0x4c238bcadb0261))) (q (q (w 0x22540984719918e 0x1d7e56b81308e5b 0x4c2031c0630261 0x2f54098476d94e2) (w 0x1e4663681308edf 0x4c23c9cc390261 0x312c09847bf9a3e 0x1f364bb81308f8f)) (q (w 0x4c23e8cc070261 0x53409847218e42 0xd4e1a98130829b 0x4c23eccc9d0261) (w 0x284409842e985d2 0x1f865ba81308fbb 0x2d4a1e4c5db0791 0x2c7409847e58bb6))))) (q (q (q (q (w 0x1fb670281308fd3 0x4c23f8ca330261 0x176c54a43f987f2 0xefe1df81308bb7) (w 0x4c23fdc9690261 0x362409847ff97ba 0x19dc19986f08263 0x19842a086e09007)) (q (w 0x3941d287d50962 0x27b44808a6503f2 0xd9c1b4836519de 0xd82370c0090652) (w 0x2bf4256480785da 0x1f9c69b887a9017 0x129a413c0091bee 0x2e0c2bd484389be))) (q (q (w 0x2d1448a484d8a9a 0x2ee242ecced0022 0x1de452a88758736 0xa7c38882e7093e) (w 0x222e3028203044e 0x84a44ac1cb1339 0x24052489f8516 0x12be00484ae814b)) (q (w 0x236a45bc009119d 0x244ff48c18012 0x232e0048904918f 0x302467c0091271) (w 0x2445840c18012 0xd9e00483669163 0x26821fec00907f9 0x241fd48d58012)))) (q (q (q (w 0xda6004836887f7 0x257a1b1c00906c5 0x2448348d78012 0x1ee600487b891b7) (w 0x1aa2471c0091405 0x2464446a98012 0x23c60048a6091d7 0xad247ac00915f5)) (q (w 0x2469342b58012 0x24160048d3291f3 0x322a43dc00910f5 0x246a949078012) (w 0x24a60048be8922f 0x31a1a9c00906a5 0x246d240c78012 0x24d600489629263))) (q (q (w 0x384249cc0091955 0x2438649418012 0x133600484cc8e1b 0x159a1e2c0090789) (w 0x13cc35d40098012 0x974115456788d2 0x14c53e425d8452 0x17ec2fe8616928b)) (q (w 0x5a4146833692bf 0xcde37686eb0d32 0x2e7a4b0c50b1a11 0x33bc4f6820b01ce) (w 0x258e2768d8a8417 0x2924b4c0650249 0x327a4bbc8cf1bd2 0x29924bec88705da)))))))) (q (q (q (q (q (q (w 0x2743754989863e 0x263e1d08e389317 0x6a4d0c1891181 0x121a4d6c2d105a6) (w 0x21c24dbc46d1282 0x1d724dec30d16e6 0x274376475d8482 0x121c24849c38a96)) (q (w 0x32ea243c3830f3e 0x342465e86570a6e 0x10c04a87e88f3f 0x27361798a8a938b) (w 0x19ec33b84171a11 0x274e2d8836893a3 0x19a24ebcbff1979 0x14bc3cf49db850e))) (q (q (w 0x27fe12d830493bf 0x10da500c9ab11dd 0xc52501c88718b6 0x27b436682c71b9a) (w 0x23cc502c30d0652 0x285e50088709423 0x26f450b8d710521 0xbbc50182d3135a)) (q (w 0x21c24dec887086e 0x6444784a03861a 0x285e44389bd05de 0x21c41528a030285) (w 0x216450b8a1f9136 0x288e1458b32942f 0x271404a86170ba6 0x1aa646086a8944b)))) (q (q (q (w 0x1b14519cc730c5a 0x2542a58a531a12 0x28fe69683a2946b 0x194451a86571a12) (w 0x25404e85f5144a 0xf641d145f58086 0x285e50b883e946b 0x23c41ac819b119d)) (q (w 0x280e50186cc9483 0x18b2513c621144d 0x8f43f287b90d22 0x17c30f85d50ba6) (w 0x1adc35982d1135a 0xbc44de81e705b6 0x280a348c887142e 0x21c434888ef0c96))) (q (q (w 0x1f9633083a48d23 0x12424dec2ed05b1 0x11b445e8383127e 0x208c0e18d710802) (w 0x24fe44386050d22 0x221a50bc61d090d 0x1a042ea4a4b85ba 0x26b4376838d0bae)) (q (w 0x292c35b86ad0d66 0x21642fa8aa5127e 0x28544d64681910e 0x187c17682db0d6e) (w 0x1a06340888703ce 0xb5e16881d505ad 0x1ac4234846b1919 0x292e30e89a4927f))))) (q (q (q (q (w 0x15c114825f1b25 0x208c3028871117a 0xaf252dc2030d22 0x1c842da84f309ee) (w 0xed421c83970d36 0x2541b585cf0772 0x277c54242bd8086 0x35e414e82bd1416)) (q (w 0x22f4488860f00ae 0x10c42c86911046 0x221c6b8846d0386 0x282c4ef8490857b) (w 0x35c423682bd0706 0xaf602188870d22 0xb742ea838d1359 0x221c04a8043057a))) (q (q (w 0x23cc3478680857b 0x33bc52d85d70baa 0x26b4525838d061a 0x80c43882dd0d6e) (w 0x20fc4938859057a 0x100445e45cf910e 0x19442d789e70d03 0x208c248852f0f3e)) (q (w 0x1a02347c6050d22 0x35c4236868f0706 0xaf430285cf0386 0x221c41f892710b2) (w 0x23ba15ec6911046 0xaf643882bd1bfe 0x225445e849f1a01 0x1be42fa88ef0c96)))) (q (q (q (w 0x237c26988710ffa 0x1a444118859057a 0x237c43888cd1422 0x208a2e7c97d057a) (w 0x1c422fac6910cd6 0x1a065fd822b00a2 0x2c8c0e2875d1115 0xa9c1ae816d1756)) (q (w 0xb9c0738681053a 0x1be4552830d1456 0x80c43888cd0ffa 0xaf446f84d30c0a) (w 0x28442fa86911046 0x21642e78871119a 0xaf615e88df12fa 0x1aea2e7c31f1709))) (q (q (w 0x1ed442c45f58d8a 0x1a4441182bd1136 0x11c062468f842e 0xe0c1c484570132) (w 0x280c32085d90d82 0x187c54e868f0dfe 0x226c6fb88df03ce 0x221c3488823057a)) (q (w 0x226c438830f1402 0x313c42c468f857a 0xaf444d88710d1e 0x1b0604a89e68d1f) (w 0x23ca3cfc2bd143d 0xaf444d88719c4e 0x1e7c42c87b50d1e 0x1a4441182bd1136)))))) (q (q (q (q (q (w 0x9b431d8dfc857b 0x26b403b815703c2 0xafc44382bd05ba 0x37dc46f883f057a) (w 0x221a0abc33b0206 0x55e15e815703be 0x208a0f0c62318d5 0x23ca0abc157197e)) (q (w 0x2a9c443463b8df2 0x55e15e81571136 0x187c13782950d31 0x25da347c1e30cb2) (w 0xaec49146918d8a 0x1ed663980088f3f 0xbbc445c6f91481 0x1ddc13349238586))) (q (q (w 0xdc442e879b03fe 0x1a8c00884851ade 0x19642eb42678902 0x23bc443836b03da) (w 0x1674351859f08fe 0x2bbc212485d857a 0x13e41ea83d10cb6 0x12b433d89d11a12)) (q (w 0x116407286bf1a72 0x2c5435282e711ce 0xe5c33088030a82 0x24dc2f485e711c6) (w 0xb0c41f8aa50406 0x55c42c8605057a 0x208c6fb889b0df2 0x39c53743d191be)))) (q (q (q (w 0xb9c293851f1756 0xf4449b885d02da 0x1ff437c8aa50406 0xaf46fb889b119a) (w 0x208c0ab885915a2 0x340c47943d191be 0xf460ab885907a2 0x19243f585050489)) (q (w 0x1b746778a2b11de 0x1464194824f0d96 0xaf412b8003110e 0xf561e8815710b2) (w 0x23bc0af8ced17ed 0x233c17b80a7049e 0x1be447a835d0622 0x216446683d511e6))) (q (q (w 0x226c161883f02ae 0xf4415e88231bee 0x23ba0afc8df15a2 0x10c34e88bd0366) (w 0x274432d85fb07b2 0x19f433d86c51a12 0x216437c854b0666 0x37dc44d82c302ae)) (q (w 0x2ea0d9c5e1057a 0x2ee5d58a3901ba 0x2f5c23e847b1b89 0xf566b6860b01ba) (w 0x233408980511669 0x23ba212c15710b2 0x10941ea8887049e 0x238c0d988f31756))))) (q (q (q (q (w 0x1ff4568815f02da 0x20fc0ab8859119a 0x237c4118df71136 0xd720afc3d1057a) (w 0xa8c0a241b3954a 0xb620a2c343068a 0xbbc1e8cb73135a 0x109644383d5857a)) (q (w 0x2334045415f82be 0x57e0af867b9136 0x50a3f5c2ef16e5 0x33242eb485d8616) (w 0x237e35b838d1146 0x26b21e8c3d10579 0x57c53b82dd070a 0x80c58688e692ef))) (q (q (w 0x25f6411815710b2 0x27460ab8d0310b1 0xdac1c289ad1a95 0x55c42c8601091e) (w 0x25f426f84690b3e 0x1806443815f11de 0x13b44d181c312ed 0x198458d497782be)) (q (w 0x57c0ab8859127e 0x25f41ea843692fb 0x25dc1b58bb1091e 0x57c30084ed110e) (w 0x32440d943d591de 0x364c330889b053a 0x23341018b1b1766 0x22f40ab885911de)))) (w 0x55c20e882307aa 0x1b387aa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,990908476992716841),(3,1823976541990731780),(4,77380661420831976348565648),(7,128657491853445),(8,50033685340180),(9,77378373754331615926157464),(10,1026919682362613907),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(21,574473397201542202150809305240),(27,9445795941159391469737),(28,468422745127460871),(32,9445804951658792001744),(33,15638241382),(34,13423403111),(35,1144045712696524903),(42,23576746891789057713651721),(44,5354813653491273922465216791248900),(45,864777446627999785),(46,14362927207),(49,65289927282490106413359206),(51,7969898764533234868369),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,481942341511651369),(60,77380660758733005022371865),(62,108312365498509),(64,60147896844955885601366041),(68,1783468337620189190),(69,639041),(73,14942214005766452543494),(74,15369789542),(77,15772442726),(78,17114718310),(80,9445602261633181343881),(81,11476992167),(82,11678236816),(93,17282012686477014632376910521856892934),(96,12819243169),(98,1153052362330144913),(99,62871558972274656884695180),(106,14362566807),(112,1254486694949386502148),(116,6577365011),(121,1252047977959325714),(126,86871620378770),(127,117658348617879),(128,117658348609682),(139,77379960309448088193933488),(141,125357748953229),(152,1148542163082354790),(155,71334777610872353639850046),(161,4362567728),(162,15952318138319020976236164723610091526),(164,4021719004379605180441),(166,2743307479010192540067842427035027538925133892),(171,15033770080),(175,15034122336),(178,60453338465722317271195801),(181,172881887584466242222178526801201249591302),(183,116556755902488),(185,123616244075262640916799494),(190,12148088995),(191,1947346554134476421422183438548998),(193,1837521979516092461),(199,25994524766561119477415952),(210,9076870068534930620518),(211,468396903785332753),(212,463910897015136281),(214,8707732492637753811089),(216,8523620439),(217,9445759909609834602592),(218,130307497607301),(220,8707917141872414662796),(222,65289853472984818926297241),(240,7416419876731041906841),(249,579421832369809290518511001762),(250,2109583546532046639790623922790416),(251,1026937276964839561),(253,9076843043636752203878),(261,314467599284167380328081571844),(263,92919941062758),(264,96218610196582),(265,95668787273890),(266,95668720124007),(268,977398229208604758),(269,10847144907794593128457),(282,8560118005452542083217),(288,4026916909),(289,55528491655203),(290,4685932387175938465818),(291,7449960530),(293,391859901389021204),(295,125906229502054),(297,7248552027),(300,23576451838471016078770182),(302,3837197511650619736072),(306,1062975419295498403),(307,9500909268517957438491402774544400099131462418438),(308,69217681669002059599462444),(309,959366236768223379),(316,954832945695694908),(317,9076870068534930358374),(324,1564694),(328,106115020128409),(331,9445881511200907657318),(336,4362461229),(342,29319329110488973651943430),(345,436899747295649815),(346,106114751733918),(350,15033794656),(352,125906430894124),(354,1153052360249286801),(355,6107603004),(363,106115020169379),(372,70125003020314914723446809),(378,1368126),(385,454910296507916324),(388,4161118234),(394,32946549349754469268029463),(401,572010483352567839),(406,8523079703),(411,633902378359595186579071369408),(412,1071984267951915110),(415,999917878962077875),(425,8449581680389965389926),(433,108312768168068),(434,109412279795844),(435,116009349562500),(436,124805442584708),(438,8560320691627378376857),(439,544758000370906627957656387741),(441,3394597273063909433349),(445,15235195044),(448,30830781559927988446871556),(453,6778748973),(455,1026937276964864197),(456,954875284611965060),(457,1026932878649892996),(458,1108014714238320742),(461,179226167279687),(462,179227241021511),(463,179227241136199),(464,118210990497894),(465,14362935495),(466,9076870065234516426854),(467,11476983911),(471,240188176051341563911030865924),(473,98531291680770756681695240),(479,1148547111690059878),(482,631420753780200194819241025624),(484,74357535088955371765809255),(485,74357129229057803381031049),(486,990887036516016261),(488,123157651824736),(492,15638012006),(493,128108474212454),(494,3800475182281756475436),(499,274854729018917189512484692007),(503,1824016129241759820),(504,860240859504279577),(507,118761685950660),(508,1148542163082330214),(509,120407396073604),(510,129203489095812),(512,3837386678228132069401),(514,172881056634402428695323078017861426479110),(520,30224768970496094926585860),(522,120960709206169),(523,1153052362061488304),(526,1049464070926041191),(528,6346400623618463760516),(529,128106594902118),(530,123158255575136),(531,7121298997547969519769),(536,572014330435149860),(537,990887036314665093),(538,13299659921938696804286468),(543,70126146975193350909665413),(545,1513254010118275088),(546,237708971168674583382570696710),(550,128108473950310),(555,1008921229187940496),(563,14647120165776485146642),(571,1153061708313116735),(579,8560320695476474683556),(580,15637749862),(591,26599578147836220802277382),(593,8412706199493961580701),(594,122610110759111),(596,999917878962077846),(599,77077581158982553905078375),(603,454911396825079828),(606,255044967790932804413021298694),(608,436896998114246681),(612,3726679202636424093716),(614,5192928279288607828726964837687384),(632,463926292795433001),(633,16577650790),(644,66498447125093785481117828),(646,9076793500193768792262),(649,16577372324),(650,8412616112100734443564),(656,507911),(660,633902075020948267349203140680),(669,123160135106716),(671,9445602261633785397393),(677,17114783846),(681,12913153249393756520478),(682,14462814860124271362078),(683,12913288357382577635358),(691,9224389968582357172326),(693,1008928926708973726),(694,1144037465621479582),(695,1144036915530088606),(699,3837377684775725506565),(724,815242252061605928),(725,14905446649199623692322),(726,131407277514854),(729,15235047526),(730,16040943718),(733,70125113998057619821199513),(741,26296793227542914270437392),(743,69825834000444),(749,68915856024422285364953133),(750,140203773485158),(751,61029808226375),(752,16040452198),(758,7969961829224621981798),(759,1031442525658071142),(760,69217792367483099658092646),(761,1031441426146426982),(762,9408947487359716966578),(763,8781618563517892575334),(764,9445881498006969516134),(776,1148547113166618726),(777,1148547663123529830),(778,40878588658308655252281199112474664996),(779,9408902454660233035878),(780,1062975419631042662),(781,1062975419899781222),(786,140203102093414),(790,1153061709117907046),(791,129757741351014),(793,32644834507276465109377092),(794,1044961020786155693),(795,29319882616417069132095508),(797,1157548262489571424),(802,1108014716520022118),(819,1648378493627318318),(820,1648386740300103726),(821,253977),(822,129207046316134),(825,8449577170191053504614),(826,1062977070777794662),(828,9445881511200907837542),(829,15033958496),(830,9445881521096176820326),(831,8781695138458540515430),(832,141570425585738868791347358977114681524230),(839,9445764386822726983849),(840,77380661402819776862339216),(842,3984965150914137309189),(852,633902378359392499852666716262),(862,125905692598374),(864,1062975420436652134),(873,50582702751789),(879,905332938588864598),(880,74354915308977698025840665),(888,1153061708313116862),(889,8191322758109136601190),(896,499956736397221924),(897,1751958535203831884),(898,1769933346462285828),(899,9445795942809665667199),(900,27202085455049002116497412),(901,1787947744971767812),(902,58337091042556414965039261),(903,1806001730732277836),(904,14610172612439680614406),(905,262474119626695481120495026180),(906,15089787958356128956422),(907,633902377916810256422140182630),(908,1031441426146500710),(909,1472695771055833092),(910,3350793),(911,753709),(912,74357498213472274188902502),(913,14351918195407746891782),(914,14462598659850004201478),(915,14757800630218742456338),(916,14794640053176776130566),(917,15052948535398095282194),(918,609135717120774578350027063398),(919,3252501),(921,468429893160771625),(923,3252503),(925,3350807),(926,1301589772346810386),(927,3219739),(928,1153027619828375712),(930,3350811),(931,1153052362061512813),(932,990904631185113245),(933,12818505753),(934,77380034168492421826535621),(936,3252517),(937,218258830065735),(938,3350821),(939,147019264542846490786640585676071123664936),(940,3252519),(941,3219755),(942,31132717875947961105850393),(943,8191327264457543041126),(945,3350827),(949,69826371133527),(950,7933005282983690838118),(951,1031432078418583654),(952,3252549),(953,3285317),(956,3252551),(957,3285319),(958,3318087),(960,32947139744651717431099436),(961,4095654622005155168302),(962,1783483732595425356),(963,32040076413534074370113612),(964,14499618279578013556770),(965,1837526928123871308),(967,3246847647099859902472),(968,9408807862025627959398),(969,1148542163283918950),(970,6678527593585029709868),(971,15053020601789300105250),(972,3219821),(973,1769972933713313868),(974,77380661069525908055195673),(975,9445602264933125693609),(976,3431504273660418080790),(980,8523538457),(981,89070240825423),(982,38387305919409498479984711),(983,3285359),(984,9261373532570748764310),(985,1053962173263970376),(986,77380661420849020255346832),(987,774708206148550700),(988,11879653534),(989,25994561772635407880601604),(991,1148547110884655206),(992,756693807639068712),(993,1144003375592931454),(995,9445881513400602271846),(996,1026909785281298532),(997,89070912028804),(998,1153061708111528038),(1000,9445804952204587901030),(1002,963859390498111574),(1004,9076870068531105128550),(1006,1108014716520284262),(1008,9076843043631986950206),(1010,9076816006643677257830),(1011,954852191243370580),(1012,1148545463496261734),(1013,869294245495906437),(1014,69218862391245859177250918),(1015,436900846807654432),(1016,60755311598653848641806438),(1017,98966919331972),(1019,9445881521099733590183),(1020,529870376669163829950157144080),(1021,1062975417483559014),(1023,968391031362732094),(1025,1153061707239137455),(1026,3579091737044815364113),(1027,9445602259984987791520),(1029,74356907868128918665101458),(1035,729666712316706840),(1038,1031423832416919705),(1043,729663412841750553),(1049,864780198695960640),(1051,25993307227399711860244484),(1052,128657491853468),(1057,74357129229059453252870342),(1062,572010485164736543),(1065,69219342056131922356371597),(1070,532528),(1074,65893098789592479042961548),(1077,1031445275377049801),(1080,1144037457500307521),(1082,98531291685277654776594467),(1085,990909026882699396),(1088,8560230603689764896913),(1093,1148524020201029785),(1095,1053962173800874068),(1098,3984951630217771065385),(1103,97318054715554),(1105,120960574849203),(1106,274854729092956392677437677604),(1107,6778667043),(1108,574473094970082794893888233608),(1109,130306423800013),(1110,7416383839136856023180),(1111,619044377030187124733630783666),(1112,8191327264458147430550),(1113,109961364119641),(1115,77380661164109754017366173),(1120,12953460894),(1123,131403519107230),(1125,11879686302),(1127,140200686117008),(1129,8597173647378755453093),(1130,70125667436400930001584260),(1131,106114751766686),(1133,8449581680388824539300),(1135,1031441424670032005),(1137,106114550341789),(1141,950359038520238226),(1144,140200686059680),(1146,9445881489759491457181),(1148,65289927187899670831825049),(1149,8449599696438547857609),(1150,117657945514073),(1151,123159665246297),(1152,6912720937),(1153,2150175605558407404425704022319110),(1154,106114550341785),(1155,959382731456159913),(1156,117112149622939),(1157,884801),(1158,9445602257235738886297),(1159,1841990940500213764),(1160,123158725328985),(1161,1941564),(1162,262470492037476315198321115140),(1163,1031443076219478197),(1164,23575566291156192439959556),(1165,1026915284316102803),(1166,77379960349964539169898641),(1167,3984965149814423920681),(1168,486445391383207977),(1169,1148524019999678617),(1170,959382182841319577),(1171,125907034874025),(1172,65289410679065606159016072),(1173,1153051262549884977),(1174,1044961022799421613),(1175,6576840723),(1176,108312969625746),(1177,15905554492),(1178,972895731106513023),(1179,1153027620231028896),(1180,1053962173867958469),(1181,117661167190105),(1182,1810540),(1183,77380661402830224303497427),(1184,1031440325292630162),(1185,9445602264932320272537),(1186,31435650374687562276216849),(1187,120960776315027),(1188,9076798002144061595846),(1189,1144024266716463193),(1190,9445777926758532939921),(1191,495453140528414761),(1192,75566055071195379099230367),(1193,120960776315059),(1194,14966317166),(1195,631424986976058851116046663832),(1196,56628070391844),(1197,12349513875),(1198,9076770979996407218326),(1199,9408902433218614861925),(1200,8634085155422980374624),(1201,69219342060636069860417682),(1202,262470492037476321796196270086),(1203,1040478),(1204,65288783422205408773849233),(1205,9445804950007913652393),(1206,8449514108801221181593),(1207,833265447134036008),(1208,7859218300090709098632),(1209,128106594992228),(1210,9445804952208547520681),(1212,959364587500781715),(1213,56630687637529),(1215,1022438076189417668),(1216,101716168220736),(1217,8412530542063915925548),(1218,69218419556783805007446152),(1219,97318120980524),(1220,69824827367449),(1221,9445881521099733975142),(1222,71335183677961896250147016),(1223,74356907868123967842836582),(1224,486447590608248900),(1225,8707908163813036957892),(1226,896273507364388902),(1227,120960977666261),(1228,125906430894243),(1229,101167217844387),(1230,486444290798067748),(1231,50583374045204),(1232,106114751668377),(1233,56631627382820),(1234,8560320698775009566884),(1235,257520848017082000808675057681),(1236,118761551593619),(1237,6778486829),(1238,1008905834346872928),(1239,905323042515001497),(1240,8523726913),(1241,101167217877155),(1242,12148121763),(1243,8560320693827207323829),(1244,9408812373323179147414),(1245,8560118009301034098824),(1246,106115020243113),(1247,124809335472341),(1248,7859218286896569565320),(1249,1153061709118160998),(1250,140203101831270),(1251,69825498636350),(1252,120960776331477),(1253,436897548071370772),(1254,70125113998057619821215897),(1255,139650862153791),(1256,123153825980512),(1257,125909316288644),(1258,869299194036560032),(1259,631420150645618113491829825714),(1260,815244451554623528),(1261,1648386740300103743),(1262,1062977070777671843),(1264,1044961020786090148),(1265,1044961020786090153),(1266,1031441426146500777),(1267,1062975421309165769),(1268,70124745022643749386526856),(1269,117112082825309),(1270,1040406),(1271,725165861937872960),(1272,9445881511201578803369),(1273,3837319124235667931153),(1274,51682885672982),(1275,139653010940059),(1276,499958389490360388),(1277,212935963733464875089856086020),(1278,59380540940324),(1279,490925347752419354),(1282,69824693256237),(1283,8560248627436069265541),(1284,8707921674611717644457),(1285,129208187396292),(1286,972894631594893445),(1287,88515048620092),(1289,1031448573777616988),(1290,8560320698775009304709),(1291,1031445275242733732),(1292,8449599696438547857613),(1293,9445602264932320223377),(1294,463910896545333256),(1296,7),(1297,97318054715557),(1298,77077728908596421380604006),(1299,8449626709787021705349),(1300,33249297426088779860983830),(1301,385065),(1302,3837138964855463813125),(1303,1031441426414936227),(1304,9445795929614049476777),(1305,77380661420849019315822694),(1306,128107467563110),(1307,3246955742287815188500),(1308,3136275277845557878804),(1309,31435797948646748888268820),(1310,1067479020399394989),(1311,9445881514500852089031),(1313,486445941273698372),(1314,414379550068875332),(1315,896315288739037256),(1316,6912745513),(1317,1031448573777617060),(1318,38085258972452033805811718),(1319,125906229543085),(1320,1031430429688086697),(1321,125909249663177),(1322,23575750736076182955098116),(1323,532518),(1324,14966546578),(1326,60480052568134),(1327,1153051260939010159),(1329,463926292795432998),(1330,5838979097),(1331,9076766473646993752159),(1332,486445391383535689),(1333,633895425966095133300089233584),(1334,436897548071485460),(1335,255045572327589054522597621764),(1337,7969952814327645249700),(1340,7969952822025367642249),(1341,116558433886297),(1343,120960709206217),(1344,1112510068736827588),(1345,106115020169380),(1346,8265132254051312369816),(1348,396330512446283784),(1350,1564710),(1351,436899197540294726),(1352,1144045712361414830),(1356,396364601669238806),(1357,8191327264451435749417),(1358,129208187396260),(1359,129207985578148),(1361,990910679707459780),(1362,12818636841),(1363,106115020202153),(1364,423386749323616326),(1365,8560284664479895593158),(1366,7099155351487940967603626408411166),(1367,16040058942),(1368,16040583295),(1369,1026941124987101316),(1370,1062975419295539364),(1371,1810492),(1372,1564839),(1373,9076798002144061104275),(1374,3837377677628765667349),(1375,59930162380869),(1376,75566645439072129009426595),(1377,50583374045252),(1378,8560262142083443769353),(1379,9445804951657180954797),(1380,9445881512850846253229),(1383,1004356049123803168),(1386,69218936178207301413707815),(1390,193137990638882247014325813254),(1392,441375855978250275),(1393,99517749108869),(1395,10256772556582583205911),(1396,1148524020603682976),(1397,257522056942901639629253148693),(1398,314468810017979606454432301062),(1399,1153052361323290800),(1400,1153061708850094270),(1401,7969898764534040232089),(1402,117657945448533),(1403,468429892825489444),(1404,12148162597),(1407,7248552021),(1409,31435797948646749693878342),(1411,30528623955072464741277704),(1412,15905595477),(1413,752161617890566214),(1414,5838782489),(1415,990887036516016273),(1417,423386749323591705),(1418,51682885672985),(1420,3984965149814424313933),(1421,60480052568105),(1423,262472608284899501993025994758),(1426,138003475005653),(1428,70126147164364328548991108),(1429,468399103009906696),(1431,1783474932475453458),(1433,95668787273893),(1434,4685824298034827231236),(1435,35738289020969),(1436,1053962173263740972),(1437,274836592991787141226437853188),(1438,3726679202636424093732),(1440,1053962173263904832),(1441,128657491853492),(1442,414379549934166035),(1443,46730989215763),(1444,3837107435809445978117),(1445,3579064689608527872017),(1446,314468810091802611546289471494),(1447,6494037635399687618700),(1448,828761848311808040),(1450,463926291855884326),(1451,56631627399209),(1453,314468810091802614296880726022),(1454,436900846807425041),(1455,463926292661215268),(1457,53332018733101),(1458,32039854998555396720361488),(1459,2576128490155799620173544684650502),(1463,1053962173263708200),(1464,8523595841),(1465,101167217877125),(1467,1031445275444158665),(1468,980477830959744093445263982598),(1469,8523620383),(1470,1040463),(1471,28713242729567288920424452),(1472,237708063957665923211175526406),(1474,572013232131653692),(1475,69825498669118),(1476,1270061829732941851),(1478,1153061708850094302),(1479,314468810276274563582278598686),(1480,1031423831544315944),(1481,797194311400996900),(1483,477900472245684983484025339991),(1484,14610298741271021862988),(1485,1783483733065187388),(1486,6510305340),(1489,3837233542096906035205),(1490,4021804587618616844308),(1491,53332220174368),(1493,3247009785483343634437),(1494,864790645533081752),(1498,3579082731499056005151),(1499,48380659310599),(1501,257518126863896567632514719752),(1502,4685909893919766388768),(1503,3837251552646923583513),(1504,69823149514799),(1505,14499523666597409628166),(1506,69823350808617),(1507,8264956587270854148140),(1508,468400752277372933),(1510,486445941138989091),(1511,968391031967523012),(1512,14462819353826145992710),(1513,463918596079820825),(1515,141574247927619703868542453061631195791364),(1516,436900846605959193),(1517,5839003673),(1519,3837125451857222836232),(1520,396351403905458184),(1521,609131789255712050024175910950),(1522,253974),(1525,50033685340228),(1526,468430989316923400),(1527,468400752277348360),(1528,3246811624900246290452),(1529,3837377657284981891077),(1530,396364598044991496),(1531,2877971321217253244932),(1532,468400752545832995),(1533,982955825034992034229461860358),(1534,35737148137504),(1535,1148542164492017842),(1537,564532698138107373520033136656),(1538,7181140013),(1541,250093812170447533423001124868),(1543,53332488683599),(1544,139649519812630),(1545,31435318297265438485454873),(1546,3800452665933491224649),(1547,4685950432364129370188),(1549,116561655046169),(1550,436897544447139848),(1551,3984965149814424313941),(1552,495453140528185385),(1557,628911625031406149845175746576),(1558,990910679573143685),(1560,12148048019),(1562,1040494),(1566,8523169818),(1567,14905257468874591666192),(1568,1031430429688012966),(1570,7379508334047905112149),(1571,31435797948646747076198405),(1572,3578961117263801163801),(1574,6510256188),(1576,4021845120015263219732),(1577,56629009915926),(1578,499958389288804420),(1579,32644834507274265884655636),(1580,7181475900),(1581,106115020243097),(1582,106115020038291),(1583,3578997135614587117588),(1585,990909029500354713),(1588,1825610001715342877975810974810118),(1591,7084364974254185283648),(1592,118479416232120429242875910),(1593,1148555360443310255),(1594,9224480048271284650147),(1595,6778527789),(1596,1144015472569950334),(1598,69825901084719),(1599,69825901109295),(1600,12081004605),(1601,70124486732196270763475077),(1602,101167217803411),(1603,68916741670855886178033801),(1608,77380034150473625203245217),(1610,2150185509078721673959301611405318),(1611,31435650374687562141933576),(1612,1783480984286117948),(1613,8412580083309285474341),(1616,574464631308560197744541761668),(1617,7268485587786690797638),(1618,3726638666391285735444),(1619,1112518865903722660),(1620,1144042962843959422),(1622,1031443076219551945),(1623,900812295256481924),(1624,7969957311328122192008),(1625,815249400431583365),(1628,1031449123533430937),(1630,1053968221517553861),(1632,55531847393340),(1633,56631627194409),(1634,12349513891),(1635,129204965777545),(1636,1941725),(1637,1810477),(1638,11476885566),(1639,463924643527991334),(1640,3579064689608527888401),(1641,8523595823),(1642,864790646204244120),(1643,6510256173),(1644,7248511021),(1646,990909029164687524),(1647,125906229543075),(1648,486444290798067732),(1650,9445876986159327084689),(1651,1026913078044106792),(1652,1148553159608115375),(1653,12349513765),(1654,31435797948646747076239365),(1655,1040422),(1656,8117486221324723634308),(1659,1026937274548166740),(1660,59380138156092),(1661,2550341651),(1662,125357748199465),(1663,1153052362329686097),(1665,8523669545),(1666,222852783929048794871435083782),(1667,15905333293),(1668,1053965472738410592),(1669,884781),(1670,1941549),(1672,72242025639115965536231564),(1673,2550308883),(1674,1031443076219551877),(1675,9224480046622352752787),(1676,70730720768154582065520804),(1677,8707894644215914078341),(1678,990909030104375495),(1680,905319193217540233),(1681,9445777926760882086064),(1682,1053967671761666148),(1684,1053962173263577112),(1686,1153061708313092311),(1687,68916741670855888258769033),(1688,7711207445555250233352),(1690,8707894651364685750405),(1691,1810497),(1696,31435318297265438485454865),(1697,4827797863492606607893446817030214),(1698,995348850271780896),(1699,140204578537635),(1700,807168341448910074680627986440),(1702,118478493854389297538990102),(1703,900812295524974729),(1704,240187571330339487294446477318),(1706,172881056735802096406568016628864077840388),(1708,572010485231632417),(1709,1144013822497071230),(1711,887303694256808068),(1713,860275500295274636),(1715,900805694293991495),(1716,14610109554898071912464),(1717,125906430894213),(1718,6778691661),(1719,7181475932),(1721,4161003547),(1722,76774648763836190732468350),(1723,1947304460244021115265403127529478),(1724,328789163828871193),(1725,1765480330611736622),(1727,572013783833698343),(1728,9445764404414980137129),(1729,8449581680390435315910),(1730,31435318297265438351237137),(1731,972888033719558289),(1734,116561655931021),(1735,53332153114692),(1736,8412688192243150422181),(1737,3800358068347996520473),(1738,33551602663468979917799451),(1740,1153052362330144817),(1741,1237030),(1742,6789217063576871780484),(1743,828761847036739624),(1744,468429893161033796),(1745,57181517660167),(1747,1031445275444158597),(1748,144297005587189144928536317850731700862980),(1749,38387232159456451948437542),(1750,314470019349627590705217142790),(1752,70730720768154582065520845),(1754,3542180232303420604461),(1756,1044961021390299300),(1757,990900230655549573),(1758,3800380594041640845316),(1761,9445804936813304217769),(1763,17282012691426659095524608977703845892),(1764,122601385664537),(1765,250089580487275943166698717190),(1766,46734412054573),(1767,125906229543045),(1768,328789163828887577),(1769,436897547668693017),(1772,7895629850296877441094),(1773,963822003210068047),(1774,117653650448463),(1776,954851092133806121),(1777,9445804948358646309065),(1778,118780688204108132639621124),(1781,9445795925764081000593),(1782,98531217830747916156338198),(1787,5704785945),(1789,77077655108106030602166469),(1790,8634085154322931490912),(1791,827437),(1792,125357210992685),(1797,12886310973),(1798,1148555907380265115),(1799,108314043498629),(1801,105007722897449),(1802,1031448573240705188),(1804,1148512474321395737),(1805,51682885673030),(1806,83419497511610808971501590),(1808,8523317295),(1811,8523661377),(1812,7896161283299176947737),(1813,9445804950007443751057),(1817,3579064707200713932817),(1818,1008927826593251472),(1820,9076770979995400216723),(1821,2150158270771006023656888940511238),(1822,1783472186917879853),(1823,1031443076353794249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274444d892311e5 0xaf40d9820314ae 0x2d5a0d9c15710b2 0x221a1eaca1d075a) (w 0x18d444341b38366 0x57c15e861d0706 0xb0c52b889a886f 0xdac1d884390d3a)) (q (w 0x17ac2ce86610bae 0x23fc15e8659199e 0x181421b88bd0732 0x6cc24a815710b2) (w 0x10de0ab88590406 0x95c21b8bc7110d 0x10de0d985b9057a 0x1afc4bc89f71161))) (q (q (w 0x11a471c80f70d5a 0x33bc479460189c2 0x351c5608cbc919b 0x28bc0ed82651a5a) (w 0x25243378dfa91df 0x196413286bf11de 0x6c46685b103b6 0xaf42708d150c02)) (q (w 0x10dc47384690366 0x33fa00dc04502be 0x364c1db8661053a 0x6cc32c89110bd6) (w 0x6c4118057057a 0x76e0ab88590752 0x22f44f3859d0bd1 0xaf432c815f03b6)))) (q (q (q (w 0xe0c4c941db8366 0x1b6447943b78c3a 0x22c44ae85410d7e 0x19846cd815f08d2) (w 0xdac1dc84390d3a 0x15c6c9829d07ee 0x22f400d88231222 0x239c15e8659076e)) (q (w 0x18140ed839702be 0x55c42c81b3086e 0x16bc57789608037 0xee41b585d7150a) (w 0xaf432c869d0872 0x2164411805702be 0xb721dbc8bd02ae 0x175c1c68887135a))) (q (q (w 0x70c15e86590b3a 0x15c0d986050452 0x137c45e84e11046 0x10dc473815f0036) (w 0xeda300c15710b2 0x12c430085e70cc2 0x76c1cb84691b36 0x8a40e18d93053a)) (q (w 0x15c0d986050966 0x137c45e84e11046 0x10dc473815f0036 0x233200dc15710b2) (w 0x10dc473801b0d7e 0x6e0ab88590406 0x295c4e8863b1135 0x55c42c82030036))))) (q (q (q (q (w 0x6ce1ea89a28037 0xaf400d824f110d 0x194c32d8d0883b7 0x11243e343b7857a) (w 0x37f471a8ac687ab 0x234a21bc15f057a 0x180613a869d0826 0xedc696824511e5)) (q (w 0x242424684f70c02 0x2a1408d813f0252 0x9dc2f08c91086e 0x27bc4718195030a) (w 0x6c0af885904ae 0xb0c19d815703b6 0x159c27b43b7857a 0x242406b8d910c7a))) (q (q (w 0x26c09a81ad04e2 0x14bc21b81610ca6 0x57c0a081391bfa 0x24dc16181db0036) (w 0x2a1204dc2bd076e 0x26c03a811b086e 0xaf416181db02be 0x37f42518a848137)) (q (w 0x6c0af809b0b6a 0x221a04dc3b703b6 0xedc1b0809b05de 0x19ec41f82bd0586) (w 0x6b61dd848e8137 0x24fc14b8d371a39 0x57c0ab809d0a96 0x226c00d809b07b2)))) (q (q (q (w 0x76e00d889b10e2 0xca43ff8a6511cd 0x57c04d801b11e6 0x221c1e882ef1046) (w 0xf0c0d643b783b6 0x152c49f82970bf2 0x76c16183b7013a 0x55c15e809b07b2)) (q (w 0x19ea04dc01b02be 0x1bfa0d6c09b0df2 0x26e0d6809b084a 0xe5c1d2868703f5) (w 0x76e2e383b50b3a 0x9ac00e84f30dc1 0x4a4282870911ce 0x7f453280e501ce))) (q (q (w 0xca44f68967048a 0x1ff43358a2b19de 0x23cc00d885904ae 0x26d404d882302ae) (w 0xaf40af81ad110e 0x14941918d048037 0x1f8204dc6cf0a3a 0x14942c041578652)) (q (w 0x14945cc415f8876 0x17920d6cba716f2 0x303a15ec42b085e 0x231426583238a46) (w 0xf462618c14876f 0x2732212c4db1825 0x13646e944378592 0x10ac25f849a8877)))))) (q (q (q (q (q (w 0x148c2bc44a3885a 0x11a424846018996 0x18f635182bc8c77 0x17fc581467b8936) (w 0x1282343c42b0852 0x183c21247e181da 0x1ff65be88d8884b 0x2c0a3ffc5190925)) (q (w 0x78c3fd48238c12 0x13cc1d081fa907f 0x5c00787aa90b3 0x9e446248718032) (w 0x13a6274801a910f 0x6a0ccc1990035 0x13ac00d46fb8df6 0x1bf637e801a89d7))) (q (q (w 0x6a2c1c5830035 0x64c00d4197832e 0x14ce299801a8327 0x6a37bc6f70035) (w 0x14d400d4447888e 0x14c6298801a8a6b 0x6a225c44b0035 0x156c00d455f8abe)) (q (w 0x15762ae801a8ab7 0x6a2b1c5630035 0x161400d45618ac2 0x113e227801a8b0b) (w 0x6a228c4510035 0x115400d45898b12 0x16362c6801a88ab 0x6a2c5c58b0035)))) (q (q (q (w 0x138c00d44ef89de 0x1396272801a89c7 0x6a2c7c58f0035 0x161c00d44dd89ba) (w 0x67e0cf801a8b0f 0x6a295c52b0035 0x156400d452d8a5a 0x6360c6801a8ab3)) (q (w 0x6a0c5c18b0035 0x68400d4187830e 0x6760ce801a8343 0x6a2cdc59b0035) (w 0x165400d45918b22 0x165e2cb801a8b2b 0x6a2c9c5930035 0x15c429d401b8b32))) (q (q (w 0x15ae2b8856a8a77 0x115a2b6c5710ad9 0x15c427b44578ae2 0x14e62b8853889ef) (w 0x13e20d1c5710345 0x15c437f44f98ae2 0x16662768c2c8ae3 0x200a37fc61f13c5)) (q (w 0x11246f148038df2 0x22f6273898e9137 0x276221bc623086d 0x25c06348cd842e) (w 0x239e1878c48818f 0x2512477c4d71c65 0xfcc6d844d789ae 0x1006303840091e7))))) (q (q (q (q (w 0x289203cc4c500f1 0xc2c12c44c58086 0x13bc0cf859a8c0f 0x24462718dd891ff) (w 0x29446085e10d3d 0x10a428c8578927f 0x10ec40d4945885a 0x123a21dc4ed09d2)) (q (w 0xe8423486111272 0x10b42158e1a92c3 0x25e6051833892ef 0x25f621584291045) (w 0x18f460a498f899e 0x2324261863d885a 0x113c35049938c06 0x10b4215867a935b))) (q (q (w 0x25de4bb88c48cf7 0x2e3231ec6030c79 0x210a4e6c6bf0abe 0x13a41a949d18742) (w 0x27661b5848e86a7 0x18f631e86250ff9 0x23244efc7e11035 0x10ac25984dd09d6)) (q (w 0x11644ec49e3885a 0x10ac214849b0762 0x233a4ecc4c3085a 0x18244ec49ef88aa) (w 0x14c42c849f793c6 0x2e343fe4a018896 0x13cc4e4852b10e2 0x23c04389f70ff2)))) (q (q (q (w 0xfac1f483e30122 0x22d446889e31402 0x30437887fc93ef 0x14ac4388a6b0b6a) (w 0xf6422785910036 0x3064f18a0113ee 0x17f415ec59f0579 0x30646880c113ef)) (q (w 0x1644505852b10e1 0x280422783830c3a 0x1232060c0c113c6 0x28462358a038a56) (w 0x2e342a586bf1325 0x2df446c8a1110e2 0x30445a89e31402 0x264e0ee87aa8183))) (q (q (w 0x278e43f81e711b5 0x156c3ce8cbd0dfd 0x224c40d8b7d11b2 0x85c06082ed05e2) (w 0x187c43f81e7153a 0x129431e88c88f3b 0x18f61d484b309ba 0x30431e879d13c5)) (q (w 0x10ac21484248c7b 0x130c33d86248f3b 0x23642af88c90746 0x214430783a916fa) (w 0x122a31ec0c10c7a 0x294a288c50b0a22 0x1444438853112fe 0x13a41c1861d1416))))))) (q (q (q (q (q (q (w 0x19ec31e88b48cf7 0x2304535463d8182 0x10b421587e08cf7 0x72c30a497f898e) (w 0x232c320885110d2 0x152c04e829d0f72 0xaf41ec85f90f8e 0x113c5be88d90ac6)) (q (w 0x21a6060863d11a2 0x22d24f1c19f0241 0x21a6464886913b2 0x21a425984eb13bd) (w 0x21a6216842b1192 0x21a44ecc55f0ff9 0x24e41eb48698182 0x13a42ac83a10cda))) (q (q (w 0x8bc19c49df889e 0x1574438422f8d3e 0x8bc2f085b5014a 0x361c1eb83df06fa) (w 0x8be22784e90182 0x57443885310b35 0x1a41e080a50a22 0x265a034c4e90182)) (q (w 0x1a41f089390a16 0x113c27480c10bc2 0x24e41f0415d845e 0x1ee415b855d00d2) (w 0x13a4060815d0d3e 0x1ff2034c22f089e 0x16d434f87b90ac6 0x214445a844f00d2)))) (q (q (q (w 0x17ec30586090bfa 0x30431e88d110d2 0xefc04a89d680d3 0x1bdc46c40c188d2) (w 0x1a6034815d96fa 0x8be16982d10f55 0x3041f0c3a30c49 0xec41c188b50c06)) (q (w 0x13545be88d9045e 0xdac1c1838d116a 0x1446034842b0852 0x1164234849b1191) (w 0x10a42bc85190922 0x18f6034842d0856 0x12cc25f83f70ff1 0xf8c048808f010e))) (q (q (w 0xfde03483eb07d2 0x144628888698c7a 0x21fa4ebcc0f00d1 0x146463145118a22) (w 0x1a426c863c9403 0x206c50089d6943f 0x128a1fbc3f7143e 0xef4464848d08b2)) (q (w 0x2741ec87930cfe 0x15e446c88b50a32 0x10a44fb86d90762 0x1a4216842f0856) (w 0x21a41b5851111a2 0x24e42da87d88947 0x1aac236846b06ce 0x10ec4494793870a))))) (q (q (q (q (w 0x303c28c89bd091a 0x22d41c2822f0f26 0x182c30485fd10a2 0x234403484a30bf6) (w 0x8be43f88690a22 0xe84336850d1271 0x12344fb843b89e6 0x22d4259851111a2)) (q (w 0x1fe4234886909aa 0xfa4034822f097e 0x21c048808f07c6 0x10ec4df422f87d6) (w 0x23444fb84a389be 0x1e4e434822f0a22 0x1a42768945128d 0x21a44bf881a90d3))) (q (q (w 0xe144fb85b30f56 0x1e4c46484bf07ee 0x8bc28888d100d2 0x1824651863c845f) (w 0x234411788b509aa 0x1a421584290a22 0x1a419188c480d3 0xeda1fbc15d045f)) (q (w 0x132c0ae43b780d2 0x57603488c507ee 0x34841ef860108a1 0x10a43af80f9014a) (w 0xe8403488c5085a 0x11441ef43f789ce 0x139c2b080a51a42 0x19fc14c83f7076e)))) (q (q (q (w 0xf6c1d085ef012a 0x14460f38c8487ef 0x2322300c5631181 0x10ac1fb863d9c36) (w 0xfde03488c5085a 0x224a3afc06912ed 0x1a44628df70f22 0x206c3af87f9042e)) (q (w 0x23c1f183e907ee 0x1ff41f580870122 0xd9c031887087ef 0x157c253846f08e2) (w 0x138c5be88d90c22 0xe842f7820f076e 0x21c3af87f909e6 0xfa41f18091011e))) (q (q (w 0xfdc42883db07d6 0x189451f81b480c7 0x174c5be88d9013a 0x57422681e71652) (w 0x18c43f8069012a 0x11be0f8899287ef 0x11bc308c0430ba9 0x13942af836b1576)) (q (w 0x206c2a58ddd0762 0x2df43ce83b711b2 0x133c04a842b0852 0x183c43f8069118a) (w 0x18c45a83f710a2 0x1a44c788c480c7 0x138c22783d687ef 0x138c1eb475f8742)))))) (q (q (q (q (q (w 0x10b46ed87938742 0x113c1ec8069118a 0x1d7c3fc479d845e 0x23c04384b90996) (w 0xfac1f483e30122 0x1d7e1ec8069118a 0x106c34b809d0ff9 0xe846ec47ab82ba)) (q (w 0x2314216842b07be 0xe3c0fb891100d2 0x2314216842b0f56 0x22d21c7c06300d2) (w 0x8bc1c783d907ee 0x2312117c06311a2 0x18c468806912fa 0xe3c3ce88b4871f))) (q (q (w 0xc8c227422f845e 0x8be1178069118a 0x10a411788231169 0x234403488c50856) (w 0x1584463422f80c6 0x16442cd86970d42 0xf7c0fb84190836 0xe841ec844f0ebe)) (q (w 0x132c26787f9116a 0x21c11784b30972 0xfa41f18091011e 0x57403488c507d6) (w 0x45416d406380c6 0x6a08ac15901fa 0x11c408a822f889e 0xcfc254887f02ba)))) (q (q (q (w 0x1afc3fe411589c6 0x4562718115094e 0x2144468860b0579 0x129c23888eb08de) (w 0x21fc5be88d90d7e 0x456271811500c6 0x6a15ec9f700c5 0x6a191c4510342)) (q (w 0x21c407e8447031a 0x1ac436186c50956 0x5745be88d90dde 0x3e415a40fd89c6) (w 0x1ac0cf812506be 0x19dc05240f989c6 0x1ac425580fb024b 0x1afc37786f101fa))) (q (q (w 0xbb407c8b7d11b2 0x574271832310fe 0x3f63028c2081f3 0xe3e031842f0856) (w 0x214407c88cf0ff9 0x138c0ae8323071e 0x1a4185888681f3 0xeec29e859087ef)) (q (w 0x16c45ff85d506fe 0xa2c10a892905a2 0x79c310896d047a 0x1ac08a84e302ba) (w 0x37dc40d885105e2 0x18c43f8069118a 0x3e444983f711b2 0x10ac15e8c0301fa))))) (q (q (q (q (w 0x2440478087085e 0x18c1f583e907c6 0x2a6c40e885081f3 0x37dc40d84e5067e) (w 0x1a1c6018045085e 0x231407c88b5099e 0xf8c1f4808f00d2 0x21fc1f580870122)) (q (w 0x2c2c62040fd80c6 0x180c43f842f0856 0x18c26786871806 0xfa40478069118a) (w 0xfac043809107c6 0x18c1c7885080c7 0x3e445a80fd1126 0x634052406393b2))) (q (q (w 0x10ac031863c810f 0xedc03488c5085a 0x1a60f3898280c7 0xbb411a899b0429) (w 0x23e0f388cf0666 0x2464088df710c5 0x3e622d84d318a1 0x315c22f840f17ad)) (q (w 0x18c30587db0906 0x2b541da886681fb 0x8ac5d18201031e 0x3b443780eb0096) (w 0x57600c81f2822b 0x27ea0f9c44b0b35 0x33bc4f681b103fa 0xaf60218156846b)))) (q (q (q (w 0x29ba19fc06314a9 0x18c59a437f80c6 0xede0318710871f 0x1c8a1f1c0630f09) (w 0x18c04943e980c6 0xfae03187248127 0x1c521fbc0630e51 0x18c3c5441980c6)) (q (w 0x10ae031879a8853 0x1c0a216c0630e1d 0x18c1f7442f80c6 0x111e031878687df) (w 0x2592237c0630f01 0x18c5e844a980c6 0x18f60318bf68a7b 0x222343c0631701))) (q (q (w 0x18c18a408980c6 0x1c0e0318918862b 0x31c2387c0631735 0x18c634471180c6) (w 0x1c8e0318c948e2b 0x2b72392c0631931 0x18c0b9472980c6 0x1d7e0318c0a82e7)) (q (w 0x35423c0c0631aed 0x18c481478580c6 0x5fe031817e8f0f 0x1d5a02ac06300a9) (w 0x18c5b3475780c6 0x1e6e0318dbc8f17 0x11123cec0631b8d 0x18c6da444580c6)))))))) (q (q (q (q (q (q (q (w 0x1fe60318dca8f57 0x2f5a3fec0631229 0x18c156481b80c6 0xf7603183dc855b) (w 0x96240ec0631c75 0x18c303425980c6 0x208e0318b648c0f 0x3552428c0631c79)) (q (w 0x18c6d4486980c6 0x12f603184bc90e3 0x5aa045c0630115 0x18c0c1416b80c6) (w 0x1d76031875c8307 0x1a0243fc0631409 0x18c133468180c6 0x2ee03180ba84cf))) (q (q (w 0x26a0a2c0630289 0x251c658406380c6 0x158c23b409b882a 0x1bdc14e88cb0686) (w 0x13cc23489d088ef 0xc261948308910f 0x25e04b81590841 0xd720acc54b1315)) (q (w 0x102210c1a1059a 0x10c33a40418b6a 0x277a45ac6411127 0x13cc1d0884307b2) (w 0x14cc422484388d2 0x14c42958ca8918b 0xe0c4358a0b118f 0x11ac29588fa9193)))) (q (q (q (w 0x294c505815d11a3 0xe0c1a985f30e32 0x2a7468c415d812a 0x6840c6893e91b3) (w 0x294c65448fb8dfa 0x113c00d859b0a16 0x7da481c8a10dfa 0x1e4c2cd83df1556)) (q (w 0xf6427183a111f6 0x10448141f7889e 0x1e4e22783d9012a 0x36440938d2f14e5) (w 0x94431f490385de 0x245617781209223 0x1e4a462c8c511c9 0x13bc450819f0dfa))) (q (q (w 0x24a671388969233 0x10640c1493f8c0a 0x220c127886c928b 0x6545874965861e) (w 0x25de185889692db 0xfbc3fe85ab125d 0x194432b888e8b57 0x1afc2af86ee925f)) (q (w 0x25fe31189ac92fb 0x181a4c1c2930149 0x181e42e8345015e 0x2b2434e865b111d) (w 0x19dc401855b0b12 0xb0c37e818d014a 0x196c329888e9317 0x233c4c58936931f))))) (q (q (q (q (w 0x6641ae49938dfa 0x26b604c84569337 0xcfa4e8c1911075 0x2cac0e4829f054e) (w 0x80c02b84011b26 0xbbc4e8835e93af 0x15a43d8800893b3 0x276446082cd0572)) (q (w 0x239448086bf0622 0xf1441d40099a06 0xd7405a89930ad3 0x340c47289010622) (w 0xa74436865904ea 0x10046c989d70386 0x1814004881f09b6 0x39402288b90406))) (q (q (w 0x2610182e71106 0xb9a3d8c4550035 0x198c39186a501a2 0x170c27d8d2d11ca) (w 0x1a64320898f179a 0x1ccc330886d0586 0x80c30287f51636 0x167c10b841d1172)) (q (w 0xf7a004c00911c2 0xfc42ad4993889e 0xfc636281591386 0x2924efc8e31075) (w 0x1a724fbc18d0342 0x138c2c849fb9196 0x1b345538976940b 0x287e58688dc92ef)))) (q (q (q (w 0x31cc33e86bf1c51 0x1b2c28c800311c6 0x1b14491881f1076 0x28960458897131e) (w 0x30f401480d10e11 0x18c44fc86a50b8a 0xa4400140298b42 0x149457b81990386)) (q (w 0xcb428c80290f06 0x20ec4f68c350d96 0x340c677820103fa 0x22c44b8a2511ca) (w 0x1fd44bb88550c16 0x25de4c784fb11c2 0x25da4c7c90b112d 0x344413849778cb2))) (q (q (w 0x260e0ad8982944b 0xd84517c2ef0005 0x9bc05a8982947f 0x33dc01440b584ea) (w 0x93c3c181fd11c2 0x340c4f68c3519de 0xf12014c8550fea 0x149401488e50666)) (q (w 0x29ec33586cb04a6 0x6640c88277103e 0x25dc553883b11c6 0xa449e8a3e8053) (w 0xa655388550586 0x240422a809d0d39 0x262a49ec311119e 0x1086161835d0842)))))) (q (q (q (q (q (w 0x129a014c029131d 0x233c1ac49778abe 0x93c5538cf69307 0x198436d88e49317) (w 0x1d024c7c6990c2e 0x306c40f82ef13a2 0x1904161898f07b2 0x2cc1d949d18052)) (q (w 0x1c0e68375045a 0x1c6a003c77d0126 0x10941dc839f06ea 0x1a7440f843914ca) (w 0x1b6c472809d1246 0x15400387c50cce 0x190c172814b019e 0xf6445c824f11c2))) (q (q (w 0x122442a81fd1456 0xb8c32082c3131e 0x22c44b898b13a2 0x2392003c7f50052) (w 0x199c44786db0c26 0x1ec1f787bd09f6 0x92413887610eb6 0x7f40038307047e)) (q (w 0x190c24488551456 0xb0c470898f0c92 0xb8c3208257049e 0x20ec014808b112e) (w 0x186442985d6800f 0x10e45674055812a 0x1a743788a7b02da 0x248c04e842106ba)))) (q (q (q (w 0xc4419488e50586 0x19040458897000e 0x29ec2b440078052 0x248c55280cf8842) (w 0x22c681889711ca 0xa432081df10aa 0x240442a414b800e 0x190405a874105da)) (q (w 0xb0c0a580070052 0x33c68188e4816b 0x19043cf89d910aa 0x1e16180070052) (w 0x1e00383110169 0x1c014c08b112d 0x2d615f8a30800f 0x223a067c1ed0c31))) (q (q (w 0xf5419b86c50d86 0x358a0a5c09d07b2 0x233c15a80b71236 0xa4447a835b066a) (w 0xad205bc2ef0322 0xbb41ac835b031a 0xece0d08360866f 0xf5619a88cf056a)) (q (w 0x167c4388b1f1829 0x15a6053879a8843 0x184e31182c914d5 0x6a30cc62313e1) (w 0x157c1918803010e 0x158400d4087889e 0x26ac4364323831a 0x16741d2471b91c2))))) (q (q (q (q (w 0xc3438d475b83f2 0x15aa38dc00710da 0x223a3bec1590c5a 0x52c529865107e2) (w 0x152c19d871b012a 0xfc46e888b887e3 0xa9438d89c503f2 0x2392152c00710da)) (q (w 0xcec4b282a51252 0x19cc45c42a58e36 0x15cc46e839f084a 0x14743bc8c170a92) (w 0x1b3c366840f0e1e 0x24aa1f8c8e510aa 0x22e44c68d790896 0x10c04a85d30386))) (q (q (w 0x23ec00145498e36 0x27741f88549089e 0x1b3c60286410a32 0x10c003886d0d9a) (w 0xa9444b81030e36 0x1c436830d10aa 0x10c3a6867487e3 0x1aa22a4c09d0c4a)) (q (w 0x223c362862d0cfa 0x25452985490ca2 0x24bc26245498e36 0x2742a483a31a5a) (w 0xa9444b83f10c4a 0x2632152c8550e36 0x52c33a86970826 0x27438d80950086)))) (q (q (q (w 0x1c685886c8297 0xa940f387fb0c82 0x256c3f342a58e36 0xbbc38d81f103ba) (w 0x5621f8c2a5103e 0xfc414845498ab6 0x24ba1f8c2a5103e 0x2740a583a31a5a)) (q (w 0xfc438d86250a96 0x23941f889288d53 0x1f9a354c6a90e1f 0x289c3f88c85041e) (w 0x1d3604a81e705e2 0x23943628e131385 0x21b4317892f1252 0x21541f88897000e))) (q (q (w 0xa9440f86a90e9a 0x11cc2fa42a58e36 0x2542a5814b125e 0x7743f382d307e2) (w 0x1c3c38d82a503e2 0x1c683886c8297 0xdec2e942a5912e 0x1c6c15281e70c3e)) (q (w 0xa945e28854854b 0xa9644b800710da 0x174c34c82991521 0x187c62082c91226) (w 0x21b418686d503ce 0xa6638d82a5000e 0x52c14c8d0310a9 0xa9628c85968533))))))) (q (q (q (q (q (q (w 0x23944c181951075 0xae44ef43f18532 0x23c1af43f187e2 0x23c2047c61f0592) (w 0xfc614c88e507e2 0x21a004c0091c51 0xc346f0408789c6 0x2154177800710da)) (q (w 0x1332239c3f105da 0xc34366883b0c82 0x1c436808714f6 0x207c004829911ca) (w 0x52c176885505de 0xfc42398351069a 0x215440f8203143e 0x52c1f882ed05de))) (q (q (w 0x1a5a004c029000f 0x1f9a0a5c5d10826 0xa664cc895b1ad6 0x65c05243f185de) (w 0x17d646786f088e7 0x2392354c0091105 0x85c67b893f138a 0x144617885108e1f)) (q (w 0x10fc11c82b70429 0x79c178800d00be 0x10fe2158d7a8473 0x1d0238dc2ed18f1) (w 0x1c6c450474d8dfa 0xd140ba82588e37 0x20a4404830b0626 0x1e6e0f38a9c82eb)))) (q (q (q (w 0x1c6c6ad821702e9 0x1244274839282eb 0x269238dc00b091a 0x13bc2cd479f8c42) (w 0x202a3f3c44f0326 0x1f0a3f8c6b905a6 0x1fd64ad8b731366 0x3452405c1cd1691)) (q (w 0x71c570485389c2 0x1c12438c70b0ebe 0xb9417180e703fa 0x256c6b587c2911f) (w 0x21d2489c88d1332 0x3ac1db833f0ef2 0xb4c68b487581da 0x12cc3c9894a9253))) (q (q (w 0x24ae37e89748f27 0x24be4ad8b730f95 0x24ba49fc2ab17d9 0x67c1af492f9366) (w 0x97415749658dfa 0x2c42bc49758456 0x1ac27681269307 0x72459587049317)) (q (w 0x174a111c223055e 0x2c4394498f812a 0x15ea4d2c57b0af2 0xbb440749839306) (w 0x10124e8c96f102a 0x35bc36589830c92 0x109e177842693b3 0x20c24efc77907c5))))) (q (q (q (q (w 0xbcc4ea405b80b6 0x118c077849c93ab 0x287e227869693e3 0xce40d28b33194d) (w 0x1bf400d4a27812a 0x259c2a783149463 0x1b34207832913da 0xc344164a3f8d9e)) (q (w 0xbbc0cf86fd0e82 0x290651f882f0362 0x28fc520830b1061 0x29062778af2947f) (w 0x2032015c61d0055 0x337251fca3f0f52 0x165a018c02f0062 0xb7452c836f0896))) (q (q (w 0x1bf424888a308da 0xdbe2998199027a 0x6640a080311abe 0x293c38d4a538a66) (w 0x58443d890905a6 0x294c49b89b500f6 0x6640a0813d0062 0x166a529c5330dfa)) (q (w 0x230252ac4e9089e 0xd6c1b0813d02c2 0x113c27a4a5b85de 0x2162530c5970b2a) (w 0x29242cc5b3041e 0x11b41b3445188a2 0x6740c580a494df 0x121e31084868317)))) (q (q (q (w 0x137423486bf12ed 0x29c6285856a92ef 0x166a53ac61f1111 0x17c6414a7788aa) (w 0x1ac277899280bf 0x155621585549327 0xe923fac7f510ed 0x1fa404e83d90746)) (q (w 0x78615f81e094fb 0x27224c9c6231325 0x13744ae4a8589ba 0x31e22980c6950f) (w 0x114e37e89f706bd 0x34606880ed08cd 0x15b2233c4eb13c5 0xdac4d1456d82ce))) (q (q (w 0x17b42b6894893c7 0x1234297856d8742 0x1ca2545c4f309be 0x2ef46698983109a) (w 0x1bdc4e14a938a8a 0xd4c02e8d82952b 0xd1254bc44f09d2 0x16c43cf4a9d8632)) (q (w 0x216621188588f3f 0x20b2134c1dd04d1 0x13745514aa18a66 0x2a9e460835c9547) (w 0x1b8c2b188c10d39 0x27dc2cb46e38df2 0x4d2555c6f91006 0x385459c4abb830a)))))) (q (q (q (q (q (w 0x103420483b89583 0x6642998a54958f 0x137c2b64ac98dfa 0x1bf44bf456d88d2) (w 0xd640c688c09597 0x2efa566c6fd06b6 0x149c5d24acf8c1e 0x1a463488b3895a3)) (q (w 0x2aac40184550896 0x211a569c6bf0abe 0x176433a80690c0a 0x2ad256ac8730bf6) (w 0x253c4494ab580d2 0x218456a8ab5108e 0x21cc314862b0c82 0xcc42a948938c86))) (q (q (w 0x267a55ac6d90db6 0x219c1cd844f0c6e 0xee401081d08c6f 0x81c31b837116be) (w 0x198421c85e70bca 0x1d443bc86990d42 0x40c04888470592 0x70c54146378b3e)) (q (w 0x188c4338b5f10c2 0xb244af86f90c6e 0x18de0818091108e 0x11bc31b84890c2d) (w 0x40c04886410592 0x18de4238ad107c6 0x190443080690ff5 0x18dc43b475190e6)))) (q (q (q (w 0x157c04e85f48c6f 0x21bc58d80a71696 0x28ac07c86690952 0xfbc3e287db0cd6) (w 0x40c04888770df2 0x3e631b8ad108de 0x121413381f70a29 0x182c2dc84750fb6)) (q (w 0x40c04886fd10de 0x113c271859a84cf 0x20b40cc80fd0a2a 0x24437e82670a32) (w 0x182c62385b90206 0x14f431e40fd90de 0x99e3058c471696 0x12dc076897b1bd9))) (q (q (w 0x10ac237826701fa 0x3e456883e30ef2 0x81467740fd8fb6 0xebc3fe81770e22) (w 0x29b4291837708be 0x3e421587db1396 0x3e6568846f01fa 0xbb4416819906c1)) (q (w 0x261c07c86fd10c2 0x2446fb80fd108e 0x146456940f98206 0x1be4125848510de) (w 0x21dc4e581030122 0x18a4449836b186a 0x4407c40fd8c4e 0xa4443140f981fa))))) (q (q (q (q (w 0x182451d808b0386 0x3f62dc88670a2a 0x21c352845b10dd 0x1f1c2cf808b10c6) (w 0x2182102c6f7089e 0x2044320820501fa 0xbbc47840fd81f2 0x3f42374205833e)) (q (w 0x3f643b801115a2 0x81c423809d0bed 0x1c2c07981f903fa 0x117c437873710ce) (w 0xf8c237837106ee 0x2b444e58a6d133e 0x21dc07c87db0022 0xd8207ec0fd0a46))) (q (q (w 0x272c125c6fd033e 0x204417989870a2a 0x11bc2dc816f10c6 0x11d407c801115a2) (w 0x117c079426781fa 0x10dc0d88a6d03f2 0x19044c382671596 0x218c1f187371022)) (q (w 0x3e40088ad102de 0x8d2133c0fd08ea 0x148c536884d08be 0x8d63058c470fb6) (w 0x305c4cf839b16ad 0x6c2cd85410a32 0x1de41d4844f09de 0x117c40d43af87c6)))) (q (q (q (w 0xebc4338515194a 0x311c11a86fd033e 0x218c13388470c16 0x2b4423785b902de) (w 0x11d43ed80fd0022 0x1742008c0f91022 0x5be24180fd86d6 0xfdc1cb84391a81)) (q (w 0x13cc3d384a70036 0x116c4378ab509ca 0x254021816f08b2 0x15043ed860f129e) (w 0x1bf4198832f0db2 0x1b6c18f8863033e 0x113c277801a82df 0x1bf40cf816f10ce))) (q (q (w 0x1b6c2a0831f10c6 0x3e440886410db2 0x21cc314862b07da 0x253a0b7c0110c86) (w 0x1a4416742358c0a 0x31434b828b0896 0x2714021854b0d32 0x21da133c6f7013a)) (q (w 0x189c320826702de 0x211c11a864310e6 0x5be008862b0c52 0x10c0b780fd1395) (w 0x19044238235012a 0x190c43986290c56 0x190c3a880fd8022 0x49434c416f8022))))))))) (q (q (q (q (q (q (q (q (w 0x12bc1648a1b1286 0x14443db41258df2 0x218430f89dd0472 0x204432080fd02de) (w 0x44321887301f2 0x3e60cc80028023 0x148c28c84750122 0x4442386cb105a)) (q (w 0x64c37e8a5a81fb 0x3f428c8e0b02df 0x1b343658523105a 0x443668c810022) (w 0x22c52d886281fb 0x3202133c82d10c2 0x1a416f428b85da 0x44670886105da))) (q (q (w 0x1bdc043886701fa 0x16540c9882c80d3 0x24427286cb0a32 0x1bdc008855f00d2) (w 0x20b40c9826680d3 0x4404886cb0a32 0x1bdc48642678dee 0xb3e07e82670592)) (q (w 0x267c28c8dc914c1 0x1bdc23a82cf1022 0x2c4a167c06910de 0x67c40188110a82) (w 0x116c13382cf13ee 0x20b2034c06910de 0xa2c1b042678332 0x99c37e82c90d9a)))) (q (q (q (w 0x9e207ec0fd0022 0x3f443182678616 0x2bfc23a806910ee 0x23d441640118022) (w 0x85c5a882de80d3 0x233404840fd85da 0x22c431409181fa 0x15dc074881a8517)) (q (w 0x1a92167c5270b3e 0x204406f80dd06fe 0xb3c43982c105de 0x11f423c85270a3e) (w 0x181414580110fb6 0x157a167c091108e 0x1504681887717b2 0x70c16e86ad0962))) (q (q (w 0x80c08281070452 0xb021d7c0e50c0a 0xe5c1d7881105de 0x116c2f482e710de) (w 0x2fac23f837f08b2 0x80c14580110fb6 0xb3c04888470c0a 0x2bfc2af887688f3)) (q (w 0x175432083c91a06 0x1adc35686b90bae 0x21bc11481c305ba 0x80c07280ed020e) (w 0x204417383c98c0a 0x11e41b582c105de 0x211c101828b0022 0x204223cc8730122))))) (q (q (q (q (w 0xdac16083c905de 0xe6c21e8d848793 0x3cc39c877b07ee 0x21bc1438397075e) (w 0x1a8c22d82350bd2 0x53c1e4847f08b2 0x1f6c23c890105ce 0x1814101828b0022)) (q (w 0x21cc1678091108e 0x7c0128228859f 0xebe6d0881a803f 0x167c1d7847b0d49) (w 0x1814689801f059e 0x211c00887db0406 0x23c443b42cf8122 0x2af455f43c98322))) (q (q (w 0x4404888470c16 0x11e614e8614887b 0x4423e843d0d95 0x37c06e879c887b) (w 0x148c416816f1022 0x2fac23f85190a4e 0x443ed8abd087a 0x244423860b0516)) (q (w 0x1a8c22f83ae887b 0x3741488810890b 0x11fc293881b095f 0x182c14587db090a) (w 0x940e18091108e 0x1a9225bc011087a 0x10f425b847b0b7e 0x254308443d8022)))) (q (q (q (w 0xb3c45a86ca88f7 0x11f41b5843d10e6 0x148c07c44b78022 0x3e641684750a32) (w 0x15c0fe83810769 0x19cc433860f159e 0x37c07c8ac310de 0x9a40648c5d1022)) (q (w 0x211c3ed81c303ba 0x10f443984b70122 0xe06008828b059e 0x219c56386290ff9) (w 0xf6c08381fd0d96 0x30d467780f90bf6 0x204406f815713da 0xb7417786ad17d6))) (q (q (w 0x24442387db0582 0x10f443984b7012a 0xa2c1c084af059e 0xe5c31240118022) (w 0x219c3078057076a 0x244423847b070e 0x4443b82cf096e 0xa2c16082ef1022)) (q (w 0xb7416882d30f6e 0x461c0843d10e6 0x2182048c7f70425 0x1afc54340118022) (w 0x21bc03c881081f3 0x21ba167c4dd09d6 0x157c1d1438180f2 0x27424486f10cf2)))))) (q (q (q (q (q (w 0x133c00843db8dee 0x14c42958b38887b 0x12de26a8aa0895f 0x21bc23484b30919) (w 0x211a25bc4b70986 0x6f402185159a06 0x265c13486b911b2 0x13ac4a3848d137e)) (q (w 0x12f442345bf8362 0xb042fac7db05e2 0x18462a083d08bef 0x1aac1c48b39171a) (w 0x1234249899708b2 0x18942fb84eb0dee 0x12dc43085bf10ee 0xea420a83a310de))) (q (q (w 0x62c53b80a48b7f 0x13c43168a7d0fee 0x1ae435581bd108e 0x1bdc592848d137e) (w 0x105443783a909d6 0x185670783928bef 0x2182315c6f90515 0x11ac469462d85ba)) (q (w 0x6dc498463787e6 0x1abc3588a7d0922 0x152c48d86370efa 0xb440488a7c8c6f) (w 0x18dc31686b70d66 0x2462a58861052e 0x1df42488cb31565 0x4c435786b50d6e)))) (q (q (q (w 0x21841d1862b0122 0x192401084208123 0x170c1da89f318aa 0x241c248836b0b8e) (w 0x82410385e5108e 0x298c1cc84f10bea 0x1f6c2fb80910b3e 0x105443784b70752)) (q (w 0x21842df88730c12 0x6740ed859a8043 0xee403881b70872 0x12401681c31262) (w 0x1aac4a3809b05b6 0x1ae40de849306d6 0x24627583a9091a 0x13c404882ef0515))) (q (q (w 0x123435c81bd108e 0x8443b81b109d6 0x21bc25b83a910c2 0x16fc4398609082a) (w 0x1bb40b4856a8043 0x26e4a082dc8123 0x35c3db81bf1389 0x145c4ab80450182)) (q (w 0xea427b85650d7e 0x1b14235838d0042 0x218c37d86ee8183 0x156c5328bdb0622) (w 0x265c26e886f0d8a 0x218a06bc0211022 0x211c16786fb1c32 0x21bc06b854b12f6))))) (q (q (q (q (w 0x20444cb80c109ba 0xb443ca40c18042 0x11404a82bc81af 0x3942a0886f0962) (w 0xca44f6896714ca 0x21dc01088110752 0x218a098c46b0182 0x21840fc88471882)) (q (w 0x21dc6778d030116 0xe8c19482e8837b 0x6f4279804310de 0x32f406088770262) (w 0x30601088110752 0x11b423589411581 0x218406084910d6a 0x124445586148183))) (q (q (w 0x218c1b7882c8263 0x30432f841b0116 0x111c36541bd90c2 0x11843d086ca837f) (w 0x1a9422c849083b7 0x21cc30485c306d6 0x1d641db428b8182 0x102c1dc80530436)) (q (w 0x6fc141840715ee 0x76c173849d02a6 0x54e30480ed14ca 0x21ba0dfc2ed108d) (w 0x16843658153150a 0x1f6c14586a30b3e 0x30443984b708ea 0x36b20a9c0211022)))) (q (q (q (w 0x200c34e88770cc2 0x27dc2c3858d04ee 0xbb4483848d06c2 0x1f6c43189870dfa) (w 0x262470c887683b7 0x15c029884703b6 0x21840de80211022 0x21cc0a986490c86)) (q (w 0x14e542886f0182 0x4443358a2b0d0d 0x1f6c0ed88470437 0x14c0458649037a) (w 0x2a1425b886f01da 0x8440888610c86 0x14e060887302a6 0x14c0538a531059))) (q (q (w 0x14e430808b10c6 0x26fc1fc81f905cd 0x13dc43b86f900f2 0x12540d880ed0746) (w 0x54e01088110752 0x15c37c81bf00d1 0x1a64f6811110ee 0xbb4541895b1261)) (q (w 0x202c6f241bd82fa 0x325c0c781f507d6 0x6f44238057076a 0x230413b806901ce) (w 0x5040b6818511c6 0x20b4248836b0236 0x12dc1d487db0cd6 0x8440888730c12))))))) (q (q (q (q (q (q (w 0x3040a9886f08d2 0x1924214405380a6 0x2ed2034cd6f0d96 0xa1417140c182e2) (w 0x63e5a6832f0db6 0x358c0dd802f0f6d 0xa44177895b05b2 0x2182017c19110c2)) (q (w 0x6c41e441bb85de 0x13ac27081bb10de 0x2ce46638860837b 0x6f4093852f0a6e) (w 0x19c28441bf8322 0x124c433838506fa 0x6fc0c881bd0042 0xbc1ad40678376))) (q (q (w 0x44269881105de 0x218437e8ac910da 0x15d470e402f8332 0x128439880690d46) (w 0xfdc20c8a8f0982 0x9a466888730b96 0x19ac43087db0b52 0x6ee07682e5064a)) (q (w 0x211c48d82031389 0xea40dd82d3137a 0x3b417381f910c2 0x137c43781b110ee) (w 0x13a403388110966 0x118c26041bd90da 0x334400e85cb0e06 0xb4416988470f6e)))) (q (q (q (w 0xb9c0de82dd1506 0x3b443083a90cd6 0x204425984df10de 0x6f643684e900ce) (w 0xbc40888fd0375 0xea4045886300ce 0x1b3a0ddc86f10da 0x12344de85191c16)) (q (w 0x6ec23682d31236 0x6ee4368861122e 0x2a2c4b0850d0919 0x11a442183a109e6) (w 0x6fe43683d90376 0x6fc23489e3091d 0x245c43981c30376 0x11120ddc86d10c2))) (q (q (w 0x1b6c21883310166 0x21dc1dc822d0362 0x20441fc866100ae 0x842788403074a) (w 0x219c1c983a3096e 0x21cc30581b70376 0x25042d4893110de 0x1234355846d08d2)) (q (w 0x26fc0e187db10c2 0x21b4249803306d6 0x6fe227869c836f 0xde401380230225) (w 0x76e23688ea8047 0x3ac6b9854d02a9 0x9a627488d082ab 0x2732141c4cb0021))))) (q (q (q (q (w 0xe044e1428b8dee 0xb3e279856c852f 0xba64c386230d31 0x16542cd856308a1) (w 0x283406b436f93ee 0x6f441643818d72 0xf2623a808b10c6 0xe0423a81bb05b9)) (q (w 0xf2441681bb90c2 0xb9c0d388748703 0x223c3828287038e 0x2d5c67d839b0eee) (w 0xf2630582031636 0xb3c279850d14fd 0x4021fbc7910742 0x1a821fcc46d08d2))) (q (q (w 0x240c46d86510b9a 0x59c46083f9091e 0x14c4295801b1672 0x84275819f08ce) (w 0x218c37e886705de 0x1e433e41678116 0x1a74437856f0c72 0x219c1ff86711392)) (q (w 0x14c04588631182 0x1bf40c689f70b0a 0x2044433808b10c6 0x2adc2cd418d82ce) (w 0x22c43186fd031a 0x21da0c6c8610702 0x7e402987bf0652 0xb94250839905ce)))) (q (q (q (w 0x150425b808b10c6 0x129443780ed10de 0x219c0c684dd0b06 0x21841c081671022) (w 0x218c5558c10831b 0x3b40c68ab70116 0x59c40884dd10de 0x14a0b3c38110c2)) (q (w 0x2adc2c843f9895e 0x218c37e818d02ce 0x233c14b41678116 0x1bf4433828b0d86) (w 0x21da0c6c08b10c6 0x137449a42978f52 0xa5c437840388d2 0x219c010881110ee))) (q (q (w 0x2adc0108811031a 0x59c22a838110ce 0x2184045886307f2 0x2aea010c38110ce) (w 0xe4c09f81410016 0x21bc23484910236 0x189c23785b902a6 0x14c36683f507fe)) (q (w 0x1b3c41685190a4a 0x21840458863173a 0x2e010838110ce 0x86277819f024d) (w 0x552029c31513d9 0xf620a9c1710662 0x156453586130a2a 0xc8c2cd801b1182)))))) (q (q (q (q (q (w 0x10f443386fd089e 0x67c25c886f0966 0xa0c00884d31022 0x22c431800b10da) (w 0x21dc37d808682ab 0x219c25c886f02aa 0x218c21e80110506 0x2e005886d0116)) (q (w 0x22c4318283005d 0x6f40dd4011905a 0x21b40458863105a 0x45438140118022) (w 0xfa43b282af12ea 0x183c25b800b0fb6 0x39c008886700ae 0x22c43180671022))) (q (q (w 0x28ac423402f905a 0x456045886301fa 0xabc4ba8bf30e05 0x183c005802f10e6) (w 0x39c008886700ae 0x22c43180671022 0x1f6c1f48765105a 0xbe35982dc8017)) (q (w 0x21dc0e186f91386 0xc4419482031af2 0x1d9417282e7055e 0x211c3ed83e90016) (w 0x2044008886701fa 0x20b4045886300ce 0x21ba005c861022a 0x3b41b585190c76)))) (q (q (q (w 0x33442208c970b02 0x183c60e800b02ee 0x211c033881100ae 0x218c430882d01fa) (w 0x10f443684b70116 0x1a1a005c01110ce 0x3b45fa8111015e 0x6dc6bc84dd10de)) (q (w 0xc406b82dd0386 0x2c0cc85330282 0x3f44238057022a 0x204425b87db10c2) (w 0x219c21e886d00ce 0x20b404588630022 0x4610882328017 0x2372018c1b11109))) (q (q (w 0x248442440678362 0x20a40d8882081af 0x5560eb879e822b 0x32f416882d307f9) (w 0x1afc20a8957115e 0x32bc09141678922 0x61c239418d8242 0x19bc0488b8c836f)) (q (w 0x1ef42a3842a8123 0xa145a68669149a 0x167c6d18b550bca 0x117c22e87fc8377) (w 0x146c23f41bd88fe 0x8ce27e857e83af 0x15e2141c5450db1 0x160214bc50309fe))))) (q (q (q (q (w 0x91c21542338466 0x207c26e88208663 0xfe626e89488703 0x22821fec9a71045) (w 0x11fa203c8990362 0x1d4c1db4421896a 0x260c6698404887b 0x11164658864880b)) (q (w 0x1d7a228c2c30015 0x11fa230c0dd0a4e 0x13441b88ced090a 0x320436744638c1a) (w 0x7f40de44678a46 0x98c33a822506d6 0x1904323864d04c2 0x11ce4f0800a837b))) (q (q (w 0x1a42a28cd313b1 0x260c1f544a58a46 0x2b2441744af99a6 0x220c26d887d09b2) (w 0x12de045887909a6 0x1b4a17fc32905fd 0x2e7415087850a4a 0x2e743c342a1861e)) (q (w 0xc3c67c864d0c8e 0x2224304887c8983 0x62e0c5801a89e3 0x1e02281c08b10f1) (w 0x19bc4884509861e 0x2d0c05285b71a8e 0x112c2b1855b0fe6 0x369c2cd8595128e)))) (q (q (q (w 0x3114312450d89d6 0x2aa441783970fce 0x12a4053850d1106 0x1904325864d1112) (w 0x1f7c36786cd0a32 0x1bec1af450d980a 0x146e1798515833e 0x85225ac4b5172d)) (q (w 0x26405f85479376 0x1a7c20b84571102 0x78e0f1800a8a9b 0x15ae4108df711b9) (w 0x230a2b6c5b306d1 0x160e47688f70bde 0x23a41d0809d0671 0x183c2fd89c5117e))) (q (q (w 0x16ce496800a8b0b 0x64007801706c9 0x33e067800a8b7f 0xce20aec4e902b9) (w 0x19142da84f30746 0x19d4498898e8b97 0x23022e6c9dd18ba 0x23ec35085970aba)) (q (w 0x113c47f45e58dfa 0x3b425d810e8bdf 0x160c2fd8156821f 0x7e404a860b0b0a) (w 0x279a25dc2030c1e 0x13cc45d88dd1a1a 0x254496800b0976 0x12ee2fd82030c1e)))))))) (q (q (q (q (q (q (w 0x182c2c2887f0b05 0x183c25d892d0016 0x17ec101809503f2 0x161461a85828beb) (w 0xe8419c86610c1e 0x17d467e860b11d2 0x160e0fc85fb0406 0x7ea2c2c60b1111)) (q (w 0x17ec2c28095148e 0x160c0fc82030c1e 0x7ec279888483f7 0x21720fdc2030b06) (w 0x198461a421f843e 0xe8c19c88c30b07 0x1fa40fd84950c1e 0x80c04a81f90bf6))) (q (q (w 0x113c0d8888c8b0b 0x93c16186590d42 0x1c1b58d8e8beb 0x223468686c10cea) (w 0x1dda003c00b0362 0x2a64087839d1786 0x2394414879301da 0x8840fe803d1232)) (q (w 0x7e43f481fb0c1e 0x17ec2c2815d012a 0x3532087c2170406 0x6f22fbc0ed1786) (w 0x2144365847f004e 0xe742cb87790a32 0xf44fa8a990a82 0x80c30782210bf6)))) (q (q (q (w 0x6f60fd84b908b6 0x91c33387890f79 0x88617086db0d4a 0x6f42a082a5133d) (w 0x80422d822113ea 0x7ec305820303fa 0x113c47d810f0d52 0x17d4005800702ba)) (q (w 0x17ec3f481fb042e 0x1614101809503f2 0x342c00540078676 0x2544f387190c82) (w 0x6f61778912821f 0x29b42fb8115111a 0x6c408788e508b6 0xf400386fd097e))) (q (q (w 0x7ec24a860f03fa 0x2540fc85fb0fd2 0x27d2003c5850406 0xb1c18e82e10aaa) (w 0xc3c59b8dcd180a 0x2284446892d0016 0x17ec3f480070ae2 0x7ec101809503f2)) (q (w 0x43c11089ec821f 0x80c30581fd0402 0x62a087c1fb08b6 0xc7c24f881509de) (w 0xce433085e10db6 0x2a644fa83970a82 0xf40d8844f0442 0x80c0fe820103f2))))) (q (q (q (q (w 0x116c305860f0bf6 0x228208ac1fb0972 0x43c08a82218116 0x2540fc85fb0fd2) (w 0x43e00385850406 0x1c6420382a10015 0x1c087870f02ba 0xf410b87e90b0a)) (q (w 0x7ec24a85fb03f2 0x28ca003c203012a 0x2272087c54b0df2 0x1fa4357810f043e) (w 0x182c2fd820303f2 0x33da08ac00719fa 0x29542cb88251b92 0x6c437e844f0bde))) (q (q (w 0x2c323886882bb 0x1a844cf82c3004e 0x1b2c5618641081a 0x28fa150c1b10dfa) (w 0x14641508cf71592 0x87c44e88fb02ba 0x45447b81b1089e 0x182c0fd800719fa)) (q (w 0xf410b85fb0c1e 0x14a003c20303fa 0xc341948d0b173a 0xf4292871e807b) (w 0x14640b78840807b 0x456227818a80a7 0x2a0aec94d0015 0xaa412c416f8cb2)))) (q (q (q (w 0x31fc1908b848317 0xc640bf86dc83f7 0x87e18587cf03f6 0x18c0c181730691) (w 0x18a436c406383f6 0xd240bd85750f16 0x35620bdc5250686 0x1b340bd8a9d0682)) (q (w 0x87c3e78b9d0d9e 0x7b4005417b8616 0x7ee1ec867e83db 0x87e37b855f02b1) (w 0x96637b855f0de1 0x52a150c2c50015 0xa96021814b8cae 0x2972154c977103d))) (q (q (w 0xc2c30342c38732 0xf6447d42c58626 0xf5419b4319889e 0x5ee0bd88148643) (w 0x33bc36d81f90fc9 0x2e1c7108782866f 0x1bec19043398db6 0x11426782a88643)) (q (w 0xaa637e80871032 0x2bd449d8a97103d 0x20a44aa8a9a873b 0x20941ce82a907ab) (w 0x2062154c4b31636 0x135447e8a7b1c7e 0x2c6c41284b30552 0x12b4238809a8553)))))) (q (q (q (q (q (w 0x1b6441486bf0fe2 0x2c6c4128a9b0a82 0x17ac1cb82e701ca 0x1eea1cec6050406) (w 0x12041d4801f1a26 0x1f3c40f84f90a46 0x974563864e880f 0x1cd43cc8705009e)) (q (w 0x26d440b404f81e6 0x984113440d9a6a 0x324206800b04c6 0x1b3c3658641009e) (w 0x13e2ce88250f9e 0x205c206c2d119bd 0x1244079838d0192 0x1474292842b0e6a))) (q (q (w 0x137c40c804f0a32 0x12541ce840708d2 0x169c3518b1b104a 0x8d410185eb0b4a) (w 0x26a027c6050552 0x284c28c84911146 0x1b2a1cec3830b3a 0x146411386cf04c2)) (q (w 0xb74248800b0386 0xe74169846d149e 0x1c2c6b4439d8706 0x12042bd8983003e) (w 0x20641ce881f0a46 0x208425e80ef0932 0x209419d87cf009e 0x17ac2d386a31636)))) (q (q (q (w 0x240410182e7029e 0x13e30282a9046a 0x120400f8d1301c1 0xd72070c6a30f9e) (w 0x1ff45e4829d0dfa 0x1ddc0cc839b01de 0x147c293842b101a 0xb9c3e783a901c2)) (q (w 0x9f415384a881c3 0xeb450e822b03a6 0x3cc00080cb0906 0x10ac21787350e9e) (w 0xb9c0a7851f0a4e 0xe6430289010406 0x7c689883681df 0x80c1cc80ef0902))) (q (q (w 0x38440c40ef8c0a 0x169c35187cf01de 0x240410183110b4a 0x13a401540e18c0a) (w 0xe044bb83d481df 0x3bc40c83991042 0xe5c02780e1103e 0x209415482350bd6)) (q (w 0x80c30282171636 0x13c0458814809f 0x9f419f404f9026 0x41c082801f1776) (w 0x364c5e487ba81c3 0x25dc36c88f681df 0x11bc470851d09fa 0x41620785a507ba))))) (q (q (w 0x4144eb82a70879 0x1b3447480ef04fa 0x3b407583970d9e 0xb9c2f585a71002) (w 0x33ec11a8b1b1202 0x2102082c2030c0a 0xc4437e835d0332 0x3b42f580ef053a)) (q (w 0x8d42d3880105ce 0x1814480820319f6 0x7c51b4107913a 0x6b43bc870b0736) (w 0x1ad89b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,990908476992716841),(3,7046766631),(4,140751716917332),(5,1409068),(7,128657491853445),(8,55617081744409742328004710),(9,77378373754331615926157464),(10,1026919682362613907),(11,128657491853459),(12,128657491853475),(13,9445732883617782431840),(15,468396903785209861),(16,7416460413524660781152),(17,802211744924353257518410235929),(20,14228652116),(21,69218973125754597615665304),(23,16845807780),(24,117659824808033),(27,9445795941159391469737),(28,468422745127460871),(30,8523620397),(32,9445791439210440949862),(33,15638241382),(34,13423403111),(35,1144045712696524903),(39,684607623412391960),(41,68915892976481966750433373),(42,8707894643664815759462),(44,5354813653491273922465216791248900),(45,105559626350633),(46,14362927207),(47,70124486732196270763614341),(49,4685909879624235851782),(51,963886877013450836),(52,224307150815322),(54,756688309946753156),(55,900803498022609028),(56,900812294115631236),(57,481942341511651369),(60,9445881440274957803545),(62,108312365498509),(64,60147896844955885601366041),(67,9445881501855260352608),(68,217707530289158),(69,65),(71,5192928277172987617382515602620519),(72,633902378359595184928595820641),(73,1823983139865886726),(74,15369789542),(75,6346396120018836447364),(77,1031440325292736658),(78,17114718310),(80,9445602261633181343881),(81,11476992167),(82,11678236816),(90,9445795929614049452201),(91,633902377547699725215223488665),(93,2109620689267213677705731158253574),(96,3579082731499055996953),(98,1153052362330144913),(99,905316444572622988),(103,8707894637618642337836),(104,14647120164676905934871),(106,14362566807),(107,6641584530653377765421),(112,17281748953241865536461449462783582224),(116,6577365011),(119,141574580194019159500872293211089466966022),(121,1252047977959325714),(124,9408807868623033122912),(126,106115020169260),(127,117658348617879),(128,117658348609682),(130,8412210750199441989657),(131,564533907174652499584063184921),(135,1148555357423411302),(138,77379443782593026330927200),(139,77379960309448088193933488),(141,125357748953229),(146,77077728908576628560568423),(152,586852495510515058780119933106),(155,71334777610872353639850046),(161,4362567728),(162,1947272272896231458111050769104902),(164,4021719004379605180441),(165,9445804950009323208909),(166,2743307479010192540067842427035027538925133892),(169,69825498177561),(170,1031441426146468003),(171,1108013066849607782),(172,1153061709118423142),(174,9445777926757928804396),(175,436897547534540832),(178,60453338465722317271195801),(179,42374213535088143212257141245412286596),(181,21103746043025664333762027195264606214),(183,15906676780),(185,15089873537195483340806),(186,139650124816510),(189,105563317854232),(190,12148088995),(191,237713201929364845971105841158),(193,224306882117677),(195,88521357631584),(197,19647332235245782770712582),(198,65289373785574159936569476),(199,38387305919409498479525894),(201,88521223381088),(203,88521223315552),(204,106113677893728),(206,88520954880096),(207,106113677860960),(208,106113677795424),(209,5940563246247708852321),(210,9076870068534930620518),(211,468396903785332753),(212,463910897015136281),(214,79328117703568625106851108115179673952799404933136390),(216,8523620439),(217,463926291855646756),(218,130307497607301),(219,95668317429856),(220,8707917141872414662796),(221,17614380569795092138529374129323819024),(222,9371977419874140102782),(223,9445804952206467006560),(235,3579078226249960276036),(237,959382731254735013),(240,7416419875081774465177),(241,125905424130092),(246,125906229436460),(249,9445723876418326364256),(250,2109583546532046639790623922790416),(251,633894216818887559941291032672),(253,1071980970558169190),(258,1148524019999514720),(261,314467599284167380328081571844),(263,92919941062758),(264,96218610196582),(265,95668787273890),(266,95668720124007),(268,977398229208604758),(269,1947329218741800447077515733827590),(271,1148555358362189920),(272,17047224446),(273,534974393573084161283436055718647067443206),(279,9445732883617312669792),(281,436899197540237344),(282,60480052543529),(284,70126146961678702662951015),(288,4026916909),(289,55528491655203),(290,4685932387175938465818),(291,7449960530),(293,869295894964674656),(295,125906229502054),(297,7248552027),(300,1148548761293144160),(302,3837197511650619736072),(306,1062975419295498403),(307,116556756066369),(308,1031444725486919776),(309,959366236768223379),(316,954832945695694908),(317,9076870068534930358374),(321,69826371133531),(324,1564694),(325,140203504885856),(328,106115020128409),(331,436899197540261968),(332,1031440875249901652),(336,1153052360249057324),(338,9445804948359854268518),(342,3578961109017128280070),(345,436899747295649815),(346,106114751733918),(350,1108011417582166118),(352,125906430894124),(353,495452590638293065),(354,4362403846),(355,6107603004),(359,76774833294336121321078881),(363,106115020169379),(372,77380034168475377247715372),(378,1368126),(383,8523317290),(385,454910296507916324),(388,8523194394),(394,4021795573820748693527),(396,905329638778912864),(400,9408708773487171674208),(401,77379222417164391754752096),(406,8523079703),(408,1769975682492416076),(411,9076816006641059938366),(412,38387305941928596128383036),(415,1697253590914048327684),(425,8449568162992670687328),(433,108312768168068),(434,109412279795844),(435,116009349562500),(436,124805442584708),(438,8560320691627378376857),(439,633902377252655413823825887328),(441,3394597273063909433349),(445,15235195044),(447,31133492715769044853112836),(453,6778748973),(455,571979694342275076),(456,954875284611965060),(457,1026932878649892996),(458,1108014714238320742),(461,179226167279687),(463,179227241136199),(464,118210990497894),(465,14362935495),(466,9076870065234516426854),(467,11476983911),(471,17282012711236722370681126024577597444),(473,9445602261634255036512),(475,1783450743219552262),(479,1148547111690059878),(482,631420753780200194819241025624),(484,255046176642897868408760614916),(485,74357129229057803381031049),(486,990887036516016261),(488,463922444504809545),(492,15638012006),(493,9408740301982292295776),(496,1148543813423792230),(497,217710416576588),(499,274854729018917189512484692007),(500,1751925545827958790),(501,1765436344710070278),(503,222658218901580),(504,8449563654994997223508),(507,534855084593306870114079785057),(508,9076798001594171441248),(509,120407396073604),(510,1182081069105517790333641173039542949894193177),(512,463910896545333273),(513,968391031295828064),(514,21103644608692307332134860722662522886),(518,15369412771),(520,30224768970496094926585860),(522,120960709206169),(523,1153052362061488304),(524,1841997538375368710),(526,1049464070926041191),(528,3579082729299831832644),(529,128106594902118),(530,360328107062009881),(531,7121298995898702078105),(532,224307486343244),(533,216061149134924),(534,220459195646028),(535,213862125879372),(536,572014330435149860),(537,990887036314665093),(538,13299659921938696804286468),(539,905329639316308121),(541,66801121495539135792324710),(543,4649079464413601824814),(545,1513254010118275088),(546,65893098776080030759108748),(547,3911142140323983687756),(549,14027432032),(550,128108473950310),(551,14027399264),(552,12953460780),(553,7121298997547969658976),(554,14026940512),(555,941364485729419361),(560,2048768510207443320906212068868100),(561,30528771529025052471402502),(563,98967590019157),(567,4021867644610805334060),(569,1044961020786016300),(571,77077802447843943877451836),(572,40878588658329509370252511807982084132),(573,125907236061286),(578,2109620689267213722756571442757636),(579,8449599694788474773668),(580,15637749862),(591,26599578147836220802277382),(593,8375790200495499944038),(594,8275537585588816029543490501459974),(596,32039854976019803309998086),(599,970583377773602639245276856326),(602,477900472245684983484025331797),(603,12080324633),(605,69217681367217448620990503),(606,31133418919791601765392390),(608,436895897461563398),(610,9408902453010965528678),(612,3726679202636424093716),(614,5192928279288607828726964837687384),(619,3837359656632313913361),(622,119311441764448),(625,119311441666144),(626,119311441272928),(628,119311307448416),(629,119311307055200),(631,119310501748832),(632,125357748813929),(633,16577650790),(635,977398780306587745),(636,977397680794959969),(641,1573044),(644,29016618026728600356716550),(646,191585237297865942566070496444039361257709954241241118),(648,1031423831812808851),(649,16577372324),(650,77076142299430157857005664),(653,77076142299425759340732512),(656,507911),(660,633902075020948267349203140680),(661,121510733455456),(662,121510732996704),(664,121510330736736),(665,121510330343520),(666,121509793472608),(668,995415378645057633),(669,121510263226465),(670,1765480877145587718),(671,9445602261633785397393),(675,574459795310156353696095600743),(676,9445881521097921052768),(677,17114783846),(678,5192886188118604533578424067612769),(681,12913153249393756520478),(682,38085074460002242498494494),(683,12913288357382577635358),(684,122610245099616),(685,140202699612256),(686,122610244640864),(687,140202699579488),(688,122609976205408),(689,140202699120736),(691,9224389968582357172326),(692,653078574978506756),(693,963886878691082305),(694,124804368728166),(695,1144036915530088606),(696,141304291393633),(699,3837377684775725506565),(705,1958015),(707,122610110439520),(708,122609573568608),(709,141302076940384),(710,119311038685280),(711,141301808111712),(712,9445732885817342951520),(713,8191345279406278180960),(714,9445732885817342558304),(715,9445732885816805687392),(716,990909029500002437),(717,9445723876418527690848),(724,815242252061605928),(725,2150187987981557529105749931769860),(726,131407277514854),(729,1044961022799421484),(730,16040943718),(733,70125113998057619821199513),(735,128657491853511),(741,1058473469204021350),(742,71335183677943752227496038),(743,69825834000444),(749,68915856024422285364953133),(750,140203773485158),(751,61029808226375),(752,16040452198),(754,584377824357790933357278576736),(758,7969961829224621981798),(759,9445723868171183792224),(760,69217792367483099658092646),(761,1031441426146426982),(764,9445881498006969516134),(768,1148540513479434336),(776,1004359347591594057),(777,633892101309401717029830402217),(779,9408902454660233035878),(780,9445881498006969508009),(781,1062975419899781222),(786,140203102093414),(791,129757741351014),(793,32644834507276465109377092),(794,1044961020786155693),(798,279245718563192836),(820,1648386740300103726),(821,253977),(822,129207046316134),(825,8449577170191053504614),(826,1062977070777794662),(829,5192871329514251331994331001659550),(832,17280937614768967170459658445016678406),(839,9445764386822726983849),(842,3984965150914137309189),(852,17181605972),(862,125905692598374),(864,1062975420436652134),(879,905332938588864598),(880,74354915308977698025840665),(881,77078282328929733648588896),(888,1153061708313116862),(889,8191322758109136601190),(891,17249067104),(893,141304358510688),(894,17248559200),(895,125907236135081),(896,499956736397221924),(897,1512808670923533189124),(898,1769933346462285828),(899,9445795942809665667199),(900,27202085455049002116497412),(901,1787947744971767812),(902,58337091042556414965039261),(905,262474119626695481120495026180),(906,222847947635388947155938050054),(907,633902377916810256422140182630),(908,1031441426146500710),(909,68916889244808478203207776),(910,3350793),(911,753709),(912,74357498213472274188902502),(913,262473817026188621641226010630),(914,217710081089596),(915,14757800630218742456338),(916,19344510362924130062434310),(917,15052948535398095282194),(918,609135717120774578350027063398),(919,3252501),(921,468429893160771625),(925,3350807),(926,1301589772346810386),(927,3219739),(928,1153027619828375712),(930,3350811),(931,1153052362061512813),(932,990904631185113245),(933,12818505753),(934,869295894763405408),(938,3350821),(939,17946687566265440769844575520956989480),(941,9076870049834910638119),(942,3800358074945334747161),(943,30529029805961730265759748),(945,3350827),(949,69826371133527),(950,7933005282983690838118),(951,1031432078418583654),(952,3252549),(953,3285317),(956,3252551),(961,4095654622005155168302),(967,3246847647099859902472),(968,9408807862025627959398),(971,15053020601789300105250),(973,1058473471150301353),(974,2109620689871344523598971118075908),(980,8523538457),(981,432395047888453677),(982,38387305919409498479984711),(983,3285359),(984,9445732883614561083488),(985,1053962173263970376),(986,77380661420849020255346832),(988,11879653534),(992,756693807639068712),(993,1144003375592931454),(996,1026909785281298532),(997,89070912028804),(998,1153061708111528038),(1000,9445804952204587901030),(1002,963859390498111574),(1004,9076870068531105128550),(1006,1108014716520284262),(1008,423386749323493401),(1013,869294245495906437),(1014,69218862391245859177250918),(1015,436900846807654432),(1017,98966919331972),(1018,1144015472569597996),(1020,30528513162003185708171270),(1021,1062975417483559014),(1022,32039854976013205434843140),(1023,118761551593565),(1025,140202632290479),(1026,3579091737044815364113),(1027,9445602259984987791520),(1029,3837377653436489867269),(1035,729666712316706840),(1037,17282012686477014558567416227942154244),(1038,262470491963549731164600287238),(1041,3911115112128210075664),(1043,729663412841750553),(1049,864780198695960640),(1052,128657491853468),(1055,1062975417752035430),(1057,968391031362732128),(1062,572010485164736543),(1065,8449577176790941769861),(1068,968384432145981542),(1077,1031445275377049801),(1080,8052366703741283840724674212315140),(1082,17282053211670352175888638409577644036),(1085,990909026882699396),(1087,8523522093),(1091,999917329072070758),(1093,1148524020201029785),(1095,14499420087654270681092),(1098,3984951630217771065385),(1101,1153052361860161737),(1103,97318054715554),(1105,120960574849203),(1106,274854729092956392677437677604),(1107,6778667043),(1108,574473094970082794893888233608),(1109,130306423800013),(1110,7416383839136856023180),(1112,8191327264458147430550),(1113,109961364119641),(1115,77380661164109754017366173),(1118,9076766468696171503718),(1120,12953460894),(1122,1144035809843478612),(1123,9371999953267587006560),(1124,628943666104088004931225632864),(1125,11879686302),(1126,99517144965164),(1127,140200686117008),(1129,8597173647378755453093),(1130,70125667436400930001584260),(1131,106114751766686),(1132,8560320698775345209508),(1135,1031441424670032005),(1137,106114550341789),(1139,436884901003075609),(1141,950359038520238226),(1143,436889297707253777),(1144,140200686059680),(1145,8634121187518869840077),(1146,9445881489759491457181),(1148,65289927187899670831825049),(1150,117657945514073),(1152,6912720937),(1154,106114550341785),(1156,117112149622939),(1157,884801),(1158,9445602257235738886297),(1159,1841990940500213764),(1162,7969862734087149789334),(1163,1031443076219478197),(1165,1026915284316102803),(1166,77379960349964539169898641),(1167,3984965149814423920681),(1168,486445391383207977),(1169,1148524019999678617),(1170,959382182841319577),(1171,125907034874025),(1172,9224480046622352777363),(1173,8781713156154108223584),(1175,101167217877148),(1176,108312969625746),(1177,15905554492),(1178,972895731106513023),(1179,1153027620231028896),(1180,1053962173867958469),(1181,117661167190105),(1182,633902377842847635892402389033),(1183,3837386673830085402632),(1184,1031440325292630162),(1186,29318664942133926516883462),(1189,1144024266716463193),(1192,75566055071195379099230367),(1193,120960776315059),(1196,56628070391844),(1197,12349513875),(1198,9076770979996407218326),(1201,69219342060636069860417682),(1202,7121298997547969486944),(1203,1040478),(1204,65288783422205408773849233),(1205,9445804950007913652393),(1206,990898032504709265),(1207,833265447134036008),(1208,7859218300090709098632),(1209,128106594992228),(1210,6166110030383342991776328167063560),(1211,1148536116775272544),(1212,8781695123062424666214),(1213,56630687637529),(1214,9445881521097653338208),(1215,9445795925764081000544),(1216,101716168220736),(1217,436900847076179985),(1218,69218419556783805007446152),(1219,97318120980524),(1221,7859218300091782922393),(1222,71335183677961896250147016),(1223,1062977070777532518),(1224,486447590608248900),(1225,905332388095271008),(1226,896273507364388902),(1227,120960977666261),(1228,125906430894243),(1229,9445602264932790018144),(1230,486444290798067748),(1232,106114751668377),(1233,56631627382820),(1234,1967626492090138448963675242037254),(1235,257520848017082000808675057681),(1236,118761551593619),(1237,6778486829),(1238,941364485729673313),(1239,905323042515001497),(1240,8523726913),(1241,101167217877155),(1242,12148121763),(1243,8560320693827207323829),(1244,9408812373323179147414),(1245,8560118009301034098824),(1248,7859218286896569565320),(1249,1153061709118160998),(1250,140203101831270),(1251,69825498636350),(1253,436897548071370772),(1255,139650862153791),(1256,833265441161150488),(1257,125909316288644),(1258,869299193029853337),(1259,31435871668047057271332887),(1261,1648386740300103743),(1262,1062977070777671843),(1263,179777265418316),(1266,1031441426146500777),(1268,70124745022643749386526856),(1269,117112082825309),(1270,1040406),(1271,1148532816898154592),(1272,51682952798227),(1273,3837319124235667931153),(1274,51682885672982),(1275,106114550341728),(1276,499958389490360388),(1277,9445804952206936744094),(1278,59380540940324),(1279,490925347752419354),(1280,959377234703097949),(1281,986407079945846880),(1282,77379443800615123703898208),(1283,8560248627436069265541),(1284,8707921674611717644457),(1285,129208187396292),(1287,88515048620092),(1288,120411020501088),(1290,8560320698775009304709),(1291,1031445275242733732),(1292,8449599696438547857613),(1295,9445804952208547586144),(1296,7),(1297,97318054715557),(1298,8818606645399898136716),(1299,589330793883518957352520056934),(1300,33249297426088779860983830),(1301,385065),(1302,3837138964855463813125),(1303,66498742367588302514815017),(1304,8191327260608715554912),(1306,128107467563110),(1307,3246955742287815188500),(1308,3136275277845557878804),(1309,31435797948646748888268820),(1310,1067479020399394989),(1311,10470023255),(1312,7416419872882147139680),(1313,486445941273698372),(1314,414379550068875332),(1316,6912745513),(1317,1031448573777617060),(1318,38085258972452033805811718),(1319,125906229543085),(1320,1031430429688086697),(1321,7859182269644691079264),(1322,9445723874768790487136),(1323,532518),(1324,14966546578),(1326,60480052568134),(1327,1153051260939010159),(1328,633892403614634591978979000416),(1330,5838979097),(1331,9076766473646993752159),(1332,486445391383535689),(1333,633895425966095133300089233584),(1335,117112149655684),(1336,1004424227301081185),(1337,7969952814327645249700),(1338,128105185615972),(1340,7969952822025367642249),(1341,116558433886297),(1342,9408947487359381061734),(1343,120960709206217),(1344,1112510068736827588),(1345,106115020169380),(1346,120960709206112),(1348,396330512446283784),(1350,1564710),(1352,1144045712361414830),(1353,2576106207840035062536018248007686),(1354,1148555356684468320),(1355,8449572673190710648928),(1357,8191327264451435749417),(1359,129207985578148),(1361,990910129817288800),(1362,12818636841),(1363,1153027620230922398),(1364,423386749323616326),(1365,9408839397669386854496),(1366,7099155351487940967603626408411166),(1367,16040058942),(1368,16040583295),(1372,1564839),(1375,59930162380869),(1377,50583374045252),(1378,8560262142083443769353),(1379,4021858630813608386568),(1380,959377234501804128),(1381,8707768532430694457440),(1382,106115624271968),(1383,328785315336847385),(1393,99517749108869),(1395,10256772556582583205911),(1396,1148524020603682976),(1397,257522056942901639629253148693),(1398,314468810017979606454432301062),(1399,1153052361323290800),(1400,1153061708850094270),(1402,117657945448533),(1404,12148162597),(1407,7248552021),(1411,30528623955072464741277704),(1412,15905595477),(1414,5838782489),(1418,51682885672985),(1420,3984965149814424313933),(1421,60480052568105),(1428,70126147164364328548991108),(1429,468399103009906696),(1431,1783474932475453458),(1433,95668787273893),(1435,35738289020969),(1437,274836592991787141226437853188),(1438,3726679202636424093732),(1440,1053962173263904832),(1441,128657491853492),(1442,414379549934166035),(1443,46730989215763),(1445,3579064689608527872017),(1447,6494037635399687618700),(1448,828761848311808040),(1453,314468810091802614296880726022),(1454,436900846807425041),(1455,463926292661215268),(1457,53332018733101),(1463,1053962173263708200),(1464,8523595841),(1465,101167217877125),(1467,1031445275444158665),(1469,8523620383),(1471,28713242729567288920424452),(1475,69825498669118),(1476,1270061829732941851),(1479,314468810276274563582278598686),(1480,1031423831544315944),(1481,797194311400996900),(1486,6510305340),(1489,3837233542096906035205),(1493,3247009785483343634437),(1494,864790645533081752),(1499,48380659310599),(1501,257518126863896567632514719752),(1502,4685909893919766388768),(1504,69823149514799),(1506,69823350808617),(1508,468400752277372933),(1510,486445941138989091),(1511,968391031967523012),(1513,463918596079820825),(1516,436900846605959193),(1519,3837125451857222836232),(1520,396351403905458184),(1521,609131789255712050024175910950),(1522,253974),(1525,50033685340228),(1527,468400752277348360),(1528,3246811624900246290452),(1529,3837377657284981891077),(1532,468400752545832995),(1533,982955825034992034229461860358),(1534,35737148137504),(1538,7181140013),(1549,116561655046169),(1550,436897544447139848),(1551,3984965149814424313941),(1557,628911625031406149845175746576),(1560,12148048019),(1562,1040494),(1566,8523169818),(1567,14905257468874591666192),(1568,1031430429688012966),(1574,6510256188),(1577,56629009915926),(1578,499958389288804420),(1580,7181475900),(1581,106115020243097),(1582,106115020038291),(1583,3578997135614587117588),(1591,7084364974254185283648),(1594,9224480048271284650147),(1595,6778527789),(1598,69825901084719),(1600,12081004605),(1602,101167217803411),(1603,68916741670855886178033801),(1611,31435650374687562141933576),(1613,8412580083309285474341),(1616,574464631308560197744541761668),(1617,7268485587786690797638),(1619,1112518865903722660),(1620,1144042962843959422),(1622,1031443076219551945),(1628,1031449123533430937),(1630,1053968221517553861),(1632,55531847393340),(1633,56631627194409),(1634,12349513891),(1636,1941725),(1637,1810477),(1638,11476885566),(1639,463924643527991334),(1640,3579064689608527888401),(1642,864790646204244120),(1643,6510256173),(1644,7248511021),(1646,990909029164687524),(1648,486444290798067732),(1650,9445876986159327084689),(1651,1026913078044106792),(1652,1148553159608115375),(1653,12349513765),(1654,31435797948646747076239365),(1655,1040422),(1656,8117486221324723634308),(1661,2550341651),(1662,125357748199465),(1665,8523669545),(1669,884781),(1670,1941549),(1673,2550308883),(1674,1031443076219551877),(1677,8707894644215914078341),(1681,9445777926760882086064),(1682,1053967671761666148),(1684,1053962173263577112),(1686,1153061708313092311),(1688,7711207445555250233352),(1690,8707894651364685750405),(1697,4827797863492606607893446817030214),(1698,995348850271780896),(1699,140204578537635),(1700,807168341448910074680627986440),(1703,900812295524974729),(1713,860275500295274636),(1715,900805694293991495),(1717,125906430894213),(1718,6778691661),(1719,7181475932),(1722,76774648763836190732468350),(1724,328789163828871193),(1727,572013783833698343),(1728,9445764404414980137129),(1729,8449581680390435315910),(1734,116561655931021),(1736,8412688192243150422181),(1737,3800358068347996520473),(1738,33551602663468979917799451),(1740,1153052362330144817),(1742,6789217063576871780484),(1743,828761847036739624),(1745,57181517660167),(1749,38387232159456451948437542),(1756,1044961021390299300),(1757,990900230655549573),(1761,9445804936813304217769),(1764,122601385664537),(1766,46734412054573),(1767,125906229543045),(1776,954851092133806121),(1781,9445795925764081000593),(1787,5704785945),(1791,827437),(1792,125357210992685),(1797,12886310973),(1798,1148555907380265115),(1811,8523661377),(1813,9445804950007443751057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x424049876912e9 0x9f408381ad02ee 0x3b407580ef067a 0xb9c2f585a70b4a) (w 0x200467d82351202 0x41410186051636 0x24c61f4105809e 0x28dc00f8410820f)) (q (w 0xd0451b41ad815e 0x275c0d680e1020e 0xec10186050802 0x1e3a070c27d01d6) (w 0x1c1420c804b003e 0x3841cd87770efe 0xec077827d01d6 0xf7a070c6050406))) (q (q (w 0x12cc60d844f0c3a 0x150436c894a835b 0x24ec23488b101f2 0x1b40d6802b0966) (w 0x1c1420c801d014e 0x136c1cd87770efe 0x3bc13e80e10966 0x39407585a7072e)) (q (w 0x8d42f589010076 0x181410b8cfb05ce 0x13c08285b90406 0x4142dc80e08057) (w 0x33ec11a85a71202 0x25ec01584d90bd6 0x80c30282e7009e 0x257465680448057)))) (q (q (q (w 0x13e27084690d7e 0xa4421381c31725 0x1814444884100db 0xac44e83110406) (w 0x3860458b1b1202 0x31744cc8d1b10f5 0x2802077c2ef07e2 0x221425e887d0706)) (q (w 0x19040778883082a 0x1b3c366805b0a32 0xd8c2eb40ef989a 0xec077802a81f3) (w 0x3be070820305ce 0x31743f589b301f1 0x196441780f985de 0x8d42ce80e10016))) (q (q (w 0x340c44641058056 0xac07c8105078a 0x240418882350b3a 0x16c070800b0cb2) (w 0x69c13e810681c3 0x70c07040f9844e 0xb9c0a7803b01f2 0xc3430289010406)) (q (w 0x2ab42bf403b81de 0x2404189803a81c3 0x1474292842a8077 0x22ea077c39b0eee) (w 0x2a6c47488dd1496 0x1694077857d0a82 0x12cc11a8b1b0b3a 0x181411381c30996))))) (q (q (q (q (w 0xec26a84bf0406 0x24fc05682ab02e6 0xfc18d84190c0a 0x12fc1cd877f063a) (w 0x18142f5803b09aa 0x63201fc9010406 0x3454656889105de 0x250424740ad88d2)) (q (w 0x2214077c2ef14e6 0x226446e88bb0706 0xfc26584b311d2 0x1cec07980c91636) (w 0x13542f5839b0efe 0xec25f802b0206 0x2232079c2030c0a 0x132c441895d0d7e))) (q (q (w 0xb9c2f580e5072e 0x150436c82030c0a 0xec25980f31536 0x225c4dc88a081f3) (w 0x3e405683f0820b 0x41426a802b042e 0x3cc54d85410db2 0x17ac1cb82e701ca)) (q (w 0x132c01f86050406 0x23da01fc03b0966 0x1b6401f88e11372 0x3940798a9b0a82) (w 0x2c6c2f582e7072e 0x132c25982030c0a 0xe642f5403f8076 0x3ce442887d015b)))) (q (q (q (w 0x2b3207cc6fd126d 0xfc480831105de 0x22c44c41058056 0x1d34005414f820a) (w 0x67c0c6c2ef02e7 0x53e0a78884835b 0x23c42b781691599 0x142c37e844f0036)) (q (w 0x13bc22785ef0036 0x2b41778b1b117e 0x67c3028203029e 0x74e01f86fd0056) (w 0x74e0e98b1b1111 0x14641b58ac31105 0x113c2f783d71b06 0x414079897309de))) (q (q (w 0x18140e985b90dfa 0x17401f802b0406 0x41628180f3829e 0x11fc5f5852706fd) (w 0x120c00f8a211a26 0x181425c845b046a 0xc7c472401f8406 0x2444b86f71202)) (q (w 0x2a5c1eb836b003e 0x17401f844f0c3a 0x7e08280f3029e 0x80c056808b1121) (w 0x13bc00f40ad8c0a 0x53c01f802b015a 0x22c44e401f81e6 0x7e079801f1636)))))) (q (q (q (q (q (w 0x22840cf86fd154d 0x157c2b086d91492 0x24041888a9b0a82 0xac01f801f09ca) (w 0x3ce18989ce815b 0x416422806d1119 0x33bc302814f81e6 0x74e48083110406)) (q (w 0x143211ac8d706b9 0x320416388850972 0x157c2b182350016 0x67c37d86f10a82) (w 0x177c554423590f2 0x22642a0845b0972 0x198437b82590de2 0x2b9c39d84288523))) (q (q (w 0xa440e942a988ba 0x2b452489010622 0x1bc430085148637 0x8d418d86fb05de) (w 0x2924056866103a6 0x240419383111456 0x3014163843e83a7 0x20f211ac30d1b9a)) (q (w 0x266c18dc80d01da 0x1bc42af856311ae 0x1984148831d8df6 0x21140cc80f88523) (w 0x8d4005829101e6 0x292405681d30622 0x80c1738cef1456 0x157c25540f99202)))) (q (q (q (w 0x74e23484dd0d7e 0x203211ac8971132 0x1bc42b188c11336 0x2932148c8150df6) (w 0xc346028681054e 0x3b411a831d0016 0x2924330829119f6 0xc445108cef1456)) (q (w 0xb9c0728901064e 0x275c00542358406 0x3b437e8529126e 0x211430285330332) (w 0x8d441480f311ca 0xb9c67780ad0c0a 0x3e448083110406 0xc44677814e846b))) (q (q (w 0x2fc0168070829f 0x166c249811f079e 0x20ba05fc4eb0a66 0x67c27580bf122a) (w 0x2fa148c6fb0d52 0x225c41881930dee 0xb9c07282170522 0x3e411a814f017f)) (q (w 0x80c4808a490c0a 0x26d4618887a81f3 0x2d745dd414f879a 0x1be402d423580a2) (w 0xc12148c0f91492 0x110c096805712ea 0x1e3439f83ed0c62 0xfa41f58a4d0ed2))))) (q (q (q (q (w 0x15fc3f782350126 0x88a11ac203064e 0xfac11582290ed2 0x24e0bb81090126) (w 0xa443788541046a 0x2b43308cfb09b2 0xb9c6778a2b1492 0x240419383111442)) (q (w 0x88e302820301f2 0x1ca405480af0455 0x1acc37c86ec8153 0x70c40982dd0d5a) (w 0x19841888a49102a 0x80c1148901015a 0x60a057c2230c0a 0x2ac20c8107061a))) (q (q (w 0x2884480832701f2 0x2ae0578a491456 0x2f8c2cf8cad1049 0x29ec40c86bf08d2) (w 0x80c25984d511fa 0x351409e40af8c0a 0x1bd452c83550a82 0x1ab435982d30dda)) (q (w 0x203440982dd05be 0x89c0e180af0cc2 0x88c40a80a90156 0x28845158a49015a) (w 0x3e448083270622 0x24a055c6050406 0xcc2049c2030c0a 0x1e8c292852301a2)))) (q (q (q (w 0x3842c082330f4a 0x2cc5dd40af81da 0x1b2c3148a4d00a2 0x24c11a80af0ae6) (w 0x2ac4148cfb09b2 0x33bc5158a49015a 0x24041938a2105ce 0x24e302820301f2)) (q (w 0x80c1888cef0209 0x240407980930c0a 0x3e4524805a8157 0x2f8c2cf8888815f) (w 0xb9c0728469009e 0x221444186bf0406 0x80c480831100da 0xbbc53c8970809f))) (q (q (w 0x1afc234895d105e 0x13c41d8835107a 0x12cc26584d5097e 0x181410182e701ca) (w 0x123c1e0804481e7 0x1384234895d0246 0xb443e541058d7e 0x8a40e18c8505b6)) (q (w 0x20d44b8804900c2 0xbbc082883d097a 0x394510883b105e 0x3cc302820305ce) (w 0xa740c88ae880c3 0x3944e080490456 0xb9c48083110322 0x86402741058406))))))) (q (q (q (q (q (q (w 0x220c082887d097a 0xc44510806100da 0x3cc30282031202 0x3e404980ab015e) (w 0x186491800a809f 0x416626882f061a 0x2bfc23386410789 0x3cc027810500da)) (q (w 0x3e404980ab015e 0x80c30289010622 0x3bc1c68362809f 0xbbc14c8c5d1332) (w 0x24e25b881280db 0x2352055c363091d 0x1ac2118859140e 0x2be27988bd0742))) (q (q (w 0x2972079c26d0015 0x1de43d7839b0cd2 0x20c2ab87a50f4e 0x62447c4085810a) (w 0x702082c2f3013e 0x48e2db820d04a2 0x2a220c1c8cf06b9 0x97c366418981ba)) (q (w 0x15c567822b04ba 0x1c2c5f083b68383 0x72462982a7053e 0x10044eb8d931656) (w 0x1a02106c20300ae 0xb9c075833f054e 0x80c67d81c9050e 0x86610182e3038a)))) (q (q (q (w 0x1c04025887505cd 0x864111c229034e 0x33ec05684d3041a 0xaba106c2030c0a) (w 0x179c0d382270e02 0x10ac3fe876703fe 0x1445ef41a78c0a 0x86633080ac83ff)) (q (w 0x8a62918aeb1395 0x96c685423599d6 0x77e0ef800a84a3 0x2a12dc2bf0015) (w 0x7ac00541ef83de 0x7660ec800a83d7 0x2a12ec65b0015 0x9d4005425f8ca6))) (q (q (w 0x9be137800a84db 0x2a13ac65d0015 0x9c4005407b80f6 0x9ce139800a84e3) (w 0x1fa0dcc1b90015 0xaec005407f84ae 0x1de03b800a850f 0x2a148c6550015)) (q (w 0x93400542998562 0x1d603a800a849b 0x2a157c9850015 0x232c00542b1936a) (w 0xafe46b800a8577 0x2a193c6350015 0x24dc00543318e82 0xcfe5a7800a867b))))) (q (q (q (q (w 0x2a09bc1370015 0x10cc0054341949e 0xe0635e800a86ff 0x2a1cec9af0015) (w 0x279400543ad95c6 0xf3e37f800a879b 0x326a1eaccd50015 0x95c70543d784ae)) (q (w 0xf7e6c0800a87bb 0x246a1f6c25719e1 0xf1400543f184ae 0x101e386800a878b) (w 0x2a009c0130015 0x1c6400544278fa2 0x93e127800a8867 0x2a21ec76f0015))) (q (q (w 0x1a3c005443f907e 0x12063f5800a88cf 0x2a24ccb730015 0x25b4005447788ee) (w 0x12fe69a800a896f 0x2a26dca250015 0x24bc00540b5816a 0x14564fd800a8a1b)) (q (w 0x320204bc257012d 0x95c05b456184ae 0x7860f0800a816f 0x2a12bca3d0015) (w 0x1114005405f80be 0xc7618e800a888b 0x122a005c14f0015 0x24c20a7c41b083e)))) (q (q (q (w 0xa34079441b83b2 0xa54079428d8526 0xa3614686ed051e 0x25e2147c1eb14dd) (w 0x21ea138c27109b6 0x205a14ac2d303d6 0x107e00b800f104e 0xa3e158828f05b9)) (q (w 0x15f60f581d914dd 0x12422c2c45106b1 0x216a2d2c8a3051e 0x1f222d3c1ed03be) (w 0x16de158895b0932 0x2f922efcb090bad 0x133c40d42b38566 0x107a2f3c60b06e2))) (q (q (w 0x334393441f8032 0xffc36180908bd7 0x238c03a81828123 0x8ee2a3823a8307) (w 0x1752044c70b0111 0x37dc45c454786c6 0x2a4434d45f59032 0xb340ca8ce48bef)) (q (w 0x17432b861a8c03 0x9a44648a0b1952 0x113c30e83831b06 0x112c691460789d2) (w 0x834552833c8c1b 0x18566fb88a11012 0x1440fb8b071185 0x18f43bb88ed073e)))))) (q (q (q (q (q (w 0x23dc188888f14ca 0x2024186824f067a 0x1bf40cc861509a6 0x217c4728df71142) (w 0x19b4654461b82ea 0x14a447685350a5a 0x134c40488c3093e 0x228437e81990c2a)) (q (w 0x2eac30d45299bee 0x217c472884509a6 0x19d230dc88d02ea 0xdac23e80431266) (w 0xe7c58383b511ee 0x134c40487050eee 0x5d442f80570c1e 0x7f4546833c88fb))) (q (q (w 0x3b430d847d1656 0x15c51b81110312 0x66430a85290c1e 0x228437e8bab108a) (w 0x217c4728df709a6 0xa3a23ec88d02ea 0x254c47b88a118ee 0x13a43038ac9091a)) (q (w 0x3b408880571186 0x14cc54288ed098e 0x22340ba885f08fa 0xea427b447d908a) (w 0x124c3b884690046 0x14941b583e30922 0x1cc2e482530a32 0x40c57f86cb11ca)))) (q (q (q (w 0x217c0e5860b09b2 0x192c446847d02ea 0x70c6bc88c28047 0xb9a30dc62f0d82) (w 0x30ac0758c1d043a 0x2e74130825281d7 0x18ae3238d0a84c3 0x3aa316c64d1a15)) (q (w 0x1364153829f04c2 0x2024335841881d7 0x2c3407044298852 0x33ec40e8d791046) (w 0x2024214808d0402 0x1e9c26c817510be 0x12ec112408d885a 0x155c40e8bfb17b2))) (q (q (w 0x14466880ed01ce 0x10b43d3808d0106 0x3ac26c880907c6 0x20e0ba885f0c56) (w 0x23b44ee89590ce5 0x98c46185430c3a 0x94c0a4857b0c82 0x3ac0418b9d0a3a)) (q (w 0x8c47b862b0c5a 0x1364446817510be 0x13c127402388fa 0x22340ba885f0107) (w 0x80c405408d8046 0x9c2075c60b0792 0x2284422845100f6 0x19b44728ca91bee))))) (q (q (q (q (w 0x3ac1ec82cf0742 0x5d442f88091186 0x23b4011847d111a 0x9c3818ace81d7) (w 0x70c28940278b82 0xed41cb81f50962 0x23940728469004e 0x2ec22081110196)) (q (w 0x182c0758057146e 0x150c476808d11ee 0x3042bd86410a82 0x202428e82530466) (w 0x1364446817510be 0x15fa013c4fb08fa 0x43441180e102a2 0x10b43d38b4b18be))) (q (q (w 0x15ec0428822811b 0x123c28c843b0b02 0x11a446184df14fe 0x268c6a4408591da) (w 0x32c071802506ea 0x23404280570222 0x9c1f1872f0ef2 0x182c472847d09b2)) (q (w 0x216446817510be 0xac40648d750b49 0x208c2c080e30a32 0x44402b804b1186) (w 0x5d442f810d19a2 0x223447283e30e5e 0x2340768084811b 0x11f426c8023004e)))) (q (q (q (w 0x2361698340810b 0x30625f86b70681 0x23406082b10f85 0x38e011816f111a) (w 0x216472808511ee 0x182c23181c707f9 0x1b2a075c52309b2 0x2d143fe80eb08de)) (q (w 0x2145d585230b02 0x5d442f8809004e 0x223423e84d90046 0x18a401d824e804f) (w 0x148c6b786cb11ee 0x1364011817510be 0x169201dc88d08fa 0x26446b7836b0a32))) (q (q (w 0x38c47b860b0c86 0x2394011817510be 0x1b2a011c88d0076 0x136429285810812) (w 0x8e011802708fa 0x3662013cdf71189 0x1944021861b0b6a 0x217c0e184008077)) (q (w 0xaa042c8c302ea 0xee421c869d0cc2 0x194404285d706d6 0xec30780570b5e) (w 0x181c46181031296 0x22340ba885f118e 0xae01388a10dfa 0xec015829d0351)))))))) (q (q (q (q (q (q (q (w 0x1bf430388c71186 0x2284446817510be 0x14a442f402b804e 0x2234422808582ea) (w 0x2632071c02b11ca 0x19442d786150086 0x211429a852d1952 0xac47280e30752)) (q (w 0x1bf4446817510be 0x8c0b680271142 0x19d43a4898c8057 0x1f0a071c0950086) (w 0x7c40ee83ed0266 0x2ca46dd847a8293 0x195c3288ca90292 0x93c021809501c6))) (q (q (w 0x5b40ba885f0c2a 0x1bf423a802b0046 0x13d2071cdf71142 0x5262cd85970ab2) (w 0x21141d480e31119 0x38c042888c81c7 0x5d44464085908a 0x166c1b58d3081c7)) (q (w 0x86a0a8c4dd1546 0x12441b583b90162 0xec4798ca908d6 0x3b44bd8043012a) (w 0x15c307815111da 0xcec37e80e310be 0xac011816d1012 0x2394303894b1186)))) (q (q (q (w 0xae1108103010a 0x15f403d871b0835 0x31dc00581410b4a 0x9c4728845111a) (w 0x9e47b816d1bee 0xee37e860114a5 0x306c67681891035 0xdc423180570a4e)) (q (w 0xec47285290752 0x228447b860b1012 0xac071885f004e 0x9e44688450046) (w 0x31646608a2b1855 0x32420d402b973a 0x1494438800b0b4a 0x223c03482fb0a32))) (q (q (w 0xedc1f5841917e6 0x2e4048a2b020e 0x1a448782431855 0x33b45a28d6d1ade) (w 0x202400588e50a46 0xa7c10082268017 0x1724365840b1856 0x2c0e5864b00e6)) (q (w 0x2234015860b09b2 0x1c0c14b80d28017 0x89c22181090216 0x5c426c8d79045a) (w 0x1f0a01dc3e502ee 0x70c618826d00ee 0x223c3c682fd0076 0x41c1f583e917e6))))) (q (q (q (q (w 0x5c440482b11456 0x5e4422860b02ee 0x94c320864b08a2 0x2234015816d0016) (w 0x5dc0bc88a1108a 0x2e013802302e2 0x2e00580e310bd 0x202418682411289)) (q (w 0x8c013817702e2 0x38c42f888d0106 0x220a005c00b11ee 0x13c31740239bee) (w 0x1004111402782de 0xae01f86050406 0x2ccc1c489ad0d35 0x10c33a86c11446))) (q (q (w 0x70c015809d138a 0x5e45db8023004e 0x5bc26c821700b6 0x185a011c00b0106) (w 0x114402780278086 0x8e005816f0046 0xf1c007801711a9 0x2443628d470786)) (q (w 0x43c2fc8717082e 0x27437c83d90f22 0x5b419e402b8a96 0x1eca01dc3111776) (w 0x1f341e2803f84ba 0x29c45d88cf1a5a 0xac26c863d14ca 0x27437c821708a2)))) (q (q (q (w 0xf14362803e80e7 0x1cc18889c30f9a 0x136445f81cd106a 0x85c228802b0df2) (w 0x5b45db8106807f 0xec19e8b5d04fa 0x15041888c1d0676 0x27437c83110de2)) (q (w 0xd6416e82f68077 0x1be408189c30d66 0x1ce10b84510386 0x22dc20382b105ed) (w 0x21637c8451042e 0x21442081cd0c79 0xcd44678333014e 0xfc02b803b00e6))) (q (q (w 0x33f426c81030386 0xee10b84510056 0x35e43358a2b020d 0xfe05388350fa6) (w 0x19ac5158b5d020d 0x150441a87d31af2 0x136401f88cf0de2 0xac04e86f90676)) (q (w 0x2201fc21708a2 0x2f641c985190b4a 0x5b412e83ad0af6 0xcf41e286b30a82) (w 0x27437c89c30de2 0x3641df801680e7 0x50409c8d630a1e 0xa8403a808505aa)))))) (q (q (q (q (q (w 0xcd44678333069a 0xfc47a82f700e6 0x13c04e802b0076 0x2c08186f908a2) (w 0x8e01184d9042e 0x20e201dc205105d 0xbb4190403f8ab6 0xec406820d1056)) (q (w 0x20aa01dc82f0fa6 0x6840b9890105da 0x20f2039c311119e 0x15042af831d13ea) (w 0xd744fb88030cee 0xec030845100e6 0x8a01dc6fb105e 0x20ac4068073841a))) (q (q (w 0x20bc3e982ed05de 0x1ca042c8450076 0x1ce422803b0fa6 0x24641580fd105d) (w 0x27c10a40b180e6 0x310448e81a313ba 0x1be404781e70c3e 0x342c320864b1082)) (q (w 0x20bc039882b0162 0x40c04288450076 0x23c44d0888a8077 0xec4068085108a) (w 0x31746b587ca8077 0x31743e540739332 0x20bc24082df03b2 0x20bc03988410c96)))) (q (q (q (w 0x198437e81be80e7 0x2ef2042c6db170e 0xc44566835702da 0x20d406481a7010a) (w 0x7646768b5f0f96 0xb7c41581c303d6 0x190c324845101fa 0x1f4c2fe859f0c96)) (q (w 0x190401d882f0676 0x1ce039880d09a6 0xb640f882d30f95 0x1cc420899905be) (w 0x2166858073905e 0x23e2fe859f183d 0x21404782c11081 0x1ce039882f0d96))) (q (q (w 0x20aa042c6fd0bdd 0x1cc41782ed1a06 0x13c162403b8076 0xee01d88310fa6) (w 0x3672039c25b12fd 0x77c1788c850932 0x211451f883c811f 0x1552058c54b09e6)) (q (w 0x116c24d86cf0a46 0x20d40fd883d0972 0xec422809d058e 0xe8c26082588193) (w 0x18941cb80c90752 0xc440a38845013a 0x2cdc5fe8dcd04f2 0x254127830f180a))))) (q (q (q (q (w 0x32601d84750fa6 0x157c1888a0f0b29 0x34e37b825909ca 0x158c12e844b0a29) (w 0x1f3437886c51072 0x36637b809d1386 0xa2c0698aef1071 0x5144fa883d1a5a)) (q (w 0xd0c15182ab02fe 0x1bdc23b80d90622 0x37dc40687d3189a 0x11d41338845013a) (w 0x3244208c770076 0x326418830b105e 0x34e40684631069 0xec3e980610056))) (q (q (w 0xae2288523042e 0x118c11a82ef1019 0x148c30587d306e2 0x15b40d240e38996) (w 0x13cc1d088bd0bc2 0x12d41ab883d120a 0xf6429182ef0902 0x3aa084c4510076)) (q (w 0x5b44878581177a 0x20340018ced168a 0x11d429d860b0fa6 0x148c6b784cb1ada) (w 0x170445286da81d7 0x42454982350622 0x1294075810305de 0xac42286cb109a)))) (q (q (q (w 0x182c19d803b0fa6 0x148c6b784cb1ada 0x20bc06480e3106a 0x1a72015c5230716) (w 0x1bf404e80d913de 0x28ac3c140d988a2 0x20d4267837117d6 0x1b6c330869907b2)) (q (w 0x19246b786fd0622 0x1b2c32080d9108a 0x324015838b08a2 0xc6406940d98076) (w 0x364566835d05de 0xec3e9838b08a2 0x32401586fd105e 0x5b405d880c81a7))) (q (q (w 0x1f4c566835d05de 0x36626786fd0c16 0xd72071c1cb0605 0xec06c88350632) (w 0x37fc22840d98dfa 0xb9206cc0d901d7 0x20d417781f70636 0x72c325899d06c2)) (q (w 0x1bf42dc803b08ea 0x42451781728213 0x3ae075831108ea 0x203441a84d30175) (w 0x3ac0b6819f0632 0xac069851901b2 0x324417803b0fa6 0x1b1441c402b8c16))))))) (q (q (q (q (q (q (w 0x271205dc9c30f9a 0x55a069c31105ea 0xec06cc0950162 0xec02180d3108a) (w 0x36602180d881a7 0xa9405d40eb8076 0x3ac422809d0df2 0xac420809501a6)) (q (w 0x2e3a015c03b0192 0x11741b88d6d18aa 0x167404a86a51082 0x12240ab8c350cd6) (w 0xec058802b1056 0xc4422940c9947e 0x34e33085e10db6 0x1a7c22780c91069))) (q (q (w 0xb2401d848901a6 0x32637e802b1056 0x20ac06482ed105d 0x18a40b540c98056) (w 0x33bc61a8967050a 0x1f4c26980c915fe 0x192c04740c98076 0x190441785cd1082)) (q (w 0xac415848915fe 0x92c064880d0076 0xb24064880d05e6 0x1152047c02b1056) (w 0x190405d88cf15fe 0x1be430b84170d3e 0xb240478845013a 0xec015882b0912)))) (q (q (q (w 0xee04588308057 0x22f446a402b8056 0x23e211806b10b2 0x20d201fc03f02b1) (w 0x20ec41e8a9707a2 0x32f44f540bb8056 0x1ac436286c30d9e 0x20aa064c02b1076)) (q (w 0x11b44a040d3809e 0x13b44d480ee81d7 0x276c05640ef8706 0x42632086c118a6) (w 0xb9c41581f91881 0xfbc3e28d0b0212 0x3bc18d86cf0a4a 0xac41d8a3f105e))) (q (q (w 0x12546028b9d0076 0x20ac30f81248213 0x189403c84bd101a 0x1f4c51f88450df2) (w 0xe8c41a86410076 0x42636684950212 0x59a085c2d118e9 0x1144178491071a)) (q (w 0x11a43da82cd004e 0x1be435f802b1076 0x1b3c28c80c90076 0x342c3208109107a) (w 0x326493803a804f 0xed42b98d7f073d 0x183c02b81c10772 0x12441b580c91056))))) (q (q (q (q (w 0x14644178415101a 0x20d401388450d9e 0x20ec084883d08d2 0x19341f187790056) (w 0x9e5ce8c051a16 0x11a40138383179d 0xac41d8109107a 0x3bc4174027861a)) (q (w 0x135426c8835101a 0xac41d803b004e 0x9c048803a804f 0x244041882e8123) (w 0x1be42fb4027804e 0x1f40ae85d30172 0xa1c13683cf0c3e 0x146454283e080fb))) (q (q (w 0x20ec41783530d9e 0x1f2a041c0270056 0x20ec04680c10562 0x237c3e540918056) (w 0x20e4235810b0d76 0x25404882750522 0x20c186808d03da 0x2c4417802b1076)) (q (w 0x20c18681ed005e 0x7c446f4083905e 0x20ec16882d30f96 0x36442240918056) (w 0x1d7441a40838106 0x2ec415880d10d6 0x13f427f8a5118b6 0x1b3c3d580910a32)))) (q (q (q (w 0x9c015883b0076 0x246417830d0106 0x1f2041c0d30105 0x5bc04181e308ce) (w 0x9c04886fd08a2 0x21c02240278076 0x2ae453e407d92ee 0x16740588a95043e)) (q (w 0x210430587331986 0x97c01f4083804e 0xc4449e890104ba 0xfe041803b0df2) (w 0x198405f831d05cd 0x25f454a801f0406 0xcec0158083007e 0xd7200fc03b0df2))) (q (q (w 0x1b8c372814f0b0e 0x20e422585311556 0x7c35886c50d86 0xec37c802b1076) (w 0x158c04e86f0803f 0xb344608cc3119e 0x9c420801f08a2 0x8ba00fc03b0df2)) (q (w 0x1f441e8d6709d2 0x27dc330809d14ba 0xac41d88030de2 0xec37c80271082) (w 0x1864309836e807f 0x1f637c84e9089e 0x128403e8d6707b5 0x157c41e831b098e)))))) (q (q (q (q (q (w 0x203401f85410ab6 0xb24015883b0a36 0xfe01d801f1056 0x1f627582f312d1) (w 0x39403e81d30635 0xccc46789f705ca 0x7c415803f0622 0x7e01d802b1076)) (q (w 0x203417680231055 0xec41780610a1a 0x210400f8dff0daa 0x8fc17f401f804e) (w 0x26ac320845104de 0x7c422803b0d9a 0x27e201fc0271082 0x5ac384883506ea))) (q (q (w 0x20f42a08545110e 0x7f426c824501ce 0x33bc681860b1456 0x28fc4b38c3513da) (w 0xbb4177882b101a 0xac41d830d0a1a 0x9c420882f0076 0x7c4228b7b0fa6)) (q (w 0x340c194833880c3 0x26ac01f81df1056 0x20bc0308c591982 0x9c420801f108a) (w 0x111c27e8966807f 0x1b3c3668c59081e 0x9e01388410056 0x20f4030c8430805)))) (q (q (q (w 0xbb44158a3f01f2 0xfc013830d0a1a 0xec015883b105e 0xcf200fc01f108a) (w 0x25bc424402793ee 0x20a2015c33b05e6 0xbbc3fa403b8016 0x1f60cc801e807f)) (q (w 0x2c4148dff007d 0x734242400b91ee 0xfe291822908fe 0x2282005c00b0441) (w 0x2c01d808b037a 0xee0c9801e8017 0x1234041c533003d 0x139c279808e810f))) (q (q (w 0x258c2368924811f 0x2c44640918706 0x2c6537848c8017 0x1d82050c0a10241) (w 0x152400540bb87de 0x3065c882da817f 0x326189818b0285 0x34e65680eb06d9)) (q (w 0x7e400580791389 0x3b467382e713da 0xcec17c407990ae 0xe0c4db849081b3) (w 0x3832075c9170c3a 0x1f041f68167025e 0x11a42488389071a 0x3ac427804500f2))))) (q (q (q (q (w 0x146442d840d098a 0x342c36786410c96 0x215203cc6f9061a 0x1e600f807919ae) (w 0xc444678137096d 0x3ae32083c508a2 0xcf45b78ce911c5 0xf1437c8af104ba)) (q (w 0x1b2c28c84b7119e 0x212c00f84d901d6 0x4e2075c80f01b2 0x11441a683330306) (w 0x3be32083c50df2 0x46c13584df01fd 0x4fc0c287c10162 0xac42d2813d06fe))) (q (q (w 0x2bfc36588550a32 0x7c26c85b901de 0x3be40780d91096 0x4e41aa828d11c5) (w 0x103435987c100ee 0x216c2d38c310682 0x1e400f80eb01de 0x1e640780d91096)) (q (w 0xc4437c88c10999 0xc3468583010c82 0x3fa075c129025e 0x1f0407580db012e) (w 0x13646e78341081a 0x25e40780d91096 0x1904325874b0789 0x216c57c84d913fa)))) (q (q (q (w 0x203c06c884b012e 0x1afc2a5801f10ae 0x1e603c86ad0d56 0xb7404bc03d03d9) (w 0xef427c40d98d5a 0x3942a084ab0962 0x6c442b89ed12ce 0x237c42a85df01d7)) (q (w 0x1adc35c82d30f82 0x36606c82dd081a 0x362031c30f00c5 0xf40054097812e) (w 0xfbc292806881b3 0x18c412487610ec6 0x36c0948c3d035e 0x3945c3828508e2))) (q (q (w 0xca461a8cef10ae 0x3642d481b113da 0x229a06cc00b05aa 0x135c10584190e56) (w 0x137c42780450c12 0x39c42b87d710aa 0xd206dc39713da 0x11d407584f90796)) (q (w 0x1dc25584b101b6 0x3945c38541050a 0x30d44b38cef003e 0x7401e89ed0652) (w 0x1ae416982d10f82 0x54c42b82dd0d5a 0x25c42d80d90362 0xd640780790016))))))))) (q (q (q (q (q (q (q (q (w 0x10ac09686311879 0x1e62a987a30e7e 0x9ea04bc05b1095 0x1ab435b82110912) (w 0x15ac44c40d98bc2 0x3ae2fa889081b7 0x2152077c1b7003d 0x259207cc84b1bee)) (q (w 0x67c48640ff8056 0x17f4302885a8213 0x43e0c3801e8217 0x2982092c197003d) (w 0x35c444412f81de 0x4de3d488e881af 0x281209fc55d12a1 0x10742f041438ab2))) (q (q (w 0x2a120a2c6a10d3a 0x2b2400f41478106 0x5462988a18829f 0x24ec60d84d9028d) (w 0x64400f41598206 0x1aac35a833682bb 0x5c6297801e82cf 0x6c447484df07ed)) (q (w 0x5d60038cee82e7 0x165c0bcc52d003d 0x60e0d886de82ff 0x114a0c3c0a30c7d) (w 0x1c8417b86a7027e 0x165427584dd0746 0x115434680a50aba 0x32f4235852b0bca)))) (q (q (q (w 0x2542f085b513ee 0x4fe37e8675131e 0x7a0c5c6fd03ed 0x13ac50141418282) (w 0x254c147419188d6 0x1ae41474193891a 0x2c05b801e832f 0xb2437e8108816f)) (q (w 0x2be27680ae8333 0x2b120d1c55f0015 0x3942bf81110872 0x221c1d085ed0a82) (w 0x69e26f846907b2 0x16fc47986b502a1 0x113c30e8d831416 0x54613484e90706))) (q (q (w 0x2a0d4c6f70015 0xfd4479409d813a 0x6de2ad800a835f 0x2420dec2811675) (w 0x25bc16d40919972 0x13cc45e41bf8d5a 0x71e30e8db88383 0xf7a0e9c2cb1bd5)) (q (w 0x13441b941d984b6 0x81630f879a83ef 0x2b2a020c0430081 0x13b4069420b8592) (w 0x85630f823881a7 0x75a04dc6b90135 0x13bc08a41d788ba 0x62e421818a822b))))) (q (q (q (q (w 0x14a10fc32f1781 0x167c34a40538a46 0x88e12882488443 0x12ba0fac60f03e9) (w 0x17fc0dd4225909a 0x89e35f800a8377 0x2a114c6c30015 0x152c005422f8d8a)) (q (w 0x8e637c800a8467 0x2a120c6e90015 0x19dc00542438cde 0x946373800a8497) (w 0x2a12cc5650015 0xcd400542638666 0x9a62ee800a84cf 0x2a135c6fb0015))) (q (q (w 0x1bc400542718ac6 0x9e6376800a84eb 0x2a13ec6ef0015 0x1bd400542818dd6) (w 0xa2e36a856e8017 0x1b1a023c6d5008d 0x1b542b8428d8daa 0x4ce099801e851f)) (q (w 0x7a148c537003d 0x65400f407b80f6 0x1de03b801e832b 0x7a03ac075003d) (w 0x14d400f4185830a 0x4f609e801e852f 0x7a09dc13b003d 0x92c052401f8272)))) (q (q (q (w 0x1984161809c8273 0xa9612f85148547 0x2262161c7b91b85 0x56c00d84e314ca) (w 0x4940bf415b8622 0xb1608780a482ff 0x33ea163c07b04d9 0x116c21042cb83f2)) (q (w 0xb563308274859f 0x265a17cc0830925 0x13ac04342fb82e2 0xbf608d8140810f) (w 0x50217fc3d9143d 0x394379431380ea 0x1d409d43198a82 0xc1c5bf86dc8637))) (q (q (w 0xc761ec8e2a860f 0xc8614289f90f05 0x7c13680150269 0xbcc0ae8360802b) (w 0x33ec5158680803f 0xcbe2df81a4826b 0x8cc357822f0452 0xcd604184f48667)) (q (w 0x5a408a816505bd 0x2b341b082b91182 0x34920b4c6fd033e 0x2d0219bc22f0452) (w 0x8cc1974339883e 0xcbe0d48333017e 0x49c08e84e50201 0x113c37e896a8203)))))) (q (q (q (q (q (w 0x98c052411d8c46 0x1f41b0434384ce 0x8ec032834286db 0xce214dc29b008e) (w 0xd9c055436f82f2 0x13ac0078019002e 0xb241b640ab8a56 0xdce37e82ed06cf)) (q (w 0xdfe60d84cf1031 0x6400b83690749 0xd9a007c00f0b7e 0x5e0b482ef0dfa) (w 0x99c1a188c10765 0x5a61388aa68033 0xd9e0d1822707f1 0xe5e0d182270501))) (q (q (w 0xece13a82711181 0x332434c858b0d35 0x142c1458240876f 0xa2e664801b0d3a) (w 0x5021dec0830325 0x1244246811b0b1e 0xf0e17e82f8877f 0xf1604e823904f1)) (q (w 0xf1e0d283970745 0x9a411481870749 0x27413c41878466 0xf2612c84f684d3) (w 0xcfc3208a4301b1 0xf2e12d82d104da 0x8a1e8c1a304f9 0x20c07e87c10dc2)))) (q (q (q (w 0xb4c04586ad1066 0x9b21edcccb05a2 0x1144365864100ee 0xf6c66581eb0a32) (w 0x18741c1832683d7 0xd0c19983c4864f 0x277a1edc233013a 0x10942bc839f0a8a)) (q (w 0xf86426840487bf 0x17442489c71325 0x67c518405d892a 0x20c01d859287cb) (w 0x220c22786dd0a82 0x12cc26184b910fa 0x2c6403443e9938e 0x153c57684190c92))) (q (q (w 0xfa404943ed8aa2 0x96c0b78d4287d3 0x66443c8509079e 0x66608187df0c3e) (w 0xdc444184eb05f1 0x167c1f689f306d6 0x19942a881991112 0x1b6c36e86610cc6)) (q (w 0x21f43018399138e 0x21241f487df00ba 0x1ea4409405d9202 0x165426e84eb110a) (w 0x66618886dd0a82 0x1f41ae830d08a1 0xfa603e86cd0332 0x13ac4428a651025))))) (q (q (q (q (w 0x11542cb859b0346 0x204a1f6c3110686 0x10e465143f78fc2 0x67c275859b1502) (w 0x9e4119839907ee 0x68c44284c30a82 0x22ac34e43f984ea 0x1ac41148b430896)) (q (w 0x9c446081b707f2 0x9745a143fd84ea 0x1a7432080d704be 0x544311844f07b2) (w 0x23040db83fd10fa 0xfe206bc27504e2 0x113c5a1887d0452 0x230406b869f082e))) (q (q (w 0x35e13a81b704e2 0x180c1cc80ed1451 0xaec0a243f990fa 0x7543e443fd814a) (w 0xc3c06441d583ca 0x796188827c8193 0x2a0a200c1a10a7d 0x22c44e895b03aa)) (q (w 0x299403088e883ab 0xc4443f8d0311c2 0x227400c81d510b6 0x22c44e8acd0116) (w 0x22c03e889c8033 0x22c44e80190662 0xb9432683148033 0xc441868d0b173a)))) (q (q (q (w 0xd6c0c288c080c3 0x22c44e806106b2 0xb5200cc5b70032 0xc442508a290a82) (w 0xb56201813683ab 0x1a7c20b845507b5 0x230452f4315813a 0x138c0c58323015a)) (q (w 0x1bf444e4323889e 0x16da198c0190116 0x22741988239007a 0xefa00cc0190116) (w 0xef4041819709d2 0xa4403d81408663 0x169427482fc877f 0x272202c3bd0106))) (q (q (w 0x1a72203c661015a 0x1f41ae44098b12 0x131c19188e88817 0x984254440f82b2) (w 0x39c6684261854e 0xf8220dc4a90ffa 0x106a210c51d0a8a 0x13641308a2d17f2)) (q (w 0x80467d8bfa84c3 0x19ac1f18261053e 0x2e7468585250c8e 0x80618688010d9e) (w 0x39c10185ab17e1 0x2fec0e281c9026a 0x12a41f181ff054e 0x28d20e2ca2b0cd6))))))) (q (q (q (q (q (q (w 0x20c13d83a5150a 0x23842ce84070466 0x39c5a386a513da 0x80c0fc812b08ca) (w 0x227400c82ed10b6 0x27fc368412b8116 0x7fc35284ff0a0e 0x80c09587030e26)) (q (w 0x20045168bf9026a 0xbb442d8201061a 0x22c44e80190cd6 0xb8428383008257) (w 0x8743cb821b0d4a 0x19ac20c81fd0406 0x68c13a41359456 0x33bc586840711d2))) (q (q (w 0x4ac15381348393 0x8041868801038a 0x22c44e82ed10b6 0x80437e81c90032) (w 0x227400c82ed10b6 0x342c323864d0116 0x1bf46858641081e 0x64176885b0402)) (q (w 0x3492095c08b113a 0x97c12e85910ab2 0x113c27183231992 0x227437e82ed10b6) (w 0x1bf420541358116 0x22c44e812b08a2 0x136468181a6838b 0xf620d3c1b111d2)))) (q (q (q (w 0x10e4350869d0432 0x148c57f85810c82 0x8c26c81a711c2 0x64176885b038a) (w 0x4ac228835d02da 0x2920e4c08b113a 0x6143208439028a 0x148c57f8581032a)) (q (w 0x6417681c509b2 0x4ac228835d02da 0x5160e4808b113a 0x1b6427985ad14cd) (w 0x1a743508661083a 0xa4420985a483ff 0xe3a061c0c308ae 0xdac1c98c97003a))) (q (q (w 0x97436585190b4a 0x11a406181ff0c82 0x444072814511c2 0x5b40e488bf00ae) (w 0x23a426c845106ba 0x216c09580230362 0x227400c81c505da 0xbf42d2401d8116)) (q (w 0x7d2061c6cb0a32 0x325c1da826d0386 0x15c26c836b0236 0x72610f8106828b) (w 0xb740e189a71af2 0x13642d2851903d6 0x30c320814502a6 0x8aa061c1530362))))) (q (q (q (q (w 0x16020a2c7030392 0x5140f5c1770882 0x238429181f70312 0x200445f80570186) (w 0x8c0a984d908a2 0x714176885b0256 0x22c44e801d06aa 0x2cc5f7401d8032)) (q (w 0x37c4d385810822 0x69c07388e10a46 0x2d2c0bb8cd100a2 0x4ac01184d91002) (w 0x640e282ed10b6 0x14600e808b113a 0x944e5817311c1 0x2f245d1822d0406))) (q (q (w 0x72400e84d90096 0x216c011815300a2 0x227409581c505da 0xe3c400808b0032) (w 0x4ac0e2802300a2 0x227400c82ed10b6 0x2404443401d8116 0x22fc10080c28097)) (q (w 0xbb442d88010096 0x6c4474834d0696 0x7418886dd0a82 0x12e045889d0032) (w 0x107402b8ac707bd 0x14626c885b117e 0x10e4028890107b1 0x1904314869d0d32)))) (q (q (q (w 0x12c470852315fe 0xd2c1a782ed10b6 0xc4436d86610362 0x22c44e8019003a) (w 0x12c03080228097 0x227400c82ed10b6 0x1a72025c01d0116 0x1154028c5971992)) (q (w 0x299447481a3080e 0xc44176885b0686 0x741a6834b069e 0x12c00c808b113a) (w 0x10e404083948167 0x7e434e8d25117e 0x5e414b813509e6 0x21fc6818cef1992))) (q (q (w 0xbb442d81030006 0x12c1a6834b069e 0x7418886db0cc2 0x2cc045889d0032) (w 0x2cc09b88e109a6 0x14422782d48103 0xd341a5834f0102 0x150436d86610096)) (q (w 0x2cc00e83110dba 0x76045889d0032 0x33f40c58b0d11d1 0x74085885b000e) (w 0x22c44e801905da 0x740ba885a800f 0x22c44e801905da 0x11243a38d0a8097)))))) (q (q (q (q (q (w 0x33f42fd83c5066e 0x42c11984070472 0x216c00e804b0046 0x227400c800705da) (w 0x12c01180610116 0x64176885b000e 0xd82003c08b113a 0x66177819b059a)) (q (w 0x1c4128239016d 0xd0c2c2808b113a 0x209411c82ef0032 0x66045889d000e) (w 0x230200ec2410b2d 0x5741ad836104ce 0xd6a025c23905de 0x209415c890505de))) (q (q (w 0x186045889d000e 0x22740038c5b1049 0x13c13d40818116 0x1adc35682d10426) (w 0x18434586930102 0x227416482b910b6 0x5741ab40618116 0x22c44e806105de)) (q (w 0x2382030c007104a 0x23a428c8053082a 0x1c41289c70d9e 0xc4400c808b113a) (w 0xbbc2db830d00c2 0x22c44e8007104a 0x14e145859a8033 0x20941778019002d)))) (q (q (q (w 0x1e045889d000e 0x67c27780a10041 0x6605e8d4e802f 0xf0a010c271057d) (w 0x1072030c08309d6 0x99c15f4081915a 0x1c44440a186b6 0x2ce1dd8592800f)) (q (w 0x28a205bc26b0629 0x3b4532839913b6 0x30e1388114817b 0xf6a085c2710b2d) (w 0xf6418e8115882e 0xa2413c412b8472 0x8cc3af802f0196 0x29a42e181c3039a))) (q (q (w 0xdc4305899d19c2 0x117c2bb83ae826b 0x1b2409a41378d46 0x2fac09b847f0a4e) (w 0x133c1b8860b080e 0x4d20a2c1a90fc6 0x101c3688beb0a4e 0x6a43f184cf06e2)) (q (w 0x68c06a4135828a 0x2fa0a2c595023e 0x16740c38b41045e 0x212c30581b30b8e) (w 0x3a41d740bf8352 0xe8c05f85bd039a 0x1dc038814509ca 0x50409e807500f6))))) (q (q (q (q (w 0xec09b847f0a32 0x6a4425860b0fc6 0x190444884cf06e2 0x1c64258891026a) (w 0x332413884070a29 0x13bc227859b0036 0x101401481a900e2 0x212c01d800710f2)) (q (w 0x90c49082fe80e3 0x5e414b8cc91682 0x2244277844f0b36 0x192c01d81a90606) (w 0xb40a2407b800e 0x4ec0d481f30726 0xbe4041803b0236 0x6a452a402d89d6))) (q (q (w 0x1ec0148083005a 0xec425807107ae 0x1d3c0e8402d8116 0x264401285a3085e) (w 0x182467085c90b86 0x4c41fe407186e2 0x145412e8b4080f7 0x2940db824b054a)) (q (w 0x13a408781250b22 0x20c0d48a55089e 0x9c40ad8274817f 0xdc4448844f0a2a) (w 0x90c1cb8899148a 0xa5c66483390452 0x134c0d4851902f2 0x19242f34135902a)))) (q (q (q (w 0x28ec06e80df133a 0x205426987e306e2 0x11d400141378c16 0x27f41ec4145826a) (w 0x92c28a869f0c82 0x43c09282bb014a 0x4dc448844f028a 0x32c2f341378352)) (q (w 0x118c0888a390a4e 0x1f8c02b814502da 0x4dc0e6881509a6 0xe5c24f88988197) (w 0xa9412e8339045e 0x494052824b0a2a 0x22442278003021e 0x11d426981350196))) (q (q (w 0x32e0d488150fc6 0x43c092829500f5 0x65c1588bad0b1a 0x20c0c980bf080a) (w 0x6a443c80cb0052 0x9d203dc02d000e 0xbfc1528271154a 0x29141b885f5089e)) (q (w 0x90c1cb856b15ea 0xa5c664841f0452 0x6a423a851902f2 0xc5c15587f8817f) (w 0x9dc18583450692 0x5b40878125014a 0x37dc3e780bf0006 0x4e428a40bf88ea)))))))) (q (q (q (q (q (q (w 0x43c09282950262 0xac45d684e90b1a 0x20c0c98405032e 0x242424840cb8352) (w 0x20c09e81410236 0x9c420382748223 0x295409e811102c2 0x2fc01480830352)) (q (w 0x102413a40bf800e 0xd1448583110c82 0xaec052824b0616 0x2fc0b6810f024a) (w 0x1ee016807b0352 0x2fe1ec84790d3d 0x2740718891089e 0x72c01489210466))) (q (q (w 0x38e0d4864b0c16 0xe8c567875b123d 0x2484119809d150a 0x192c30581cb1122) (w 0x44640a80e30106 0x92c2ed8233017d 0x29540878125014a 0x38c0418111089e)) (q (w 0x1ec0e5864b0352 0x31dc01680070c16 0x3e203dc00700f6 0xb440788490196) (w 0x1ec4258c7700f6 0x27c061402d800e 0x8a4121839680f7 0x2ae29880aa817f)))) (q (q (q (w 0x85c01d896f1481 0x5fc16285968187 0x9741258b41036e 0x25bc16f40cb84be) (w 0x2fac293807081c7 0x1c61b886090c66 0x6ac171411189a6 0x9f43ce84350622)) (q (w 0x2fac5a281f7005e 0x2b0c44c82270346 0x1f8c08886490d92 0x77c071881509a6) (w 0xa41b88609042e 0x4b406e84828223 0x134c33583051712 0x10b41378743047e))) (q (q (w 0x2fac32086430c92 0x134c1b8811100e2 0x85c0ef80e3102a 0x332406540718052) (w 0x188c22780730d3e 0x261c43c80711122 0x109a038c02d000e 0x6a40384073813a)) (q (w 0x161c0f28a6480e3 0xbc40a88990d5a 0x137416e84050662 0x77c03883bd09d6) (w 0x344a038c02d10f2 0x16743af814d03f2 0x170c29381bf0912 0x18cc6708beb14d2))))) (q (q (q (q (w 0x70c0e788791302 0x18241b884cf133a 0x1c32582170fc6 0x224406188788197) (w 0xa401680710196 0x1f7420b8b408187 0x32e1198489013a 0x186061803b00c1)) (q (w 0x20c01d80b305f1 0x22640d1836709d6 0x166a059c0610186 0x4ec03f80b90352) (w 0x166408f837d01aa 0x13ac041803b05f2 0x184059849500d6 0x186061802d00e2))) (q (q (w 0x18cc2e181cf08c1 0x192c5f5899d19c2 0x1f8c1b8860909a6 0x5e43dc8a6a8167) (w 0x113c00d8591021e 0x2e60d184e30c46 0x2d04061c2430d2d 0x3560bc82971992)) (q (w 0x43c09281390585 0x113c6e480d514c2 0x224405c88990c46 0x18440a80290166) (w 0x6a4003802d00e2 0x1ee41cc80ca80e3 0x150413881b70942 0x2cc3a582748167)))) (q (q (q (w 0x131c44883a30546 0x2c2059c89901da 0xe1449c80a50246 0x43c092846d11d6) (w 0x265c246849312a6 0x2a1405984e914aa 0x2054016800710f2 0x6a4038808300c2)) (q (w 0x1860ce87b0805b 0x402016c08b0059 0xd6c1f881650032 0xbbc16f836d002e) (w 0xa94007401780fa 0x111420384550146 0x1d41898179052e 0x1f413582670686))) (q (q (w 0x1f4135833d0466 0x1f41898342801f 0x3e00788488033 0xbdc00c8081076d) (w 0xd0c15f807506c2 0xb403e826b04ce 0xd7401082748033 0x9ac05686610032)) (q (w 0x3c424802d00fa 0x6dc694400f805a 0x115415082a500a2 0xafc1b682ef080e) (w 0x9ac03e82670686 0x66135807d067a 0x644e880a106d9 0x9ac19d807d001e)))))) (q (w 0x68c029400f805a 0x99c1a1845500c2 0x21f200cc19f04d6 0x13ac27786a9112a) (w 0x9ac00b88c10032 0x1c01682670c96 0x43 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,990908476992716841),(3,1867876),(4,140751716917332),(5,9224480053219892379774),(7,8412471971624629141528),(8,55617081744409742328004710),(9,77378373754331615053676588),(10,39216850804840916115838033075138297900),(11,633894216007091190964996014125),(12,65289115562686723440754784),(13,9445732883617782431840),(14,633897541549340921010334974048),(15,1153027619291472025),(16,564558390320815132682165264425),(17,7121010719334202679321),(19,9445602264932655300652),(20,14228652116),(21,106115288473640),(22,125357211500640),(23,16845807780),(24,117659824808033),(26,6826110551174266232872),(27,9445795941159391469737),(28,468422745127460871),(29,10805780576),(30,8523620397),(31,257522057127369080366348705798),(32,1153050712592744550),(33,15638241382),(34,13423403111),(35,1076488965479981159),(37,106115020038270),(39,843817),(40,77380034105428831225774176),(41,5192831713317004968010873360859232),(42,8707894643664815759462),(44,5354813653491273922465216791248900),(45,105559626350633),(46,6641516987104327557182),(47,70124486732194070666453036),(49,572010483352444934),(51,963886877013450836),(52,224307150815322),(54,8449581669393506705492),(55,900803498022609028),(57,9445795908168538964012),(58,9731940396),(59,9463439404),(60,2576140871370208455758684090515474),(61,9445638276685834993760),(62,12953329760),(63,918813498284212269),(65,14832803936),(66,990902431893364832),(67,117112082473056),(68,2324442885571412541444),(69,65),(70,125906229289004),(71,7933005268139209949286),(72,1031441426146467993),(73,12080840793),(74,15369789542),(75,105564391350336),(77,125908242833554),(78,16040050790),(80,77378373727308368021798956),(82,11678236816),(84,2109529069008961982502910709399558),(85,1053963823135006816),(86,7382818857),(87,7933059328927998353510),(88,990910679572824196),(90,9445795929614049419308),(91,8560158541694794252384),(93,164384102629452),(94,7423673907866782897468119236288537),(95,1153050711652548704),(96,8449437547608159698984),(97,9445795944459537088638),(98,1153052362330144913),(99,905316444572622988),(100,35737148129286),(103,8707894637618642337836),(104,14647120164676905934871),(105,8560320691627378516121),(107,42540123623360976737243520679535247456),(108,98418036121702),(109,963886881375977558),(112,866596112242148767599620784158),(113,815241702775717928),(116,6577365011),(117,954873085051469896),(119,11678261344),(121,792727003912568876),(124,954868685393428505),(126,106115020169260),(127,7121298993148379004968),(130,7969961819876625735833),(131,19344621101943064459608070),(132,9445602257235738828896),(133,77379369959565393478533216),(138,633897239760540312880249028710),(139,77379960309448088193933488),(141,125357748953229),(142,1071967225186164832),(149,8781555508725532311654),(151,633892403614634591979918524512),(153,14698111123),(157,120957017735308),(158,14765260954),(159,325349159708378895057096490936897555447904),(160,14765260940),(161,77379370009135229238321248),(163,14430150752),(164,5192841618348624176098336503431264),(165,9445804950009323208909),(167,117111478820960),(168,125908377215072),(169,69825498177561),(170,1031441426146468003),(171,1108013066849607782),(172,13422501913),(174,12953329817),(175,436897547534540832),(179,950368381549985854),(180,77379480572492334066810976),(181,21103746043025664333762027195264606214),(183,15906676780),(184,14832853205),(188,14832853088),(189,105563317854232),(190,12148088995),(191,9445732885267049750624),(193,7416487432921656639585),(194,12953329823),(198,7121258451955639648300),(199,38387305919409498479525894),(200,120410818682976),(201,990910679572979756),(202,12953329809),(203,117112149811244),(204,633891798893366767248842154080),(207,106113677860960),(208,106113677795424),(209,122609975935072),(210,9076870068534930620518),(212,17248010336),(214,869294244153262124),(215,1044961022799683789),(216,8523620439),(218,130307497607301),(219,122610244370528),(220,8707917141872414392364),(221,2150190464164125894778475111825424),(222,33549315001457922921250820),(224,968384431072108646),(227,125907840344228),(233,1153051260469190801),(234,5192608850860599279983914281066518),(235,436899197540278340),(236,1153047412648255532),(237,959382731254735013),(239,99517145063468),(240,7416419872882415575084),(241,125905424130092),(245,3579082729848781873169),(246,125906229436460),(247,125905155432492),(251,414377899861417989),(253,1071980970558169190),(258,129207985676457),(261,1062960025931423840),(262,3800412109894257418246),(263,92919941062758),(264,96218610196582),(266,8449424030210529992807),(272,486445941273698309),(273,10994736874783047458850),(274,118479416232129228423495686),(275,16577650814),(276,16846250110),(279,16846119038),(281,16576921702),(282,455616642187735187359204548676),(284,17248559230),(285,70124486732196820519288935),(288,131406606360702),(289,16040943742),(290,4685932387175938465818),(291,7449960530),(293,16040452222),(294,129204361715756),(295,125906228920364),(296,135804652871806),(297,7248552027),(299,1067479020399394860),(300,122610245099646),(301,11879653420),(302,15906480172),(303,15906725932),(305,106115691307134),(306,1062975419295498403),(307,106115691176062),(308,9445859000898814984294),(309,141300197212256),(310,1062946280089681964),(311,1062946280492531756),(312,122606217838688),(313,1062942981554798636),(314,1153052361390276734),(316,9445859000902036734078),(317,9076870068534930358374),(320,9445859000902036996222),(321,69826371133531),(323,106114751733804),(326,138004414546047),(327,141300130111585),(328,14832804045),(330,66498779207029954796863532),(331,14832738400),(332,106114751782956),(333,39715433032384132140578288250400219239),(336,1153052360249057324),(338,9445804951657180807212),(340,32039670540120756280557591),(342,3578961109017128280070),(343,69218419556781605782618156),(344,12148039724),(345,53332488683551),(346,106114751733918),(350,1108011417582166118),(351,106114751643692),(352,125906430894124),(355,1062962223813787692),(357,11207385107),(359,436899747228983364),(363,106115020169379),(372,77380034168475377247715372),(378,1368126),(380,118761551593568),(381,14698610901),(387,314455509878370257649736400900),(388,8523194394),(396,7933045818124619472919),(397,990879889287684140),(398,9445804932963335544934),(400,274854124556255105468384968743),(403,1031441426146566188),(406,8523079703),(407,589330189420595642534363709536),(409,9261337509270549151846),(410,8154438279359928402016),(412,1053962173263904920),(415,6494037630451750895660),(416,125906229542956),(417,106115691053182),(425,8449568162992670687328),(433,108312768168068),(434,109412279795844),(435,968391031161602144),(436,124805442584708),(439,8634071634176791216224),(441,106115020169312),(445,15235195044),(447,954873082366599253),(448,125905423613996),(453,6778748973),(456,954875284611965060),(457,1026932878649892996),(459,9445858996502446194784),(461,179226167279687),(462,905323042246434860),(463,179227241136199),(464,118210990497894),(465,14362935495),(466,9076870065234516426854),(467,11476983911),(470,99517748781100),(473,77380033974814546494210144),(475,1071984269495500896),(478,972894629647876140),(479,117111746986028),(483,42540367076656659825509152104693678176),(484,67405695094810941777231969),(485,3671559371878183554208254948573228),(486,1031441426146467884),(487,125907236102188),(488,77380476935376840541847648),(490,864790646204071980),(492,15638012006),(493,8560208090637752320102),(494,12885401645),(496,2576128492272010172379743740559366),(497,217710416576588),(498,8191327260608715497568),(499,274854729018917189512484692007),(500,633891798893375774445882146912),(501,1765436344710070278),(502,5192841616534534393829402996621408),(503,222658218901580),(507,6641512465361751695430),(508,60452932304050583939768345),(509,120407396073604),(512,9445602261633785274464),(513,968391031295828064),(514,8412674663848725970988),(515,16040050729),(517,1153027620231053408),(518,15369412771),(522,120960709206169),(526,1049464070926041191),(528,314468810091784603746863480838),(529,128106594902118),(531,9445804952204318916652),(533,216061149134924),(534,220459195646028),(536,572014330435149860),(537,1031441426145919020),(538,13299659921938696804286468),(539,905329639316308121),(542,1031432078149599276),(543,1062975417483051052),(549,14027432032),(550,128108473950310),(551,14027399264),(552,12953460780),(554,14026940512),(555,941364485729419361),(567,4021867644610805334060),(569,1044961020786016300),(576,869294244153565228),(579,8449599694788474773668),(580,15637749862),(593,8375790200495499944038),(596,32039854976019803309998086),(612,3726679202636424093716),(619,3837359656632313913361),(621,8818606645399897866284),(625,119311441666144),(626,119311441272928),(628,119311307448416),(629,119311307055200),(631,119310501748832),(632,125357748813929),(633,16577650790),(635,977398780306587745),(636,977397680794959969),(641,1573044),(648,1031423831812808851),(650,9445804952206936621100),(656,507911),(668,995415378645057633),(670,1765480877145587718),(675,70126147164337937719640196),(678,5192886188118604533578424067612769),(686,122610244640864),(688,12080095277),(691,9224389968582357172326),(692,653078574978506756),(705,1958015),(707,122610110439520),(714,9445732885817342558304),(715,9445732885816805687392),(722,990909029164687404),(729,1044961022799421484),(730,16040943718),(733,70125113998057619821199513),(741,1058473469204021350),(743,69825834000444),(757,14757800630218742456341),(760,69217792367483099658092646),(761,1031441426146426982),(774,9445777926760680521824),(776,1004359347591594057),(791,129757741351014),(821,253977),(825,8449577170191053504614),(829,5192871329514251331994331001659550),(852,17181605972),(864,1062975420436652134),(880,74354915308977698025840665),(894,17248559200),(898,1769933346462285828),(899,9445795942809665667199),(900,27202085455049002116497412),(906,222847947635388947155938050054),(910,3350793),(911,753709),(913,262473817026188621641226010630),(914,217710081089596),(915,14757800630218742456338),(916,19344510362924130062434310),(918,609135717120774578350027063398),(921,468429893160771625),(926,1301589772346810386),(930,3350811),(933,12818505753),(938,3350821),(939,17946687566265440769844575520956989480),(945,3350827),(949,69826371133527),(950,7933005282983690838118),(953,3285317),(956,3252551),(961,4095654622005155168302),(980,8523538457),(982,38387305919409498479984711),(988,11879653534),(1002,963859390498111574),(1004,9076870068531105128550),(1006,1108014716520284262),(1014,69218862391245859177250918),(1017,98966919331972),(1021,1062975417483559014),(1022,32039854976013205434843140),(1023,118761551593565),(1026,3579091737044815364113),(1027,9445602259984987791520),(1035,729666712316706840),(1062,572010485164736543),(1065,8449577176790941769861),(1087,8523522093),(1091,999917329072070758),(1101,1153052361860161737),(1103,97318054715554),(1105,120960574849203),(1108,574473094970082794893888233608),(1113,109961364119641),(1120,12953460894),(1126,99517144965164),(1129,8597173647378755453093),(1132,8560320698775345209508),(1135,1031441424670032005),(1139,436884901003075609),(1143,436889297707253777),(1148,65289927187899670831825049),(1150,117657945514073),(1154,106114550341785),(1168,486445391383207977),(1171,125907034874025),(1172,9224480046622352777363),(1173,8781713156154108223584),(1176,108312969625746),(1178,972895731106513023),(1181,117661167190105),(1197,12349513875),(1202,7121298997547969486944),(1203,1040478),(1213,56630687637529),(1217,436900847076179985),(1219,97318120980524),(1221,7859218300091782922393),(1222,71335183677961896250147016),(1226,896273507364388902),(1233,56631627382820),(1234,1967626492090138448963675242037254),(1240,8523726913),(1245,8560118009301034098824),(1253,436897548071370772),(1256,833265441161150488),(1257,125909316288644),(1258,869299193029853337),(1261,1648386740300103743),(1262,1062977070777671843),(1268,70124745022643749386526856),(1270,1040406),(1272,51682952798227),(1275,106114550341728),(1278,59380540940324),(1284,8707921674611717644457),(1288,120411020501088),(1290,8560320698775009304709),(1291,1031445275242733732),(1299,589330793883518957352520056934),(1300,33249297426088779860983830),(1301,385065),(1314,414379550068875332),(1323,532518),(1326,60480052568134),(1330,5838979097),(1335,117112149655684),(1336,1004424227301081185),(1338,128105185615972),(1346,120960709206112),(1353,2576106207840035062536018248007686),(1359,129207985578148),(1367,16040058942),(1368,16040583295),(1375,59930162380869),(1377,50583374045252),(1383,328785315336847385),(1407,7248552021),(1412,15905595477),(1414,5838782489),(1418,51682885672985),(1431,1783474932475453458),(1433,95668787273893),(1438,3726679202636424093732),(1441,128657491853492),(1442,414379549934166035),(1448,828761848311808040),(1453,314468810091802614296880726022),(1457,53332018733101),(1463,1053962173263708200),(1464,8523595841),(1467,1031445275444158665),(1475,69825498669118),(1480,1031423831544315944),(1486,6510305340),(1494,864790645533081752),(1506,69823350808617),(1510,486445941138989091),(1513,463918596079820825),(1525,50033685340228),(1527,468400752277348360),(1538,7181140013),(1562,1040494),(1566,8523169818),(1574,6510256188),(1580,7181475900),(1582,106115020038291),(1591,7084364974254185283648),(1595,6778527789),(1598,69825901084719),(1602,101167217803411),(1603,68916741670855886178033801),(1616,574464631308560197744541761668),(1619,1112518865903722660),(1630,1053968221517553861),(1632,55531847393340),(1634,12349513891),(1636,1941725),(1637,1810477),(1638,11476885566),(1639,463924643527991334),(1643,6510256173),(1644,7248511021),(1646,990909029164687524),(1654,31435797948646747076239365),(1655,1040422),(1665,8523669545),(1669,884781),(1670,1941549),(1718,6778691661),(1719,7181475932),(1734,116561655931021),(1736,8412688192243150422181),(1737,3800358068347996520473),(1738,33551602663468979917799451),(1743,828761847036739624),(1745,57181517660167),(1749,38387232159456451948437542),(1776,954851092133806121),(1791,827437),(1792,125357210992685),(1811,8523661377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480750 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x27c407885010e29 0x1b4451582e50602 0x68c41080530966 0x115446080510a82) (w 0x843e7830d080e 0xc441338343014e 0x1f4003864b04d6 0x101c1d94021805a)) (q (w 0x8403e826b06ba 0x62010c00f005a 0x212200cc2671182 0x9ac010880f002e) (w 0x502007c00f005a 0x101c22a85151992 0xb40d0826b00ea 0x5e01682670686))) (q (q (w 0x9ac13882bf0815 0x9d412580268043 0xb413580170042 0xa841528b6e802f) (w 0x9ac1a1824108aa 0x9ac20581b704e2 0x215a010c02d08a2 0x1a8420e8a6509c6)) (q (w 0x6c0288cc9013a 0xd0c0d084550b2e 0x6e016826b0622 0x5c22880210816) (w 0x5e007802d04d6 0x4ac1d182f50749 0x192c49087330b3a 0x90412883110c16)))) (q (q (q (w 0x8613388c10346 0x115404e88c100a1 0xd0c0d080211242 0x86325826b04ce) (w 0x7e45678b0d1175 0x9e41d186af074a 0x101c49082330256 0x840e5864b04d6)) (q (w 0xb413881a31182 0x248404e4027800e 0x192c135802704ea 0x5c003802d0042) (w 0x1d2c42b4021801e 0x17f405b40278346 0x161c24540618bf6 0x14642e1836b06ba))) (q (q (w 0x1b4442a84590d46 0x1841868b15093a 0x131c07688c1004e 0x150413881a310ae) (w 0x6a030c64b04d6 0x6e01682671182 0x1a342cb851919b1 0x9d412589f706ba)) (q (w 0xb413580610036 0x5c01080070c96 0x33241f6400f801e 0x47434e805309ea) (w 0x99c15a826b08aa 0x68c12083430342 0xb400782f305da 0xd0c135800f0802))))) (q (q (q (q (w 0xcd42cb4017805a 0x68422a80c700a6 0x6e15a810900ea 0x2fc2cb8cc90371) (w 0x9ac03a801b08aa 0x3c13382b504c6 0x5c01683430342 0x165c28c838a8037)) (q (w 0x9ac003801b08aa 0x5c01683430342 0xb24135840a802f 0x3e0078017005a) (w 0x25a00bc22707a1 0xe4a00dc00f0116 0xb641d68119077e 0x64c27681970922))) (q (q (w 0xa5408c82de8043 0x13b408d80210282 0xac40cb81930922 0xb6045884a8043) (w 0x21e2029c23304d1 0x1c640a8061919a 0x2060be8c6f05b9 0x1904051c26d00ee)) (q (w 0x21e40ef85230d96 0x3c00d8029130e 0x2de0b883388167 0x96453840b98522) (w 0x97400585a50672 0x92c126829306d6 0xf2c079826d013e 0x2043568077067e)))) (q (q (q (w 0x77c1ea802f0562 0xcfa005c9870206 0xf5404080d900ee 0x8cc04e87d903be) (w 0x21e400585fb0bfa 0x1c408180b3130e 0x22c00d800f000e 0x2c63b8e010017)) (q (w 0x128c247400b800e 0x6e23484df03f6 0x3372038cdff000d 0x27f42e181c306d6) (w 0x76c16e40778b3e 0x8ea04fc8a30922 0xb441b140b393d2 0x32e19d80e2818f))) (q (q (w 0xd6406ac1950685 0x36617682c9100e 0x3561ac80d506c1 0x6140ca88c10229) (w 0x241206ec09d0472 0x41409382b50022 0x462708d91190e 0xd0c15f80750029)) (q (w 0x56038800b04ce 0x4aa00fc287003d 0x292071c09d08a2 0x15a41a140f1830a) (w 0x108c2dd41018622 0x3540ae80a08213 0x354143880e8143 0x2a050c2390142)))))) (q (q (q (q (q (w 0x2c05088130056 0xffc0dc40a180e2 0x98c1a5801500ea 0x1904038800b0686) (w 0xd7405082170d96 0x57403884510472 0x14640a040158016 0xd741a18075002a)) (q (w 0x574038823908a2 0x35200ac8130016 0x54050c23908a2 0x37200ac0710016) (w 0x8c416340d58912 0x37634e869908ae 0x201447784970735 0x8244ed83eb14ba))) (q (q (w 0x1a9406882e705ca 0x10ac03987bd0b3e 0x316466086410ef2 0x31345ce86cd0e4a) (w 0x81c5868726821f 0x1dcc3aa81d1000a 0x170c35283790eea 0x167c2fe89fd0442)) (q (w 0x9ea002c87d01c6 0x16842d187230596 0x8cc244809d0b3a 0x18244fe85c50b92) (w 0xc6c66680f28223 0x4c188834300ea 0x124a009c4510472 0x97412f8b430792)))) (q (q (q (w 0x170c06e827506d6 0x354052859f0496 0x4c0c28195069a 0xea430481110386) (w 0x220c28c8525000a 0x1f7c57f82530d96 0x114405088490472 0x5b42c040058206)) (q (w 0x2d41a1843906ba 0x4e228823903a6 0x15ec22083ab0375 0x4041ae816d0b02) (w 0x92c07840d586ea 0x1d41a180dd06ba 0x3544d181c304da 0x1924039801310fa))) (q (q (w 0x1432086c90c86 0x1f7c424866b021e 0x114411c81030126 0x1c400580230142) (w 0x160078015000e 0x203a009cb510195 0xcec4e8801301fa 0xcec4e880a08027)) (q (w 0x5603880050016 0x2064203804f0035 0x8e4025800911fa 0xfa00dc4d50996) (w 0xbc029403f86e2 0x17240a081c3069a 0x14642d2836b0236 0x28411c80070d96))))) (q (q (q (q (w 0x14005807101c6 0xd740538342805f 0x1604159816d0e52 0x234c13640538676) (w 0x14642d2811b0826 0x1a6434e843900a6 0x240cb802f0c82 0x38c40c8a2b007e)) (q (w 0x1f3c203804f0036 0x2c11c84510096 0x1c00a860b001e 0xd200ac071000a) (w 0x6e11c80a101b2 0x6a017c2ed0069 0x1400a810300e2 0x8a002c00f0016))) (q (q (w 0x3c002800b00e2 0x3441f14005802a 0x424019876c8017 0x1c2fe84f1011e) (w 0x30d45c38782801f 0xc6200ac3291456 0xca44b389ed02ce 0x262a011c3a10037)) (q (w 0x14f436e403382ba 0x1ea42018898806b 0xce1798032807f 0x160432084390169) (w 0x148c26580710d96 0x186038806080a7 0x10ac174853d155d 0x190432181770842)))) (q (q (q (w 0x1c436580531ada 0x148c2658005000e 0x5ec14787e31122 0x14e002808b00c2) (w 0x11fc44c84591269 0xea41b884f9148a 0x22c425806100a6 0x148c2658005000e)) (q (w 0x167c4ca88a880a7 0x22140e084e7001e 0x26ec0fc81b10fe6 0x1ac21b81e100be) (w 0x14003839d0c46 0x3e179807108a2 0x1c443e81df0195 0xbac6d5839e80bf))) (q (q (w 0x1ddc11281ab00b2 0x1a421584350e3a 0x75c07480250552 0x213416784c908fe) (w 0x16f432186490fbe 0xdc459e8aff046a 0xbcc007805f0c12 0x1400380710206)) (q (w 0x3e02985230996 0x9603880fd1025 0x199410382491879 0x1d8c52e85e9025a) (w 0xf8403487ad0e8a 0x167c2fe8da30842 0x148c0028d6d00e2 0x6a02cc4cb000e))))))) (q (q (q (q (q (q (w 0x1c407e88850306 0x2d1402c80050362 0x9436581530c86 0x148c2658005000e) (w 0x6c07e887c8037 0x3e029800f00e2 0x1a43a2812d1879 0x11fc0eb823f019a)) (q (w 0x1904137884d0992 0xdc459e8aff0386 0x132c0028007001e 0x1c402984510a46) (w 0x17a410387fc801f 0xddc3d6842101d2 0x8d4321864907c2 0x1c2cf85fd15fe))) (q (q (w 0x6e29184cb000a 0xea400d81c11b3d 0x1c4424802b0fae 0x140d8885700a6) (w 0xdc411a4025801e 0x213a02cc4cb0c12 0x21240158059004a 0x960078053000e)) (q (w 0x6c400d802310ad 0x1402c884f0fae 0x94424802f000e 0x220a007c053001e) (w 0x3c01481030026 0x16d4213401b80e2 0x389c43c402384be 0x14e3d48856804b)))) (q (q (q (w 0x166038807d0809 0x114437e819906b9 0x14041807d00b2 0xfc0bd405980e2) (w 0x1861958c7c80bf 0x1c41de84e900bd 0x16443c800500b2 0x1a4010887880d3)) (q (w 0x22c041805900e2 0x30d407380788043 0x1ea433589ed12ce 0x33bc2f1832080b3) (w 0x18241b88beb0762 0x14421c844f109e 0x1b6c36e86610a82 0x203c18884d31ada))) (q (q (w 0x1bf40d6837306ba 0x14003807d08a2 0x147c02c406980e2 0x23340bd80071ada) (w 0x1c4002808b1096 0x141461e407380d2 0x8fc03cc96700b2 0x1cc365864104de)) (q (w 0x1c6b6898703be 0x22c42588cd02f6 0x1a6002806900e2 0x21f41b88beb00b1) (w 0x35b436d8661023a 0xac18888130126 0x1bf41b0835d1092 0x1c4034800708a2))))) (q (q (q (q (w 0x22c43c800500fa 0xcb4183405980d2 0x2faa034c9ed0652 0x28ac3c1845d157e) (w 0x1a74227837f083a 0xc4436d8661076e 0x35bc22886fd0816 0xc28c8cc90d96)) (q (w 0x1f403882170042 0x1400380591ada 0xdc45f5832080e7 0x144227887d099e) (w 0x30d44b386610a82 0x114437e8cef1a06 0x1c02c860b1ada 0x1f4039818d000a))) (q (q (w 0x7f40de405180e2 0x33bc61a807901ce 0x33b43f1807113da 0x1643058d6d0116) (w 0x1440bd84d3000e 0xf9c61e4073800a 0x1c40028cef186a 0x1461a89671b2a)) (q (w 0x1646b68a2b1a06 0x1e600280070c86 0x30f431880bb0445 0x23e0028a2b186a) (w 0xfbc3b0824900d1 0x17242e283770b42 0x1f8c038808f0862 0x1b2c28f8bcd1ada)))) (q (q (q (w 0x4a400380050c16 0x1e43658519027a 0xec02880590116 0x1bf4354403b80e6) (w 0x8401d80518052 0x190c68180148043 0x1c29186cb0c92 0x8201dc021000a)) (q (w 0x3e01d8475001e 0x1b2c6b786490029 0xee0038021000a 0x30f461a86310029) (w 0x1464292813d0252 0x84002815d0076 0x16628c803a802b 0x149467783211869))) (q (q (w 0x16941b5803b0a3a 0x5440f881300b2 0x840028071001e 0x8200ac0070c16) (w 0x11a4008401b8036 0x212401588850066 0x8400281b10036 0x204c00a80710026)) (q (w 0x4603880150026 0x3c40f804f0035 0x6e0278010802b 0x13842348c87024d) (w 0x574424802b110a 0x8400d80130362 0x4400a800500e2 0x6c00988128023)))))) (q (q (q (q (q (w 0x1712008c0710022 0x190c2d08709039a 0x7f4073816b048a 0x259c5158b870a42) (w 0xca461a8cef13da 0x54c30584d900e2 0x4400280070042 0x5aa009c0051a06)) (q (w 0x30d46778967050a 0x56002802109b2 0x2cba00dc0071ade 0x91c0738c3d01a2) (w 0x30d44f680150c62 0x140108153001e 0x56010801b0a3a 0x140bb85750069))) (q (q (w 0x17ac086401b8042 0x54008403381a2 0x6c01986a4806b 0x3c21683e30856) (w 0x167c00281b109b2 0x84292851d000e 0x143318c348037 0x1a945c3800a8067)) (q (w 0x1b2c324832913da 0xd42cf80330036 0x840038011001e 0x3f43ef400b800a) (w 0x1c4009800b0fae 0x2214443887c8017 0x45c08d84da8023 0x15040088197013e)))) (q (q (q (w 0x109c330876b0db2 0x84038802304b6 0x14007800b0052 0xa403880230172) (w 0x1904016800f0016 0x63a008c00b0206 0xf8c3bc839f09ae 0x1dac36c82830072)) (q (w 0x109c35086610872 0x1364038825b0912 0x1c30480050042 0x190c3248011005a) (w 0x46320800b000e 0x21e2009c00b0059 0x109c46686611362 0x8414780710026))) (q (q (w 0x440bd800b000a 0x14010828f0c82 0x1f8c00a40118016 0x560028e270016) (w 0x1b6c3ab827f068d 0x1ffc5b8836b0aea 0x13c4365851d0a4a 0x6c444284e1015e)) (q (w 0x4c4668879063e 0x1c007802900e2 0x5ec002800b0042 0x44002800b002a) (w 0x16c71380048023 0x16010800b0022 0x21e44c381df0145 0x19040108071012e))))) (q (q (q (q (w 0x1da008c08b0016 0xa443c86cb0a32 0x1c2fe800b001e 0x1600280110116) (w 0x93c42440078b72 0x2e002816f087e 0x1904495400f807a 0x20c424858307d2)) (q (w 0xdcc02940118dfa 0x10c00781470022 0x3434062400f800a 0x3c04e823907b6) (w 0x2c04a8043035e 0x13cc0ab400b800a 0x25402181b1110a 0x96446c400f800a))) (q (q (w 0xb3418e8b330746 0x9ec0d282810132 0x27411c83db0666 0x25402181af0466) (w 0x19045134011800a 0xfa41d185830572 0x1f40cc814706be 0x3c04186fd029e)) (q (w 0xbdc00280430022 0x1a62009c103042e 0x10c0b78451027e 0x5600281510dfa) (w 0xf400dc24f0009 0x1b82010c2170022 0x2341a088df0d5a 0xc24002840d03da)))) (q (q (q (w 0x20c03e813d0252 0x4c01082170022 0x7b45d6400b8016 0x22c0404013800a) (w 0x2542268a1503ce 0xc3c2e74021800a 0x16a011c0211096 0x2f1401f402d91ce)) (q (w 0x1b3432086c1005a 0x6c011800507ba 0x4a011c00b0a06 0xab2019c1030042) (w 0x86010884b0fae 0x113401ac09d0349 0xe60028233012a 0xe442587d70191))) (q (q (w 0x20c1a98a850746 0x8600280330042 0x6bc04e87dd065d 0x1411980950086) (w 0x20c1a98a850746 0x140198021005a 0x2e00585030046 0x1fb2010c4f30579)) (q (w 0x159c35d83a308da 0x2740d78333034a 0x1411980950086 0x64427080308047) (w 0x2941b180f50242 0x8441078065120a 0xbcc12b85f1047a 0x78c21f8287087a)))))))) (q (q (q (q (q (q (q (w 0x1404a844d142a 0x24d42198004805b 0x6c4442846909c2 0x1200ac02d002a) (w 0x8a45a1402d8702 0xb40084033845e 0x8443964015802a 0x48447c82b501ee)) (q (w 0x1384179815d020a 0x1052016c00509e6 0xe60d888851996 0x2d0c1d180430fb9) (w 0x10545bb86ab0712 0x20c04382f91422 0x5401c800509d6 0xb41d18034802b))) (q (q (w 0x2442268233012a 0x140c00a8011000a 0x208200ac00b1026 0x1404a81b10042) (w 0x83c64288168043 0x28540f382ed1942 0xb60028095089a 0x1f409e81290611)) (q (w 0x151a010c0210106 0x28540f3851105ae 0xd60028095089a 0xb7c27081f10fa9) (w 0x11d44ad806d081a 0x840d8800505de 0xe600a800b0036 0x8401c84eb00d9)))) (q (q (q (w 0x5400584750036 0x17cc0164021800a 0xb6008800503ce 0x4201cc2c10009) (w 0x2c010802d006a 0x7e452b4011802a 0x8cc021809d04f6 0x1404a817b102a)) (q (w 0xb606382da8043 0xd6002824f0029 0x79c288802d0ba9 0x2542268a1505e2) (w 0x1f5c031402d800a 0x2f1404b403b9096 0xee016803b005a 0x172c2da889f076d))) (q (q (w 0x7c40ee80b10156 0xb404a804311b2 0x140c8835309d6 0x4401080350076) (w 0xd92016c0150016 0xb4c16883a310a6 0x8c06981a50d72 0x8cc04a8043013a)) (q (w 0x44010802d000a 0x12005c00b002a 0xe0c00240118c42 0x860f38004802b) (w 0x12011c61f0009 0x16cc002402d82de 0xee2d88004806b 0x1201fc5d90009))))) (q (q (q (q (w 0x174c00240598bae 0x18e2e8800480b7 0x12032c38d0009 0x195c00240698712) (w 0x1c61c3800480db 0x12039c61d0009 0x7a4002407783e2 0x2062ea800480f3)) (q (w 0x12043c6510009 0x11cc002408d855e 0x246003846e811f 0x1204fc9270009) (w 0x282400240a3994e 0x2ae65e8004814b 0x12057c9dd0009 0x263400240b19722))) (q (q (w 0x2e61e68004816b 0x1205dc3cf0009 0x226c00240c584ca 0x32e0ec80048193) (w 0x12066c1b50009 0x10c00240d18c5e 0x34e33980048087 0x1204ac0950009)) (q (w 0x33c00240d58ff6 0x1e0038a74819f 0x1206ec5110009 0x81400240e3890e) (w 0x106020800481cf 0x1202ac0550009 0x52c00240e9842a 0x3ce50b800481e3)))) (q (q (q (w 0x1207ac1550009 0x7b4002409b8136 0x3f61a0800481ef 0x12082c1e30009) (w 0x1834002410983de 0x3060608004821b 0x12087ca9f0009 0x5440024037806e)) (q (w 0x4560e380048223 0x1208bc3270009 0x135443e400593a6 0x4cc12c85168233) (w 0x5c417d83fb09ee 0x9b208dca6f045e 0x952047c08f1b1a 0x9b4139800d0532))) (q (q (w 0xffc1f98d8d0722 0x36005809500b2 0xa08ec87f1105 0x3401783f50a72) (w 0xac41a8829904aa 0x15413682730072 0xe00580cf01ee 0x24a41f983f50519)) (q (w 0x1dc49880d30722 0x34405780630042 0x3c00580950086 0xd8c02c400d89e6) (w 0x35201cc0f70902 0x342c01a40558042 0x190400780950086 0x335c001400d801a)))))) (q (q (q (q (q (w 0x19c29186cb0c82 0x335c01c40038016 0xc1778c5d198a 0x19c29186cb0c82) (w 0x3c0058095001a 0x3605882de8007 0x6c281400f98ba 0xe418780968073)) (q (w 0x313457f864100aa 0xc281800b0052 0xb422886988007 0x335c04e80430472) (w 0xe6001800b1106 0x4ac06482cd07b5 0x1561ec809d0472 0x2d2031cb0900b5))) (q (q (w 0x10c11c80f11a1a 0x6c0058095013a 0xe01c800300aa 0x25403140398a06) (w 0x1224010800b0052 0xe2033c0390006 0xa404b8b630036 0xe033800b0006)) (q (w 0x25404e81a9078d 0x3c419940398466 0xe404a809d0352 0x114401686a08073) (w 0x1a62033c6fd089e 0x1144016835d1562 0x47403e80430dfa 0x96012800b0006)))) (q (q (q (w 0xc02180550071 0x23a012c0250a06 0x1041974055805a 0x6a401c844f0192) (w 0xe604a809d0086 0x6a005c00b00a1 0xc012800b10fe 0x6e16980fc8017)) (q (w 0xe001800b0071 0x2e0db81790b29 0x960388109007d 0x60201cc0f9101d) (w 0x1e453740418e7a 0x3d400a80e30922 0x2d0c68680a48087 0x2e4021829102e2))) (q (q (w 0xc027884880a3 0x26a028c05100e3 0x1c7c08b407788da 0x5403b84910a32) (w 0x146441801580a2 0xc027809f10a9 0x22200ac01500a2 0xb9c1728983040e)) (q (w 0x12b425380e50a82 0xf0444280df08b2 0x2b0c4e5847f07a6 0x28c1d3836b011a) (w 0x2bfc320826f007e 0x443ef8813168a 0xc29184cb020a 0x335c00a8071050e))))) (q (q (q (q (w 0x941b14051802a 0xb403980af007e 0xeb41b4402581ee 0xee00d86b70076) (w 0x14466b801b0049 0xb240594015802a 0x1cc179806b13aa 0x6e0ae88490006)) (q (w 0x6c012c21700e1 0x13c007401b802a 0xc00a801b05de 0x21240088066801f) (w 0x5604180428023 0x165c5a1811d036d 0x1bf4664808700da 0x5403e820b089e))) (q (q (w 0x4600788490022 0x378200ac07300cd 0x5403e81110ac2 0x5a2008c00f0022) (w 0x2dba00dc6fd004e 0xa5c66481790186 0x203c43f801b0b2e 0x113c37e807310aa)) (q (w 0x5403e811106e6 0x4ec066807e8037 0xb342cb81630aba 0x1a5c34f8cc91182) (w 0x1cc05686610192 0xc03e844f0dfa 0x3c008801b002a 0xf9466487068023)))) (q (q (q (w 0x21422786fd00e6 0x1ec33d401589de 0x13bc042844f00e6 0x54135800b04d6) (w 0x3c00884ef00fa 0xe9c03782368017 0x9b4032826f00ea 0x2c01680bb020a)) (q (w 0xf4007c0030592 0x2d6c4d24007800e 0x9dc42686270772 0xa445a1836b0092) (w 0x123c09388f90a32 0xcec0ae841505f6 0x2c43e86030fbe 0x1384179810308d2))) (q (q (w 0x46401880070006 0x8c02a40078016 0x460058287020a 0x1e03880071105) (w 0xfac0838bef0e09 0x44424805700c2 0x21343ef84750676 0x180c0f581f7168a)) (q (w 0x2c43e88130a46 0x335c00180070996 0x57c0484015800e 0x148c4268a930152) (w 0x2b410186650cc6 0x180c26586cb0fbe 0x4400188490a46 0x21f423a81030676))))))) (q (q (q (q (q (q (w 0x540038cd70016 0x3e0078010800f 0x4605082f70046 0x4200ac04f0005) (w 0x8241714011800e 0x3840bb84a9064a 0x1e8c3de8439017a 0x1904326842b006e)) (q (w 0x342c3358b9d180a 0x180c40987df061a 0xc11c800b10fa 0x2c459800700e2) (w 0x90c14d40118022 0x8c164835f0a9a 0xc11c800b05e6 0x44003815d00e2))) (q (q (w 0x8c00f800e800f 0x472007c8490dfa 0x1c442800f028e 0x5641bf881e801f) (w 0xfdc36b83f88023 0x21f4409839914ca 0xc00584951276 0xc4402e401b801e)) (q (w 0x212401582c912ca 0x1c007801b0006 0x11540bf400f804a 0x5c05f83431686) (w 0x6e019826b0346 0xc44041866101ad 0x3b453288831452 0x6c4428bd30732)))) (q (q (q (w 0x2c43e860304d6 0x8c164810d0006 0x9ac42480931026 0x7200dc007001e) (w 0x115401b869f1992 0x76164826b0686 0x11449d83670021 0x1b434e40118006)) (q (w 0xe5c14e80330896 0x25ec2038d93110a 0xc43e88130406 0x1c007801b04d6) (w 0x7407f401b8016 0x67c10b80230592 0x1a8c3088274803b 0xc1718ccf0622))) (q (q (w 0x139400c8274803f 0x101c00f88850346 0x9ac00e88490406 0x3c001800b10fa) (w 0x27c003c0070036 0x1c4ad800c801f 0x66003802f001b 0x64006c2ef0019)) (q (w 0x213a00dc015000e 0x215a007c00b001e 0x1643d48d8d0806 0xec016845104da) (w 0x1c1b9800b01ee 0x20c5428052803b 0x215200fc00706e6 0x203c00e801f10fe))))) (q (q (q (q (w 0x3400d800706e6 0x1a006c015000e 0x5a00dc23901b2 0x16412a86af04c6) (w 0xd9c05f8d8d018a 0xc11c800b008a 0x299407681d4803b 0x7e00186030732)) (q (w 0x1144137801d04d9 0x104089401d805a 0x13406f81f70a02 0x40418080a70002) (w 0x1f41ae83110686 0x16a000c0030676 0x9d435786890d0a 0x230413381a3002e))) (q (q (w 0x19ac00e830d0002 0x2c02283670012 0x5e0018239000e 0x425880fb1181) (w 0x3dc058830d08e2 0x68c1138009002e 0x19ac00f885706ce 0x44007801b101e)) (q (w 0x2c02282390032 0x13c001800d000e 0x12c00340018006 0x140c000c001001a) (w 0x260008878800f 0x1a6422b8099008d 0x96c05c8069021e 0xb406580bb020a)))) (q (q (q (w 0xa3c01e80030046 0x22c00080970002 0x2c088805e8017 0xd2005c08b0002) (w 0x21fc014400d8076 0x1c011800d0016 0x4009400f8002 0xe43f1817b041a)) (q (w 0x2c0458029001e 0x2e0008003000e 0x21e2007c01310f1 0x3c0008023001a) (w 0x45405b400d8002 0x2aa007c00101e6 0x2bc01f80650236 0x840078d0d0016))) (q (q (w 0x25c011800901ce 0x42a007c001001a 0x4615b87b901de 0x1141b3801f1131) (w 0x6a408881591122 0xc0058815001e 0xdec031400f8002 0x25c01180090042)) (q (w 0x400780290002 0x460d480108027 0x92c0db8143025d 0x43434f80870672) (w 0x6a422780110d42 0xdba008c0010016 0x460008011022a 0x5e010837b00b5)))))) (q (q (q (w 0x92c34180ef0291 0x660058cc90352 0x641cb8bd301b5 0x5c0368339045e) (w 0x39c010801101d6 0xa440a80230012 0x2c00981a9001e 0x212a004c0010006)) (q (w 0x343f18009041a 0x40078029102a 0x202004c08b0006 0xbc400280c1018e) (w 0x37407480210046 0x212a001c0030012 0x85c00140018002 0x540004003800e))) (w 0x8b0006 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h26 h27 h28 h29 h33 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u25 := (R u57 (R u29 (R u27 Z1248 27) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3927,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 Z922 27),(R u101 (R Z1904 u69 69) 101),Z2651⟩,⟨⟨(R u7 Z303 7),(R Z4024 u26 26),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1145 7),(R (R Z2140 u58 58) u170 170),(R u120 Z2886 120)⟩,⟨(R Z545 u91 91),(R (R (R u29 (R Z1470 u25 25) 29) u61 61) u157 157),(R u37 Z2285 37),Z3317⟩,⟨(R Z782 u14 14),Z1751,(R (R Z2461 u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u101 Z1940 101),Z2689⟩,⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,(R (R Z2195 u59 59) u171 171),(R u120 Z2911 120)⟩,⟨(R Z595 u74 74),Z1562,Z2340,Z3380⟩,⟨Z804,Z1799,(R u57 Z2493 57),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3974 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u29 Z1025 29),Z2029,Z2753⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,Z2230,(R u121 Z3039 121)⟩,⟨(R (R Z704 u74 74) u94 94),Z1614,Z2382,Z3445⟩,⟨Z859,Z1848,Z2560,Z3822⟩⟩,⟨⟨⟨Z182,(R Z3999 u26 26),Z182,Z182⟩,Z1091,(R u57 Z2076 57),Z2806⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4134,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,(R u27 Z1358 27),Z2253,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u71 Z745 71),(R Z1658 u94 94),Z2415,Z3524⟩,⟨Z902,Z1870,Z2610,(R Z3904 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3937,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z935 27),(R u37 Z1908 37),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z311 7),(R Z4028 u26 26),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1158 71),Z2154,(R u120 Z2892 120)⟩,⟨Z551,(R u29 Z1502 29),(R (R Z2299 u61 61) u173 173),Z3321⟩,⟨Z790,Z1755,Z2470,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1196,Z2218,(R u121 Z2936 121)⟩,⟨Z599,(R u29 (R u27 Z1566 27) 29),(R Z2351 u14 14),Z3386⟩,⟨Z811,Z1818,(R u57 Z2506 57),Z3755⟩⟩,⟨⟨⟨Z141,(R Z3981 u26 26),Z141,Z141⟩,(R Z1046 u5 5),(R u120 Z2049 120),(R u62 Z2770 62)⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,(R u120 Z1226 120),Z2234,(R u62 Z3178 62)⟩,⟨(R u7 Z714 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2388,Z3470⟩,⟨Z876,Z1852,(R (R Z2567 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨Z186,Z4006,Z186,Z186⟩,Z1114,(R u121 Z2093 121),(R Z2830 u56 56)⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2260,Z3257⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1704 65) 101),Z2427,Z3550⟩,⟨Z906,(R u37 Z1879 37),(R (R Z2618 u59 59) u179 179),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u37 Z1915 37),(R u120 Z2674 120)⟩,⟨⟨(R u7 Z316 7),Z4067,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),(R (R Z2168 u74 74) u122 122),(R u120 Z2900 120)⟩,⟨(R (R Z571 u28 28) u140 140),Z1553,(R u101 Z2313 101),Z3325⟩,⟨Z796,Z1760,Z2482,Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3965 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1011,(R u101 (R u71 Z1988 71) 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z343 7),Z4094,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1210,Z2222,(R u121 Z2940 121)⟩,⟨Z629,(R u27 Z1572 27),Z2366,Z3417⟩,⟨(R u1 Z827 1),(R Z1839 u164 164),(R u121 Z2523 121),Z3773⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,Z1062,Z2055,(R u120 Z2780 120)⟩,⟨⟨(R u1 Z402 1),Z4120,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1270 121),Z2238,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨(R u7 Z723 7),Z1649,Z2401,Z3491⟩,⟨(R Z885 u26 26),Z1858,(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨Z190,Z4010,Z190,Z190⟩,(R Z1126 u94 94),(R u121 Z2106 121),(R u120 Z2836 120)⟩,⟨⟨(R u27 Z512 27),Z4148,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1434,(R Z2270 u124 124),Z3261⟩,⟨Z765,Z1726,Z2435,Z3635⟩,⟨Z910,(R u101 Z1889 101),Z2642,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3948,(R u65 Z33 65),(R u65 Z33 65)⟩,Z971,(R u101 Z1936 101),(R u120 Z2680 120)⟩,⟨⟨(R u71 Z321 71),Z4071,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2188,(R u120 Z2907 120)⟩,⟨Z591,(R u29 Z1557 29),Z2329,Z3352⟩,⟨Z800,Z1773,Z2486,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3970 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,Z2011,(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z4105,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u120 Z1217 120),(R u60 Z2226 60),(R u121 Z2944 121)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z1605 u91 91) u93 93),(R Z2376 u126 126),Z3427⟩,⟨(R u65 Z843 65),(R Z1844 u164 164),Z2541,Z3813⟩⟩,⟨⟨⟨Z162,Z3992,Z162,Z162⟩,Z1080,Z2064,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z431 65),Z4130,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u60 Z2242 60),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R Z1654 u94 94),Z2409,Z3501⟩,⟨Z895,Z1866,(R Z2593 u122 122),Z3900⟩⟩,⟨⟨⟨Z291,(R Z4019 u26 26),Z291,Z291⟩,(R u7 Z1132 7),Z2124,Z2843⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R (R Z1445 u91 91) u124 124),(R Z2275 u124 124),(R u120 Z3299 120)⟩,⟨Z777,(R Z1734 u33 33),(R (R Z2456 u64 64) u176 176),Z3645⟩,⟨Z917,(R u101 Z1896 101),Z2646,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3928,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u27 Z926 27),Z1905,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z304 7),(R Z4025 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),(R (R Z2141 u58 58) u170 170),(R u120 Z2888 120)⟩,⟨Z546,(R (R (R u29 Z1471 29) u61 61) u157 157),(R u37 Z2287 37),Z3318⟩,⟨Z785,Z1752,Z2462,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3953,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u101 Z1941 101),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2198,(R u57 Z2926 57)⟩,⟨(R Z596 u74 74),Z1563,(R u62 Z2341 62),Z3382⟩,⟨Z806,Z1813,(R u57 Z2497 57),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3975 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u29 Z1028 29),(R Z2034 u56 56),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z369 71),Z4113,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1223 120),(R u60 Z2231 60),(R u121 Z3142 121)⟩,⟨(R u7 Z707 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2383,Z3446⟩,⟨Z864,Z1849,(R (R Z2562 u58 58) u178 178),Z3823⟩⟩,⟨⟨⟨Z183,Z4002,Z183,Z183⟩,Z1094,(R u57 Z2080 57),Z2817⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4135,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2254,Z3251⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),Z2418,Z3525⟩,⟨Z903,(R u37 Z1873 37),Z2613,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3938,(R u65 Z21 65),(R u65 Z21 65)⟩,Z940,(R u37 Z1910 37),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z312 7),(R Z4029 u26 26),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1161 71),(R Z2164 u122 122),(R u120 Z2894 120)⟩,⟨Z557,(R u62 (R u29 Z1504 29) 62),(R u101 Z2304 101),Z3322⟩,⟨Z791,Z1756,Z2475,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3960 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z340 7),Z4088,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,Z2219,(R u121 Z2937 121)⟩,⟨(R u29 Z618 29),(R u29 Z1568 29),Z2356,Z3388⟩,⟨(R u1 Z814 1),Z1819,(R Z2511 u33 33),Z3756⟩⟩,⟨⟨⟨Z155,Z3984,Z155,Z155⟩,Z1050,(R u120 Z2051 120),(R u62 Z2771 62)⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u120 Z1227 120),(R u60 Z2235 60),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u7 Z716 7),Z1637,Z2389,Z3471⟩,⟨Z877,Z1853,Z2577,Z3866⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,Z1121,(R u121 Z2096 121),(R Z2831 u56 56)⟩,⟨⟨(R u27 Z499 27),Z4142,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R u27 (R Z1367 u25 25) 27) u59 59) u155 155),Z2262,Z3258⟩,⟨Z754,Z1712,Z2430,Z3551⟩,⟨Z907,(R u37 Z1880 37),(R (R Z2619 u59 59) u179 179),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u91 91),(R u101 Z1932 101),Z2676⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4068,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R (R Z2169 u74 74) u122 122),(R u120 Z2903 120)⟩,⟨(R (R Z572 u28 28) u140 140),(R u29 (R u27 Z1554 27) 29),(R u101 Z2317 101),Z3327⟩,⟨Z797,Z1761,Z2483,Z3694⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3967 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R u101 (R u71 Z1997 71) 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z344 7),Z4102,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1212 120),Z2223,(R u121 Z2941 121)⟩,⟨Z632,Z1588,Z2368,Z3420⟩,⟨(R u1 Z830 1),(R Z1841 u164 164),(R u121 Z2525 121),Z3774⟩⟩,⟨⟨⟨Z159,Z3989,Z159,Z159⟩,(R (R Z1070 u69 69) u93 93),(R u120 Z2056 120),(R u120 Z2783 120)⟩,⟨⟨(R (R Z410 u25 25) u137 137),Z4121,(R (R Z410 u25 25) u137 137),(R (R Z410 u25 25) u137 137)⟩,(R u121 Z1271 121),(R u60 Z2239 60),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u7 Z725 7),Z1650,Z2404,Z3495⟩,⟨(R Z889 u26 26),Z1859,(R Z2589 u122 122),(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4011,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1127 u94 94),(R u121 Z2109 121),(R u120 Z2837 120)⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,Z1437,(R Z2272 u124 124),Z3262⟩,⟨Z768,Z1727,Z2437,Z3637⟩,⟨Z911,(R u101 Z1891 101),Z2643,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3949,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z973,(R u101 Z1937 101),Z2683⟩,⟨⟨(R u71 Z327 71),Z4072,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R (R Z2191 u59 59) u171 171),(R u120 Z2908 120)⟩,⟨Z592,(R u27 Z1558 27),Z2330,Z3353⟩,⟨Z801,(R Z1787 u33 33),Z2487,Z3706⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3971 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,Z2022,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,Z2227,(R (R u121 Z2945 121) u122 122)⟩,⟨(R Z700 u74 74),Z1606,(R Z2378 u126 126),Z3430⟩,⟨(R u65 Z845 65),Z1845,Z2547,Z3816⟩⟩,⟨⟨⟨Z163,Z3993,Z163,Z163⟩,Z1083,(R u57 Z2067 57),(R u120 Z2795 120)⟩,⟨⟨(R Z436 u74 74),Z4131,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1338 u74 74) u122 122),(R u60 Z2243 60),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z739 71),(R Z1655 u94 94),Z2411,Z3519⟩,⟨Z897,Z1867,Z2594,Z3901⟩⟩,⟨⟨⟨Z293,(R Z4021 u26 26),Z293,Z293⟩,(R u7 Z1135 7),Z2126,Z2847⟩,⟨Z532,(R u29 Z1449 29),Z2276,Z3300⟩,⟨Z778,(R Z1735 u33 33),(R (R Z2458 u64 64) u176 176),Z3647⟩,⟨Z918,(R u101 Z1898 101),Z2647,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3929,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z928 27),(R u37 Z1906 37),(R u60 Z2656 60)⟩,⟨⟨(R u7 Z305 7),(R Z4026 u26 26),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),(R (R Z2143 u58 58) u170 170),(R u120 Z2889 120)⟩,⟨Z547,(R (R (R u29 (R Z1472 u25 25) 29) u61 61) u157 157),(R u37 Z2291 37),Z3319⟩,⟨Z787,Z1753,Z2465,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3954,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z991 u28 28) u148 148),Z1957,(R Z2697 u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4083,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1193,Z2201,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z597,(R u29 (R u27 Z1564 27) 29),(R u62 Z2343 62),Z3384⟩,⟨Z808,Z1814,(R u57 Z2499 57),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3979 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u29 Z1034 29),(R Z2035 u56 56),Z2760⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u120 Z1224 120),Z2232,(R u121 Z3143 121)⟩,⟨(R u7 Z710 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2385,Z3449⟩,⟨Z865,Z1850,(R (R Z2563 u58 58) u178 178),Z3824⟩⟩,⟨⟨⟨Z184,Z4004,Z184,Z184⟩,(R Z1097 u150 150),(R u57 Z2083 57),Z2824⟩,⟨⟨Z493,Z4139,Z493,Z493⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2256,Z3253⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1698 65) 101),Z2420,Z3545⟩,⟨Z904,(R u37 Z1875 37),(R (R Z2615 u59 59) u179 179),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3939 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u37 Z1911 37),Z2663⟩,⟨⟨(R u7 Z314 7),(R Z4033 u26 26),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1163 71),(R (R Z2166 u74 74) u122 122),(R u120 Z2895 120)⟩,⟨(R (R Z569 u28 28) u140 140),(R u62 (R u29 Z1509 29) 62),(R u101 Z2307 101),Z3323⟩,⟨Z794,Z1758,Z2479,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3961 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1205 u56 56),Z2220,(R u121 Z2938 121)⟩,⟨(R (R Z621 u5 5) u14 14),(R u29 Z1569 29),Z2359,Z3390⟩,⟨(R u1 Z821 1),Z1822,(R u121 Z2516 121),Z3757⟩⟩,⟨⟨⟨Z156,Z3986,Z156,Z156⟩,Z1053,(R u120 Z2053 120),(R u62 Z2773 62)⟩,⟨⟨(R u1 Z396 1),Z4118,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u120 Z1228 120),Z2236,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u7 Z719 7),Z1638,Z2392,Z3475⟩,⟨Z880,Z1855,Z2583,Z3868⟩⟩,⟨⟨⟨Z188,Z4008,Z188,Z188⟩,(R Z1123 u94 94),(R u121 Z2100 121),(R u120 Z2833 120)⟩,⟨⟨(R u27 Z503 27),Z4146,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1431,Z2264,Z3259⟩,⟨Z758,Z1723,Z2432,Z3613⟩,⟨Z908,(R u37 Z1885 37),Z2626,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3945,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u91 91),(R u101 Z1933 101),Z2677⟩,⟨⟨(R u71 Z319 71),Z4069,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),Z2170,(R u120 Z2904 120)⟩,⟨Z578,(R u29 Z1555 29),(R u101 Z2322 101),Z3328⟩,⟨Z798,Z1763,Z2484,Z3696⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3968 u14 14),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1018,(R u101 (R u71 Z1999 71) 101),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z362 71),Z4103,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1213,Z2224,(R u121 Z2942 121)⟩,⟨(R (R Z651 u69 69) u93 93),Z1589,Z2370,Z3424⟩,⟨(R (R Z833 u25 25) u145 145),(R Z1842 u164 164),(R u121 Z2529 121),Z3810⟩⟩,⟨⟨⟨Z160,Z3990,Z160,Z160⟩,(R (R Z1075 u69 69) u93 93),(R u120 Z2057 120),Z2786⟩,⟨⟨(R u65 Z424 65),Z4122,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1316,(R u60 Z2240 60),Z3211⟩,⟨(R Z728 u143 143),Z1651,Z2406,Z3496⟩,⟨Z892,Z1861,(R Z2591 u122 122),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z287,Z4012,Z287,Z287⟩,(R Z1128 u94 94),Z2117,(R u120 Z2839 120)⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R (R Z1442 u91 91) u124 124),(R Z2273 u124 124),Z3263⟩,⟨Z775,Z1728,Z2439,Z3641⟩,⟨Z913,(R u101 Z1892 101),Z2644,Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3950,Z35,Z35⟩,Z976,(R u101 Z1938 101),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z328 71),Z4073,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,(R (R Z2193 u59 59) u171 171),(R u120 Z2909 120)⟩,⟨(R Z593 u74 74),(R u27 Z1559 27),(R u62 Z2332 62),Z3359⟩,⟨Z802,(R Z1788 u33 33),Z2488,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3972 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z2024,(R u101 Z2746 101)⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2228,(R u121 Z3036 121)⟩,⟨(R (R Z701 u74 74) u94 94),Z1608,(R Z2380 u126 126),Z3441⟩,⟨(R u65 Z849 65),Z1846,Z2548,Z3820⟩⟩,⟨⟨⟨Z164,Z3994,Z164,Z164⟩,Z1087,(R u57 Z2070 57),Z2798⟩,⟨⟨Z444,Z4132,Z444,Z444⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2250,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u71 Z740 71),(R Z1656 u94 94),Z2412,Z3521⟩,⟨Z899,Z1868,Z2604,Z3902⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4022 u26 26),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),Z2135,Z2850⟩,⟨(R Z540 u91 91),(R u29 Z1450 29),(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨(R Z779 u14 14),Z1749,(R (R Z2459 u64 64) u176 176),Z3649⟩,⟨(R u27 Z919 27),(R u101 Z1899 101),(R u60 Z2649 60),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3930,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u27 Z932 27),(R u37 Z1907 37),Z2657⟩,⟨⟨(R u7 Z306 7),(R Z4027 u26 26),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2145,(R u120 Z2890 120)⟩,⟨Z548,(R (R (R u29 (R Z1473 u25 25) 29) u61 61) u157 157),(R u37 Z2294 37),Z3320⟩,⟨Z788,Z1754,Z2468,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3955,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z992 u28 28) u148 148),Z1958,Z2700⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,Z1194,Z2217,(R u121 Z2935 121)⟩,⟨(R Z598 u74 74),(R u29 (R u27 Z1565 27) 29),(R u62 Z2346 62),Z3385⟩,⟨Z809,Z1817,(R u57 Z2503 57),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u29 Z1041 29),Z2048,(R u62 Z2762 62)⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,Z1225,(R u60 Z2233 60),(R (R Z3155 u93 93) u126 126)⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2386,Z3469⟩,⟨Z868,Z1851,(R (R Z2565 u58 58) u178 178),Z3825⟩⟩,⟨⟨⟨Z185,Z4005,Z185,Z185⟩,(R Z1098 u150 150),(R Z2086 u33 33),(R Z2829 u56 56)⟩,⟨⟨(R u27 Z496 27),Z4140,(R u27 Z496 27),(R u27 Z496 27)⟩,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2258,Z3256⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1703 65) 101),Z2424,Z3546⟩,⟨Z905,(R u37 Z1876 37),(R (R Z2616 u59 59) u179 179),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3940,(R u65 Z23 65),(R u65 Z23 65)⟩,Z947,(R u37 Z1913 37),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z315 7),Z4066,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),(R (R Z2167 u74 74) u122 122),(R u120 Z2896 120)⟩,⟨(R (R Z570 u28 28) u140 140),(R u62 Z1515 62),(R u101 Z2311 101),Z3324⟩,⟨Z795,Z1759,Z2480,Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3962 u14 14) u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,(R u37 (R u7 Z1974 7) 37),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z342 7),Z4092,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1206 u56 56),Z2221,(R u121 Z2939 121)⟩,⟨Z626,(R u27 Z1571 27),Z2362,Z3415⟩,⟨(R u1 Z823 1),Z1831,(R u121 Z2519 121),Z3767⟩⟩,⟨⟨⟨Z157,Z3987,Z157,Z157⟩,Z1056,(R u120 Z2054 120),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z398 1),Z4119,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1229,(R u60 Z2237 60),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u7 Z722 7),Z1639,Z2394,Z3488⟩,⟨Z883,Z1857,Z2586,Z3895⟩⟩,⟨⟨⟨Z189,Z4009,Z189,Z189⟩,(R Z1124 u94 94),(R u121 Z2102 121),(R u120 Z2834 120)⟩,⟨⟨(R u27 Z509 27),Z4147,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1432,Z2267,Z3260⟩,⟨Z764,Z1724,Z2434,Z3632⟩,⟨Z909,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2641,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3947,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1934 101),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z320 71),Z4070,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2181,(R u120 Z2906 120)⟩,⟨Z582,(R u29 Z1556 29),Z2325,Z3351⟩,⟨Z799,Z1765,Z2485,Z3701⟩⟩,⟨⟨⟨Z88,(R Z3969 u14 14),Z88,Z88⟩,Z1019,(R u101 (R u71 Z2000 71) 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z363 71),Z4104,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u120 Z1215 120),Z2225,(R u121 Z2943 121)⟩,⟨Z687,(R (R Z1600 u91 91) u93 93),Z2373,Z3425⟩,⟨(R u65 Z840 65),(R Z1843 u164 164),(R u121 Z2532 121),Z3811⟩⟩,⟨⟨⟨Z161,Z3991,Z161,Z161⟩,Z1076,Z2059,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z430 65),Z4123,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1336 u94 94) u122 122),Z2241,Z3231⟩,⟨(R u71 Z733 71),(R Z1653 u94 94),Z2408,Z3500⟩,⟨Z894,Z1865,(R Z2592 u122 122),Z3899⟩⟩,⟨⟨⟨Z290,Z4016,Z290,Z290⟩,Z1129,Z2122,(R u120 Z2841 120)⟩,⟨⟨Z523,Z4157,Z523,Z523⟩,(R (R Z1444 u91 91) u124 124),(R Z2274 u124 124),(R u120 Z3298 120)⟩,⟨Z776,Z1732,Z2444,Z3644⟩,⟨Z914,(R u101 Z1895 101),Z2645,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z977,(R u101 Z1939 101),(R u120 Z2686 120)⟩,⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1183,(R (R Z2194 u59 59) u171 171),(R u120 Z2910 120)⟩,⟨(R Z594 u74 74),(R u27 Z1560 27),(R u62 Z2335 62),Z3372⟩,⟨Z803,(R Z1791 u33 33),(R u57 Z2490 57),Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,Z2026,Z2748⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1221 120),(R u60 Z2229 60),(R u121 Z3037 121)⟩,⟨(R (R Z703 u74 74) u94 94),Z1609,(R Z2381 u126 126),Z3443⟩,⟨(R u65 Z851 65),Z1847,Z2551,Z3821⟩⟩,⟨⟨⟨Z181,Z3998,Z181,Z181⟩,Z1089,(R u57 Z2074 57),(R Z2804 u126 126)⟩,⟨⟨Z455,Z4133,Z455,Z455⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2251,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R u71 Z742 71),Z1657,Z2414,Z3522⟩,⟨Z901,Z1869,Z2606,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4023 u26 26),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),(R (R Z2138 u58 58) u170 170),Z2858⟩,⟨(R Z544 u91 91),(R (R (R u29 (R Z1469 u25 25) 29) u61 61) u157 157),(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨(R Z780 u14 14),Z1750,(R (R Z2460 u64 64) u176 176),Z3651⟩,⟨Z921,(R u101 Z1901 101),Z2650,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
