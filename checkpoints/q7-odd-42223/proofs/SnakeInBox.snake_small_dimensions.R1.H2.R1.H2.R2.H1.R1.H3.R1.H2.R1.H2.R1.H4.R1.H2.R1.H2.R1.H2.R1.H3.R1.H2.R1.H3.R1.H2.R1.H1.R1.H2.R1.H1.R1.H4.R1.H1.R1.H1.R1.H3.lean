import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2447921 : Store4 := (node (node (node (node (node (lf 286725) (lf 1062946280693907620) (lf 15638241445) (lf 286725)) (node (lf 10134659219) (lf 64874877337622) (lf 16040943847) (lf 10134659219)) (node (lf 120956615032972) (lf 127008023060679) (lf 3162371) (lf 120956615032972)) (node (lf 55528894341157) (lf 123709622509721) (lf 102264782405656) (lf 55528894341157))) (node (node (lf 11074183301) (lf 1450033) (lf 7047274569) (lf 11074183301)) (node (lf 30238247673875) (lf 67074169126938) (lf 974947) (lf 30238247673875)) (node (lf 14966579351) (lf 8560262142083443769480) (lf 3211543) (lf 14966579351)) (node (lf 1368103) (lf 14967070875) (lf 100067638165556) (lf 1368103))) (node (node (lf 110512261243017) (lf 106114751766697) (lf 15638012073) (lf 110512261243017)) (node (lf 1253401) (lf 12550856863) (lf 8523800663) (lf 1253401)) (node (lf 123705863954585) (lf 1712209) (lf 3350935) (lf 123705863954585)) (node (lf 1035927981531652258) (lf 140202833862875) (lf 117660629778496) (lf 1035927981531652258))) (node (node (lf 3288604689) (lf 3691405331) (lf 7315693645) (lf 3288604689)) (node (lf 7969822190145161576584) (lf 17248559265) (lf 8188166236) (lf 7969822190145161576584)) (node (lf 11476967587) (lf 4353854988144777674774) (lf 3277149) (lf 11476967587)) (node (lf 32438747504683) (lf 9445746397716005191888) (lf 32438747504683) (lf 32438747504683)))) (node (node (node (lf 1335443) (lf 3288719399) (lf 4353927054535982596166) (lf 1335443)) (node (lf 29138736029715) (lf 101717107974313) (lf 17114718383) (lf 29138736029715)) (node (lf 6375612447) (lf 1646665) (lf 3285391) (lf 6375612447)) (node (lf 99517145063587) (lf 119311374549144) (lf 98967321215016) (lf 99517145063587))) (node (node (lf 40134925950981) (lf 35737416605737) (lf 7047258153) (lf 40134925950981)) (node (lf 47832447049751) (lf 12550758555) (lf 1007667) (lf 47832447049751)) (node (lf 53328528793625) (lf 1794253) (lf 3178785) (lf 53328528793625)) (node (lf 56628540137507) (lf 6510321741) (lf 117659824472116) (lf 56628540137507))) (node (node (lf 11611021453) (lf 12953460909) (lf 7315742763) (lf 11611021453)) (node (lf 396334361072549908) (lf 17114259631) (lf 7986667575) (lf 396334361072549908)) (node (lf 15100813465) (lf 15101206733) (lf 3227975) (lf 15100813465)) (node (lf 3837138962656239321096) (lf 140202699579551) (lf 1753174) (lf 3837138962656239321096))) (node (node (lf 10805715081) (lf 3557179428) (lf 15906726117) (lf 10805715081)) (node (lf 10671579283) (lf 55530236715013) (lf 69827176611950) (lf 10671579283)) (node (lf 24741763391523) (lf 118761685827734) (lf 3342687) (lf 24741763391523)) (node (lf 96218878664867) (lf 9445746396616225063072) (lf 96218878664867) (lf 96218878664867)))) (node (node (node (lf 2483101701) (lf 1450159) (lf 130857454854310) (lf 2483101701)) (node (lf 10268876947) (lf 101717107875993) (lf 15906513073) (lf 10268876947)) (node (lf 423355959239458838) (lf 3837283095438648967176) (lf 3178761) (lf 423355959239458838)) (node (lf 95119098552453) (lf 6241869907) (lf 109962437656616) (lf 95119098552453))) (node (node (lf 9740061028098951421956) (lf 11215841098488869093392) (lf 128108608659657) (lf 9740061028098951421956)) (node (lf 100615582834835) (lf 12953542815) (lf 549504032302579762) (lf 100615582834835)) (node (lf 53330676293657) (lf 7315497029) (lf 3326247) (lf 53330676293657)) (node (lf 100616656707747) (lf 123160135155916) (lf 1490998) (lf 100616656707747))) (node (node (lf 1302673) (lf 11879653521) (lf 16040960235) (lf 1302673)) (node (lf 119307817394327) (lf 1144019870683611294) (lf 1007675) (lf 119307817394327)) (node (lf 106113677861009) (lf 15101206673) (lf 3195211) (lf 106113677861009)) (node (lf 128104447402149) (lf 1144036915530088606) (lf 2080894) (lf 128104447402149))) (node (node (lf 7674638256168252833928) (lf 12416622757) (lf 15906676909) (lf 7674638256168252833928)) (node (lf 981886983952621714) (lf 125358017413317) (lf 17249067247) (lf 981886983952621714)) (node (lf 55528894275619) (lf 53332287348761) (lf 3309935) (lf 55528894275619)) (node (lf 1053937981860438178) (lf 7181492323) (lf 1053937981860438178) (lf 1053937981860438178)))) (node (node (node (lf 9463472261) (lf 16040452267) (lf 1908841) (lf 9463472261)) (node (lf 12147957909) (lf 106115288604825) (lf 1153052362329948336) (lf 12147957909)) (node (lf 10671579287) (lf 110514274869385) (lf 3293455) (lf 10671579287)) (node (lf 99517413499013) (lf 8255168603) (lf 126455112319016) (lf 99517413499013))) (node (node (lf 110512261111941) (lf 11879702701) (lf 128108608430249) (lf 110512261111941)) (node (lf 100615985488019) (lf 17114341559) (lf 974951) (lf 100615985488019)) (node (lf 10805829785) (lf 15906480325) (lf 3178801) (lf 10805829785)) (node (lf 127005875298467) (lf 69825498701855) (lf 109963645616186) (lf 127005875298467))) (node (node (lf 1187857) (lf 3557187619) (lf 1941613) (lf 1187857)) (node (lf 6789122479188201341064) (lf 4362469408) (lf 8255283293) (lf 6789122479188201341064)) (node (lf 2617548835) (lf 1761367) (lf 3342667) (lf 2617548835)) (node (lf 8560118005452542083208) (lf 436900847076180000) (lf 126458870415456) (lf 8560118005452542083208))) (node (node (lf 5570207763) (lf 30239925518358) (lf 69826438324327) (lf 5570207763)) (node (lf 14832279693) (lf 56630687899719) (lf 17249067201) (lf 14832279693)) (node (lf 29139809902597) (lf 6510288969) (lf 3219847) (lf 29139809902597)) (node (lf 59926403964965) (lf 486445941139456068) (lf 59926403964965) (lf 59926403964965))))) (node (node (node (node (lf 141839281831940) (lf 1062946280693907596) (lf 1062977070777794724) (lf 141839281831940)) (node (lf 10403111059) (lf 12282290327) (lf 17114718443) (lf 10403111059)) (node (lf 120957017686156) (lf 14362935495) (lf 3195139) (lf 120957017686156)) (node (lf 55528894275589) (lf 119311441666201) (lf 105563317338136) (lf 55528894275589))) (node (node (lf 7231862348606289805445) (lf 26941189365801) (lf 7047274537) (lf 7231862348606289805445)) (node (lf 30238650343447) (lf 67074169061402) (lf 974899) (lf 30238650343447)) (node (lf 1826975) (lf 8560262142083443753096) (lf 3195163) (lf 1826975)) (node (lf 30239321546787) (lf 122060556427418) (lf 102266661453876) (lf 30239321546787))) (node (node (lf 900803498022609028) (lf 97318390276241) (lf 1049465172316979368) (lf 900803498022609028)) (node (lf 18143619768341) (lf 17114292407) (lf 8523800631) (lf 18143619768341)) (node (lf 123708011454623) (lf 53331750395977) (lf 3178821) (lf 123708011454623)) (node (lf 1384489) (lf 140202833862871) (lf 123158187999296) (lf 1384489))) (node (node (lf 5436219409) (lf 3959840803) (lf 7315693613) (lf 5436219409)) (node (lf 7969822190145161560200) (lf 1153027619828400288) (lf 884828) (lf 7969822190145161560200)) (node (lf 11476983971) (lf 122060287959238) (lf 3211615) (lf 11476983971)) (node (lf 32438613270563) (lf 9445746397716005191840) (lf 32438613270563) (lf 32438613270563)))) (node (node (node (lf 10872832132) (lf 7449485359) (lf 4353927054535982596134) (lf 10872832132)) (node (lf 29138736029701) (lf 101717107974297) (lf 140203773485287) (lf 29138736029701)) (node (lf 2080595991) (lf 44535120453701) (lf 3293443) (lf 2080595991)) (node (lf 125905424130211) (lf 123159866572952) (lf 100066832859176) (lf 125905424130211))) (node (node (lf 22541666230281) (lf 26941055115281) (lf 57731139051561) (lf 22541666230281)) (node (lf 10256632915856673923090) (lf 12550750362) (lf 811091) (lf 10256632915856673923090)) (node (lf 53330676293663) (lf 1925339) (lf 3178789) (lf 53330676293663)) (node (lf 56628540203047) (lf 1567305453124927564) (lf 139650057355316) (lf 56628540203047))) (node (node (lf 11610988677) (lf 11879686289) (lf 7449960547) (lf 11610988677)) (node (lf 396334361072549896) (lf 17114259615) (lf 1040507) (lf 396334361072549896)) (node (lf 12953329809) (lf 14027432081) (lf 3293511) (lf 12953329809)) (node (lf 468396903785332744) (lf 1008928926708973726) (lf 1835104) (lf 468396903785332744))) (node (node (lf 11879456905) (lf 3557179412) (lf 15906726061) (lf 11879456905)) (node (lf 12550660251) (lf 1459208065542299652) (lf 69827176611934) (lf 12550660251)) (node (lf 29139809902627) (lf 122060220711062) (lf 3178861) (lf 29139809902627)) (node (lf 102815948431523) (lf 6913040483) (lf 102815948431523) (lf 102815948431523)))) (node (node (node (lf 2483200005) (lf 16040468655) (lf 1071984270166769830) (lf 2483200005)) (node (lf 99516071190675) (lf 106115288703145) (lf 1153052362330144976) (lf 99516071190675)) (node (lf 10805829787) (lf 3837319124235667931144) (lf 3162383) (lf 10805829787)) (node (lf 125905692598437) (lf 8255152219) (lf 1376296) (lf 125905692598437))) (node (node (lf 84122371432581) (lf 11215908654132681342992) (lf 128108608659625) (lf 84122371432581)) (node (lf 100615985504407) (lf 17114341563) (lf 1876149) (lf 100615985504407)) (node (lf 53330676293649) (lf 7315628109) (lf 3162411) (lf 53330676293649)) (node (lf 127004935774371) (lf 1826911) (lf 117659958689846) (lf 127004935774371))) (node (node (lf 1433745) (lf 12953460881) (lf 15906726059) (lf 1433745)) (node (lf 119307280507017) (lf 1581121) (lf 8523833451) (lf 119307280507017)) (node (lf 123705863905425) (lf 1008921229187940496) (lf 3244363) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 1843297) (lf 123159664394326) (lf 6789194545579406164104))) (node (node (lf 1543675923) (lf 101167217803412) (lf 15906480301) (lf 1543675923)) (node (lf 10805797005) (lf 112163609419908) (lf 17114718431) (lf 10805797005)) (node (lf 29140078370853) (lf 5973401673) (lf 3342703) (lf 29140078370853)) (node (lf 1053944579064422562) (lf 6913024035) (lf 1053944579064422562) (lf 1053944579064422562)))) (node (node (node (lf 11074084997) (lf 1433767) (lf 7047274597) (lf 11074084997)) (node (lf 99516071190661) (lf 833265998702641304) (lf 1153052362061512880) (lf 99516071190661)) (node (lf 1302683) (lf 128107668906183) (lf 3326223) (lf 1302683)) (node (lf 8412490009117514285188) (lf 6376087579) (lf 1409068) (lf 8412490009117514285188))) (node (node (lf 92919001391241) (lf 106114751783081) (lf 15638241481) (lf 92919001391241)) (node (lf 118209782145171) (lf 17114341551) (lf 974935) (lf 118209782145171)) (node (lf 12953329823) (lf 13758931085) (lf 3211569) (lf 12953329823)) (node (lf 127005875364007) (lf 69825364418591) (lf 1523770) (lf 127005875364007))) (node (node (lf 2214731785) (lf 3557187603) (lf 7315742821) (lf 2214731785)) (node (lf 7969714099905612644488) (lf 12953526449) (lf 8188166236) (lf 7969714099905612644488)) (node (lf 2885984291) (lf 4353854988144777773126) (lf 3227987) (lf 2885984291)) (node (lf 8560118009301034123400) (lf 436900846807679008) (lf 139653010145376) (lf 8560118009301034123400))) (node (node (lf 1812127763) (lf 64874877435942) (lf 69826438291503) (lf 1812127763)) (node (lf 87971266199692) (lf 179226167279687) (lf 141304358772929) (lf 87971266199692)) (node (lf 55528894308389) (lf 6510288921) (lf 92369177608216) (lf 55528894308389)) (node (lf 59926672416805) (lf 486445941139456036) (lf 59926672416805) (lf 59926672416805))))) (node (node (node (node (lf 1204357) (lf 1062946280693858444) (lf 1892455) (lf 1204357)) (node (lf 84672462880915) (lf 101167352037526) (lf 17114718439) (lf 84672462880915)) (node (lf 2214846491) (lf 15436677319) (lf 3227907) (lf 2214846491)) (node (lf 88255274378863047984037892) (lf 123709622395033) (lf 1245208) (lf 88255274378863047984037892))) (node (node (lf 1122313) (lf 35737416622125) (lf 57731273269289) (lf 1122313)) (node (lf 47832447000599) (lf 549471593488007194) (lf 1007715) (lf 47832447000599)) (node (lf 1318945) (lf 876635) (lf 3244315) (lf 1318945)) (node (lf 30239724216359) (lf 1810525) (lf 109963242962996) (lf 30239724216359))) (node (node (lf 900812294115631236) (lf 11879686313) (lf 7449976939) (lf 900812294115631236)) (node (lf 18143619768329) (lf 17114292399) (lf 7986798679) (lf 18143619768329)) (node (lf 10805780625) (lf 53331750395921) (lf 3227973) (lf 10805780625)) (node (lf 26940786647049) (lf 140202833862815) (lf 139650862661696) (lf 26940786647049))) (node (node (lf 10805715085) (lf 3959840787) (lf 7315497005) (lf 10805715085)) (node (lf 1269787) (lf 1613893) (lf 2089087) (lf 1269787)) (node (lf 93469629776035) (lf 999917878962077846) (lf 3244383) (lf 93469629776035)) (node (lf 58827831877675) (lf 9445746397716005126304) (lf 58827831877675) (lf 58827831877675)))) (node (node (node (lf 1089541) (lf 7449468971) (lf 4353900032388126785574) (lf 1089541)) (node (lf 1243006692703223812) (lf 106115288719529) (lf 16040730801) (lf 1243006692703223812)) (node (lf 6375596059) (lf 40136939708425) (lf 3326211) (lf 6375596059)) (node (lf 99517413499043) (lf 1794139) (lf 102265856147496) (lf 99517413499043))) (node (node (lf 40134926016521) (lf 35737416605713) (lf 7047028777) (lf 40134926016521)) (node (lf 10256777031044749778962) (lf 12953542839) (lf 811059) (lf 10256777031044749778962)) (node (lf 35736342700049) (lf 15705260236) (lf 3227943) (lf 35736342700049)) (node (lf 10846928735012546469922) (lf 15101305051) (lf 102266795671606) (lf 10846928735012546469922))) (node (node (lf 13758734477) (lf 106114751733905) (lf 8255299691) (lf 13758734477)) (node (lf 396334361072533512) (lf 864793395251757214) (lf 1007723) (lf 396334361072533512)) (node (lf 15100813457) (lf 15101206729) (lf 3342663) (lf 15100813457)) (node (lf 468400752277372936) (lf 1144037465621479582) (lf 1867876) (lf 468400752277372936))) (node (node (lf 14027071633) (lf 29140413874196) (lf 130307900350637) (lf 14027071633)) (node (lf 12550627475) (lf 125907840344261) (lf 69827176546398) (lf 12550627475)) (node (lf 55528088969251) (lf 1777753) (lf 3211631) (lf 55528088969251)) (node (lf 129204227498147) (lf 7181475939) (lf 129204227498147) (lf 129204227498147)))) (node (node (node (lf 4630683653) (lf 11745452199) (lf 127558852591782) (lf 4630683653)) (node (lf 12147925139) (lf 106115288703129) (lf 1153052362330144944) (lf 12147925139)) (node (lf 10805829783) (lf 3837319128084159971336) (lf 3211535) (lf 10805829783)) (node (lf 99517145063557) (lf 6241869851) (lf 117659019165736) (lf 99517145063557))) (node (node (lf 92918464454789) (lf 97318524526761) (lf 15638257865) (lf 92918464454789)) (node (lf 118208171548823) (lf 12953510063) (lf 1867956) (lf 118208171548823)) (node (lf 10625612834976808763408) (lf 14832771277) (lf 3195179) (lf 10625612834976808763408)) (node (lf 100617059377319) (lf 69825498701915) (lf 123157516910646) (lf 100617059377319))) (node (node (lf 1433759) (lf 3691421747) (lf 16040943787) (lf 1433759)) (node (lf 119309428007061) (lf 532528) (lf 8523833435) (lf 119309428007061)) (node (lf 123708011454617) (lf 5839151123) (lf 3260747) (lf 123708011454617)) (node (lf 8560118009301034123428) (lf 53332690051105) (lf 125358687682646) (lf 8560118009301034123428))) (node (node (lf 1812111379) (lf 1499191) (lf 1067481769849749676) (lf 1812111379)) (node (lf 14832328845) (lf 125358017388676) (lf 140754603065566) (lf 14832328845)) (node (lf 24741763391493) (lf 48934106505241) (lf 3252619) (lf 24741763391493)) (node (lf 1417261) (lf 1876069) (lf 1417261) (lf 1417261)))) (node (node (node (lf 10000375941) (lf 16040452263) (lf 57731273498697) (lf 10000375941)) (node (lf 12147925125) (lf 864792845495894168) (lf 1153051262549885104) (lf 12147925125)) (node (lf 14966579355) (lf 8560226109437932765320) (lf 3178773) (lf 14966579355)) (node (lf 8412526037914533249156) (lf 14967087323) (lf 117659287601196) (lf 8412526037914533249156))) (node (node (lf 110511187435657) (lf 11879702697) (lf 15638241449) (lf 110511187435657)) (node (lf 819742003801809042) (lf 17114341535) (lf 974903) (lf 819742003801809042)) (node (lf 15100813471) (lf 15906611405) (lf 3244337) (lf 15100813471)) (node (lf 819750800968704162) (lf 12913153249393756520478) (lf 139650460008506) (lf 819750800968704162))) (node (node (lf 3288473609) (lf 3959873587) (lf 59930565189677) (lf 3288473609)) (node (lf 7969822190145161576596) (lf 12953526433) (lf 999532) (lf 7969822190145161576596)) (node (lf 3422871587) (lf 4353854988144777773078) (lf 3277139) (lf 3422871587)) (node (lf 8560118009301034107016) (lf 436899747296051232) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 3422740499) (lf 64874877435926) (lf 1648378493627318318) (lf 3422740499)) (node (lf 120957017735316) (lf 179227241021511) (lf 17248821441) (lf 120957017735316)) (node (lf 55528088969221) (lf 5973286937) (lf 98966247473176) (lf 55528088969221)) (node (lf 130303739076749) (lf 468429893160960036) (lf 130303739076749) (lf 130303739076749))))) (node (node (node (node (lf 1335429) (lf 3288719403) (lf 61029808136231) (lf 1335429)) (node (lf 1220629) (lf 106115288719541) (lf 16040911023) (lf 1220629)) (node (lf 2214846487) (lf 15436792007) (lf 3252619) (lf 2214846487)) (node (lf 95119098552483) (lf 123159866687688) (lf 117657945423896) (lf 95119098552483))) (node (node (lf 22541666164741) (lf 35737416622121) (lf 7047258185) (lf 22541666164741)) (node (lf 47832446984211) (lf 549471593488007194) (lf 1007699) (lf 47832446984211)) (node (lf 35736342749209) (lf 181426532859980) (lf 3326235) (lf 35736342749209)) (node (lf 56628540153895) (lf 6510321755) (lf 1474612) (lf 56628540153895))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 7315742819) (lf 95117487743109)) (node (lf 18143619751945) (lf 17114292383) (lf 7986798647) (lf 18143619751945)) (node (lf 12953329817) (lf 53331750363153) (lf 3211591) (lf 12953329817)) (node (lf 468400752277372964) (lf 140202699612375) (lf 1638472) (lf 468400752277372964))) (node (node (lf 14026940557) (lf 1482805) (lf 13429720636300764741676) (lf 14026940557)) (node (lf 1270064574955216914) (lf 55530505183301) (lf 572024230805094494) (lf 1270064574955216914)) (node (lf 1351717) (lf 122060287959190) (lf 3318163) (lf 1351717)) (node (lf 10994736874783114616866) (lf 9445746397715736690848) (lf 10994736874783114616866) (lf 10994736874783114616866)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 130857454854342) (lf 1409359877)) (node (lf 1243022085866012676) (lf 106115288719513) (lf 17248919785) (lf 1243022085866012676)) (node (lf 6375596055) (lf 3837319128084159971396) (lf 3350935) (lf 6375596055)) (node (lf 99517413531813) (lf 6376104027) (lf 105564391079976) (lf 99517413531813))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 15638257893) (lf 40134926082057)) (node (lf 87421443301523) (lf 12953542831) (lf 679987) (lf 87421443301523)) (node (lf 53328528744465) (lf 6241755205) (lf 3309863) (lf 53328528744465)) (node (lf 10847144907794660253730) (lf 15101305037) (lf 109963377180726) (lf 10847144907794660253730))) (node (node (lf 148437157003280) (lf 12953460905) (lf 7449960491) (lf 148437157003280)) (node (lf 88520954929301) (lf 1144019870952046750) (lf 1007707) (lf 88520954929301)) (node (lf 15101075617) (lf 14027399313) (lf 3162443) (lf 15101075617)) (node (lf 468400752277356552) (lf 1144037465621446814) (lf 1884262) (lf 468400752277356552))) (node (node (lf 14027202705) (lf 3557064724) (lf 15906676941) (lf 14027202705)) (node (lf 14698373275) (lf 125907571875973) (lf 69826908110942) (lf 14698373275)) (node (lf 29140078338083) (lf 6510288983) (lf 3244399) (lf 29140078338083)) (node (lf 129205167038635) (lf 6778806307) (lf 129205167038635) (lf 129205167038635)))) (node (node (node (lf 4630814725) (lf 1433771) (lf 130857387475110) (lf 4630814725)) (node (lf 10268876933) (lf 101716973658265) (lf 1071986469257216176) (lf 10268876933)) (node (lf 1319071) (lf 3837319128084159954952) (lf 3244303) (lf 1319071)) (node (lf 125905424130181) (lf 6376087635) (lf 123156577386536) (lf 125905424130181))) (node (node (lf 92919001325701) (lf 106114751783085) (lf 15638257833) (lf 92919001325701)) (node (lf 118209782161559) (lf 12953510047) (lf 1040503) (lf 118209782161559)) (node (lf 10625756950164884619280) (lf 15906513101) (lf 3309867) (lf 10625756950164884619280)) (node (lf 127005875314855) (lf 69825498701911) (lf 139650191573046) (lf 127005875314855))) (node (node (lf 11678236816) (lf 3959857203) (lf 130857723322538) (lf 11678236816)) (node (lf 119309428072601) (lf 532512) (lf 8523833403) (lf 119309428072601)) (node (lf 123708011454609) (lf 1522266157846519826) (lf 3293515) (lf 123708011454609)) (node (lf 8560081976655523119240) (lf 436900847076180048) (lf 126458199326806) (lf 8560081976655523119240))) (node (node (lf 3422724115) (lf 30239992635415) (lf 1957999) (lf 3422724115)) (node (lf 10805747853) (lf 1630279) (lf 17249067233) (lf 10805747853)) (node (lf 55528357437477) (lf 5973401625) (lf 3187075) (lf 55528357437477)) (node (lf 59926672416811) (lf 59930162520101) (lf 59926672416811) (lf 59926672416811)))) (node (node (node (lf 13221601413) (lf 1958063) (lf 57731273498665) (lf 13221601413)) (node (lf 1237015) (lf 67074169126954) (lf 1007735) (lf 1237015)) (node (lf 1302679) (lf 8560262138234951729288) (lf 3326229) (lf 1302679)) (node (lf 8412526040113556504708) (lf 14832853147) (lf 125355869110316) (lf 8412526040113556504708))) (node (node (lf 110512261177481) (lf 12953460911) (lf 128108474212521) (lf 110512261177481)) (node (lf 963870386419851410) (lf 12550856879) (lf 8523800679) (lf 963870386419851410)) (node (lf 106113677910169) (lf 14832738445) (lf 3309873) (lf 106113677910169)) (node (lf 1035923583082487970) (lf 12913288357382577635358) (lf 1572928) (lf 1035923583082487970))) (node (node (lf 5435957257) (lf 3691405347) (lf 7315742765) (lf 5435957257)) (node (lf 7969822186296669536392) (lf 17248559289) (lf 999516) (lf 7969822186296669536392)) (node (lf 11208532131) (lf 4353827965996922093590) (lf 3342675) (lf 11208532131)) (node (lf 1400875) (lf 123710025179297) (lf 1400875) (lf 1400875))) (node (node (lf 5570224147) (lf 531454995955236886) (lf 1648386740300103726) (lf 5570224147)) (node (lf 120957017735308) (lf 179227241136199) (lf 141304291655872) (lf 120957017735308)) (node (lf 29140078338053) (lf 123709622509769) (lf 100065759117336) (lf 29140078338053)) (node (lf 792728653582860428) (lf 486445941139210276) (lf 792728653582860428) (lf 792728653582860428))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17761ae84af04f9 0x69c20584ad04f5 0x10dc0db81da8bbf 0x6240ca800a8bc3) (w 0x53409e8056832b 0x179615482028bc7 0x8c428985770a71 0x134426e4539809e)) (q (w 0x17a614c82e28bcf 0x1436001850f0a19 0x154a2f5c22105a9 0xc19385050aea) (w 0x17be12a826a8bdb 0x14122f8c25704d1 0x141e00185058a0e 0x13c28185790a29))) (q (q (w 0x240cd45f38006 0x5dc1fd419b800a 0x8122fbc3eb0beb 0xd441f245f98092) (w 0x17f609882d68bf7 0x814101816103e5 0x180612b826a8bff 0x177a301c17b04d1)) (q (w 0x59c13445df898e 0x181e0d3827a8c0b 0x1c2304c18104d1 0x5cc134460b8092) (w 0x13c287851a8c1b 0x138a28dc54d0a1f 0x1272307c459074a 0x11c4125820500ce)))) (q (q (q (w 0x184e1d984e68c23 0x20e08c80830179 0xa8208cc4330821 0x15e42a8461581ca) (w 0x185e02783270a2a 0x163e14a82970b1d 0x14d230cc34d07d1 0x10fc0eb45358af2)) (q (w 0x15e4291461b8326 0x8ec02b45238a42 0x187608b80568477 0x9b230fc2b100ad) (w 0x106c1fe462184aa 0x6c4142462387d6 0x189e26884de8c4b 0x132c314c46309b9))) (q (q (w 0x18b618083688c57 0x15a317c18b03b1 0x57c0ee4631842e 0xaf402b463383b6) (w 0xe141f446358576 0x118c2714637869a 0x8d611a80568c73 0xaac318c1170c61)) (q (w 0x18f61db84ea8c77 0x36a30fc2af0c3d 0x7ac15540db8292 0xb1416380568c7f) (w 0x190e2a883268c83 0xdaa322c0ed0109 0x86c0ed46478602 0xafc16080568c93))))) (q (q (q (q (w 0x193625484de8c97 0x9f206dc38501b5 0x84c0ed464f8986 0x8f424d4213843a) (w 0x12432546518912 0x128c25484ea8ca7 0x195e26b829e8cab 0x13b6277849f09d9)) (q (w 0xf3608e83a10799 0x13be222844b07f1 0xc0a32cc4cb09b9 0xfea32dc3070872) (w 0x2dc316465d87d6 0x94c11f80568cbf 0x19860db8410847f 0xb5a11ec23d00ad))) (q (q (w 0xaf411f4663824a 0x14042bb851c8ccb 0x72a046c003011a 0x137228ec1a7084a) (w 0x181a333c3fb094a 0x10c420a4607898e 0x2dc14246698602 0x19b612b860c8cd7)) (q (w 0x138627084a507f5 0x19be10a816303e5 0x812338c1a504f5 0x14242aa4673809a) (w 0x15562b08509864e 0x12722b0c175039d 0x93c24e46758882 0x19e60b385f08cef)))) (q (q (q (w 0xc9a33dc0b706d1 0x12f42db45538aa6 0x19f612e86068b6f 0x17c208ec11d01e1) (w 0x8a416c467f82f6 0x145628a804e8d03 0x8de123823700ad 0x9f2341c2f90819)) (q (w 0x17ca342c0a50992 0x9a2343c0a30142 0xc04207468984aa 0xfc41f985ec8d17) (w 0xc7e020831e87e3 0x1876142821b0c39 0x9fa1a3c3470629 0x1564193468d84aa))) (q (q (w 0x1a3e14982728ab3 0x76a348c485081d 0x15d42a246938082 0x15dc28080028a8b) (w 0x1a5e0a281028d2b 0x1a5a329c64b0ca6 0x132c27546978092 0x94401f81da8d33)) (q (w 0x61c0f581fe8d37 0x27c1d983668d3b 0x1a8626584de8d3f 0xb8a351c4a304d5) (w 0x2dc1b346a5849a 0x15a354c3c30d4f 0x8ea355c2c90596 0x5cc344423b849a)))))) (q (q (q (q (q (w 0xadc15a80568d5b 0x184e23b86128d5f 0x13a2358c11f00ad 0x114419646b388ee) (w 0x114624d849d067a 0x100a35ac3a50d41 0x12f413e46b78326 0x1aee04f86b984aa)) (q (w 0x126a35ec2550c05 0x13aa35fc435090a 0x11cc24c46c18766 0x1b1602480fa8d87) (w 0x182a363c25504f5 0x12f42d9460b869e 0x95430345b38976 0x1b2e1db86988d93))) (q (q (w 0x182a2dbc4b70b6d 0x187a366c2490296 0x11dc24a46cf848e 0x11c435b46d189d2) (w 0x1b5623b84108da7 0x14a628985770a51 0x13a09ac04f026a 0x121424a45298a52)) (q (w 0x11c420146d789f2 0xcf419f82028db3 0x15442bc856c867f 0x14922a8c32708fa) (w 0x141607380030a0a 0x7ca305c03d0c15 0x8e402b445588aa 0x15ac23342398496)))) (q (q (q (w 0x153e193854f0aee 0x61428085770a55 0x132c26d45018006 0x1b7625683fa8db7) (w 0x3f231bc4f70c6d 0x7b410046158c2a 0x1b860d381ca8dbf 0xa01ac03503a5)) (q (w 0x5e428345038a06 0xc7a371c25b04b2 0xfac205431f8602 0x193e12e864e8dcb) (w 0x1ada32ec41b0cb9 0x110434d46b78866 0x17de20f85f68d37 0x13a001c50b0005))) (q (q (w 0x144c027450b8a2e 0x13e28c804e8a27 0xd5a193c557064d 0x157c1ab45178aba) (w 0xd5e2ad83568a33 0x144a299c5770a65 0x15e428145138aee 0x155e2bc86428a07)) (q (w 0x14b22a4c5750a91 0x15d41ab452d8aea 0x152e2b3854a86af 0x13a001c5670005) (w 0x159c193404f8ace 0x147e2a0851e864f 0x14c2293c5410a4d 0x11ac19645318a82))))) (q (q (q (q (w 0x6122adc2030a83 0x141c295855308c2 0x95413e41858d2a 0x15761f784b08a57) (w 0x156428485170a1a 0x141a284c3b5076e 0x1c228bc25904b6 0x115a2afc03d069e)) (q (w 0x143c2b445678916 0x4241c783bd00c2 0x1a6416b82d509be 0x1240ff43bd8996) (w 0x15d6245840e8ad3 0x73a2bbc4c304f5 0x146c17f457982ee 0x68c0b481ca8a37))) (q (q (w 0x1b9e0d186868c87 0x1b9a292c52501cd 0x193c13d86e7834a 0xb52374c4c304ba) (w 0x148c05646eb8452 0x79a056c07b01ce 0x113c291c0030a6e 0xd9617b83648ddb)) (q (w 0x332377c0270395 0x185a378c02b025e 0x1032379c3b50772 0x131c0d3841f07d6) (w 0x142c2a482fc8deb 0x1be6260863c8def 0x86c0df46fb89ae 0xb8c15b82368dfb)))) (q (q (q (w 0x1c061d9835c8dff 0x9ca381c2b7047d 0xee427547058332 0x1ec282470789ae) (w 0x42608484ea8e13 0x43e26b810f09d5 0xb52384c39b0e11 0x49c16b470b844e)) (q (w 0xfce1f9840c8e1b 0x732387c02f0395 0xcb2008c1c70022 0xfea339c18d0ce6) (w 0x12f42d0416d82da 0x1c4e09882d88e23 0x71a38ac34d07c9 0x135c11184e9041e))) (q (q (w 0x1c661a483e48e2f 0x172a38dc22b039d 0x18661bd85c70c32 0xa82132c2650a0d) (w 0x5f40e7471d84ba 0x17ec355471f804e 0x1b9c13e47218786 0x68c0e346e784f6)) (q (w 0x9c2b0472382d2 0xb8a2b0c7230a0e 0x1c8e14387038e06 0xc520b6c3ef02d9) (w 0x15541d543ef805e 0x15561be85c68757 0x1c9609480a30195 0x13a2393c0490d5d))))))) (q (q (q (q (q (q (w 0x4b416c4729896e 0x14fc119472b845e 0x1cb625985cc8a7f 0x1cbe26884dd08b6) (w 0x1744398c4b70d31 0xe3c2e584f70e67 0xccc3978559074e 0x1cac26e84df0a1e)) (q (w 0x13442df870b0e1a 0x16c436686ae8e5f 0x9401786e90b8e 0x83c10580cd0022) (w 0x143c27584e907aa 0x13a2066c7070de2 0x16c2366c4d1088a 0x3f439380e50e3a))) (q (q (w 0x33606680870206 0x5a40ba8265053d 0x23a072c71703c2 0x32c0e780730026) (w 0xac378812f0456 0x3342cd80e50a1e 0x1b342ac85530a3e 0x179c26f8333074e)) (q (w 0x17441bd84b70e0e 0x1cbc27e84f90b96 0x140a047c4d104ce 0x1c34134851502d6) (w 0x224045822f044e 0x95c098826b05b2 0x1ca42228658819b 0x3342e584f70ba2)))) (q (q (q (w 0xedc28c40cd89a2 0x5ac27384b10a1a 0x111422380890116 0x12dc32c860104d2) (w 0x13f427c85cb0ba2 0x134419280cd0b7e 0xe5415040cd84ae 0xccc283855301cb)) (q (w 0x1374044808b02d6 0x134430082690c4e 0x169c06681e184ae 0x974153408f811e) (w 0x23e0478584819b 0x16ea113c1b90821 0x120c27a408f811e 0x99e255840c84cb))) (q (q (w 0x111e12e80a304f9 0x1542255c25d0ce1 0x41415045198416 0x83c10581c6820b) (w 0x172439085b08a3f 0x12dc25d84bd0ba2 0xa8e0f382a28ce3 0x19c415182630ab9)) (q (w 0xe9c1c883950b96 0x134422d84630c2e 0xa8e02785370666 0x157604e80950015) (w 0x137426f82a30e59 0x1c34395870b09a2 0xdf430c42a38b7e 0x23c151461986da))))) (q (q (q (q (w 0x19c6224829e8547 0xe9c30b86cd89a2 0x111c25584df0666 0x1c8c2d884bd04ba) (w 0x1ba637885e709a2 0xccc36680e50755 0x16c426f825d09a2 0x179c37484d10e46)) (q (w 0x21c268861481cb 0x1c8c2d8825d01ca 0x14d42b6847c81cb 0xa8c30c80e48c2b) (w 0x41416b408f811e 0x23e047858481cb 0x95c0f086cd09b9 0x23c082c4d10b4e))) (q (q (w 0xecc34c408f8b0a 0xa8e024810283c3 0x17e21f6c3ed0be9 0x23c2dd45f9848e) (w 0x18661808690811f 0x184e25b86130925 0x23e04784290e59 0x1612366c66d0b35)) (q (w 0x23e2dd808f020a 0x1562082c44b0961 0xa8422480e70a4e 0x8740de40e7853e) (w 0x149e23185f48897 0x139a2fac24905c5 0x13aa260c4c1076e 0xd2c36146e98986)))) (q (q (q (w 0x984281434b8496 0xd0424b46c384be 0x1c7614582848e2f 0x2f21f6c45d07d9) (w 0x94411e445d822a 0x9460c1826c847b 0x1c86281854705f5 0xd72391c12b05ad)) (q (w 0x2941b88685095e 0x1c9e26a861686e3 0x1c9a394c2e90a2d 0x20405e472789a6) (w 0xda41b18121017b 0xda61d284de8243 0x7ca396c0730155 0x7ce10281ff08a6))) (q (q (w 0x7fe13786e304d5 0x9a2229c14b0d5d 0x22413546dd8dba 0x145428585030a2e) (w 0x1cbe04585168dc7 0xfe239ac26f04d2 0x4cc16c4737894a 0x185a39dc22f0e73)) (q (w 0xe9c2a9473d8266 0x1cfe26f84dd0666 0x1d061d384cf09bd 0x9fa3a1c6c304fd) (w 0xdd417c835f095e 0x17ca1bac4c7014a 0x13723a2c1a50346 0x12523a3c4cd08be)))))) (q (q (q (q (q (w 0x16c1ed4749848a 0x48c27a405b80be 0x13dc27a405f890a 0x1cdc26e474b8786) (w 0x1a4621786908e6f 0xbca2f4c1470bd1 0x81400fc01f0676 0xcee23881930d6e)) (q (w 0x19a6334844b0d15 0x7523a6c13b00ad 0x1a2a3a7c24f0526 0x52c3a647518902) (w 0x8c60c082308e9b 0x8c23a9c1710a0d 0x12b41fe423182f6 0xdcc17f43fd84d2))) (q (q (w 0x102a188c3170622 0x37a3aac20b0412 0xbaa08ac0e3022a 0x13722a1c6950a86) (w 0x118c13486958952 0x93435747578302 0x133422d84dc8eb3 0x96c044826c8eb7)) (q (w 0x11ac36f475d82f6 0x85c10d81648dbf 0x65c0c5800a842f 0x75403581d88ebf) (w 0x14004819c8ec3 0x1d8e0dc8284833b 0x1d96208831b082d 0xa7c0ad82070be5)))) (q (q (q (w 0xfc0ee47678266 0x1dae02081dc8ed3 0xc7417ac33905e9 0x65e0cb81dc8edb) (w 0x11ec274476f8072 0x6dc1424771897e 0xe4177831c8ee7 0x99e133835e8073)) (q (w 0x1d3218ec19103b9 0x139a3bac2e30576 0x116424a44e78996 0x1de608f82848eef) (w 0x17b617382e90bd9 0x1a0a3bdc75b0e7d 0x402341c41d07d6 0x2ec1b5477d81da))) (q (q (w 0xdac18d83668eff 0xd60c880348637 0x7c2126c24d0ed1 0x58615782ab02c2) (w 0xfee1f5841d07f5 0xaaa1bac1a706e9 0x58c0df441d83de 0x1d4621a8750837f)) (q (w 0xe23b7c43f0edd 0x90c01a4039887e 0x19a62188668806b 0xdc232fc3830cbd) (w 0x13242ee43718992 0xcee122833a8bbb 0x7bc235848108ad 0x1b560d086d48f03))))) (q (q (q (q (w 0x4da215c42b0af1 0x5ac28341378a52 0x1cbc3bd452982f2 0x138a2bcc26f04d2) (w 0x9a2397c4610752 0x5ec2bc817b0952 0x1e1620f85268f07 0xb8c108806b0d61)) (q (w 0x8e17880228d63 0xb8a178c2570c11 0x13c2b846098cca 0x4bc01580ca8ccb) (w 0x1e2622c86588f0f 0xa9413481f909b9 0x11cc2a041f984ae 0x126c19b84948f17))) (q (q (w 0x1e3622c85e6866f 0xd1a31fc0ef0c7d 0x11cc2ad4347805a 0x7f422b455b8406) (w 0x192c1688217043e 0x187c32082ab0236 0x18fc0268049065a 0x132c37c41fd83d6)) (q (w 0x18fc11c855a842f 0x7ac155811b03fa 0x8d61218234843f 0x9ea121c69f09d5) (w 0x156a168c4ad0942 0x82c0e441fd83fa 0x10a42e641c9841e 0x18fc0fe44578b26)))) (q (q (q (w 0x7f6160823903d6 0x9e614084a304f1 0x15a140c09904e5 0x15da250c779057e) (w 0x28413f455b84ba 0x60432e457784c2 0x1a7e11686168c7f 0x1a3a3c7c07304fd)) (q (w 0x74102468f831e 0x69c13c401d8322 0x1e4e3aa82d48f23 0x9ba39cc22d0e71) (w 0x2c4142479582e6 0x6f60b181bc8f2f 0x6607d80190089 0x1e6604e804b0201))) (q (q (w 0x74a2f9c1590be5 0x14342a640438086 0x1e6e1e683668a1b 0x3ec081839f01e1) (w 0xf741c783be873f 0x1e762428410877f 0x1e0e2c987830b99 0x18623cfc4b70ba1)) (q (w 0x1d4c3bd4619886a 0xc0434845798af2 0x1c5c18a47a18b92 0xb642cd822108e2) (w 0x171c216802f0d02 0x121421787a105ee 0x12e43cf85cf0d22 0x1e0c098837b0976)))))))) (q (q (q (q (q (q (q (w 0x4c62e585bf0b26 0x175e18186910bad 0x175238bc4850e95 0x12ec2e445d58c06) (w 0xdfc1b483e08f07 0x13dc1a687830786 0x175c2ea47a1893e 0x1e8e25d84b90946)) (q (w 0x1e9625c87170b9d 0x1e8a301c6030b99 0x4c43cf87a10f4a 0x12e438b85988f43) (w 0x1e7c25d87a10b2a 0xae42d841318262 0x4c63cf84bd0262 0x1e722ccc37f07cd))) (q (q (w 0x1e8e0db87a1886e 0x121409884370cc1 0x1e96219879c8cc3 0x17323d3c4bd0b61) (w 0x22c04485790f4a 0x4c424f81b70d46 0x12e42e787a70f3e 0x17643d185b48af3)) (q (w 0x12e43cf81310af2 0x19843cf4131897a 0x105c32d84108af3 0x4c438b85b28b6b) (w 0x173a098c5790b6e 0x4c609885798972 0x1dca28cc4450a31 0xf402b45b78522)))) (q (q (q (w 0x196e0958766807b 0x198604b803301c5 0x1252317c1b10c5d 0x182a351c49300de) (w 0x1782125c24b028a 0x51402b460b847a 0x1dce1e384f48ecf 0x15a3a4c4370e91)) (q (w 0xe7a09fc151027e 0xd3c35f439f8092 0xbce00382f28f4b 0x16122dbc0b70b6d) (w 0x128c13447a78262 0x125c1a0830e8f53 0x116436c823905ca 0x183426e81670b36))) (q (q (w 0xde4242842f04d2 0x171c17b83c9085a 0x2dc32f867b06ce 0x128c3c185b10b96) (w 0x1e9c3cf84bd093e 0xf262518602861f 0x24406d430f861e 0xbbc18c800b0162)) (q (w 0x15d423682270806 0x18da06dc4310916 0xebc19641498292 0x16cc06d8149075a) (w 0x59c0b9859d0bae 0x12ec3cf84b90f52 0x1aa425d84a30baa 0x1e9c18785b10f3e))))) (q (q (q (q (w 0x18641c540db897a 0x36e3c180db0f3e 0x112432982a50b75 0xe9c1d480750a9e) (w 0x5ac2cd808d074a 0x183426e84df02f2 0x172c135808704d2 0xfd4098849f0946)) (q (w 0xf2425e85b101b6 0x36e3cf87830e2e 0x164a098c0750cb5 0x1e843cf40db81b6) (w 0x12f42d880db036e 0x1e6c04240db8af2 0xf343bf41498176 0x187205dc0bb010a))) (q (q (w 0x35e06b8227828a 0x2a177c0b10c89 0xf26048830f812e 0x182a068c0d1044d) (w 0x112069c77901a6 0x45c06c80458036 0x46c00c411780a2 0x3640dd82cf00a2)) (q (w 0x5e40984019850a 0x17c430082a105aa 0x16ec12b84d705ae 0x6ee025800a8237) (w 0x87c1e482ef0206 0x1a041ea84ea844f 0x35c1d282270b36 0xe1c05b84cb0d42)))) (q (q (q (w 0x164a224c5930ba2 0x169c2e8811b8236 0x11142a844498892 0x9aa236c3a70752) (w 0x1f639680ab00fa 0x1a8432c846d09cd 0x17242c983b70e16 0x11241c184050ba2)) (q (w 0x5ac04640ab8b96 0xd54135826902f2 0x2ac2df4355895e 0x6dc06982848157) (w 0x1cc04644498522 0x2ae22480aa88db 0x1d92224c4cb09d1 0x2dc1c3844908ee))) (q (q (w 0x122e2e880ab0e3a 0x192c17780330015 0xa2c068809901b2 0x26405b83830032) (w 0x6e4055828b01a2 0x85c2e440198916 0x172c2e8801901a3 0x6dc069871c8033)) (q (w 0x66055828b0032 0x15a055c2390409 0xb62069c0ed0d8a 0x1cf434041b9845a) (w 0x89c2cd42178e8e 0xea41d380d7042e 0x46c3858723074a 0x89e05b85d10d42)))))) (q (q (q (q (q (w 0x11e42ab852100f9 0x13041d483a706ba 0x1a841db83550e46 0x3042e785c90996) (w 0x64113836d04ea 0x1f62d385930ba2 0x132c3b883590779 0x4da113c5d90bb6)) (q (w 0xeec16a82d7045e 0x174c26587710d32 0x165c2ec80c1044e 0x16fc00c807d0bb6) (w 0x48c15582ce80fb 0x86c0df836b079a 0x2dc1c1871d060a 0x86e1ea82d6837f))) (q (q (w 0x1f603e8019037d 0x1cec30b41bf8b92 0x1a8423c83a9074e 0x1c2c39185cf09ce) (w 0x164c00c81bf076e 0x1bf438e41bf8b96 0x1f431e85c0844f 0x17440df85c30996)) (q (w 0xa140d8800a80fb 0x8b604881bf812e 0x6c4160869b00ad 0x4e43b3422f857e) (w 0x35e06b80d88583 0xb3e01d814501b1 0xa8416b813105a9 0x9a4009825709ae)))) (q (q (q (w 0x1a82098c25704d6 0x15a177c6990436 0x25c16780d90272 0x129c2754355806e) (w 0xc141b5436d86b6 0xedc2e080b70706 0x6417786990766 0x35e04c80d685df)) (q (w 0x35a1ddc6fb0b75 0x36206bc2910082 0x89409b43bd8cc6 0xf3616b82d500c2) (w 0x172a245c23d03a5 0x8f40ee42ef85de 0xdc1de44978882 0x2dc31280bb0016))) (q (q (w 0x2dc148822d0522 0xef205dc383060a 0xa0c0ed422d8522 0x104148823d0507) (w 0x10411684410166 0x8d40e9422d8b8a 0x8bc2de43bd830e 0x25c04886010016)) (q (w 0xa441c3822d010e 0x171400c807d0176 0x15b423f409785de 0x2ec06b8386845b) (w 0x25c2d580190b8a 0x125a06bc07d05de 0x35c05880b3032a 0x171405d83870082))))) (q (q (q (q (w 0x25c2d582910032 0xf6a00cc07d05de 0x4cc16c807d80c6 0x139c39184790c2e) (w 0x1a841d483a70ee2 0x25e26583b706de 0x150a05dc11b0b4d 0x1a430e40d78662)) (q (w 0x1a605b80df01ba 0x1e1206fc3bb0b91 0x4e4081411b87d6 0x1a5c00580570096) (w 0x1a841d2859b03fa 0x640a482bf0dd6 0x166a0a4c6cb0b92 0x52405d41fd842e))) (q (q (w 0xa2c03480de842f 0x164c0a48019042e 0xccc1d381fc81bf 0x1a8410f870b0e46) (w 0x37c05d83c90cb2 0x2ee2c980df0132 0xecc1db86a70b81 0x37e00c84cb09d6)) (q (w 0xc8205dc5cb0176 0xbe41b64149869e 0x2dc0df806883fb 0xbe42e341bf8522) (w 0x2440df421786c2 0x2ec00c829100d2 0x172404b85ce8033 0x11dc2da40198032)))) (q (q (q (w 0x1a8416b83d509ce 0x2ec00c85b7036e 0x662e885cb01be 0x1a612c825b0119) (w 0x112a03ec06100f9 0x25e20a840f02be 0x2ee26b82430c9d 0xcb206fc1a70dc9)) (q (w 0x11b20afc0ed083a 0x26c38241bf8346 0x1a8410d86e8845f 0xd14287421b8996) (w 0x90e23e85510ae6 0xafe28b816f04d1 0xbbe28187390a29 0xc8614b818f0501))) (q (q (w 0x16fa198c18f04e5 0x6600c85b10436 0x4da10dc1810d11 0xb5c030820b0212) (w 0x3041a2c4e905aa 0x6600c85c30996 0x1b1c03082090be5 0xbba1b0c2d505ae)) (q (w 0xb43a242ef82de 0x6600c85d0805b 0x4c295807306c1 0x1d1c34f82d486c3) (w 0xed4275436d8e46 0x5cc2a743b589aa 0x8a421543bb82f6 0x10ae3bc848a87ab))))))) (q (q (q (q (q (q (w 0x136a10cc2190bfd 0x10b40e7444b88b6 0x11c424e446d805e 0x156c36a84e88917) (w 0x127e0968514892f 0x752260c4590cb9 0x1da402b44e78362 0x212290c441047a)) (q (w 0x752042c0b901d2 0x110411e8521036a 0x3a601781cc8173 0x57e3be804d02bd) (w 0x9f224fc127093d 0x96c13545218d86 0x150e01d81d28a57 0xa020dec2150379))) (q (q (w 0x36c3634215852a 0x15d626286828ae7 0x1a322bcc4f90c11 0xe0c18f459781b6) (w 0x37e20f80de863f 0x85a08bc11f022d 0x10e418f411f898a 0x37e26380de842f)) (q (w 0xbba0fcc4d103f1 0x195413e42ef82fe 0x39a18fc10d0216 0xa401640e78666) (w 0xb610f855c8053 0x7fa189c2e90625 0x7fe39a85290112 0x146220fc4c3092d)))) (q (q (q (w 0x19643508333071e 0xdac04183a28873 0x125e01783d48107 0x1a1a1b8c3b706e1) (w 0x9ec13e81ab0352 0xb4c00c85848357 0xd1200cc4b709ca 0x641e984cb096e)) (q (w 0xd1631585cc8033 0x9ba15fc2bf0a0d 0x66405544c582fe 0xa2405c45078096) (w 0x146601f80708173 0x78e13181e30cad 0x141a131c46509c5 0x8f428c452988e6))) (q (q (w 0x178c1d785fa8a33 0x1674241832c8b3b 0x16762f185fb075a 0xf8a2d5c3af0e31) (w 0x23a1c4c7150712 0xf0c2cc45b386d2 0x20a2ccc4f7069a 0x95c2d64083878e)) (q (w 0xc6c18243c784aa 0xd3c33a431b86d6 0x40403280fc8b6f 0x17fc02480568203) (w 0xcc614483308b7b 0xafa2e0c1830ea5 0x154c2e1c26b0112 0x137427184a90752))))) (q (q (q (q (w 0x22c26e84cf0e8e 0x137a2e2c69504d6 0x1cd42548553074e 0x119422f81fb04d2) (w 0x170e28b85c288bf 0x174e2a984cf0e7d 0x1c4a2eac4630b99 0x15a22fc5c508be)) (q (w 0x1d2c16282c70b3a 0x1c041c4459d8786 0x138c26e83a5094e 0xb5c09284b30baa) (w 0x16742e480a506ee 0x16c425e859b0182 0xeb404143778b96 0x16ac2cc832d060a))) (q (q (w 0x1c5c13282d7024a 0x97434285c90786 0x16c406083770b76 0x1752041c5fd0b96) (w 0x16ec26884dd0966 0x9aa1bbc59b0586 0x12f413e82d70186 0x169c2d8838984aa)) (q (w 0xdde1bb80838106 0x13741ca84650755 0x1d1c26881f90c4e 0x166616185ba83f3) (w 0x16762cd83d303f2 0x169c2ce845f0b95 0x20e2cd808306ee 0x17f41bbc4f70b95)))) (q (q (q (w 0xb52041c08308bf 0x5fc39a4225844a 0x4b40dc44f78b86 0x11fe332847e8373) (w 0x12ec17c84210819 0x52621d81488977 0xb5410381f70a71 0x134426e829f01ca)) (q (w 0x81e23185e683ef 0x16763ad87470b3d 0x167e0bb84630ccd 0x10f424545ab8852) (w 0xef60d883bc8917 0xd741ad80a90ded 0x67c04980d886bb 0x160028009015e))) (q (q (w 0x2be194832b08e9 0x67e14f820d09d1 0x12c3cc81130205 0xabc3a6420d8a0e) (w 0x138c1d485528b87 0x43427545c58e8e 0x10e416a45d58542 0x132c25b869909d2)) (q (w 0x175e1a7849a8873 0x3a2225c4cd0895 0x134425840e9884a 0x176e26b84e88bb3) (w 0x9a22f1c0130dc5 0x20422e45f3878e 0x56437640cf819e 0x156c32b84e900e6)))))) (q (q (q (q (q (w 0x5660cf80130c9e 0x113c0ad80750a45 0x4c32b82a109d2 0xe8408e4075833e) (w 0x67e1c884b0823b 0x137419983ab07ee 0x36c313875b0743 0x14aa22ec4d104ae)) (q (w 0x18c0e740898112 0x148e097802b07ba 0x1cd2295c51f09d1 0x18540f345fb8b82) (w 0xe5407346098346 0x39426e84df00f6 0x97425e827d0542 0xb3c35540e589a2))) (q (q (w 0x1aaa073c2910162 0x150e14881b10a86 0x2600480b1044d 0x362113c4630e6d) (w 0x104305c2b5027e 0x24e14380b10126 0x146a30ac75905c5 0x116436d451b8412)) (q (w 0x118c0bb84e08c33 0x18de26b84ea89c3 0x136a00dc01b00e1 0x1812038c4cf074e) (w 0x22c262460584aa 0x18f612b82a4898b 0xb8a0cbc037032d 0xa640ee46458d9e)))) (q (q (q (w 0xad409f46538082 0x195e01d86aa827f 0x56203ac4d700e9 0x1174134415989ae) (w 0x21c2f7445d84ae 0x28c09480c88bdf 0x94604582508193 0x11b428e851b0395)) (q (w 0xbc370446d805e 0x71c02e81ca8a37 0x41e08382d680bb 0x1476127843d0939) (w 0x173a32dc4690925 0x17842e7442f885e 0xc1620283048bc3 0x173a183c405060d))) (q (q (w 0x103c2e74485890a 0x105620a85ce881f 0x173a208c4110b9d 0x105c2e744138826) (w 0x70620281c0882f 0x173a21ac4350b9d 0x101422144318862 0x10ce21985ce8887)) (q (w 0x173a21bc4370b9d 0x12042e741b7836e 0x121e24385ce8903 0x173a180c3010b9d) (w 0x18b42e741b38366 0x199635f85ce8c5b 0x173a33ac6b70b9d 0x1b5c2e745678ace))))) (q (q (q (q (w 0x1a0e34885ce8cf7 0x173a02fc05f0b9d 0x19a42e7468d8ea2 0x1a2e34585ce8cd3) (w 0x173a19dc33b0b9d 0x191c2e7465f8cbe 0x1a463c085ce8c8f 0x173a2dac5b50b9d)) (q (w 0x1d242e74217842e 0x1a5e3d285ce8d2b 0x173a08cc1190b9d 0x25c2e7469b8ec6) (w 0x107e20f85ce812f 0x173a18dc4050635 0x1e8c2e7469f8f3a 0x2620280088b9f))) (q (q (w 0xf62202c29305c5 0x178a084c3b90212 0x5bc135870d044a 0x5be0dc825704d2) (w 0xd820dcc2fb07e5 0x1441cf4107820e 0x39c16486ab0582 0x2dc27885b481cf)) (q (w 0xd860db8291050a 0x1aba1cfc28f0e05 0x4fc1cf43d98076 0x84435582cc873f) (w 0x125435181230c82 0x846242812389ea 0x121427a42cd886a 0x13c6217869e87e7)))) (q (q (q (w 0x18fa2dac2990d25 0xb0406c45e388c6 0x15e40a886348c7f 0x176612e85d88af3) (w 0x6240d984370e9d 0x1a4e0d0874e8367 0x9f234fc4410ed5 0x36c344826b020e)) (q (w 0x18ec07e410784aa 0x130434b41018202 0xf642f044c18b6e 0x178614a85788b6f) (w 0x8ba31dc5c30c89 0xea41ee422f852a 0xdf41f743438686 0xfbe12785b486fb))) (q (q (w 0x10521bec42d06f9 0x53c2e545b58602 0x13ee27d85ca829f 0x172a27ec4fd0b95) (w 0xebc2e5414d829a 0xd261a485ca875f 0x172a1e1c3c30b95 0xf142e543c18782)) (q (w 0xd361a685ca878b 0x172a1a8c3510b95 0xdfc2e54385870a 0xe061c085ca86ff) (w 0x172a1efc3df0b95 0xeb42e5415582aa 0x50e0a185ca875b 0x172a0a0c1410b95))))))))) (q (q (q (q (q (q (q (q (w 0x55c2e5413d827a 0x54e0a985ca82af 0x172a1f4c3e90b95 0xf8c2e543e187c2) (w 0xf961f285ca87c7 0xf3a1f3c3e70b95 0xf4c1e543cf87a6 0xd4e1e983528797)) (q (w 0xe2a1d8c3d30761 0xf4c1c3438b87a6 0xf4e1e984fe870f 0x185227fc43d0da5) (w 0x130c31b45cb851a 0x176e26185da8c2b 0x14621f7c44107dd 0xa642db451980a2))) (q (q (w 0xc7e261831e8b6f 0x1752212c4250a35 0x13241ae451b89ae 0x7f625f81fc86bb) (w 0x6aa05dc4c30175 0x130c0ac41ab898e 0xe140aa83e882b3 0x8fc243849a8987)) (q (w 0xd3424e448780ae 0xf8c03683e08993 0x114611f845087c3 0xd8e1e1838106c5) (w 0x17560c686df0ce5 0x1e4231bc4530dfd 0x9dc2064673814a 0x6dc08c4277895a)))) (q (q (q (w 0x1a5e31385ba8233 0xbae17585450aa5 0x121a240c4810cb5 0x50e27e81570286) (w 0x402243c4b30b4d 0x18ac2cd410181de 0xccc222854e8a8b 0x153e2b7847c888b)) (q (w 0x3f408180ed0375 0x150428341bb843e 0x2c3cc81130a52 0x157408081bb02be) (w 0x1e41354101843e 0x17041fb825b0962 0x55c30f407981b6 0x8f424d41138c8a))) (q (q (w 0x164a0afc3c509e6 0x8e411e859b0dd6 0xfe01f81d68377 0x7720ebc6710775) (w 0x13221ddc2910cae 0xd4435744c98882 0x88c11586868a0f 0x1094074864302ea)) (q (w 0x169a212c1a7005e 0xf9a2a0c4b30d92 0x1fc13f456f86a2 0x11e42f682610962) (w 0xe343b985d10996 0x11643c5816d07f2 0x11dc2cd8249092a 0x108c25c80df0a4e))))) (q (q (q (q (w 0x70c22185c7034e 0x5b62a085cd07d6 0x2aa13fc5fd0759 0x3b400540ab8f16) (w 0x190e2ae86c48a83 0x1612322c2390931 0x63c19080ab04fe 0x40415985bf058e)) (q (w 0x190a055c6410092 0x15a414e82a90582 0x9fe016821f04e6 0x5340a285fd0b09) (w 0x9fc0cc800b01a6 0xb1410f802d0156 0xb1c11c82c30c82 0x402016c2b30b7e))) (q (q (w 0xb601685d10d6a 0x2ae01685e70b75 0x80a0a6c2870c6d 0x3dc2fa42198432) (w 0x63c149868f040a 0x19431840f78492 0x115a032c2050402 0x2ac22c84b301ee)) (q (w 0x11dc27485d081ef 0x17d213fc4950cf6 0x15542c28295028e 0x1164124827f086a) (w 0xb42dd84d10156 0x73c0318310850f 0x13c001817d05d2 0xba428640038a96)))) (q (q (q (w 0x1a141be831705fe 0x178424c85850682 0x11f427485d1090a 0x1ec01480030ae2) (w 0x173422d827d0216 0x12ac21a85c70966 0x9fc21b85930346 0x9ec22c84d10492)) (q (w 0x3942df80f7050e 0x16ec12e84bd0156 0x159c2e84003805a 0xe3423e832d09d2) (w 0x14d402683270ada 0x77c0f382030a6e 0x12ac0d18003054e 0x118422d84370b26))) (q (q (w 0x12cc12485cd04fe 0x9ec268845903ea 0x12f405580e50b7e 0xe01685bb04ba) (w 0x63c026c6070b25 0xc01685bb04ba 0x17d4149804c80c7 0x974055845900ca)) (q (w 0x18c001802d0b76 0x3942df40038492 0x16c401685bb0006 0x1540b184548007) (w 0x2e4100849503aa 0x63c14482450882 0xc0558459005a 0x18e1458280809b)))))) (q (q (q (q (q (w 0xb641c682210ba9 0x1c3439581250c2e 0x6340318585011e 0x198c04740638e16) (w 0x2c00483a500cb 0x116c031855d041a 0x1164004c4b30b9a 0x134426f8333074a)) (q (w 0xc02685930156 0x22026c02d0b76 0x70c26f83a50666 0xc26880ab08b2) (w 0x10a004c02d0b76 0x63c2ae80490362 0x7402683210512 0xc12282050662))) (q (q (w 0x11640048593031e 0x10e42e840098156 0xec42ae8102803b 0x16f4101832b03da) (w 0x19c1a5835100da 0x8e435586450592 0xb400e848500be 0x2400180ab08b2)) (q (w 0xe001814d0b7e 0xa5c13981670ccd 0x55c2e540098132 0x15d42e6401d8d5e) (w 0x10e14b8578805b 0x133c2f680a706bd 0xfe426e875b094e 0x106c1f584b908c6)))) (q (q (q (w 0xb40d482f906e6 0x17342d880030b36 0x13631585d0805b 0x18e1b983b703f9) (w 0x19e2e680030a89 0xa2c2c984970b09 0x79423f40ab8512 0x129c150829f021a)) (q (w 0xd7c02c820f095e 0x27c3558409023e 0x68416182850b76 0x106c1f584b90aea) (w 0x174417c83730612 0x1734001859b0156 0x16fa055c02d00ce 0x19c2e880ab0572))) (q (q (w 0x13442cc402d805a 0x118c31584dd0ba2 0x2ae2e680030b36 0x166c31580830ba1) (w 0xb9c1b683628173 0x89426e83f9099e 0x30400c85d108c6 0x1724001859b07d6)) (q (w 0x106c1848305005a 0x2e42c240f78b9a 0x2e62e6800301ee 0x48406783df06d5) (w 0x93c18282e304e6 0x17240b685930526 0x2e42df8309005a 0x16c423183fb02ce))))) (q (q (q (q (w 0xc2cd85cd0156 0xe2c0908272819f 0x118c1fd8167019e 0xc142e680030b36) (w 0x16c40b685930526 0xc2401685c90156 0x17a2067c0b90b7e 0x5b42c980cf049e)) (q (w 0x2ac2d880b90b7e 0xb6184802d0b92 0x1732055c4410ca1 0x2e6001859b0236) (w 0x77402b81670981 0xa5c020823d0156 0x173405c85930882 0x12055c02d0b8e))) (q (q (w 0x10414b81950272 0xbdc3b68492800b 0x1c205840d08ee 0x7640d082cb0382) (w 0x110414b8041000a 0x106c1f584b90006 0x15401685c70b9a 0x2e42c940058156)) (q (w 0x702002c005000f 0x126c0ca82130126 0x93c1f786530c66 0x2e42c984410082) (w 0x174400c85bf052a 0x30401685c7000a 0x19c02185d0800b 0x197424487768087)))) (q (q (q (w 0x18cc0ed81670382 0x24e02084410d3e 0x24c248848d0245 0xa5c03385d10086) (w 0x171c00285cd0882 0x1742003c007005a 0xd3c00380670d56 0x1601685c7000a)) (q (w 0x16fa003c0670ba1 0x1614001824f0106 0x10e0038593000a 0x142c280030105) (w 0xd3c31a4005800e 0x16fc003802d0b8e 0x59c3494007800a 0x116423b865d0816))) (q (q (w 0x12e4003849d0936 0x11042e6841b07d6 0x10c01685c70b26 0x1605c80050b7e) (w 0x1e2e686290b35 0x1a016c5ab0b25 0xc15985bb09a2 0x1e1c0398560800f)) (q (w 0x185c2a986f10456 0x166c003804c8087 0x452003c5cd0006 0xc8c11e82f50136) (w 0x1041a683850936 0xce423a404d852e 0xf2a033c2170d1a 0x13403383f300be))))))) (q (q (q (q (q (q (w 0x171c2c282cd015e 0x106422b84270106 0xd142e884850b9a 0xc2cd80070b7e) (w 0x118c0044005800a 0xc2cd80050b9a 0x242cf85928013 0x14001859b0b9a)) (q (w 0x140418584800b 0x1c2df83450ba2 0xe25980030b36 0x16c2002c4d10b65) (w 0x23407380730d72 0xb5a003c0870b0a 0xb941a08317018e 0x5bc2cd84ff0916))) (q (q (w 0x95c13585c70aaa 0x1d2004c0030b4e 0x36c28d8131079a 0x41c2d8404d84ae) (w 0x1342e883bb00cf 0x17c40b380090b0a 0x95c2e3842104d6 0x17ac21e80030b4e)) (q (w 0x6842b985b08013 0x6d4058863e809b 0x65c0ed800b0792 0x10403382910c5e) (w 0x10f400185a70b0a 0x169a039c0090bd6 0x1742049c00302de 0x17f4264409b8262)))) (q (q (q (w 0x1cc049859b08e2 0x1742004c5eb0012 0xc2d38019000e 0x17342fe845c800f) (w 0xc2d385930012 0x4c0b8859b000e 0x173413585f105e2 0x16ec12b85930012)) (q (w 0x79a003c0030b4e 0x119c31e856b0a66 0xccc0eb8325072a 0x5ac26886270bce) (w 0x1c2c2f8860d0cfe 0x169c2dd8257000e 0xf1432240078006 0x1aaa004c48304ca))) (q (q (w 0x173c2c9407386a2 0x166c3c584988127 0x1aac1a886eb0376 0x13d41e0848500be) (w 0x121408385b10126 0xc2d384390ba2 0x84421786028157 0x1732057c0030b4e)) (q (w 0x95c05784710cfe 0x1b3400185a705a6 0xc2d385cf0b26 0xc08385a6815f) (w 0x2e405785b08173 0xc2d380ab0136 0x142a003c5bb000e 0x26e391873b0e16))))) (q (q (q (q (w 0x2ae00b801504dd 0x244167808500ad 0x155c11640858162 0x2e60be86ee815f) (w 0x9ec05081a30a05 0x6e2067c6c30a42 0x28c28586870a92 0x22c31040e7814a)) (q (w 0x1ca42e9408b82f2 0x199c22d826907fa 0x7627e801c81ef 0x43618b832f0aa1) (w 0xd6c17e85490a9d 0x1be427684a709a6 0x43208ac3b706de 0x104c20c811500b6))) (q (q (w 0xf5c0d0847705ee 0x129c1ad84070486 0x2a432a827b041e 0x135427684d30bba) (w 0xedc25e836f0df2 0xc400081ae80b7 0x14bc19783170052 0x13c1ae87270a22)) (q (w 0x10641eb805b0a26 0xbdc20384130486 0x9ec1ad81a1041e 0x129c26a84d308ee) (w 0x13b432a80a9014e 0xdbc25e85dd0df2 0x15ea000c371076e 0xa62c785830526)))) (q (q (q (w 0x187a018c4fd07cd 0x514069405b86a2 0x24432082c5058e 0x54c0a08056814f) (w 0x3dc03c873e8153 0x109c1d484dd08b6 0x1d642db40d389be 0x10f410a84b481ef)) (q (w 0x93c357803b03ba 0x12e4133410d8522 0x47e148860a822b 0x17242e880630039) (w 0x3dc148866b0572 0x11042e3810d03a2 0xa443ac8632803b 0x2cc11d828280c7))) (q (q (w 0x4341488021023e 0x24408f4021803a 0x18c010800b0162 0xc7200ec3d9003a) (w 0xa441aa4021806e 0x17c403a860080c7 0x19ac0da808480eb 0xe2059c291010b)) (q (w 0x9a201cc76f00de 0xf24167406980d2 0x18e05b806280df 0x36403180530c39) (w 0x14e05b8291006e 0x189402980850015 0x1722029c291016e 0x1894029830f0166)))))) (q (q (q (q (q (w 0x14e2e48291016e 0x1462031c2450d3d 0x2941ab4085869e 0x10d42da407f80fe) (w 0x96c05580d68167 0x9a41fe86dd04b2 0x12843af876081af 0xa4421981b70f2e)) (q (w 0x4361bb866481ef 0x132208fc3eb0f25 0x36c03a412189fa 0x10b4387407584ae) (w 0x4c6130878e824b 0x4e600780130395 0x50626684cf0aa5 0x15620a6c1590be1))) (q (q (w 0x56622584db08c2 0x3620b1c4d101a5 0x164373416d8d76 0xee4088416f8c3e) (w 0x412088c0a3063e 0x67c2a94105889a 0x9a4350807907ee 0x132c32c845b08c2)) (q (w 0x5f612a84bd02f3 0x1bd417d80cf0a8d 0x55407140cf897a 0x4a4088418d870a) (w 0x65626b841e8223 0x65e2d080010b51 0x1ec1cd817f0a09 0x78c275870704d2)))) (q (q (q (w 0x95406d864f0542 0x19b42dd407b89ae 0x6be00085b0833f 0x42c341b58b92) (w 0x12a40bf82688373 0x5fe2e284dd057e 0x121424a823f0245 0x118c1fc405f80be)) (q (w 0x2ba091c3eb084e 0x118c31580710b3a 0x1452057c1f507ea 0xf6a0ddc12b0266) (w 0xb9c05741d1871e 0xe4c1eb40af8246 0x1b0c0d641d98732 0xe441eb415d82ba))) (q (q (w 0x13342ab41ad872e 0x1d1c2ab41d983b2 0xba40ae84b1035a 0x76418683d50816) (w 0xb9c05784090616 0x12e421383eb0246 0x7441ee415d86f2 0x4ac099850a835b)) (q (w 0x14c43a38559035a 0xc2c173815d0a5a 0x48c1f580af0812 0x4ae25c842706f2) (w 0x4ac0dd81ad06d9 0xde405784090616 0xb9c1f584270972 0x155a057c2250246))))) (q (q (q (q (w 0x11ac0044105820a 0x9242cd400980e6 0x48e37f859a80e7 0x98a095c6d90b35) (w 0x1d04112836d0752 0x2a605483e68267 0x70208cc6b30231 0x64c2cd415d8c66)) (q (w 0x7461a684c28377 0x50c0e8839d07cd 0x143a0a1c34d070a 0x7661dc8379068e) (w 0x64e21f81930ca5 0x166a054c34d0151 0x11c42cd41dd8c22 0x132c3b8843883bf))) (q (q (w 0xddc1e183f283c7 0x79e1a5859a83cb 0x1c820ebc3a903ad 0x177a008c0e90022) (w 0x4e437841ed8846 0x151c2a685030a1e 0x13e027853e8273 0x169a0fec3bf07b5)) (q (w 0x204071420d8006 0x1fc082408181c2 0x6b42b285630752 0x38605281fd07ba) (w 0x502080c1010b35 0x1372082c465057e 0xbc09281cd03f6 0x7ee2128790835b)))) (q (q (q (w 0x9e420680a505f5 0x5a4281854705a2 0x5a60d3857702ea 0x147c01380e70f21) (w 0x7ec0b481cb00ba 0x12f40d3842303da 0xae015871a82d3 0x1e4404f836504ed)) (q (w 0x91c2cd41758c0e 0x63e0c7859a83f7 0x166a108c2450b35 0x61c2cd41998332) (w 0x6460c8859a830f 0x166a109c4730b35 0x17942cd421588d6 0x816102859a842f))) (q (q (w 0x166a100c2010b35 0x17fc2cd42038406 0x7c60fa81f08443 0x166a115c2410b35) (w 0x12c2cd41eb83d6 0x7be0f7859a8097 0x166a0f4c1e90b35 0x1242cd4047808e)) (q (w 0x8b630d859a8093 0x166a11cc2390b35 0xcfc2cd423b8d3a 0x8de11b859a847b) (w 0x166a120c5f90b35 0x1b7c2cd41f383e6 0x5860fa81608487 0x166a01ac0350b35)))))))) (q (q (q (q (q (q (q (w 0x87c2cd42458d1e 0x91e125859a843f 0x166a124c5290b35 0x10742cd424b8642) (w 0x98e151859a84c3 0x66a132c3bd0b35 0xcec2cd419b83ea 0x9e634a859a84cf)) (q (w 0x166a13fc6910b35 0x8d42cd42838cea 0x8be117859a846b 0x20a142c63b0b35) (w 0x8642cd408383ea 0x44e089859a83eb 0x166a053c0a70b35 0x18c2cd42198c8a))) (q (q (w 0x86010859a80c7 0x166a004c0090b35 0x8e410b41938326 0x3ae13080f501d6) (w 0x1840fb81070b59 0x190416a82d7078e 0x85424c83510012 0xb5a07ac4830bd6)) (q (w 0x140c046811f093e 0x9a4055825900ee 0x36c20d862304de 0x1d54030823080ef) (w 0x145c29e82d505ae 0x60c1f5841b01b6 0x2ae0ae81da80c3 0x47e3bd872f0281)))) (q (q (q (w 0x47a0a0c2550b61 0x179a0aec0890bf6 0x13442f8862703ae 0x76e3a081d784ae) (w 0x1d1c15f81050e7d 0x69c05c410582fe 0x26a067c429019e 0x12cc2df85a703fe)) (q (w 0x5fe217867a8137 0x168a0fbc2850b71 0x1e1c15980e1078e 0x1c94105804f025e) (w 0x10ec0fb802f01d2 0x11dc24c84950682 0x5fc0f681a70cfa 0x26c16984f900e6))) (q (q (w 0x3040ef84b30536 0x12f413a81c30ba2 0x1d0c29d409b86f6 0x71c013823301ce) (w 0x12f428f81cb00ba 0x42013c423034e 0x97c2bb81c50ce6 0x460d384ad081a)) (q (w 0x13c17d80a50f0d 0x1c940e6820b0272 0x12b412f840d0022 0xb4c30381a70aee) (w 0xdec25e842303da 0xcdc02c83528023 0x1c94105804f0936 0xc2401780e90886))))) (q (q (q (q (w 0x17623b81a70386 0x7b402e8011004d 0x174427c82d306f6 0xe741f9401180e6) (w 0x90410a832d011e 0x13e40f382b30296 0xa6c31a8271090a 0x13e403980110eea)) (q (w 0x9d40e185d10182 0x142427540118136 0xed42a9851701b6 0x4fc091402781b6) (w 0x13f40e8405d851e 0x5ac12c82688137 0x39e115819281c3 0x3c12d80c70119))) (q (q (w 0x1e543068681039e 0x142a007c0e102e6 0x3a046c13709ee 0xe3c222400f8452) (w 0x196426584e90e62 0x35e03c80d6818f 0x386197874705d5 0x41604484c50209)) (q (w 0x134426e8079023d 0x95c0bc40798be2 0x121424d412f896e 0x4de20c841b06a2) (w 0xb4c14c858f0b11 0x187c01d816c8273 0x164435e85ae827f 0x37635880dc82d7)))) (q (q (q (w 0x4320b6c0010b29 0x36c388410d869a 0x16c4356859282f3 0x9a40b9859282ff) (w 0x1e00385be8327 0x53612a814d0c01 0x16ea0e2c1d70b75 0x17420e3c66d055a)) (q (w 0xf0c2e841cd8566 0x1d6c1d084de839f 0x5c40bd818483a3 0x16e432585ae83ef) (w 0xddc08681370712 0xfe4213841b0bd6 0x7dc27183ab065e 0x129426584cf0ba2))) (q (q (w 0x1174134825103a2 0x36c3ad87570112 0x12641a4832c821b 0x18424280f50bd6) (w 0x5ec22c875706ee 0xe3c39984a909ba 0x5ec0c18185071a 0x9643ad87570112)) (q (w 0x18625484dd0c9a 0xcb4004827f078d 0x12142f584990692 0x1cc42e8807706ee) (w 0x1841d5838d071e 0x193426e845908c2 0x4343ad87570952 0xddc2e8400982ba)))))) (q (q (q (q (q (w 0xebc075832c80c3 0x1de2d38101075a 0x116426d83a50201 0x174426585a700ee) (w 0xb5203bc20d06ee 0x78c09681270a72 0x304032801905ae 0x135c26f83a50032)) (q (w 0xe941ee40658b76 0xf4c03b806481d7 0x19616984e5041a 0xb5a03bc1270119) (w 0xb5a046c019025a 0x1de00c848700ee 0x132c25b80c709bd 0x17f41fa808d00ee))) (q (q (w 0xd1403bc1e30032 0x173400c800900ca 0x117c2e8401980ee 0x1734004820d0032) (w 0x19608580ac8013 0xec01a82650015 0x6dc355879700a2 0x92c2d340358522)) (q (w 0x1de2d88051820e 0x161400c85d1006a 0x91c2e340358012 0x1e5c35581a10aea) (w 0x1442d8829100a6 0x8d2028c0190ba2 0x61c0d885430ef2 0x12ec2e3408d8522)))) (q (q (q (w 0x6440e980630342 0x14c046800b006e 0x1dc10883eb0522 0xd400c85d100a2) (w 0xd62e680090b0a 0x66412382490045 0x190416380330096 0x264053821f0016)) (q (w 0xda413140238b4e 0xce04c86ab028a 0x16c4019867f0b4d 0x17442dd80e509a2) (w 0x1a413740338032 0x8c005817b001a 0x174401980a7043e 0x173400485850032))) (q (q (w 0x832004c0350b26 0x642e883770bc6 0x382006c0090b9a 0x199c31c8741002e) (w 0x340578463044e 0x173c2e680090836 0x1732006c0190ba2 0x342d880090436)) (q (w 0x8340998376801b 0x2400c85d1001a 0x2600485cd005a 0x1742006c377000d) (w 0x7941814017890a 0x13420840238d06 0x57c1f9402d8586 0x10c40998377069a))))) (q (q (q (q (w 0x1bac2c980190ba2 0xd842c240338012 0x1c00c85d10106 0x169c08385b105a6) (w 0x3a003c0090966 0x2425985a7085a 0x1a22007c0330b8e 0x4c4112872305de)) (q (w 0x13c401181a104d6 0x3dc2d8825501b6 0x164c04180070b0a 0x642e88033001e) (w 0x1e00484b30b4e 0x41c0eb80930b61 0x1744011800f8e82 0x2425985a70032))) (q (q (w 0xb601685ba8047 0x174421784850046 0x2425985a70032 0x12cc00785a68047) (w 0x1c0ef805f06ee 0x174400480230862 0x1744242802d0032 0x169c01184310032)) (q (w 0x32003c0090966 0x3600c85d105a6 0x642e883770419 0x1744161800c801f) (w 0x3600780670032 0xe41c382c10cc1 0xb240298359060e 0x642e886ab0522)))) (q (q (q (w 0x1e0048007001a 0xa440d8818b0855 0x1ba007c6ab0076 0x1c007800b0162) (w 0x642e880090d56 0x17f400640078522 0x121a003c0070b0a 0x3400485bb03b6)) (q (w 0x174416180070b26 0x1e2d380670032 0x1e00384b30011 0x2626b84b70a55) (w 0x16fa006c3c10ba1 0x10bc2404007800e 0x661278120801f 0x2a2011c4a304ed))) (q (q (w 0xdec064402d870a 0xd627e81428067 0x5d201bc42d08d9 0x13e42e84039898e) (w 0x13627985d08077 0x1742028c2b90ba1 0xaf42e840538576 0x18e27d85d080bf)) (q (w 0x1742033c3c50ba1 0x13941e8406989ea 0x1de27283ce80df 0x15a041c2150431) (w 0x2361f183e1027a 0x24e1d9809f0c8d 0x13aa053c04901fd 0x2a626b82a70e12))))))) (q (q (q (q (q (q (w 0x1542056c4350bad 0x19da057c20f09de 0x67407840b1886e 0x8fa063c0fb040a) (w 0xe0405f40c980be 0x15a05fc0e301b2 0xb8a06dc05f00a6 0x73c03440e1829e)) (q (w 0xe74037804c80d3 0x1be30783e70932 0x812071c18909cd 0x11c19e83350036) (w 0x103c03483028037 0x39622c8204808f 0x72c01b83130e89 0xbc05080a3014a))) (q (q (w 0xc60aa8030806f 0x1a92051c14f07c9 0x114c09140f182ae 0x7ec0a582e281eb) (w 0x7b400b40f781b6 0xdec02140ff88ee 0x6942bb85608087 0x12f42a980430446)) (q (w 0xf9430784988087 0x54412982e28203 0x41e01d80db052a 0xfa2085c04d07c9) (w 0x3740c6406f80de 0x11206ec155070a 0x29c30f404580d6 0x4fa035c5c301de)))) (q (q (q (w 0x3f2086c299028e 0x17c11b4121810e 0x6c0f5800a8247 0x3bc07683b1047a) (w 0x6e024810301f6 0x36a016c0670059 0xb2056c03b015a 0x5c13c402d80aa)) (q (w 0x3b60a9856e80ab 0x3ee00b84370935 0x66c08b8045017d 0xa5413980e101ba) (w 0x232022c14f0132 0x29c04880d5023a 0xcb2046c0490206 0x3fc1a880918106))) (q (q (w 0xa6c04683ad075e 0x36c029823705c6 0x9d403181cd00be 0x2360038593029e) (w 0x20c080800d0659 0x20e07f835103ce 0x53c02f80db046e 0x48c07040a780c6)) (q (w 0xb4c04680a70052 0x1ba014c00700c6 0x36c1a880ed039e 0x1be0aa806300be) (w 0x832046c1770d11 0x1734003808d00c6 0x8fc037408d8052 0x86c2c4406f80be))))) (q (q (q (q (w 0x1734046857b008a 0xa413a800700c6 0x11602885b08053 0x16c2014c029000e) (w 0x55c11b80630106 0x1c02f80db000e 0x242041c00700a2 0x36c026835103ce)) (q (w 0x1c006806700c6 0x1a141bf859480cf 0x183c00b849d0886 0x9741f283e70202) (w 0x16342c5815706a2 0x18c0e6805101b6 0x20c0398067000e 0x16ba033c029000e))) (q (q (w 0x105c0d0812505a2 0x17dc29380ad0606 0x1340bb842908c6 0x17c11f8051039e) (w 0x5c11f8100809b 0x55c02685f706a2 0x118c031805f01b6 0xa403385cd000e)) (q (w 0xa4c25a40298b26 0xa407880070052 0xa600380db00c6 0x10a401780370195) (w 0xde26c80d2805f 0x1602026c6490155 0x7342d14067839a 0x17342f18083840e)))) (q (q (q (w 0x52c06d408d800e 0xec2c9824f080a 0x173408d808d000e 0x164c00e85b0811b) (w 0x29e06480ac8123 0x144055c14104d1 0x2b600385cd0302 0x2b400380830b99)) (q (w 0x36c03682e28107 0x5c21b824f0936 0x1c149808d0076 0x179c2c6406d8106) (w 0x17340368463039a 0x41c041406d800e 0x5c0534083800e 0x10c094802e814f))) (q (q (w 0x16042dc837b0056 0xfb42f380710752 0x118c214817709c2 0x7340538083008a) (w 0x1734036808d000e 0x124063402b8052 0x73402f80db046e 0x1ae2017c02b000e)) (q (w 0x40a021c573037e 0xdec04380c301d6 0xbfc062831480bf 0x140c2b2854703fa) (w 0x5c405280a10b82 0x94431080330d72 0x3da019c37b04aa 0x157c0b5406d8076)))))) (q (q (q (q (q (w 0x36c2c6804902c6 0xa3c0a38073039a 0x1c2e682990272 0x19a038c0290056) (w 0x1734038857d00f2 0x1c0368029000e 0xcac11040678056 0x14c16d802f0092)) (q (w 0xac00381cd01b6 0x9b404381c308b2 0xbe2e6806702f6 0xbc1ff80150085) (w 0x5ec0a0826d028e 0x10a4003828f0b62 0x16142d385cd00ce 0x56015800700da))) (q (q (w 0x109c1a0805f0065 0x2140d585b901f6 0x16402486b904a2 0x36c2c685ad078e) (w 0x1cc01d81cd00a2 0xa6a017c07905ba 0x30401781c300a2 0x542e6802b000e)) (q (w 0xac003806d0052 0x12c403f827c805f 0x47c22c805507d6 0x134412e874109ba) (w 0x5e42d081cd0b46 0x1b401d8589051a 0xcc00880448067 0x542e6802b000e)))) (q (q (q (w 0x164a008c029005e 0xa00ac5850496 0xe00880070076 0xa008c2930b25) (w 0xed42a84029868a 0x193a015c4ab0bb6 0x1612017c6150126 0x8ec1e440338132)) (q (w 0x10e30f80490036 0x202022c1e10efd 0x84319800b028e 0x1cc22080410706) (w 0x8600382990052 0x58c2dd81470085 0x1cc2e680210b8e 0x42e480070052))) (q (q (w 0x542d340218006 0x164c06080910042 0x173200ac029000e 0x1502010c00302fa) (w 0x10e08180fd0096 0x1122025c0490d5d 0x862029c4b708f6 0xb84047405588ee)) (q (w 0x43c054405f855a 0x12c08140678c9e 0x402036c0990097 0x112434c84770766) (w 0x1cc27e861f06a2 0xc0a784b70052 0x176c30480cc80e3 0x1e601480030ab6))))) (q (q (q (q (w 0x832040c12f0b4d 0xc2dd812f09fa 0x10a041c5cd000e 0x10e2d3821f0aba) (w 0x1c600380710105 0x187a041c6a10005 0x332042c2050092 0xed40328079089e)) (q (w 0x1c40d7800280cb 0x23600d861e80f3 0x24e014807100e6 0x193a04cc6bd0b99) (w 0x16ec00485db00ca 0xa54140809302ce 0x12dc04c85a70066 0xc26581470852))) (q (q (w 0x1e42d885cd00e2 0x5403840098b0a 0x262c28009002b 0x196001812f0b99) (w 0x5640e482f703b1 0x2c1d28025008a 0xcc117806d01b2 0xed422480650b4e)) (q (w 0x1a6c0f981670d32 0x17242af80b70b8e 0xad435786fb0092 0x16ec25b842900e6) (w 0x51c14782ad0996 0xc2e685850122 0x2413a802900e2 0x1cc019808c8013)))) (q (q (q (w 0x1b2433e85a70b76 0x16142d88147002a 0x56004802900e2 0x4d423c83430de5) (w 0x14c38384490d32 0x1242af85c706f2 0x16ec03986af00b2 0x2425f82d300e2)) (q (w 0x540a382ad0006 0x10a004c5850052 0x19a00ac0290b86 0x171c0d1844f05d2) (w 0xbc2ad802b015e 0x542dd825d0bb6 0x20c1d283a70752 0x42e484b70132))) (q (q (w 0x1c42e684290006 0xe2c1d98038804b 0xc2423d804f00fa 0x69c06780df01d2) (w 0xa42e68429004a 0x42e4837b05a6 0x30403880030222 0x39436d40258012)) (q (w 0xa400183a501f2 0xbe2f785b08057 0x16ec01785c30125 0xbe00185cd025e) (w 0x169c12281b30ab9 0x942c98029005e 0x842d8402f8b62 0xecc18d81d48043)))))))))) (q (q (w 0x193c30a81a1013e 0xac00a85bb0ab6 0x169c0088245031e 0x164c115802f0042) (w 0x16c400085c9004a 0x603880030052 0x1b6c2258461004d 0x173400180710996)) (w 0x23 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15302402230),(1,1867902),(2,837757501822165033),(3,192),(4,15302402072),(6,122610244370528),(7,1153050712592744550),(8,1026871296132268036),(11,16040050790),(12,1062960025931423840),(13,56523776041555173650997292),(14,106115154387097),(15,13423386765),(17,3837386676579804274711),(20,1867821),(22,9445638276685834993760),(24,8191327260608715497568),(26,70125778116882415158607968),(27,4021845124963602341941),(29,17248559230),(30,905319193217540233),(31,70125113921492577663877265),(35,77380034150460426097049696),(36,9731940396),(37,8117436687776337788972),(38,70124486759219517795139687),(40,12953510014),(42,9445795929611163263020),(45,114911918645344),(46,1153027619761102892),(47,9482617351919885287465),(48,17248010336),(49,141300197212256),(52,1153052360919990368),(53,990912327498293292),(55,972883632652796000),(56,1867872),(57,12953460780),(58,69822948220972),(59,1004420375252033633),(61,4685909876325365489709),(63,14647120164125271072791),(64,98964570153019),(65,1867868),(66,8707732500335140569132),(68,3556974611),(69,247727119315181573),(71,990894183341555753),(72,106113140178984),(75,8560181062994285076582),(77,990902431893364832),(81,9445732885816805957728),(83,110513871634534),(85,12214247460),(88,9445795929613512548454),(89,118210990227558),(92,3837377653436489867269),(93,972895725535322167),(94,819742003801809045),(104,14362337377),(107,119990389093255471486795829),(109,12953190526),(113,70124486763725866671612067),(115,8449514115398290841644),(122,1153027619828457516),(123,1153027619827990572),(127,131400095686697),(130,436898645435326489),(132,38387896309796549945917471),(133,77380070989909778316116064),(134,58337570639881884649578549),(137,9445602263284058947628),(138,31435871735624143372337174),(140,69217755442446662150045798),(144,120957017735189),(149,1044961020786016300),(160,12214247475),(164,8449581673792694001800),(166,571989591960494124),(167,12953329760),(170,106113677860960),(176,8633945524039564083245),(180,463901001209159705),(182,7895963138110584709160),(183,477901376799903096890481385476),(188,12215287927),(191,100066832850989),(199,99517145063468),(201,92362533912621),(202,1044904939383906359),(203,7896026217644439642164),(207,102258138521641),(214,36876074749801035976720409),(218,117659959025761),(220,7895891080516546781208),(221,125905424130092),(222,100067035119783),(224,819750800901554279),(226,837722863045091369),(227,869295336953585705),(230,12953542782),(235,436898645838045225),(238,9445777926757928804396),(239,15906676780),(244,96218744381484),(246,60480052191273),(247,129205167022124),(248,1053937981793255469),(250,72242025639121463295442988),(252,52780517990445),(256,1062946280492531756),(257,1062946280492335148),(258,1062946280089681964),(262,2097204),(265,15906480172),(266,15906725932),(271,12550692908),(272,71335257271255916770066476),(277,106114751733804),(278,69218419556781605782618156),(283,106114751643692),(289,1058442680462499884),(290,869294245227429932),(294,70125113998062017867710609),(307,1031434277172854828),(321,8707894634869057962028),(377,112163609419939),(384,118210990497894),(422,14027399264),(424,14026940512),(442,3800421132487614603289),(446,360328107062009881),(448,119311441272928),(450,119310501748832),(453,119310434631777),(463,140750441865369),(470,14832853088),(471,14832738400),(474,69826908004443),(497,9445732885817342558304),(498,9445732885816805687392),(504,3800475185030400983044),(520,130857454321766),(522,127556637737062),(535,15638241382),(538,15638012006),(539,15637749862),(547,531457195313979417),(549,7181475932),(552,77379812740001846789677214),(555,15302197353),(605,463924643527991334),(638,17248559200),(640,30224768984008544149979140),(643,114911918612576),(654,9445795941159391469737),(657,257520848017082000808675057681),(658,1783474932475453458),(681,217710416576588),(697,3691421734),(715,30240126844950),(729,837757501822681129),(737,12953542817),(748,531478637602889783),(760,3959857188),(761,102266795630628),(768,3959857172),(770,11073413173),(771,56628540227625),(775,1941725),(777,77379960363496781145694330),(779,3911115109377417396240),(780,15905841244),(783,12953542800),(787,753723),(790,972895730502123622),(812,1040492),(815,968384433085423718),(820,69218936178212807294337126),(823,128655344099495),(828,11073445941),(830,56628808704041),(837,1071984269093052518),(843,1523804),(848,1040476),(854,30240126902313),(855,12953510032),(858,1810559),(864,122604070322294),(868,56628540252201),(872,77379960363470937186582646),(878,486445941139087396),(911,3837377657284981891077),(928,794715),(942,454892702174224403),(964,1941631),(966,1941563)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2447921,get4 s2447921 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2447921 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x154a00ac07f0a49 0x173422d803701ae 0xea41d380030996 0x10a40bd86dd00e2) (w 0x82405c40218b9a 0x11841da86170e3e 0x112c08485230022 0x5ec3ae802109b6)) (q (w 0x123c02482208023 0x1abc121816503d2 0x25400581b101c6 0x8ac122818f013a) (w 0xa414680f5055a 0x173415685bb0102 0x17a005c0010006 0x83400480c1074a))) (q (q (w 0x2c2c980010106 0x2c2c984570022 0xc25b85cd0996 0x1c004807106f6) (w 0x2001c3f50003 0x10fc00040098966 0x4617680008017 0x2010c1dd0001)) (q (w 0x77c0004025887a 0xa62018000804f 0x2015c46f0001 0x1004000402f8876) (w 0xde23480008067 0x201cc22d0001 0x52400040438256 0x1261338000808b)))) (q (q (q (w 0x2027c42f0001 0xc28040538cd2 0x3e00780008007 0x202cc1190001) (w 0x39c000405f8506 0x19e0dd800080cb 0x412000c51d0001 0x6e42bf406d8e82)) (q (w 0x1e60b6858a80e3 0x1f62d080bb0b45 0x187c01082df0499 0x7c059866f00ce) (w 0x8ac02f82050402 0x86195843700ce 0x25c0de80730401 0x1fe21a83010166))) (q (q (w 0x10c040c01f0409 0x10c0b385f28087 0xe2c03e804f00e6 0x1f6010806b00fe) (w 0x19bc20a83190071 0x814100801f00d6 0x10dc033822b00be 0xcc208401f8656)) (q (w 0x8140fa8203037a 0x8dc03b83a301e6 0x1e4035808f0276 0x7e195807d003e) (w 0xce2d3806d0b09 0x6a00fc789003e 0x1cc30f82b1017a 0x8403f838b06ce))))) (q (q (q (q (w 0x8ac04240218b86 0x22c0b7403980ce 0x1e42d8814100d7 0x8403881970072) (w 0x8600f839d096e 0x8401cc3a50d2d 0xe9430c8033003e 0x13c0ca401f803e)) (q (w 0x15a010c5a30b42 0x87405a803d008a 0x1a2c18080b30c5a 0x16ea01ec383086a) (w 0x1cc02180458cf2 0x6a02bc021009e 0x59c30f826d010e 0x95402780730086))) (q (q (w 0x15c0a385a70b62 0x6d400f801b807a 0xa417981f080af 0x13c0b082ab055e) (w 0xa6195832901de 0x137c13583a50241 0x51c07785b104aa 0xf401440718996)) (q (w 0x16c403d85ba8053 0x6d4014803d8042 0xa6013801f00ae 0xa401e80710b4d) (w 0x7bc196401f803e 0x8ac02f82010022 0x4610f805300ce 0x19c115808100bd)))) (q (q (q (w 0x164c12a806a8053 0x12dc2d385b10b0a 0x4600f80110052 0x842d8814d0b75) (w 0x85419640118022 0x7c00880218426 0x7c01081b50036 0x43200dc0330023)) (q (w 0x16c412a826b010e 0x169c2d882550326 0x4401e801b0022 0x16ea008c0070012) (w 0x93c0e684950f1a 0x4421b80170076 0x9c03984948037 0x1ab400b804f0076))) (q (q (w 0x4400d85a70b26 0x4600380090b62 0x1c00887890031 0x2c200dc007014e) (w 0x196422c84fd00b6 0x6542d1401f8022 0x7e42dd40218b42 0x10dc00880210092)) (q (w 0x7e003801f0036 0x5e00b8061008d 0x4421b801b003e 0x1cc013849c8037) (w 0xcb200fc4fd069a 0xd3401a800f075e 0x3e21a84fd0136 0x13f403980270da1)))))) (q (q (q (q (q (w 0x440bc84cb009e 0x1c00d85a702fe 0x13c05380168037 0x46003801b0022) (w 0x1cc00bc0270085 0x24008401b809e 0x341d683e28023 0x169c0e285928043)) (q (w 0xab400840298e82 0x132c02c4035800e 0xd425b80110052 0x23c02c8592806b) (w 0x132c25b86a1074a 0xd4008814f055a 0x1c0088051000e 0x4432f80d0806b))) (q (q (w 0x29c01a800f006a 0xab4022801a801f 0x71c048401b8022 0xd400d801104ea) (w 0x2400385a7001e 0x162433e85a2801f 0xfa008c00f0b42 0xabc30f821f0382)) (q (w 0x3c005822b00ce 0xd6364800e8037 0x1b401a801b0b25 0x6e2d885a70b0a) (w 0x17642cb80150549 0xc1f881a902b6 0x1d0404480130752 0x1804313867d088e)))) (q (q (q (w 0x6c2dd85f309a2 0x169c03685b104aa 0xe00784b90b0a 0x9343574013855a) (w 0x164a005c00b051a 0x1d040b3800b03ae 0xc00985bb0be2 0x1622001c0090b4e)) (q (w 0x3c2d0857d02d2 0x169c36485928017 0x4e00780650b62 0x9ac01c80870095) (w 0x4c15685bb04ae 0x132009c1470b4e 0xbc14c8041049e 0x24200ac593001e))) (q (q (w 0x169a00ac01504ea 0x6e00a85b10d5a 0xe6156819f0b4d 0xc009801b002a) (w 0x196400640038012 0xdc01583e5065a 0xd3427e84590c1e 0x362c9814f0032)) (q (w 0x32009c02f003d 0x142d1400d8006 0x70c0a7800b055a 0x16001800d0026) (w 0xe4005c1730155 0xc0068013000a 0x183c30940058012 0xd3427e802f0062))))) (q (q (q (q (w 0x3626583850136 0xd34017802d08a1 0x18c01080630136 0x141c2814f001a) (w 0x18140ea40038006 0xa642d885730342 0x5a002c24f004a 0x8ac006c067004a)) (q (w 0x1401940138006 0x164a002c5a70026 0x169c009c5b1006a 0x1b40064005800a) (w 0x7412785a70b0a 0xa2006c0050006 0x160068005055a 0x132c32c84590da1))) (q (q (w 0x9427e800f0972 0x360028593049e 0x1414d81130021 0x11dc2838498802b) (w 0x13f426584b909d2 0x5e0078073004e 0x13f400681c3002a 0xd040514015800a)) (q (w 0x13ac20383b306fa 0x169426584b909d2 0x1a8400783a50006 0x15f427e8015035a) (w 0x132c00280030b4a 0x56007800d0846 0x3c36480750b59 0x1414d84fd0226)))) (q (q (q (w 0x6600a800d0386 0x13a400dc35100a9 0x9c27e82b70d5e 0x640028016803b) (w 0x53c15685b2802f 0x5cc13481410996 0x340028015002e 0xac400d81ec802b)) (q (w 0x17400885a10c3e 0x3c0e184fd004e 0x50430385b08023 0x12e4008800f003a) (w 0xf8a008c00f0996 0x12e41c086c10d6a 0x3c27e84cb02aa 0x181c25684ba802f))) (q (q (w 0x16840d380170b52 0xe7c00780030b4a 0xe7c0a0401789fa 0x5c0b9826909fa) (w 0x5400680050022 0x126c307810a801b 0x18c06d83510002 0x940a78001849e)) (q (w 0x462c98005001a 0xdd407f80690b51 0x3c2d2857d0b42 0x2c03180f6802b) (w 0x70c031829b002a 0xc002800d0022 0x2005c00d00a2 0x9ea000c155004a))))))) (q (w 0xbe41b981150046 0x4600784210972 0x442d4838100dd 0x16940008589034e) (w 0xe00785a10006 0x3400180010025 0x3402880050016 0x70012)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  intro h3 h14 h28 h30 h33 h42 h56 h58 h60 h62 h64 h94 h95 h106 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u78 := (R (R (R Z3971 u14 14) u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2447921 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1124 u94 94),(R u122 Z2582 122),(R u1 Z6 1)⟩,⟨(R u65 Z415 65),(R (R (R Z1366 u28 28) u31 31) u155 155),(R u120 Z2833 120),(R u65 Z415 65)⟩,⟨(R (R u78 Z703 78) u94 94),Z1799,Z3317,(R (R u78 Z703 78) u94 94)⟩,⟨Z882,Z2256,Z3944,Z882⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u60 Z2655 60),(R u65 Z69 65)⟩,⟨Z496,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u57 Z2920 57),Z496⟩,⟨(R u71 Z749 71),Z1869,Z3424,(R u71 Z749 71)⟩,⟨Z917,(R u101 Z2317 101),Z4017,Z917⟩⟩,⟨⟨Z187,Z1219,(R u120 Z2692 120),Z187⟩,⟨Z546,(R u95 Z1591 95),(R u57 Z3011 57),Z546⟩,⟨Z791,Z2011,Z3613,Z791⟩,⟨(R Z969 u67 67),Z2411,Z4071,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z1251 57),(R u62 Z2770 62),(R u7 Z342 7)⟩,⟨Z597,(R u95 Z1642 95),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z597⟩,⟨(R u65 Z843 65),(R Z2195 u171 171),Z3746,(R u65 Z843 65)⟩,⟨Z1025,Z2482,Z1025,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1135 7),(R Z2615 u179 179),(R u65 Z31 65)⟩,⟨Z443,Z1422,(R u120 Z2841 120),Z443⟩,⟨(R u7 Z714 7),Z1818,Z3324,(R u7 Z714 7)⟩,⟨Z892,(R (R Z2273 u106 106) u124 124),Z3981,Z892⟩⟩,⟨⟨Z157,Z1193,(R u60 Z2662 60),Z157⟩,⟨Z512,(R u95 Z1487 95),(R u57 Z2925 57),Z512⟩,⟨Z765,(R u101 Z1891 101),Z3469,Z765⟩,⟨Z932,(R u62 Z2343 62),Z4026,Z932⟩⟩,⟨⟨(R u78 Z287 78),(R u120 Z1223 120),(R u37 Z2710 37),(R u78 Z287 78)⟩,⟨(R (R Z569 u28 28) u140 140),(R u95 Z1597 95),(R u57 Z3015 57),(R (R Z569 u28 28) u140 140)⟩,⟨(R u78 Z797 78),(R u120 Z2051 120),Z3645,(R u78 Z797 78)⟩,⟨(R Z993 u148 148),Z2427,(R (R Z4132 u42 42) u106 106),(R Z993 u148 148)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u120 Z2780 120),(R u71 Z365 71)⟩,⟨(R u78 Z626 78),Z1728,(R (R (R Z3233 u31 31) u64 64) u191 191),(R u78 Z626 78)⟩,⟨Z865,(R (R Z2220 u105 105) u123 123),Z3757,Z865⟩,⟨Z1050,Z2487,Z1050,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u95 (R u71 Z1163 71) 95),(R (R Z2642 u113 113) u123 123),(R u1 Z38 1)⟩,⟨(R u78 Z467 78),Z1428,(R u120 Z2901 120),(R u78 Z467 78)⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1841 u164 164),Z3351,(R (R Z728 u31 31) u143 143)⟩,⟨Z902,(R u37 Z2281 37),Z3987,Z902⟩⟩,⟨⟨(R Z162 u3 3),(R Z1205 u56 56),Z2676,(R Z162 u3 3)⟩,⟨Z522,(R u95 Z1582 95),(R (R (R u57 Z2929 57) u58 58) u185 185),Z522⟩,⟨Z777,(R u37 Z1911 37),Z3506,Z777⟩,⟨Z945,(R (R Z2376 u106 106) u126 126),(R (R Z4041 u42 42) u106 106),Z945⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1227 120),(R u101 Z2729 101),(R u71 Z320 71)⟩,⟨Z579,(R u95 Z1604 95),(R u62 (R u57 Z3112 57) 62),Z579⟩,⟨Z801,(R u120 Z2057 120),Z3663,Z801⟩,⟨Z1000,(R Z2434 u103 103),(R (R Z4139 u42 42) u106 106),Z1000⟩⟩,⟨⟨Z386,(R u122 Z1329 122),(R u120 Z2792 120),Z386⟩,⟨(R Z651 u69 69),(R (R Z1759 u97 97) u106 106),(R u95 Z3246 95),(R Z651 u69 69)⟩,⟨Z873,Z2230,Z3824,Z873⟩,⟨(R Z1072 u69 69),(R u57 Z2499 57),(R Z1072 u69 69),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1171 71),Z2647,(R u65 Z62 65)⟩,⟨(R u78 Z478 78),Z1437,(R u120 Z2909 120),(R u78 Z478 78)⟩,⟨(R u71 Z742 71),Z1848,Z3388,(R u71 Z742 71)⟩,⟨Z907,(R u37 Z2290 37),Z3994,Z907⟩⟩,⟨⟨Z183,(R u120 Z1212 120),Z2683,Z183⟩,⟨Z531,(R u95 Z1586 95),(R u60 (R u57 Z3001 57) 60),Z531⟩,⟨(R u78 Z785 78),(R u101 Z1937 101),Z3545,(R u78 Z785 78)⟩,⟨Z958,Z2392,Z4053,Z958⟩⟩,⟨⟨Z334,(R u57 Z1244 57),Z2753,Z334⟩,⟨Z593,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u62 Z3166 62),Z593⟩,⟨(R u1 Z814 1),Z2170,Z3670,(R u1 Z814 1)⟩,⟨Z1020,(R (R Z2458 u64 64) u176 176),Z4148,Z1020⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2817,(R u1 Z396 1)⟩,⟨(R u78 Z696 78),Z1773,(R u120 Z3299 120),(R u78 Z696 78)⟩,⟨Z878,(R u60 Z2240 60),Z3868,Z878⟩,⟨Z1083,(R (R Z2562 u58 58) u178 178),Z1083,Z1083⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1126 u94 94),(R Z2590 u113 113),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u65 Z424 65),(R u95 Z1384 95),(R u120 Z2834 120),(R u65 Z424 65)⟩,⟨(R (R u78 Z704 78) u94 94),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3319,(R (R u78 Z704 78) u94 94)⟩,⟨Z884,Z2258,Z3945,Z884⟩⟩,⟨⟨Z87,Z1183,(R u60 Z2656 60),Z87⟩,⟨Z499,(R (R (R Z1471 u30 30) u31 31) u157 157),(R u57 Z2922 57),Z499⟩,⟨(R u95 (R u71 Z751 71) 95),Z1870,Z3443,(R u95 (R u71 Z751 71) 95)⟩,⟨Z919,(R (R Z2325 u105 105) u125 125),Z4018,Z919⟩⟩,⟨⟨(R Z189 u67 67),Z1220,(R Z2697 u124 124),(R Z189 u67 67)⟩,⟨Z547,(R u95 Z1592 95),(R u57 Z3012 57),Z547⟩,⟨Z794,Z2022,Z3632,Z794⟩,⟨Z970,Z2414,Z4072,Z970⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1253 57),(R u62 Z2771 62),(R u7 Z344 7)⟩,⟨Z598,(R Z1658 u94 94),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z598⟩,⟨(R u65 Z849 65),(R (R Z2217 u105 105) u123 123),Z3752,(R u65 Z849 65)⟩,⟨Z1028,Z2484,Z1028,Z1028⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1139 7),(R Z2616 u179 179),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z454,Z1423,Z2843,Z454⟩,⟨(R u7 Z716 7),Z1819,Z3325,(R u7 Z716 7)⟩,⟨Z894,(R (R Z2275 u106 106) u124 124),Z3982,Z894⟩⟩,⟨⟨Z158,Z1194,Z2663,Z158⟩,⟨(R Z514 u3 3),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2926 57),(R Z514 u3 3)⟩,⟨Z768,(R u101 Z1901 101),Z3488,Z768⟩,⟨Z935,(R (R Z2351 u14 14) u42 42),Z4033,Z935⟩⟩,⟨⟨(R u78 Z290 78),(R u120 Z1224 120),(R u37 Z2712 37),(R u78 Z290 78)⟩,⟨(R (R Z571 u28 28) u140 140),(R u95 Z1598 95),(R u62 (R u57 Z3106 57) 62),(R (R Z571 u28 28) u140 140)⟩,⟨(R u78 Z798 78),(R u120 Z2053 120),Z3649,(R u78 Z798 78)⟩,⟨(R (R Z994 u28 28) u148 148),(R Z2430 u103 103),(R (R Z4133 u42 42) u106 106),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u120 Z2783 120),(R u71 Z366 71)⟩,⟨(R u78 Z628 78),(R (R Z1734 u33 33) u42 42),(R (R (R Z3234 u31 31) u64 64) u191 191),(R u78 Z628 78)⟩,⟨Z866,(R (R Z2222 u105 105) u123 123),Z3810,Z866⟩,⟨Z1054,(R u57 Z2490 57),Z1054,Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1165 71),(R Z2643 u113 113),(R u1 Z43 1)⟩,⟨Z469,Z1431,(R u120 Z2906 120),Z469⟩,⟨(R u71 Z733 71),(R Z1842 u164 164),Z3382,(R u71 Z733 71)⟩,⟨Z903,(R u37 Z2284 37),(R (R Z3990 u42 42) u106 106),Z903⟩⟩,⟨⟨Z178,(R Z1206 u56 56),Z2677,Z178⟩,⟨Z525,(R u95 Z1583 95),(R u122 (R u121 Z2981 121) 122),Z525⟩,⟨Z778,(R u37 Z1913 37),Z3517,Z778⟩,⟨Z947,Z2382,Z4042,Z947⟩⟩,⟨⟨(R u71 Z321 71),(R u120 Z1228 120),(R u101 Z2736 101),(R u71 Z321 71)⟩,⟨Z581,Z1606,(R u57 Z3116 57),Z581⟩,⟨Z802,(R Z2059 u103 103),Z3665,Z802⟩,⟨Z1017,Z2435,Z4140,Z1017⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1335 u89 89) u94 94),(R u120 Z2795 120),(R u1 Z389 1)⟩,⟨(R u78 Z680 78),(R (R Z1760 u97 97) u106 106),(R u95 Z3257 95),(R u78 Z680 78)⟩,⟨Z875,(R u60 Z2231 60),Z3825,Z875⟩,⟨(R Z1075 u69 69),(R u57 Z2503 57),(R Z1075 u69 69),(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u95 (R u71 Z1172 71) 95),(R u60 Z2649 60),(R u65 Z64 65)⟩,⟨Z480,(R Z1444 u124 124),(R u120 Z2910 120),Z480⟩,⟨(R u95 (R u71 Z745 71) 95),Z1852,Z3390,(R u95 (R u71 Z745 71) 95)⟩,⟨Z913,(R u37 Z2291 37),(R (R Z4008 u42 42) u106 106),Z913⟩⟩,⟨⟨Z184,Z1213,(R u120 Z2685 120),Z184⟩,⟨Z535,(R u95 Z1588 95),(R u60 (R u57 Z3002 57) 60),Z535⟩,⟨(R u78 Z787 78),(R u101 Z1938 101),Z3546,(R u78 Z787 78)⟩,⟨Z961,Z2401,(R (R Z4056 u42 42) u106 106),Z961⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1245 57),(R u62 Z2758 62),(R u7 Z339 7)⟩,⟨Z594,(R u95 Z1637 95),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z594⟩,⟨(R u1 Z817 1),(R Z2191 u171 171),Z3701,(R u1 Z817 1)⟩,⟨Z1021,(R (R Z2460 u64 64) u176 176),Z4152,Z1021⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1363 u28 28) u31 31) u155 155),Z2824,(R u1 Z398 1)⟩,⟨(R (R u78 Z699 78) u94 94),(R (R (R Z1787 u3 3) u33 33) u39 39),Z3300,(R (R u78 Z699 78) u94 94)⟩,⟨Z879,(R u60 Z2242 60),Z3940,Z879⟩,⟨Z1089,(R (R Z2563 u58 58) u178 178),Z1089,Z1089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1128 u94 94),Z2594,(R u65 Z21 65)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1391 u89 89) u123 123),(R u120 Z2837 120),(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z707 7),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3321,(R u7 Z707 7)⟩,⟨Z887,Z2267,(R (R Z3951 u42 42) u106 106),Z887⟩⟩,⟨⟨Z141,Z1184,Z2657,Z141⟩,⟨Z503,(R (R Z1472 u30 30) u157 157),(R u57 Z2923 57),Z503⟩,⟨Z758,(R u37 Z1885 37),Z3445,Z758⟩,⟨Z922,Z2329,Z4022,Z922⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1221 120),(R u37 Z2703 37),(R Z190 u67 67)⟩,⟨Z551,(R u95 Z1594 95),(R u57 Z3013 57),Z551⟩,⟨(R u78 Z795 78),Z2026,Z3635,(R u78 Z795 78)⟩,⟨Z982,Z2418,Z4078,Z982⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1254 57),(R u62 Z2773 62),(R u71 Z362 71)⟩,⟨Z599,Z1712,Z3211,Z599⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2218 u105 105),Z3753,(R (R Z859 u89 89) u113 113)⟩,⟨Z1032,Z2485,Z1032,Z1032⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1145 7),(R Z2618 u179 179),Z35⟩,⟨(R (R Z462 u14 14) u42 42),Z1425,(R u120 Z2895 120),(R (R Z462 u14 14) u42 42)⟩,⟨(R u7 Z720 7),Z1822,Z3327,(R u7 Z720 7)⟩,⟨Z895,Z2276,Z3983,Z895⟩⟩,⟨⟨Z160,Z1196,(R u60 Z2667 60),Z160⟩,⟨(R Z515 u3 3),(R u95 Z1580 95),(R u57 Z2927 57),(R Z515 u3 3)⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3501,Z775⟩,⟨(R Z938 u3 3),(R u78 Z2359 78),Z4034,(R Z938 u3 3)⟩⟩,⟨⟨(R u78 Z293 78),Z1225,(R u37 Z2714 37),(R u78 Z293 78)⟩,⟨(R (R Z572 u28 28) u140 140),(R u95 Z1600 95),(R u62 (R u57 Z3110 57) 62),(R (R Z572 u28 28) u140 140)⟩,⟨(R u78 Z799 78),(R u120 Z2054 120),Z3651,(R u78 Z799 78)⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2432 u103 103),(R (R Z4134 u42 42) u106 106),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2786,(R u71 Z369 71)⟩,⟨(R u78 Z631 78),Z1750,(R (R (R Z3235 u31 31) u64 64) u191 191),(R u78 Z631 78)⟩,⟨Z868,Z2223,Z3820,Z868⟩,⟨Z1056,(R u57 Z2493 57),Z1056,Z1056⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1167 71),(R (R Z2644 u113 113) u123 123),(R u1 Z44 1)⟩,⟨(R u78 Z472 78),Z1432,(R u120 Z2907 120),(R u78 Z472 78)⟩,⟨(R u71 Z736 71),(R Z1843 u164 164),Z3384,(R u71 Z736 71)⟩,⟨Z904,(R u37 Z2285 37),Z3991,Z904⟩⟩,⟨⟨Z179,Z1209,(R u120 Z2679 120),Z179⟩,⟨Z526,(R u95 Z1584 95),(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126),Z526⟩,⟨(R Z779 u14 14),(R u101 Z1933 101),Z3519,(R Z779 u14 14)⟩,⟨Z948,Z2385,Z4043,Z948⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),(R u101 Z2742 101),(R u71 Z330 71)⟩,⟨Z588,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z3117 57),Z588⟩,⟨Z803,(R u57 Z2080 57),Z3666,Z803⟩,⟨Z1018,Z2439,Z4141,Z1018⟩⟩,⟨⟨(R u1 Z392 1),Z1341,(R Z2804 u126 126),(R u1 Z392 1)⟩,⟨(R u78 Z687 78),(R (R Z1763 u97 97) u106 106),(R (R Z3258 u123 123) u125 125),(R u78 Z687 78)⟩,⟨Z876,Z2232,Z3854,Z876⟩,⟨Z1076,Z2541,Z1076,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1174 71),Z2650,(R u65 Z66 65)⟩,⟨(R u78 Z483 78),(R Z1445 u124 124),(R u120 Z2911 120),(R u78 Z483 78)⟩,⟨(R u71 Z746 71),Z1867,Z3412,(R u71 Z746 71)⟩,⟨Z914,(R u101 Z2304 101),Z4009,Z914⟩⟩,⟨⟨Z185,(R u120 Z1215 120),(R u120 Z2686 120),Z185⟩,⟨(R Z540 u67 67),(R u95 Z1589 95),(R u60 (R u57 Z3003 57) 60),(R Z540 u67 67)⟩,⟨(R u78 Z788 78),(R u101 Z1939 101),Z3547,(R u78 Z788 78)⟩,⟨(R Z964 u67 67),(R Z2404 u39 39),Z4064,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1248 57),Z2760,(R u7 Z340 7)⟩,⟨Z595,(R u95 Z1638 95),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z595⟩,⟨(R u1 Z825 1),(R Z2193 u171 171),Z3703,(R u1 Z825 1)⟩,⟨Z1022,(R (R Z2461 u64 64) u176 176),Z1022,Z1022⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2829 u39 39) u56 56),(R u1 Z401 1)⟩,⟨(R (R u78 Z701 78) u94 94),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z3310 120),(R (R u78 Z701 78) u94 94)⟩,⟨Z880,(R u60 Z2243 60),Z3942,Z880⟩,⟨Z1121,(R (R Z2565 u58 58) u178 178),Z1121,Z1121⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1132 7),Z2613,(R u65 Z22 65)⟩,⟨Z440,Z1421,(R u120 Z2839 120),Z440⟩,⟨(R u7 Z710 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3322,(R u7 Z710 7)⟩,⟨Z891,(R (R Z2270 u106 106) u124 124),Z3952,Z891⟩⟩,⟨⟨Z155,Z1187,(R u60 Z2661 60),Z155⟩,⟨Z509,(R (R Z1473 u31 31) u157 157),(R u57 Z2924 57),Z509⟩,⟨Z764,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3449,Z764⟩,⟨Z926,(R u62 Z2332 62),(R (R Z4025 u42 42) u106 106),Z926⟩⟩,⟨⟨Z285,Z1222,(R u37 Z2706 37),Z285⟩,⟨Z557,(R u95 Z1595 95),(R u57 Z3014 57),Z557⟩,⟨(R u78 Z796 78),Z2029,Z3644,(R u78 Z796 78)⟩,⟨(R (R Z992 u28 28) u148 148),Z2420,(R (R Z4105 u42 42) u106 106),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z364 71),Z1288,(R Z2776 u56 56),(R u71 Z364 71)⟩,⟨(R (R Z621 u5 5) u14 14),Z1724,(R (R Z3232 u64 64) u191 191),(R (R Z621 u5 5) u14 14)⟩,⟨Z864,(R (R Z2219 u105 105) u123 123),Z3756,Z864⟩,⟨(R Z1046 u5 5),Z2486,(R Z1046 u5 5),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1148 7),(R (R Z2641 u113 113) u123 123),(R u1 Z37 1)⟩,⟨(R (R Z465 u14 14) u42 42),Z1426,(R u120 Z2896 120),(R (R Z465 u14 14) u42 42)⟩,⟨(R u7 Z723 7),(R Z1839 u164 164),Z3328,(R u7 Z723 7)⟩,⟨Z901,(R u37 Z2278 37),Z3984,Z901⟩⟩,⟨⟨Z161,Z1199,(R u120 Z2674 120),Z161⟩,⟨Z520,(R u95 Z1581 95),(R u57 Z2928 57),Z520⟩,⟨Z776,(R u37 Z1910 37),Z3505,Z776⟩,⟨(R Z940 u3 3),(R u78 Z2370 78),Z4038,(R Z940 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u120 Z1226 120),(R u37 Z2716 37),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z573,(R u95 Z1603 95),(R u62 (R u57 Z3111 57) 62),Z573⟩,⟨(R u78 Z800 78),(R u120 Z2056 120),Z3661,(R u78 Z800 78)⟩,⟨(R (R Z996 u28 28) u148 148),(R Z2433 u103 103),(R (R Z4135 u42 42) u106 106),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u120 Z2791 120),(R u71 Z370 71)⟩,⟨(R u78 Z635 78),Z1754,(R (R (R Z3236 u31 31) u64 64) u191 191),(R u78 Z635 78)⟩,⟨Z869,(R u60 Z2229 60),Z3821,Z869⟩,⟨Z1058,(R u57 Z2497 57),Z1058,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u95 (R u71 Z1169 71) 95),(R (R Z2646 u113 113) u123 123),(R u1 Z45 1)⟩,⟨(R u78 Z477 78),Z1434,(R u120 Z2908 120),(R u78 Z477 78)⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1844 u164 164),Z3385,(R u95 (R u71 Z739 71) 95)⟩,⟨Z906,(R u37 Z2287 37),Z3992,Z906⟩⟩,⟨⟨Z181,Z1210,(R u120 Z2680 120),Z181⟩,⟨Z529,(R u95 Z1585 95),(R u60 (R u57 Z3000 57) 60),Z529⟩,⟨(R Z780 u14 14),(R u101 Z1934 101),Z3524,(R Z780 u14 14)⟩,⟨Z952,Z2388,Z4049,Z952⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1242 57),(R (R Z2748 u113 113) u125 125),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z591,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R u57 Z3118 57),Z591⟩,⟨Z804,(R (R Z2086 u33 33) u42 42),Z3668,Z804⟩,⟨Z1019,(R (R Z2456 u64 64) u176 176),Z4142,Z1019⟩⟩,⟨⟨(R u1 Z395 1),Z1355,Z2806,(R u1 Z395 1)⟩,⟨(R u78 Z689 78),Z1765,(R u120 Z3298 120),(R u78 Z689 78)⟩,⟨Z877,(R u60 Z2233 60),Z3866,Z877⟩,⟨Z1080,Z2548,Z1080,Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u95 (R u71 Z1175 71) 95),Z2651,(R u65 Z68 65)⟩,⟨Z493,(R (R (R Z1469 u30 30) u31 31) u157 157),(R u57 Z2919 57),Z493⟩,⟨(R u95 (R u71 Z748 71) 95),Z1868,Z3420,(R u95 (R u71 Z748 71) 95)⟩,⟨Z915,(R u101 Z2311 101),Z4011,Z915⟩⟩,⟨⟨Z186,(R u120 Z1217 120),Z2689,Z186⟩,⟨(R Z545 u67 67),(R u95 Z1590 95),(R u57 Z3010 57),(R Z545 u67 67)⟩,⟨Z790,(R u101 Z1940 101),Z3550,Z790⟩,⟨(R Z966 u67 67),(R Z2408 u39 39),(R (R Z4070 u42 42) u106 106),(R Z966 u67 67)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1250 57),(R u62 Z2762 62),(R u7 Z341 7)⟩,⟨Z596,(R u95 Z1639 95),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z596⟩,⟨(R u65 Z840 65),(R Z2194 u171 171),Z3706,(R u65 Z840 65)⟩,⟨Z1023,Z2468,Z1023,Z1023⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1365 u28 28) u155 155),(R (R Z2830 u39 39) u56 56),(R u1 Z402 1)⟩,⟨(R (R u78 Z702 78) u94 94),(R (R (R Z1791 u3 3) u33 33) u39 39),(R (R Z3313 u124 124) u126 126),(R (R u78 Z702 78) u94 94)⟩,⟨Z881,Z2254,Z3943,Z881⟩,⟨(R Z1123 u94 94),(R (R Z2567 u58 58) u178 178),(R Z1123 u94 94),(R Z1123 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
