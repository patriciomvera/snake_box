import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2475657 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228259887) (lf 1777817) (lf 2072701)) (node (lf 14027071633) (lf 106115288719529) (lf 14967070879) (lf 3195211)) (node (lf 10805813403) (lf 35738289045536) (lf 128108608659625) (lf 105563585773596)) (node (lf 15235080355) (lf 15906513101) (lf 129757943038128) (lf 126456722931776))) (node (node (lf 188423) (lf 35737416622125) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 10470228114) (lf 12953542813) (lf 1013431976714764496) (lf 3219847)) (node (lf 12819112095) (lf 1859779) (lf 16846282987) (lf 11274936360)) (node (lf 100616656707747) (lf 15101206733) (lf 2023635) (lf 14228774996))) (node (node (lf 11342585993) (lf 11879686289) (lf 123709890978005) (lf 3227913)) (node (lf 6715326495144419672198) (lf 35738356244527) (lf 59930430972003) (lf 1695879)) (node (lf 53330676293661) (lf 13356277897) (lf 16980484325) (lf 125355869110316)) (node (lf 57177826205734) (lf 14698569875) (lf 974903) (lf 126458870415456))) (node (node (lf 1433745) (lf 34638307581975) (lf 8265136760400524181660) (lf 3260711)) (node (lf 7969822190145161576584) (lf 140200686117047) (lf 4353900032388126785574) (lf 102264782405656)) (node (lf 123708011454621) (lf 1679555) (lf 16040911023) (lf 13087752250)) (node (lf 129205167038635) (lf 999917878626533526) (lf 8389615723) (lf 129205167038635)))) (node (node (node (lf 286739) (lf 11879702699) (lf 15101272217) (lf 68727664902236)) (node (lf 1812127763) (lf 105565532897432) (lf 53332690051161) (lf 3195219)) (node (lf 1810589) (lf 12953526449) (lf 1908965) (lf 116558702215196)) (node (lf 15369347235) (lf 15906611405) (lf 974899) (lf 14227767363))) (node (node (lf 1237127) (lf 35737416605713) (lf 68725718605909) (lf 1148555360443678942)) (node (lf 30238247673875) (lf 16980074653) (lf 1013431976446263456) (lf 11274616839)) (node (lf 14966579355) (lf 11953868503918561476612) (lf 68726792478821) (lf 125355600674856)) (node (lf 127005875314855) (lf 1843409) (lf 2056371) (lf 15435874383))) (node (node (lf 9887797121270329483268) (lf 12953460881) (lf 121510733455517) (lf 3244303)) (node (lf 17593863946248) (lf 35738356211743) (lf 57181383442500) (lf 15033491552)) (node (lf 87046200935750735069642768) (lf 1044953874766020804) (lf 16980484269) (lf 102266795671606)) (node (lf 12416524455) (lf 51133264076869) (lf 17114783975) (lf 138553766936676))) (node (node (lf 927837191354318982) (lf 531458844581576726) (lf 9298167940976408625308) (lf 3178801)) (node (lf 10404368998033204142098) (lf 105015911309471) (lf 9076870068535266394278) (lf 10201194520)) (node (lf 123708011454609) (lf 1925327) (lf 140203773485231) (lf 123157785346106)) (node (lf 1053944578930204834) (lf 1108007568218308758) (lf 8523833435) (lf 1053944578930204834)))) (node (node (node (lf 1335443) (lf 11745452199) (lf 6376087579) (lf 1139548161054703836)) (node (lf 1728659) (lf 34638576050203) (lf 436900847076114464) (lf 3211615)) (node (lf 4228128799) (lf 1597507) (lf 1925227) (lf 138548935098396)) (node (lf 15302230184) (lf 647239) (lf 549504032302579762) (lf 15301640259))) (node (node (lf 13745036271621) (lf 11879702701) (lf 53332555767837) (lf 1148553160883421374)) (node (lf 100615582834835) (lf 16979959965) (lf 7181475939) (lf 12214255623)) (node (lf 8191210140627843104918) (lf 15369674949) (lf 59930162339885) (lf 100067101294636)) (node (lf 127005875364007) (lf 1728595) (lf 9224480056518695862450) (lf 17046683727))) (node (node (lf 253969) (lf 3959873587) (lf 123709890928797) (lf 3227927)) (node (lf 10805780631) (lf 69823216705591) (lf 134706081079493) (lf 15436144742)) (node (lf 106113677910169) (lf 1044953874766020744) (lf 9298226494919463764140) (lf 13893025846)) (node (lf 11879653513) (lf 50583441154116) (lf 16577781943) (lf 139654889193596))) (node (node (lf 5435957257) (lf 105015642742935) (lf 12913288357382577569822) (lf 3277119)) (node (lf 120409073885339) (lf 140200551833775) (lf 9076870067985174806694) (lf 125354526933016)) (node (lf 1335331) (lf 1053962173398220994) (lf 16040960209) (lf 139650460008506)) (node (lf 59376849494028) (lf 5973385241) (lf 16980599019) (lf 59376849494028)))) (node (node (node (lf 872488965) (lf 16040583343) (lf 14832853203) (lf 572024230804963390)) (node (lf 10537345171) (lf 12819325099) (lf 123710025212113) (lf 3285391)) (node (lf 6375596055) (lf 811075) (lf 7449960491) (lf 102265856147496)) (node (lf 56628540153895) (lf 1695943) (lf 2007251) (lf 16912449603))) (node (node (lf 9739988966106397196292) (lf 106114751766697) (lf 51132995575837) (lf 3227907)) (node (lf 12282175639) (lf 138550948757660) (lf 15772475619) (lf 12886007872)) (node (lf 53330676293663) (lf 1468216364241534982) (lf 16980484331) (lf 13087637548)) (node (lf 1384489) (lf 14698586323) (lf 138554908639444) (lf 126458065109076))) (node (node (lf 647215) (lf 12550824099) (lf 139103053717709) (lf 3178785)) (node (lf 10805780617) (lf 106115691405495) (lf 1892455) (lf 85772107743256)) (node (lf 106113677893785) (lf 876623) (lf 16040943847) (lf 126456051843126)) (node (lf 58827831877675) (lf 9003002018649834406084) (lf 7919698008) (lf 58827831877675))) (node (node (lf 10805715081) (lf 9076653869361651925142) (lf 17114603743) (lf 3342661)) (node (lf 1286173) (lf 1581121) (lf 7047274537) (lf 92369446043676)) (node (lf 1466531) (lf 7315628109) (lf 130857723297968) (lf 13893107776)) (node (lf 1450157) (lf 1777877) (lf 17114816731) (lf 1450157))))) (node (node (node (node (lf 155653) (lf 7449485359) (lf 15101272277) (lf 68727664902236)) (node (lf 14027202705) (lf 106115288719513) (lf 17114587295) (lf 3244363)) (node (lf 14832345243) (lf 4362469408) (lf 1908967) (lf 13087506460)) (node (lf 15235113123) (lf 14832738501) (lf 1007735) (lf 138551351017536))) (node (node (lf 319495) (lf 35737416622121) (lf 1810525) (lf 140204578693311)) (node (lf 14228357266) (lf 16980123835) (lf 8302034753247350751392) (lf 10200743943)) (node (lf 14966595743) (lf 1613893) (lf 16040943787) (lf 13892911144)) (node (lf 127004935774371) (lf 1712333) (lf 2023603) (lf 15033172047))) (node (node (lf 11342651529) (lf 106114751733905) (lf 139103322218715) (lf 3326221)) (node (lf 1253401) (lf 35738356244511) (lf 59930430971973) (lf 14227767303)) (node (lf 35736342700049) (lf 14564335815) (lf 15906676941) (lf 126455380754476)) (node (lf 57177356419080) (lf 1744981) (lf 8523800679) (lf 138553498501216))) (node (node (lf 1302663) (lf 65424633159703) (lf 9298167940976811344028) (lf 3326247)) (node (lf 1269787) (lf 140200686117039) (lf 131407277777063) (lf 105563317338136)) (node (lf 106113677861009) (lf 1794253) (lf 17114718383) (lf 12482895930)) (node (lf 129205167022243) (lf 1108007568621060246) (lf 8389615707) (lf 129205167022243)))) (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 6376104027) (lf 8389492828)) (node (lf 1237139) (lf 101717040758936) (lf 53332555800609) (lf 3211609)) (node (lf 1302559) (lf 12953526433) (lf 15638241449) (lf 123155772080156)) (node (lf 15369347241) (lf 14832738445) (lf 1007715) (lf 14228676692))) (node (node (lf 1368199) (lf 11215841098488869093392) (lf 68725718605853) (lf 1148555360443678910)) (node (lf 84022336846697872777953286) (lf 12953428125) (lf 1013430876934635680) (lf 11275395112)) (node (lf 12819095703) (lf 11953940561512599404548) (lf 68726792478765) (lf 126455112319016)) (node (lf 100617059360931) (lf 15101206673) (lf 1859795) (lf 15436734566))) (node (node (lf 95118293082253) (lf 7084346957107568115856) (lf 139103053766813) (lf 3260687)) (node (lf 48380659310614) (lf 69823350956087) (lf 59380406698052) (lf 15301640199)) (node (lf 88521357631641) (lf 972891882010476680) (lf 15906480301) (lf 105565330604086)) (node (lf 15637749927) (lf 50583441154130) (lf 2089207) (lf 139653278580836))) (node (node (lf 1187857) (lf 531454995955236886) (lf 1826911) (lf 3211569)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 8781695141208057757862) (lf 13892780056)) (node (lf 7084274890716363292816) (lf 1794243) (lf 140203773452463) (lf 125356808634426)) (node (lf 1417261) (lf 1777753) (lf 8523833403) (lf 1417261)))) (node (node (node (lf 1597587) (lf 16040452267) (lf 6107586587) (lf 2089087)) (node (lf 10403111059) (lf 549473243359494186) (lf 436900846807679008) (lf 3178861)) (node (lf 6375612447) (lf 565315) (lf 7449976939) (lf 139648446742556)) (node (lf 1368103) (lf 778319) (lf 2023669) (lf 15302418532))) (node (node (lf 22541129293829) (lf 106114751783081) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 10268893331) (lf 105565599924380) (lf 15504023779) (lf 12214919222)) (node (lf 1318945) (lf 125908377247941) (lf 68726792233005) (lf 102266124582956)) (node (lf 6715398561535624495238) (lf 6107603027) (lf 16980549861) (lf 17047347326))) (node (node (lf 385041) (lf 12550856883) (lf 139103322218701) (lf 3277079)) (node (lf 12416393367) (lf 69823216705567) (lf 15906676933) (lf 16912449543)) (node (lf 123705863954585) (lf 1044953874766004360) (lf 1957999) (lf 116560447045686)) (node (lf 8560118009301034123400) (lf 14832804051) (lf 2023607) (lf 8560118009301034123400))) (node (node (lf 3288604689) (lf 135802505322647) (lf 15101321435) (lf 3326271)) (node (lf 120409073868947) (lf 140200551833759) (lf 1908841) (lf 126454038577176)) (node (lf 2886000675) (lf 1679437) (lf 16040960177) (lf 12885450816)) (node (lf 11879686315) (lf 6510288921) (lf 16980599003) (lf 11879686315)))) (node (node (node (lf 4630585349) (lf 8781505959783715651750) (lf 16846135515) (lf 572024230268092478)) (node (lf 14295441555) (lf 12819325083) (lf 123710025212065) (lf 3342703)) (node (lf 6375858207) (lf 1614019) (lf 16040960235) (lf 105564391079976)) (node (lf 56628540203047) (lf 1827023) (lf 2007219) (lf 16913031292))) (node (node (lf 9740061023700435124228) (lf 11879686313) (lf 68725718556701) (lf 3285391)) (node (lf 10671546515) (lf 138551351410844) (lf 15504007331) (lf 1105987)) (node (lf 35736342732825) (lf 1892551) (lf 15906726061) (lf 13892943916)) (node (lf 57727649128487) (lf 14295916691) (lf 2023543) (lf 138552693194836))) (node (node (lf 9961593105864873607174) (lf 12550824083) (lf 139103053717661) (lf 3277089)) (node (lf 12416458905) (lf 140200686117051) (lf 61029942616103) (lf 92369177608216)) (node (lf 123705863938201) (lf 876635) (lf 17114718443) (lf 138550679928886)) (node (lf 10994736874783114616866) (lf 14967005383) (lf 852056) (lf 10994736874783114616866))) (node (node (lf 11879456905) (lf 9076626847213796245654) (lf 15101321375) (lf 3211591)) (node (lf 17594132414476) (lf 35738289045536) (lf 7047258153) (lf 94568469331996)) (node (lf 1859747) (lf 7315496973) (lf 1071986469257216176) (lf 116561118134336)) (node (lf 1941677) (lf 14564368537) (lf 17114816699) (lf 1941677))))) (node (node (node (node (lf 286725) (lf 7449468967) (lf 123709622493337) (lf 8389607532)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 9371954918371161129118) (lf 3260747)) (node (lf 1319069) (lf 12953575609) (lf 15638257833) (lf 10469629980)) (node (lf 11611218083) (lf 15906480325) (lf 974947) (lf 139650862661696))) (node (node (lf 581639) (lf 35737416605737) (lf 53332555817045) (lf 140204310388959)) (node (lf 14228357272) (lf 12550774941) (lf 1013431976714764448) (lf 10201653272)) (node (lf 10671579287) (lf 55531042021381) (lf 9224444023324234498218) (lf 116559507521576)) (node (lf 100617059377319) (lf 123709085556881) (lf 2056419) (lf 15301640271))) (node (node (lf 756688309946753158) (lf 12953460905) (lf 123709890977949) (lf 3162383)) (node (lf 48930482233367) (lf 69823350956091) (lf 486445941139456068) (lf 14228185172)) (node (lf 53330676293657) (lf 15638077639) (lf 15906676909) (lf 138550008840236)) (node (lf 57177826205704) (lf 51133264076883) (lf 8523800631) (lf 139653010145376))) (node (node (lf 1433735) (lf 279253416822489110) (lf 9298167940976811278492) (lf 3195179)) (node (lf 32437673631771) (lf 140200686117023) (lf 131407143297191) (lf 10201096216)) (node (lf 123705863905425) (lf 1925325) (lf 140203773485287) (lf 13893058618)) (node (lf 837765199746654370) (lf 1108004269683425430) (lf 8389615675) (lf 837765199746654370)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 6241869907) (lf 16980599021)) (node (lf 1269907) (lf 105565532782744) (lf 436900847076180048) (lf 3227993)) (node (lf 2214846491) (lf 12953460897) (lf 15638241449) (lf 125354795368476)) (node (lf 11544101026) (lf 8707854109071898083468) (lf 1007699) (lf 15033172035))) (node (node (lf 1630343) (lf 97318524526761) (lf 53332555767885) (lf 1148555360443547838)) (node (lf 10256524826167014998022) (lf 16980123821) (lf 1859683) (lf 11543085063)) (node (lf 14966579351) (lf 14295867589) (lf 68726792429645) (lf 138549740404776)) (node (lf 127005338427555) (lf 1712273) (lf 1859763) (lf 16912449615))) (node (node (lf 94568470151309) (lf 450611) (lf 123709890928845) (lf 3326223)) (node (lf 48380189523976) (lf 69823350956079) (lf 59380608049220) (lf 15301927012)) (node (lf 106113677910173) (lf 1044949476048404616) (lf 139104127590605) (lf 13087719478)) (node (lf 128105521160359) (lf 48384216547396) (lf 17114783927) (lf 138553901154406))) (node (node (lf 2214731785) (lf 531458844581478422) (lf 69825498701855) (lf 3260721)) (node (lf 102815008792731) (lf 140200551866543) (lf 9076843046387410583718) (lf 116558433779736)) (node (lf 8264866511433774596240) (lf 1925315) (lf 9372022478413690945710) (lf 126456320278586)) (node (lf 59926403964941) (lf 6510288981) (lf 8255135803) (lf 59926403964941)))) (node (node (node (lf 1597603) (lf 12819226791) (lf 8255135771) (lf 572024230805094494)) (node (lf 12013723795) (lf 549473243359494170) (lf 436899747296051232) (lf 3211631)) (node (lf 2080595991) (lf 581699) (lf 7315742819) (lf 94569274638376)) (node (lf 30239724216359) (lf 909391) (lf 2056437) (lf 15435874371))) (node (node (lf 22541666164741) (lf 11879702697) (lf 68725987057693) (lf 3187075)) (node (lf 100615985504407) (lf 138551351525548) (lf 15772459235) (lf 12482723847)) (node (lf 35736342749213) (lf 1026937276964839618) (lf 13429720636300764741676) (lf 105564659515436)) (node (lf 8486285992611741450374) (lf 12470404363979179180050) (lf 16980549845) (lf 123159530176596))) (node (node (lf 647185) (lf 12282388643) (lf 123709890863261) (lf 3326231)) (node (lf 88520954929289) (lf 69823216672799) (lf 16443547845) (lf 16912539772)) (node (lf 123708011454623) (lf 647245) (lf 69826438291503) (lf 123157516910646)) (node (lf 32438747504683) (lf 14832836821) (lf 966760) (lf 32438747504683))) (node (node (lf 5436219409) (lf 7010591510958326464662) (lf 140202833862875) (lf 3350935)) (node (lf 837756402579759250) (lf 7084410014100092207262) (lf 7047274597) (lf 138548666662936)) (node (lf 1368227) (lf 6241755205) (lf 15906513073) (lf 13087801408)) (node (lf 1417387) (lf 1549291054346960920) (lf 16980598971) (lf 1417387)))) (node (node (node (lf 37384200716293) (lf 1450033) (lf 14832853147) (lf 572022031244836926)) (node (lf 14295474323) (lf 9224227823600260169882) (lf 123710025113761) (lf 3252619)) (node (lf 10805829787) (lf 1630403) (lf 15906726059) (lf 11274838056)) (node (lf 88858040197222780681601030) (lf 1958095) (lf 2056439) (lf 17047249022))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 68725718491165) (lf 3350935)) (node (lf 12282159251) (lf 1564735) (lf 15772442787) (lf 1597575)) (node (lf 53328528777241) (lf 14027382981) (lf 139104127639781) (lf 116559775957036)) (node (lf 57727649128457) (lf 1794259) (lf 1040503) (lf 139652204838996))) (node (node (lf 1187975) (lf 837769598262853778) (lf 139103053652125) (lf 3211559)) (node (lf 12416393353) (lf 106115691372719) (lf 4353927054535982596166) (lf 94568200896536)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 16040943791) (lf 139650191573046)) (node (lf 10994736881380318601250) (lf 16577716423) (lf 2056315) (lf 10994736881380318601250))) (node (node (lf 14026940553) (lf 9076653869361651826838) (lf 140202833862815) (lf 3342663)) (node (lf 50579682598938) (lf 4362584112) (lf 15638257893) (lf 100066027552796)) (node (lf 11476983971) (lf 14027432133) (lf 130857723101360) (lf 123158187999296)) (node (lf 3288719403) (lf 1843417) (lf 16846250171) (lf 3288719403))))) (node (node (node (node (lf 548869) (lf 7449600047) (lf 14564368537) (lf 8389607516)) (node (lf 1204243) (lf 106115288604825) (lf 1843297) (lf 3342667)) (node (lf 1286285) (lf 12953575585) (lf 15638257833) (lf 13892812828)) (node (lf 15369314467) (lf 13758931085) (lf 974931) (lf 1597519))) (node (node (lf 1122439) (lf 26941055115281) (lf 68725987057755) (lf 140203773386943)) (node (lf 1237015) (lf 16980074669) (lf 1013431976714698912) (lf 10470088732)) (node (lf 12819095707) (lf 11953940565911115702338) (lf 1941613) (lf 123156577386536)) (node (lf 127005338443943) (lf 14027432081) (lf 2056403) (lf 15302516836))) (node (node (lf 1155085) (lf 11879653521) (lf 139103053766869) (lf 3211535)) (node (lf 48929945346057) (lf 35738356211759) (lf 59380608049250) (lf 15033171975)) (node (lf 53330676293649) (lf 14564237449) (lf 16980484301) (lf 139649520484396)) (node (lf 11879653543) (lf 48933972369477) (lf 7986798647) (lf 126459138850916))) (node (node (lf 1433759) (lf 531458844581576742) (lf 9298154428528259072156) (lf 3326251)) (node (lf 50031738724379) (lf 105015911309487) (lf 9076870068535266394310) (lf 13087473688)) (node (lf 123708011454617) (lf 1794255) (lf 131407411994799) (lf 116560715481146)) (node (lf 1053937981860438178) (lf 1108007568620961942) (lf 8523833451) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 16040468655) (lf 6241869851) (lf 16980549869)) (node (lf 1466515) (lf 1531963) (lf 436900847076180000) (lf 3277149)) (node (lf 2214846487) (lf 869299194036617376) (lf 1908905) (lf 126454307012636)) (node (lf 15302230178) (lf 663631) (lf 1007667) (lf 15033983072))) (node (node (lf 1122313) (lf 106114751783085) (lf 68725987057749) (lf 1148555359906676926)) (node (lf 10256632915856606773254) (lf 16980123805) (lf 6913040483) (lf 11543830572)) (node (lf 14966841503) (lf 15369609413) (lf 68726792429613) (lf 139649252048936)) (node (lf 127005875298467) (lf 15101206673) (lf 1728691) (lf 16913129596))) (node (node (lf 112161730035853) (lf 483379) (lf 139103322218709) (lf 3211543)) (node (lf 48380659310600) (lf 69823350956063) (lf 15369789637) (lf 15435874311)) (node (lf 123705863954589) (lf 1044953874094915720) (lf 139104127393965) (lf 12214460470)) (node (lf 12416589993) (lf 50583239802948) (lf 2023655) (lf 139653412798566))) (node (node (lf 3288473609) (lf 100617327796375) (lf 12913153249393756454942) (lf 3326257)) (node (lf 120407194837147) (lf 140200551866527) (lf 9076870068535266164902) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 1925339) (lf 16040960233) (lf 138550948364346)) (node (lf 26391299309580) (lf 53332287332377) (lf 17114833147) (lf 26391299309580)))) (node (node (node (lf 106663500726406) (lf 16040452263) (lf 14967087323) (lf 572024230805094462)) (node (lf 12013756563) (lf 549471593488007194) (lf 123710025212121) (lf 3244399)) (node (lf 4228112407) (lf 680003) (lf 7315742763) (lf 100066832859176)) (node (lf 56628003282983) (lf 1712335) (lf 2007267) (lf 15436636262))) (node (node (lf 22541666230281) (lf 12953460911) (lf 68725718556749) (lf 3219847)) (node (lf 10671562903) (lf 138551351525532) (lf 15369789603) (lf 12483354682)) (node (lf 35736342749209) (lf 1630279) (lf 15906726117) (lf 11543273516)) (node (lf 8486322024707295297670) (lf 1745107) (lf 16443547861) (lf 125358553464916))) (node (node (lf 647199) (lf 12282388627) (lf 139103322218653) (lf 3195163)) (node (lf 101715631349911) (lf 96114251522628260181950494) (lf 9003074085041039229124) (lf 17046757502)) (node (lf 88521223381137) (lf 745551) (lf 13503516619794991923246) (lf 125356540198966)) (node (lf 32438613270563) (lf 14832804037) (lf 966744) (lf 32438613270563))) (node (node (lf 10805715085) (lf 9076653869361651925158) (lf 123710025195679) (lf 3178821)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 57731273498665) (lf 139648178307096)) (node (lf 1400995) (lf 7315497029) (lf 130857723298000) (lf 12885549120)) (node (lf 15906218155) (lf 15101272277) (lf 17114816747) (lf 15906218155)))) (node (node (node (lf 73735) (lf 26941189365801) (lf 14967070875) (lf 4686022498755334094910)) (node (lf 14295474329) (lf 12953542829) (lf 123709890961617) (lf 3187075)) (node (lf 10805829783) (lf 1728707) (lf 16040943843) (lf 13087604776)) (node (lf 88859811084653856798556166) (lf 1712209) (lf 2023651) (lf 14227767375))) (node (node (lf 10268844169) (lf 12953460909) (lf 105180088500219139439820828) (lf 3178761)) (node (lf 12282224791) (lf 35738356244535) (lf 1876069) (lf 1105999)) (node (lf 35736342732817) (lf 15637995717) (lf 139104127639725) (lf 123156845821996)) (node (lf 26391030841352) (lf 1728659) (lf 974951) (lf 125359358771296))) (node (node (lf 1302673) (lf 1499191) (lf 9298167940976811344076) (lf 3227943)) (node (lf 14563877001) (lf 106115691372703) (lf 4353927054535982596134) (lf 100065759117336)) (node (lf 123705863938193) (lf 1695949) (lf 17114718439) (lf 105565599039546)) (node (lf 102815948431523) (lf 1108007568621060294) (lf 8523849851) (lf 102815948431523))) (node (node (lf 11879587985) (lf 9076653868811560468630) (lf 17114587355) (lf 3162443)) (node (lf 50579682598924) (lf 4362584096) (lf 15638257893) (lf 102265050841116)) (node (lf 12013854883) (lf 14832771277) (lf 130857454665904) (lf 125357211287616)) (node (lf 3288719399) (lf 15101272217) (lf 16846119099) (lf 3288719399))))))
set_option maxRecDepth 524288 in
private def p2475657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29c07181290dd61a9433082810dbe17041268267057a062c0e486f110e61bcc0fb883f00d107de2b0857903ee086a41fc2bd055a0a7c18586f50dc204c442e82d10dde11f437b4661806208b4371865d047200bc00c801b00d601b409486eb0d4a074c0c586f1107e01a442386df03521982423c5c1049a099c15e830f055a0554377885d0de91986018801b0cc120fe0d3866190e61bca32ec031045a03ac36e422d8036212c43e866110961ae43ba883f005e006c03580a701c61984425812910b20a143a585c1049a099c15e86b90ef220ec3be822d00d2054c23d8130845b00bc00d806b014e1984425885903921984116884b003600bc03580a710b20a143a5883b0efa10241e185c103d619741d4884690b3216443ec5070a1a21ee3c088730efd21e60d0825504f5216635c88590ef6061443c48598d721de40c5877f10b201a4116887b03a5216641d885890f7069c439878090b31df4204885890971984053806d003200bc287884a90e30b842e6862a90970a1c413823903a60614015884b10f20ab44384879880e026c43bc01710eb0c6c18e834e90e712bc27a84c890970a1c41382ad109521c63da885d0f75212e42580ff08761f0a432c1a510ca0b74437c5a304f921b60d0825504e921ae1068869824201a2433c09b01c2005c0a881a104aa01a4432c2dd04e9218611981a503a521061cb839906a11986053806b003600bc075866109e6141c28687430e8212bc26446618e6a0a1c413873f0cc212fc41d88408cc31abc39d8735050e209c39f819d046601a40a880e1080e20ec39e42fb846601a2131c09b04c3061c00b40eb80de01b401880510032000c00080ff03e207bc1bc84b101d506760e98175031d04a6037806d006600c40298051025209840ce866105f6098a422c351069e0df419a4263806600c436d806f00da006c00c802f03de1c541318729108a13cc26484af0a061caa422c71b108a1c9c411840910c21c94431c3a906a60f5c25548618e3e0f0c42fc23f07520d4c2c0854b06692116422885d886a03fa425c43101fd098e019805100a600c40948263106600cc01886db0d561c7c42e884b0e4920be25b882e90bb00cc00d871b10761c9c42dc545047e2142330c05100a600c4019812904c201bc03682fb0cc121660a980e090af0cec1a8485187521602415c5cb07c5198600c803100de06740f7882b0dba062c378805100a600c4019812904c6001400180010baa13d40cf86610c76194c056483d88761822415c02f0032006c03580310066029c0c9805100a604a4131806f033a07bc415883d050e21442798507099212bc3c04851907a0a1c39a86b90eea214441fc83f0ef521560c2801690a30f0c41d877d109a2142429c33b09d921462048775097e0ea41a98335109f0e142c048478eea12fc1a98335070a15ec2b087e10f0120f641981d3107a07e439a483d847208cc357873b108e01a439e8151080e0382415c019032601bc0ce81ef0cbb00bc03580a71082006c415435b8c9e1a8432b419d833a20f4029803306b6006c00280010992132c28b81db0cca18dc32e84f5033d213611d82450e6912c631b864f01590d6e0028001095e12c40cf81db06b61972423c3c3097e03e40c78011014520f60ce805100a600c4019812904c201bc036801905f620f438a87290db6211c39286ab0e3e212e04d88498312005a423c71b01fe10ec422c2ad0e5920f6018819d107a1b740c586f0907b067441e88419082062c0c3873d10871ce4357882e90831d0436687930f6e20fe0c2882e907b06740288053006200cc0948261032601bc03682fb014e01ac00d802f105720ac286818b0e6a1abc39d828703a608cc034815101c20fac20483d108621cfa415c77f050e20ac41dc43107da0f421adc6a10cc903ae02980050cca0d6c075478b8f16005a41cc3a906a1067602880310002000c0ce80ac906f1b143d08068906b0ea4255483389e61752418c3eb0bad20be04d8016905b1d8435b801690571efc414840901c120a63bf81670f7d209e204816701c10676037806d00aa0064003864f0c6e1a040ce4825848a15e2411c71b02ce1c9a410c24503a5207e3df87cb08f217bc2e58628903b09142bf435b86b6039c0ee40eb8d02195c02a8051000e000c07581d906b9067607f81f106f2103c28b835c8253001400180010156067432986990cc103de09480f69037016c1ae86470d421a0240cc2cb05f9205e1db83e4902b10c40a0848e902712cc28084e88127049404980c0902304ec181480f88d618520bcc17904ae005a406c3b707c5202e1db83de9013149c30248078876181a402c16500d1200e12687f68fc70b843f14801848a0544187403b80b600ec322869f0c7d19f633e864d80b618f432647ff809602123fec15502d201a23fdc5270c111fe61f585d88fc70a1c172824500d200f43f147f78b8e066413347f5848e00f40e947f3888211341b847f1828a0bfa3f7c3af094d0f061e085b08fdb0fb42ec47eb888e11641b847e985c20bac15947e78886114c1b84639895e131a005c00b06ba18e434e86828fcb113c30847e383a605d40db47e189ea17523efc5e50c091f7602d822b0c8a1a7c33447db8bee17e41b847d982be053c03447d78a0a06a40e9436d86da005a3eac44b08ba0dc23e9c33107b1) (q (ReplayFast.packedGroup 6 0x135a433c33b10bb06a42764263885a1c0c353885b0bae0fac1f683f30e121b6442e870f09f213d413186f890bb0edc27987030d4e0cec2e7887d0166005c25d817509d9216e27985bb0b7a16fc2e087130e1e1bf42af833b09ce13bc25981a90e1a13ec37c46658abe06a4274426384c61c3231ec7eb0c79186e2af82e10c5510b630d842d0e15193e2f788828c37186c2ea463d865a0f6231bc249046e01a231ac3ad00d1186e25887130b7616fc2e0870f0dfa11e42ed83eb0c361b6405c861d86760f9a30dc3eb07e21c2419d880a896316f42ea44498c6a19fc1ae442d885a176c1f986d8885b17542ed85bb0b7e17041f583ed0e1e1bf438483b7076702e419d83e481f7177c30240eb867621f42d584ec815718742c1861a806717ac14940318b12163c30c40198ac608d42bf400782b2056c3be40058b8a0b4413440018036001401980eb0e5a006403680ab00621b6c07d86f900de0c0c38d809f0e4a0ecc000800300a202b432786370d020154003842d05561c52216c1f10a5614cc1ae40eb800a00cc055806f00da006407d86f9055e03aa0fbc47b00d103ae181871a800b006c018806f000a00bc00c806b111218f437a81f70dc61bac35286e7015603ac36c82ab05421b74370824f0bca0a540f882bd0a4e091425882810dbe16042bc82d1074610b437b87db0dda158c2ad806906e211241dc80ef08fe1082258c24503ee1a9437388a5002e199437784b1013a1bb2332c161061d145e19884d6885b00c4002802f0032006c037863d0dea01540288007000600041e18517015a193c21686370d02062c36e81f10a5614cc1ae83b3876610a41e7463d8062001400c806d11121b8c05582af01f61b622f6c33b07d1145e25883fd0ddd1256340835c885b1b9c378884510e6222a0f7c33b0b9e13b2029c5cd04f100160298889014e00bc00286b9050e056420080e0800b00bc00d806b014e07bc002442585da0bbc03441ef81f20fac43383cd03bb161c2eb40718a821dfa002c02f03ba07bc1438071051e0014152873483df00bc05381dd0036216c070889f02b21df403884b105521e0a038c0ab014e00c402a8051005e001c001800100e2216c2f6809f050a0a1c3bd874b0ebe09342f282970c0a181c28b8437085218f2038c0f9014e01ac0178071050a0a1c3a5877d0b82175c1f6886680e3029c038806f00da00c402a8051003200bc003800300020384332889f02b21cd43af877d07da12540f7842d084a076431ec63d015917b605580a700de00c402a80510036006401780070006000442d809f050a0a1c3bd874b0ebe1e0c12680ad0c9e18dc340885d05621cd40f781f103b217b414a82bd05a21e14459c4791163172c31645ed8b1a17b41e7837906b921762ee85ef052a215616887848ccb026442a465587da175a258c3ed085e0f420eec50f10e9014e037806d060603ac32a86ff10ba1bec002c06f0062014c0288019000a000c00081dd0962199242ec29f0e01195601780a70e020a1c459806f006201ac02a80510036006400380030002100442e86fb03de076443383ed079a0f4405683b3085a18f632a835d0c7a1a1a42ec701050e22cc43383ed079a0ec443e818b10b9218e39888a30e69210642080e08caf0bac13c4413834a0b9c13a40eb815601b400c80fa815700cc01880ab0db603ac37c8413060107760f781f10a2e0772180c09f0e490a4615e8300815700c445888890dc602ac14086df0b82104c37680eb0db201c40368051005e0a4441185d70dde0fac32b4821874212aa32bc16109e6218a20ac5f10be60dc2148c00300020a4407484b10cad0a46208840f092102ae458803111121b8c07586d900de014400c802f0006000415786f5052202ac32786370cae03a420a840f0c0d0a462e0824d104613cc15582a10dba1b840f7829104ce064c41048b1911222c2459c701104e1c2a458c0eb014e01ac017841310cf10044338287115f1c0404f877a90cf219c44fc0e1013e227a433c7030d4e1c1c3808709080e219c04d80e10dfa005c0a8882300d213cc11988a4915b115c0ad88ab8752102425548a98b82175a209c0eb0062014400d8003000202b432786370cae03a4209840f079d217638788730e19210642086a70e221c2c1d48153112620fc42e8068914f0b8c1728068914b05d40e948a385b209e2450c1a104f5227e0ac877a913b0694034489b895e138242fc099002d217611a819c90b710240ad80e0825311e41f340eb81d600cc094801b0a12140c39488730e55208e2e085d481d700bc00c803300da04a401886db11121c6c42d840701d61c54156872d10ba1c9c411886290b7006c01981290e4a20ec094803311121c6c01886db0e3e00bc393840901d61c5442d885e913312cc26b48978b7e0cec39548958a4e15ea449c23b0a921602448c4a10956048c0b5488f870a0e0c308488d8b7e222e19d86f2911301bc0368302910f158c03448858bde1842441c55f0c5504a6036812900de0c0a41fc3a906a20e64034823503a6085c41f48818022063a43fc5fb053921f619d85cf07c921662ef884b8a5e1812423c1a1002d20fe1d4857b09a60d4a330c5e50c0d19761e7858d0c0d08b62728632825300c400d822d025207de283850d0de621cc3784129806208b4371865d0472006400d806b00da) (ReplayFast.packedGroup 6 0x125e170828302ce0c3c2e6862d0c56126424b820f10ae01ec07081090116028a0e6c5cd08d224c40f586010dce1b8c37582e108f218c20bcc469126207ac30081cd0b9a05e437386e30d4a1bac1708281093e18c64a7862c893f126c23e830f05f7090c17d4179850a05e40b382e1126905e635c8779050a07ac0bc849b02ca211a0bcc7750ef21ae40bc82850b9a253424f8497108e091c318838b0fb618a42ad8371088a013a423c5cd12a618bc31685630b5201a405a827882f30a142e6803d02f2254c13c82770162211a4a9c2f105e601a24a8c3ab0951253605c80e0927f02dc03448b1914e18b242bc4a9073611f40348029004e03823fdc04310ad0736234893103d618044a68245039a059c49f4631807a02120e6c3a9048a108c30086a50dd61b7c2e08479039a0b6c17186e10ffa179425483eb0a3a1fec2c041cd8dbe170437586a50dce09140f581cd00c205a431784a90ab60fac28e858107121f6c1b885510c5a111420e85a305720a740c381e68a3b13cc2ec41cd848a22c424d841708fa0c3c0348563003215f40e6851d043518be318859d0c5d22c6458894f8bf61f6c22a82b8927f0a1c18782db127d253623489310dc61d2c2e083a90d721de44a683eb0a1e11e400c88050951253635c87790bb213cc00c880512970ffc23c84a892930e741cb857e928f0d841b5845e928b069c2b584e8928712cc27349418a12135a234c60107860424231c46906c6118a49fc109057124f61bf85809277161c1e549398bbe181a49bc4b3123d24d6122830e92671adc034493187e2108c0eec1dd079524be2eb892d8b06181a495c0a708d60f8a291c52303cd24a612389278082074a492c27103a521762c9859710b9248e2ef86189243010c0e946418d3a190248fc5c90abe139a48ec5c9097616c248dc59d0b2624662a3861090cb0a04432491787ca0f9c1de8484922b1794489c4350c0d1a1e343835c92230fbc067490f832609fa486c24d04d5242e2d083d89213111c210486984f609e410a8868920f0af413f485f8086229442f490380860d3a47fc42f07951fae19d88b909ce12e41b84647814e11ac1f4463d847a08bc03441078bde1a3c3de863d0bde041c3e2868f08061ef220ac64700b5041e2f787b30f3a1a3c3de8415065a17bc48187cb0f6617c43ce868f0f7a1fac20a85f511fe13cc27d872f0a8e0e8c1c688930b02041c12282b291ff17bc47f86f7120b0fcc2ed49038bde23fc37b83f30f661e7434787bd082a16942ca854d0666135c27985da92030fac2ed48ff8bde1a3c3de84070c7923f615e830e91f3169c2ca88f891f7027c3de48f989560df41ec48f7835209da47ac5d90b0a1322479c0bd04f523c62e0875c8d071a0c1ae48ef82760bfa476c431079523ae05c83e491d3064c0e048e787de051406548e1844a0c0a433c0b904f11f5619183d08d1f17bc3ce85f10f661a3c3ea841510ce0fac1f683f10f8a1bdc1d0815b0955219e2f7879d0f6610542a385ef0f3a1ecc347841510ce0ac42d285950bb613cc473819090cf219c27985070bb2237e2df87ce90cf175c2d2859d0b7e17043e788670eb91f9e05c828504f11a3e2f787130bea17bc3b8879d0f6610542f885a90b4e167434785d707d60fb41f887c50dee1f9c47088df0baa1e1409982ff057a0afc3ae80b904f221f414287cf09f21cba347c5ef0b7e1f3c2d3868f0b0e1e743d984150bb60f2c1e6843106461f1427983a307fa0cec1a4468f87d60fc434786f691cf0cbc26b48e5848a1602471c50f0b0123863f3816711bf1024410463d8bde1e743d984150be2169c2ca863c8d1f16fc2e087cf0eba02e443e4685834209da31dc68f06ba18ec34248dd8b4e165419688db87f20f6246cc3eb07b1235e2d985a5096a1f9c30848d58c12162c263480582a62012469c0b902f209ea468c0b904f5233e25985cf067613fc27648cd898e232e2c58604919313dc463c199038114761c4851d06e123160b18243050e0c3a338c05b05ae192c34c86709187048c03f806891830ccc1ec48bf88f218a242dc55f0b9215fc31b82e508fa18c2216c5ef0966159429e84e90c5614940d181a705b6062c0f242638ab622f206bc42d04c6035c42d85d6917b14e42bb48bb8b7a175a06bc70b09e61c1c38183eb01ae0cec2e783a906920d4445c88bb06e2156425c84e691770cb419787090e1a0fc427d86d900861be245cc473116b0ef41ef4841876e202c2db833107b212641a447f3816a01a2290c13305fd1346126826884c30ee41ec40d78e1e1c2c27a870d09f21be41f584f30e0e1c0c35387f30e120fc436c80d7077e098206bc4f30e160ea40218353065e1c0c38387f30d4e210429085930b66134406b847b08e622e423384aa81af0ea435383e3016e035c254483f8846181a06bc04302ca035c41f48418b3e12dc25a801706e202cc23983e28a4313cc38583a900860d4c19783510e0e1c0c3538841030e005c05988b508f611cc1ee83710a6e22e407081cf011e15ec29085b0917305942c088b7846a01a245ac3a90941227e16582fe9117136c30b48418e160ea4021835309a6108c38583a900860d4c19187030e0e1fcc38486a7030e005c05988410cba1c42420c0430e160ea43008581048e073c42047f3876e16dc19883d90fe6222629b8883896a))) (q (q (ReplayFast.packedGroup 6 0x16f43c2892d12a508b644e875f045a25dc003870108761982116c89d0ebe25dc3be849703d625f411686610bca093c3bb8773085210dc2eb83c50b221754302851509820d761ae867f0d3e1a4c29a422d8b7616f42df87850f0202e41ff847910560f842d785a7045a09fa4bec2bd113a1d7c4bb877d0bca125c35c87790eea05e449689530f0a16f41c5846b0c3124b6030805f075e0bdc49687ef08ea189c4b1837092ef10bc4bb489d892e0a94380843b113a0f0c49783eb07da1df405c89390f0a11e41f183bf0145125e3a585c1092e1b8c340c3f10bad125e3a586810e0210ec2e085d70c0e0fb42ee85df0efa125c3c246818e961a04371886387e222a23ffc4790d330ea41fe84a08d031a043a54695848208c40344681854a1d7c4b3800712ce1df42e08179071611ac23c878505a2248a336c03f0ffd196e1ae85570d021a8434a438b88120ea425141cd8cda1a6432d417982f20e2c49886dd02f207341c581090c020ae412987350506097c2e980b910c50e2e0e68109071625f24bfc5d3017e09e21c5c1f90715106e20d84170c5925a61f881dc87170e2c211829f0cc2196437048b1805200ac36b85cd04fd118e2d48278871718041e188b105060c3c1e1860112de25a4231838b08d125f621189390f0a04244be86010786118c4bf88b29303175427d877e92ff17ec15b489d8b9a22724bec1090c020adc0e6842305d622724bdc0b907c124ce3b2893292f3156c315492d925a254a4bbc3ed125d25d60bf85b092e7062c3e3492d875e252a46fc2db0c5d19661f8892e8b3b064c0e943e78abe15e20fbc05b0c8a1a7c32c41cd82f207dc2ce81cd07ce108c49643e7884619842eb83f10dc2181c46f85dd05b622ca0e6c4230786180445883e70e721abc39d86070bbe07343a349718aca18aa4a7c0b708f60f823b0c39b072e12a21f3c601078622c421182ab12d20a7c4a786610d6e1d840e643e187c216841f3496f801a028a4a7c4230cc2253a30ec5cf0c3925a61af836708cd0e2e20488b1075600fc1c58417095116760bc89690c020f0c2ce81f68c971a64325496d8c6615ac03448f18b7a23c24b5c3ed07e21bba4b4c7310e7e259e2e0865492cb0e2422f47ff875a1ffa46fc92f07e2237a4b1c54b0af9253e30385df0ee123564a788d4871702141c5804b08cd0cd618d833492c3108c497495f89e6208a4aec4231271256e28189578abe15fa4a5c55b0a7615f20e6c3fd0399251e2e088d389f617622cec2ab08c507de0bc873503ee1c6c3a5882309f61dfc27c878109e6170435c87790eea0f0c30088d30b3a106420b85d707d6173c49fc33b07bd234e0fb871b0e96208c27d877f09f21e0425981790e6a151427986b908460e0c1bf84d70312164c469855f1139234e2bd84e9046206ca2cec4b30a8a117c1b883a90ab215ec1188849002206cc274859d03e614920fbc74b03ee208a2b3c0b307c507de3a585c10bae13cc0bc87350d721de43ba83ed07e21df437180430ace1e0427a818b0efd05e6211893102f207dc44ec9390f09215e13c8277016a227211bc93b0bb107de30083c3046e16ec2de85c110521ecc3ce86d70dee1d74281840110ae0cec05c85670506234c1f3803f036207da11bc423046e237e49c86f690bf069413b42378786180445885d50bae13cc1f6823710ae1f0427c885f050e1c9a11bc3eb09e60ea4254839b082e253c46a823709f613e420b839b075213cc46a893f128e0dc42ac85770a6e1b3446f494787d613cc19d87da927f0e6c36888df88f618da46ac57f0b020e2428d837090bf118c4a386c90e4e143c122885e846f0e6c122823704921aac0fb48b182b2059c23148578802173c19d87db08be211e20c841707bd20a62de88de8fd7010c07045678812173c19d88b90fb60d443f5837109320eac2b3893f07cd1f6e1c1837f069118c62a9880e893f0424051446985be0b7403441cd8b9611e4254837f07561f6c458417988d2127c0e68931075205e412686df02ce252a0bcc60103d611a424f893102f2073442b83a9108e121c21183c30c62142446a86f11052252a318c95d075218c42bf856312ae1b6c352828b0dbe1bcc3fe895b061d18c61d4821d0c621b6c36f88c70de525761ce839b0ea21c8c3d5862f12b70af43fb48578b92157c281895b12ba215c2598399123d235629788d492bb157c2e4895b10ae0d7c1cb83690aa215da4adc02b005a13ba42bc55f10b60ebc24c885692b3169c31441298b9604a2423c84712a9255e2ad839d02ce108c30083a9081218c42548581082e149c1c4846706e2182415085e50ec1255627986db0d4a1bac27c86f30752216a423c4f302ce211c1ce855b0752102431884a90b02105c1c48371129f0c6c18e8348908f0ea44234857914e18ba423c167108e0e6c20484a8908f13cc2bf863182ce1024254847d0c6e009c0168350893f07340bc846912621dd43bc86e30e361d2c24f85c1092e176427d84f90efe1e041d485c90abe211c31483890a6e105c1b844978d721de41f583a90b9611e431684a90c52086440241cd88d2073424b84230c620bac330875e908f13cc27c85770abe1e02318c469093e173423c862c893f108c2ee8606892f17341e1816705060b8418784970b5209e405a849f073a0e6c317449f83d618044a786bd0c6d) (ReplayFast.packedGroup 6 0xf842d383ab017e254c4b6463b8d8e1e3440d443f8c7610fa029c2e100a5275e1c783930919186e3d287910d96206a066c0cd0e4a1b6c1f8872d13ae1c6c2eb85bb0b7a17042df872f0d1e1c5c30d872a93af0fc439186ab0bae16ec2de85c10b7e1cbc34787170e56157c31589d1057a1fc439349d585c222ca4e5c3bd0b6117b62e785ec819b03343dd86f5139613cc27d84f90f921f3425983f1117604dc3e849d388f2129a4e8c4790fde254c31749cb819a1bd44e787ba937b1ebc00a80130d7d033606689bd09f613e43db87b90b6626742a084b30be217cc4d886e6937b1bb44bec5db07d60fcc41a87b48dcf1e8437340cd819a272c27d84f9137a1bc437985a50b2a25f42a389b0939712c437b868f1356176c4dec4fb133a1bc24d5c3eb109225aa066c3f1019a26ac45d810693570fc44ce876b135313ec2ed499d8b66150430840cd87e222ec066481f8a82207a0e2c227038926462a3898e903f1e9c2a38015132103364e784f309f613e406685970b661f2c3e381378676247a066c4f909f61a3c1f886110bae161c2e083cd1352033403882af01ae26742a0813684470ff442441378f961f1c2af881e819b1a3c3088549139213cc4d589bd060604dc0a182231306272c06649cf87e2176a4e6c3a9094d272e15e87a311661ec24e4c5410e8126ae10e822513561d024e3c8bb0ee1243e15e890e92fb1bac2f885f312f927164b585d69387050417f49c1858a260a4dfc31f064216c2249c38f0726124a4d4c3cb06ea0f324cbc5cf09fe265a195c13705860bfa066c9a900b6192c33b86530656000c01a80af0199088e11182c105f926f60a28911137706f418149b98d220ce2089c3f11175044608881130c3126ce1ca83930c290c5e18b83190b2111b62f5846d136526de391801500261a224dac2af0df126ce169861892830cbc4a049b1865e13fc26b49af858a23ba4c7c779131d26b616282fe93571cec2a085810c2216942f885f309ae0df44c449a98042007c066499f933e0f924d3c1450605269605380cc9347051409d870a93431d4400a80130d75267e05f848507bd26761f788ec933708540da4999864613224cbc33b0966233c4cac4e7042e05d40d9489b8b8e066427b889a824f049c097842093271cec2a389889323004c34e498f802a004c357498d814e00124c5c3e107c600b41de83bf002a0c7a4c4c013002a19d24c3c0e906b602b24c2c33b09ce07c62d583de808f011c0f84983844a0bf24bec01500261af24a2c015002620b234fc01500261a7a373c0150dcd23562e2826690ff17242b284e68fc71efc27d87268fa7159425c85248f3b1bdc1f987c48f37005c1f986bc8f2f17fc21047938b6e1e3e25a85b08f17094c175887e8f0f096c12c836a8eeb00fc1d680848e9b16dc3e947398b7a20a40d7868c8e3f182c302842b087a17843414703849a099a275c4eb0b3e13ba079c0f306d51b9e00986a68d830b8c3f1442d8a0210b200bc6c9002d1afe36a874c8d7b1a9437346bb8d661ce2357c6b90e3d1a9e362878a8d431b44381469f8d4e1a8234ec6cd0d3d1a3636b869c8d131aac34646758d5e1a222b6c5f30ad90dc63608370863b1afc33a4315805a0c72188c6bb062100961c8831500490dc635e8370802b00541b8401380260dc200bc78f002d1d363cd80168dcf1b9c00b47398e9a005a38fc775002d1c0e3cb80168d431c0c00b469f8f26005a34ec79d002d1a3638f80168d131ce400b46758f0e005a1b5c36b002d0c7618e801686230c4400b431f863e005a1b0c361002d0c6e18d801686430c8400b46738cea19ca337c6750cdd199e33a86668cc719d433146438cea190a32fc69d0d19194634e865e8c8b1a7432843b58d420ed224ac6a10929016e34f805a876b1a241da405b8c8a016a324c64900b5215e142885690eb252446a442d8b9210b232dc3950cb521061fe8840905f0c84417484590ea2112496c4f70c7100ee00f803a91f3113447c48d78642235a075c5cf01d524a62df87e090030a1c40049098a1e24a2461c5c9128921860b388aa8adb0ee4484455789ea18e2209c2530825001612880048a6b0a04430419f8046067a1dac31707690c9e189832686570c4c1954471872a155a237c39308e10ce61c9846e86530c4c1944039803e00e2012c025067102be01080ae815b008405645238736230a022c0270089030601480c0836b00ac0da41b3805606ca0dbc02b036d12161cd84848a2b0e742b642138426148a049c029012508b60bc8535045a1452481c3ab00d12276170830e8a2b14541f583ed01ae10ec330876910921dc4435c5df100d212623c84a48a2b145406b422d853e08b23b9c5cf0676139a349c33b1205192e325805a8a6b0aac116449780fe21aa116c1f904590f161468276845b0f1411686e307e2125c35c87790a6a1c0434989770bae176c3be85bb0b7a16fc27987d90f0a1e0423c81b10ad618cc2d284e88c07177c3014693845a1b8c29a8701078a0fc424b86b90ef225dc2eb877d0b7a057c4a98784878b08b437183f1092e1ae43ba85350e020f14152875f0bca176c2eb84f30b76161c2df87810c0a0f34293832309861dfc0c584b309ae2124146859b0cff02f413c453587e2145621d892e878b08b437183f1092e1ae43bc877502f20a944bb85d70efa)) (q (ReplayFast.packedGroup 6 0x1d7c12287fb02521d7c3d08769110e1b8428786c0910f10d41f9892e8d83251421a87650d6e182c30385270bbe1dc43608579118a20044434945886a14144a2495587e6175a4a2c60b0c0e149c2ef83e70ee11e86094875f0f4225143fd44ad8b9212b24a2c9550eca1adc2ea85d709e613d41f5876d075209144288a3f0a8e14e42b089450ffa110c25547a18ff604a43af84bf0eca1adc3b78a0f09e613d43b683a9048a214451f895b143615642b087710aa21ff42de83890f41286e3af87650d6e13cc27a876d0752214451f895b0a7615843b887fd0b7a08b42eb876707d628bc2554a0f8baa160c2df88070eda28e43b349c78856283a4aac5c10b7a1d243b8810713a91fee38c84fb14791fce2e887f28d6b156c43846718bde28d42e4864f0c6e0b8c31a44ad8ad60b8c3154129825224a43b64129895a1d9c338871909f6176c1f583ed07e21da4370833b104617543a485bd017204a43b84671895a1d9c33886e107e2175c28385bb0b8216f449d87490ee210c419d81a90ed213b41fe847903e119c628386710b7617043a4833b080206a450684ec8ce3010c28384ad0ece19543b48409067620e2323c33b12a912b652384ad0d6a1d8c27984f50eda191c370813b0ff61da41f982ff060622ec2eb80cb143608042e0811700de19c23fdc3a908061d9419d89d10b9e0d2445c8a208c8f13d43b684fb0e3213cc3b286b7080e010c52a88b70c8e1da41d489f10646132c29385808c8f294420385d70ff60cec1d689c712661d240d3864694ab010c20386b7013621dc0d180b701d5294e14280b501c1294620385c1146e1d22526c2850fad0ca626484c706ee0ca2523c5d50b7e291a524c99907b11f962da87e4905b11e42e583de895b12bc3b684ad0a0e293438c44ad895e1db42c284ad14921da452687190bae0fac1f683f30ece1b842e7833b09da205c0d180b31059293e2e4864e949b16145254a49875229243b7858505f203e415988930e32292e27d85d48ff70fac1f987fb0dc129262c588070ece181426084af148f28e43b64a4589fa290e259815d8b66135a0a6c15d029927462ac84b90ee5191e2e784eb09da154c2af85ab0ee20b2c4e88647015529062ac84b909d105360a68068947f0ea42bf48ff8966233c47f87728c6b256c51a8634926f13f449b4a3d946617542ed876d0b8216f41f587490ee228e43b383f107da1b843b48a3b867602e40944a398baa16f43b885c10e92176c1f585bb076e28e43b48479127d28e61f583f30dc228de19d89c68a2f16dc28b4a358abe1724314812f0c5528ce2df8a3189f21752517c765089a11044a24a2d8b821762515c21d1031289e11d85788cd30b1c164864d00b619a4513842708661a1c1158a298bc214ac3024a2780b619a4303860b0bc2178c40d8533045528961658922944704b40604a21865a251250fc3b71411287616585c50e051a0e303860506f2109c341414785fa0c0c09c82c7028e206a50dc13b019d286615e82fe942f108c1e54a15885e24e2509c52701f528462138a0f8bc6181a3f8c2bd0fe128362d5859f11d5282e12a85d1035e09fa504c3e507be04b4503c08b018117a61f083e5122e16bc097897e8bcf179c2f44a05876e0f622f4c5e91035137e257819909bd280e13d8a0184ae095418a49ff8b0215dc10785148923050424849fd813e0aca4fdc141060527e625984ec93ef041c4ce4139859204e417f49f581c2055c0514911828a24424f9c3a3071905f6108817c8037033c00d83cc91471714451417d82fa079a45bc247116d228e12682cb04d119f612988a2832f137c26e81970cf9123e065892b091d19f633e802493e30ea41a94821889a20820bfc17f0365240e25284ab08fa240a4f2c44108ea12924e8c5c1059609a44e6c58f0c2d1fce141846904ee09e40d887f2938f174c05c88169357095412b831a92c709041d3896292ab11e440545698ad218aa47fc21703652236155870a90b702f41df887c87df0fbc47f46eb84a20b443fb46c5819a1bac27984fb09f21b143b386e10ed61db41f889c710b625dc3b4485b87521d942af89cd0aee11d42a1853712891b1637584f909f613cc066888d0dda1edc3dc84b312aa1ed41d486c513d61e8641884aa8d8b0ea436287a10abe216c4d585450aed25561f9813711761ef2446c9d113de1bbc1d4888d12aa1bdc25589e187d622ea446c4f309f21bcc27d86f1096627bc37783a90dc622344f286dd0a8a278437b88bb058a0fac4be84a493df17944f449d189f613e432c89d107e227942eb4659885e19624f2c4f30b7a27944f587c493a30fc44e885d693db166426b488d911a1b8a4f5c5bb0b7a20a447886d70f6612cc1d483fd119e0cec0d784e711720d242ac831b065e004a4f2c4f30446278a4d5c9e5139a150c29b84750dcd22364f589ab123e22342eb49eb93821bda4f4c42f0c0d279e2a9861493cb1724259855f09d215dc2bc83af0416092a31dc7a30c7527462e085bd0f4e1b343e387e30f9627443ab49e38f820cec49b49e18abe15da4efc8cf0ed525f623589228dd71bac4e7897c821b0b0c17f810d05292776101865a93b7156c2fb862893a3157c4e849d98a0625b62e884bb035e13a2375c6ed0dd61a942ed85d507d625ac2dd85bd0b8216fc37b86df0de6223423c83df0946) (ReplayFast.packedGroup 6 0x2b4e56987c495ab1f643b04397842e0e5a481c78312061dea569c5bd0fa2240c3de4ad1805200ac13a4acf8abe13a2566c117040200ea564c459131d288e51183de958f265c3e549138b06244a562c45106bf0edc515423386be08ca17dc35f05f52a361af8a8c84fb0d7c13e47a186be1e823fdc35f0ff509761af825c92ff0d7c4bf411f86be047a31ac35f0c6917a61af85e8829b0d7c0a6467186be19c23f9c35f0fe522de1af88b680270d7c009463d86be18f24c5c35f131500561af801488d30d7c234449786be125a4a9c35f12a510961af8424914f0d7c453485786be215a34ac35f0d2921a61af8868922f0d7c48b463786be18da46bc35f11ad20161af88048ffb0d7c3fe406986be01a23ecc35f0fb12b0625985450a2d2176283833b10b929c615780a080fb01f404181d294a30cec50441e1897217f40f04a498b0a2922515c3f90e99266615787cc92931e0c538870092870ef40784903885e24ea1adc133019503a604480e906b602ba03cc079008923a6509851691bf041405048678a060ea41a44835939215143a243298b0a0ca23f3c25304f51ece25d85ab07f221f43d7c02914f91eae1f885d88f4f0afc17e47798ba6094c3f3429789e612c20edc1db052d10f621e860a873b12bc4cc439782ea06d21b4c3bb063d0d7e1ce839706be0da42bb476589f2208a3a8c0b104f51cee2e988668c830afc4e1439b80721904324439983e213c21afc35f06d320cc1cc839b073a16ec2de85bf0b821ecc3d587510c5e2b1441a85a504e213c21afc35f06d20e5c1ce857f043a1d9439d87aa8ecb1e9c27d88e912051cee49487a68e4713ec258436986be149c1cc839d0a8a150439d87af06d21de411287230f66206451987510f5617444a14723873224dc51987aa86d303ec3d988df0fbe1d921afc35f0a8a1e9c3918369158224a43d5436986be1c8c11d8397073a0da21afc35f0e450d9e114881a86bf0d9c1cb839d06be1de41228369839615fa1afc36706be1e9c2858ac886bf0da41af84bf0aa225243d98a510b922b1a4a4c5bd0fc21eac28281a9129228ac3a84ac9838e25221b3c36906be0d9c2a88ac10f5616fc2858ac895971254110822908292b261cc83970bae0fac269834886cf0d9c1b48ac9103d29462f78a5095932b04563cac30f552b162e68a509587149c2ab45c38b861f82560c5051205037e06f804491bf0e6c1ce88de91ab094446a426d857a0bf2132c26d0b12099255fc1790ef52af62e881af1416034c13b4abb8e4a13ec3db492b9256186255cc45109452ade2c1860491ab0b4446a4ab5888e11644d04ab38b522962558c5fb14b12abe2bf83810af1255e27e8956840f1864103861492f317dc4bc4aad82f606322b3c3bf0acd2aae1f988ba95531f2c1658756895b0a943b341b38b9213ac27385a5097621c425681b2954f150c29b89bc954b0a0c13c4aa388f20e2a0fbc1f702912a862b1857883c3078429d85590a4903c6078879693db16ac4f64a9f820e16d454ec4470c210ece2e983b2953700ac01684ea92070e641ce84ea8c63173c31847618ec2240a119c2810465267e2e9899e90d329bc43443b388020eca47fc4ff11fd2a262db8a8894db173453648bf8b9622fa475c5d311d526c625989b09283150c4a049938a92264a39cc73911e123ce2e988f293a3140c4e84a458a8229124e4c54913911f4e2fb87d290ff12e443f49898e76262254cc40913e12a5e04580e0952b0cc4549c349069e01f40224a91830e1a32547c5270c152a36220844d00292a163d9801500261a3252fc1a90ba227e2119c5070ba206a419d8a5f09da090c1198a8494bf06a428388530b5a167c0d4850714bd2a2e28684d695130cc4441c50d110527e628089f8941f140450749b5936a1cb2543c18b0e792a162d6897e95071f34157870e92ff11a44bf80689503094c0d282e704ed29fe0d7831e94fb022c1904a7b855e1bf253cc4bb034613a253bc09d0d791a0e3608682825709ec095827694eb1604523857e94e717ec175862a94e30ac439a4a6986ca29a2537c029005609ea536c1a505e209da535c51f0b611a1612a868494bf297c13b81d3008211a2318c33b0ee618c41ef45558b860b342aa861694d30dbc2304a6788760f2a532c3850669298e0c587be94c3095412b86be94bf009c01581d294bb14bc3ef4a5b849e164252cc2e314af158c3154a55854a1b62528c39d073618a2523c51b0a2928fe23a85f90c5928f612a81af04f528e60ba8688945f0cd41a44a218dea286e2ef891291e7095c4794a0f8966061c18a84ec8e0f16b425d89be8d3f1c1c34f486f942e267213ac86f04e925662c6861489df173c283833b09dd25162fc85cb139520d61cc839b073a172c4ac83e88ff70dc40098015063e0c5423c85cb07d20f7c1ff80c084bb005412e47a18026028212ec01306e209744df4771880620d2360c5e10a521812327c5bf02db13d42ec41298d821dbc094875f02da16ec2df85c10b7a1db43a4877105c2193a13ec287048608cc2348069016a09f20b6c16d0ba91ade05c85d307f6205a0b6c7a10ed21fec094875f01f21d9435b84f309ea1db4122811f0e92255437082870086074c0c981a70e060af4462880100d1047e1228281035217443eb8909008611a4187827d023e05b2360c7fb0252)))) (q (q (q (ReplayFast.packedGroup 6 0x12ac252847b11d923d62c38a6691db233c1d584e3836201a204bc0ff006a16ec04b85bf0b82138c3ad87cd05c211e445985a7127d190e1fb88f889c717042f7847911660b8417282e30d661ff403483ab07030ff42544097806a03fc04b85bd10521f443e584fb07020fbe3de83f111ea0cec1fe832310cd0e0622785b5076e0fdc52440978186161c2dd85bf0b820fbc32183f1012e16a42ca85ef0bee17e43ad87cd0daa26f417084790c5e15ac3fe80f5142e274a07ac3a507020df40348899017e138c13f40978b8223b42e085bf0b7616cc157896108f222cc31482e105ca0b6c3ac84b30aca268422183bd128a108404b80f492c316cc2298ae48c87190c2ca85a70bde17dc2fc87bb137a0ccc1fb844d07b1190e2e0864311db27543ad46438b82237c45982e10ea50fbe41488f107fa233c42d8738829b113c1db83f70b6226ac50240ff8b0e03fc1f8814d0c860fbc533870a8c8717042df80350c8623b43e0875515da1f0a482c013002a005a476c14d01fe0fc42c388ed01ad190e0a680ff07e216f42c387c511da1c4a0a6c03501fe053432185bf120a06cc3e0490581fe25dc0a646438c020fc41e185bd15a5053607f83f1120a05344b085ef0c85053648280ff078617042df8035018625842ca85ef0bf617dc2fc875b0f9a26f436a814c92c300d44b085bf1331258648285c1006a0abc578875a920b00d42de82af0fa103fe2e085bf006a16f40618a9301fe16a42ca85ef0bf617dc2fc89050f6a1ee43a987bb0dce0fcc44382e10e1222c42ed8abb029b233c4d881b112ca0534362417f82fe1f32482c5bf120a2b6c3e089610f8d2b6e56d8a92920b2a4c07f85f90bee16942df89050f820fcc2ed84f30a2e150c2a28a2b802a0632482c0c3120903fe54985c10b7e00d407f87b915e21d4a278c8cf00560efc18f417f8f82221c38740ff952617042df803501fe1f04578875481ff05fc2df83f301fe0fcc0bf8a930b8213c44d4875689e32bc401a417f82fe2a4c2e085bf006a16ec2788a2b0eb10cce1998aef86e22bae0098015063528ae170862d08fe0edc1fc8a2b0a122b644378ad682ff2a4c0bf8aeb15de1f0a578c55f10e12bbe4b087c895d717042df803515d61f043aa8aed85c2293a575c3f30b7e2b6c07f4ae980262b8e00a86a095b706cc01a417f952616fc01a85bb0b6e2b6c57187cd076e05fa571cae300692b9e2db845915cb15344424ae38b8216fc2de80c315c61d644388541133a156c54f84590f412b8e25984ff0a82145a56ec3b7088e28aa56dc5b70b8216fc2dd82af0eb61f3425983b714c216c2549c5bd0f7a16f4061879d1052241456d417f94b212cc2af84fd0b6213a4438817e83670cec2af8503036521be12483ad10e9191e2af88be806b21bc01a8a930c8e0fac2c1847907522b72323c3f10c8d195e129865695c30e84250493f87fa24fa56fc587142e27da549c03507fa21bc23c8a930b0e0ea450b84a0952700d44378a930b060ea423c83fd15bb20fc2504a93806a21bc323c0c30b7e16ec54987bb0f9a100c3234a938b7e16ec2f784790c52237c4ddc55f0f71237e23c83b707ee113c41584a50116237a481c08b014100ee2af85030aed00d643780350b7e00ec3da872707e226a42ed87bf09e6278a01dc03507e600ec3bd871b12060fcc24785bf0f020fcc2c383cd0646291201dc3f30b8216fc01a886f0b0e05144dd87210e4a1cac38b865900361cb4549871905fe0c0c1618911040201bc01d4a9385d6293a4ddc3f3006a21bc54989bb1576176a549c5bf137627ae4f587b8937705141f989111376176a4f5c33b126d2646384833b08ba112c43f86e6819f0af4527403590de00d42df85c10e561c5c2af83f913b2216c3444035806a033c3bf877d12c30fcc4d440cf806a17042df886f0b76033c3e087550fc60edc2af85db06760fac28189d9102e2b6453e8772923f140c48f41bd89e6247a067c14507e6176c06781bd134d190e4d487c8806b16fc01a86430f8613c43e046438b7e030c3218781120b0cc427f83f906762a4a321c3f3028a16fc32188098f9a19e61db89611455190e25f84ff0966145c2788303044a20d2278c58309fe12cc4048516891f26a43bf437b8a722642194c25504e3095c00b403590de16ec01a87270b7e225c1f9872b076e0fe41ef847f0bb613cc43f89b70abe09be2a383a30aed00d62df80350f021f041f9804901ff26a43e34049828a0fe41db85bb1456108c24740358b8221bc1fc83b70b6a0f0c06185850b760cec43e880b014e11fc4f5827104de24143df8a490846116c4d1870b019200dc01a832901fe131c33c837b0c862044112804884df16d42f785bb0efe1d2c5248459131e159425c84f104de16c2138c4f309f61d5c527855f04e213aa4f5c33b076e28ac27f845908b621fc3d0486f8b7a1cbc43785bd13961ef41f885db135213cc4f587ca939716ec2de882906760ff445c83fd06762744433832d150921be2de80c30f8a1e7443785bd105223c42dd83f90f7a19643e8868f13521f2c4e886d70b6629142598941150a26ac4e5486f8b7a1f14061879d0b0e2b743de86590bb61f4427d810710de1f2a56ec5bd10520cec061879d11e216ec1db880b133e105c3a68adb93521f2a56cc029005a0f9256bc9530c5a18ac241856300d1) (ReplayFast.packedGroup 6 0x13f43b9470780261af20abc15700d11a0e00980150d39188e2d485a704f2188c1f14679916e1f5a339c15b0b060eac41f84a28cdf254c40289508cdb09040ab866c810715dc04185788ccf24dc2a08a45067a00ea32cc1af09d918862c189e88a4329bc4a9885682df01840b743ef94de254c13b8279036202d403443a5807e01a2121c9970ead088e04f86fc81eb0edc1d940cb8aa6139448380aa812f0bf448781be806b11fc31640098b7600d400480cb0b7e170412180970eb211e417082810c5a1a142d480f50445090e06580350b7a1b5c47882331051088e536897f0ffa090c44e40cb8012161c04b88290b7e1e0406587c7074a1ee41f8893b08460f3411187cd0bb6130c55b42238bde22cc11182bd0a410e9604b85bf0b821d64004882908f200d42dd83f7076e2b641f180bf0a1e0ea445b84a106b7110443a40cb812e16fc2e08759001220a423c8035018616ec1ad87cd074a032c3dc43a587ee0edc1f180bd158a02821adc0970b7e00242de88290186237c3dc83f115bd032e28585870b060ff41d484a108460f3c30483230a4e27c40e88580812f002401a85870b76032c47880970b821d4c1f883cd06460ff4283833b117221fc1a483a1134103fe2f78628819703fc06542d788820e920f8c5050abe13aa065c0cb006a06a42de85870fa207c43de83f10bb60f3455b84c3119e1f2a0f8c5bd006a06a400485bb07ee1b5c283833b05ae03aa065c035035200242dd80cb029b11e41fe8507067607c427640cb8b7a041c2de8035035200242c385bb019616f436b80090b76113c2da83f7029a281425d885b0635032e3de83f11276108c1e6832310ba18441fe8507067613bc1a488b90a360e84542401b85d622ca004c0090b7e006c06587b90f820fc449d842f08622a0a07ac00d0d41032e00d85c101ea00d4065875503520b841408275005208ca065c01b0b8200241f980cb0ea624ec217843102ff29ec3ad40cb8b7600d40d480f500360b8414082770b5209d401480a707e618b409682fb06b60c3a00dc5c10b7e03d401a801b0f8213fc3aa401b8b7e002406587b900361e02065c667019503fe27f803481d3157c27740cb8b8200243a587530037161c1f980350372051448888e70606006c24982ff00de2b32004c0f50b06002407f85bf0f8203a43e380cb0f9a05fc155813d90961d0a065c0350b8216fc3ac82810b760b8434283f3019503a607f85bf0f820fcc00485c10eb203d44048035050216ec170868501970abc387813d0196029c13c82570d4101262d681a9140213b2004c0f5006a16ec2df85c100121e04074874a801301242df80ff0f820fcc2df87a90f2a170433c80090f8d03fe06185bb01fe03d401a85bb01d306a41db83f910ba216c19d850709de2b641ef84ed0c421c1a024c5c10b7e03d401a85bb00921e043a58783076e17bc2da80e90a0a157c54d896d0cb103a625980e90b6101262e085bf01ea19bc3e687590f820fcc1db85ef006a16142dd83f90a1e012456c87c715ae091c02083ad07dd19be07a85c10cce1d543ad87f1149d199e01a80f509ff157c27f465995ae091c2bc8549031d190e50085b08b1311644824097818616ec07f809700690b5e27684bb14f9076e175825304fd03a60d48a0113f102be0d280688013051401a81b90b7a160c2c489a705fe181430389130d061b0410083790a5e109c32286870cce19bc339822b00a201bc16b80c9015e03a400481da89ff06a427743ef8b020d4c2938323099503c623f80f081ff0edc1fc8a5081eb16f436b882911e200d411985bd105200d4061879d0f0a1f1407a87bd0cb21f44347850511e206a436b85bb067613bc42e84ed0ac216ac2d684bb01fe17b413f846b025e205417b82a90e2503fe2dd80bd137d03d601a882911e2025e0d485bb0a0a02563d98852806b16f404a872f006a16fc0d9872a812b00d417c85bb01fe025c04a80f50b7e17040bc83ef05c21d643a9847908820e942fb85650c510fbe17c81790b7e16ec51f8479116618bc2fb89bb074b11341fb8a8d00260c5440540f5806a03fc04a80f505c20b8c2e086b308f21ff43f788a681eb00d407f8097012a16fc07a83a50f720fc447a88ec874b03fc458809481eb16ec51f80c311660fdc2fb884902c21e8423c83f715c1025607f89cb0b7a02543e584fb10520fbc07f4095812e03fc01a82f909fe170404a85f70bf203d431182e105ca0b8c35989a100d21ff432183a50ea605e425340f589fe02542fc85f70b7e025c07f803505f2030c07a817910821ee4458c4790abe18ba420c44d08a21e8207ac03501fe13fc23c862f012a17e42fb85fb0b2a16a42e085bf012e16f406185bb018203d41f888f511da15ac47c88b1108123b638781610445210606084790c5e15ac47640f5818211e431787b90ea61b9c2b588b101ea1ff425340c187ee0ccc50240958b8200d407f84ff012e0be406185bb018205e404a40c18b8200d407f84ff018603041e1884105c20b6c17188f98d6623b63fe86c4908303fc45984fe8183170406185bb012b22cc1708753076e0fdc23c882b15b216dc45982e105ca0b6c17180c10ffa025442489e50f26113412e44ff812e03fc01a82f90b7a13fc3de83f102f223d4389816107fa23b227fc5bb105213fc19d884091db16f441488f10dae)) (q (ReplayFast.packedGroup 6 0x23b20b7c16f01960a1441885d3017219bc4a28879102a195432c44e189c21dfa0c0c1a90ba2283a0b7c831019605bc0d485d1050a02e433788f3126d05be0b785b30b6a252c0c0434f80860d3a0b7c5d302dd0d3e198850d069d25c645b81d292cb143c48e44e1895e13d4270416f81960a1405c816f10f223b44a5c7e1127505be065894b050a20c405c887902de23b40c0c6550f6d05be14280430172038413c816f12ca026c0c04279850a02e439c827892cb143414280430172038412985f510d202041a980a3099e02442d8494b819620c44a2c099050a02e4337893790f20c523f3c18710ed0bde014802b00c6019456887e705ed24761d68350922f04cc4d6466f817217a2065c0cb0cde1f0441885d10d92216c19d83b30172245c1f0812f14160c7a47cc4471591032e065866f123a1e044188a368197032c337872b121e1c9404f809b0df21a240a0825514322af2065c66f106224dc48785d509e623e404f80d70e72251404d85d30172205c1db831507c611ac065896c928b286c3e648f991f21ee249dc6550f7124de33788310ba602e448e809f0136205c1db8739062a24dc49d893f9386035a49dc2bd058a2af43b6493790ae12ec25b8a4b0f8d24763378831121e1ee42ea88f991f22aea337c66f122328cc393466f8cde22ba0c0c5f50b6a094c2e980b9076e1f9c53789bf0302215a450c3310a120d22337c66f1142243e1f688ba90a713e42ed466f89b2214c33748b5854a1c52337c5d3017219bc0ba87e690a7214c457ca330e35214e32a8853114328cc38c8725135a027c0a086f890a7094c32a8a330e4a034c04f809b0df21a242e9879d10a5215e2fa85b50b61214e0ba827e8f3b050450c47398b5e2804475416f824205bc17b467385fe0bf4039822103ed167604c801682af13cc2ce414b8296055a057cad1015e09d2337c2530fce266c13c46598e12286c3dd462191761f12036c06d03ed0e9601383a48b7704d409f8648838308940e043cb813e0f2a2c3c5d11479081e103865b0c29160e0f5818c879702643534397828223820a6c52f119903fe2e881b105ce09fa067c4bb0cb1002606785bf029a1f0441485bb00121bcc1ff85c10eb202e423c83e1005a03fc3e683e3076e1ee42d385af0b06201c387867312a6215c319839704fd03fe23c80b907fe0f8c2d383e1005a03fc45982190cdd053606785bf0b821d6400486f3017220a42dd814d05c22a9412b82550d41053606785bf00121bcc20080cf0b7e18842dd80090de617043ac814d0c8e1ee41f6882901720a142c383cb0bb610c4279870f0132010c42289f514021482310c0cf0b7e16ec00486f30b821d640a686210c8f0a1405c86b70136280445086a0829b16fc067872b029a1f1c32388f50f71191e06785bf0e5605343e3878100121bcc39c87cd1226191a39cc0cf105216ec00485bf0de60fec2e0875901720edc1f1847f15b213ec2f785b5013e29243878ad708b227ec1d6821d044a1d0c4a5809b15c505362df80cf0f020534310c7b907da1ce431087cc8e7316f456f414d819e16fc39580090de616ec1fd83b7029a16dc56c8225066214243a1882f0a8a135a323c09f0e1d05362df80cf00121bcc074c09f13f61c3a067c5c10c8e16ec06781a901d2053439c40cf81d2033c39c80090db602e423c83ff0c39131e0c386ba81d3170432380e9098e033c3968727019e002436d86210f39131e2e084c70c8f16ec39c80090dbe033c32387168e0f2314349c8530c59191e200833b0086141c349887f06a20df44d0847f1169131e38385bb0172131c14281a90c8e09ea44bc3150d6d131e39c8707019e1c9c2af84c70e4a243c2798897080228343b9479d81ea1c92383c009019e1b6c074c1a901d21ce20d9c459026d033e06781b903661ce2323c5af076504de00a8706819f04dc0678401019e0fac00489a90de104de39c80cf07d6176c25984f3026d033e067879d0e7217042c185bb115e11e4488875b0abe191c3d985f70c0e26842118ae0922328ec39c490781721872457c0cf0f3a1ce42e085bb0bde11e431485650ad622bc01480b9100a2a8c2218453134122be23c83e1005a201455184531315033e3ce8583019e1df448387830c0e10bc21a88ae920f241c067877f09f61df42e0874b0f3a1ce4263877b121f0fb42ed44c78bde0edc35b85b501360c54500891c819f033c483879d0b82131c3ab88f50ea9033e3ce85c1019e131c3a987550eb6244c2c2c09f01ad131e39c833b141a247a067c9070f3a1ce42e084c70ea61d5404f80d70282033c17f44c78e72161419d83b30d6e28340de8599077a1edc2638527110a243c07c846106fe00ea487c7390a062642483c9070372265a483c79d11f30ecc42d88cf005629fa278c3b3119e06bc278479d801223e42c2879d0de213ec26483230676219a47cc0090f3a1bc427d88f90dda25ac2ed48f98012170436f8739076e21f405e855f13b21af23cec4b30e72157c3ce47398b7a002437b84010b7a002437b88f1017223c4281885b0e7203aa47ac3ed135123b640a86b691cf0a140d48a0313f1237e1d6895a9057169c41540358bf200d2458c5f712e1214e2418068908309242c0427d835209f40e9481581360c520a8c16302a201a2404c0b90cf91fc62828a268f6717e423f86288f3b) (ReplayFast.packedGroup 6 0x1d6c42c89ba916b16f416282bd15922b1c16288b50e6612c427984f509f61db438c81a9050a08ec49048b5857a1de443584b109f622d2564c5bd058a0af442c8ac78ede1de4560ca4b0e592af637686f5058a1b8453dc8590dba21ac52a49b9936612544dc820681fb038c07e432b85fe0bf4195814314f52ade1148302954f0f64551c32d15dd25961d4896511210d6e1ad889095371edc42c873c952707ac17c8a9181f20aea546c2a70e79024e1f4809308412a0e07d8939145229fe1bc843e8a5714cc295868694fb17f43c94a7b8fba080c30b4a6f8a86135a536c09d002d299e22883d9013a0c6a52dc0f90141294628788b7114929260a98a52924b061415941ab835609d2173c28505d20b9c45b880500d200f449280e092b312cc27e84d7019e0c6a40cc46b12b20f3a1b3c00910320bfc381807303fe0d9a51dc13311c1092e2f58a3a83e708240f9824a8d3725b453b4663896a14dc28b419f84a223540198617040a14640cf84710cc61a6a51fc0b90de928f607c80a493bf00544df48e7874a0d2a2c7c9df0ed90d9e0fb810f0222163c134419f84a217ac0cf88d4839708841b341c78396071a13cc40104f109f62e8827c8b8f174447344df8b8e137a290c5cd0a4120262e98808873300241cc41c78352071a383c5cb0e0d05c600481709477002452d42798ba609e213ec28104f91b162e68ad68bd3174c2f445a383721b1227bc0090bad137e27b84de8a430a1429043ef8ba20fba024c5a3009103062db80c08c47173431146478ba6191a486c0091219250e0b2894292cb01044b248098506202251bc4fd1581253e004865489a30024268470380121c0a1ffc3ff129d222e2e9888a84e3121c1384589889e162207fc25301fd1ece2e587b283b717340ed46578b9a195a458c5c91161033e2e880ce906b12fc41a4a278a822a9a501c453140501b601480bf00d1007e00f806c91a3174c4684a2583161b7250bc18b0e89283e2a689889407110c09b48b5916a1be24e2c2a50e8526ee398886b054a1bf20cfc29302e705cc0cf41bf832606fa0e3c1a5038e26162bf85810a7214524bdc4530c2125462e78984929703840d28804928b16cc285854111ae135a4a1c40912a124fe287883892570ffc4bd48fb8852181a47bc08d0539228e2e888f6912b184c1e182f908d9222e1df80bd07c51c4e2a988948c9313d442e86f286330c6418984cb0f21191622589428bcf154c2bd436794520d9a2ddc2a910221c2a236c03108da1bb455587b488db00c44e2427187e625ac376414782722b2c0a342438a5e182a069c09b1521032e41785168063032c018875d0f0a1f1412182710f7a11b4418871302821b5c1db80430606208c10e84f3013621dc45280d310fa1f3c49481870f9511b601888fb04e300c44a542438062032c397875d1466208c3e784fb158d021e2ef8242806300c406587550efa021c3e185d707d6177c165892308d626ec3e08243904605c6165888b1439021e06580310eaa1df40438243104611b43df84f5013e1c2c13882cb0d8e1e8c0dc873f143a0bf417f81ff045204d4324818f0ca205c40cf446d830e2512043c0310efa032c3aa88310596021c3b485eb12be208c45180a7143a185c0c984db08d9021e01880cb010d11b607587c084470bfc0878672810f1d543be82cb0d8e1e8c06182a90e16228c17f8135143a0bf40ff85bb0c8a028c04380ac806311b4111892b08da0fec1db80cb04461d2c121809b0d5e175401882d10ebe0edc0c3817b0efe215c27a85e6806300c43c084f5030e1dfa111c46d019624fc11149a78246121249fc46d013e24fc236824301960edc04f86fd1386262c2ea809b0d76131c3ab84f5141e1d62236c0cb121e1d4c3bd846d14061eea236c6550ef6269c061899b0e120aa42368766930f061c35343b187620f7a236c5eb049a0b2c451829508da18640448411130d02ae1ca8393015510de2ef82cb144a260c30380fb0816175430b84370a2627d627d835c8487090c065875513ca090c06587271466265c3e049e58fc6208a495c7830bbe027c380843513c90e6649584d08487090c4fa83990e02286c3c145e78b9e1e021ccc399076e032c121871b0e9620c42f382d10ebe026c3578a330f02283e2e78a0a8bcf032c3a583b709a2029c43e85e6941712ec42bc25910ad00c643e833b0061280e51285d7091224e24fac09f0731088e4fa822293f313ec41149f58596270c2c242238eb6286c11142438732032c04f82430e2e266c37c42438732032c04f8243127f0b2c49f4243946617543ac84fb0485279630387828bcf200c3c0419b849a164450e819b0bcd275650d875a8783096c1e049d38a721b9a4e6c2a50e61272e0ff8203139a099a4ddc33b0c3a00c605380309323081413343999322032c2eb83ed14661ee44cb8abb0ba900c62e7826504d2064c2c780310c2e11ac2a98398934f032c48787528b13111c2c4499b8596270a4ccc021004609924cac99509d92646487872493170b2c1628748838306640e040cb931619644c58831146e032c39780cb14661f3a4c5c0cb0f7a032c4a5c6550f8919be04c868c84e306144a2416f84e209ea065c16f0efa032c418866e928b026c00b4937830e005a337c2850172010c0708133135a1da450c87788cb30a142e980b910f2))) (q (q (ReplayFast.packedGroup 6 0x26ec2438253021602e42e98097844a238400f80968217094c37c80b90ba6026451c827e8207021c0cd8a170336040c043850b01fe12fc4dd83a905ce042c0f185df037216f42ea8171143a067c0c9858e83c716f4398823b0671066e0f185bd137603fc2048043127e0d9c3ad833b0f9a021c2858a9906461b4c3cc87ad0206175410182ff027e04d40b8858b0b1a0f3c21c819a840726ec07f84090086078c043850b0daa1c4404c87e683c726ec08184870406078c4dd848706ce080c35885df0b7a201c088c2ff022219ca1b3c0ff010e26ec173c2850a161024021893f1492061c01688b710ee074c058894a8217042c101c5df038f16f44d9410b9376121c08180ff010e142c08581c703c7177c403899906cd071e263809910d61bf2085c7790812010c173802d127d040e07f82c50596040c15e875b0ef21dba081c86b05960b1415e80ff0b7a021c4dd88bb0216040c3bc86fc821709e43a4410382b60fac2ef850b0752010c54c893f065e00b43bc80990d76040c08584a28207096422280150bfa078c081829c8217142c235847308f6185400a88b70aa614dc2bd40ff810e26ec08585b3038e1b6c07f85f3088626720e3c1c70216021c4dd85410a160bf410e8850838f042c04389bb0a82235c2d986a505f20af416282cb0dc21b7c2fa8253133a280c2e985b1077e0db40c381750789042e2de80871376175c1f5810b0db628cc37985cf0676274445c8867065e04da085c087144a071c08589830db5042e4dd85bd0dea071c1d485d509e61a94101810b116e0ce62ef80fb0e26185a101c9bb090e241c37486a30ce6071e48386d90dea16f404389bb058a0b3c37082a50dba071c36d88bb07d60ea428585df0d4a1ba4372848701f624e451482030a4e14cc2118429092a128c348814f067222dc17bc5e70c29080e285846b08e611ec30a88b70aa615e42a18537026d071e16786f50bbe1b942de89bb090e12c427c814981f624e45148533085226e207fca330de612cc4e88941026d021e04381490e4a071c3db86c30f3e1bb407f89bb090e16f430982f904060d9c3a942038baa175c27a87b900860bda0e3c0870dda03fc4dd8149038e16f410142f787d60a142e982f7149219e20e3c7250f6e16f40e3873d0476175427a87b9008629341118752886f0ea4287857a838f1eec42c87b68293021c39187b6810f26ec0e381490de21d5c324870d086e1ca404388ad0f91021e37885bd0bae0fac021893f0676021c3e344378292192438686f1137622b40a485bd0f4a071c3ab8791086e1f22324c1490de216f407f89bb10d61f24101c5d509e619220e6c8ad01ad05260a480ff038e1c8c0e689bb0406143c324c3a908121922101c4b109e613d4101872a8c930bf417f821d026622ac221887484070ea420485cf13a20cec1ff88b906a226dc1d285470ac215da0a4c0ff038e1c8c0e689bb0cda16f40a4872d0baa175c27a86488293121c2de85df05fa0bfc42c80730c2e044410181488cdb12c427a886b0e5a1f3420488b48c931f341f588b4844702ac4cc85bd05fa0bfc09f813513961f720e6c9bb090e1a8c37486df0e46073432486d905621b7411184d08c9326ec0e686db0b7a0be407c85d50bae13d41f589650de5073637486a3090e1bd44358366838f16f44dd81cd0c92071c3368729050a175427985d301720ea443c8893031d19b62de86cd0baa175c51984f307d6138c3e341c78c9207342de89bb0c260be42ea85d709e613d427d83eb0ba6071c355872b09c70ecc2cc84e2838f13cc14282f70752010c52481c712e119260e685bd13761bc42ea85d709e613d427d83eb0de6174c36d86490352274419d88b909da04dc43385a5111d16e6287857e839b16f44dd8abd147e0734366870d02b616e42ea85d709e60fac05c84e30f8e28cc3f5872889c7174c1d9885b067616bc2d380cf137d073651f8abd13760be42de86130baa175c06b84f309ea13ec1f585d309c61cb442c81cc89c713cc14282f70752010c52483510132294418a41cd8d561cac38a866d01720cec07583ff09c5052611581cd029128fe55e89bb147e21ac3e44a3f958204a443589ad09ee04cc1f58723147e1cb43f5c2850fd52b0643586d508121c8c39687790a1e0b9a55ec5bd13761bc42ea85d709e613d41f586f310b60cec1d4835110ce033c013831a94f7003435e490790d61bd207fc2cb1376184c07f86df155216f420485d509ea13ec3ac8717116b010c19d893e81ff22d416289bb14f603fc3b58129115a1bfa07fc9bb057a29ec2de890708120ea43bc87290baa28cc27980ff0f8d241e4dd8a7b081216f415e83a90ef2175427984f509f61cac07fc0ff120d29ee2de88b5058a26ec17c86f10dc20aa42ea85d709ea13ec1f586f30db6259619d89d11406259245ac9bb116a108c1658a7b12721d6a53dc9bb116a108c53d89390f9129ee4dd88b508460b1453d89390edd29ee2de8a7b137622d415e877912ba2b0253dc2c50dda1bc43708a7b0de9295652a86dc937716f430982f90062225437648b585960b1415e88b50de21f243db87570ed60ea43bc886b0e1a056c1c58729058a1dac16587570de212c427984f90f8e03fe20480b908f60cec07f83a506a122d655e82cb058a0af42de88b50ece1d4c2ea8779157522d616588b51316) (ReplayFast.packedGroup 6 0x281227fc44f0806041c2da87e5087214e427f837186e20054009831b063e0f6227fc403020e113c2da83a909561f9408285490a4e1284091899d077211d41ec86d70f960c8c26584cd095e13cc3e784fb0e5e22dc2bf8561100a11b221bc55f14e501ee03d8061075a29d21d7c3a306a50d061d6857e81e716f42ea80ff012a03cc2d084f306821a6c22786a50ac21f643b843418db203fc04a844f075e13cc27f83a9112611b2079c6f50bbe20fc07f809509620ebc27985a10ba203cc36c8a7714f2154c37a85df07d616f4352856107521f644078ab881e703fc04a86f509620ebc2d081a909e613fc378843705f20fac07c8341026e0ee41d485df0b7a1a9407d852710b21b7411d857b0672154c30a82c508d61b843cb818501e50da63a6818706d116861f585cf0676287c07f409581fe0cec04a88bb07d6173c50f409581fe168428381a9012916862e8833b0b7a03fc30986db11760fac40583b7133e105c1af8a4b0de102562e8809489ff03e407f84ff07aa0f4c050808b10f913fe1af80fe88db2204050443781fe100c1d4843709e603e417c832d13e2010444842238596088a1a0ca410ab2164c2d085d109d60f6414480a1068200440e9823b031d10de07f8423089e24e437a43af8db613cc27d86f10966145c20185370a861d341dc813681ff03fc37641b3888e06ca15bc285125213fc37941f98012041c2f7846c811b0024048871b1302024438d8009011a175427984f90f0212cc1988517148a149c07d8782811b023404d809f0d5e12dc0c481770576041c3c284bf00e22a7c573866d131d023604681f582120d7a046c6e30f0a024438d843700120284008818d03f207d40fd808d020e1e1454f8ae7110a1f944c783d70efa12d40f784f309ad023604687010d721e0c15b88870bf61e2c3be825b0e960af42128803075e255c3c040918122219e2798857801217520f7c3f30bb10246048817b030a00240f78857013e25543714857890e004400480a105760acc01883b70b96215a0f7c091030e05ec0c28175086e1df400881ef013e0aec22786b9008622ac0a980db14a107be050810910320c8c0f7887a81231abc04d86e3086e219c048818f066225142a0877d11062aac3c28ae7153e263a048c86701361b8c048808b086e00240c588e312aa1df2471c44f08060f64191887d10f5219e04e80910116002415d818b0efe17542eb84f510cd10de00485950b6e16d43c188fb11c61abc0c7809b013a07e40fa81fb0dc61c0415b888704b61df415e82d70f0a177c30b8553086d238e47d85b70efe16d42cb818511ee238c3c248fb801216dc3bf8a4b0e3523de3c18175030a1cd429785570a0a1e02471c73510b21e0a282c50511b3172456748d78846236245ac3310b560ee44f689410a6e263a433c3eb10fa1e0240cc3f714091fbe22783d88ccb173428286648fcf1b0451487408fa71a8427a869c8f330fcc37944cf899e16c23a4c50912391c4e0b281510061060e389818303361d520c1c713003622a41f583f303060e9e17f80c509a1060e28783b70b962b6415e82050bf618ac316855b0ac611fc2418069120a01041d3832d06a503de008818301ee0a72389c2d700350886163822105f90b5e23c85cb13b60b5c3ff419b87e613da00dc19b037e1eec004801b12aa1ed2263c5430b01006e00d8767098e19820cdc1bf0ea61c4c3da81bf0ea609342e0819b0ece0afc13482ff018a13da00dc5fb00351c4e1f988a8833717ec0df8479116622fc15e82ed05de20dc02e819b11de1c22388c4350c15096e12d88f68cff095c33f46fd8a1e15e233cc50f0752100c228867886670ccc53741f1835207c2369c37f10e91b36211835e8d7708a4334467980322b520d2c5cd034a0bc413f466d8ab61492324c5391325179e1de847f07c5163e034842514ad138e00484e28b1b143c0e9407d8abe141445b807d0afd162e1d688e289c70fc40b644c788461ffa249c5390fa510e62a3897a840722a43aa40ef8b960aa444282030a7209743d983bd08fe10842b1862d01de0bd2214c53912090f3e29c881e878b048417a438b80820d321c0c3a908f20e021b3c5430a1215da0cdc7d90fde11140cd855b0ff50b9e2ad820312090b36447854d148508163b482bf0ea9080e2a3845d1109078e1b8801313bd073638884550f85071e0a28492837f0fc427b419b8fb211543f740f7883e03da0b8c8b30e7d04462f188fa821726cc2ef87ac8207081430b4097812e007c07f8087137603e42d982f90a820ea428488d70aee160426b855303f20c8c159821d075210242fa8611084616f41818133103212a204bc9bb01fe073400fc5bd010e26ec081801f0e5a175c51983eb0f9a173c19d89d11172219c19789bc803f21ac00f8939137603fc06b815b0b7a108c4be838a803f21ac16582c5057a007c07f89bb010e14242048103012e042c4c587390172174c13f802b09c628cc3b6410b8596142420480d70216233c01584e31399042e06b8a331389025e38b810b0e31007e08189bb090e007c43589830e42177c2de86a90221007e07f89bb0812040c24382c5059e0b3400f898b0e321d8c43585d301721ce404b401f8bbe071c43582cd059e0b2c08180871376121c0b88717044a28cc4708759003e06fc4674171859a0b3c15e810301fe)) (q (ReplayFast.packedGroup 6 0x46611580970f020144143872b10ae13cc27d81190f8d08ae06587c100a2025c3c081671156108c16b87b90f9a014400486d107ae08ac39585d509e613ec07787c68457032c3e08423012e1e043e6805102ce0a1c122822b061d0b5e3e6809702f2032c3e08051012e21843c0422b9216181a0ffc3eb09ed025e02880c3012e07fc3e7809f098107fe06587c100a2025c0ad8380812f0be411582bb0e1e025c16b832a812f08ac3e6805101861ee404b88070f9e17740ff432b8e560f0c4b9822b0f9a014406180cb00121ea43ca89c70d82175c1fa868b0cbe1254296871e85af014420688b884570b5c11580cb0f8217d43f2844f0b6a014420286d1087214e457483b90d310b5e3dc80510186025c3e7822b01961f042fa80510da222cc23c8943084908ae06587c10eda08ac0f582f900a222b4159422b84561f3c3a180cb0f8217bc2a487e503fe1ee2144c231154107fe02880cb0f821b440ff88050ac622fa115c74300a2030c06587c1098210142da844f0a92184448e89171041014629087b900a21a843e640518a421ee4115832b076e032c3e083f700a20a2414686d105ae1f3c45d848b116e0ea428781df06b50cae11587810a421ee419587990f8d0cae33c8743116a19e4115878100a20a340dc85210f72032c3e086d10656198a33cc22b00a20a3429087b901961f0436888590cc719e43e7422b80a2198c185822a8cc7198c3e785210f72032c41487c08cd7086428a466381961f0429082d70f7108ae06587c10a421dc43dc411981961f04184864680a31bcc00480510d021ee2028c0510b6e014406587c110ae13cc1988819089a11043318ae880a3014445c872a80a31a4c06587c102321e0437980510f2e1f1a028c6bb0f9a1a4c06587c100a2177c36640518d9e1db408c87810d761f3406587c103721bcc00487a90f2a1ff4296852f0a521d0c152870f02760bfc1818607138e080421184950cd608ac3ff805113721f3a3fec6bb0c0a1f32367c1190f021aec3e686930bca1b3c3cc884b0f8d1e6637980cb0f821e5e44886cc8d9f06e408c87810d761f3434980cb0f820cac366c2d70f9d0cae2f286f300121ea436782c506551aee34986a180121a842eb46858d9a198208cc69301961f0427b86850eb21a843e68119127e20fc1af46a1876e0fac06587c10da216d422786998d320f62342c693076e0fac06587c10da2174c35d876d09160bec3cb87fd05ba19fc34286a08917174c06587c1017e11ec245479781961f0400486d1061e227423487cf075617ac3cb46bb8ba6032c3e086d105b22a043fe89348d2714843dc46478a822142290c1bf0de50ebe02180b901d221940a8432d8b9a17bc170862c83ef14f454440e988022532065c0cb01d2223c395413d8b96229c34940e9827a1f340748781048a032c25f800903361bcc14382ad0baa13cc021819c827b255c0fb870f01d21e0412280cb050e056418782ab121604f20fbc0e90f02032c21a82430e86245414f876c833f0b440cf41df875a0184287857f148e162a07ec281048a22742e688c502a22acc29040cb81961c3c07e87b901d21e0415787cd054227bc3b640fd81961c3c04f895681971f1c4ab80091276142436880fd0a82032a07ec50906621b443e6843501df16dc4178a8f09ad03a60778759001219542eb87b907e61bcc323872b11c61d0c11280e881df03bc17c84870012184c3cc85d681df097c17c87cf129e1ee407e85b50bde077c387845b01dd077e07e85ef129e1ee4004814113860af415f876d054e1d0c470872b0bae1b441f583f30de6172c483850f008618b42ad847f15d20cb41d740fd929e1ee43d487950d9e1f344a5870f13f605044e180fd11c21aea07ec7cd03ee1c3c0a082bd110e1bcc21a876d0bf61d0c04d86a104b2077c07e829c9297252c4abc19b0de5252e4a7809f0f712516254847b0c6d24fe2ee85df121622cc3e7491d8be617c4574490b8bca177c3b682db0f9d241e2e5862a8983025c3dc448b87d60f8a206c09b03121a820ffc3c3037e025c1c087ce83ef1ea43ca86cf0377170408dc5d50bae0afc12885c104ce09a42f286050c0e0de43d382ff03fe06ec03980c5021e122c3ee81f7138e072a08cc4870f8e1f341e182d70f9e177c12685c10f521e5420686c101f6271c29682071372046c08c8268881b177c12685c10d82181449c85d50a5a1304206843e8d331a64239832d0be214e43f248298846113c49c87cc8f3320a43e080310f31235e2ee85a70b2a181c46b85d691fb0e2426b48fb878623de0df809691c71cac36886550baa1ee427984fb0f8e151406548b9911e1f1a45ac2a50ed922460df87b911221c3c4d7876d11de0b2c3ac82530186174c1db835f14fa11343d0c4410f4122460df8ac50f71220628185590af1001e003877d0f0625dc3bd84f707e6027c3714007800e06fc3c18881111e1dfc3bd85b710ae13cc20188b50e99001e3718783090e001c44088aa911f13ec42b488182f211443bd440d881a164243dc009077a0f7c45c847f00610e1e1c38334901f0efc05983e48fb312fc0c840ad84d6099c08b80ac81e703cc3794797895211ac23d86190f170bec47e46b98bee29ac315469b8b26242a196c32d15d515a62fb8568869f0d3c0c383148cdb002441985168b43113c2da8403111e) (ReplayFast.packedGroup 6 0x106c482850912790d2e2f785cb14b2054409e824907361d5425f851508021dd41d6803f070e0d2c19b889a8bd317bc2e58a59027a092418782bd100614521cdc28311390c9600481b90dde1bac3f185d90f6a0fac3df87c50d8e1e8c1518769064a1d5414180b90bd20cec43984af078e092a192c8d5000a0c940c980a7051a03aa192c873064a0e6a375c1b9055a1bac0c6817582ea1302375c5b30a820a8c3b48509055e1f1427c85db07d61e2c3088a690ba20e8c23084170f2a1bac3aa4795850602e42e985e9067a27b41f1478b8b6616942f985f1128224123c3c0b504e90036143800c8d670a1435943af85621c2a1cdc199049a00241358803022e23240e1820100de0e6a006c00d075d04f6006813c81fb003407e40ef801a03ba389c00d0e250da60068368829700340a5458f801a163a03ec00d00f91e060068a508d9300343644151801a0542383c00d0e0d1b1600686c484fb003413e4233801a08ca17dc00d05f51dce006897e823f003408f45cf801a173a28ac00d0a291dc600689aa8ec300343b04507801a141a3b6c00d116d1d6600687868c7b003431e431b801a0c6a190c00d06410dae006836a8e87003443b436d801a0db218fc00d063d11a60068468892f003424b471f801a254a212c00d08491c3e00688a68d2b003434a4637801a18da291c00d0a451bce00688048c8f00344174069801a01a21b0c3f907bd070627c81c0812f003406086bd05f20d841b5836d0c2616f4018809707ef16d438f40c181821c3c35f40a188b60282188c3f91529030618880c1125d0c4606080c30e5624e434640c1801a0fdc0df86a701860dac1b6842309ee1e6c060869d0d820c421fbc5e30c0e00240df86a70186108c27b83eb0f361bcc34e85d507ee13ec344431181860c7418883f30e561a3405080fb01f229fa1fbc00d001206fc35380c306c20dac1b685d70baa0fac3cd84f506e2191c1fb472b801a0c7c18a83eb105a1e6a38fc487080a16241b8470f81861b5c27b438b8a1e0eb41c546f3801a0c7c2db870e87ef003418f831507ee1bcc2c9870f94ce0282379ca2307c91b5e00686bd06360c7c1f583f10f361a9c2da87ee8cd7158c171862e89b3136433541df89b2077a03dc4d900f501464408050886f10dc0284095812a0142332c66500a1141628280508dab2364028407d80fa0142249c49300a107c60f88050859b0b3402846d1949a0142367c4d913091b364a880508d93256402846bb94f20142359c8a300a11aae52f80508d4b282c028418183020142350c99500a103d607a80508b0f161c02843ef87de0142278c4f100a11a66409805080930124028469391be0142345c7f100a119e645880508ce32264028403b80760142333c91f00a1198e33380508cbf2bc402840cf819e014213ec27d00a1171e2e38050837b06f4028464790ba014230ec61d00a118d651b8050846708cc02841e183c201422f6c5ed00a118c6318805087670ecc02844ef89de014208fc11f00a1174626c89fe8b9f18d402845c98ee601422d7ca4300a115ae47f80508acb27440284561948201422afca4f00a1156652280508a4328d402845158ce20142283c7f300a1140e42d80508a0326c402843e787ce014227ec9d900a113b64b6805089d721fc02844e9932e0142273c8c300a113964ad805081d703ac02844c1919e0142216c42d00a112ee43e8050835b06b402841b1836201420d3c1a700a112e627280508347068c02841af835e014219dc33b00a112ce2b08050891715ac02844398aca0142206c55900a10fd625d8050835306a402843e98b9201421adc5cf00a10cae280805085b3141c02842d78ba20142146c50300a106d626c81b4836f13640db427f89d60142115c4e900a10466276805080cb139c02840638abe014202ec4b900a100b625980508057136428a40298fae0142013c4fd00a1007e29b8576801f13e4516400d801a22a400f400d803e018c016800f005200341f5802b004e0edc40b83e110fa172c242841706be1f4c411402787d600b4013885709e620e2015c01f0b82003c00686a70baa13cc1f5802d004e0fb441c86c8803f1acc2e9801f005a00a416b84f6803f00ac115801e8057003c00686af02321acc032806300ba00ac014827f04f6002414688370bae00b401482d787d6205a146c6b3001206fc35285d707d61ce213fc00f001a1a34359802d04fe1b2414686a7037e0b5c352428d84fe1b2427f801e84ff003c006827f129e1a9a13fc487001e0034359827f0d560a143cd84f684ff06e414686b3005a1ada115c2af12dd032e27c85d8803f032c36a85e50d6600b4007800d04561a9c13f86af037e1a9400f868d13d21b2416bc479125509fe00486b3005a00ac01482d70d4a0a0c13f42d7801e003411581bf0d4d09fe13d82750b5e0af417083e912fa1b5a115c6b3005a003c014800d102e1adc1fb8a7b0336005a065c6b300ca018c02e802b005224cc12981db0dae032c13f82d9001e00343578119812e00b401489e1102d032e2e986b2812f23dc353405180120144395822b0ba9014606587590232025c3c080510da20eba065c11901961f0404b878103fe01440b386d110ae08ac395804301c2029c05b878b09a108ae27980cb0f82025c3c0822b03fe01440b386d109f61f1c32383a91289))))) (q (q (q (ReplayFast.packedGroup 6 0x108c3054001804a1cfc004824d04d21c0c0878103023e1efc0c987a30f1a1b1c062877d0002175a0b9c5690ac62abc482411f8a5e155a000c50b004a0914000811512d6172c3da87c512ba0d7a000c025048a002408a896b0f6a00041af83310ed2108c46b89390c161f142938ab10b1604f208ac2871241040e0c980250f1a04543e285df0012040c0444115804a1e8c3c686c707d214142d280c50efa091452c85ce821f1c0c0c9824d004a1cfc004878d0e4e1fdc0ca80890f8a043c3f185d4821f009c01686d4811300242ef89230c2e28a449c80fb08160de432d401d87d2018c315400b955e1542000c0250bca0a5408a8089052607640ea81d70f461e3436386610fbe103c1bc852f03da112431d800b0cee0004193801c818b002417e82ff0442175c5148073021e03143268673138e1a1c295843c81a30cec407403380c618a2017c4f500c613ba014c3f9097500963e1802f04f60e1c012873f0efa00a439384470be616d40048611133a0abc15185270f7e1da412785570a2a047c3e287550bd60b4446a82950066038c0ea81d902e615b4328846b0d2e11c430f40298772111c2f985b5037218444ce85270f7e1f8c1824025870e09ec01787c301a200a401287271466079c02e87d90f7e14f4013851683cf16d42c4890503ce2462184c54d0a01092e29e832b0ce10096012877c81530edc050c33b06b62822012c755049a1bbc1e18009048a0284157870b0bb20fac28783b707ce09cc1ea82a3151215e43b487bf0aa6156c25784dd0f8a092c01282d10bd6001433d82950152039c1da41e78be2162446e89048143091427980a10be224142a383a30b01028612285b501421efc27a82730b12246448240a189e615044ce85790b12079c20640298efa028439383b705021bbc004824500520fac1f382330a1e17c429c8a8903ce162c2bc87bf0d8a154c257899f066e1372014c3b70bb213cc01484f50f7e0f3c1fc8a8907cd0286194877d014206e42da8009067e0f5c1f583b70ba60f9c2f885390d7216c44cf851f061215f41a2857887cf16d42c48aa6867f174c33f8a70814306e42da800905c20b7423482df090a09241d683d707d60edc2e9888b07be0cec367833f01422812068c38704f61f0c01780d10322150428486470a2d0f5e39385d909f21f8c1e9c3310ab10ebe2f8805d081a1492068c0d115460ebc139877c875f17c42da83d50c220f5c068c77d01a20f9a0f3c4f503cd09ce16c827281a30ebc068875507a6208a1eac5270a7a155c3df43d38b120f4c27a87bf079e2a221e9c4f304e7091429c840d0af103461ea83d30b120a1c2da809b002e12f412a85b101a20b74234827302a200f407040d1850e21b405a80d105f60c3a1f3c3b70b6a101c1ec43af8b6a169c2f8858911b50e1e13d877d055a1f0a14cc3f505ae09542d8427b805e1f0c13d85b50532149c2a085390a8e10a43df87e30b120ee4182c5db07d60f6419184cc85331c9c17c85b514660e1c39f83050f8a157c442858908b60acc14c8492870f1c9c51982f9054e1da41c387c50bde0fa4031828d00910e1e30982c3075d0c1611282f90012184c01889c10dde16ec3b4427b805e1f0c182827a8697156c024430592521efc2a0835f15121622161c2f900121f1401889af0ddd09ee3e182f9005e0b0c2a4827b0f8a22ec004827b00620b64182834a84f717bc13d42c385860c941a582c30b6a0e1c4428620870f0b0c17c85890be209ec310434b869615942c4427b87d209ea1a5c3eb0b6a28142b28aa2864b16d42f98a9c860b0ee41f584bb06b60cec0458a09019e005a161c2f90012151c21483b905860c143e2803111760fac48184ba860b17cc17c855f0a421db415982f58d261092161c54708520ee4154876914da0b6400481a307ea14143e285eb11760fac31841f9880e0da20f3ca890f7d02be161813505fd00be3e180af0efa00bc39381f903cd0b9e2af8521084a099e3b6869283f3149c3da8009112a1f142a0854708521efc3d9855700c5079e3da80090efa22543e281f90b96079c2d987b500121df444a87c504f61efc25784f5037e1bbc2ec83eb0086143c024855309ba0cdc42241e783f21ed4004877d112a1f142e5827b037e1bbc44282f507d6143c024855303ce1efc27a84af09ba0cdc43d87db05ce11820f3c50f0f8a01242b1855b0f6a06fc377818b030e005c13381e70ace0acc313825a85eb108c004877d112a1f1413d81bf0dde176427984f5008601243df855b08020f44191818706a6005c1d18567082e004a13dc06305b20122133c88508ba112c48284b50552142c1738579030e149411a81e482af13cc27a80fd87d20122017c0af0f861ed4004877d112a1f1401785d4809318ac3148579010604bc212820d0e3e0bd2017c1b909f2198c3f1402983520b5c024802904f600bc4d240d589e613d41f340af815e06fc3da40af8f861bbc1828727050e091407e81570eaa099c4628801061e02bc03480d50a1e14d2133c24508d200f40ef86d082af0a1c12280fd0f8a0a8c3b488d50326010c2c640fd848a0a1c00485ef01fa1d5412685cb14b20544383813d057a00f426880a701c20fac13381570bb103f617080fc860b1bbc3e183250bde184c2e58a5902a204f4124839b0eaa17a41a587bf13ee1504157830514d2) (q (ReplayFast.packedGroup 6 0x1ba4379876108860cec27883ff09d61fea088c0150157004c18e401781560004004813d0e9e04443bb80170ec6190438281a50dd2195404f879e802f02ac08880170032157c08a82f50abd0456177876c8223044409e874f0156000400c82d90a2a09143d888d51556064c08a86e8827b00641198019035202ac00087a50012005c2f785d707e61b1415b8908815702ac27b400580320b640218004815704f400c82d907d6033c02180ab000b09f4143874f104e0a8c05380050ec5033e1f586e907e21e7c1ad833b076e205c050808b019e0c72055c777027a00640618087038e0b5c055874e838f121c0e4809b063a00640e341c98b4e17c42f983e6838f0b6435d85a10fca146c1fb83b90d4a027c492411986b60cec08c413d89fe1e7c0df86e90086102400c82d90676211204ac42f13ad006600c8a330e41006604a84af00321e9204ac009027a1e9427a8094827b04f400c8720834b0fcc0e34149848a045200cc50b001205243748019000219542eb879f07d6016a00cc1490dd2142c204805b008627c400c87b102f61ddc12284d310a105ee47b879e80330ea400c86f3070102ae16580aa829300240a4895500010526061850b02de16dc0a4833108061134502416f80121a043cf41498b6e0cc4444835f158a1e8209ec00909f20252088c2a30ec502561c8839509b900c61fa87af097500be19d8846802f00bc000819b001200c400b86f50dee26ec04a80eb86be06cc29e80bb896a19b204ac0bd0129005e0048031002e00bc05d86f7012a26ec0fa80bd92521bc205dc19b000100be00480310f0a000455586e2802f0004004803101ae221c50d86f68003005c0008148804b0e8c01d4001817a009431a8000804b02ec06180bd004a1df44dd87c5002e215c27989e30fc50096012802e817b005c48840bb81761ed2012c0250f6902ee0df86ee804b009421d80170e4e00040f587a30f1a201c32e88570c1604442f0837713e900be4468000802f05ec3b480010012061400b80bd0f7e03ac017877d02de1c2c11c850f033e04f406a82890af216042ec80690ab60e8c1f580bb120a172c2f3419f8b162b0c349413d800214ec2a589050bf21c3c00e84af09ea16fc29380250bca1314304883d0bb20c8c21187b507d61a6c52c813c81d7000453187c5004a05ec3b481b9033e1d542e285e501d612c20cfc7c5005e1df4258819589ea08ca0bdc001005e0a7c3be416f800200bc155877c81d713d40cf402f8002062c017406f850a045a017c00905f201bc37780310f7e03ac1428755039200bc41140eb80120be403786ef006203ac0008185002e045c3aa882309ea175c1f583e901a1045e058865681e3085c0db40eb804a1da403786ef05f200043d1878d0d8e06140c580170f7e002401885d5023613d43aa83e903520adc064c2570ea101be000806f017a1efc0c2801701d6002406485d70baa0fac27a850281d70a9400040c98eaa002410283a70bad01be03789290f7e02f60c5800080df1c2c4d181bf0f6a06e400081eb0f461b1c05e8755040623bc1f582c9058e0edc25d8303014e1f7403780c8817b00040d480f10ed2061407580bd002d03ae0ed87c509ee12c41f584f301d503c638582c309ee0fac28180f1002d043e016866c81e30fd40d1850480070b6431840018e7e009408787c5000221643df40018002000c0878755001200c405c828301e2045c0b740f18006043c3e280250bbe004404d87b50b3a03c20b7c587002d045e49b8910821f000c0008755021e045c058806309fa005a08bc10f00021d542e68003022e052414281a910f205ba0a4c7e310ad045e087802500021d540018063022e180401384ed0b3a0aea08bc5cd05060b84231865e821f000c0008755021e24a43df410f880202e42e680250a12215c27c8727050a016c43c86570f6a1da42ce85e501e3201c38540ad89ea233201cc5a91549000e00087550e7e13dc4b587b5000602b41af80390a4e2ab433640ad804a1efc3f1814c800725ac3da802500061efc1af842312721f1454783eb12d61ed41af850f0ba619b454485ad02f61cac045888b0bce0694241890500d201040814039818a0092001c0250a5e155c19d81f110b21f12000c8a900061c9c01c850b00020af4012800907d602b43da896b0086043c0a4811701e20f2449c87c502e7172c01a41178086142c1a983a3120a14dc4418117030e164c0188017050e02cc2b389a701c10526021850b00120094191832f01e2241408b87c50062177c1228287100e22942ce870a822f0af42e5897881e3097c012800901e21c2c21d865c81e3010c0788245050e22942ce40f1877a1df401880f10409043e3da82bd00120094300817905f200c42e581030836117a081c38306fe0d4a056c03907d6000c393850b00b61bbc1af80030e4e00e42858001057a097c0128601084624e43e285cb03061df4122841b02e621d4437813d074617dc482405b8086061c04d874280731cfc00087bf004a0af4297811f0c0a21642ee801d0f89000e0dc89e50012175c39f800100721ed42db83eb000600b4012866d1282149c29b8905077203143a6403992be000c01280090f1a278c3e285df05aa0522001c24d00121e8c36384f90332003c46381c304d6089c10f8117018e016c325863f0ca600e400180ac818b) (ReplayFast.packedGroup 6 0x114e17c843e88a309a41a8444f84f60002226c2a10ecd005e28780168897172c0fa862c88931db42bf44458a6e150c37344439196132a1d5c2d7075510ae00485d50856021c3db855309e613d455d823b11762aac1f582690af61b342b2854b06121b9a215c939097e177c00481eb0f12110c07d844108561c2430c82c50959110e2ef878908161814220c3790a260d7221fc5bd031a175221ec2d503ce025a1f0c61306c106363bd83e109f206e455d802d031a250445d83eb0aca0cec1ad887b0dcd063627c877b0c26164c2cc818d07c222ec1f5833b097621ec1ef80b706890f86309836101fd06360dc8abb0c260d841f086ec82ef00b420688890a6e17f429281e1031a05dc18d442d896615ea1f0c1b909e613e40b7c16f06b30a2405c84c106760f840d88358882b00b42db8331082910a605c828302ce038439c803f08d21cea0b7c28d051209a42b2835b06760d24260856b06a20cbc0d68015074a211c0a9816e88370d8437b8009146617541ad80d109f61f2c0ba868c876b09a41d0433584d20a3415b833b07420d2418e87db06690d861b084f6874305a40aa83a086c30fac1f983f1076a0d843de84b1146613cc1ad833b04d215941a4832f0dce0ef418483de882b18d44a08889145610461dc82c30e990f56198835f111207c41618a84876b0fc40dc83b506c328cc1b043b58f7a2aec258436187e60d561db835b06760d841468354803f103400f403387d200ca1cac5f70f1d04461ad83b7022103f627984f901f90df60f882c313410dce3ea815c8237046c14b860d0b6617c42f981070a02025a08dc297023617c42f98107012e18342d285b306e60ed438d4373820e13e4258411b852e041c2f885f3012e0dcc1be85f50bba0f542de8395049e0b1447b878905260a5430c861705fa104428c89dc800b001408d41bb800a06ea207c0050a5510260028a82839700140e54405800a1f720a3c005028d100e0028668832f00140cb43ff800a206a1aec00506b90ff6002843e87ef001424a43e7800a19321ebc00508290f5608385f10be6025c306837d0b4a16cc51988f7076a1c921cac8f70ecd0a5e2f885f3052e06e4156839514550f4e0ec831c872b28cc09e42978c1a041c2d285b3072a0cbc14b84d68793059c194418d802206321dac32f15150eae0d48698872b18342f985f10b4a16cc0098015136e0c6c545439388d22a921c7c1330639025e4c78013002a025a1bec60d0b4a19b20b7c203067d00660df86dc800b0064002410b82aa01a204ac27b02d20002018c1f5064d00160858031000a1eb41c98395012a0cd4532837d00761ec42ef85bd0c29025604a828d00621e7c1f6816e812b02541c0c26906ad025600287ad006202543cf4357851a0d2619d82b7069105be19d82b704d20d22085c10b0dd200c40b7410b821617041c0410b804e0cec260802d0b92085c1ab810b06b10e06278874e86b3100410f8069074a09ec1a8435788020cec00287ad00621e7c1c9838f0c3a02dc03483a506a209ec21783ed0919042e01886550f3d00c600483f9021616ac00c80308217006414685c90216018c3d8435584d20454184833b0aca2a8c1a4410b800a042a0dec1d903e20c9a088c33b06c101f61948081064d001600c800480b3172c0fa89da80af0e040e485390c2101561348326802f09a42c0400580fa1ddc0028017078606fc374835b06761004068887b00aa021c25f85b309d20f3c364405580fa005c0df86e906b2015402c805706aa0d5c200835b067621ec3d881bd0c36009c09e84eb022106f600480050e42005c0df86e90f6206f44fc874e837b100419d8a0d037a175203ec017001201f432a828d04d20adc1d4c327063a048c0b483a180d218dc1c8c4b30afd0e1e1448167063901f61468017001219540f3826905aa033c088405f80be01f2199c3630665016e203805a870304541f341498a1e0522068c40101a10d9e1d18366839304540e4437780c21c4a1b4c48708c90d3e2438460868b121c24240018952000219fc4a300010cae25380008653129400043278942000218ec4ab000105960b2800082d305a4000414f829e00020a9c153000105560aa8000861311cc00042f5888a000216ac44300010b0e220800082cf059c00042b787fa0002144c409000109f624e800084f70eac000426987520002125c49b0001089e24c8000843f11ec000420588fa0002101c477000107e623a800083eb11e400041f1889a00020f6c4550001079e229800083b30e8400041d788a200020adc15b0001057e0af8000838f115c00041a5880a00020bdc44f000105860b08000822b100c00040cf881a22f200bc0170f3d02ae29e8516802f00143908009002e292c3d2401780320f4a002c009002e02ac002879f10620da2002c1150032002405582d90caa00041fe84f7019e00140b388490f6102ae00c8017027a0454004842301561e7c0d28111085a1ec44b486e9000a05ea0d2c019002e02ac3cf8009088605ee32a8000827b16cc18440ab8b660cc422c8447030e092c0554115802e16cc00c80090eee045400081a50dd204f432a879f080e0cc41a78459088e092c009413d8eee045400081a50dd2005c0fc894f0f3d045600b83fd022a1ec40bd844f06d1045600b801907fa00b416c861312c2139c27f879f037e))) (q (q (ReplayFast.packedGroup 6 0xedc1fc83fe872b1cf401a82e8865b13ec27c810f0e810ba638a8361146603d436e4299806a03ec3a340f787e605c201ac73d006a03da136c66b08c60caa129c6370af903de058832d13120ba41368745072a1d0420980f70d0a1cca07bc5430cda02c415086fb04a6173452c82e1003a18b4136874501ee0a641cd88870db9104e00485a510660cca1cac0b11252197c2d28665111e1c52196c5f70d690ba605882e1001216542db801d0fc21d0214cc46303e2123201ac0b10b9a0b8401a426d816217bc19688710ab611fc12dc5b50c92262405dc4590c2102c6136842301761cf405886dd04b61d0422e8745087610bc1f786fa84db02ec39e80b10dba096c3a0873504da1d1408d88fb0e8e07741f583ed093109b639a80bb0e7a02c436e88f7125e1d1c1f583ed017207d441584988177096c3a0826d0e8a20d422e8459088e02ec4c442758b6e142419884070e9a222432383b906662622136c601152202c436e809f0df502c612d8741016200240df873d037217542eb8a3309e60fac1f9841484b7223c058c0b109ed076e2fd801c822f09a42bd40b181621b7400c81170e821cf41f9817d92520d5208bc0b100321cf436e829904a6045c1f583f3076e174c2524117917602c400c873d0b6e1b7414c82530e2a1d1c2e682eb0bf6061c06083bb072a096c0be808b03b502c614c8715050a02c40d0826d022e1d1a136c7350e2a02c40d0884311ee1cf208bc1170ce902c638a826d0e82143413687410e2a0a1414c84bd04ea02c4256427588260ba413a44bd8e2a0a143fa44ad830e19d2136c715050a0a641298735008624a40d482d90d6609b40e9429985321cf438a808100310a6614c89fd0db90ad604f86dc85330ad40cd84ad09ee16d41f583b7039224a414c44ad856a066c0bd835f0e8106be0d783f509570a3408c44a982f6045402a44a785b2068a252c41106be29f40f8898888d310a436e439b850600340a881b50736128c31b42998532140c33a43ff867612ec1ff880a88a300b435043ff825a0d121dfc19912190cde29e8a0e84c3111c13042c181720fec35b85d3076e0f8c500873b11a20b0410a812f0749077e0ef846882170cdc085830e866f05a41874125824a108217dc20306550b7e1fa832084f30a0416f846905f6249a070c50f01c1039e0fc82d50655039627984f90da90386021828908a102be07380e507fd020620082850ba602e443c808111d6203c18f4081850a1ce446881a90cb203842e980b910d2020406c8279092e00f419b8879062a159c2df80af058213cc313857e815f174c05c85bf0582195c3f680ae81c302e43f5403d8ba602e414282890e7200f443484a0807b00f40b280e0866f0a142e980b910f20034357800d0012174c05c828504ae23cc1df81930352010c0748401058221a4407862301020cdc270850d06a61354267418f83d6063a174c2e900d1128e16f87868943010c14480e0893b04a437f426d843a09b224dc16502a601a215dc1eb057508662e58289089618a403e821906510416082816a878b164c314862d04331c7c2128219078912660fa844f0e3e112a227c165089d0dce004851d06e5068e1fa81a302311256134832a891b045423dc2690639117e134857688ab29543704007800e1c02078c8a501e111160b3830e8857061c33743ef84d2056c144831c8797174c234885f0ee50eae47885d4871f0b5454243778a1e09a41a942c181d202e41bb886883030b640d48560829716d40bd8610804b1d9c057802480bf171c0588180804b0be4004802500be1ef42ea85d7155613cc0c68271010e1c941ad802d023203440d186a680bf00940a5875300be11820a5c06307d20be43618789104606ec27987bb0bde01243d9845480bf002402f838e804b00940a587bd0f121b0c3dd81bb0ea60b040dc8009071f17544f58aba85831c9402f801b0dd9017e33281a9050a16b402f83ee829700943dd85e505f200243618789087e0b1439281bb0ea6185c2a9842b07562a6a012c2f90c0200943de843f071e1c9423e82d904d2033a012c3e900c617bc31481f908aa0092057ca33015e1d9c392814b03ff24a43db414b8e12052c0ff80c309ee09c400b844505ea117a0ffc6ed0e12061c1e5414b83fe1db411a821d02960b0427b414b8296010c52987a70ea50b061388269029e11ea057c7670012175451985d709ea1c941f587b7058202bc1148a86858327ec17e830304d20b14099848d00021ef4102876c815f1c943b380af01f20be4361821d091a0bfc1608405092707ac159448d82660504134801700020c7420b8444890f057c0344479856e11e2242c1f9006511f616a81e70dcd05560aa847b843e000223cc26903ea0254335810b0001077e12381de804b018c1468025009217e42fb86e688cf0e0c233447785e60814316447583ea0f7a018c3eb04e200c2017c35b005d11ce15b832688e316f449144658d2a15f2231c15502d201a2230c27109ed117e22f84f6871f1eec22e8087071e118422a445f87d60fcc22f4461833622ec1f5845f84d2115e1848326871f1eec22e8087071e1c244d78457151a1d9a1c7c45d010e0aa43b384f703360fac4d68269071d117608d899c88af07ac07c82f90566114c2fa8725133a021c09d819b0606087400b44558a8e274a1d3c2cb074d) (ReplayFast.packedGroup 6 0x39c2f7854901421b7c2e686290c5a158c00c87e884a3151c29c813703f217bc13d85710c5218bc2e6870f0dbe028437140318bde043401a85bf029600c2086c5ef053213cc0fa80330b7e0432018c6130dee09a412884f30bb200c414cc059070d094637b82690bde16040fec1f508960adc14c40a18b82097c2a385410a7204dc37881fd0dda0ee42eb892907d602820fec5c10caa150437885390a8e04dc29380bd0dee17bc0fc8557006504362ec83eb00a901ce12882bf0bca0bfc3d38073052604340fe840487330adc1a9438785aa0e1a1a5c34b03650e1e0f3813686c3258c001434983ea18ba19bc1f500650cb614685c881ff14e42a3809681e7091c13d857a817b22ec07f833701e60cb40d9845d01790cb619b832d01e603fc29c8a8901790cb619686da866f1bd42ef83370de203fc198834886af061c35e43498b6e0fac41f8a04866f170c079432d917628cc07943018a8a000a13cc26904f10ba62da845911090b9e1ca8aba859306fc3dd41cd85ea073214fc19903260a7c260811989f613cc378833b08020d6c08c880f07ea1a72054c3f901510a7e0c98199053e0d8215ac269070d0ac615880028313062400142ab802a004c18a42a5854a000a153c1bf0de10a7e279833b00c609fa0c5c18b000506de45281b6839b0a7c0f381cc853f26f40e3869e83970bfc18182c9039509e624d800080af09a422b805684b716d40bd8a050b9607d4405833d064d08fe11f80028423116448c420f886a12420f2c29f0005077e1538002811f0834315407b8a1216cc08d828904d2052c30885810aee071c16a81e7041e263c24d855b019e12d4000807b043e01a203dc50900f61d241ee83db0b62023c05141a384d213342ab832306ad067e155800281ef084c0f282110455035615680028163052c2f885f3012e041a028c1151015012618086f8806b14841f480630af218dc0244019829e121a001c0b1006a1d1400c80030e7a253c27b83f10dba177c40386fb02f20fba01ac0190e6a000c39e84f707da0fac13481550c6e000c39e84f707da006439a83f10dba059c1f580350e62035438a8269063a079c16a89890c9221d42be80510a12154c26f874081ab006439a80030e7a13dc1f683f10dba059c05880350e620a1c1518279094102c63a380030e7a02c43a2868f00321cd4001873d129e0adc0fa844b012a1c3a058c0030e7a006439a817909ee253c1f583f103ea0f2436e400b909a1bf2001c0b100061d1c07b87410c0200d439880190e6a17040c8884d0a1e067c2ea870f09ea035433c8063001503de27b80030e8e00d439880190e6a170419888d70baa13cc1af84230cc21ccc16d80f701de1b72001c00301631d1442b84f303be096c3a084fb0e2a0edc1fc81a3016212ea13ac17b076a123212dc3310b5e2b7419b41df89ea0ffc3a0414586b60e6a001c0350e62208c0018741003213cc01d84f90e2a016c42686dd1426066c00b403b805a23a2001c5df006a1cc42e083b710ae13cc27a84fb0e2a0fe425d81a30f5e000a00cc0350e6200ec3a281df0e8213dc1f581450e8e0b2c2ef8019104613d41db817186b60e620a2c27504b6051439985fb02e1096e27b83eb04b60514399842504ea057c13d831d05ea07b4174427583be1d0401a87310b82255436e82751045096e0ef874100761d1437d825b110e1b7450d874710ae09d62e584f309ea13ec06880630e2a1aec33a425b803200d439881df0e8217043f0835480330514399873d09ee00644a788f707d61d1c2fd81f504b5077e0ef80190e7a0cb41af41df89ee0fac17382b50a1209a413a8989065e0d4c1a4804303bd09d613a873d05ce016447b874684eb09d4196c2e7056a07c44c484b50cda108c01d8a8f0e890b9e15a803b129e1cf42db84f707e61b74198835f0c8e215c04f84f311fa0da215ac0350e6217042eb82b5129e1cf41dc83eb07e61b74284874d005e016c0efc1df10ad0ad615a84f6858f045420842b587d60ad41f581450e6617fc1e1801911ee1d1c0fc825b8896113c2124223858e264201dc0350e62088c1e181bf04b6021c3a38741129e09a441184f309ea098c031803b0f66264a12dc45d044623ec3a3894f0825088e39e81450e660aa437d80350e62096c3a382e71392223c11142e7806a1cc412d8747028a1ccc15486fb10460cb4111425b828a1ccc2fa861305ce2a7c12d855b028a1ccc2fa82f9006a1cc41ff874102ae208a173c1450e6617d44e4888f0e2a24a4173441385aa079c174c05913110ad6208873c8533125c000421984d200020a2c0350e6205143a287370d5a06ea0a2c0350e620afc10c86410df60a6417f814505690a6601a87310432170432a873c84330a6410c874708ba0ba439e8395837e021a174c0350e620afc159c2ff0266123210cc5ef056619240fc821909521cf210cc2f904320062159c5ef051e0be40a5873d05660fbc00c4299851e0be40e382b284f326343994259896e09642d841df89f21c5201ac03509ed02c60458674806b00d405883eb07e20fb423440358e7a00d414c82e90162077c0d482d904f10a6601a874701620be414c8745072a00344268281055e1b74555810b120621921ffc5b508ba14241988459088e22244c44299806a1d1c14c839501620be4426800d0dba149c55580168737)) (q (ReplayFast.packedGroup 6 0xe14009801506360c541568205044e17bc01982e9011f239c2b1808f0af90ba6156822700b200cc14d8205131e17341f48625134215f4001876d038226da156c5cb0bde016414d838500c218a42b18278824300cc03085ef02410a6e01980610bde07e416a8121865201f41e28884806704840194165802a004c1c289b7062a0382090c54700c201640fa805505aa005400985cb085500ce019864f0a8e15040308059055a1a0a019c54700b217bc01981f9002a004c19083150ccd039e144838480c307d413485ef089611b4090805900c206940b2847d0655018609083eb00b217bc03082e9069211f4175899d06561d4c1538497098228b2030c12100c217bc01980590a4e15042a3823d070a039c00c84930536155c153429b853615b2090c0590bde1094236834902f6052c0d2832b0a8e04840b581010ada0e12236c1bf08d911d627a8a2c88db0a240184349804a1dea148c26905120f0c47b803d0e5a08940fa82790002158c0998291069110de134857f090e158c2444173878623dc01e80090bae0fac1f681f50baa015413484f3000204cc18182ff043a0af40b9887488570c7c18a83eb08e9106e55f8782839b03e40e642e7800e1c6a159c637088900d627a82b305ae00d439682e7007a10dc1d5ca5d0e310b9e01a88590e59033e16189b6806b09a427a84f3097e033c01a835505cd0ace13484f509e60be425f87170856106c067803505ce10f41594035807a041c01a83ab006510ae15e82cb057e00f40ed871888371cb427a82fd043a0f5442c803c87ab09a427243c7890a00f21d5c54708d90e761e180f9097e028c0c7c011031d0e4625f803d07860e5427b83eb07da09a41c8871b0a1e010c160835309ea0e721c8c4bf071f06e40c8438390d61e0a182c15b01ad034e0cf80d6807b00f41ea40b38b6a18442938304807b00f420d872e807b0f1c3e580b30f7a00f421580d681670f1c06987ca807b134c01e87d10012175c1f5843b0cba010c1918376807b134c05987cb007a097c00483ab0bae13cc27a83eb008609a41bb80cf07060c9c18e812309361db41c8438387060e3a160c401058102ce08d85b309a626742a0850b05aa079c5428889030e0c6c1ab80b3046a073c24d84a089a700241e387cb09a6175a0cec04303391356021850f03390f1e01e825f00120eac2eb84f5078d134e1f6805b0f79134615280d685430a8406b403d89a21bdc0cd803c89a3106c39780810eb9133e04c80d6899b0aa406b403d807a0f561ea86f6807b106c397803d0eb9132e0eb80d689930abc06b44c7822a043423d416182c2035a262c4f500c5130627984f504f6018c2bf44bd8a1e0d0225dc1f1065511c607d85df0c2e11c42058440896f0edc01444ad85be0192254c23b002d11de2e68476894f076426343d589ee0fcc1f887bd094e14241ea44a787e60fc43de835512521f2a1eac5b707a91296114840286030c0432384d685d3184c54f82e907091266208823d0b01124616486f4891301a41028278890f07d4227446d83f226da0dbc1b703a50e2e2c58a6507150c5e12780090bca0c5c3028661145228cc20d85d70a66109c2448206870b00541c244658ea606fc36f42a7854e1eda1c2c01301821af20f5c38507120f6207bc1eb01ed000e232800288d307ac51541e183c2000a22bc635000510663458002882b07ac3f344138c7a000a116c22d0005084e0f5821288231a5400143ff9126000a0cec1eb0339012e02580028483090400142318462000a117c22f0005013e0f5804e87df14fc00143dd83d6154211cc239000501360f5804c87b7153c001419183d606420f4c1eb03d10ae60f582b8879714ec00143c98a96000a11ec549000507ee0fd8002847708ec00141c5847a000a01bc03703890f1e1f582c0877717ec16d844a876b101c16043a187420fb43a983f30dbe0ed438b805b12521d5a02dc50d00b50ed651983a187e61b7c1ad80d105be0a341f583f30dbe0b041ad839b86761a82160c35b01a2010c16c84a70e8506160c2800280a7020439280b905821ce40294387857e21521abc2690a1216021a5c17907de1c02156c2d503f20152145c35f0f75027e3db809f0e19099e145830e838707c44de41958f921edc02bc17b0b6a0edc02b40c7818e070a0b6c5cd01d700c40758271032a1bc40b689a90db505b613386e3032a1bc4075803104e200240b68232832b099c37180eb0b66046c157845d006209c40ca83830ee20d3c20c84ce832b14242a0855902ba16b40ca8281048a162c1e5419590a61b6a075c19501d61bc20cac195111e1b6a0cac2670dc60ab43788009032a1752156c11b06ae095c1dd87930366117214cc18b0db5099e018826708c109b653b86d884cf0024136885709e602f437b85ef05321bc427a855f0a42099c38f4299817a1bdc2f782f90a820d2c22e426d817a1bdc36d85d509f613e433186f084c702f437142618b6a0982086c269051a0e82018c0310dee02f4371810d055a1174157846c821b09a41c3810d04a30a34067410d82f600c437b85bd0dda09a41c38539017a1b8c08686db09f20a8c37082b70bd6093c2ed81550c6e160428486f1095e13241e38590821b0e1c29c80310dee02f437180a1848a005a018c10d00620e1c1348262806300c42a38539026e07e4128826d0dc6) (ReplayFast.packedGroup 6 0x46601b87b702321f2400a82af07da035c21881dc82330a9c3db8a15006e1edc1ca810d82f20ad2082c14101ad011e259821504fd00ee1d68840805313cc27c8029008e00ec1e1802d0662145c513855905160fe4017403b89e600f427c80290076011e014803d0b7a13e407084f3008e1dec32a807983720054134841b0aca0cec15b816f07020d441978079131e0c2419f4047807a13e401481050232038408e810d04d20c741f58046823b13e42798179021a09a408e841702430adc000411d84d2007c0e6801508ce0e0208cc269021a04644f0831c823300544ae87ba820b13e401481b9020a04643dd80d502ea160a08cc90f0079041601e85df13d200f450d80d7033e0c5c226410184d2043419d82b702de0d4418e8045005e21ba014c4fb09f203843bf8029066a00f400a87c9021a25742464029807a13ec08087c90bbe16f427c84f30caa1edc01e83b707f200a431883f50f5d040627c84fb06b600f42de865515561edc3788119076e16d40a280d10be60b7c4ba869c81ff177c2de895d082a181449c89c706f2081c2358a3b067d038601e84fb09f20be407f80e1053e0b2c0808037076e00a40538264820313e401680ff06b613cc0dc839a81ff00f427c84fb05f203fc01b83f9035e140c34e40ff807a13e427981b901fe0edc19d83b3062103fe17c88f70319038e16b81af01a20c7c1d940e189f613e427981b90eae0d6c19d845081b70a0c05c858711d903662db81f1118102ce19381d906e21b9a058c3f3037e030c3b3876b058e0d7c211817b03e21dbc1c284b5151e19b2052c20505e618ba04bc27b02be0c7202bc1e9043500560708057002a0292048c30908e501ee1ce8724802b005416a82b50065015e08a8056806701ec00a803306c602c411e810105aa117407f803101360dac24680db01b204cc0a988e10f021ca438b8035104501ee00a85f300660ee416a845d0efe02cc27d80910e3500ce080801505aa1174019803d006e04143bd8097072201ea04bc031006600f400a82d508ba0404082874b049a17cc18483bd012e108432280e30ebe17ac1c38294820b021c1ca80250ea60b2c47780d70612191203dc23d04d201ec00a82d508ba0d8c0588197051a1602080c01506120ef42e980ff006202e414483e281ff025c070c2b7002a0b5418485f3077a10840808328812f030c00a82d5061217cc1de8421056e0ca408e832900fa05aa03fc2d904d20384021857f0972074a03dc033002a0b5422e8105012e01fc10e807b0ef60fc407f826905f61db203dc03d072a0094154807a820b005416a807f0919025e03f801505aa1234018807f006600f400a82d508ba00dc043877b07221044101849480ff125c019803d002a0b5422e807f0186126c0ad82310412124c04b81a5006e021c1c8877a812f005416a85f30eb20a7420f805480ff005416a85f3012e01fc08e8123064e10842ba85990c2101fe03f810481ff1dfc4d4871a812f0fac0198047917600f200ac033007a005407f81e7002a00cc01e81c7008e10fc3bd83490e4a005c04382a9043a01ee40880d6808f0054019803d039e025c0ec843d038e00dc03d804707d60fc41e983270062048c1c8828d0931011e00a81c7006600f41ca81cf087a025c48d81d9006e01ec0e8871b05b20ffc2c08121043a1db402383cd06760adc10f83b0808f0c8c26180470719074600a81c7006600f44d48036839f01ec10b41c780f60054019803d08ba085c21e407b806600f400a824f08ba15040e3817b087a035c03d88f714661c941ab81cf030e07441b6821d046a2044018828909362a5a03dc541006600f422e843d096a05ec211877b00f600c41f8837284a30a2400b82350eda087c13c424f802a093c1b285390162065e01981970079093e019803d002a025c2a381e7032f24a401b4121807a16f41c887ab006100de3bf83950f6d005601b84f300660054090819709ea13e405783cf0e4a09a41ab845d0b66174431b842311120c8c1e883eb02a9065e01b801509e6065c2d980d5052e0b3410b8468832f005401b8335024313cc0bd845d04ea02be27a84f90e51005605782730142151c00a801306360e02057c03709ea0f3c0504037824214e412880a1042e035415182af01ae14e42f8814b0a2209a4019803d006216f4300808f0f561b0c3c487670bd6093c01b85d907d6055431b83570afa06542a984af125a065c29882d3015d09460b38121055e035429c8365051209a40aa86370afa1574034804f0ee9085e134825083cf07240a5412181aa0a6c0dc85db07d60484018816703aa079c23441d587d611ea090c121139e0754185847a83ab05ec23e412185360484019803d0b7a180417481e703b20abc48d845d01aa0ab415180d7062a00c401b85d90f560fac1e98327032a118c183830d08d604a42be85eb0aa612cc10b84df0c3e12bc13b86b105a6065a057c293052a0754057431583ce0ad2174c01500260ba42ed82b50dad0ba60bd81c70026028a156c59b0b52184214dc29b0242028448081e707a6059c01889cf00ae1c9214dc9b7048a005c090c547002a004c18d881f0a4e18e41c0408f939e1c92019c4790066079c0fa812080c306fc3924033853617bc019806100b20054009838506360c54156820505d222142c98269011d0ba602c829b00c2)))) (q (q (q (ReplayFast.packedGroup 6 0x56406b420588b6035a04ec09d01ad080e3098344807b18cc01e42018c5200f20ffc62d007907f6315803c83f318bc01e41f5840a00f20f4c4390079079e176803c83bf0bbc01e41dd85ca00f20edc2e30079075e178803c83a70bcc01e41d188fe00f20e7c48300790736245803c83930b8401e41c78ac600f20d7c55b0079018e031803c833f0bac01e419787d200f20cac5f9007906362fb803c8307172c01e41818b9a00f20bbc5fb007905d61fc880c82df091c1c540538506014a0b6c5b70601055e013817682970d5419a403589f600d20a1c28904f104ee01383588263035402c411d8bfe0f0208bc5b50421041612384bc81cb13e419d402981ca00a207ec2890851007e013801e815712d405540f38506128a076c2d7030103461ad80d081c314e41d740bf8ba619fa058c3950035025e47b801a80b3006c3bd40198032035a02ac1f1070900ae004802b0bad00ce0fc803c805700ac0df801b07e60292015c1bf003600ac0cd817c805700244aa8009106200ac06b81bf0036075c05f876b00b20be40198055044a1ca4058803d0bf6025c0c140b180b2015410e82f900661f243c8802b037e00242ef84b109e6102407d89390816149c30a8553022d015617e82f900661f243c88059005606fc00d80090bae175402a84f301c200f4554872904d20edc20480fb1272177c058840b0a4e1db417b409788ee025c2e6858e817f016427b83eb07e606fc00d83b700aa00f41d3875701622704394876d01fa0652058c5d3017e087c1f1405587e60fac0df80c300a901660048955037e006c06180b100b213da058c0b101e62aac01e40b1807a2aac01e802b01ae03b43e483e10e5208ec05880fd807a002416285d509e604c2076c1bf0036030c0e480ac81630a943b5402b81fa02c4082803d11760fac1f986cb0f2200f44d7876b01da1f241f08729037e006c09d82690a1e0d5411d802a820b03f405881bf0036030c00481050f92221c02c85d6820b06fc00d80c30bde02b2058c1bf00362a4c08280b1007904160df8a930c0203f445d8aab07d6065202ac055003503f627b83f301e706fc0be801a81db06fc00d80c30bea02b2015c303007a04ec17f82cf07c2177c07c80c300120be4100840500d603ec4e3893912ba149c1bc844106ba15ec30a8511005611ac033816b067d01661f5805583ea016402a81bd01770b0c1c240b189ee0fac1f9825a815b02b411e819b029502b60568447047a02f401e85b5110902b62da80ad070a0f6c05d40ad83be0ac406b80ad007a02f44d7849d016222ea056c3ef0012052c2ad895505f205b436f882302ae03f414c86f0814f029c0148822814f0fa412685c110460a7c13585d7014e0fac19d881681330764427408781f20ae2011c5b706ca0cca010c021004624343584061929e006e17c83490036066c376808700c2026408e89870e49021e0798753010e00f42fd801b01da16fc03087890d86035c0a087650e4a175c1f582710b9602b4082818706061a9c114856708fe120c4e18403144e162c2c741058b9617ec3b682ef090618b2056c0f30ea603b43b280ad0e4903ce08280f2823b28cc0764105803602042304025910e1bb200dc01501e6021c01e80250bf6018400d86ed0a160a2413481fd086d03ce0768a330e4903b6030808713d600f2056c18b00c301843db80ad157607fc076814d0f7503b6043803d0abe009441182eb0ea502b63db8929010e00f4056801b01d902b6043803d00c617bc2af80250a4210943b684bc80c3018455d885680df244c2ea40618f6e018437680f3015a13d4043803d05f2208c3a9806f069103ce03080ed85821bb2056c1850d4d018603087bb03be0092043c0ad01da021c030c0610f6d03b60798105033603b2079c0ad020a0f842ef85bd0bae0e9c2aa811c81db1e24056810507c21c9425f84b101121d4c0a1818b0d861e24056810507c21c9428585df0b7a05bc15e82c5059e1d9c1f380fb0c0e149c207840b138e185413480d70aa615ec07980ec82df02b408283e10e4a142c2de82fd043a04c6134833881db08d43b6806d003203b410f8130828704140a183e10e4a2adc0c54105817a12c4056861300521c943c484bf011202043a940898bbe16f4165860708e2177c2de82cb0c2e0934381822309b60222056c105015a021c3dd815f83360052056c21d08a61c943dd80ad0ece17d430981df002a150428582a9033611742c08579017a0dfc1a7836f083a061c1098759053a1364160415b84e2175a082c7bb002a1eec05687670552041418140ad85f20a3c1a440a58b6e0b1c08a833104d21424450888905560ccc2d580d880c300244aa8061037e056a030c009033602b4293852f0a5a14a413485d509e613ec27a8061014a08ec01e85df067224e40af82cf081626e2030c35500c1057e13483d50af6279c01e40ad833602b430285dd0bbe0cdc01e40a58c0213141ea876d014a060a0adc3130f1221cc1aa414583ea00f208ec7250ea60cec355401d828a056c3b5815f023a17ec16d801c82bf06e4057815f07da28b20afc15b028a1dac1dd811c82b705143b583c30efe00dc0998977007a208c2fd84f9003a0f541208424828b1b2c3c8814503761dfa0a2c5e513d211e408e413384be260c41182bd057e2aa427c81db0ed5047601e80290961) (ReplayFast.packedGroup 6 0x66c0ddc6f100561dfc0b082a7033f132c246415f848a0b6412e41338b0a002413583050bae0fac0a282188113022441141038b0a018207ac09f03761f2204fc15f0efe005407a8601017a00ac37881030eae027c1088141033e23843bc87288207057c07a81030422027e0af877f002a01841e1802b013e1bc2081c0f502be1dfc0998729002a00ac37884cd028222a41f5850f00862864300815f0efe02f40c1801500c216d408381fd03fe06bc0e886830206093a07ac15f0efe005403085b50c0202f408389c9064a184422c8683035e03d411d86fc81eb057c3bf801500c200ac37880090e5209e43ab85d5015e03d213cc765014d09de019868282bf09dc0af86f084ef09dc143827301a909de00485d5015e013213ac19b0de109ce12284d484e303c42bc426b929e1eda132c76500c50976031857f155e09ec02b425b89f2131a0cec4f904a6018c0ce424f820e0f3c308409383fe06f404941bb8eae1e4436581ba83bf05dc031819703c20f1c0fe868303be093a129c1b909e602bc13480630afd01d603a846b041e1342127c36100d109360b38000849706340ff4057832e018c07b80570469091e040875a848300ac37a41c38586070a11ac06303f908a65308506844b07241874223929e1eea106c02b0f0508260cd86f4840f027435f40bd817a1f2401586f50b7a175452584f505821cb20edc58504c502f600a8085810a00ac05e4085816202140ed83b712520eca0edc5850282227c2de83a10bad0216058840707860be404f808514661ca4040899b0ead0216042833b06b621ea0d8c9c3002900be0178084835b031405041a3897e064207ec1af03ea094a073c0e709ea16fc06280fd0bb209a400a83f10dea05140a181c70afa08340fc40fd8786039c25f8015018a02c43c180a10c9e0fc437a80fd0221039e00a84bf01ce068c03180b1034f052c3c141a3818a009a073c015018a07c416189bd081a009a062c015018a039c0978a270f92068c3c180b10b860d520d1c0e7025e005451387c9071226f428d80e10e5a13ec29381a2800f001c38d412f818a149c211860281cf039c144841704d200040b382c3018a005404b841a81cf081c1618a3c803702f40df801a818b005409781c701ce105c1618143018a1242073c12f0ae6146c2b782690712039c43a412f871204b42d38195031a04ba0cec1f903ea18da0c9c0af0ba9063e3ab81330efd05be0c081d703f9028e23181db014504be15581450306039c1ef412d828a060c1004051828a060c02840a38496028c23141258eca26da062c5270189044639687650eb503de0ee81db00d1038628782691039037616c8197040207f4113812f0891013e02b83c7032e013a051c1c703f1024e0ca818d0d0501ee0c081c903fd0176134828d06a5015e0cb85a5032a0634027c2ab00c901360098197020e018c022c1fd03ba18dc0ed81f300d1004e14682a301aa1324088845d008a09bc02b801300f620940264013851a0b5c27e804f0556004c256404f80ba03dc070404d802a01ec2b2804f009901ee30685390c1e024a02bc0450222117426480d505460a341b7807b0c6e07cc2bf806900ae028c045827f035a12dc3d7832c8147028c0d384ee81470a3419d827f03260464094888f11aa1c5a02bc1b109fa0b7402b407b8be6044403d83bd00d901ee1de807a81170cf41a1826080f712042f6406d825a0492022c111008a15c41d1840d08ba132406a804f031e028a027c5b50c2217cc0098371080e296a022c4c900da011452d808b096d011603680450ae6183c30685470966103408884c901aa0a342038151009e0dc404d877507720b7c0348127061e03741a884b9095501b619d807b046601142b9860f0c1a151c259840d0222117406a82a3051a05bc03680df850e0672036c06d01270d6c12e407b8222117426480d50232223c03d406d80d20d6c1de848100da024a022c40d0222117426480d505460a34300803b0b02088c18680df008a0cec1048a2e809b1b9c4db88f50d05011614680d509920444206803b0446037c2c0830d0546180448d833b009a27cc0228351041310040664045868e011440780a281bf16d430885a70be62a8c1ec80df069a0aac026838c822300540888447010904462648015022204f4104822515561bb4200802e844b005426481110ab20c8c41d4111802a0a34264835b06760444200822515561bb2112c11909920e7406a4111908e1f6c104406d80da17b2042c4b7010a0442111c2d911c907ce1468340810700543c14079830605140ba4071828a0ca2013c28d08bd001e00480710f06009c4bb8059000e043c4c0400780e21e0c0138007086a2a3a013c0091302009c046807910ad01c6038845d111e1dfa038c07100b206e422388f906f60384206828d010607cc2bc4071802a0fb41118423044a1dfc038802d06e5089647a8014844700541f6845d091d087e2c2805884070f94042c12d0405012e0258084830b0614357421d899e1aba020c50f04d201a43b6804101320e6210dc76d0b71085e1e58002842b071c0fe4213838e01a203cc4f900f103e607c82ba842303e4249420981f20d3a0b5c0f906d1053e07c816a814703e4051404f81f2013a026c0f90099035e0a780d683db07b406b420785ea035a025c04b01ad042608480d682b3)) (q (ReplayFast.packedGroup 6 0x3c06180170042000c0fc81c708c608fc1334003818607d4019841304ce118c13e89f9038e000c10b83c913410086007801701ee13ec02085da803b0fac04a4019801e068c013801700320074018875b02ce06040e48283061e0714209822f045202d407981b504aa2a9200cc7170db606040e4828302ce006200ec027002e007436f81c90042003c00b81c909f60be42ed83eb028a07e4036807b065206bc376819503e204da00ec017001e00740b384fb00ea069401c81f906520224141823f044902260d7837c807306940b381f50066104c187828301fa00e44d0407582ce0be40a2806d0ea608fc063406d801205e43fc8328803b13ec2ed83eb0039009e0c8802680ab16143dd4027802e003c013872d0062059c02a806c80e701cc0e1832880e700cc07e89bc80df065c0c681e903f901b64a383eb0306051400081ff03b206540c689bc80ab03dc4a3804187d6051404a4027802e009c03586db02ce069400e80fd008207e419481af019d010607e8033136e00e603a848c803b007407b4027802e0be40358725021a1b6a010c463038e05140fc401d828a113a00cc225082607d405a803900f5005e00a80170056003c00e808900de1bd401086df003206040a6811f09e6018c0d480ed0456045401385970b5607ac1ee40198032215c27a80ed00a900660dc81150082143c134823b0032071c2bf402180de1bd404483c3002e008400b806f0dea1a8c044801d0372003c03986e110ae13d4036403d837201cc22a402184be003c010852f04421b0430586050632110c2f1837507fa072c1fb813f007901b60bb8269032e018c036803701ba0804291848c8113005c03ec17300b101be007801d125201ba036c06305b215fa01ec13507ad005e03e803d002e01b201ec01500fa00f400e800f0f06132c08f8063091a09a406b821a80fb005c3718077837e0162037c26900c6019c10d40178106007401e86010512010c287826900ce0ddc10d876d013206bc1ee801680bb06a40648184807b023402c801d001e2134134850f095215fc1e583c9038e018c4c784f50066273c0a186e2806b018c20c401d80d600f4007801d00d600d438d401d80d61c6c037806b007a003c035871b003a01dc02c805d02661c5a02ec6a900e61c644118177034a13d40cb83c703c200dc5518067074a017203bc0770e2e012e0a2804a80ef10ec2e0819300f9015608a826900aa06f405d832680ab00cc02a807680fb018c547802680f3074c034404b8286071c0254077891a09a4091814f006601dc04481af070a2a8c1e4838c80db051403c83b7022a06f40498385032a0b0c036832900fa053a049c18d035e04b2044c21706c20e1203ac1af03ea089c10b406780ce063a00ec01d00d61c6c037c02b0db501ae447800e806300c437a404b83ae07e201ec0150e59007600e8305001e087c144826901ce0c7200ec00f003a00f401ac035029901061348001063a07d401981ed018a05940d78002807b0c141448269063a000406281f50822000c0e383a5009601a200ec305051209a41a5831d09960162007c119013e1f240078a1b007a0074007809f0f92046444386f1050e09cc020403d803a1dfc01586f101021dfc00786cb0f22027c3e48119003a06e43ab803d13f612944e1403d8eae003c04f877f0f92060c08c89150ed605dc365879100c200ac378801d0372270c4fd8403057a01ac03a8175007a02dc109403782ee079c10a401d803a027c3e48119001e221c37880370eae01bc404808680df0074020c09f0f92003c08c81e5122a1daa01bc729001e253c13c87b680530a340f98aaf00ad007604f87c90232003c394877f00c200ac378801d0d6e0394037401d801e1dfc39480610eae208c05780a6801f010400e809f0f9200a4007401d80820074007877f006e00ac32c86f08083003c04f87c902321ca4020886b0f6e24e4258842304b5010604f87c9001e177c08c80090f221dfc01b802b146612c408a86f109e603ec49c895d138e09a429380ff08821854235833f02a6126c208842c803b003c04f87c90eae022400e802981f6149c050401d801e1d5c044809f0f921ca400e87b712ba096c411400f801e027c3e480290efe024c05080e104d204bc28d81c707ba118c02081f50655024e014877f001e027c3e480a101c204bc1e583c9038e1a0c2318033092900a601586f1013e1f2400780290f6e0694134814504a204bc193402980561bc404f87c90232201c2ee8145025a071c0a1400f8232027c00487290052003c0c081c9033a03d40cc86f1139e1edc2ec83eb028a024a0ccc2830566021c05a867c81eb1ca4014800f039206740c0823f018e1bc44e787b7022a09a404980f50066071c0d784630d0603f60f8847a818f0a0c222400f80521ca404f87c90eae00743db811504ca03f437881df001e13e40cc80c7077d077e134828d004e04bc1d440fd84d2045415a824d058603140f880fd0d0503d604f87c9047e15f409783cb079209dc19340298e52027c3e4877f00561bc407a8857015e094c144826900c6009c097831d0936082c0b785a5005106ee1188411031f07d40a14133817201e207ac77f0e521d5c0c780f50ed6208c05782530462077a08cc133023209d2099c1bb0233161408c81328113027c3e4879101121dfa099c1330de2) (ReplayFast.packedGroup 6 0x454047807306e1033e03786ae805f032405283fb005e0202064c0c9019e1bd2068c06f040d033e55580a4819303ec29380aa804717fc057400180460002063c0d90001030e56e8000814b029400040c18202000205ec16d000102ee2538000816f07dc00040b58c8e0002059c357000102c61458000815f096400040ab821e0002053c6850001028e08d8000813f0b1c000409d8276000200fc01f000102660ab800080bf017c000409381560002047c13d000100b6016800081170574000408981de0002042c66d0001020e1b3800081030d7c000407f944e000203dc189000101e622e800080eb14dc00040738a7a0002037c187000101b62a1800080bb12d4000405b8a820002029c5b30001011e1988000807b143400040358b6e0002010c4570001004e02d8000801f062c000c00f00de0214000400f802601740378001001e1c8c0364013801e24a401a805d00420b5c009803d000d00d6010805d000216f401a800f07f6223c029402180420174007888f10ae011c38d40218026017406a802100de00044ea800f125200040108013001e079409485eb05a20edc1fd817080bb01bc00080550026035403780010042017451040218042000401a805903b601760008aab00dd00d603783c300ba00d4037c06f002601cc03a80d300b101d6000807900de02c403a80730b7a004c11683050d02098a03cc00100de02c403a807300262522039c07300eb003c42b84f5029501ce000806f01620164435808280df05f4007406d929e1c9402e8059050e004c11f80010a1e010c20088a50d4e286c0ac8a9680bb004c4a781310f750116423820307bd00d621789390001008600980d2803b05840cf4013803a004c00080bd0106003c0d1800f0142149c2ab814a802700840228001001e16f40098055006a1f84026403595561bd2009c05d000216f42ea8001001e13cc27a84fb002600d4396405d800216f42ea800f09ea13ec02e404789ea0b02010c01d071e00840238015000202f40d340478042011c000806d00260822036c00100ab066c1314047800202f40108047002a1e0c3968245050e01fa023c02100020174023801302fe259c02a405d800202f4160871a808f00344da40459436000201ac24501bd007600788590001005e08482b48013060c0ca81d103fd000600780010012007400b8035086a07943308128804f071c2bc400b85421b82004c00f111e002c00780270012005c00081ef09ea0112005c0270dea009c00b800f003a1cb4006828704720be402285570a4e010c0a4800b0a1e03c201ac01d01a6005a00ec00f00420004013803509f6053403185db07e60a3400e86f4808b018c3968245005100d60138017001e008401a817700c600a412283ab0e5900d600b802100c6065c02240278042013400b40219252003a00bc017004100660e781fe802f005c00c8001001e009c03d8034804f003c023802700560174036808e804f0064000800f008e009c02ec107104613d403982bd0361011e00080810112017400c800f0dc60fcc083806f00b216d4102861106f6193c1dc82d900c601cc0828127043601a4045804680df1b8c083806f0e96138c0318073020a05bc03c406f8dc60fcc0838475032e018c03782010aca01d2044c0010102003c02e8061040a16d408386110a8e14e41c28929032e018c0e882008103161402c800f0102006400080890e96006414281810102010c10e81a104aa04ac3c0408987da11d416040818206000202ec01700320004007805d011200d61208035011e24a4040408f80561b7a040c063010100d601586e50d4600d2044c019001e01ee49482c080bb000402e806b83361b8a02ec783043e25dc0004035848610cc21386c1028d005e00c800f002e08f44948034807b0a1402e4017804200ac00c800f007a1bd400b824700d613d4411406b876a1bd200bc017004100f601080190002003c030885709ea018c11d806b0dca00f404484f500c613cc38885270a5214b42bd839f00f500f603584f500c600f4044c6df010306a4277403d8d4600f203dca1107ee1a44107813908dd01ae27a83b4804f00242eb808107410086000800f03360084371401980d61c6c015806b0e36009c0838001001e01ec00c89290f3a01ca03dc0610e3501d60e8838480e7065c11a406f80c60a34137406d830203aa01cc3ed086208da013c039041a009a01cc027005600e2020c09d018100e60138001110e0b9a013c06b001e1b6c010c0090baa13cc27a8063003b172406882de8033161436d401780c20002001c94f00b1000600a80190002005c12280030002005c1858017048a003c0af85bf004217640d681d48007000c0854019828a005c07b8169000209ec0d6832a8007071c070400180320004396800f09f6005c0018009028a01ec2ca8195031a26f43d587bb03e2176c1f580b280070064000872d001e005c3ad8145000607e4088806f039a118c00e800f0b820004469872c803b0fac1f880730f75000e2e084fb01ee00742ec40018002003c0a2800303f2047c031402189e613d412e40018032030c00b8001047e051400181f9038e018c0d78463015e099c03d8195011e26dc0ec84ba8007005c07b816904f60482000c019028a005c001807b001e06340ca859509f6273c2ed83eb016609a405180008007))) (q (q (ReplayFast.packedGroup 5 0x26004801d0002000c016800d050600a42e980b90e5a05440b1886909f20b740d58257112e00ba016c2230eb6000400987650e59009643380bc803b0024001801d004a006e0008a330059006601d80f70032006a016c94f0e490096001803d0086003c50d818300020a1c0068245010e00dc0db401d8002026c0098a1b1466060c1db80350d12029c38c8177015d00261048003002e002400184350502221c03786bd017e24e40e440178002221c51986da8013000c01280030012000444386df0eca1b6a004c03d07f2020400182451436060c00b800903a207745038174802f1b4c0b540038006005c00080030b7e007437a802d0e5a13e43d587bb099602c2016c6f501a20b2200ec0270006007200fc06f04d9007600e82f902f20584134831d07d622ec01c401d803e0074392401f82c202940508269018a01d4036832b063a1b9c1f588bb0065000e001894f003d00a614185d3017203a4200803f0e720e4a00fc01f004f28cc000401f8092219c00982870086091445284cf0d4d006e31b802700d1000e00184608017167c00340038002000c00586f50e5a16fc1f980ca801713dc1f980a70015001e2d285ad00ba078a001c06f09ee0fcc13640018036000c00f805f0002001a00fc0290037013400d4007800e018404e401b8036038c001401b8036019400f4025929e009200dc0010036013c016838300b100b6016805700021eec089803080af0a34134893900ae22ea027c001009e01640df8262809f00b40b0800304660a84027800100c600c449880cc80c7006c0bc85a3037e1b6a027c0010f761c944ae85a2804b00943dd402d800200b450a8208805b066c376401f805a018c14682690106007c027405788460fac1d44021818a024403f400380020084001805902e6001a001c28d0042000c060402180420b04014c00100b206fc0b986e280430084014403982f213dc1f5807080430084160800100b2098c43184648043000c16c8269014203144f083a880070084000800280430084014c28d00c600a4041824900ad008601c82c1004101960008460807316f4000815a805f00e43dd402186b600ba000c0a9004200040328047080e0a34047809304c211a2017c02d051a0e6a000c0010042019407c85848003000406d80648003000404c8065010e1612000c099005e0002011c0130e5900060cb802d0152008c0004099805e0262011c03507720474011836a8133003c0cb8065005a0a34350807b1029000601a802d051a000404c40a98026019605580a905ae00b4031828d06760192055c0a901920b5c0758aab0155026604c8468815705ec01a80ab013e) (ReplayFast.packedGroup 4 0x1a006c585000d002600080070b7e161421a85d509e6001c0238088800f000c006807d014a001c00680190012005c0a0800f11c21b6c03c80b70365006600180070c0203e400bc0010b7e003c00c801f001f00ac0064007814a00340038009014602b2003c007001e005a004c0090de9001e00085bf000e003c00cca310db5003600580190002000c02c86e307e216fc00680cb0e350036001826910ce005420d800d0b0202ec03a8091070900360018015083609a4006876d03ea11ca00cc00300d50036001826300ee029400180548017000c046400980060832003c07b0081000e0018015000e0024005800d0035002e05a800b00050026003800900360004433800300b60a1c021824504e20522005c05b0109001e00380150005001e00381830006028c02d88670031001e0038a3d0992000a003c0030016028c02983b70102174c1fc844708b2011400386428017002c00180810042017403980848043000422c8447024a2ad2004c0470006219c004400b808e000c01e80098146014c02d811701160c940054003800600244338269056e055431b80210b01000e001800905120ad41348155018a00a2001c003004a28f2014c63701650096004802512ba0202012c115076e031c04f8051028a060c04a82ab01ee092a00ec0470049)) (q (ReplayFast.packedGroup 3 0x1c008886b04390066005800312ee1e0a009c0090026127c03c4013801200640308013002f025c00b40138012000400c80610036004c002875b03821cb2002c0010012001c04b85bf004e1c5c354871d000a05140c18719006e050a00dc009003200360308097001900660008003115e000c06740158002002c00a85bf0ca9005e0258006802701bc009400f800e019c007876d018a02ca009c03d000e0a240218742801f001c1348289028a0c9a006c00703f606ec059400b8012000c02c4009814a0024005800f072e0032004c00900b601e40618459002626dc02e80848027004c0034009800e0024011400f803a) (ReplayFast.packedGroup 1 0x54004800100c2005c004800b000e00040308003001a0014148400d8012025c007400380120034000c001000622bc00187830032004c007800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475657 : (runProg 6 (evenMask 217) (s2475657,get4 s2475657 0) p2475657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h107 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2475657 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u7 Z1137 7),(R u107 (R u100 Z2258 100) 107),Z3158⟩,⟨(R u71 Z369 71),Z1425,(R u107 Z2421 107),Z3663⟩,⟨(R u94 Z681 94),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2677,Z3965⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),(R (R u120 Z2911 120) u128 128),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1184,Z2325,Z3251⟩,⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1529 94),(R Z2482 u128 128),Z3868⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),Z3988⟩,⟨Z945,(R u100 Z2048 100),(R u121 Z2937 121),Z4115⟩⟩,⟨⟨(R u100 Z186 100),(R u120 Z1224 120),Z2356,Z3353⟩,⟨Z540,Z1555,Z2542,Z3920⟩,⟨Z774,(R u100 Z1848 100),(R u120 Z2790 120),Z4011⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R u121 Z2109 121),(R u60 (R u57 Z3003 57) 60),Z4148⟩⟩,⟨⟨(R u71 Z321 71),Z1358,Z2377,Z3503⟩,⟨Z597,Z1586,(R Z2618 u179 179),Z3944⟩,⟨Z800,(R u101 Z1890 101),(R u120 Z2839 120),Z4052⟩,⟨Z1058,(R u107 Z2218 107),(R u57 Z3110 57),Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u71 Z1158 71),(R u100 Z2267 100),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u1 Z398 1),(R (R Z1443 u90 90) u124 124),Z2436,Z3699⟩,⟨(R u94 (R u74 Z697 74) 94),(R u94 Z1643 94),(R u120 (R u100 Z2685 100) 120),Z3971⟩,⟨(R u82 Z897 82),(R u101 Z1939 101),(R u57 Z2922 57),Z4085⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1196,Z2335,(R Z3258 u128 128)⟩,⟨Z496,(R u94 Z1536 94),(R Z2486 u128 128),Z3899⟩,⟨(R u71 Z746 71),(R Z1734 u36 36),Z2758,Z3993⟩,⟨Z952,(R u120 (R u100 Z2054 100) 120),(R u121 Z2941 121),Z4122⟩⟩,⟨⟨(R Z270 u5 5),(R u120 Z1228 120),Z2362,Z3385⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1559,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3926⟩,⟨Z780,(R u100 Z1865 100),(R u120 Z2794 120),Z4034⟩,⟨(R u82 Z998 82),Z2128,(R u121 Z3036 121),Z4156⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1364 u28 28) u155 155),Z2381,Z3545⟩,⟨(R Z621 u5 5),Z1591,Z2642,Z3949⟩,⟨Z804,(R u101 Z1896 101),Z2847,Z4058⟩,⟨(R Z1074 u69 69),(R u107 Z2222 107),(R u57 Z3117 57),(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),(R u37 Z2291 37),(R Z3205 u128 128)⟩,⟨(R u74 (R u65 Z422 65) 74),Z1461,(R (R Z2459 u64 64) u176 176),Z3752⟩,⟨(R u7 Z713 7),Z1659,Z2700,Z3978⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4091⟩⟩,⟨⟨Z152,(R u120 Z1212 120),Z2342,(R Z3262 u128 128)⟩,⟨Z522,(R u94 Z1546 94),(R u57 Z2493 57),Z3905⟩,⟨Z754,(R u100 Z1752 100),Z2772,Z4000⟩,⟨Z961,Z2064,(R u121 Z2945 121),Z4130⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1248 57),Z2368,Z3425⟩,⟨(R u74 Z573 74),Z1566,Z2584,Z3930⟩,⟨Z790,(R u100 Z1869 100),Z2804,Z4040⟩,⟨(R u82 Z1008 82),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z3040 121),Z4167⟩⟩,⟨⟨(R u7 Z341 7),Z1384,(R Z2408 u43 43),Z3610⟩,⟨Z635,Z1597,Z2646,Z3954⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R u120 Z2888 120),Z4064⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R u60 Z2239 60),(R u121 Z3136 121),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u71 Z1175 71),(R u101 Z2307 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u74 Z467 74),(R u94 Z1475 94),Z2463,Z3823⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1678 1) 37),(R u37 Z2716 37),Z3983⟩,⟨Z926,(R u101 (R u71 Z1997 71) 101),(R u121 Z2933 121),Z4099⟩⟩,⟨⟨(R Z163 u36 36),Z1219,Z2347,Z3321⟩,⟨(R u107 Z529 107),(R u94 (R Z1551 u90 90) 94),(R u121 Z2525 121),Z3910⟩,⟨Z768,(R (R Z1787 u36 36) u43 43),(R u120 Z2781 120),Z4004⟩,⟨Z970,(R u121 Z2096 121),(R (R Z2998 u90 90) u124 124),Z4135⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1279 121),Z2372,Z3469⟩,⟨(R u74 Z583 74),Z1580,Z2594,Z3939⟩,⟨Z796,(R u37 Z1880 37),(R u120 Z2833 120),Z4045⟩,⟨Z1032,Z2164,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z1032⟩⟩,⟨⟨(R u71 Z365 71),Z1390,(R u107 Z2414 107),Z3641⟩,⟨Z652,Z1606,(R u60 Z2656 60),Z3960⟩,⟨(R u82 (R u65 Z845 65) 82),(R u37 Z1913 37),(R (R u120 Z2907 120) u128 128),Z4069⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u107 (R u100 Z2251 100) 107),(R u121 Z3143 121),(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1139 7),(R u100 Z2260 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),Z1426,(R u107 Z2427 107),Z3665⟩,⟨(R u94 Z688 94),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 (R u100 Z2679 100) 120),Z3967⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R u57 Z2919 57),Z4077⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1187,Z2329,Z3253⟩,⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1530 94),Z2483,Z3895⟩,⟨(R u71 Z740 71),Z1712,(R u101 Z2742 101),Z3989⟩,⟨Z947,(R u120 (R u100 Z2049 100) 120),(R u121 Z2938 121),Z4118⟩⟩,⟨⟨(R u100 Z187 100),Z1225,Z2358,Z3380⟩,⟨Z546,Z1556,Z2553,Z3921⟩,⟨Z775,(R u100 Z1849 100),(R u120 Z2791 120),Z4012⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2117,(R u57 Z3010 57),Z4151⟩⟩,⟨⟨(R u71 Z327 71),Z1361,Z2378,Z3506⟩,⟨Z599,Z1588,Z2627,Z3945⟩,⟨Z801,(R u101 Z1891 101),(R u120 Z2841 120),Z4054⟩,⟨Z1067,(R u107 Z2219 107),(R u57 Z3111 57),Z1067⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1161 71),(R u37 Z2278 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R Z1444 u90 90) u124 124),Z2448,Z3726⟩,⟨Z705,(R u94 Z1644 94),(R u120 Z2686 120),Z3973⟩,⟨(R u82 Z903 82),(R u101 Z1940 101),(R u57 Z2923 57),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1205 u56 56),Z2339,(R Z3259 u128 128)⟩,⟨Z514,(R u94 Z1540 94),(R Z2487 u128 128),Z3900⟩,⟨(R u71 Z748 71),(R Z1735 u36 36),Z2762,Z3994⟩,⟨Z954,(R u100 Z2055 100),(R u121 Z2942 121),Z4123⟩⟩,⟨⟨Z287,Z1229,Z2365,Z3386⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1560,(R (R (R Z2566 u18 18) u58 58) u178 178),Z3927⟩,⟨Z785,(R u100 Z1866 100),(R u120 Z2795 120),Z4035⟩,⟨(R u82 Z1000 82),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 (R u107 Z3037 107) 121),Z4157⟩⟩,⟨⟨Z334,(R (R Z1365 u28 28) u155 155),Z2382,Z3546⟩,⟨(R Z625 u5 5),Z1592,Z2643,Z3950⟩,⟨Z805,(R u101 Z1898 101),Z2850,Z4059⟩,⟨Z1076,Z2223,(R u57 Z3118 57),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1171 71),(R u37 Z2294 37),Z3211⟩,⟨(R u65 Z424 65),(R (R Z1469 u30 30) u157 157),(R (R Z2460 u64 64) u176 176),Z3810⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37),Z3979⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u121 Z2930 121),Z4092⟩⟩,⟨⟨Z153,Z1213,Z2343,Z3263⟩,⟨(R u107 Z523 107),(R u94 (R Z1547 u90 90) 94),(R u121 Z2516 121),Z3906⟩,⟨Z758,Z1755,Z2773,Z4001⟩,⟨Z964,(R u57 Z2070 57),(R u121 Z2977 121),Z4131⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1274 121),Z2369,Z3427⟩,⟨(R u74 Z575 74),Z1569,(R u82 Z2586 82),Z3935⟩,⟨Z791,(R u100 Z1870 100),Z2806,Z4041⟩,⟨Z1021,(R u74 Z2150 74),(R u121 (R u107 Z3041 107) 121),Z1021⟩⟩,⟨⟨(R u7 Z342 7),Z1386,(R u107 Z2409 107),Z3612⟩,⟨Z644,Z1598,Z2647,Z3955⟩,⟨(R u1 Z823 1),Z1905,(R u120 Z2889 120),Z4065⟩,⟨(R u82 Z1103 82),(R u60 Z2242 60),(R u121 Z3137 121),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1177,(R u101 Z2310 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u74 Z470 74),(R u94 Z1476 94),Z2465,Z3825⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101),Z3984⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),(R u121 Z2934 121),Z4100⟩⟩,⟨⟨(R Z164 u36 36),(R u120 Z1221 120),Z2348,Z3324⟩,⟨(R u107 Z532 107),(R u94 (R Z1552 u90 90) 94),(R u121 Z2529 121),Z3913⟩,⟨Z770,(R u107 (R u100 Z1799 100) 107),(R u120 Z2783 120),Z4007⟩,⟨Z977,(R u121 Z2100 121),Z2999,Z4138⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1280 121),Z2374,Z3472⟩,⟨(R u74 Z584 74),Z1583,Z2601,Z3940⟩,⟨Z797,(R u37 Z1885 37),(R u120 Z2834 120),Z4048⟩,⟨(R Z1046 u5 5),(R u107 Z2207 107),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z366 71),Z1391,(R u107 Z2415 107),Z3644⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u60 Z2662 60),Z3961⟩,⟨(R u82 (R u65 Z847 65) 82),(R u37 Z1915 37),(R u120 Z2908 120),Z4070⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u107 Z2253 107),(R u121 Z3144 121),(R u94 (R u82 Z1120 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1148 7),Z2262,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z386,Z1428,Z2432,Z3666⟩,⟨(R u94 (R u74 Z690 74) 94),(R u94 Z1633 94),(R u120 Z2680 120),Z3969⟩,⟨(R u82 Z891 82),(R u101 Z1937 101),(R u57 Z2920 57),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1193,Z2330,Z3254⟩,⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1534 94),(R Z2484 u128 128),Z3896⟩,⟨(R u71 Z742 71),Z1732,Z2748,Z3990⟩,⟨Z948,Z2052,(R u121 Z2939 121),Z4120⟩⟩,⟨⟨(R Z188 u66 66),(R u120 Z1226 120),Z2359,Z3382⟩,⟨Z553,Z1557,(R (R Z2562 u58 58) u178 178),Z3922⟩,⟨Z777,(R u100 Z1850 100),(R u120 Z2792 120),Z4015⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2118,(R u57 Z3012 57),Z4152⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1362 u28 28) u155 155),Z2379,Z3519⟩,⟨Z602,Z1589,Z2639,Z3946⟩,⟨Z802,(R u101 Z1892 101),Z2843,Z4055⟩,⟨(R Z1070 u69 69),(R u107 Z2220 107),(R u57 Z3112 57),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1163 71),(R u37 Z2281 37),(R u94 Z3193 94)⟩,⟨(R u74 (R u65 Z418 65) 74),(R (R Z1446 u90 90) u124 124),(R (R Z2456 u64 64) u176 176),Z3727⟩,⟨(R u7 Z707 7),(R u94 Z1646 94),(R u100 Z2689 100),Z3974⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z1957,(R u57 Z2924 57),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1209,Z2340,(R Z3260 u128 128)⟩,⟨(R Z515 u43 43),(R u94 Z1541 94),Z2488,Z3901⟩,⟨(R u71 Z749 71),(R u100 Z1749 100),Z2770,Z3997⟩,⟨Z956,(R u120 (R u100 Z2056 100) 120),(R u121 Z2943 121),Z4128⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u57 (R u26 Z1239 26) 57),Z2366,Z3390⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1562,(R (R (R Z2567 u18 18) u58 58) u178 178),Z3928⟩,⟨Z787,(R u100 Z1867 100),Z2796,Z4037⟩,⟨Z1005,(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z3038 121),Z4160⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1366 u28 28) u155 155),Z2392,Z3548⟩,⟨Z628,Z1594,Z2644,Z3951⟩,⟨Z806,(R u101 Z1899 101),Z2858,Z4060⟩,⟨Z1086,(R u60 Z2235 60),(R u57 Z3124 57),Z1086⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1172 71),(R u37 Z2296 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z427 65),(R (R Z1470 u30 30) u157 157),(R (R Z2461 u64 64) u176 176),Z3820⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R u37 Z2706 37),Z3980⟩,⟨Z922,(R u37 (R u7 Z1974 7) 37),(R u121 Z2931 121),Z4093⟩⟩,⟨⟨Z155,(R u120 Z1215 120),Z2345,Z3318⟩,⟨Z525,(R u94 (R Z1548 u90 90) 94),(R u121 Z2519 121),Z3907⟩,⟨Z761,(R Z1763 u66 66),(R Z2776 u56 56),Z4002⟩,⟨Z966,(R Z2086 u43 43),(R u121 Z2978 121),Z4133⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1276 121),Z2370,Z3430⟩,⟨Z577,Z1572,(R u82 Z2587 82),Z3936⟩,⟨Z794,(R u37 Z1873 37),Z2824,Z4043⟩,⟨Z1025,(R u74 Z2156 74),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z1025⟩⟩,⟨⟨(R u7 Z344 7),Z1388,Z2411,Z3613⟩,⟨(R Z646 u69 69),Z1600,(R u60 Z2649 60),Z3958⟩,⟨(R u82 (R u65 Z840 65) 82),(R u37 Z1910 37),(R u120 Z2901 120),Z4066⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2245 u36 36) u43 43),(R u121 Z3138 121),(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z1182,(R u101 Z2311 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u74 Z473 74),Z1499,Z2470,Z3854⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3985⟩,⟨Z938,(R u101 (R u71 Z2000 71) 101),(R u121 Z2935 121),Z4102⟩⟩,⟨⟨Z184,Z1222,Z2349,Z3328⟩,⟨(R u107 Z535 107),Z1553,(R u121 Z2532 121),Z3914⟩,⟨Z771,(R u100 Z1845 100),Z2784,Z4008⟩,⟨Z989,(R u121 (R u107 Z2102 107) 121),(R u60 (R u57 Z3000 57) 60),Z4139⟩⟩,⟨⟨(R u71 Z319 71),(R Z1282 u90 90),Z2375,Z3500⟩,⟨(R u74 Z586 74),Z1584,(R Z2615 u179 179),Z3941⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),(R u120 Z2836 120),Z4049⟩,⟨(R Z1049 u5 5),(R u107 Z2213 107),Z3105,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z367 71),Z1392,Z2418,Z3651⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2674 120),Z3963⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),(R (R u120 Z2909 120) u128 128),Z4072⟩,⟨(R u7 Z1132 7),(R u107 (R u100 Z2254 100) 107),(R u121 Z3149 121),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1149 7),(R u100 Z2264 100),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z387,Z1437,Z2435,Z3670⟩,⟨(R u94 (R u74 Z695 74) 94),(R u94 Z1635 94),(R u100 Z2683 100),Z3970⟩,⟨(R u82 Z894 82),(R u101 Z1938 101),(R u57 Z2921 57),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1194,Z2332,Z3257⟩,⟨Z493,(R u94 Z1535 94),(R Z2485 u128 128),Z3898⟩,⟨(R u71 Z745 71),(R Z1733 u36 36),Z2753,Z3992⟩,⟨Z950,(R u120 Z2053 120),(R u121 Z2940 121),Z4121⟩⟩,⟨⟨Z247,(R u120 Z1227 120),Z2361,Z3384⟩,⟨Z555,Z1558,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3925⟩,⟨Z778,(R u100 Z1859 100),(R u120 Z2793 120),Z4016⟩,⟨(R u82 Z997 82),Z2119,(R u57 Z3014 57),Z4153⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1363 u28 28) u155 155),Z2380,Z3525⟩,⟨Z609,Z1590,Z2641,Z3947⟩,⟨Z803,(R u101 Z1895 101),Z2845,Z4056⟩,⟨(R Z1072 u69 69),(R u107 Z2221 107),(R u57 Z3116 57),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1165 71),(R u37 Z2285 37),(R u94 Z3202 94)⟩,⟨(R u74 (R u65 Z421 65) 74),Z1447,(R (R Z2458 u64 64) u176 176),Z3746⟩,⟨(R u7 Z710 7),(R Z1657 u128 128),(R u120 (R u100 Z2692 100) 120),Z3975⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2925 57),Z4090⟩⟩,⟨⟨Z141,Z1210,Z2341,(R Z3261 u128 128)⟩,⟨(R Z519 u43 43),(R u94 Z1542 94),(R u57 Z2490 57),Z3902⟩,⟨(R u71 Z751 71),(R u100 Z1750 100),Z2771,Z3998⟩,⟨Z958,(R u120 Z2057 120),(R u121 Z2944 121),Z4129⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u57 (R u26 Z1242 26) 57),Z2367,Z3424⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1563,(R u82 Z2577 82),Z3929⟩,⟨Z788,(R u100 Z1868 100),Z2799,Z4039⟩,⟨(R u82 Z1007 82),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 (R u107 Z3039 107) 121),Z4161⟩⟩,⟨⟨(R u7 Z340 7),Z1381,(R Z2404 u43 43),Z3551⟩,⟨Z629,Z1595,Z2645,Z3953⟩,⟨Z808,(R u101 Z1901 101),(R u120 Z2886 120),Z4063⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2236,(R u121 Z3132 121),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u71 Z1174 71),(R u101 Z2304 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u65 Z430 65),(R (R Z1472 u30 30) u157 157),Z2462,Z3821⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37),Z3982⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),(R u121 Z2932 121),Z4094⟩⟩,⟨⟨Z158,(R u120 Z1217 120),Z2346,Z3320⟩,⟨(R u107 Z526 107),(R u94 (R Z1549 u90 90) 94),(R u121 Z2523 121),Z3908⟩,⟨Z764,Z1765,(R u120 Z2780 120),Z4003⟩,⟨Z969,(R u121 (R u107 Z2093 107) 121),(R u121 Z2980 121),Z4134⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1277 121),Z2371,Z3443⟩,⟨Z578,Z1579,Z2588,Z3938⟩,⟨Z795,(R u37 Z1879 37),(R Z2829 u56 56),Z4044⟩,⟨Z1028,(R u74 Z2161 74),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z1028⟩⟩,⟨⟨(R u71 Z362 71),Z1389,Z2412,Z3632⟩,⟨(R Z647 u69 69),Z1603,Z2651,Z3959⟩,⟨(R u82 (R u65 Z843 65) 82),(R u37 Z1911 37),(R (R u120 Z2906 120) u128 128),Z4068⟩,⟨(R u82 Z1109 82),(R u107 Z2250 107),(R u121 Z3142 121),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1183,(R u101 Z2317 101),(R Z3237 u191 191)⟩,⟨(R u74 Z479 74),(R u94 Z1528 94),Z2472,Z3866⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1703 65) 101),(R u101 Z2738 101),Z3986⟩,⟨Z940,Z2011,(R u121 Z2936 121),Z4114⟩⟩,⟨⟨(R u100 Z185 100),(R u120 Z1223 120),Z2351,Z3351⟩,⟨(R u107 Z538 107),Z1554,Z2541,Z3919⟩,⟨Z772,(R u100 Z1847 100),Z2788,Z4010⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R u121 (R u107 Z2106 107) 121),(R u60 (R u57 Z3001 57) 60),Z4147⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2376,Z3501⟩,⟨(R u74 Z587 74),Z1585,(R Z2616 u179 179),Z3943⟩,⟨Z799,(R u101 Z1889 101),(R u120 Z2837 120),Z4050⟩,⟨Z1054,(R u107 Z2217 107),(R u57 Z3106 57),Z1054⟩⟩,⟨⟨(R u71 Z368 71),Z1393,(R u107 Z2420 107),Z3661⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u100 Z2676 100),Z3964⟩,⟨(R u65 Z851 65),(R u101 Z1933 101),(R (R u120 Z2910 120) u128 128),Z4073⟩,⟨(R u7 Z1135 7),(R u107 Z2256 107),(R u121 Z3150 121),(R u7 Z1135 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475657 ok2475657)
