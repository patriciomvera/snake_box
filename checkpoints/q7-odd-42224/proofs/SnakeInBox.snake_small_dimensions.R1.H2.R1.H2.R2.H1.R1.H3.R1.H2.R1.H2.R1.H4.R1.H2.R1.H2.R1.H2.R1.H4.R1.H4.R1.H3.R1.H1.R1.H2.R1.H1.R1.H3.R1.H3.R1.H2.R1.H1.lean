import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2266530 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342687) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 680003) (lf 109412288176133265261609002)) (node (node (lf 918820095555379332) (lf 12214255623) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747488291) (lf 1695943) (lf 974947)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672337) (lf 53332287234073) (lf 3162371)) (node (node (lf 121506572230805) (lf 2031811) (lf 121506572230805) (lf 121506572230805)) (lf 855787295844155546) (lf 12986944728738600517664) (lf 3457325))) (node (node (node (lf 1409392645) (lf 3457383) (lf 1409392645) (lf 1409392645)) (lf 94569074278532) (lf 98531217821735768159698950) (lf 8389500973)) (node (node (lf 3288604689) (lf 16107233392) (lf 3288604689) (lf 3288604689)) (lf 1351139265060642828) (lf 132506252353681) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 16644407340) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833321) (lf 1810525) (lf 3547567)) (node (node (lf 6375596059) (lf 15436734566) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 7181492323) (lf 3522871))) (node (node (node (lf 1122439) (lf 3506545) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 1925325) (lf 7584210991)) (node (node (lf 3422724115) (lf 117657945423896) (lf 3422724115) (lf 3422724115)) (lf 8707709976289488437388) (lf 6241689621) (lf 1711436586065690716)) (node (node (lf 88520954929289) (lf 12482797626) (lf 88520954929289) (lf 88520954929289)) (lf 3691405331) (lf 68725718491165) (lf 3227927)) (node (node (lf 35736342749213) (lf 131956831289446) (lf 35736342749213) (lf 35736342749213)) (lf 96111964126363120197550110) (lf 108203214782563297027211302) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 3539325) (lf 92918464454789) (lf 92918464454789)) (lf 1333122667527872520) (lf 100344827939109294114897932) (lf 13577312605488510992432)) (node (node (lf 1677893637) (lf 117658213859356) (lf 1677893637) (lf 1677893637)) (lf 12819226795) (lf 122609976533143) (lf 1720442135247568958)) (node (node (lf 102815008792731) (lf 126456722931776) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 6376087639) (lf 3359011)) (node (lf 87046200935750735069642768) (lf 1441187619047604256) (lf 7584161833) (lf 3424597)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 2886000675) (lf 5167980613) (lf 1941613)) (node (node (lf 385055) (lf 12885426183) (lf 385055) (lf 385055)) (lf 102816082665643) (lf 53331750395977) (lf 1007699)) (node (node (lf 84022336846697872777953286) (lf 138549740404776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446929) (lf 136903762043033) (lf 3252619)) (node (node (lf 6936696433977169445004) (lf 1695816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557187741) (lf 123709890961617) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (lf 56627600613411) (lf 40136939708425) (lf 132507057873069)) (node (node (lf 10805715085) (lf 16912539772) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 712787) (lf 16712016089)) (node (node (lf 18143619768329) (lf 12214362166) (lf 18143619768329) (lf 18143619768329)) (lf 106114751733905) (lf 8389369947) (lf 3178765)) (node (node (lf 10805829787) (lf 2031823) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 1603340847951921220) (lf 3277119))) (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 1925315) (lf 132507192090855)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 1531274456344330260) (lf 1711436586065690716)) (node (node (lf 720660063086346376) (lf 123157785346106) (lf 720660063086346376) (lf 720660063086346376)) (lf 2523186) (lf 139103053766813) (lf 3424537)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372719) (lf 1071984270166769830) (lf 3490121))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (lf 97318121824393) (lf 14832738501) (lf 13577312604388730732592)) (node (node (lf 1946329093) (lf 16644276252) (lf 1946329093) (lf 1946329093)) (lf 16040583343) (lf 118761685827734) (lf 141304224751841)) (node (node (lf 981871590655615122) (lf 589891) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282282134) (lf 123710025195679) (lf 3260711)) (node (lf 123705863954589) (lf 141300197744829) (lf 132506789404841) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 1335431) (lf 1335431)) (lf 11208532131) (lf 630853) (lf 7315742765)) (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 102816082649251) (lf 62128917192777) (lf 679987)) (node (node (lf 100615582834835) (lf 13087637548) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 1794139) (lf 3326211)) (node (node (lf 8117414155484147122316) (lf 16107044936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100906021021) (lf 8302034753247350751392) (lf 3473717))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 30239724199971) (lf 99135164195684672269221896) (lf 132507057627309)) (node (node (lf 11879456905) (lf 100065759117336) (lf 11879456905) (lf 11879456905)) (lf 103915460010125) (lf 5839151123) (lf 8389615723)) (node (node (lf 10330320810210796666888) (lf 13893025846) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8855234388183685070992) (lf 8389402717) (lf 3211535)) (node (node (lf 10671579287) (lf 126458199326806) (lf 10671579287) (lf 10671579287)) (lf 4362592287) (lf 195720318353476) (lf 3440961))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 5436448837) (lf 1080995317645164718)) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 52232641372183) (lf 1153060608667254972)) (node (node (lf 972865490711134344) (lf 138550948364346) (lf 972865490711134344) (lf 972865490711134344)) (lf 2523156) (lf 139103053652125) (lf 3195163)) (node (lf 35736342732817) (lf 864796144299262110) (lf 1908841) (lf 3260747))) (node (node (node (lf 9887797121270329483268) (lf 10200743943) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 15906480269) (lf 132506789224625)) (node (node (lf 86321931657349) (lf 102265856147496) (lf 86321931657349) (lf 86321931657349)) (lf 35737416622121) (lf 5973401673) (lf 141304224555201)) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (lf 11585104751532957909034) (lf 1843297) (lf 3424553)) (node (lf 88521223381137) (lf 869299194305052832) (lf 131957033582760) (lf 3490135)))) (node (node (node (node (lf 873787397950718084) (lf 3539301) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1630279) (lf 68727060930637)) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (lf 1417261) (lf 101553310987325458780586000) (lf 974951)) (node (node (lf 118209782161559) (lf 117659287601196) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849705) (lf 14967087323) (lf 3457285)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 139100905906333) (lf 9445746396616225063072) (lf 3408183))) (node (node (node (lf 73735) (lf 3408241) (lf 73735) (lf 73735)) (lf 88859811084653856798556166) (lf 99135754527527676485861384) (lf 1957999)) (node (node (lf 14027202705) (lf 13087473688) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 6241804309) (lf 1007707)) (node (node (lf 10330573015638421454856) (lf 131953610063926) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 417827) (lf 68725987057693) (lf 3326223)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 108203214782563847118798918) (lf 3211591))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 40134926082057) (lf 40134926082057)) (lf 57727112241161) (lf 6241755205) (lf 62129856946225)) (node (node (lf 172051) (lf 13087506460) (lf 172051) (lf 172051)) (lf 11879702695) (lf 103367511432038939215052822) (lf 7449862207)) (node (node (lf 32437539397651) (lf 12885549120) (lf 32437539397651) (lf 32437539397651)) (lf 11437512784544503578646) (lf 6510338139) (lf 3440925)) (node (lf 53328528744465) (lf 35738356162593) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 95118293082253) (lf 11274616839) (lf 95118293082253) (lf 95118293082253)) (lf 1400875) (lf 647239) (lf 9445818464107209818288)) (node (node (lf 30238247673875) (lf 11274879016) (lf 30238247673875) (lf 30238247673875)) (lf 26941055115281) (lf 48934106505241) (lf 141303419248833)) (node (node (lf 10478164980977407000588) (lf 15436636262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 105015911211163) (lf 53332689952801) (lf 3244331)) (node (lf 123705863938193) (lf 1153027620231053472) (lf 7315742763) (lf 3277149))))) (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 811075) (lf 16040960235)) (node (node (lf 918828891648401540) (lf 12214919222) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 1827023) (lf 974931)) (node (node (lf 30238650327059) (lf 126455112319016) (lf 30238650327059) (lf 30238650327059)) (lf 35737416572945) (lf 12691792317210438467608) (lf 3187075)) (node (node (lf 121506840682645) (lf 16912449603) (lf 121506840682645) (lf 121506840682645)) (lf 103366643761306) (lf 12986944728738332016672) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (lf 94569275629700) (lf 963883583311200390) (lf 7315497005)) (node (node (lf 5436088337) (lf 2031623) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 1080987069898670284) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 138550008840236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 6510321755) (lf 3178761)) (node (node (lf 4228112407) (lf 16107044943) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 6913024035) (lf 3359035))) (node (node (node (lf 1237127) (lf 3539313) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 1794255) (lf 7449960551)) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 1531274456747098180) (lf 208915598884972)) (node (node (lf 119307817394327) (lf 12482838586) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 105181121531399715726917660) (lf 3277079)) (node (node (lf 53328528793629) (lf 16644882534) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 128108608413863) (lf 3408201))) (node (node (node (lf 92919001325701) (lf 3359103) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 14832771277) (lf 111225344864161882050265136)) (node (node (lf 1677893637) (lf 123155772080156) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 122060287959238) (lf 1720439936224313406)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 6376054815) (lf 3457315)) (node (lf 87046201075363972919820304) (lf 1441187619047604256) (lf 7047028777) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 5167980613) (lf 7584194667)) (node (node (lf 9961593105864873607174) (lf 12886007872) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 62127843418185) (lf 1007667)) (node (node (lf 84023517438318590189256710) (lf 100067101294636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91880723694654925561987088) (lf 136904298930329) (lf 3260675)) (node (node (lf 8117288054694580748428) (lf 14362001480) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472891) (lf 141302345474257) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 44535120453641) (lf 139104127639725)) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (lf 130304812884139) (lf 745555) (lf 141303956185305)) (node (node (lf 18143619751945) (lf 13087719478) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607913) (lf 6241869853) (lf 3195149)) (node (node (lf 10805829783) (lf 16912449615) (lf 10805829783) (lf 10805829783)) (lf 35738356211743) (lf 195720318353506) (lf 3350935))) (node (node (node (lf 22541129293829) (lf 3539315) (lf 22541129293829) (lf 22541129293829)) (lf 127005875298467) (lf 1925339) (lf 132507192058031)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 1531274456746983444) (lf 208915598770268)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20669939732) (lf 139103322218701) (lf 3473689)) (node (node (lf 18143888220177) (lf 16913465468) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372703) (lf 127558852591782) (lf 3162443))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (lf 128104984289417) (lf 15906480325) (lf 141303419363565)) (node (node (lf 237589) (lf 138548935098396) (lf 237589) (lf 237589)) (lf 8781505959783715651750) (lf 122060220711062) (lf 141304224751809)) (node (node (lf 981886983952621714) (lf 1597512) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465886920854) (lf 123710025162911) (lf 3326247)) (node (lf 106113677910169) (lf 141300197744817) (lf 136904835915945) (lf 3408215)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 565253) (lf 8389533805)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 53331750363153) (lf 13651140118577370775602)) (node (node (lf 118207768879251) (lf 11543314476) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 6376104027) (lf 3350935)) (node (node (lf 8117414157133615890572) (lf 2031688) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557073053) (lf 9445746397716005191840) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 99135754491495030974873608) (lf 139104127393965)) (node (node (lf 14026940553) (lf 102264782405656) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 5973368901) (lf 8389615707)) (node (node (lf 84628054144109948558278664) (lf 117659958689846) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 8855301943827497287824) (lf 6510321693) (lf 3244303)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 1892455) (lf 3473729))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 6241787981) (lf 1076488969238724782)) (node (node (lf 1677893651) (lf 102265050841116) (lf 1677893651) (lf 1677893651)) (lf 7449468967) (lf 103367511432038939215151174) (lf 8255299679)) (node (node (lf 972865490711117960) (lf 12885450816) (lf 972865490711117960) (lf 972865490711117960)) (lf 1499191) (lf 1135030266232520908) (lf 3244315)) (node (lf 53328528777233) (lf 864796144030826654) (lf 7584161895) (lf 3293515))) (node (node (node (lf 9887797121271134814221) (lf 10201653272) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1044928033423917192) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (node (lf 83572884127876) (lf 105564391079976) (lf 83572884127876) (lf 83572884127876)) (lf 62125695688745) (lf 5973401625) (lf 141303956250849)) (node (node (lf 51129237069837) (lf 15033172035) (lf 51129237069837) (lf 51129237069837)) (lf 11585104751532957909018) (lf 53332690051153) (lf 3457321)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 136355549880488) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3359079) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 56630687899719) (lf 68727060930605)) (node (node (lf 2214731785) (lf 15435874311) (lf 2214731785) (lf 2214731785)) (lf 1351106279510458380) (lf 101553901283135817486237712) (lf 974935)) (node (node (lf 100615985488019) (lf 123156845821996) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607919) (lf 14832853147) (lf 3482023)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 864795044787617948) (lf 843875) (lf 3424567))) (node (node (node (lf 188423) (lf 3441009) (lf 188423) (lf 188423)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 7584211051)) (node (node (lf 7674638256168252833928) (lf 10201137176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 5570600981) (lf 1007675)) (node (node (lf 10330573015638421438472) (lf 16644489270) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 417811) (lf 8389369933) (lf 3358995)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 108203214782563847118798886) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 3441021) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1333122667527872550) (lf 7315497029) (lf 62129856913457)) (node (node (lf 15944596496389) (lf 10469572636) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 103367511432038389123694614) (lf 1720442135784570974)) (node (node (lf 50031738724379) (lf 13893107776) (lf 50031738724379) (lf 50031738724379)) (lf 11437512780695877238806) (lf 6510338135) (lf 3490077)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 62129454243881) (lf 3342673))) (node (node (node (lf 95118293049477) (lf 11275395112) (lf 95118293049477) (lf 95118293049477)) (lf 32438747504683) (lf 778319) (lf 9445818464106941382832)) (node (node (lf 47830433718291) (lf 11274936360) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 6510288969) (lf 1157563659344281824)) (node (node (lf 10478164982626875768844) (lf 16107044931) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 855787295844155546) (lf 53332555735073) (lf 3309867)) (node (lf 123708011454621) (lf 1153027620096835744) (lf 7449960547) (lf 3211615))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408225) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8264866511433774596240) (lf 1614019) (lf 16040943787)) (node (node (lf 918828892453707908) (lf 12482723847) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318609451) (lf 1958095) (lf 974899)) (node (node (lf 47832446984211) (lf 131952670539816) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 136904298930391) (lf 3195139)) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (lf 104466155389082) (lf 12986944727638820388896) (lf 3178801))) (node (node (node (lf 4630683653) (lf 3539303) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 1035941177349128326) (lf 110016824881924623630434348)) (node (node (lf 5436219409) (lf 2031751) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 1008921229322190992) (lf 17249018089)) (node (node (lf 1253401) (lf 102266795671606) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 68725987057755) (lf 3211529)) (node (node (lf 6375596055) (lf 16107823216) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 7047241797) (lf 3391803))) (node (node (node (lf 1368199) (lf 3359091) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1925327) (lf 7449927727)) (node (node (lf 3422740499) (lf 126454038577176) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 1531274456747098132) (lf 208915598884956)) (node (node (lf 119307280507017) (lf 12482895930) (lf 119307280507017) (lf 119307280507017)) (lf 3959840787) (lf 139103322218715) (lf 3375385)) (node (node (lf 35736342749209) (lf 138553901154406) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 130857454854342) (lf 3424585))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 204821) (lf 126454307012636) (lf 204821) (lf 204821)) (lf 12819226791) (lf 999917878962077846) (lf 14093861976347205419070)) (node (node (lf 120409073885339) (lf 16644571200) (lf 120409073885339) (lf 120409073885339)) (lf 12752183462) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 88521357631641) (lf 175926222913568) (lf 62129453998121) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (lf 6644129827) (lf 598085) (lf 68727060930667)) (node (node (lf 1302673) (lf 589831) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 62128917192781) (lf 811091)) (node (node (lf 84023517546408279848181766) (lf 102266124582956) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 91882494582086001678942224) (lf 136354476007638) (lf 3285391)) (node (node (lf 8117414157133615939732) (lf 15033172040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399599773) (lf 123709622460577) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 57729796874309) (lf 139104396091597)) (node (node (lf 14026940557) (lf 92369177608216) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 679955) (lf 140754200363224)) (node (node (lf 48930482233365) (lf 12214403126) (lf 48930482233365) (lf 48930482233365)) (lf 132503030800529) (lf 68725718605853) (lf 3293453)) (node (node (lf 12819112095) (lf 16913129596) (lf 12819112095) (lf 12819112095)) (lf 4362592311) (lf 195720049868868) (lf 3375425))) (node (node (node (lf 22541666164741) (lf 3252619) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 1053962173398220994) (lf 1080995317913796814)) (node (node (lf 10403111059) (lf 92369446043676) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 1761367) (lf 17249050861)) (node (node (lf 972865490711134356) (lf 131953878499386) (lf 972865490711134356) (lf 972865490711134356)) (lf 20669939732) (lf 123709890863261) (lf 3490073)) (node (lf 35736342732825) (lf 105015911309487) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 24740957888517) (lf 3506559) (lf 24740957888517) (lf 24740957888517)) (lf 792726454291169416) (lf 15906611405) (lf 141303419363505)) (node (node (lf 172037) (lf 94569274638376) (lf 172037) (lf 172037)) (lf 1450033) (lf 1777753) (lf 141304224686305)) (node (node (lf 1286173) (lf 1695811) (lf 1286173) (lf 1286173)) (lf 104465886920854) (lf 1008928926708908190) (lf 3375401)) (node (lf 123705863954585) (lf 141300197744801) (lf 136905372803241) (lf 3424599)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 13691822274) (lf 7584194637)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 62127843385361) (lf 2072825)) (node (node (lf 100615985504407) (lf 11543371820) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849709) (lf 6376087579) (lf 3416479)) (node (node (lf 1302559) (lf 16912449608) (lf 1302559) (lf 1302559)) (lf 139101174472877) (lf 9445746397716005126304) (lf 3522869))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 99135754527523827993837576) (lf 1135039063399416012)) (node (node (lf 11879587985) (lf 105563317338136) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 5973368853) (lf 8389615675)) (node (node (lf 10330573015638421454868) (lf 123157516910646) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 450611) (lf 68725987057741) (lf 3260687)) (node (node (lf 14966579355) (lf 16644751446) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 61029808365607) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 3375485) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 7315529805) (lf 1974385)) (node (node (lf 1677893651) (lf 105563585773596) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 103367511432038939215151126) (lf 8255168575)) (node (node (lf 1269787) (lf 13087801408) (lf 1269787) (lf 1269787)) (lf 34638307581975) (lf 1135028616763637916) (lf 3277083)) (node (lf 53330676293661) (lf 860289795624386718) (lf 7047274569) (lf 3342667))) (node (node (node (lf 86321394720901) (lf 10469212167) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957384) (lf 1695823) (lf 9445818464107210014896)) (node (node (lf 85771907383428) (lf 11274838056) (lf 85771907383428) (lf 85771907383428)) (lf 62126769446959) (lf 53332287348809) (lf 141303956250817)) (node (node (lf 10477894764999764770828) (lf 15033983072) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 11585104749883086422042) (lf 53332690051105) (lf 3522857)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 1925227) (lf 3227993)))) (node (node (node (node (lf 1409359877) (lf 3408231) (lf 1409359877) (lf 1409359877)) (lf 94569275629730) (lf 98530627489893313900199942) (lf 62129722466349)) (node (node (lf 3288473609) (lf 15436144742) (lf 3288473609) (lf 3288473609)) (lf 1351139265060642858) (lf 132506252353741) (lf 974903)) (node (node (lf 118209782145171) (lf 126455380754476) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 14967070875) (lf 3514795)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 1135011022429847708) (lf 876643) (lf 3473719))) (node (node (node (lf 319495) (lf 3457393) (lf 319495) (lf 319495)) (lf 96218610196643) (lf 1695949) (lf 7584211047)) (node (node (lf 1543675923) (lf 10201194520) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 6241853461) (lf 8255135803)) (node (node (lf 84122774184073) (lf 138550679928886) (lf 84122774184073) (lf 84122774184073)) (lf 3959873587) (lf 6241755165) (lf 3490067)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 108203214755541699262988326) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 3473789) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1333122667058085896) (lf 5167947789) (lf 62129856716849)) (node (node (lf 1946361877) (lf 10469629980) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 122610110881991) (lf 1720442135784570942)) (node (node (lf 10404368998033204142098) (lf 117660629778496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437512784544503480342) (lf 53332690001951) (lf 3522845)) (node (lf 53330676293649) (lf 175926223028272) (lf 57731273269289) (lf 3375445))) (node (node (node (lf 112710479093893) (lf 11543085063) (lf 112710479093893) (lf 112710479093893)) (lf 32438613270563) (lf 909391) (lf 9445818463007429755056)) (node (node (lf 30238650343447) (lf 13892911144) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605713) (lf 6510288921) (lf 1157563658807279808)) (node (node (lf 88521223397517) (lf 16107724912) (lf 88521223397517) (lf 88521223397517)) (lf 104466222637226) (lf 53332287299617) (lf 3326251)) (node (lf 106113677861009) (lf 565315) (lf 7449960491) (lf 3277151))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (lf 1335331) (lf 1630403) (lf 130857723322538)) (node (node (lf 253969) (lf 12483354682) (lf 253969) (lf 253969)) (lf 10994736881380318601250) (lf 1712209) (lf 1007715)) (node (node (lf 47832447049751) (lf 16644374568) (lf 47832447049751) (lf 47832447049751)) (lf 62125695639569) (lf 123709622509721) (lf 3227907)) (node (node (lf 121508719730837) (lf 647240) (lf 121508719730837) (lf 121508719730837)) (lf 106115557187757) (lf 123710025212121) (lf 3211569))) (node (node (node (lf 9592613174099549683717) (lf 3359083) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 30239321546787) (lf 44535120453701) (lf 139104396091627)) (node (node (lf 9731940489) (lf 16912449543) (lf 9731940489) (lf 9731940489)) (lf 103915460059301) (lf 1080978823360118928) (lf 17249018073)) (node (node (lf 18143619768341) (lf 105565330604086) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833297) (lf 53332555816989) (lf 3227913)) (node (node (lf 6375858207) (lf 2031695) (lf 6375858207) (lf 6375858207)) (lf 4362592315) (lf 7315726405) (lf 3522875))) (node (node (node (lf 1630343) (lf 3391859) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 1794243) (lf 110620845065368920025317422)) (node (node (lf 82814444134824463330082835) (lf 131951596797976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3288719399) (lf 1531272257321074708) (lf 1711436586065690716)) (node (node (lf 119307817394313) (lf 117660227125306) (lf 119307817394313) (lf 119307817394313)) (lf 20669939732) (lf 123709890977949) (lf 3408153)) (node (node (lf 53328528793625) (lf 16644964464) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 130857454854310) (lf 3457353))) (node (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104447402149) (lf 14027432077) (lf 13577312605488242360368)) (node (node (lf 1946329093) (lf 131951865233436) (lf 1946329093) (lf 1946329093)) (lf 16040452263) (lf 122060287959190) (lf 141304224751857)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 12752183446) (lf 123710025195735) (lf 3227943)) (node (lf 106113677910173) (lf 106115691421873) (lf 136905372803303) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 1204359) (lf 1204359)) (lf 10699552943005631823907) (lf 4899512325) (lf 8389501035)) (node (node (lf 1433745) (lf 1105992) (lf 1433745) (lf 1433745)) (lf 129205167038635) (lf 53331750395921) (lf 811059)) (node (node (lf 84023517546408279781031942) (lf 105564659515436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494649641645491191824) (lf 123159866687640) (lf 3293443)) (node (node (lf 8117414157133615939724) (lf 15435874376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021037) (lf 9445746397716005191888) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 99135754527527676485877828) (lf 139104396091565)) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 6107619411) (lf 1024123)) (node (node (lf 48930482233353) (lf 12214460470) (lf 48930482233353) (lf 48930482233353)) (lf 132504104607889) (lf 6510321741) (lf 3162383)) (node (node (lf 14966595743) (lf 123159664394326) (lf 14966595743) (lf 14966595743)) (lf 4362592303) (lf 195720318304324) (lf 3408193))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 1679437) (lf 1080995317913600174)) (node (node (lf 84672462880915) (lf 94568469331996) (lf 84672462880915) (lf 84672462880915)) (lf 7449468971) (lf 52232775720983) (lf 16980484317)) (node (node (lf 972861642219094152) (lf 16644522042) (lf 972861642219094152) (lf 972861642219094152)) (lf 20669939732) (lf 139103322218653) (lf 3522841)) (node (lf 53328528777241) (lf 105015911309471) (lf 130857387475110) (lf 3244363))) (node (node (node (lf 9887797112474236461060) (lf 3539327) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881915957412) (lf 14832738445) (lf 132507057660081)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 35737416622125) (lf 6510288983) (lf 141304224686273)) (node (node (lf 18143888236557) (lf 14362001475) (lf 18143888236557) (lf 18143888236557)) (lf 1531963) (lf 1004422578034032798) (lf 3408169)) (node (lf 123708011454623) (lf 141300197630113) (lf 136355549880550) (lf 3473751)))) (node (node (node (node (lf 1597603) (lf 3506533) (lf 1597603) (lf 1597603)) (lf 93469629776035) (lf 13222035588) (lf 7584194605)) (node (node (lf 2214731789) (lf 15033171975) (lf 2214731789) (lf 2214731789)) (lf 1053944579064422562) (lf 62128917192721) (lf 2064632)) (node (node (lf 118208171548823) (lf 13892943916) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 2214846491) (lf 14362001487) (lf 2214846491) (lf 2214846491)) (lf 139101174472861) (lf 9445746397715736690848) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 99135754527527676485877768) (lf 1135037413930401964)) (node (node (lf 14027071633) (lf 10201096216) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 6241804357) (lf 1007723)) (node (node (lf 10330573011789929414664) (lf 126456051843126) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 483379) (lf 53332555702301) (lf 3293455)) (node (node (lf 12819095703) (lf 138552827412566) (lf 12819095703) (lf 12819095703)) (lf 4228341815) (lf 61029808136231) (lf 3547567))) (node (node (node (lf 40134926016521) (lf 3391869) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663433) (lf 5436448781) (lf 62129856946257)) (node (node (lf 1946329107) (lf 10469531676) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 103367511405016791359471638) (lf 7986733119)) (node (node (lf 32437673631771) (lf 12885491776) (lf 32437673631771) (lf 32437673631771)) (lf 11437512784544503578662) (lf 1826911) (lf 3326235)) (node (lf 35736342700049) (lf 1581121) (lf 7047274537) (lf 3490125))) (node (node (node (lf 95117487743109) (lf 10470088732) (lf 95117487743109) (lf 95117487743109)) (lf 1044931881915941000) (lf 663631) (lf 8892402629997261095088)) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 53332287348761) (lf 141303956119745)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 94905178124557991190806554) (lf 53332690018337) (lf 3195179)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 7449976939) (lf 3359067)))) (node (node (node (node (lf 4630585349) (lf 3424615) (lf 4630585349) (lf 4630585349)) (lf 92370051022980) (lf 98531217785703672605851654) (lf 8389501005)) (node (node (lf 5435957257) (lf 16107044871) (lf 5435957257) (lf 5435957257)) (lf 1351139264859291660) (lf 132505178579089) (lf 7986798679)) (node (node (lf 118209782210711) (lf 131952938975276) (lf 118209782210711) (lf 118209782210711)) (lf 97318390276241) (lf 122060556427418) (lf 3522821)) (node (node (lf 2080595991) (lf 15435874383) (lf 2080595991) (lf 2080595991)) (lf 1135012671898615964) (lf 811043) (lf 3506487))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 1794253) (lf 62129856897071)) (node (node (lf 1812111379) (lf 13892780056) (lf 1812111379) (lf 1812111379)) (lf 8707709974640019669132) (lf 5973254165) (lf 2072701)) (node (node (lf 119307280507029) (lf 105565599039546) (lf 119307280507029) (lf 119307280507029)) (lf 3691405347) (lf 8389369885) (lf 3211543)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 4228309023) (lf 108203214782563847118569510) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 3506557) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929608) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 1946361877) (lf 13892812828) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 119311441649815) (lf 1720442135784439870)) (node (node (lf 87421711769747) (lf 123158187999296) (lf 87421711769747) (lf 87421711769747)) (lf 93696104730988573316399126) (lf 6510338079) (lf 3178785)) (node (lf 87045020344130017658339344) (lf 175926223028256) (lf 7584161865) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 11543830572) (lf 112711552966797) (lf 112711552966797)) (lf 58827831877675) (lf 1712335) (lf 1007735)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446957) (lf 5973286937) (lf 1157561459784024256)) (node (node (lf 121506840682651) (lf 2031683) (lf 121506840682651) (lf 121506840682651)) (lf 104466222637210) (lf 12986944728738600517712) (lf 3440941)) (node (lf 123705863905425) (lf 581699) (lf 7181459499) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2266530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28742624b838bda1b9c3564b818d6a14e436241af835606bc0a384e68fab1f5421d4b7f86962df65108130943f1784130478d89fa0394298813b143e1e325bdc13b14420d2a53ec36906ce0b9453e4b7996de2dde3f286c496eb1a2c34786c9102a16aa5b9c4a909e210342638b71950216a25b7c53109892db634484c496d70cd41a44b3f844a0da23efc40d167d1e363c687df16d30d3434884c496cf155c2754a778fd21db23b9ca770ee52d963648b638fca13125b0c6c316bf29043344a4b847e292a5aec1010d460d621bdc16106f52d6e20d85bc96b30c8c189809286170c2c3c2c78501152d5e40a85a8951b1b0440aca8d10291d3e30986c28e93213c3a447218e421d3a398c73101152d56510813a96a7106c5a8c59b0b712d3e4f4834e836b0e841fc416b836a05aa38dc71b0ee52d3604587d910a21cba5a5c63316392d2612383648ee3213c3b84b4787420d9a4f7c9ef0ee12d162488584968704741b447cf8f9e10ea5a0c5b110221dba59fc59b0b512cf608c84e8967715d409a4b39881a177c2d84b3789fa076c09a4a19819a286259ac0eb166714cc5974b318b5a1a342634b2f89f62caa596c40d14d52cae20684ca96530e841b24b2789fe016409d4b2582320d9a591c0e5098d2c860a0826c8fa308fc1b2470d88761c343e84b1f844a16f258ec07f05812c6e11583b306ad28660d8816a8e9b202c3a647178f1e1e4438b871b10b6205436486870b5507b60f68a18963304641b44b178d4208bc1ab4b158ba216c2589c08f06460f541fc4b11807600f41ad4b0f8d361abc2ad8531161b1b7c55586c4961716ac34386c29613175c117825a94b31a2c3428a58960f08bc2ee825c948f076c52386c2960b03941a847e990ca1fa2111c3c306fd087610e800b04452c0e0fe832907f11ea639a88310f512c0605a809295ff159c2714afd822a024a57dc3ad07b9218e43188650f152be618c80928f970cbc18d80928e071c0c3e5843a95ef18f42ad86e095eb0cdc1a44af38b3616aa578c4970cd12bbe35786c295db0cdc1a78a070d852bae427885a95d3180c32782e905c60df2573c69d075a18f42ed863e95cb027404d83e295c706d428e856c95c312a426a4adf886a027c21746e381ca13fc1a58691098d1b86371867f0dc12b7635d837095b71a1434586de95b301e45644ad78d0e1a2c56ac5ad15a727a41a4471d8a621c72549c2e705ba09d238ec71d069e1a2c34886c509921f9642d87e1909e1f8238ec78f0f261c5c38e885b0fca2a4a568c31d15712b3e34e83b706b12b3634586c4959715ac0494ac99576024c563c161079e0dfa55dc28915752b161728274958718f432f4ac182c6033a55fca6f0cd12af63e6843a95770f341be475b8e3a1d6a38ac7150fbe131a55cc21904d92ade1458382956b0f3c1b3475985220df20bac75902e92a0e1e28a829567156c36f4ab18622024a557c243155b0f341b1475993ba1d62555ca3910a92aa613a821104ed294629885849037294440d4aa787860d9a552c24301252a8e50e84c695430c6413a4a9f943a0d3a54ec3e51537297c1a84a99864209da3dec8310f792a5e35786210d852a5635a86c49527132434486c495231ab434a86fc951f186c53ac2a114ea1b0a546c83f10b92a2e11f836895131a544b34a878402142c0a84a8593d216b2541c3c701252a0640a883f0fc529ee1218a7a94ff0b6c53ec1ad012529ee1e4836294f30c5c121827494ef1c6c3c8475d8e421d7253ac85d0f0320fc3c04a73862e024a538c6690b6229be41c881190b22042536c717100d29ae25484c694d314fc3644a678e7e299642987508eff1e3c427877e94c71614521ca430fbd2986530831d0642258a530c90f0656247a1a3c3db068e297e4ec87ae94bb214c3bb4813909e204a52dc32b04e91da6418876894b328f41ee4a578db6295651c880294a71e5c3b64a5190ca20da527c3b70dbd2936045843b0e62214c3e64a4b86ca0da40db8120949305540674a4793f20f92404c80b101129162c0885790ae290e42c8804948327dc41c4a3f947220da51ec6dd144f289c431481f909e207a3d0c7210f4128ee4078a3990ca218a51bc101131528d640f884f10d128ce31e8660946321a43cdc84f0f3528be12385ca945b1354515c8691453213c3f64a2790ca1eb2512c34b0f2b1c843ca4a23826e28863c68a1f90b21d1a422c6930d8a21144328854943b28143c94a1b8a7e1b1250cc1ff0125285e4228692942b05841bf4a138a421b02508c07905811ce63df871381161c4c39c4a0f842a094a506c5091315282e19b86c914130d2c503c9dd10b5281638e87e4940707fc285859694030cdc1a5429785820af4109829693fb076c4fe49ff93f20f7a4fec3df13f71b144fcc7af13ef216442b49f5894216524f9c80f13e3219440d479790ca1e5a4f7c84f0f6127b6002808b0e0a214c3984709800a1c1e384870693d716ac4f4c79113cf20fc40a49e5866a0d2a3dac7210f69278e42c87de93c3001421d8707109a1f3a4efc44b0aa9277638b878e93b71ad436149d990b21e323c2c72f10a21e124ebc38d06f20af24eac1f903d2024a4e9c5e9048e09d24e8c943139f103426144498892006231fc22f0b761a3c1ab4235846a18fc2dd455d820e15741d584d50d220d624e6c2ff07b9) (ReplayFast.packedGroup 6 0x2cc2611c7c510d130860d981bb0a3d307e1ca862f0da12b260068ac88eab022c39a877b0eaa0a0c0ae8376983b1e2c1a64c1b8ab2157c52645a380a6076409d427d80b21794130420f84fa168c10740c7895a03e40634c19895a131260bca310db930564ec87af15f5304e3d789d906913046072834a981f185c59c45fd8bfa20ce04588330c8d1d2e39e874a981b12345264bfd8bc62ff2002c0050ef60a0a605c0c314cf0574533810a98070bdc1ee4b9d802e00543fa4aed8a2a1c1a564c017002a209a55ec27b13d91ce623c8739084126164c989818d2a26524bec6030c9d25e613e8adc92eb023419849718d3a0d5a4b5c1b1019a048a4aac38d00f20ada495c2f50c1a2932488c28b043208fc10b48f787860e1c1f88b59022a0d9a46cc31d07e122e65f4801490ff0cd4425887b869621de4ec879890e7159c28f486586720cec384485982c20f3c1c0485380c202ea428c38706260c8c1bd484f8b3e0c9a426c61312090dee541837b0125212e19a8358888f0cd41ab416782ce111a10fc2bd056e18a400b800d043d21261c68ac8908f1ad4576483f8d462e7200cc8a1003120f644c883e906322a441e482990e620c2413c8a51051208644188269017222c41047ff912a202a3fbc89d0ffd1fd643b87f68fe321ec3fa47ab90fe1fc2335c88f0f55101e02384068adb0ba4335444d808a15b2211c481084510962408424884311e4210441f88f2107a20ec479083910861ff8420883f0ffc20f441d87fe107200bc01708990036006844c802b0054226401992fa006241fc975003120f64c28018906322e400c482993020062413c92b003120864aa8018901725c400c47ff92f200623fbc8d900311fd647b80188fe3244400c47ab92d60062223c4470031101e20380188e231eac388477d8f561df23b5c7ab0ed51d5e3d5875688771ffc21d408b8ffe022a002c7ff00091cb63ff872c8e1720c438547d7909a1fd23b3c84d0ecd1d0642687408f7721343dd47d390a62af2382c8530e091ede42988288e57214c395471f90a21c7a013c7b7004d1dd63db87748f071edc3c147c5909e1f1239bc8590e6d1e9642c87a488c3202c230472f90161cba3e4c80b0fe11f1e40587c88e6720fc399470f907e1c3a3b1c83f10791d8641f88208e7b20fc3e3460190ca180228bc8650a2d083e432820e818f2194063469390921a4a39dc84b0d251cde42386928c03209c30045178fee145a230c7d708c110ee3e9843a841f1d8410747338ec6083a063c73b018d1cbe39e80c681171cdc045471f8e5e022a38cc7330115009e38f80268e1f1c6401340058e1e0012385c70b00091c4638880048cd7180c335864e97c313d45f04b99871a2e625dfc043177d2c4e0468b128abb1a8c2ae47cd88fa1f3256cc38d15b12ba62428ae8973b13cc60142358d4208d2567c33d159d08ee01e823a846f00f411b41098076042211cc03d0471126e23b849a8c8f11f4323456588f6159202ec03900b9016e01c805a884300fc210441f807e107a20ec03f0839126623b8498821f00ec087410d80760432085c03b0215283e2f48b9c80d3010403440678082019a253c47f094d129623f84a4894711fc251412180860482091c043024515b616f8a0e84a30114128424f808a093a129c04504a51056241856c880b101420a4417880a105a326c4850c99193e242864e8ca31214328456f890615ba211c4070845194e2428652884b101c2124ae389062b8a604c63d180f166c2dd4c0596da1b12601c4a902021352575c7430e6b1cd404547a98a7e2baa1e0c6dd0cc20bcc36d8661034e0c1c3d483c08e0b1c140024c0180c209b25ffc7a510b2219a5fec40d08691e9e3db87a68f4721943d14a7f816a29fa5fdc68f0b552fe608e836697ef16ac50bc68f06990c9e4328a16862b0c9c18a8092905f0a2c1be428d851a085a3a9c0ed0e0f057400287070ea51f3621d86470f9a214c417477780ca2ed40a9846f005e02123a8c55709c5000e42987510eee05740018282823f047c1b34bf588da11bc15e4bf3940e0d425f8c21b04d92d8e5b186c497df04642724bed808601141b14beb871a2fa6147837c97cf118c236867897cb158c2b08a4c97c72f34261475f8ebe022a5f0c57f084e134a5efc6390b9d077e04581df0ebf1cbc428875e97bb023c04683d495d703ac5754bdb890611fc2cb4bd98d5e1b125ebc43d088615523d4c7a901151cd6418873497ab11b42a94bd3866a2c5a5e8c9490ab6251a5e7c34d0ee6096a5e6c68d097616b25e5c11309cd2f2625484c4978f121424085cc954b0d9c1b2811515492f1608c814c9787090c1b2478f8d5e1e3a5e0c1b701252efe1fa83fb036e29ca5dec3cb0792024a5ddcb750e2e0d225dcc0eb11552ede1948a72976b019405d49df8882277a5d9c48508fe19ea5d8c6810b552ebe362868909852eb625484d69757112c2a94ba98cfe1b12575c34b0f1f1e3c57586c4974f03dc5d2c55709cd2e8e10c828b056d2e8610c82410516085a5cfc16303192e76122864b0b8d2e6e35786de972f01e45cb4b9995922b645cbc1f103251c06428870100092e561638660972703dc26b4727909a1c9a5c8c41909a52e3e35786c094db1fa43e047ed94da1fb25c6c31d07e52e2e28284e6971327c442a471d881a1c725c3c34b170b)) (q (ReplayFast.packedGroup 6 0x278c2624d9983b60f8a40dcac3103616e26cbc7eb102216b26cac5b91046207c3e4886909a6364e3448d489b23204c41d8ac29a4f28745974a739b1e349c5de81e714e60fca6c7c1f706520fea6c6c5331b1712a426284d31b13278c3f5487f81ca21fa6c3ca810985361659c894298e703946394d83864e1e2a6c0c4a9128613c44e84d7f89921a342d64d7d8836355a520c7c9104528c65188c2c8d8f0c1413e46658d8e29043324d7b924a1ad449e4d79870a0df41c4816887570eac6bbc1c907bd35d620685e3165e2a042d84d7382c60dfa6b8cb5d1a6620fa57cc69d01d635c2196c32d15f135c61d6887e9adf14142714d6d866a0eb41ac4b73881a166c27f869f08362dcc53587dd0fc627c439e85b90cae10ba6b5cc450b5135a64ec89e30dc5359e06f85d1132a13fc2068c7398e61a3c3468aa3069917c62d985f09acb1e544f24d63844a2ca26b0c79506a1357e4f48b049abb10743dd87ce9ab7166c2d64afd977a0d941b3824d15f932163088c84896312bc25889e09ab30a5410b4d578d4217746ab868f0d1a2c5c69984d29aaf1a8411785bd104a208c3d087c9162e1a442694d558db628fc32f4d5395de3546520866094db164c2cc8557090e134c53684369a13184c582879113b227743b187af10b634226a7c55714721abc1d6869d0dbd353669e86211a97279c42e86c29a931a6c2ad86da9a8f184c6a2c6c31a87281c1a44c5f8d361fa451c84d318be1b6a6a0c4fb0a621b1442d88130fc210342f18be397c62cba69fca07152934f631085aa9a77172c2e282e7049d34e62d4868d09851d5e1b980c306e20dcc2fc815d0eae1f5269bc4ab0a5234843624d358c360bec5b04d338f921e7a52bca570afd34c648d839311c529ae2798a6a9a4713f42988d230d8134be39e87e29a5b13cc5e44d2b89fa125c0ec8a50837f055c0df81769a5314c424886c108721f1442d4d27977a0fd25b7c4fd16dd27f629889fc9a4b0cf41db8b17146230fa691c85b0fc2132a690c85b0fc2130a67fc99b19fd28461918a109a130c1468486609a3f12b42634d1199fa344268cc199034a16021d2c3a51a320f7a1a2c345095a1cda68ec2d30596096a68dc6b51435126624c86669a33065c1b94d1785961f3268ac6430b712c6e19e8b1a876b0cf407e83b49a271f3c2cf8708994b1f4c66b8ca5149934466878a4d038a0ec41ef4d0f85e20ebc1ee4d0d94ba1cc2685c24b0b8d342667e86c30d960f941ee86b10d6614ec0e282d51499341e2fb8a4c9a0b043c09c4d03876e1b72416c43b1059340644f897b149933fe44b8973149933f618181d707c9071e0e380fd027133ee31d86dc99f30fc408f8b5899ef067c1b94cf58a7618643604cf388ee11ec2bf4cf196222202677c47708fa197a676c59f0b5533ae6318cb914990136026826098db31b412f43b5876a0d62651cc87194618543e94b4d969a1262674c9ad002e003400a883099cf076c1ef4ce5874e338e18283dc99c3121c2c84cdf8f2a2c1217cc2f904c12cfe07b8b3e99bb014c0e5813a99b718bc31989a5002e003400a801899b303dc1b34cd7877e0ef43984cd590ca1f3a669c70918ad334602981d70275333e0e98584985f19a461784970e61333665984c50ff2150a665c03b007204e2664c47708fa199a663c45308a2132a662c7d50e220d0c4274cc388ee11ec2c14cc1891a14bc2bf47f9898a116426345438e1a1fe42a14cbf8e0a1d9265ec4ab02b614ac6598516997732cc2b24cb988020ff42634cb785e20e8c1ee4cb5838a069409a4cb38956144c2624cb18956148c2ac8516995f066c0ce86de83c71d7c0f14cad88fa11ec36d4cab8802100c1934ca9868632a263fc6bb0abe31fa654c59f179a0c9a617c6690cc212346174ca78d760ee4652c6410db9328e64385b108221f4a650c909193f1a544834c9791fa325a5efc22517bd32760728c66993718245b94c998c2a1f3a64bc00d002e00543f84c95874e30fa649c6bb064d32461ca8c7098d7039463548419082199a647c337182132363b3823a991718f434c86da991306c40c74c878c1632162ce85aa990712ac29184c49903199c2bc86e098ff0eec36f4c7d8d3626d263dc1550aae147a63cc091011a0cca63bca3f0cc131d61d38c0298e716b440c88170f2a28141a68691164531c61fd83f507962d62637c3a1187d31b611280f706d931ae27f8c24964f2c145108b2698d32c1452f83dc98cf28044ec87af18cb0e9c1ef4b9d801a2e72631c03b007204da630c4ff09e6262a62dc69918b5317e20c8c5d8c72171262dc7bb10ca10741a685b918b31d843c84c57875e0ec438c4c558b36175c2d54c5389361c0c3ec4c5190221f0a627c7e313ce16b2626c8190b59312e35d83a7156531261b28369036e03240904c479262005c006801510411d1625484fd166e13543f48744988b29bc330484190122102621c2e504a1310635d8ab2987f1aec6164c3d85ce193a61dc0d901da278261cc6db1456134a538c2fb0c2e12445384c37881a16b261ac5230a5e1f52513c6bb074e0f745138c2c9867204441c8a329863124c2448c1a985f18ec3e94ab38d362aca616c6990c7a1b72615c7190f76107a59dc101095213f43c587930fd21d345028b3a9853166c2de4b3b907e2cec2624c278c72171a612c5e3081a) (ReplayFast.packedGroup 6 0x2522706c9f71c17184c5774a6d835e249429ac335182514963348b5f16c2210c29285350d621ed45364e09903a278c2614d818d4208bc58384290b79221e459888712921a544a88b0f8bc6103456b8d4094db0f741f283ab0752077452648878d2a254444386f3161d221e44389470a121a544a886ad0ba210344e888190b6216b4309859b129a179c4a549d1835e37544924887835e249434a895114da252c44389d11b021ab42f3894d0c262ce440c8dd58f2a2daa6c0c5e30d2a25443798d85129927464a484f5099a1a546ea8950910f221c26684230d2a2544276850b129212a42988d8113a21f744a68a390bce171431c86af1a91355e18181dd07c929b6536841b0bba06bc492822f1c1129b60d7892514da24fc20d85dd045e1a8c34a89510a4213c4298853f1292234c28581f50d5e0eb46ab85570b261bcc4a68dd98c7a3762536ce0d083617740d78925045e1a8c266869512a212a42788e0b12921bdc1008e0f0a4214fc536859311a601240a98a8701de06e40914e0f883606bc4928e098d463822705c41b0bba06bc492822f0d461a5470589509c1b106c2ee81af124a08bc351869512a2142c4a48e0b8a6238223f6c7ed0afd38262cd8d810b7a381e3b087e29c0b0bec5af4dfd8a6236025becb7d06a12d5606e81cd16aa0d425fdc613143e1dbc4ec881117f60d22579c61315e536f60fb81e7177a36f25afcb5f0d9506be4a1869512a237f44a68613035e13b42068e050a121414459894901ca27443448d229c0b37f44a685df0d2a25440d784ed128e12a44e889490a16372c4594e038bd628ba4e8c40d0bbe184c29889d10fc61f844f3885b0b52380634386c09bfb06bc276869512a2221c6fe88b30a12142c4a1894708462524254853113a21f8c4f38d5b1296179c5178e0111e1356e20685d51ab5380620685e30b5a1a1c6a04dfd9bfa06ba5c2c0e5170a37fe430885b0f2a1f845b44b8581ca2b343628c110d122e126fec0e5128610346e88df99ac21f9a6fbc60f0f9d37ae20689429ba313b434a895114d6132c4a385310a0a25226e5c40d18e534262908bd898d717846844b1f8f261e4450289e718d6250a0d7c1af0d2a254435685d1163e179c4a689431b0b184c6fc4b1f835e1ab42e8894b0b3636144a18947081a1a7c278841b0b5a365c5d6880f01ee27c458f8368961f2c3c4a64da3902637da6c2c1af0d5a17444438943084a103459e88b309fe31ca5e2ca3913e2252c34c869512a21abc31e86db1b461d42587c6131b0a204c42d869515de25420d7c69512a21a9c0d7893f0dea1bdc4a689490c2614c46f5885b0fc22c3c5e284a9128d2f164a48bc5165e250a5e2c0d101d6039446988b303e62f12587c69512a206bc49f86f7129214c437a894d0c2637ac42d87e11b9627420d7c6a71b960d4c34a8951110a25041eb8dd1129a1bcc4a485310d5e1b1442a88610fd21e545828351069222cc06880d901da1a1434883390e0a1cfc587811906ce0da40a7814d05ca06bc1e84b0f9292251c5e88b0f09aa0ec40844dfb8bbe37e62068df49bef216c5774df58b622b5c6a54dd18d2a254435286a70c262bbc430877510aa27c41eb8df11ba222ca6f9c5e104b537c63098dc89bdf2a8c1a84b898ba21a544a885eb1712252a257c4af0ac21a6c31e841b187137b61d783b1149937ae34a8b8f12a118363068dea92570bd44958a4d1bd71ac43614de98c8218ec5264de789522de62988b78948b29143624de58f2a0d226f1c4910bb22b0a2e6c5eb0b99378617483d09bbf183c5774d2f9a5e10e26eec7c70871366e6cd880494a3184c24887df14a2202440b4ddb8c7a0ebc1168dd9985a28d42df4b898c262d4c5c48aee9baf02f40844dd5928e12a44a4853117a21abc34d86c510aa216c42f87e90fc2374e4048be10985373636088570afd1fb63f684d29b97374c4a686f3129237341eb8dcb116613b4277894702322c94273836905ca06ec1e84dd38d2a25446e683d71b9622cc27686a50c262bbc42a886113e21dd46e8cdd108322d444a58dd3044a091c47885e1060a096a6e9c5c706d20d94174811507a12d462e986990c7a2d426e8c61315de215451c89f10d5e2cf44a3869b1ba20e841b282251ba6252c604c5d31811374e3098a2f0b8a23c431c85e1060a354a6e8cc2d0dba31744a54b538d3618f45a94dcf8ae21bf26e6c93f0dee252427d89429b9737344a6869512a2184c6e54dcd8de613f44a44dcb8d2a25446e4caef025b337c43040e190c21ed43ca8cfd06a20d24070812d10ca315c1ef4dc78a722f624ffcaef075a27fa6e2c24b06d9370e52084d89b831abc6dfc59b1a992896512873a9b7b2d641f94dbb8922160a6dccc2d0d0e16e26dbc65d181a1adc36e4c2f8f62201c41d886907c61b8455981c903ba190431d86b9149a30bc606845f0afd367e3cf879b0f9221a46cf4a2d86ca0da41d080f7145a1b826dac71f0e531ca40374db38a5e10246608a439486130a6d4c6b71b5136c625484d29b5f10bc2dc89f10f8136b61d782f507c532663058c98818b03140844dab8c7a30b437086b7183536a635c8a4c9b4f03dc2724da58d721b6a6d1c94b0ba210645a84c0d892e30326d0c68d0b5d2c9e0728b269b3f13543448ab29877148c2978c3a9b2f17542cd8d969b3b12442f286669b37))) (q (q (ReplayFast.packedGroup 6 0x208c40f87c910d2364c26a435f867a0edc1af4e2d8b36174c2dd411b82360d9a090c1b10241389e32485ce9b97092c1b44c0580d20542015c14d005605425fbc81317ed2e063c989dd140a216c6024b7d81d62a6c67149fd8a7e34b238ec901073f13fc2f18dca835f17ac1238a2f06d2011c0d78119084509ce13780b104e506be2f58247145e0d942e382e9178e011c1b481b70126386c35683a10d2a2e040d783c3073e0c7c5d0826f04ea00b4203811d08450e7e07b839f1c4e193c379866d04ea012438e88ab11c6235447586af13f91c760758e2d0e3a073c5be471d91761c744654e2d9186257c0e68b7c9c4f112c3028383019a05a270dc04706d2137c2114b8186de091c1b285eb0b8e0ba45e38a2f008e0da40db80930d2a15b46f086f70dea0fa41f5864f04ea181405382bd1c36389c19b80eb069e1e4c4ee8a0510b62e0459a89949c3722ac47388cf11d6039470d4e279186246c4df89bb01ba386e30b8846948b14e45224b9d848e17ac2e348df91be2e726caca430afd2c0620d869b09ea156c6ca86870d1a30e20d4c1a9160138564d4862d0c4e2b22708c0590a0204ea6fbc2e105ca085a6f5c0cb0a3d37465b686c09a53131c34685a89a2708941364c15892215fa5e8c59d1a252f161948317177a024c1b5c11506d515061a8834901ae039c3458339159a1c24361852d0a8237da293c5270ab215fa50bca170b592e2608a8150963f054c0d5814e9557091c13a8153029e06ac19649ff859216142c080a5034e1c624a7c2cb058e16ea4a6c3490d1e16b2442c1f71109251632485c6928304a44a7492b86422c72442c1e701251f7e0c6818908de020a390c09d013e19a232bc1f307f50d7655586dc825304a435281290d2a25441ae86571a5224fa32bc35d02521a544a886af0e42195c0d78925110a25044a283ad0fbe1eb442a8afb19ce2b941ef86c51292071422f85290de624ac4a647df835e24941d687970fbe0bb44e8c53515f523c634e84468fbf06bc492869d0e42012458f88f104ea0894223435d8d2a254435786c313a22182094c1af124a1a7434a89510d5e1c840248b1f11e2195c3ef893f075a2e243cb8a390dba38445e289ff0d8604a4430835d0f6a089457d82ed04e92f1658f88f10d2a254435781af124a1f7c49f83ad0d3a2e2451c86dd1c2218e430486210c2624344a683210ce92e260d789250fbe24fc1d687210cae1eb43ee885507be2e2409586ad1bd637425c4c69512a21abc58f88f117a21b0a3efc1af124a2c7c478869512a20cd43ef832b063a2534486861b128f350c57747df8e42012458f88f11c3609d411281af124a0cd434e86570d5a2dac3c5879706b604044a3850517891c8632b81af124a1f7c390893f066a30546084721963e23c43908bd117122f1671689489713195c0d789251c2a388a390c69512a21abc58f88f10d86215471689491c4e253439089470a0a388c2f58bc48e4338b44a486f70d2a254435786c310c21c8432b81af124a04045c486ad09da039409b4e278dee2c7c4788657035e24942f686ad1c2b141451189469a4710446914d4f8a622e125d4c5d31c292dfe37b81fb07f51f7e71389471c5a25242828657035e249419a8c1113ba216c3c889e70f161e5c34a89510fbe388c49f8e2f1a9e139c07b8b7f037a0f642c983590a422ea2717c69512a21bcc705894c8fbf2c7c47885d10bd62f444a587df128538b632b869512a238ae2988e2989fa2e12713c657035e2494511c4f302020cd40728a2318212e2658f88f10bda25345c489429c4b190c5264b7f8cae06bc492833501ca2dfa711c6f70d59386e2e88e1b128527b6115822713d92c7e32b81af124a039458f89e49c4303dc20c84e89c3f129433e4a558dbe29542c04e1d8d42040420d8bac9c37195c27f8dca98ef31dc36e4e1990ce20442d44d6b8c2635aa70bc52914993856616863d18ed195e32b89429c27375443086c49c1f08bc60bc3ad0d3a111c3cc89d916d529b634e85cb0b8a089431c8c17088d22ce075834e910f06dc1ea46579166221c4788a6d0cad37f62d48c5198a210ba683c6cb0d1a2d5a5e8c6951a0e25424b5c5ed0dea1ab2419c96b0319195e32b869512a22f4449f88330fc2216c577869512a237f43568d078bda341a6fec69512a234a637a8d078c2625325e8c1af124a1a544a88885128225141d683dd07be028419a86af139e1b145778bd10f160d225e8c45f0d3a1abc3cb8a39088e2e6c36e8caf05a6144c68349cf866a350a419c1af124a0cd432b869d0d2a254435787a911a607cc41985210a62252437b85990d5a164c24385d10bda38442ab894d0c263552419c6570d2a2544357883309f613c44a48bd1128d20ce32b89cf0952251c34a89510d5e20cc4a48bd18dee1ab436285eb0bda21545e2894c90671a544a886af035e249419a87a911a607cc32b840d165e03440a98049106617442f6894d0c2634a2419c1af124a1a544a886ad0dea253430985df0e2e2daa32bcdfd0a12251c254869512a2142c4a4853117a213b40d789250d3a1abc44289450fba1f843f48a3910b6201c57084d317361b6c3608e0f1a32106c1de86570bee124c4194e118bd617b44a5863d12992f46284850b17a1383e4a4869512a213b42848bd10a6215fa6fec69512a2142428589471bfa) (ReplayFast.packedGroup 6 0x188469c4f039dfa3bdc775893b1df223bc35f8183126211042258553125a0e7c458850b029a2f040a94f018a161ab277fc621081a34e25d5c44117553bf677581f3116207ec49a84fd0a422e1277bc6f51275311e2a3854d188d060e0c1890b01a23bdc7754efb93c62da277cc32b07f53bde29086af0c422fcc3644eeb9dd624f277ac62114152e3e3108b8e94171ad45054ef192760c947784183864a060c779c93b1de31bd41fd4eef85120ada776c16506fd3bae34a893a978301041fd83f505b602c45e04ee982a6053402081b70f953b9e39a8743021d3b962cd88ef1216175c6a6449f963a127c1534ee380f20af23afc53f095213c45b141e18ebe0782770cadb162d3b7e2f182609db31ab42f389c50bda24244ca85d11db203dc6c0893d02323b761cf88ca9b03166c19a86a1045e0d6c3cc879d10221c6c3b08d810b5931662eb8c589db71e8440c4d6d8d3a35b262cc59b0d4208bc4f28c590b793b6627484251daf179c3564c27844a309a674c6310c5233a26f2cde510dd3b561bf81bb08293b1e14786290c92181a6fcc0eb1bf22cca746c53301d612a42778b869b6f142c75d451f82ca147a6c9c0650291357623b8db6994b1a746524ccd89de364a65cccb919992fee2f08bfa9a5f13ec69740d587fe3572063c0d5018d2f8629886af0d8a215451c8d4909de1fa4254869b0ab6134c42d87e10986217c4048be115660b5457081a308fa00ec2c0857f01461c643dd841f08a21c7c3ec863d093530be2ad8c2e998b0ff466243c1995a0f02652ccad194928b634d8a2c999b11ec66649ff998627fa528c5d914a1376e34c8dda9b0317746c04aab8bd22aaa538c5e514e13a2e34f8ec69c3b0ff47464d2f8bbe34ba618c47b186137a634d8e8a9b7b0e4c6de4db388fa37a2606c477181927b601e89ec8c7f1a8431f4cbd89f636ca5f2c47b17c91af635e8cbc98731a6c61c4c1b88f6306a6aec47b1ab9298e27f8a628237003c08d4de789de379a579c5db15e512be35c84ae896310042584b738bb22dca680c9a31a010dee1c4837a94fb39d453e4a4b8022292a5a9c5d316a534de2788e1c925718c449546b38d6634da107c343041d031e1a080c698030c7c600435f8d3a0d7a658c6b9196128461c98a108e7300fc39c4e379cb238da66dc62b19b5307e3778c1e959326a45644425808e10921d1c3dd07ca0e8c0ee87189da70854128487b866a039443d835a9da32d74767c7a10e753b36144837c9d9714642b74ec98b3612a420d84f1081a16f4703ce07098d3b1e278841b0952166c2ea840d0b5a203c40b87e90f8e281426b8435098e3b1607b804901a2053a761c0eb0a662e1a760c327101d3afe2f686ac9d7b0a3c1c14ebb8bda1bcc3564eb9881e16b26bcc6131be90aa62cd85d50b550a9e03b8009006a00b415382a305520dfc05d847302fe05a21c2c385036235e2280c4ed0a0213d44648b3d13693ade20684c69d6b0f0c1b24c0184363002759ce7104de08644134d5d8ab615646ae4eb18c261b0240fc81f10d230fa757c69513893ab653c8243062e3ab4016826e9b23185c6c88e9e9c8b20447224423808e108a756c08f00ce29e2755cbbd023e024a754c243079a0d92753c3970aa21b42752c69512113a8e35d81289d4321345774e9f8c2e390274ec6eb072e29ca5c6c39517193a6e1f983f5062e221274cc5d90c7a2c02531c1cf0a66298c74bc0df16653a5612085c6985317546144a4b8026292a749c7e909a5047608e84ea9d23124c0ee85849d1f124c2c14b5b8baa166c5ad4e8d8816103c4f04e8b8ab62acc34484d29d130da40db83649d0f06ec2754e1b9c06091c70d4dfd8baa166c6fe4e858d5e1b6a741c9e316652dde5bb8b2e9d0319d433d8465016e129273fc6530c0619f2719ce330cf539f64f985b89cf712a429f80df16c934be20684911a5e2cba73cc617169e390242bc5010922215a69cc6c910b61f844098d389cef23441c9890a975f278c4fb8bae9ceb010c022836890af073c29c858510ae1b2a739c6131a963912738c26f005a09d2030c31f00c239be10d82769cdb1a544df4e578d2a24f2727ce5716c5048627e8e4e819b03340904de1848e171c1b28369036e3782735c3c307120d9c1b282431cba0ca404981b10445180634c863d0c26174c5d48661074220dc1b289f1044a38b22e0c59b0d3227c43578a4d0e32183c32186010ece170410482369cd31a641d786450db9366e0ea85331b352ea635786131751399e1db8c409ccb18e42e44e6392ba0bfc48c4d9389521a7c2ad8d930c7a08945164dd1940a216c6e84e618c26368c72248478c26211a72fc53f1c6939761c4888507e1364e31e869b1c5a364c40f80f710d20d9c1d08af69cb7396c37a86eb1391396e4b186e712cd396637986f712c5395e3488e5597020d3a729c95d0dea26ca175c3f105d62212728c3b7187d393e29880e51c9b2e045004e4b8fd22b82724c7951401391e1e183f29c8b184c7204e438d3a335c39888458abe1b7a25dc6c110b6204c2d784bb108939062cd85d30b55366e6cd85809c7f2aa41294bb997720d3a71ec8550d8938ee34a88ca9c6b184c3578e349c731a646044e3792be1bd44dd4e358d8238c634c8e3082372ef408d80929c67180c3294e318c7a2154717c9f11c59364e2ad863d1c5a)) (q (ReplayFast.packedGroup 6 0xcca5c8c28b00220ad41c682bd10a208647928c7906673c54417422d9e4a0e3455b828b056a08b478f89cb13920ccc5d182b7121208445c88eb5127a17843048f4903e62dfc1f883fb137e0e842b68c51138a3b6c62a4c518b9e10644ca840d167213ec2488c509e93232c617c39f13292e461c6828b17220df455b822d1e3e0ad41998ba30c1206f41d0890912ce27241828995167220643da83e297230e34145838306fa06cc0058ab7045a3c7c15a833317460adc10889cb0c122e445fa8181002e180c484896713920c1461989c51e92173c49e83d3185e023c072899500d2108c4658b390a12203c0a5879701ee35b27a4c5cf132a108c1cf8b19119530ce2f08c3318a92e461c6828b07060df40d982b506660adc1088ba300162adc1168f1f13961824009819301a203cc5c8850b15d230bc58c89b70ade164c35289950b8e3cd674589c4985f30bc4e44b9186fa0e844848967139218245748b91136e2c64617c93d13ca1e444f38b3913292e464df89c9060a17844c189ab114e12a434d8f3509de156c6178a291722173a7a1c50b0b210cce1c68ab705160ad41168f1f0c120abc1998909156205841c1476d88da063a199c2ed13920e34199457d8d1e1a041ab43338bc20a2c7a68f430eda1dbc3cb881118aa16ac4e28681042e08941258447127908b61c6828b056a0af42be89c9066627147a4822d1e9b0e844174f4b93e228e45a88c8b08321d42116c01105160e3415a82bd05da21444b3822d0f5a0f72116c38d056a0a2c15f82bd05da004455b8219121221444b38f4b127a1a6431e89cb1306229c4f88a391c5a30b4370822d0d6e155c1be88490c0e29fc04a80b9002e113c5f28c1b136e26fc282854d0b213d2e1d68f449e930b743284a03943a2792199c38d056a0a2c15f821900220af44288a0301720ccc16d882e9e831e5c51c8d6d174f2e9c36f4a038afa0e3415a828b057e0864484801100162adc4ca839f1196105c15e8211140611cc00b882f0706181c53f81b30c723c540c98b1906d215bc4db813f095213c42c88f411459280e1c68a03105d387616e864e940715f41c682b505160afc10c890900222adc4ca839f11960af442889cb04220b6c199808d1e2a023458c856f0846173c2e5864f17561a94501457d8516004415a838d057a214450b857d1a171a544b24cb1916a2da61cf8956942f1a544e34723918e1c061cf89908afb0e341458011056a0af442882bf04320df416d833301720e0c0d98a7f0742002c55b8211002615f40c986d10d2a034407989070bc20f4c37f87010ca2181c00b841708e51c062f989931a16172c20686390846046428384e70aae1b8443788670f2a204450b457d871a0a2c00882b5057a214415f821906fa0b6c1998095070605541768ab7040e14842a78551002e181c31c85f507421a544bf88a3120e26f42f08cb10eda1e2c3d687dd106e09841f18d991b3a199c2be8b6901da036402d87010e4532c62f08a3919621b8464089dd0fc2204c70e87b30ec636744c94f4781ca232270ec8a3134e0f8c2bb8b6901b22f344c98e1d098532063d8883b19020f8a7a2cb0914a62f4a7a1c25b044a085a646cc8d18ad3d062ad89be9e7f27644fb89e50d82034479ec52103253cee2f08ce30f5e20444fb8b0a93f71abc4fd83dc856b0e3415a882e956300445d1831f15613ce615e86090b553cde4e38613139539163578c2d1c8a219a79ac9bf1392271457b8a3b18a9149618285249e67279449b4f319382383c49c4f2f920a2ea44814f2d94721abc6164f2585160e341be838303660ad40088ab7062a3c9410f4f2b93923ca63578ab29e4f24d4786895e856b0a2c0088ab7071a01fc03c801715060e0c0d9884907a637dc17482b50c0d3c961458011071a08644aa83831bee06cc0494f23936e26cc73089b09e43257c4b189571d32258278fc6330c56005a10fc2bd0c62087a78ec9091e37241473089029e2b0b6c78a4f179e2e3c662eb85e113813c5e48285d312053b6e19a8edb162d3c5642883d29e2717842f189909e23184c2d8427d92c622d44ab896711e6178c3098b4104f90dee4df8d79137509261088215049225541bd4f0f8a12108a786c53507b93c2e1db8970959b27644fb8acd0695039e0738864956f0e340b28ab69de303942624ee58eca08ea538c3c50701060e2068a7080d724ec498806b03ee220c7788a83124a1aec44282e905ca0b841f681fb03e622c40f387cb03063bcc49b8ee50c121a5449e86c310c23c263ca8c8e9dcb1aec36886790cea24f42f684a51dca01fc15e4f078a621b22232c67b08ca19d2779c5e70b8d3bc603588831262079c3e5893b0dea0fca035cef100d60cbc7794f0386a23bf64ee885b152d3bde2988ef49dd305940c744718a62132a035c883126201ac4928a831dfa0dfa035cef31262220c35d8f031216060c17687cb1dee0fd40d9818f00d600bc04184711dd224f4782c62114e93c0e0c1818d1e0606cc77b83f49e07220c49887cb1de53bf654181610f960fc2774c6ef1d4d34e631386d0988f1b7c16a86da8273014c09c41839dee3bf477581830a4224ec7818d391dd222c46238e2912693ba678086ad126a14246bdcbe1126534e677c88ef0d7e220c49885d1125a10341cf88b107f60fd43e583251dd20f1c48584ed1af6) (ReplayFast.packedGroup 6 0x1cba585c531151a0aa2558c9a5088623f45588cdb19d20c844d485ed17661bcc4ce848109062f844cc86a709c52afe5f08998956f1a544d64971866a0eb44b84ab19562111421e863695631a544d44a338efe0a72509c2f7053927e657d89f915dd27ee24084850b8925f62f385c4928f2b4c62a40178aa2152400b400b8d2a002a42cc5df09222afa3fdc63d0ff6246c17f87588ff718f442c87590ff6246242cc3d705fe398c3fdce9912251d6630b8e9f0ba63112246c3891b1e2a0c74d400b935a02f4491800b138a004474f859b0c2e174c407881313e228e441d835512ce39ac49e823514660e244d680bd12460044176830116fe26fc24687591cb912364c189ab114e0e84561848d1b550d5674f88131076174c30b82ff1465002e34a86550016259c5d0892305fe09044e8893d0fa20da41d0835518d2232a1aac2410bd6172c08c842285d73a247548092857f141421142138bd62a42005c2410bd6171c5e380110016004c1c4869504260f1c54183c5176e07dc3278b7f15522eac03280a706a90a5659c85df102620ec248865e84270e2412085eb0b8e0df410982951c3a09ba15ac3dd13f22a5a05ec27d004b0e34008828b056a009405e885905d63d3415f476d834604d2326c6610c7a270a1aac0f303250bae18a863105790afe1c682b5051602f442c8ab1004a113c220822d0c9a0bac1c682bf0c120af4176835512c22ea44b143558c26268c44f897b13f6183c29487cf07ba1ebc4ec834906a203b443242bf8d7e3c7415f8f3b0ff50bae1e182ea857f25847228962817b0094220822d071a004414582b5017a21445d182bd17ea1824318864d05d60e8454181f70326034415f8a1312710afe15f8f1713ca1e2c3c8879713ce2f4c4be42eb85160e3415a801110a20adc10882ea857f240c47789050d5e1a642cd8e41066a203c40c8813064e1e5442d86c10972279205ec025045a0e34008828b056a02f41aa894714fe2adc10c8ab1057e05843b64ab780220d541c682b5045a009405e894714fe0bb41d088f311de2c2c18a81610312034455b4b0b871a251c17683a11e5d2ade1ee8a3d94be27924a3c28b17460af43188f1a86ab02f4012822d0d7e0e34008828b056a0e040b08ab111e623bc1d68355057a18c478e435585da0c5479740bd871a0d5405e882e86ab0954012822d071a0a2c15a82bd0c1218c478b8722817b0bb41d080bd1e4a0d52328c613186502f611682550caa3c5c3098722804b0e340088ab705160ad400b882f0706058401282bd0c0e0c5416d80bd0ca10d564e08f4512710cce5298b08817b0094145838d070605841248332804b0e3415a828b07060584558882f074208b41aa8947004a23cc05e8e45120500964a385e1128e0d541c6882f074208b4012827d1c8a2582012c947002218241c682b5051620bc1d0822d10a202f41e180251505284e7228936804b07dc04a80251c8225f62d8840d131d009640c8795101e3cb449b8f330d5e00924a3c355156e005c3148609071a0ad4145838302c22ac441783a112c6241405e83c31e2e270449c859b1db616aa1aacab7002e18a41aa838d056a0a2c1c1816115622414116860904fa1fee4e0872f9b4631521aacab7002e18a41c682b505160e0c0b08ab1045a0d5413e8f1a86ab08b4304838d1e290abe2f084131e2109f6116824906aa3c9413e86090e46178415789388e472eec6fa86a58afa13041a8457d8f2227744f3885b161509f615a828b071a0afc108827c86ab2e84124822d11de3c945d0884d055f0cd44a34249871a0a2c42c801106aa0c541258217055e2e84116827d049115b63578a3d19c509264268248896f1afc34b435585160e345d0822d156e0ad410f84b70846092c58c8354896f0a2c15a838d057a2adc1258ba1043e2ba42e7435597420e34145824b057a1824124897d0e4509264828dfb11f104161258364817b0e3405e83c3105d02f6145838d00222e844288249017a15b2081c85b142502f62be80bd05160ad41c68011045a214412486af0ae22ec415e86090d4a081c49d89e5066a25fc45189a70f161e4c3c889dd0bc21a7451c871b13ce216c67a8c871e221b0425b84130a4214a40c78ca30faa05543fd87110e5e04140818ca50aca0c1c5cd83551be51a96145838d002221445bf82488afb09241c68011156e0a2c4288ba1056a087c2be40bd85160ad41c68011156e08b45d08851043e09243578bb1105e2a0c04a856d017a15f65bf89c68adb2dfc48340bd87420e340128b7f1275009619a85e101a2064c29082bd0c121b0479f885b0f3220e4433881319de3c4479c83fd004a1a042be8359017a1b7c0d289ec84932ec4008828b071a0ad44288ab7045a1afc5d0821f057a09241fd86fb07e215b435285c698a3279449d4bb1871a004444283c5105d2e46072853109fa37fc3604a21944204d24bec609071a3ad45c88b1906ca108c1e6897d0b9d2e4678a8cb084fb0e34008828b056a08b415e88511e4a2e4414582bd18a2184c17682190d7e2ec470e85cf08462c6413e8f159e9a3cea63bc85b0d1e204c2d5427d92ae103413e4bb18bc2184c5f48607074218e433086af107231dc4088bb098a30bb44b18c510c7238745f483a118f30f7452c8c1298a3173c211899116320e7c463433385160ad41c682bd0022)))) (q (q (q (ReplayFast.packedGroup 6 0x34c336890313721f944e08b83133338ac4e247e58d3219b44dc80e50d0619fc34a89c50a62184c3f28b6e8cdb0074069869b1332267433689ad1c0617ac12381af1c463aec02386951bc227244c8836905d613fc27081f913522e142908590935b034c341868511f21bf627f895b0b1d19b64ce8695134217ac12386ad06d203dc33689c913761bf4072853109fa3ad472689408cdb091c2f58b9d0d0a19b413a804901ca0d343c9874d026e13f427f898c9343034c34a86830cfe240448480e509fa2de24cec01d0d36034c4cc899d0d2a26847018b9d0bd6091c0d78e231cea0d941b48de105d2138417589d51352164429089ad0d0a039454f868309fe3bc24d6c931132926a605980b904e9268632a86830d0223e448484ff0bbe21342c7840d16e1267600e8655024a1a6c06989990d2a26745ce85eb048e06bc3568e7515220d945a18e89176e3ab41f483ed177a09d4738864f014e03cc5d58192933b195406986830cfe240448480e50a622dbc42687e4933323fc4c4c4231c0525b62f588f892631a143c7c78f0691034e07280d30caa20dc34086851e260e7c1a6879113ce1a542d586131329034e069893116d1256e50e8c1092631a64498839f131d24c641b86950e0220dc34d86f50bce1ab449885050d061a14072839f069a26544c68793140a2dba498c39f1315245e34086170ee717842d546c78156064a069c39f01a61a141a489dd0f62216c5778ddf0c3e2f644c3888d12d214a468840d381a61a6c3b989cb137e26dc3a2872f1392039436389948ee71a5441b46c78d0a0d343b986c691fb18245e38940917f13fc4c948919ac6338a41bc39f13251d164e589bf0a0a26da397c6f31db11bfe76c89c88dd339b44de40d389fa034a36bc6d10d2a1bfa069c1db01a61b5a373c44b15c63b5236bc68518260f92229c67f0d0a351a069c0d303b61a141a4879313ba20243d88ce70dae0bc62c084530b05034e181830505e2076c34d869d0d0a0d243c989dd0e9a20243d88ccb1986339c1d886d718ae1c7c2c187410fb2126c708805901a63412328ce1b0d59163e2068b228a4b270c2f689c0803b00744d444e58ab6367a242c2a914de197a00ec01d156d120e0758a008903125c667447583e6236200ec9a908ea26743738999131200742c7861316a627cc15444758d5e00742c789890c262c2a00ec01d0902121423a89a088ff040443f44758bd6171200ec01d11f9111620d84d2803b00744d4419180f6064221ec22f1811039e0f983f081c3039c1a8401d8b1e00740708931087a26b4375897d12b510f6222899d01c224c42c7896d112211d423f89a113f617443098989092210f4292895a887b11fc4d080e113f626242c78613003a1aac2e88445133a24c419a843d0d3a120c272872f06b6012402c8799117e27640f9815301a22792272c47f13421204242891689071abc2c784910902120c07b84e51332156c27a85311b9911fe07089310b1e1abc23f8a3117a511fe374883708fe256c21e858f01c224c46928941071218f41d0895b0ca211144ce843d0b1e07cc1f882ed1b3a2622374c58f0c7a1abc0708931045e1a84222899d066a1204241879714720d6c6a480f713321394284865088ff03847078930888b03844988335003a163c37489ad01ff1abc6a340e181c2111432840e1933227442ad869b08fe22fc27b80e1003a163c4b6889101ca14c4291852f135a1bac4ad83050e8a03dc07f8367074236643d687b114721d243708cd11b65274623f88bf003a163c4b6889108ea267437486f7135a31ac4ad45419c1a1eba070c47f117e00744b6889108ea15044e8899d0dd21bdc4d6895b0d5e1b040708b8493a311fc45f855b09ee15042c78695135a1abc6e68491131115062c78613156d11fe55b86bf087a00742c7865508fe120c2a0895b0dfa0c140fa8f430a422f6443087b50eea338c1d0836511bf08946f94541803a1bdc5f0899c888b120424184438a122fba21ec43d0886111446f8695135a163c4b6889108ea1784309857d0a8231dc1a449a5881a184c26187e58fca1b0248bc2250b9d1cbe1ad8a5304b9093e10a824e803b0074328848109061424271401d8b1e266400e899d0ab613bc2548989092210346ca8531156d007600e895b0e5e194648b88be803b007455b461d8c3a284a00ec58f060a19442c789a5060a25b444884750bc22adc3578d790c262fec6a38b61003a007c432809f18ad00762c7830512da22441ee87af0f6227643b8834906a2287c6f983390676296400e87050c823b924d2c58f12fb0c144e84917873e2622397c50b12f91b9e24084831add163e4d48ab713522694242847f0e5e163c4ad86f50ce6179c4d0859b0cf20c9448b85d10cef1abc6a6458f93521cbc4d2847f090a163c2f686770ce60bb419086e70de6245c4d6899d0c420ad435789f90742291c49888bf06ce046455f458f93522adc35f88fd0d5e30cc4c4858f1a8226722c7c9a908fe2624241839f117e142c2cb858f03ea2f5a619c989135226943798b0f13392f6e07b84d8978f153c1c886d09767016c393871897630ec42b24ba98aca1b6a5bfc21b005e0b0259cc33d1e152ac61e183f48e5f1cbc4d4497d84022f6a397c445087a1cbc34a86368e5f2ac44d284810886121466d8ce90e5e25f44d0472f8c12) (ReplayFast.packedGroup 6 0xf74060833901da334a654cbe11369320619b8de5189531d62f180749493044456040759a9a18843478bc4802f13b408c8509137a259448389930dce005c03a80ef01e2372c41346e78dce23a40ea80eb0a66319c4a0875513960e3c49082f715391d5607586af0f521a445b146e78dce272c1cc83911242297c4a046e7914625fc4d385310d5e1b14430885f0f6a202468784539d2202fa00bc509120e005c2848993137a2c3c4e540bf8d5e14c436288610f2a215451c834906a2030419c80ed0e0a1c243988c570abe2e6a00bc50912ca264c4de84ed002e01d66fc88e8802f264c20689070bc626f445189a7023205b400b821d053201d44a086bb066e0e9c57a878b0f261e444ee87a31472281438d89e70f620e9456e83730dba1b7c68e8c25195202fc2d640759326241c2f189bd114a04644fd86cf18661b9c7638be9051e13ac4e385f30742181c20c83050922114c31c842f10d61f1464040179326228c4d38075002e250435d8337074e2bd452f878b12421e8c3aa83731492209a00bc8a51c8a07c400b8ac1104d005e12582171b8a35641bc801680eb229403a8e4512820cdc1d38af514be1e2c4ee89210f461ec403d8add07ba09e417682b680eb07c403a4a5f95ea297c63a4e45955a2b1c049407580be01d470ec193006e15442024aad849a2ab200bc017031933de0f88a068eab10342f18ad70532081c0b6827d12820cdc57a878b0f261e444ee87a3147228144f387b106e60e9456e86df184a16b468780bf87be145405f85ff03ba1d523abccf70ead386e34d898a9c2301240a44d9b81d6366a706c923072623aa6ffc0f100be07c40a54de1848e0d8a6e6c739086d36f61c4894095c7091c5714b5f8c362d7a6d5c0eb11d1368e1238ae304e9367e082882688d311a42a94d9983fa07ac0494d6f9a8226426b1c119154d354661988e89a4b14243564d11829a054c08b806501250ea61d482f507b9114e18285e50e361d8c12d8c2708a534160f8814919f303c4677c0ef104d336e19689d29573300418f8ab9104d329605c867495ab092c2e5468180be1a02498c4ef09f6262a342c0f100be054a340c1f102a519fe6a886c288a70c146ce40d388a6034c34e893a81a7034c65286850d2a24c46db869d0d0224f4496867f12711a16342869d11de0d243c889e715aa24b2498c69d126a1a54498893c999f1a7434d8932994b1a74458445381a6114c65288c90d321a6c4e18ce9136932c6031802b029e291c019826c994b3294667850b19b632c2674c2471631333e65280d30d02333c28286951d76232c46388bb0cff184c33f4ca5996232942848cdb823213a458c8247084933462f58424994b034c4618695194932c64c48c9095ab1a0456a4b57874e2502229c453120e1a141a4879113ce1a045ab4c77844a10647324b5793262b562f18c3688a72b5434a8c770a16114c356850b0d362d5c6658c9096af179c66885c39632170c59e445395aa1a5437986811962114c48288f9109a19fe20685df16ae19fa229cad50d2a1bcc65886810d0a3c4c22983490f22279c2d6840d132132c6658890899a326cc22989b698ef034c63b88cb0d3623042828453118e1bcc76b4ccf8d362302665c119084a13a256ac69515aa1a0c48088f9121214c427d840d198734845ec4ad58d021a14658893115aa2632658c6810d0a265456ac40d0bc62b52652c9311195324634c869b136131de34c88c4926314c44984bf997f2209a638c4230b9d31a63158ac8988b0e5c5394c338a9215445644c138c662b2255fcabf008a3ad25fdc9b50d3e270a5f7c9e90b5d2f5e1c8837e8937126c2bf4bc58afa0d225e0c49d15912efe2a58bbd8a8a2b225dbc043008e13a25cecc2f121119fe33f874e95572aac5414b9985522a045b84b79844a0e841b14b7189fe163a5b7cb6f11f217544814b6f8bc6175c4c7401d9bbe293200bc01d002d123600e848c85d7007417540bd803a02f2012c01d004909f600e827c849300741244b69803a2f025acc01d176d087e00e821e845b00741164afd803a39720d4c01d03512b8e00e8bc495b3007474d4acb803a3a7255fc01d1cd5046e00e811a956f00747554a73803a29ca555c01d1b792a9600e8aaa910b00744424a83803a31c253fc01d15f90cb600e832c94fb007467c4a6f803a3242006c01d0019005600e80149173007445c4a59803a2d62428c01d10a123de00e88f694a700745de4a47803a29fa518c01d177d284e00e8aa4862b007418a4a07803a29f24fdc01d17311f2e00e87ca93f3007456c41ed803a07b2424c01d109127ce00e8a828127007404949d5803a27524f5c9eb0691274657184e6935b24f435189b69343300441347e581ca2cda336c5570dc1034e06989930d061a1437e40d38d3a034c72b869d01a619b434d893301ca141449a84ed0fc926764f385a881a719b4276869b0d32034c4d885051372039475787e58d0619fc5bc40d38cda034c34d87e50a0a0afc70188fe8fcb19b470d89a08cdb0074069869b0d3a1a6433f86850cda220c49b893311de1f9434a893d0f52304446889dd10b62f6457785210c2624e43798a0f13aa16642c984a115951f9634e866d01ca1a0c33f893509fa1a545bc893c8cdb034c34c866d12061f9475d89c10d2a2714309868515de281c60847e58d32)) (q (ReplayFast.packedGroup 6 0x46421284ed06ce0e844748b671a11361e36e8e690c86306a68ec6870da616ea684c53303aa29543448d9a967f143408c8b3f01de03c41b4823f104d2cfe2868425167d310e4a587f700c61aec1d38149037a295259fc1191cea0d9c1b483d905ca05240328e8701251b9e2cd840d1b0e16b2128c01709da09444b2895912a62224479895f12c214244ae89570ab612a420d85dd09a62f8c3f54251802e09444de89b9120214244d7898d0952106c2ee8c43137e1abc3738941066e2cfa373c4ed12021d5447186e71a12246a3aac53f0ea934262768025071a0f6451680f7022204fc5d6883d0fd601ec4fb8d090325310e34a89bc967f166c53bcd8315e921d62068d9684a3005c1288874945b0da462183668dcf0bdc3738c0307420d9c1b280f7044a2eb453b825a90eb21d42848e6510ea1424276882f16022cfc5168c9f97c2265259fc94117c22922580cbe1138928b62768509105e1774580847d17c2392c4c188a71bca248c68e8a2c905f224c4cb896f131626dc4d886af0a6220bc5ec487589da269c4bf88a31386272c357853117b2264c417c85510be28e44048e6908a51b9e3d687b10fd21dc45d68b3f04b5094664f801704a213b4373850919ee21d4470882f03aa03ac633894090eb156c2548d9b11ca177420d8f0b10ea1faa417c8e103aa14cc0758efb0f5e0f7c79783a1071e3b4a373c4ed11d2075429980eb18ce250477d87af07ca0f7c17b83a1124213b4286899302321b9c4178f249df7276477d425184a23d122fdc55b1e760ebc1d882f709521ebc3f583e515c207740608c570e261d0443285fb1bae30d45c34f3b85ee0f743d687af1472276456d83489da70df41b283cd85be3b4a128c01709da14244c986e704a225041d386bb09da14244c989c30bba1094451897f134e04641e68c7996ce1b7a1e6cbe310cd094628489c3114a228c4bf89a702322b1c128892105ee3cec1d083cd180631e404987ad0f5e191404a8a3913b20d241a8833906762b6c0768f4d8e0a157c39842518232009455d825106d13d2634a89c29e8b1a542864a2d8952156c73a84ed004a2aec4248251012a0d941b48a2d074203dc09f864515c22e5c3f587e9145214844f1880310d215fc2c084c3156611440e48da89e87311c2c0857f195e028c0ef4f3f87ba0f7c18181e0996f1aec19b8c65196e0e940f083a701420f7279dc8dd1e49085610a8f249e73239420d88da9e5f238448c81d51e3d23761c8821491af0f341b182df06f90bc61f182f10b060c0c629421586da08541be487591ae21d446e8be311b53cb62a4818c9e4b0db41be82df04a129162ad81d514893c7e17b83e49ccb39944844f1b8dba1b84357855b136d3a3e29980eb17911b1e1b483d91cea0bac09f86c69a1b343414141d383a63a3a78ac30318ad35260e081d10e3117ee51c86b71a922acc2fd83b1018a0c9a6bbc3b11aed3c2e2ad8db0985711e46154ef18c661b5a6f4ca390fd20ffc6f4896e9dcb00ec01f8bad112503860708348987710542754be3881a20444f18be280fb01f40c94be38b5a2f8c612859d0b3e30ea5f1c40d1022278c5f14edb8392160276cc55b09522f84475899503aa14cc2068a430b0120562ad8c4114562b8210fc8150b61005e10f80169b8b091c2f485ca98bb1f844038b44843f091c58c821f137a087c4da84a90ab6091c2768a2d151318e4638421f9e1e380a00bc0171b8a087c54484ed18ba26bc4c688e3095203ac6f7475f8d5e1d7a6f7c40d1bdd31762768c5d1cd63b6272ec1d51cb93b662768ed78d2a37964db8bc511d533de4c58bc511b5317647f88cd178b156c72b421f89da087c5e28a8992ba257c5f08a88978b16cc6f289731202263434a89bf0d5e317432a8cf712360e340948337074e178c2068bc51dab1acc4a6860f0c3e27bc36e4de59bca39ac732cbe111fd37967528d1d02521a545244d1d87220e344db8e4b1245087e10f89af1202257c34a89bf18ba1954357898d112e25cc2d984ed1cea178c2068df50d66183c30f894d1b0a27bc36e83a1075e0d9c1b28be5022a093404a809293df1f3468789ef1a39361662387cd0db5253643788670f2a20444a64cf798ea240262ec98d13763c4c6c2421f9e1e13b410f895d12ae156c254869512ce1abc2988cf70bce374c62e8e849ba712a4433886d13c61f246e94cf792ae26944b1421f843e23fc34a8be11211087e10f8129066e0e9c34a8a491cca37947944a49990226da2a9c79515e90f660a18cf6843f13b47358e9d1d561a542ad8e7509da265449180bd054e2924418821f0f5a1fa457080f7155a33dc0a48ab500be024a10fc0bd054e2924418807b0952156c73a84ed043e0e841b3836501ee050c1128ae103261fcc3f587e90a421dd44f188030b02130c2bf83d9085a096a10fc0bd054e0f7467183df05da27240de821e854f03bc0788830843f02f4524883100f6064c0c4816102ca154c5ea821f08c60b044eb82a710913aae34a8e4b8ab6260c45389ab1c961eb43d787e914722764570834901ee2d1c56d4e4b85ee156c1ee83e5074207741b380c101ee392a74ec695136d3a6e07780f10ffd39ae5f08e65961e262a731ce5711d139763578a449caf12a46cd4dc5802e14326acc8a5017a212441381f100f2058c0c440c185ee1e2c3d6834906a2) (ReplayFast.packedGroup 6 0x3064de80c112c904163da87950859030648388a312fe269c06089cb0a622f64430885f0f6a2024687899309f6114a060c9070182270c45189a70bf623a410a80d101e203bc413810507421b1c490824912821aec19b8c671402154c0e481dd0f16277443787a30f621b741b88d0f19ca17f2363ca9b180517ee6fc8992842b005c2fd89410d760e9c6408553136a21bc08c82148bf7241c06089c3002e1b1c1c889b50ab617ec6ac89211e760e846b98d9e8bf726d4277855b0722229400d85fb0f5a1fa457080f71bfe39122fdc9b509de228c4bf89a706a604943af83a11132248478f85fb03ba276462b8865069122661c888a517d230cc4fd475f914a300c6718921138e27ec7638c328d8f0e445638119199613a45568047012607c40a580a713a20622060c0c1137910b607083d99a1e35241ef8f1507c90306060896484a32294424413f94722e945cd40c1818210b40688941027e26d46258e4910dd04fe060842d128204641d386bb120e228c4d380d10b66005c5008553066e297c6338251027e1e2c43781c903ba03c407787a30dba39a4045882715ba190c3bd82070505030621685b3002e332c4da84ef0ab6241c451897f134e395c47480f101de0f6441380f7004a2b8449087f30fd21ed4060442d802e10b42bb86819952272a216c017085a25046408577136910b600b85770d0226d42ad842c8d03005c2bb89a712fe228c48388a511d226d41c88ac70ab613bc36380f715c21fcc3f487b50182248442486811ab1030678f81dd01811b1e0a7814d11ae02bc04945778232053c0a680af140d122e0038848885b13bc72b43d9914625fc4d380d101e203bc413802512420d444ee87b11806343c1d083d911ba272a128c4ef136a0e9c12843d98d5e14c436288610f6a3c7c0ee80be84a3154c43786bb042b2e9436f415f8aee0f7a09fc90711d2075407585330eaa319c77d89cb12821ebc78f83df12420e841c78214819f08641368311063e024a00bc251167e033c00b89b912be057c5458509135e263409f80d11e4a0f64471413f967e033c12880171372257c0af8509135e263409f88e301d60f663af8e6c82f712a42068e0716a5057e28489af131a106c44c889712e613b407b8115028a2eb43f78a290ec21d8c434815f02f60bb419689bb0bb218f42dc86670d0e168424a848b1cd22f94645417b8d8e09d20afc5ed16a626ea09fc0cf11320944725813f06d2090c0af413f84a22a2c067883d00c60f62067cb3f0a12094400b84ed019e04fc545842d12c225744ab855b1082106c0bd88d4885b1424276842d136212a42ad8d9b11ca03c422bc0ef0fed10b628484ed085a115c420c55b01a203c4077866b0836362c34a8531054d10b6068850909da224c4b7898b1d36238476b83e18a6607543578e5d17b22d8c42a885b10be1a344f88a390fc2202473484cb0b0a30c421684271a29033e59f850904a2005c27680cf01ee010c08a814507c225844ae89571e42156c20d85ed065a2b8413a87ef044a1d8461443e1819e2cfc2848251002e13b41f08bc50a1213b422b884090c717b42ad84a919ee366c74c88e69083051408a811100861424276898b11c207542998863155e1f443ff8c4304ee0bb419689b30bb2124431e88411689218e28488e103aa17b443143e1967e142400b83e10fdb26c434a8b0087c3033c59f825107c23172363c22516b50f862ad80f709da2b843f7876107c20d941128be116b626021f0c115008613b407b855b15c228a44348c4b12823aa404980950fe61ed4254814507420d845598af70dc21adc35c86450d5209d4176832d1e5626441c8841b0d8e0f8429081c90fda12246804c5d828a045408880430a121aa455787d118ba1ffa621c21b188531765098061188724644c5859b0baa10342d6881310b62a5c74e4aaf80860d8413a82db065a024c18f87fa819f2cfc284801709da033c4b0895d12ae106c78587ef0ec208361b48225185105ee0758d8c819f2cfc2848251002e13b4106836707422abc06789b118862392067caaf0a1213b422b8509155e0d9c1d088e103aa033c0a48a07012a05ea067c36706d2090c0078065012606cc06748638a1213b44c588e113661d762998c5d166905ee28484ed02f6115e5f08ed682f713b4449896f1316238468480eb0a6605ec26584c508121a44344834f10c6361a0bdc7dd0fce1f8451c87950eba201c1a7817b0b0a1a2c22b8d86955f0da4121800f1c96057e049815f019d083659f8509002e13b41068aaf178b26c45e288e49e9f1ffc5e287f4955f08345578b3e9887156c6844aaf89da2abc34a8ed8955f14244c588e10bff17542068b350b36313a106c251167e2a2c284801709da2abc09486bb074e3d3c44d8977133e26c43fb8337095220542ad8c4b0036310c43788670a5e148c3d3873706e60dc42ff820d018627827a7cb3f04a22abc0948a8b0a1213b41ec80630ffe19ac625841b10da1f2478543d987b205227a2ce9900311fee3fd89b2955f392c5578367079e39d40494b3f967e26f2792c0f11e49079672581e49e5f1c143b2823696f328e45bc4f2581de20f259fcb3f12c92de63f489f109a61a2434686df16f216f2743c06301e2392c0a481e583ca024a725c06503e205226cbc3a1164931e63448c78967f005c1288b3f0a1a))) (q (q (ReplayFast.packedGroup 6 0x111c7858c770dc100561c880ef02c635cc1c1828f0512114c0c4818d00fe152400a4a2b88f211f44cb8f0b14561b822fec5fd112528a60b18ebd0029281e00b800b0d2a24f429886af125e24a444086c510c21ed46ab86af0a621b1443087b51a1e02fa4cec6af1619218e6ab80be908312b45c34017802e2592416c4191b4d1e261178c06811702940458d5d0f120c3240ac1d50ff703ac51e83de8f3f1aec4a040cf8aea15cc1f1830304ae373200bc907002e157400583ad019e26d4277855b114625fc4d384231326178c5f1879910ce111c5ef86e0819f26d4277855b075a270c6be80ce8af714bc3e644bf8af6157200bc907002e122627d899285e3175c5e9859b0f32276440889e5097e16b200bc0170ab903561d6822f0bae2f4c2cd87990f3a1e7c3cb879b13c620443b088090f5a21a462a85ad0b7a16ec17885f70822035200bc3ad0016122400b419181e2064204fc09f0b091726416862488a303bc2e442f18dbe1b8434486b70d72191431e82f1039211423aec22f16b51a0649e89330d5e29121e7c4ed11a223ac47088db075a0f3a336c0eb13c91576005893a8a27117c2898bd087c312a42ad83ad066a2f842fe8983135626541f089c50bc60cb45f185e70f321fac3b788671392111c2ae8ab3060a32f450f822b00ae36a22fec03b09ca2c422e4c113158115ee4e585798d5e14c470944899326002c49d88a312fe269c26685b30bc610345f187af0f321f0c40288671096111c07b8225045611a421a84190b9e13ac31c866c886b10d421782570af60f8a234ce911a321ce421a842f04ae12241f18da90af21b7a229c1ad07a5033e2ad893b0952269c4bf88a313862f4c067879b09ca1eb43ee880310d2041c5598af70dc21adc35c864505e211460ee87131b5230d42bf84510985005e4e180171325101e0b28f2c87c3106c5e98d331e150f3e2ad85311ba63ca2196c5e317c61e644338447065a1b8219fc7e30d0e2672196c639044a172218cc07b1c390a1620985ac830301ec0c98189006e146c234413f881a244a067c79714723b82060c3ad074e249200bc5dd134e25fc451893b081a166c2d6880f10321e5c4f88a390eea2c5c31f8b07067e0d0456d864500a2015c7a6400b8182005c09f800b019e332c4ae89611d16255a005c017018204fc067800b131a033c66589af1d1626e20a7c5ed1531033e73a84071311002e00b813f0182033c2128b3d00ca018c0058e751262053c07b8111022a3d3c04987d11d5206041d08129102a0cb20a7c93100ca0da450383670486053404980d1079e1a540948de50d76379c18c40cf802e033c6658930819f030409f80170016332c73a80cf022204540a78a91050a0cb6470898b136607543ae414f970617b43be832d047e09dc7a78ed9188626c2067c0c1027e005c0058ccb029e0da40688225019e2e0c6f28ed906332384449896f13620f844c540cf9522033c142c55b10c6395c47240cf91c226c44c589b3166618f471787dc8017030400b84530016012403180651262005c0608453027e39d406780f7022204540498ea902520e9c0c08a910ba220544d8898b136610342488c95184610e20c0cea902520e9c35d8243170617b418c826f102a26c44c587ff136e086458586211231033e54580cf140e0532067c0ef0301002e00b80c108a624c400b80c1027e39d422985fd022a03dc14280cf012607c40a980f10d021fec3fb823f0fa22f843be83d1001627023fdc55b01a2210457087d10fe628a41d0879510d22ab2067c2431d5204a41d3877d102a26c43fd80cf06222fc43ff477d8bda1df2340c11513623a6c11f87d1019e2abc2f687fa8bfb0a140a78a8b01e2060674d88410fed04fe4de81810182005c4e586810232114c6cb88e91b8e04fc42a418192ca030400b8a491cea101c0c085fc955b2b6c1a74181802e03045248e75080e091c6388e8906ca0ba404983d100ca07c41c88cdb02a62ba432786d70c0a06041c14407848e046459e8b431bc22a2c65884069493030400b8a49199617f2524c9c308a626d4745899288a715dc07784528efb0cb413a46938082053a2fec9b50ab613bc7314453823215dc59e8a8b01e2101a142c11101de053a060c5fd08a6030400b828514910dee57a878b13ba1e8c3d88cb6856b1abc17b8a970c4229d415a886107620ebc3da83e5012e0782142c901137e257c357889712e6266c4c685e318ea10341bd8df5129a179c30f860f155a26bc21184a909e217142e586b31bde18e411287cf0faa036407686dd0e121df45e88865074e0ebc14287330d252ab608c84e706ce155c1d086de94ef14fc082886117b1297e19b8a76949317f44dc8017131a109459e8e8b135d27ae345868713d5235e4db86af136e26c46df891891331fa45ed8b788bfb17f422988f312ae2c3c4b3482f97c225723afcb5b09ea106c6e146c791ca239c74c88da8bfb114c3638e650d8e005c06085fd08a624c473588a91356260c4538a49136e26546f281290ab612a42f18be30fd63aac26a892301ee08b45568ab5054e024c0f8814c8d8f005c2fe84530232372c2bb836709ce0e842ab80d10d8e265415384fb1a1223aa363c53117362b344334601860a18022fec01708a6332c498882f16022f842fdce8b1329114e34a80c0842b24644898e99123d) (ReplayFast.packedGroup 6 0xde04582c7002e0bf41d68037136e2b6c3cb87e9147225c47858f1b044a106431c85b70b9a2ab201bc08b058e002c00b81d505fa13344758125132a10341d180370323064409440379152114411682a71062018c03d821b03022c7c01b81f101261014188846b16390e8e4d588a7075a2a4449142fd80160bf427d892c85fb002c49e800b0a622f6442d87e110c21e54496840d09861a441a441e590261f846d084c283ab13b428481e503aa1a041d687fa83cb14242768125079e0bf40f2832d8a620eb419a8be10bfa21044cb896f17b22154430885f0f2e28e43da8795101235b44b88acd07562794043c0ed010d07961d68f0f0a1213b409288a9136e265411884e5020e04a407b822d054e0e8c1968149029e07944e483111d3209dc2f58aac865b0a9c031832c874708b410d832d958220c2083c923136e041c56d42fd9af624f2163c4bf01171a54045423199020642083c3ad09ca041c2ad8a2b09520cd42fe87970fd228e46f489711e162acc37082250d6e1ae431c82d30b6e1734247898f081a21642bd8d9481172594045855d002e04941d6823107322054474423184620bf44904231875a20544748391058d022e2ae83ad002e002c40a88e9011626d427784a909ca041c17e892104621e2c3ee83a30a420cb21d1c1dd098508c600b84a909de156c451897f134e15741d6800b0f2e1fa451c89711e161b7c3708c410b6e1adc35c82d31282123c11889930a4210346ca42fd89de156c1d68adb0f2e1fa451c845312e23c2c37085b7138617a44c98859138d022e244808a858f25040c8cadb0d760cd41d687970f4628e46b6837318fe1b7c061851514cd022e2ae83ad102a23a416380170016049417e8921011614840c8878b065b0c64118c6bf045a00544138063043603c403d8037080a24ac77841918d7e002c3cb8d6d01ee1f3435d8941045a00540c841c981da104c55187348323209c4e8819082171a24522408b899a0cd457581c90f5a1f043ee8803086a08c4045810a86332bd44a0410b875a35b408589708463157c76d408b8f3621a43cc87a5086a0cd45758921075a205447488a312fe269c35f8255132610345978e910986034434484ab0dbe1b742ab84e70226022c0de8231104e081c11687050e1225047218371058a0e8a118c06304360c62045c3e30b0a0b2c04541c9866a2bac26683ad0f2e35b44b88575101a201440387b513c61f1421a810b0abe072419681dd881a264a085c8a312fe269c092810b0e7e1d0c3a087050f7a08c411987190842077457283e3014a264c20684308aeb1e5c4b88d6d14720cd4575812515d215d2575c0ed08261cd450e84ca95d30cd442045759a321334451897f134e021c748899285fb1334451897f134e0eb45b5878b0f2627743cb8a39140a1ec46b683dd07be0eac57482fd05de036425684350ff215d2574c3dd07560bf41778aeb0215210606c8840810f021c085823115d52b360ee83e3014a161239ac0ed06990b1e16389648113036468f40878e221c2c3828743021602240438d191c861adc61a42c78a1a13342ae83ad159a005c0058ae9182e264c20688a3134e13b40928b6b0f26277450287b107560f741ef82c703ba1cd2574c8a5075a0cd435f8af9109623a43cc839913b20d3457a80d1128208b400a882700c6086c03d8319006e050c0f2840506222d2a573c47d08f61b82566c55d12422594566850c95b71e2c5b544538ab60eb43cb87e91472114c4b88f0b0dc216dc4e14acd875a13b409284cd1326269c451840d15232dac3c5879313ba1e5c50287b11ada25c41d583dd05fa0b1c39ac7350e86042c23480d9098d101e1c884068abb1a542ae47598c7a1d6242cc61705fe21646074a558482172a51ec3111ddd15d62ba8da90dbd005e00b800b147a26fc357895f120224d41d689731baa383c430886f15de2f6436e85f708be14a452a8d171e1929564af8901060a3c9a06ac3ad01a928f634a8a5481ab035451e4a55802e26f210fc6130bc2087c3604a498ab613d460a4a458f2e28e45d3884a94871f3471e4a3593061abc655416986fa05a41c147cd875a3d02247cc0d0c8e1f3441a848f0e25172622a85c8802f005c0058927066a2a444b386af0a62259c6a186c4940f1e6442580f709cd1396272884a88a713bc3cb87e91472114a00bc00b002e2a4448485310d5e384c477463f9b6636a436e4469895212b4085443581b230621f0c68909d21b7c07b886f0f42212a196ca550b021a245214169836605a206aca4901aa1a2c58b42f18d2a23aa067cdd510dd005e5488a07019e005a06ac63d0bb630b45248a350c7d033e2bc88a7130603544ca855b0abe11ec1d684fb081a178c54c87af0f321f0c40288671ada111c11580ce81ab0eb45224017940e2a4400b8ab501aa26dc277842307c1035655a80171356229c4c1897d1392133406a89c50bce265406a83ad09f610342f1832d153210643d787990f8620144338d6d088e08ac21a846881ab0eb45e985d705e21e6454c80d4956b0eb46ea886f17352abe4fb8eb0955b2c044d84a9989f62f8a07fc0ff13892a4634a801694931e6c434879d0ec208bc2ed8d1d1859291619a822f17a6175c2cd87990f3a2764408876113ca34745e68736819f033c2344a3d875a18f4370886f10d61e843b08ae688a7)) (q (ReplayFast.packedGroup 6 0x1ec442d860f0c3e0ebc1d88cfd0d8a14a468040ff80ea039407f414f866e0e9c0a747c5860a343c67183e5076207823d3c54d032518064cb896f112629dc47045fb932e25bc4498a7711c202f474d40759e3a163c03a88cb1392271428586010aee17ec791460181a203fe1a8878b13ba27c43d88891181101d678b8075138235e407f86130d4a2dd203ac6af1e2e163c2b88601118e227c4d1897b0a1629dc03a88e7123e07d4131814d0f4a046479147a59d162642131c8e71346227c46380d101e203bc1a880190f16277405e87a30f6232dc094406d8486098c33d867d0c4e194a013c06d009e009c626479b8fa22fe2363c5df0d8d1e36309840d0d86216c3f088131a511e1628384231b891da612388a506d23a2409e8cda8da712a427886d2895f2a5c31084ae8e7f01940a9472599d2262238cc355124108de2858cca818b166c20d84a906a627c451c8327018a30a473483390e861da411b46818d0e27c434088988e2b17544e1420d93e2083236bccef11d115862b1856109521f4c5f2873f15be375c38a87c2818b12a41a987e911320c9c5d6856301891b4e29f8d2114351b1e20686131a963c42340c6d30b7112be42d88130551125618284f1083611142b18ddb0929111625484f10889125620d863d0bb212bc33386610b72115424a85a11499187633385570a42338230cc5d51d9117f62db89948b9b232c2dfc695119116de278841b175a29042df45b583ae1cc22c7c3d7017d00ee01d8ee68a3f3b8c42441e5881a079436042e384f20a7214bcbf508de2f9c171829689cb1244531405d87fa007c1828db30812017224dc40307fa16ba087c5490a3d02fe00b80bf116a257c27e810f1a9e259a04fc0e509fa14c477d880503b2027c3c6445f8e26306c3ed849a85a318646d9415f85a216ea087cd0b017f139408780bf02be26fc2c783ad126a0e840728b050f261d3422f81d7153a027466c813088bf277442d8bd90a522bbc22f83af0762377c67f458f960a1abc3c589dd14721ec442d86dd07be0f745778bd90596075c0e2845f0bee14a467f457b960a11ae357878b13ba28e43d8885b0dba0f7c6878cfd15de2f640e2873108be17dc0edc5290fa5057e08784e5017e38ac0ed83a1075a24f41b380f70fca11ac3a3411f895a0c9a05fc0171186232c0af83a1075a0ebc458857b1cea02fc1d38128817f2f844608871116e22f4754811f0126025405f457b8a622f6443087b510e222dc45e88631159057e2988bd910be202443087b510aa28e43578871116e22f436e815f07ba2b3416580be8aeb1abc0728b05153a27740eb885b17b233d43068e168abb17ac32844e58d2a043a25fcc8f074e27743d889cc893f18ac14782b8891f152477441db83b60f7c244c7af08d72764582430d8f0a0c3222cc4110995114e2f5824704dd0a6e17f83af0762315c43283490f221e0414d861d1b69043e0878017137a232414fce2b1395043e00b88c9137a043c29085330a5e148c4de81db193a2504474839109fa0394451897f134e0d4454e87930f2227743a687810f622cdc09d8d7719ce03dc04e83a1075a0ebc6b9893b149a114c46e837d1242209c13c8611003636d414f4453914a21241c88ac70d7e08b46b98beb17ae0df44138165001a18cc36b8315093d101634883390676163c382872500b9043e00b88c9137a13f407281db11463bec3d78747100a35dc67383e5166e16041d689ff0ab61d040878401867621021f1c6890d6e32e21e7ccb50ac90eae35c85590dbd0e8e20083fd164622da199c45908be16c217ec0d9153e0222138ca8516d508c62f58a548303015c4f6403786662c5a00bc017006e002c49a895f030226f44df86af046209c410989b905fa2b6c196c3ad0f2e28e44b886dd044a2a2217ec6af058f1f3456d42718d5e0eb425489af148a2b6a118c6af075a142478789af0952084c4dc85eb14d9084e3578adb066a0eb43cb8a39064e25c42da86dc83e3070404341d58c7a27c451c8db8832308641208270829f1aec64a8a2710de0c2417a87b50f2a1e9c1ef834b074a053a0c0c695006e26f20a7c0eb03c1042e77e8348820f1b1c470408b927224cc74c892c810f038438c4037811600dc163808712ce2f844ae8509002e002c493812512ce2f844ae853117b2217c404885b0fc2215451c87970d5e22244ac895709f6103459a83cf11aa3d0c1c6855709ce138c49f80f719a210941db835f184e1b72043c08b006e0b1c17e83ad002e049440a8087126208c41968de5084604a41c68106810f0bf419a83ad00160494266850903aa053c357853117b2210442a886110be1e5c51c8a3502161ed440489711ada33c46568b8707562b34043414f85fa075426683ad102a04944ca88eb081a0e8c1c68190806f00dc0a784fb12ad053e045803712ce20bc04580370016249c19a89670a62053c0758e54829f00dc4ab803711aa005c04582c70016249c0f889670a6210341e7814f030224fc1db8a9510aa216c3f0810b0985060622880bd1015053e4b3806301e2086c0c0814f037a258c1098a5112c10f3e4b3890f0c422a5c0f2c1e510b507c64b38509105d00de04582fd006e075627d83ad132a14c45ec815f90aa218451c87b502be2e6a01bc08b058e002c00b81d505fa0eb40928815006e1abc2988a430659) (ReplayFast.packedGroup 6 0x14ec07288fb11ea1abc32a858f0ae210346b4874710ce00d42d98249165a1b8c4ee885b1bbe1c346c287fd079d092666f87e6806b23e42068d6910ce1f0c3f587af06a613fc5c285290a7614843aa88cd01ca23ec47a88790d5e19542c78903084a2dbc2578e6911da092447f850515fe00d41ef83dd038a07a60eb830c806b1bcc1d083a702520e345f58c970c62127403f84730b32105c0f48007006a0c5458e4249881a13fc535841b088a1f7456f85630b810356026801d0b1e22b428586af049223bc12585e701aa04c2125c3ad0b1e22b42858903084a084c25488ff09c6155c1f0424991f2163c456850b0de63c042f38903084a2cf474588fe825b337c437404d809a0e7c4c38969111a2c144ee846b0f62216c1d783b1025a33f46ef853b1c2d017e4cb84a904c501362c7801d0de615c402688bb130e25a44468a7711b60ad41bd89130252017c2f38f0081ab0eb45b58423018329143c5405f817a0e340fa898f1c1e24b45638abb1cea28b418a809313f20444250866b00be02ea026c01d0d5e19542c78571018216cc2f380d5009a14141258249058e24a2125c47b0fb5092626686af0b1e15c42f1840d1bea2534228861f0c1e14a44f78d850e1a1b743fe8bb0809b1abc2118d3b026224bc4408929009a29dc63a837b121609f40944131875a29b206ac5e70b661abc2c786f30caa15c47808871116e22f453b837b056a178c20688ab025222bc6fa894d08a209241c6861f0c1e14a44f786dd074237b46b98095091620a2060c01d0d5e19542c784250496142c0988b6f081a31d406a894d195a097c06084e284bf24cc70789b08263163c125850b084a2cf4098424b918a177412f4131803a163c379824b0a163c0425e813112ee3a2c4b744bd933e3a2c4cb424b84962302098c01d0caa1744354825f1cea04c425e84f10d5e10347458ed51be912f62c785710c02224c46b816d01fe2f641bd8521025217ec4fd41318d5e0e841d38367025203dc76984bd09e21d542788c751d1604c41c6891c897b18041c688d68183155c55a8b9b12520302228c6af0f1e1b14347885b102616b2060c3ad018224dc440890b0b3629dc2d688d1102607d4228838d017a216c4108bd900f603c479e425f8d5e23142cd840d0b5a2064409879510b60d241a88bd90d2212f412f426388f211f423d8c3881ab1abc5b7840d1bea253430f860f195a098c5cd86dd0ac60354201827112510356357840d129a32b46fa860f0c3e13c42548def01b21acc3e789ef0e82106c707810901a9098e20684f109520eb41d78937110224a420d887509ae1584269425f917a22dc43885e3081a37bc6fa86b301da036430f860f17a21f3c2d688651d81092e1a988c50836177427884a9117a22dc43886af0dce103443a853b1bea253422284d70c1e39a42b041318952239446d8f3901ab21d426b404d925a24cc02688d080eb06740f0404d881a1b4a00ec01d1212272406a825f01aa00744e4890900ea0eb449e89ab1306229c2d985e107620ebc1d683a101ca0c145828cdf02621e2c3c8881918ae1cc438d8767194637cc02686b9095608ec432884e81ab00744e4890900ea232c2c780d519c61ec43b887af13b2142c1828a1f06a2012406880eb02a607d447540d58a160c1445489ab1306229c1d083ad127a0d941b38225049a092c08a81111be607b441880930ede1dc402f89d90f62054c21680f111d5007603a80d5120a227c4d1897b04c615ec1d783b1025a14ec294897b1346227c4828b0513ba1ec442d8cfd0039098e4bd89a3113e2414357858f0ae2231c2858a7711ce07d42b680ff0d8a148447389a3113e241415a891f04c60dec094838d04fa06340c9816300f6006207fc85510c228e43da80ff173515b61d083ad127239d41b28367049a092c08a811101261a1400c40d58e9203544268dc882570dc4104823881ab1abc18280d50255097e2448ce2825f0ff420185a8825715043a480750b1e15c42d98613060a1abc36188610f6a0f9467e885b10261f843ba83b1075e0eb42f08ced16c204ac12f803d191904ae01c812f0256331c2b647498d5e1d2447d830501ab178406a47db956a24ba3a4c0750b1e15c43528879115a1d243d68ea10f671abc42a886114721ed436e8b9b07ba0f7c320819d061207823d6c6af01d62fcc50d47498a1623d443c86af07420eb44778e7506ce0d9408a8111049a092c3f8809303da006c04a805f18ae054c07888cd10ca1ea2067c163019e06322a0c3050a8115de06885768a8315041ee460d93b227dc1a4860d19a91a9630987490bc21a945dd47498bc235e2098c1d719fa014c3d887490ee231b4098412d8d5e04b43624575860a0ebc1d885748c3b131434685ba8adb014c02c8b4c81ab32b451f8cc8819f151c2a68a2880eb01d406789091392271406a893c819f01d4357856d11de241448183ad019e30b22b6c0751e6215b44be89368adb0c1406a863d110224bc494856d075e0ec42ba80d5125e22044948a7711a218f42ed83050d5e163c458850b03ea1f6c3d687af0f6628e44fb87631916187436247db860a29dc2c7857107ca1f14051809b0cce210c3ba826081ff343c1ef819d1e7d01d678e807501fe226c4cf8977138a31ac4e040ff80ea03fc4e480e50d5e25ec4d1889f1e2e0d444ee857d08d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29320edc68903b5084e00e88a3134e0c141d6893b07ca07444bf842d0f221c6c08280eb0742084c4da811911be0db2109c01d134e228c1d883af0e3e1f6442187f30fce0c142548bad09aa1fe426386d903e230ac2f284270ccd07c642188250fe60c1400e89a7114625fc2c785710bb6125424c405f803a017c4e541db8ff236a20eac1cd01be04d2030c6e103aa1a2c35c835909a2159202fc01d138e37c400e805f0b1e15c403081da83d30c440494061934e228c4bf81f110c1017e030805e83b73cdc5774061803a0eb449d83a100c1075e1c68096829f32d46598cea825b30b42cd8e18812f02f44528eed06fa35cc144828f104e2754564807b0f4d01865a48e611385017e00e89cb003a271c00e805f0a82241a02fc01d120e007402f897f1146269c2ba405f860a0ec41d783ad074e1abc00e858f0ae225fc45189a7128224ec53b88e900be078404b809504a22a3c490405f860a1abc1f287af13ee2f6467a8a9d0a5203b4306404d832601ec413401d8d2a0072012c4f113ca2874596401d8b1e00740128db70ae2017c465804d095213cc0728061138a053c49e83ad066a0f440808b5d1ae23b4457c87990b3a0f3a030c58f003a01342548db7119615c42cd8061127a0eb419a83d11da101866db88cb01ca013427981311329017e00e80250b1e018402f85051d75017e2c7801d025a076c32a825503ae13fc02f41d7925a084c4c5405f8d5e017c0728f03081a35a43d787990fd6219c77281d7075a2bec6b683df0dba0b2c07e81e883af03940eb893283b703940a78ebb131e141420689b103af09245354061825a163c03081db0a0a16cc21284e309d2155c07b81d7125a0eb443f41d781ca1abc27f840d170a1acc6b4853b0f321d1c4338d6d026a318c6568e690db624a40e281d71c49076e030812d18c2076c106892d04270eb423f420d81ca0cb2030c59b025a039478186af003a17b42c78db70de639d475d84ed0a0a1d545c28a4b0a42076c254813111b6244c030812902cf0cdc6c18c8e80c33aa41c689f91092275456389f500c2063c0b3856e826312a459681310fb9076e2cd898b0baa1034245413188361fa45c9820c825b1abc00e85ed0b1e36dc09688c5029e22c409882bf046d053e2f686f30ca104b62c7801d1b6e1abc09688b1075a084c25488c10a0a2914235412d8b36163c00e8db70d5e095475d88bb09da14142ea840d11820314060c80f0b59009600e858f004a2724357814f01ca0d540608939025a076c4e040c181ca0eb423f89e5018226ca0edc6af12f6268c44f82c7160a1e2c4ee8a390f62216c73483df15de2f646ef83150c3e076a1aac0e509da14144c889b3065b092459642c79cea1abc4bd89a3113e0e9c0948b0513ba216c50d8a9715de2f646ef88e7123e187c2948849012a37b20a7c6af003a163c463850b029e27043928939046f0cb456d414f918e163c28585b308e624e411b87a5136504b62f5824706ca171c1d086390dba35844374025803a0094096814f138a03941aa893d075a0b1c344845113290f4619a83ad07c635c21aac5eb07ae06bc12383651d12171c1d082e90c9e0f44301860511520d444ee87b1139a0f7449182ed071a147a0a7cdf1004904b6012858f0c7a39840728355025a24f41d6833507c2105c3708d7110de21ac4db87a10ec2212c7108b50825b00942c780e506aa26ac4c188a70ba615c40a78263025a039431e8c2d0dc21a2c34486b70aae30443c5879303aa281420c8cb909c613cc4db43558ae213b43a2817b1329053e1d08365044a302466f8824804b00742c78025029e232c4e28725127a2b6c1d685eb0f2e28e4425897101ee08942e385cb0c721b842ab8b8b08450cb63e6832c829f009400e858f0ae2053c1aa85eb095e1abc3098aef10aa28e4656885b102621843da87970dba0f7431c865b0b8e04bc1128447110207c2257c6af075a1b1c49643558d5e184c5778855147232b4430889b12ee24dc1d681f183e21eca0a7c6af0c262bbc42a8a39195a00742c78571029e1c940d7824710e205b41b283a10f65053e363898e804b00742c785710b6618f42e98e61114e260c4d588cb029e142c1aa812912460094475826307420eb449e823706ce0d944db80f7044a17f2245c249150a1b8a239c58f118e142c3578213095226cc3e6846b8f1621544f284b917b1114619a86fc858f00742f5858f058e26521e7c9e319710b1e19a83cf0dba1b7c31c8557058e11443cc8a0716ba26da228c9d91821105e19a85d301ca163c2b8855707c61d144db8c1d0f2e0754416835887c70cd407284f302022d7457c879913c60f8a1f0cc2d132a0f3e43788670f2a278c5b8869118210c560e285b4858f0afc2e2427d866a3042012c025054e07d41c6815300c6033c418426381d607c43f3886f185a1a2c34486b70d720d2c4ee87b107ba0f7c18482f503822934208853d099107c63da879507ba0f7c18482f503e1097e2788b2c803b1a5400e424b8a9618cc3684035881a0bdc76f862307b6015c0cc81e1149a03ac01a40d58a9e0e6436840358a56132200ec035003a2e74465404d8ae21d1439789b6803b00d42c7801d132a142c39789b70de63c042f38f34806b0074357804d01aa00d4072858f11de0eb423f89e511fe1e2c28287cc806b23e427f8b850a52) (ReplayFast.packedGroup 6 0x14842a3854d001a2f645f583a101fd021e03e826105ee0c0c686407d80a2060203acb6b10ee2f4a038c50b00bb034c00b401d81a6007202dc59b1d9e2c5a01dc03f007a16f200fc76b1069006e067804d0a9a151c5644015936e0464465400381a6007400f801b002a250445189a7191e327435d84bf066e1e2c0e681c50f4628e456e8373194e1b7436f8515062a18ec001401f96ae006e069801b003e016c00a812507ae163c00e88e901ca017401d810d124100ee2a78391114a02f401d8075104e01ec038831f0622024c4ea8161031d01d645281631ae60e0c170828f13aa0f4c0c780cf037601fc6f58ac880e30e44452821b00f60a4415b82c1051218cc4ea8293159100ee2a78391114a212401d81f900f20c7c0c7819300c3058c1bc80f30066255202ec01d002a20dc483401b81a60eb41d0801f00b600542c7801d11d224ec0728391158e35cc1be82790036017401d89210c2e28cc1a8403b87223bb46b988a5109202f40eb8be9063e00ea02ec3911dda35cc17682ff124202f40eb8be90077209c6098b7e80370eb449d89a712fe229445183a1120e0c142f08365044a0f3416f8bcf1b3e024c19c833b00360254669401f802a122400a81cd07be034c1d883a1002a07346d680df00b6163c00e8571114625fc4d383e506120bfc62b8713124220041c7837f02aa01f443780870f261d343ad801f02ee13cc29e852b1b5236cc5d4401f8612315c00a80df039a01f443787e707621c4c40087310e561c9c17f858f0ae20eb40ed813b026a007c65d803b0db6100417e852b00b9007e06f84a914d61fe4070801f00e205d202fc567021d016e32a80d300bd005606980150212005403080970b1e15c432a805b003a24ec4a08c6507ba0ea40508074802b018404b865500b6017c00e858f07ae24ec46488e903ea153c00a89210a6a273200ac391002904ae0cc8caf0d160d6200ac015017a013667c804c81b70cf435d812b1671018603087af13b2025c00e866d1275018632a805b07ba0f7c67181c105ea0c2407580970b1e15c432a805b003a24ec451897f134e0cd457c89e51a921cc4389878b0f261e443ca87410ece20043cb8a39140a279c234897100c2196c37086dd0d72076c267856480c328e44d3897f00c208e41058ca30d721cea030c7970c7a01846164097812e036c084c7af13b20c6206dc65500b6025c06d858f0ae200741ee830905ea01d61ef89411146269c03a4097812e036c32a805b00be00742c786bf11d2153c1c88179124227343d78811181e264a03ac1e100ea1aec19b86df17fe0e9206dc6550212036c3d789d90906250206dc6550212016c1ee83df0382028400e8941114625fc35d833701d60d2c3c587930f4628e41b986dd02e2056c0b786590cba36cc208846080eb0f7c1ee80a100e901b6133806c804f036c013440388f6100a24ac5d50dcd0f3e35083ce891f13bc747436d89de0db222fccf308bd1016573863e807300e4202448b8bc62a621fec0d3144903861fe80e080db091c0364027881e009a242c4f51ba511fe34c8dd888e71a0c63c446b81a6297a201c4030a2505ee278817a888f1764242444597da29f221ec4770b9110b634f85b6884f100c5e844178d3e1d7a1f1c00719610f8628485c287b3174c6c840cf871a033a17ec33b05f90f460038e86879f175c3c4436d8d363c2a1aac6a30eb90cb6351847e85d71a6421e42c78bba360215fc69f0c310a6e069887a85270e442474291871e127a131c69f0889094634f8b5a849f1bd477c423783fa364a116c0d31095084e37b8f0083e30b7c1274179914a08b44248cf9172d042602d8097021200740bc41d18d1a13220bcc97f1146269c075810d124205e413189c282f32444452824706d20bac08889a0821b2a6c4e64109803a2df4483410581d60d4204bc01d1191016e1d683a70742017c00e858f1192250449d805b120e2d244e1810511d20e4438c8097122233e2082c01d120e03ac54d801d075a24ec1d08b4913862c944da8109020a0c240e883e482132c944da84f11325041600e88a3134e315c07584a912fe0ec41d781050d1636a429e8b86820b228c4d384a912fe04143f38795010d041607589a7114625fc3fc84c5098e14ac52685a101c21e2c193841310c901f63ca80e080b7007446483a71282269c451897f114a0e842c7857100b623a42a78bd703ea0e440b1816102ca0df413c807d012602543e287af13b20d4406880ed172e0a6c490407d85220a4c67c882700fa2b2202dc0eb1536007445189a7075a25fc08287e701d60c141d883af085a0f641f287930e8207443ad81f1021a0424234805b018636a429e84c908ba05e20f8c01d075a24ec45189a712fe10b43c8871b060a0f940e883d90426041442187f30fce03ac1d883af0742163c2b88237095213c402d86d51b52136c29e8c2b099216cc2ed845b0c99016e00e821309e2228c4d3830507ca07444bf842d0f221c6c1ec87670e4e04142f0801d134e228c1d883af0e3e1f6418283ad03e2098402d80010476096a0f8c843060a00742d9863d0c9a07c422a8666846f1f5c46489b50a0604642f2836d044a096a109c0eb1536007445189a711920eb44bf81050fce03ac18283b1075e10b41ec83e50f161d040e881db04260424234833b10821fe4193852b0b3a)) (q (ReplayFast.packedGroup 6 0x166167829112ae0bbc179850b116a039402c42f3859e01c416782ef099a143a177c95d05bf141404b42cf85221ab2162c0d30b36175c73e8c54824f27943c889e70e36178c2cd8c59160e10a42d640598bba01642788351024e2c9a15bca85069d0ad62828957004a2572149c5090d5a179c66542919cb2025a147c30705e62932139c6b10c1e1b02137c55b09b1099e2f0867e84c30f14766424b9dda22e211dc3bb06e6068436f41e58c420792107c38d110a0a24538420d8d5e184c3a7857d17ee216a105c3b906e20b3c36e41ff887e112c31b41f99502097a0f6c3350f5107a636d86e1059236a20f0c5e31a79076e00689210dd6243a0ebc0430d2507561e1800d12cd07360d2822c839307fc6cc8016838b18cc63441c184e607a4137419f8c420aa2060c52f0a4613040604199942a024a0c0c6c10d0e1dca07dc0fb0f76107c5d64179884a13aa0bac0df13f905c638e898c82df14bc22c414f866a0cdc49241278f161e4c3f487c7140a06f4254869f0836098c26b84370aae049c2438d2d0a4216520a5c0e5066e2e1a09ac2bf132104b6114820e821f089415f40cf88f6033a086c19b0ed9042612f80ff9b12098a06ac0e504fa13cc0808a20819f11e46d88996818b368426440c3995a1abc4d540c1884e16b205fc34312f1017e16986dc809f003c003882880731a3c2d740359b8e03745f9401d8ba604b2006c04f003a034c0608993006a00341eb80bf000613fc07289c70dda103401c8941074e1aec19b8c8f0f161e4c3d18a0506e6132c0aa85210da221cc70a4039803a034c1eb80bf006a000c4e3800d1326013c2068d690e8e0e7c37684ff0182269c451897f00be23a40ea803901ee248431786d101aa1094274858709d5017e3768bc700be3852027c00d003a034c4c989a7114600d41eb80bf000613fc07280c3009e25041d386bb066e323c3c587930f2227743d18a0513ce1ec41b98371018a24841cc88e9039a055c5bd83db00aa0b1418640c5928215c44c989a712fe1afc14c827f073605b407284ff081a2dc4265868d095616bc3118542809f007406180351326269c451897f001a0e3c1c8892111d200e60e680e509fe000c069840d16aa0d446b4804f00aa1e4c3c8874710ce28144f38b71099600e459886890d1a12ac29e85d50b5e18446f6834705de345c0a786e4818700744c9839f00190306006801d132626d427c820c8143028448185e5131d02862ec85db11f1025e06980be810f184c6fd4051844a1e5c478401f8c7a17642dc401b866e2502006c01d1192034c1eb80170006271c006801b120e014449d83ad006a1bb44e185e9114a025c3c58797147223c411280a1010e1a1c4a285c70c72192c00f86e503da12742ab8ac90a8a164a043c0a1003a232406983d7002e000c4e38035012e1e2c3cb800d0036241c028893b1ada03dc1d688f1044a270c2f48087136a25142e384e7003e159c5e04087803a232406983d7002e000c4e3800d0036241c028893b132610342548025010e36aa050c01d01a623241eb80170006271c006801b120e014449d83ad006a025c3c5879711e208944e185e90a0e108c2e54087803a232406983d7002e000c4e38035012e1e444f386ed0b5e028447e4051938617a445287690f0a091c552836900c60464088842315aa209a01ac01d0d2d006e00e801b1325007e37688a50c92192c0f68bbf0b31006e00e88c901a60f5c00b8003138e006c4e5809713ba1ec43c889e70e361e4c502878b0f461e5c00689c30ae2269c451897f0bc6103456b85b102121824347868d0b3a167c00f893b075a23c46b6822b006a248406a894106e60dc4061819f010d007e00e88c901a60f5c00b8003138e178c00d89cb081a04242cf859d0d1a1a3c04b879113ce16c43048ad713ba1ec438d8793140a1f1c3c58a390fd21e8c376800d138622944d388a312fe0d4c06280cf0232007c49080d512820e9c1b98b3d083203042ce868d081a178c2d880eb02b60564264843d066610cc028842681ab1bb4763838f04962ef4368401f881a178c00182f71dbe096c024805701aa0f6c0de814b01a2132429085990b2612842ab856b01261b941618647003e08ea06ac3af1919033e2cf859d0d1a1a3c20685b101a6269c45188c912fe26d4278825f05fa130c0e480eb0e121c2c2908333080623a43e7874315c207d42888dd70b2606542b740c59192271c2f189cb081a04242cf859d0d1a1a3c04b879113ce16c44ee87b10f2628143c587e901a6228c4bf84ed0a0e0bf426384c3039226d4384870b0666100c415874315c218946eb82f7034606641ed401b803a00344e18003138e034c1eb88c9002e15c44d388a312fe29dc474837b056a07d44a089211d8e0e3405e8cf90035003600e800d01fd030606a88e8801b033c00e88c9001a09542cd85b301a60f5c00b84ed0a0e264c4da8715081a030420d80d30d020312084c5ad13d2025a07fc93b003a166c4c985d501c3103413840cf803a23242d98993084a2cf474589b4801b007446480d307ae005c48385d70b36000c4e3800d1396025c3c889e703ba16b2050c6bb08d5025e3768af506a2250406880eb11d207d45e384071c29003600e80d307ae232400b8571134e228c4bf86af14ee3534474837b124207d44a080bd071a33e4067804d104e) (ReplayFast.packedGroup 6 0xebc1fc831504d602c40dcc1b905e90ebe06983a113390c6e10680351372035c006896104020e9c2cc85210636271205dc20d006a26e406b800d12c208041d385990b2e14644e283ad113a2a1c0a981b90192061c07a8555006600bc23683af073a29641fc80bb05760b8404943af806a26e406b800d12c208041d3815301a208342cb8a870372227418a83f9017627ca18ac00d12c20eb41c3891d041a00d44dc80d704020e9c2cc85970a32148444e87cb1382186c18a84cd0add0eb606b800d12c208341d380351372080444e83fb07ea0b6c1d6891d075e024c3e580b1017227040a985990b2e186c0688521062a133476543af84020fd41fd8213011a06dc543802b04d601a21d6c20107ea0fec18e8a5906460ea60db82f4874f035c01a89b90a16270a1d2c38b05fe0fd419489f2872318845dd438f881a35fa06bc0d713850ace1748652849314fc77d40d7918a1a544e2898f01ae239429f8249071d035e1598903001a2584106889d091a252c34a89c50566240c46280351372263c0728c8f0f261e4450289e7081a2dc412f868d1362035c2828ebb13810e3e27f80e51655083601a89b90dee08321becb750afa0d3a1bdc39511ee2aec6cc431b92960bce54a82678aa621820c0c85f102e0602050ca0516d900d67a489c5006a0dea02ec55b0fd228e426a8f2901ee2d1a01ac9c31d5e099c4818579126e01744e18531006a27041c88425131e0284248831b123a0bcc4a5839910be20242bf855717c2110c4d842f39d6a0f0c1c383cd06f9099e2bc893705e601741c7826680bb15c402e439b970227921ccc53115290e4627d898e83d3086c51e41d3990e29320e1c4910a4e29242ad85370b06074c0e18db303d2199a0d8c18d07e206c45ac438f913a046411b8a8b14f6366408d814900c61fda179c9c31d5e0bcc1bdce2b11890dbe1fd83f5064627ca179c2f301a21a544e28be10a6200d44e08613062b26c428486cb10c21e5435685d116ea0d32179c0d10ae2034c18a82f3138a099c2988035138215c430986cb10c21e541b7894b00ba358c799436f806a211c4e041ed8d5e07b21a1c5311c9e14c419cc68b0d122e1a18dc61b1c090c56462800d12c21bac4cc42f38dd6005a01ac00d12c20c5401a4199872627cc1308198806b270c757803512960cdc2988d3f069100d60068961113a0a7401a42b3931e0e7c462429d871205e40fb888513e60ce20bcc3f507f60cbc4f94035801a258401a838b138a1abc0bc89031a82263a01ac8e5006a00344b08325123a22743e583c706360bb41fa81a91b3206ac1c088c506ce09e406e893713ca1e443c0829d0c420aca01ac8e5001a258444e82ff118a00d4159cf491389093e19585ed049e0fcc15981ad13e6024c17482f282f30d0c32a89c30a4a05e469287ec82f3270c4628179126e0cd44c78695138a14c4072895b165d0ace047808d015e38fc3be41cb872e195a0bcc00d12c20c5432a8525001a258419581cb07f20f241b7857102f238cc2b8800d06de258419581cb07f20fec0bc83c31296227452988c5016609dc15989c3123a1a544e280e51ded05e64b083cb07922274529832b0cfa19d44d4865306c2112c20a89c30d5a05e428741cb86de00344b0832b0caa15c41bd81cb071e3a041c886530882180c70f439192c20cac740865506f6072c05b8e7e871f1954292437b913a22142928eac86df263c32a852506de2394006896106f60f0c4a58337113a294c03280d307920724195827506c205240688383869e1e4c5028b3486f700344b08655138614940a143798716391a1b7c6550a4a00344b0832b113a0de453c8aa904ea0dbc5298361046e0f4422b436f801a0dbc4b04379801a258444e806514a60dbe0a189c281cf0e241e180e6868f2214107828902fa0af21a1c00d062a2582102c6bb149d072e04780910409031e0ac80c68273072c09c41f983f2303a19cc31b07e50c5637a89c2850f0fec1fa83cb16b1099e5f089b0841b00344b04131871a083c0c7406f93ee278c2f584230b960114353850b09da130c26584a901d601bc47040d78c26177c2d4406f81a6005c2468a95128100864b386af00b222244a982fb0c361b0c53a886110b61e0c409829d0bc208341338c8719da0ad40988d35004219041b78099050e1de43bd87090e5a035c037430d895213c46f7430980b225920b5c51d02d50c1e0728a02860b034c19b8c9285430bec1a7877f05410c0e08984e885ff0fec1f981fd13e50bde35d837315ba055c0ac8abc85eb00ac602414397da1bd43568367028604543e583f883c307843108a8c85e71194740867b07f22f7425242df856e0d3c205840f0f1612c474942cf842231c215ac623054211742d842918d76340a02cc29100b104c649f83370d6a04c46a38290826324fc19b86b51a8e0162038c335021501664b180590bda1ab416f896300b217b435684ed12ba255c21180d300e222d415a8e0312c20394098407192c601642f680710d590ad6493896300b217b435681250a1e039415a405985e62584479896312ae0164167895d073e3a2c45a40598d520bcc4b0805911e50bce47989630bce1ab44ab839f00e222d2167c59b081a23cc2f180d3073e22d42d682930a122064493822f059d0bbe26e8422859f0cd43ca87a10eea27941ad8ec504b9))) (q (q (ReplayFast.packedGroup 6 0x178c2d88eff101e206440b85290a760c143ca8a05035628022a1c59b1d820aa22a0c98d010e1ba2168c4e712360b444dd89350dd2186c39185e10ba62404123800d12be3ad4085833712910b4649a86e90c4226f432a8379118626341688901087a357c154453781ae118228dc0eb0a7e2e1a273c6e900e2246a1acc8c305a30e7c4c641a58d5a3c3c1e9413186f226f2030c6e911c6011c0fb83890d7e01e403081310312275c28d8bd48263018429088e3017a1ba40238095078624d41d086bf1e4a230c5d589bd06f21bd40988a1108da18d2098c33501a21ba4357869d12e6225c019834d107a1e2c3c989dd01921e5c51c8a0510b60d645ae8b9b0dba1b040d289af0aae0b4427384ed19650186471804700f202f40fb8389032604c479280608a6b083413582a502c204c2292c4ed0a122f244d7451f8a7e3bfa1e4c65506f3003471b4223879207ac02741a987160de41e1822307ea0c5c0d445158806181a289c4010dde0cac31384030ce9140e05f82f689f301940a844dd897e054226dc3bd0c822e54478423996722b3c11c80f9197d0f2626983f3079212fa26cc38b05fd135e230806501ad135606b83f889a70fd41fd832f01ad116e20981a286ef0cdc07680eb01b200145768376886f0fac1b584b0879f0454022435b860a203c74f41ab811203b421340b58786391c1fa82d9035602d40224101920a268c44f843702020e7c07e4101920a10dc2cd89a3113e04044f281270f161e443cb871b13ce0a140d1410196d61e2c080879085371edc31241a3845e0cd4069835b17a6068c584825d059202745d94101920a1e5c5e989f1079e0b54117833501a60d6c0d184370b36268c44f897b0e36279c584825d18aa16b45e6809d08b636a419340fd845e166c19a80d301ca0a6c4f28c59179e040407e878b0f2210744f8871b0f7e253c12e80530e250a2e1b782ff03d609aa0b4c3291769004e009828b017a05a2143c4bf176a011c46c405f80be23c2003c007050d13460038c44874b001c1d2437b800e0dea0d8c00703610dbe003836e899f001c5554199800e066214ec007053905e6003817880df001c0374347800e0d1a098c0070261072600381c8841f001c10742ff800e0bfa0e0c00703811306003877c88d3001c23444bf800e366225ec0071a21115e0038456891b001c24644b1800e2d62257c00715f906a600381a8893f001c56c4499800e2b2a244c007156d120e0038a728893001c442440f800e2a0a19fc007081d0ace0038a6e84d7001c52c422d800e1122106c00710a1075e00388f681af001c5294093800e291a035c0071425013e00387ca808f001c4f94045800e024a021c92711a201ac49c40418abe32bc2c04025967a04642838c3a802314fc0758011069e1e4c4ee8dd080231a2c3488b64801f14c42ef840d0c26341c19f4007800e22943548040800f0044003800f004a19ac13580d7009e20f402380431d32075a020c011001e001c1168025008a01044528275063a1eac06b869510621abc30d866b0022001c007804f107a009406b826b0c7a083435080470086124474c85d90ffe2d9c6aa426b804a2294023804507ca0f4a0ebc4e90ffd00961168011000e003c15988290022001c007866b114a075c28487ff041a010400880070086003c135802483af001c00781d68567004400780070565013e4528011001e001c027850b105219ac28287ff09521144106404f8906013c06b44838022003c00388a5008601041168a8710520ace3f8839f0cd5035e06b88a0849f16cc159406f8b66093a01ac06f00690b3e167803488d73a5401a445388a600d20c8c191006908c61188034820f16cc083446995c600d2233c5b317f511865a4803488bb16cc5b744598b6632421f0c3e10069115e6d18034889b31c401a444392da00d21e6c5b3079910f62ae8034886f16cc78c44339de600d2214cba1006910967138034835f06bc01a441f9c0600d220acc5f0069103e53f80348817283c01a4407945e00d2126c24d0069091612280348483090401a44038c9200d2123c247006910062f4803487cb17ac01a43df8b661132129c5b304a50f762e7803487b7171c01a43d38b9600d21e3c5c500690ec62d985ee875f16cc21243ad93a600d21d3c5e70069013e5db804f11290cfe20684fb0a62269419f84c283af0104021815103ae07cc07a431b81ca0c1c12f404f802222940208043001a222c5438e23009e223c2f5803501ca2dca06bc011000e003c18d80d686db21d41b6431b914a17b4022804114b50c5623384a684d70344075814903e61fd2116c011001e001c06b420d9cea220a06bc00d1015032e065816a81770adc3c9868d140a132201acf4913862714006896101ae00d44dc82130ba202ec243826b12961ad4116820d05da19c44e0861316c108b635a83ad001a25843618d1b11ca0e4c310891c841b00344b080351372035c100820d07f209ac4a583a710aa21843cb87950742035c0068961006a26e4100889d140203440a6815301ee02cc529822d126d09ae1d680d7006a26e40068961042608341008389070e239448e853f01d609ac1fc86af07861b1449b8d6510c109ae24385d105da19c45af89c0817727141d680d7006a26e40068961042608341d382010b32165c290855701760c6c1c488e501d6) (ReplayFast.packedGroup 6 0x70c0ef8dba8147028c2bf452d841a08041fc4517812e001c2be81ef09620fca19cc32b067208341f94339841a15f2169c2d318350bde3108722850b091c75a41d1821a0eca074c0e908260744142418189fa14c407283391721028627e853101ca184c0c080a117210ad606b8bc309110a9610682a481330914550402394721e8c357861705f6178469a8d4d1e0a245c6428ced056a16c46a9868f0d1a02646538023033636cc2b082f70af614b436c85168b0712c41fc457d81ae080c00345038f46140a2bdc15902b615b22bcc423078d02a616082b901520ed60d683b4899f07bc1018044854b0a8c15284d4898b0e4c26743b585c201121d9c38706de0fcc101804683c7033c21140b5816a2a9a06ac7bd0ff9026e069833706961e2c3cb83b516762d7406a8a230766026c0f1408b866e034c075834f0f161e4c4f88a39140a123c26289b30d1a18f42dd8291185a0894594808a81c300344b24017802e0382281c0170a0506ae00b81aa8347005c0d140fd802e03f20e1c0170385074e00b81d28aeb005c64c428f802e0a3a17bc01705ed15c600b8c528183005c060456d802e278203ec01700f9109e00b842683bf005c0ef430b802e0c2a2b5c017186915a600b8e428acf005c4f64561802e36d22aec0170ead078e00b81e28aa7005c66b454f802e29322a6c0171989152e00b8ca28a8f005c675443b802e10ea2a2c0170e05150600b87d28a6b005c3ea4525802e1c4a287c0170e61143600b87ce85df10cc17783788a1709841bc44a1812e1282283c6390521141610180d689cf329c63f8491085e10e402b873889a702444ba42238446134a252c00d121d128e0f780448943092c36842df802e0b7a07ec5d701f9036e1db80da80b71a8402d423b8bbe1e320c0c6130301082e35d820a83371aec11d412b833604aa245c0170915127601e8f2e84df1a6c137401f8d32007a0b4c1fd02d10a4634e8290840b1a7410241c9811e0722037c6ef00dd11f62b886fa88f715c428644798ae2143a23bc5710949116e2b884a28007165c00144498b22000a219c59500050eb62c9800286f3166400142038406000a0f7c1ef00050d662b3800286af151400142018402000a1a3c50700050bfe2c58002858b162400142a58b1a000a151c4a100050a2e2b5800284e315a40014261893a000a125c54b000507d60fa80028427153c001420d8df2000a0fdc50b000504c63768002821b1bdc00140cf8a0a000a061c1fb0005025e378800280df1bb404b403587161bbc19582fe802f269c00b88fb006a098445e4035841a01bc01a89a3074e00344ac86f504261ab40018be10a12265a01ac01711f6034c30985e108f611f423b86af1aa9005e106806f07ca034c00b88bd006a1ab427680e50516000c2828987132e033c6c4825e806b04c400184fd0262000c35f853119e6200c51c80c2802f01bc1f280d3002e1ab4692898709da142c20680cf00061fac2988034802f1afc0698131000614c400b86af01861bd44338aaf134501be125847d08f211dc069859b00de268c30985d3103501be4d3827100de23ec0698db7012e36dc00185ed0dea34944c38931021901be138824b134e11f423c80d3130e00344ac806f058a209430986210f2a268c48a8af50dea002c4a0428b88f611f423b80d309fa14c43578a5684e322f4069898709fe0432130c39f130d04c64d386f70261092e4d3820d8d2a26aa098c00d12b1043623e847908ee166c2ea840d1b5d01be2cd85d508f211f42dc4061821a2112005c3870515000e1388949026226ec005800312be0e1c130837911c60d64030806f041a0d1c1f8420d85460832037c271129204c44dd800312be0de400588e306b202f4130838700de092c135820d07de058415281891e4a0d5a1bcc7ad0dd1098637486af0c12098447180eb17e629a2130c271129204c44dd800312be05b4005835900c20e1c37486bf1dda2f5429a8261095d018600583eb00c1092e005838705822c741254359870e0dbc0f3844904d60f141f94271826226ec37481718d6a0cdc6a34131937a05c409880d306b2005a070cb6b0f221c6c3c587970b3603842eb845b04e103862cd85dd01c10d6632a837911c6002c14c83251a62195a1abc35912010c363c587971671092e00580bd00f601e441e8047049504c60988171918601bc0b841318caa04c4374830d126a19b43c98a0501d614fc0378901137a1494356898d024e0e9a186c0eb137a19541bc8293131a0c344d7431f8a7e03ac30985e106f90c462848b3c85a30c7c1888044841f12fc1218b2114f507a626b83ac80df01bc47186e903d2252435a83370f5107a60f489bd001a257c0058387063a0f0c1f984611d6a0de41128e311c161ba20f4c6e900de238c0f6893482fb0e1c130406f801600344af831d02da0e4c037894902fa0fec03083f082fb002c05e83930892083c0b1817d03d220f2037c00b001a257c1c982d1093e00344af800b07260b442418935067a0c7437483a101a62bd43c589dd0f2e216c1ab8225137a0fec22482e900de382c4dd406f80de10ca168c6e905a2099e13389da85a31ba43098130802307f439f400b937a0b442738935123615044dd83790dd2188414989af131a13c400888e309521034069899b112e1abc005829d12920cdc2a1843d1202)) (q (ReplayFast.packedGroup 6 0xc741ca82bd0a2e01e42c64067920e091c4e3840100ce0c847598b430846101a033c921120e043c033411994960882033c0d3138e100412388c911463d1c0068965050a0cac4a0899304ea39c4230833709fe0da40248067074203dc1a780950f161e4c35d87a314721d341b983710266065c13d827f0a4a20d432386dc821f241c00380e0820f054c059837881cf00340738007020e001c07381191516043c405806301a6054459283e3035a090c0e48044821f001c0738b43048e0ebc59e81078a122592073c007001a2572045c4770cf102160318e6e80d7035c1518378806723845f088ea804b0f2c1b54015866e39e2003c251004a001c08c850914f61372003c025000e262c25481350396166c01980150cd6084410c8a8b1d6a244c042894306b6264200ac1cb0b3612a40128007022229ec5538015097e250c0778151060a236c0fd87dd091d00ce0128007026a00cc00a808513221a540354085822a13042f68361028501ae00389951cc2072a012c0071325005653d84bf0291001e09a81cb075e001c08c8d6314f6041c5458941097e05440a484ed0a120d1c068803312fe228c67c88270f3623a415a811d07420f2c06983370a6602540128557069e1aec288878b0f261e8c51c8a0506e61b9426581570c861914204854e800f072c04280f7000e13b400a89b508ce01aa00ac085000e072c22c84ed01ee0054035c41b10ea2eb200ac007010a045425881fb039610342cd85d50b5a205c4098a0510b62cd447080e7093225041cc89b6800f094400381fd00d5001e04281350396054c019800701ae022c08787d1028a0612003c13502a600cc0428115096204440e58007021e005441383b115510056003810f02a6034404281cb024a061424c817b002a156c4d94185826a00cc042811101e905ee74c8e61136d043e0a9896b0396116409a803301a2021408a84b1022203dc1d7835304aa25fc45189b50a02209c20d82071552156c13785d10fd61fbc2cd841710221d842d58eb90b7217dc32282df06761272003c153010a0454258811101160d8413a8007067208342f682a315720de40c38776800f04d401980d1010a04440e581250762043400380f50d2a061c1d68557002b005473081091365005608480148117045425881cb059e14b404b810d138e39844e5408594f612fc083815114f612fc083814901a2072c04589b5010a043c1b14085811626d41078a7b097e041c0a480d1039602140bd89c6810b035c194813514f612fc083814900660ce410682a5176a0ac40c28084841f11ec045c4ed020e022c0fd4107826a099403280d706c5022e09a8a7b097e2a9c4a08a8b03960524068803301161bd419585ed0d2a088413a84c5044a0afc47089b70a663932045caa712822a2c0e5813500660514083853308b2034435d808b0836156c6c541459d3603bc7a2408b8a66072c4d985d9011504d60e5820f085a089411f83cf04d205440a480d1026a051413b84371d3626d447081fb045a3a0c40e4437879e083c1348151026a09dc0a2814901a213b4216823f044a072c6b182b50a120d1c59289410d32271c68283a1187e18f42ec88e910ce21ac29989e30ec2187213bca0d1325051610783cf04d205240a281cb06560fe413b83c30ba217b406889931282166c20682c5866e0ada09ac20f079e09a40a480d102a210b411281cb026a07ec15f8992810b0214237858884d310b4107814500ca09a426a4135858a13341e7842d044a05141078007039610dc06b83e700ca08dc0a8827701a211ec2f68134886f0d9c1e7c42d048605141e7442d828a083c003858b09620f9c1b543cf822a0d845818044841f160410742cf886e0fe2162cccd039505160a282c5044a08fc12182cf03960f3c106810d012e33e44e589c71cbe23a21e7c145058a089411f8243059e12fc1e7842d0396112c37786eb138e3a644c9444b828a0b14112823f04860b3c25f83cf085a072c1eb844b1396333472d444b828a0b14112823f04860b3c25f83cf17c210b221bcb89096110b60e583d7136a3a6c3758e53021a23844db85391c690f3e08c84f905690b3e25f8011079e0532162c43704da0946032806b81ae01aa124c20d138d051627681cb075e0b140a283a101ae0f0c1f58065128209b413b823f06c21aac682823711d2034435d853308f609444e5824916c6219c23942518dde0ec20a2c2c503962c94167822506ce03dc08a8145096209dc355899309da12c413b86ab136a106c12888230f9209ba128c4b104ee1aac12889b4858b072c0fd8347041a025c4c989b5138e272c20d86af0bb218f416282cf044a336421642cf886e0d8c0a2826c858b072c1d080d707d611fc0328d12845b38e44d941e9966a23aa0e5c24708d2072c26b826c8397135c22b83e5048e2c641168219059e18e423481e90d2e271c4c989210b26185c0e58295012d08b61238b1906d2044419f81fd011e115c1f2846903d20a1411680330062086c42981530b22193c220844b08b62864162818b138e164e4c989b5124223a407581f88b23091c226422d845a193c226458f9c16303c491458d81a624c44748993128226d435d855b0a66124452b458b84da083c03284d48b1310fc1308433037615ba2c3c83f0a62232a2c0c317097d15860c6802f031d028e05185808387) (ReplayFast.packedGroup 6 0x161c21c80f703e60a9c70840cd932a03342ad84cd084600bc4d6893d0dea0cac75f840b078e0cd423c8639097e0fe41d0810910ce1b9435d8941091a3a344754109881a12a4017893d066a13d426689ad114e278c12f8b350986083c04480ed11d614bc213848d1d461cda066c3e50bda3a644e440a787ae043472d8e99132900be0538007119600bc6b388ea814f00bc0d788eb000e232c1eb80dd014e396c0da86ad0656166c066855b054a265433e85d51935033600388cb005e06bc47580dd02122652053c02f11d6001c46580dd035e2dcc4ca402f805e2afc094800711960cdc34f86bb0b3612a40728a24805f001c26683e5048e00bc1c980a708a639c408c40a787ce1182017c247157e04a400388cb099a120c053810d07d60fbc194831709ee0d8c08d802f0a4212a40a540a78906001c1f2824706ca312413a836907da035c06680a703110a3633d846508ee26a404780b304a72aa4129427b851a09ec455428d8a621abc07586c510b61f8459788ba84f714c413d88c704ff003c45d427b8dea0a74179812884e307ec17a426f867a0edc56e40a3988e028c28742698566005a132c325002d09461c38016837302340f581b884872074175423f8d5e13ec29881e4836f0fd41fd8bdd036e0b6c022401d8c261ad41eb82550b36174c11f874f10aa21744f88a390ec618f434c86dd194e00ec1dd801c81e70434079423f8ba63702110c22111d108b61ca8016844305c4178421581ba0d42108c5591b49083e29184c283c7130c0edc4ad095615b20afc2d502bd07262cd803b18520b4c2dc41b58d2a2722033c067127502fe35d8373017e15ea0d8cca508ed06b61808af08353251c47c4187804e24ea09fc581074904d61db855d159d047e19e83b70d760dcc63d8204821f025c368401d8cc2007432f40ff8682047a079c0c307f502be02783f6814b08341fa80a507e500be1f88007036212c4079802f191102960f7804e80df17cc2bc405d8782198432f82c9003b02941854017815e248c00e8e2b002d0076490801d0d2a248a00ec91300ba2484252810d003a1ab403788ed0c260f9400b80e517320aa45b98689101e3d2c48c401d9242033c48c84a91226017400b8613003a23b407f8451121503fe49080cf123212a448981e3002e2e6420f405d923e017449084a5021a24640678ebf003a23b2037c39f002d017648f8921094a043400b801d11da0cac2f686ad09da244c254805d00de10f4485813f060e2c8a037c921094a043435684ed002e1a7c20d8bad1a6e03dc4858367054a061202ec921094a043400b87f30fd61e544f18175119e1234647890c803b005c1cf8912802f248400b810f002e03fc037891f001e244a00bc9210d2a248c00b88af003a1a944764017924622bc4908017026a242c0fd85310a12246425484ed027e130c3ee80d300b904d649088af002e142448c892303f614c4276891f003a23b409a84a9122604fc7048354826b2464254853112420e9c09f84c30d5e156c20a87dc802f247c457801d11da248400b83a70d59005e4578135121621f400b41358526246435683a71d16244a07fc1db124501be0378920803b061c49080ff0b3617b448f8cd10ba2003431e890f026a0804086813f0d2a248c30986af1ad6007417681b4826b247c31e86991226124410a85090d2a248c30986af0ea2355207fc9210d2a248409a81871246003448785310352247c37a8913027e349427d89190952156c07f84c2835314c435786130d82216c4098e40830f061c4894197895213bc2ad8414830f24841f28135015e248c298800f123e003448786f5000e1ab46928ccf1e1e24641e3855b0c7212147424135924207ec356810f821a1292057c695124101be37a84a48047382c42a886110b61e0c4098022804f241c08780af026a03841088243044a232401389cb00de271c14f84cf030e397c4748393124236f40728014830f0fc40c3857c80df009c4e5806f041a14c471488c880df009c4e588c901ca090c03784fd068501be07284cf041e0fe2036c3370359009e12188c9044201bc03689210352009c0cb41a981ca01bc0d4894109a223a429980b794021e4c5028b2f132502a60e48992804f01bc0d4894109a223a4451897f0742035c04a8027132501b61ca8b8d0c5e0acc06b80a9016e01b2110c8c901ca090c11289c7044225041e184af032e23a427e85331df6207471c4221938e23241128e391e1220920cbc097032e128c1fc421181c202bc0878f4706ca083e1e18941066e264c0d6c59b0baa06b20e5c5d50ced07262cd81ad881a0ada0cbc203012e0fe2013c0dd066e166c2ea834f004e140c3c541878d5e0f0c4a086bf041a271c637886713ee3cdc36141858cf619f4301824e82f70fe41f980c30739051627986211cf504d607082ed015e241c195831d138e1d64490411d84e210ca057c0e11326043c4838067015e2484142811d128104ce3c98791140a279c694411d866e3d1c5a78c0e815f14dc32a8993063a091c464808f18020da41b2811d1686209c55c8219051a02bc05380b3042e193c1ee84e109be04cc1558b690d9a18d423e846d089104ce32a8a11058223a41ca83e913963cdc42b8002823b0a144a0824706ca1aec1d0808f0caa31f422686390c9e1814301811d13963cdc1ae89da823b)))) (q (q (q (ReplayFast.packedGroup 6 0x11417a82e10012048c26686950652138c0b5835912821ad419e82f50b3601d447c840d0052054c06882b6805323e4034813d005200b404782b9054e0a7c64b408f833e0aac31088130206062a004c00900d20322045c08b079207ec08882011d7e1ab42e883a7025214b41fd81b9011607ec1e4811104023afc35681290a5a050c1d3808f0546000c1bc85210a3215bc1498eeb125a23bc1ea86af0b36078400541b981ae011c4968941029e166c2068d5b056e203c40980eb060a216c73b8eeb09722e3a0a1c08d075104a6100804f0ce206e4001408b8caa052c04583a70dea1ab434a85091e1e034c1e386390252001c0a183a1078625040ff86f501160e9c35685090252050c1e18941000e1a5432a88ff06760ca20ffc6bb0ab6327c5f086e51d4a229c4c1848b10cd04a66bd8eea8117022c08886f5025224b447785d51d7e1424131893282531bd4003829311f223fc22e8262822319540a5408b8d2a195400680590dea0cc4094800b04aa0d041e186f500163ad455383cd022a044402781cf011e0b9c1c2843f03fe022a1a0c92d047e24f2198c65506620ce637a814a86631954198833906761a54194433b86621ad46a0433988360db2198c3370caa24b4006829300b2262c1118c9f072e3a3446d4329936e142437f42639ab6205c3e3880f0fd2103420d8e8b09e212a413181fb085e15cc24a432586aa3754412425384a609d214cc0eb013503f60728c59007e03f20c2c18507f1078e036890483371a7c0cd41b3990e16c459885ad0c2a03042cf81e281c7104c0718b30802f06cc00b407380e6005a042c085002d05ee14c817a852f0a5c00b41d183a2005a191c3b3002d0c862628016863b0a64269400b8016005a009c013002d0b461688016850f0a1c00b41918322005a18bc429002d06660cc801686270dec00b42f986de005a0bec17d002d07fe14c81fe838b071400b41c18382005a026c04d002d02f605e801685e72e3400b42df881e005a16ac445002d0b4e46c801684d709ac00b42cf983e005a0ebc1d7002d0b2e5d1801685932c4c00b42c595a2005a03cc079002d01de03b8016855b0ab400b42c18626005a15fc62b002d01ee03d8016857b0c7400b40838532020a15dc29906610ae615d8016856b0af400b407f80fe005a10ec29904390ace15c801685630b0400b42ab85320e72153c629002d0a7e31880168437086c00b42198432005a144c321002d09ce191801684b30e4c00b41c9871a005a0ddc23f1321014e02982f8836b0d1c1d6406d80da271a0d9c39308e901b6036814a8337106c27784a90a6210342ea84c30fba1f8c3f087e913e21cf44f3885b04c62b7c21782a904e611540e4406d87ae01b4463819b0176239a036c1b3128201b44c884ff01ca103434a89c90a7e132c3f387e30fc21e544f3885b04fa096449c8017033e0a120d9c06d132213fc072840d036a026e29f84cb1c921f9a036c0e507ae227c47381b3021a12344c88941066e01b449c8289013626cc067869503762722144c3d7002e29841c980f280db12344a0899100da10f20d9c1b5036604844a041b389fa03941eb848d1cb614c455f839b1271066e0d9838912820e5c4e488c7000e24e40b6828903360432144c1b3071225041cb89c90726005c463800712720cd40b689910376066c0fd41bb8d6a034c35686210ba20f94206859b0a860b1425a84b91dfd06ce46381f307ae0a240dd8e5b1b1e127c32b8a3103660c5c1e8428983e607ec0868d8f093e28c401581b283771abc463800712720cd40f9816d0a62066c4a08be10d8a26cc43085090f2a0d3c0688091002212c402383f083371abc19a80d312f6227c1db839917c2215443087970f4628e43ca837304de066c1d58c0b06be08241a780d90ea506ce0f983d7091a363c32b8941063a12c453081b303761f7c068814d1dee06d20a6c1fb00060eb423184a681df07cc07785090226053205dc9630176271c14487e110b6371c0da40bb938e03ac0fd810d0d5a174405d8007053e1f9c3f1879513ce0d3c4c8868f186d02ee4e38939021a07ec35683350ba203ac34a899113922794206853f01750a7e4e380eb051207ec35689910be2097c1f089b285132cd44c84259863a371c0e84247938e18840da423190321f9c0758c2483d7207c71c4091812207ac25e41cd8512005a09fc13f09b1069e0d381cc82a31adc67d40c982a203240a941cf897e0fe20e3c0d707e506be19e8326826f0d641d6411b8d1a12cc15b40f98cd20b2c32f4073864a0e1c1fb403d835e0464039810d007a039408d407382360394118803d93ca1e444f38793140a1d3408d812504b208ac01e84fd190604ec09b816f0746071c2d181cf01f2151c28785670b3a1cac20985af0e1e18440394231823603944f287930e9a046c08c82590bc608c427680cf146e04da118c1190ba21ab20d7c1190bc2052a08dcf130232195408d814b801a016208dc225045e04642e886f5034a178c45d41198bc6264a084c61b1a8903364ca80cd1392124426684230462156c27a802f135a24f425485df081a3654290853311d604244f1881113ee097c068811b029607cc419811882970394465411b8726163a08cc1f309ea392c0a4804900c610e441887c11472399c4a08047071235ca084c53311d613d43f587c315c2) (ReplayFast.packedGroup 6 0x33c035832104b20b2407dc1b704e1033e2e88613019d017605a800d1112382c42a885d0ec604dc49380fb1472184c35780d3001a040c073859b0ba618f46458c2d09520c142b1805c826f273c70540fb8d4a23ca05ac0fb0d5e1b1c0fd800d12ae185c705885b1026126c43087951cc21abc363810d0d5a174422180cf111a046c011806b12820e2405a8eb481f707ec0068967040204343568137132a10346078819102e1e545028b6b1dd60cfc1f080fb136d04de006896703f60434356820101a6002431e8e9f101e20644f88a390f2a2d4420c89950be23a2c00389b7127a138c19a8557051612c41fc83a1069e1b9406886bb097a0f144a0413580122f844d94129932a3a644db4123857a08b41fd400386f23b2c001401d803a0f9208dcb6b1259044612c806a82170764390813a82130d5c09b40bd817a01aa083c4bf0191040e07384cd0846107a065c0cb086503ee25484f103f2130c0688521020d03de19b86b50211033e29f80eb06f9030e061806b80d623a2052c20d099e01ca047c20d011e0292045c20103ad01ae178800911ce01ac35288cc80d701ac00488e70442234c045810d11b6026406783e50d5a1a540fd88eb013622aa067c00911ce0884469808b0132236c2cd8695039623aa04cc2bd03a1022e178800911ce003c46d406b801a2352026c0bd19f22e7c02640698b561dcc02dc5df11f1014612684be805f0edc03a401b82ba299428740098012195400680590dea00bc35f805b0d5e02640288069019e3afc35688ad074e0ebc2cd84e909c603dc14582c7009e356c458881310b6006c31081e114d21484455829d018601ac0bd401b80b602640048655001a016402886f500d2033c35683a71ab620643ca801b01162ee2034c09900121954006805904f600ba028c009013222dc02d802f0caa003402c86f51182014423c86ad03360e9a028c0990012014445688c100b613c425480090132016c0178655001a016420685e300d2099404581d111560a644a0406980b610340178009013221c43578655001a016437a86210a3e3bfc2d888ab0a7614a44078819102e0a743ca8a05128228040d5830480a3002404c88c1084600bc32a800d00b21bd42f6832b04f612a403488ab053a030c4a083f9074203ec21e88b107a6014457a40fb8caa003402c8099001200bc13d86f51d7e12a403488ab0656030c04584ed0bda016c20d8185090e10343108dfc80d319540068059013200bc004827b0dea3afc19585ed0d5e14fc27680eb0a362d9419a860900d222c204cc02f0132016c35780e50a622dda04cc02f00b6026404dc621081a039401c8b710d221a345f7834e807318843f387e30f2a279c01c834e8133016c2068655001a016437a80990d5a033c27f802f04ca022c0e880e51282026c12f8f090fcd026e04d88e081330e9c2f685d100b613fc0178655001a0164206839f01ca0264132808b03a2233404d8940813303942cd840d0c420adc3488b98811f011c101817880b700bc02d80091c5622ea02dc02f0d5e25a444680091176195400680590dea016c0678ebf0d5a23e42e883a7075e166c27484e301ee0a2c072804f011e236c29f839106a21c5c191801b0f261e44307861f12820adc1fe874d0eb6281408d8413095a12ac09c81bf0ada151c11482810e65023e32a800d00b21bd402d80cf1d7e1ab41d3802f053a022c4a08621066e06a202dc98b0952023c2cd805b0caa003402c86f5053a250470d802f0d5e00240b388ba811f016c0458655001a016437a829d1282262c70d8969111a00bc00488bb074e1ab427684a901ca0cdc1a78ef50f161e4c29d85290fd20c14502859d0b3e29ac29a850d082603ec388408b8caa003402c826504b203ca02dc98b1c3600bc35780091176195400680590dea236c07284a909e614fc0ba805b028a2d9418383a704ca182449686ad00d30a9433e405b805e05d43ee84a90b360c9c0a2801b8caa003402c86f504ca0c8c00d402f9302195400680590dea00240178ebf0d2a232c1cf8908805f016c00480cf005e1a5446589b7063624f2017c06900b6033c32a800d005e0162034c69500123b72017c695136e00bc484405b80d2016c32a800d00b21bd434a8909132a03940458eeb087a356c40c88170f2a28141a5869116e1022e2068d690f3203944c184fd066a09f43c587930f221e8c50289e716e23a5c641816f0d121a34475848d128204d42d74069801238ea02dc0091c7600ce1cf8980801300242f6808b06a6195400680590dea3afc1958d2509da07ec019805b039e01a434a80cd065101a625f832b04a6061403284770882093c232405b80121bd475f81fb065617b4045835300b60fe40a3809915260a3202dc0090dea3afc0fd832b0bda022c1a982e505d20a340d240338a621abc35f8be10d8a262c42d87e1166a00cc32b81e504b100b630f84110a7638042d740098caa0ce401689410d2a0024045805b139e0e6202dc655132a0ca4484832516d60edc1d381a500a301443c5402d8d2a0444004808b053a002c19a8b6b0f26281408581e9132900a61db86bb00b5002632a814b03f6022c1a982010d5a0e9c094852d07f600241518bdd00060de414e838b0a32277c2aa824f17cd002632a81fb0d5a04a429683a104020fec0a183a7075e17440458353008e)) (q (ReplayFast.packedGroup 6 0x103427f8351003304cc3c98791140a279c00c85ae807700ac100803b072e018a01dc04b068e002401d4063805600e41ab81310da20fec027866f0239012e098803906ae00ac1008009059e10fc0848379075a0a8c28e804b007701ac4da803b1325012e1cb818f0ac2020a01dc0eb020a287412f40398012038409880090072174470a803b065619f44c9826115921754289403b801200e408c8906807300e4025803b00d50176313851503e21092028c20107f5012e0988213072e34e201dc039001203ac01d804b004e241c49d8513066a02a2025c627001203ac06988a312fe17d402889410d760cdc500878b0f261e443d18a0513ce0174346859b0b3e145413c837106ea0ee41dd815b02b2018c264853d02e615ec2a7804b0e1d018e20884130a99017618284b30b5900ee01d894100a30e2c04740458f161e8c137403b866e00240758011132500e609880091c2a2b2412584a11d4e0e2c0358941066e00e4100850b132613b4075801080730024098824b09420e2c4a08337059e3a9c035844f114625fc2df80dd069e1e2c3c987910f461d3450289e7190a00e407186bd017e15041db83b9077624ec2878cdd004d00e600488be805700240704023920e008600481e2803b013c29640198d1a16942634011881a0d3c15b87930d1a281475b4003801a00440018e3700121a544e486af1ade078a001c009002200344b180bb00d61a544e481f300da00743568003003200841fd83f907122f742f883e0804300340048963017601ac34a89c9003a1ab42e881f304e602c405c82470376054c1bc80d10a420df200cc00d001200444b18003017601ac07786951392007435681f300da008c010821d03760aec16d82d905ba0b5c592821712720064080802b07ba13840a64021802200240068963017601ac34a89c9003a07cc03682590205000e00680090022258c05d806b0d2a27240f9806d026a0084001800b04b20c8407d4003802200340048963017601ac0f98695139200743568021004601b418e800d001200444b180bb00d607cc34a89c9003a04d40018021029a129c21f856e80470034004896307f60fe412c80d7048e24e45b5879113ce26442068b1480430044006800912c602ec0358695139204d44d9801d03e6023400180b3017226440a983fb081a034412c803904bd0076284813503f5005e21d877a80231a5400680d3003a014435786131e0e215442d885d13e228e440987630022166c2e9863d1d3e2bcc01d8c8b185a2b0c330855f02be125c1854011803a014430986af1e0e217c404885b10261f8442a8a39001e14c40698011002e1744221812f111a262c49882af19da156c21a80410e0a028a00bc01d00a21abc00786131e0e2154008819713150046008801d00a2184c3578f0710c21e5442a8a39001e034c00484cd0a12008407383e50d5a373c4968335002e22cc035401787ca0af4042801701de0e8433586dd0c7211aa010c01d00a2184c3578f0710c21e5400785310a12184c47c85e106fa15dc08d4011803a014430986af1e0e216c40988610f2a003c24d805d0022008c006802111e5008e446811b11f2358c011894080230074028805d001e2f8413b86130d5e3c1c42d8813093621843ca8855147214c4069800901ce0f943568dcf111a24b419a834f01a203b406c84bb002202442cf80450e0a0b0c122856907b60c0424b86390cc901760078be11315014600e805100ba24240c1899480bb017430b83e5132a13ec248840d0bbe303c14a88170c721f1c2178419078d017630b863d052a2652028c00d12ce260c453801d01a6014402e859b0ba618f406780a719a2265409484fb0922103422383030c12182c30a80f30092018c21c88310f821f0c1038a3913c62044108808901eb3ae42b640f3857a001c06980f3043609b411283df1c5a0acc40e8e0d13c62cd2079c2bd000e20c410c82c507be08f415984bf097a096407a40cf8a1204a2053c00d12ce0af40428007127a1ab405389b7019e09d4129822502fa25041db81ea819f0ebc2748303028204f408b8831097a086411e81c080bb00344b38007127a0af41f28085132a033427d8491081a177c4db850900ba012403284390f821f0c51c89e3166a01ac077819910622504283846a80bb0af4042819104ea0914083883080a324244c188a7003a2654245881d00a224f417580b480a3007445389831212265424587c30bc2103427d8491085e10644338839100a00344b380d300a20c440944051892210e402b800d024a01444a084e7194e31fc02e405183ae014475a40b589161f0c2f084fb081a124421c8057085e219c4028799016a190431d80cf0a4a1ce42b58a48819f034c0d3812b1b7502d624587c30bc213ec20684910872219c41c879901a60a546ce82110c16185412b828f077e23c202ec55b03850076006800903f602d400e896704020434356800b1282017448485f1019e01ac70680f302070fd40a1826a819f265420683370ba2260c06980eb056e2804346859f0b3a1e2c3c987970f46281412f84c9136e14f429583e1087624f43bd826f16360a0a02ec00d003a259c05a810d0016250419b81fb0d5a174410082bd07ca0fec4ca859b1c1a103407582b6800b17e4002401d816a07ec02e810d0d5a002c4a0801d021a002c0fd86ad0402) (ReplayFast.packedGroup 6 0x54c078824107b9005600a8993003a185c15488190eea0bec2cd880f13e2007c32a80b3102620ec31e866308563b7a00ac9cb003a185c4c982a9101e27c471c81870466241c0068115102620ec6f1809710321e5451c87a30d32166c31e88a312fe0cd40b1813f12821aec00a83b7060a0dcc07f80eb01da1b9425581a10e0d013e2cd863d067a1aec34e87a313e228e4027837316a21b942558157083a03542b2405389fa04947a388a312fe007430b818702c61e2c3c987910f2e28e43a68a0513ce1d8c64185ab0216136c2a586870ad1013e35d81ae804b08940124023823e1bbc111401d8046013c31086af003a000c029401d809e1abc3108023003a014e067821513ba216c534401d801a0c244e38023009e017403486af0d7e007409e833500a500761068223003a0f0c0a040698a7218840758d751325017603e804e80a718840758a0914d1013e0b38695138e00e4011800d0612010c2ff89928047013c011825500ba014c0344075821a07ec35640698006033a02ec04f0046003418489c700e204f402e820d0186188403a87910f02039c4a083c3025601a405782ed02c9039e19b805a80eb2bd40a2894080bb08fc4c9404f82ce01744e3804f0071017634a8166809f017409e800d0612059c08f802301ba02fc4e386ef0086088c2eb80cf09fa31cc208841300ea0f0c1bf804f01cd01d62cd894115ea0cdc4a3878b0c2204b40ed830480bb059c34a802306a60034184811f138e1bbc02180fd045e04bc02e8117074201d208bc3f706fe013e08b804e8047008c0b3802100fb01c40c340238042003418481e300460cac01380390dde047c03e814a81cf1bbc08f83f706fe046408d80e70da100f606988f1163600f411381430b5627ac208859d002d03f649d80fd1191049e29980eb0bae27940938c590f161e4c3c8803f0f2e281438d89e701d2068a0b5c111057a01f2071c4fd0ba6166c4f287930f222cec50289e702de320c64380e318b614320b3c9cb001227220b2c2e30701052e32a800901c204f400c81631e8e052c6934163830e3d1c4f241618006061a0afcac504a503c607886d681f31ce43dd857501f1057620684fb0fce206400880ed0365056603d8826827b24ec0048938819704dc04780cb0279026e15e832280d3030c09583f680c705dc0aa838080a70024582879113ce188407d80530d1e01a202dc99300c60562029c62106921e444f3849b00b603ec1a4879113ce18845dd8333190a16c438d80e5013614a420988f90a8a014c39482a082b310340a1414d80c60e3c07041478bc2285c4e4411580b2259202dc06300b6078a00ec223003a050408a8aa6828b04ac558411d8222047209ac11b028a04f402382ad070100ee1ab8201007504ce09b814680d70b7c2828080809b04bc047814900d6013450c40af822e030c057411d85be04d4098826b038d02061f983f50582133a018c2b5056600c404040b3938e177c4c9406d866e0cd44a882851279019e03280c880bb2504036893a8087010c0a6805d00121bbc01c8655120e019c00c80b301d6280c5994019866a0cac01c800909f610343778091023e006403e8f468033182400c89e4812303ac1c1405d829a010c031800900721bbc04880b3023a13ec1cf8b35081a08c402e88c8823b1bbc04880eb0167047c02686d08123182404880d100123d1c20680eb025e16c408f804d103204e43ca811b0631024630480390dde002420684fb073e04cc6ba88c913ca14cc49d811f044501f609783fa8087195407086ef023a189c01c8441080602442e88513001225fc4518907073e10340a584fb091623243b787c300862cbc3f3805d8fc61e544f389e50b5a24ec0598222808700e427d840d0c4e100c28986ef0caa0f5c07580d9023e088c021805d08322ff421784870cf20bb4027825b032a01f20a6c65501c1047632a80e100122b2401c86ef0c5a37e408f811d0da1052e2908533028f047c368414580f204f20a1cad30b6101660a1895700b21a5427f80e512ce1abc11d4143800622d20a0c16d055502060b6808080d70624035413d831e01aa09cc18d00d504de109806a826b079c035407980f201aa03dc07b00d503c6078806a826307dc035412f83e601aa095c38900d5047e1cb806a80ff01fc035411d8aa201aa08dc16500d504660bf806a822f0584035410982c601aa014c33d0051041e220829682070af414340fd873e03f2080c4ab041d03ee38081e281e7094417c40ef800e3ab2073c0091c2902b6056831481c3264c004899081bb228c004889e819f232400488c6817f25fc004897a81671a3434783971d8601aa058c30f05361e1a046c99300c610345a0825a80ef0234168807704360ac2054c28908020212053c46308b5028e06986b5066e32aa028c32b041a014200dc20b00360dca048c1b10ce5012e29885210a7e012c035408f832601aa041cb3910ee19b2036c30d16d5018e7898009023101362a4806a809707240fa804c802f0dc41b9828302b6005a015c02b0096100c03680471282018c022406d85460cbc33c4045808a2bd2031c2790c0d012e004820d01c100ee1ac81b48073002432a803906ae00ec2df804b1282323c3c587910f4628e44f38993073e356c08f8066809704c401c835700560e2c3688609007616fc0048f471326))) (q (q (ReplayFast.packedGroup 6 0xa0a018c0df139604346b386ad132a097c3a2401d802a003408a81ef099e080c1358035045a007412580490d9e00c2024c00d022a025c00a822d05c2020200ec00d022a005401a803903c608b4161810f0c12013402485df0039013634a81868093323c3c889e701a60cdc35d878b19561e8c3cb83b7065a0dcc0ad803f01b6152c3b2403f876e0aa402740359212272c6b3899500ea03bc49e4027812e09a200fcc3d07a5005e1048016803704341244019812e048a007c07f159100060038001001a045400780210c26060413d400f800e1abc0008187119214c434e84fd0032184c783885510be28e440480411192184c783885f101234ac27e885b0fc221743b1881310aa1e5c451897f1e8e0cd40b78c83001e136c0e94019800223240c388a312fe001c7a3801b081a006200dc0070002232427e8f4708e21f9c3ca8162803313f434e85310d5e060477d860f0f32219c00c83bd00bd006634e8411002313f429886af013e3bec3a3880510ce018422f400f89fa003c54f8470801f169c0c04007994200040068115000e00840078695119601b427e80e5132a014c008400f800e008400680010d2a232c00784e51329003e00a88cb01ca13f44c188a70c7a174c08a8111132a1034248844702521854305801f127a006c007894103aa3aa416981310911003e0698337001e31fc6538018803701540ec801a803f039427e8335003d001e00681150002061c4e588c909fa001c02181e31326177c07283350021007e2ef8010803704ec3a58438801f21bc3ca8c10800f000446484fd1396009c0c388a312fe001c0f185d3001e1034072833518a20bf43ca815c803308442a7400f9396001c0f180010c7a23240c388a312fe03940714007801a045400080270dde052a000c05d00060004357801501a6003408a88a3030e14c419a8007132613ec007840d03c602a42008be117b22ebc3598cc3136a215442d87c3100a219c25687a30fc2010459a8b2f022204bc06882d307422e6c36e85570c7211ac4138113029208dc2758049008e10644a084310926006a003c53113262f6442d88131ab500066508019001a045400a82bd130a007c20680010042014c1f284910d2a02140b080cd136e142400380eb0a662cd469787e10092201c01f8585106206f406440078a12005415e83e5010a1a540038111025e0fc401a8419085e1f0451c804d12820c5c02380671061013614882050c72155c2358bcb106100064c2840d0032007c006811512fe061c4e5804303c602cc24880010a662cd43f187e10e7a1d8c403842f0902292429385850afe10840ce80f8800312440068115008602cc00a822d081a0af409783f1074201344a080010d7626d423d8ab300ca21b40248ddc809b04bc18b8047078a03c403c8103014e023a000c015057a08b409783f10742124402180b3114625fc20680d31282013402484390f821f0c3d18a3913c6204463f820502a2329c0448069000206ca034c6bb002a0ddc598404d825e08b401f80f102920134089815880cb04bc0a980f1007f09041624019930a0ebc2ea859b001a045400f80d3081a006401084910c7a111c6d786150c1600fc1ff869502c204a4284830300ca14cc59a87dd0fc227c440382350902306c2bf40658c7a12442238609002a0af4088812f07e20e840328941008e01e403b82cb106101962cd840d01a6175431e84911b5e0ffc01f84470c16185435d81eb052208cc43389e310220d1408080f4806b14241818015010a20c410c80bd1bee221c2744019930a10342ea859b001a045400a801f030e272c00c81e30762124401a8c4f166900d61168007057a04bc1f8815f0092019421c80470f82250451c8e50803300540068115045a0af400c82cf0dde00d4083816b05e6048c0fe83b5006101760018906803f13ec4c2401d80a6264a00ac01d002a007c2f082f6802b005400f8069073e021a00fc01f0d5e0074739807100ba177c17b405d801a045447c892d050a03dc4a0401f803a003408a801500a6185c00f805d021a01f44848995127a001c21e85cd1732039427f86910021007e00a800d022a007419a805d130201f44848c0f101e20644f8879500ea0f94459801e80eb043403a86ad0b9a0c6c3a2401f801a04540618015021a034c00e83af16a61d144db84e30aae0a2c258858307f60e84095879f003d021e00185cc80bb01a403e801d09220f640068115002a014c30b8983121203342068c0f052a13ec40b88130c8218ec3e38a05101220ec2178101035a017203ec695002901a64c0801480a7177c4c0401f803a185c31e8e4114761b9200ac01d1326021c4c9801d003e303c40c8795002a272c1cf85cd020a264c00e8183001a04541008097023e014c49d8ab107ea0fec06b80b90156032a029c993003a060c09b800d022a047c60788190f2a025c32a82550be60bec30b89e501a202340478225015a0bbc1e9401f9396007c0068115012e061c4838993003a303c19a880f10321e8c3ca8163040204fc4a086bb076e0d3c1b980d101d6055408f81370271007e4c984fb003a12440c38015081a1954059897f001a045430b8053181e0cd44648295102e204c048812f0c72190431d87c7140a202441d842f087204040d684190092007c23d84cd00bb108439c87b90abe33042a0401f920e) (ReplayFast.packedGroup 5 0x22c49d833504a2080448380f300320b4c4e580470d5e1ea403c80bd02d203c417f8012801f0054002800d022a08044a08017001e24ec08e8027003605c44e5400f802a003408a8017022200144a0801d066e1aec4bf8201076e007c4e58af5008a00bc3c5879113ba09e43cb87a313ce216c567802d1c16006c4e3826507ee00a436486090aba00ac15a8511001d00a64a0801f1396007457a89dd10b61e444f3802d0f161e5c56787a3076e005c19b86bb12fe14a42ae805a803f00540068115002e250400e8255000a00e404b8133038a0afc01d89b5095200a42f9806f0846007a00bc015000a250400e800d022a080407583190f161e4c3c887970f4628144f380171276009c4e580218a7e0c7c0a64017803a0054002833712fe00341db8017007a272c0268039017500764bf8015000a003408a8201030e241c00c89cb002e04440288f3704cd005e075866d0a7e1e2c50587a30c1e187c00b4005801a008408a810d002a001400e80c301e5007600a800d022a0014010810d023a002400e814f0692277442d8e0b01f6033a010c4b70039004e047813900f6042408d8013104d00762e68015001a045400280c302220074086802100663a92010c2bd07f5007600a800d022a001406181111396025c09b813307ea0714610826b07f500160068115002a0014128801d006200d40048099004223bc18f8938806b00c400e853f001a045400a800504a223240c3893b01be0f0c18f801b138e0d4405280730f2607340de875b00c500c60f6801c80430434035401d8b9a00540068115000a007401982511396025c1918081012603ca00ec00d022a005400e80991d49007600a800d022a241c4e58097013500164a0801d000a0c7c067839f01c100164a0801d0d76003408a80150b9a034c18c83370f161e4c3c887a3195628144f38005185e08b401c8097028e050c2d584110b3a005c0104005802a003408a839f0c1226541168039012e043c0a3852101d20014010c695001a045400a806b1275001606983370d7632ac3d18797002a020c58880c7163609bc1138004803b007429f80eb1402282c3c586130c1e187c3d180a30042005c0c3401d8d76003408a80150b9a037c0698337191e1e2c3c987910f2e1e8c6558a0513ce0074018803903c600d42908d2d0092020c1378b11059a0824026803f0472104c062404d8c2a182c00b4049812e08b416f801911dd005e19b86bb002a0edc041826f059a005a01ac03903c600540068115045a323c3c889e701a60cdc35d878b19561e8c3cb810f009a18241db808304de0cb4588803f059a082406d82390eca104c52e85af0b3a)) (q (ReplayFast.packedGroup 4 0x40038015139608b4451897f001624ec18980231282271c19b85e1001e148c297801113b2204439a834d01b20302008c0d3000a1dbc4338ca718fe00441f883a101ae02542024011802a0bb413580251be5003e0028001000e232400681151396002c49d8023138e178400a831312821aec06988a312fe264c27d840d0922122c3e1880510ce10e40208585194e015c0ef400b9192003408a812f002a034c0028001000e272c11683350016271c13282cf00861bbc6a8859b0bae08bc1fb85f5074200dc5e987990f3a204438d876118aa16b412e894f08220274058400b800a0004003897f0013228c4c980050916090c05a4001801a001400a86af0a62000425b800900b2034c007812109fa0284072839f013e06044a08efb017e0374005860f04a21e6440288670022311c2ad8559136615042b88585037a004c09e83c305a9004e2a9822b11e1003e002800f04fe033a007c003096d002e00286af0c3e348a000c001000b002c001800480170054002800d022a08040078013002e00644e586af0096002c00d81dd043d002e00a800d022a0014005800e8033094404b8137026604d40e24017802a0014009800d022a003c045893b01d627943c98791140a279c0108015000a003408a800f1396025c0054013802a00140068115001e) (ReplayFast.packedGroup 2 0x12000c34a8005000230bc003400380121a5400480010006232a004c0050002001c41b8015001603ac0028533000223244e5800d022a002418980b71281002600089cb000a001c005897f1276003408a8127008600244e3400b9192003408a812f000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2266530 : (runProg 6 (evenMask 217) (s2266530,get4 s2266530 0) p2266530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h18 h26 h28 h30 h42 h50 h60 h63 h64 h92 h100 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2266530 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,(R u37 (R u1 Z1677 1) 37),Z2722⟩,⟨⟨(R Z295 u69 69),Z3905,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1034,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1198,Z2241,Z3317⟩,⟨⟨Z685,(R Z4098 u60 60),Z685,Z685⟩,(R Z1497 u125 125),(R Z2458 u64 64),Z3531⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3789,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z915 u90 90) u114 114),Z1791,(R u50 Z2771 50)⟩,⟨⟨(R u7 Z342 7),Z3932,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1102 u18 18) u30 30),Z2057,(R u57 Z3014 57)⟩,⟨⟨Z541,(R Z4014 u60 60),Z541,Z541⟩,Z1221,Z2329,Z3339⟩,⟨⟨(R u7 Z720 7),Z4123,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1553,(R u57 Z2499 57),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u101 Z1892 101),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z395 1),Z3952,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1128,(R u42 Z2135 42),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z577,Z4051,Z577,Z577⟩,(R u57 Z1251 57),Z2349,Z3425⟩,⟨⟨Z761,Z4158,Z761,Z761⟩,Z1574,Z2620,Z3652⟩⟩,⟨⟨⟨Z179,Z3879,Z179,Z179⟩,(R (R Z996 u18 18) u28 28),Z1931,(R Z2881 u64 64)⟩,⟨⟨(R u26 Z454 26),Z3972,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1169 71),Z2214,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z628,Z4074,Z628,Z628⟩,Z1384,(R u63 Z2394 63),Z3477⟩,⟨Z780,(R (R Z1630 u30 30) u64 64),(R u50 Z2660 50),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z823 1),(R u42 Z1723 42),Z2753⟩,⟨⟨(R u7 Z314 7),Z3909,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1051,Z2022,(R u57 Z2924 57)⟩,⟨⟨Z514,Z3997,Z514,Z514⟩,Z1202,Z2259,Z3322⟩,⟨⟨Z699,(R Z4104 u100 100),Z699,Z699⟩,Z1529,Z2472,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,Z1822,Z2783⟩,⟨⟨(R u71 Z362 71),Z3936,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u57 (R u42 Z2067 42) 57),(R u122 Z3092 122)⟩,⟨⟨Z551,Z4036,Z551,Z551⟩,Z1225,(R u42 Z2335 42),Z3372⟩,⟨⟨(R u71 Z733 71),(R Z4127 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,(R (R u50 Z2562 50) u58 58),Z3610⟩⟩,⟨⟨⟨Z141,Z3839,Z141,Z141⟩,Z956,(R u101 Z1899 101),Z2833⟩,⟨⟨(R u65 Z415 65),(R Z3957 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),(R (R u42 Z2142 42) u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z593 u92 92),Z4058,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z2365,Z3434⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1584,(R Z2643 u113 113),Z3658⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3883,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1002,(R u101 Z1936 101),(R Z2885 u64 64)⟩,⟨⟨(R u42 Z458 42),(R Z3977 u60 60),(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1175 71),(R (R Z2220 u105 105) u123 123),Z3302⟩,⟨⟨(R Z647 u69 69),(R Z4079 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2412,Z3503⟩,⟨Z788,Z1636,Z2680,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z840 65),(R u50 (R u42 Z1729 42) 50),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1060,Z2028,(R u57 Z2928 57)⟩,⟨⟨Z522,Z4004,Z522,Z522⟩,Z1209,Z2276,Z3327⟩,⟨⟨Z703,(R Z4110 u100 100),Z703,Z703⟩,Z1536,Z2483,Z3568⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z928,Z1840,Z2795⟩,⟨⟨(R u71 Z366 71),Z3943,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1119,(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨(R Z567 u28 28),Z4040,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1231,(R u42 Z2341 42),Z3384⟩,⟨⟨(R u71 Z742 71),Z4142,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u63 Z1563 63),(R (R u50 (R Z2567 u18 18) 50) u58 58),Z3616⟩⟩,⟨⟨⟨Z157,Z3866,Z157,Z157⟩,Z966,(R u37 Z1906 37),(R Z2857 u127 127)⟩,⟨⟨Z440,Z3963,Z440,Z440⟩,(R u7 Z1146 7),Z2188,(R Z3208 u125 125)⟩,⟨⟨(R Z597 u92 92),Z4063,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z2375,Z3443⟩,⟨Z772,(R Z1603 u127 127),Z2647,Z3666⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3895,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,(R u101 Z1941 101),Z2904⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,Z1187,(R u42 Z2225 42),Z3306⟩,⟨⟨Z656,Z4088,Z656,Z656⟩,(R Z1469 u30 30),Z2435,Z3510⟩,⟨Z795,(R Z1653 u92 92),(R (R Z2696 u100 100) u114 114),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3783,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,Z1765,Z2767⟩,⟨⟨(R u7 Z338 7),Z3926,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1076,Z2033,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,Z1215,(R u101 Z2304 101),Z3334⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1546,Z2487,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z940,Z1844,Z2806⟩,⟨⟨(R u71 Z370 71),Z3947,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,(R u42 Z2124 42),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4046,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u57 (R u26 Z1244 26) 57),Z2345,Z3390⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u63 Z1568 63),Z2615,Z3644⟩⟩,⟨⟨⟨Z161,Z3875,Z161,Z161⟩,Z980,(R u37 Z1910 37),Z2863⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z3967,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u71 Z1161 71),Z2195,(R u63 Z3231 63)⟩,⟨⟨Z605,Z4068,Z605,Z605⟩,(R Z1364 u28 28),(R u63 Z2385 63),Z3454⟩,⟨Z776,Z1614,Z2653,Z3689⟩⟩,⟨⟨⟨Z287,Z3899,Z287,Z287⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2909⟩,⟨⟨Z496,(R Z3987 u100 100),Z496,Z496⟩,Z1194,Z2232,Z3310⟩,⟨⟨(R Z677 u30 30),Z4094,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1487,Z2444,Z3521⟩,⟨Z799,(R Z1657 u92 92),(R u37 Z2710 37),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R Z296 u69 69),Z3906,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z505,Z3994,Z505,Z505⟩,Z1199,(R Z2248 u60 60),Z3318⟩,⟨⟨Z691,Z4099,Z691,Z691⟩,(R (R Z1498 u89 89) u125 125),(R Z2460 u64 64),Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z916 u90 90) u114 114),(R Z1813 u100 100),(R u50 Z2772 50)⟩,⟨⟨(R u7 Z343 7),(R Z3933 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,(R Z2058 u100 100),(R u57 Z3015 57)⟩,⟨⟨Z545,Z4015,Z545,Z545⟩,Z1222,(R u42 Z2330 42),Z3351⟩,⟨⟨(R u7 Z722 7),Z4124,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1555,(R u57 Z2503 57),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3832,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,(R u101 Z1895 101),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z398 1),Z3953,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1129,(R (R u42 Z2138 42) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z579,(R Z4053 u100 100),Z579,Z579⟩,(R u57 Z1253 57),Z2353,Z3427⟩,⟨⟨Z762,(R Z4159 u60 60),Z762,Z762⟩,Z1580,Z2630,Z3653⟩⟩,⟨⟨⟨Z181,Z3880,Z181,Z181⟩,Z997,(R u101 Z1933 101),Z2882⟩,⟨⟨(R u42 Z455 42),Z3973,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z631,Z4075,Z631,Z631⟩,(R (R Z1388 u89 89) u92 92),(R u63 Z2401 63),Z3483⟩,⟨Z782,(R (R Z1631 u28 28) u64 64),(R u50 Z2663 50),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),(R u50 Z1724 50),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3910,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,Z2023,(R u57 Z2925 57)⟩,⟨⟨Z515,Z4000,Z515,Z515⟩,Z1203,Z2268,Z3323⟩,⟨⟨Z700,(R Z4106 u100 100),Z700,Z700⟩,Z1530,Z2475,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1825,Z2788⟩,⟨⟨(R u71 Z363 71),Z3939,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1111,(R u57 (R u42 Z2070 42) 57),Z3095⟩,⟨⟨Z557,Z4037,Z557,Z557⟩,Z1226,(R u42 Z2336 42),Z3373⟩,⟨⟨(R u71 Z736 71),Z4128,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1559,(R (R u50 (R Z2563 u18 18) 50) u58 58),Z3613⟩⟩,⟨⟨⟨Z153,Z3841,Z153,Z153⟩,Z958,(R u101 Z1901 101),Z2839⟩,⟨⟨(R u65 Z418 65),Z3958,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R (R u42 Z2143 42) u58 58),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z594,Z4060,Z594,Z594⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2369,Z3436⟩,⟨⟨Z769,(R Z4165 u60 60),Z769,Z769⟩,Z1585,(R (R Z2644 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,Z1015,(R u101 Z1937 101),Z2887⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z3978,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,Z1177,(R (R Z2222 u105 105) u123 123),Z3303⟩,⟨⟨(R Z651 u69 69),(R Z4080 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1392 u92 92) u123 123),Z2415,Z3506⟩,⟨Z790,Z1641,Z2682,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),(R u50 (R u42 Z1732 42) 50),(R u50 Z2764 50)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,Z2029,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z523,(R Z4005 u100 100),Z523,Z523⟩,Z1210,(R u37 Z2278 37),Z3328⟩,⟨⟨Z704,(R (R Z4111 u60 60) u100 100),Z704,Z704⟩,Z1540,Z2484,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,Z1841,Z2799⟩,⟨⟨(R u71 Z367 71),Z3944,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,(R u42 Z2119 42),(R u57 Z3111 57)⟩,⟨⟨Z568,Z4042,Z568,Z568⟩,Z1233,(R u42 Z2342 42),Z3385⟩,⟨⟨(R u71 Z745 71),Z4143,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1564,Z2594,Z3617⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,Z969,(R u37 Z1907 37),(R Z2858 u127 127)⟩,⟨⟨(R u26 Z443 26),Z3964,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1148 7),Z2191,(R u63 Z3225 63)⟩,⟨⟨(R Z598 u92 92),Z4065,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1341,(R Z2376 u106 106),Z3445⟩,⟨Z773,(R Z1604 u127 127),(R u50 Z2648 50),Z3668⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3896,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1020 u92 92),Z1957,Z2906⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3984,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1189,(R u42 Z2227 42),Z3307⟩,⟨⟨Z661,Z4089,Z661,Z661⟩,(R Z1470 u30 30),Z2437,Z3512⟩,⟨Z796,(R Z1654 u92 92),(R (R Z2699 u100 100) u114 114),Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3784,Z35,Z35⟩,Z902,Z1773,Z2768⟩,⟨⟨(R u7 Z339 7),Z3929,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1097 u18 18) u30 30),Z2034,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z531,Z4010,Z531,Z531⟩,Z1217,(R u101 Z2311 101),Z3335⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1547 u90 90),(R u57 (R u50 Z2490 50) 57),Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z943,(R u37 (R Z1888 u5 5) 37),(R u63 Z2808 63)⟩,⟨⟨Z386,(R Z3948 u100 100),Z386,Z386⟩,Z1125,(R u42 Z2126 42),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z572 u28 28),(R Z4047 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2346 42),Z3401⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u63 Z1569 63),Z2616,Z3645⟩⟩,⟨⟨⟨Z163,Z3876,Z163,Z163⟩,(R (R Z992 u18 18) u28 28),(R u37 Z1911 37),Z2866⟩,⟨⟨Z451,(R Z3968 u100 100),Z451,Z451⟩,(R u71 Z1163 71),Z2196,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z609,Z4069,Z609,Z609⟩,(R Z1365 u28 28),(R u63 Z2388 63),Z3456⟩,⟨Z777,(R (R Z1627 u28 28) u30 30),Z2654,Z3696⟩⟩,⟨⟨⟨Z290,Z3900,Z290,Z290⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z2910⟩,⟨⟨Z497,Z3988,Z497,Z497⟩,Z1195,(R u42 Z2234 42),(R Z3311 u127 127)⟩,⟨⟨(R Z678 u30 30),Z4095,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1494 u89 89),Z2450,Z3524⟩,⟨Z800,(R Z1658 u92 92),(R u37 Z2712 37),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R Z298 u69 69),Z3907,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1047 u5 5),(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z509,Z3995,Z509,Z509⟩,Z1200,Z2255,Z3319⟩,⟨⟨Z695,Z4100,Z695,Z695⟩,(R (R Z1499 u89 89) u125 125),(R Z2461 u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3792,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R Z1814 u100 100),Z2777⟩,⟨⟨(R u7 Z344 7),(R Z3934 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,(R Z2059 u100 100),(R u122 Z3089 122)⟩,⟨⟨Z546,Z4034,Z546,Z546⟩,Z1223,Z2332,Z3352⟩,⟨⟨(R u7 Z723 7),Z4125,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1556,(R u50 Z2544 50),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,(R u101 Z1896 101),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z401 1),Z3955,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1132 7),(R (R u42 Z2140 42) u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z581,Z4054,Z581,Z581⟩,(R u57 Z1254 57),Z2358,Z3432⟩,⟨⟨Z764,Z4160,Z764,Z764⟩,Z1581,(R (R Z2641 u113 113) u123 123),Z3654⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,Z999,(R u101 Z1934 101),(R Z2883 u64 64)⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z3975,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u71 Z1172 71),(R Z2218 u105 105),(R u63 Z3237 63)⟩,⟨⟨Z635,(R Z4076 u60 60),Z635,Z635⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2404,Z3500⟩,⟨Z785,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2666,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z830 1),(R u50 (R u42 Z1726 42) 50),Z2755⟩,⟨⟨(R u71 Z320 71),(R Z3915 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,Z2025,(R u57 Z2926 57)⟩,⟨⟨Z518,Z4001,Z518,Z518⟩,Z1205,(R (R Z2270 u100 100) u106 106),Z3324⟩,⟨⟨Z701,(R Z4107 u100 100),Z701,Z701⟩,Z1534,Z2479,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,Z1830,Z2793⟩,⟨⟨(R u71 Z364 71),Z3940,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,(R u57 (R u42 Z2074 42) 57),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z559,(R Z4038 u100 100),Z559,Z559⟩,Z1227,Z2339,Z3378⟩,⟨⟨(R u71 Z739 71),Z4129,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u63 Z1560 63),(R (R u50 (R Z2565 u18 18) 50) u58 58),Z3614⟩⟩,⟨⟨⟨Z155,Z3854,Z155,Z155⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z424 65),Z3960,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1141 7),Z2170,(R u122 Z3195 122)⟩,⟨⟨(R Z595 u92 92),Z4061,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z2370,Z3437⟩,⟨Z770,Z1590,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨Z264,Z3885,Z264,Z264⟩,(R Z1017 u92 92),(R u101 Z1939 101),Z2894⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z3980,(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,Z1182,Z2223,Z3304⟩,⟨⟨Z652,Z4082,Z652,Z652⟩,(R (R Z1393 u89 89) u123 123),(R Z2432 u127 127),Z3508⟩,⟨Z791,Z1642,Z2691,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R (R (R Z1759 u100 100) u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,Z1067,Z2030,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z525,Z4006,Z525,Z525⟩,Z1212,(R u37 Z2291 37),Z3331⟩,⟨⟨Z705,(R Z4112 u100 100),Z705,Z705⟩,Z1541,Z2485,Z3570⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,Z935,Z1842,(R Z2800 u114 114)⟩,⟨⟨(R u71 Z368 71),Z3945,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u42 Z2121 42),(R u57 Z3112 57)⟩,⟨⟨(R Z569 u28 28),Z4043,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u57 (R u26 Z1239 26) 57),Z2343,Z3386⟩,⟨⟨(R u71 Z746 71),(R Z4144 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1565,Z2607,Z3619⟩⟩,⟨⟨⟨Z159,Z3873,Z159,Z159⟩,Z970,(R u37 Z1908 37),Z2859⟩,⟨⟨(R u42 Z444 42),Z3965,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1149 7),Z2193,(R u63 Z3227 63)⟩,⟨⟨Z599,Z4066,Z599,Z599⟩,Z1358,(R Z2380 u106 106),Z3446⟩,⟨Z774,(R Z1605 u127 127),(R u50 Z2650 50),Z3670⟩⟩,⟨⟨⟨Z284,Z3897,Z284,Z284⟩,(R Z1021 u92 92),Z1958,Z2907⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3985,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1191,Z2228,Z3308⟩,⟨⟨(R Z673 u30 30),Z4090,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1472 u30 30),Z2439,Z3515⟩,⟨Z797,(R Z1655 u92 92),Z2700,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3786,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z912 u90 90) u114 114),Z1787,Z2769⟩,⟨⟨(R u7 Z340 7),Z3930,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1098 u18 18) u30 30),Z2051,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z535,Z4012,Z535,Z535⟩,Z1219,(R u101 Z2317 101),Z3337⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1551 u90 90),(R u57 (R u50 Z2493 50) 57),Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z944,(R u101 Z1889 101),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z389 1),Z3949,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1126,(R u42 Z2130 42),(R u57 Z3124 57)⟩,⟨⟨Z574,Z4048,Z574,Z574⟩,(R u57 Z1248 57),(R u42 Z2347 42),Z3408⟩,⟨⟨Z758,(R Z4150 u60 60),Z758,Z758⟩,(R u63 Z1571 63),Z2618,Z3647⟩⟩,⟨⟨⟨Z164,Z3877,Z164,Z164⟩,(R (R Z994 u18 18) u28 28),(R u37 Z1912 37),Z2869⟩,⟨⟨(R u26 Z452 26),Z3969,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1165 71),Z2201,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4071,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1366 u28 28),Z2389,Z3458⟩,⟨Z778,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2657,Z3707⟩⟩,⟨⟨⟨Z291,Z3901,Z291,Z291⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z2911⟩,⟨⟨Z499,Z3989,Z499,Z499⟩,Z1196,(R u42 Z2236 42),(R Z3314 u127 127)⟩,⟨⟨Z680,Z4096,Z680,Z680⟩,(R (R Z1495 u89 89) u125 125),Z2453,Z3525⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,Z811,(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z304 7),Z3908,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1049 u5 5),Z2011,(R u57 Z2923 57)⟩,⟨⟨Z512,(R Z3996 u60 60),Z512,Z512⟩,Z1201,Z2256,Z3321⟩,⟨⟨Z697,(R Z4103 u100 100),Z697,Z697⟩,Z1528,Z2462,Z3546⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3801,(R Z61 u18 18),(R Z61 u18 18)⟩,Z919,Z1819,Z2781⟩,⟨⟨(R u71 Z361 71),Z3935,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1107,(R Z2060 u100 100),(R u122 Z3090 122)⟩,⟨⟨Z547,Z4035,Z547,Z547⟩,Z1224,Z2333,Z3353⟩,⟨⟨(R u7 Z725 7),(R Z4126 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u63 Z1557 63),(R u50 Z2553 50),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,(R u101 Z1898 101),Z2829⟩,⟨⟨Z410,Z3956,Z410,Z410⟩,(R u7 Z1135 7),(R (R u42 Z2141 42) u58 58),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,(R (R (R u26 (R Z1309 u18 18) 26) u28 28) u30 30),Z2359,Z3433⟩,⟨⟨Z765,(R Z4162 u60 60),Z765,Z765⟩,Z1582,(R (R Z2642 u113 113) u123 123),Z3656⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1000,(R u101 Z1935 101),(R Z2884 u64 64)⟩,⟨⟨(R u26 Z457 26),Z3976,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1174 71),(R (R Z2219 u105 105) u123 123),Z3301⟩,⟨⟨Z644,Z4077,Z644,Z644⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2409,Z3501⟩,⟨Z787,Z1634,Z2678,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z833 u18 18),(R u50 Z1728 50),(R u50 Z2758 50)⟩,⟨⟨(R u71 Z321 71),(R Z3916 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1058,Z2026,(R u57 Z2927 57)⟩,⟨⟨Z519,Z4002,Z519,Z519⟩,Z1206,(R (R Z2271 u100 100) u106 106),Z3325⟩,⟨⟨Z702,(R Z4109 u100 100),Z702,Z702⟩,Z1535,Z2482,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,Z1839,Z2794⟩,⟨⟨(R u71 Z365 71),Z3941,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R u57 Z2076 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,Z1228,(R u42 Z2340 42),Z3382⟩,⟨⟨(R u71 Z740 71),Z4140,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u63 Z1562 63),(R (R u50 (R Z2566 u18 18) 50) u58 58),Z3615⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z964,Z1905,(R Z2856 u127 127)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3961,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1145 7),Z2177,(R u122 Z3201 122)⟩,⟨⟨(R Z596 u92 92),(R Z4062 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R u26 (R Z1313 u18 18) 26) u30 30) u58 58),Z2371,Z3439⟩,⟨Z771,Z1591,(R (R Z2646 u113 113) u123 123),Z3665⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3886,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1018 u92 92),(R u101 Z1940 101),Z2901⟩,⟨⟨Z467,Z3982,Z467,Z467⟩,Z1184,(R u42 Z2224 42),Z3305⟩,⟨⟨Z654,Z4087,Z654,Z654⟩,Z1447,(R Z2434 u127 127),Z3509⟩,⟨Z794,Z1652,(R (R Z2694 u100 100) u114 114),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3782,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z859 u89 89) u113 113),(R (R (R Z1762 u100 100) u106 106) u114 114),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z336 7),Z3925,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1075 u69 69),Z2031,(R u122 (R (R (R Z2998 u90 90) u106 106) u114 114) 122)⟩,⟨⟨Z526,Z4007,Z526,Z526⟩,Z1213,Z2299,Z3333⟩,⟨⟨(R u7 Z707 7),Z4116,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1542,Z2486,Z3572⟩⟩,⟨⟨⟨Z87,Z3826,Z87,Z87⟩,Z938,Z1843,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z369 71),Z3946,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R u42 Z2122 42),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R Z570 u28 28),Z4045,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u57 (R u26 Z1242 26) 57),Z2344,Z3388⟩,⟨⟨(R u71 Z748 71),Z4145,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u63 Z1566 63),Z2613,Z3620⟩⟩,⟨⟨⟨Z160,Z3874,Z160,Z160⟩,Z976,(R u37 Z1909 37),Z2862⟩,⟨⟨(R u26 Z446 26),Z3966,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1158 71),Z2194,(R u63 Z3230 63)⟩,⟨⟨Z602,(R Z4067 u100 100),Z602,Z602⟩,(R Z1363 u28 28),Z2382,Z3449⟩,⟨Z775,Z1606,(R u50 Z2651 50),Z3677⟩⟩,⟨⟨⟨Z285,Z3898,Z285,Z285⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),Z2908⟩,⟨⟨Z493,Z3986,Z493,Z493⟩,Z1193,Z2230,Z3309⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1473,Z2442,Z3519⟩,⟨Z798,Z1656,(R u37 Z2703 37),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3787,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z914 u90 90) u114 114),Z1788,(R u50 Z2770 50)⟩,⟨⟨(R u7 Z341 7),Z3931,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1101 u18 18) u30 30),Z2053,(R u57 Z3013 57)⟩,⟨⟨Z538,Z4013,Z538,Z538⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3338⟩,⟨⟨(R u7 Z716 7),Z4122,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1552 u90 90),(R u57 (R u50 Z2497 50) 57),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,(R u101 Z1891 101),Z2813⟩,⟨⟨(R u1 Z392 1),Z3950,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1127,(R u42 Z2132 42),Z3158⟩,⟨⟨Z576,Z4050,Z576,Z576⟩,(R u57 Z1250 57),(R u42 Z2348 42),Z3424⟩,⟨⟨Z759,Z4151,Z759,Z759⟩,(R u63 Z1572 63),Z2619,Z3651⟩⟩,⟨⟨⟨Z178,Z3878,Z178,Z178⟩,(R Z995 u28 28),(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨(R u42 Z453 42),Z3970,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u71 Z1167 71),Z2205,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z626,Z4072,Z626,Z626⟩,Z1367,(R u63 Z2392 63),Z3469⟩,⟨Z779,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u50 Z2659 50),Z3708⟩⟩,⟨⟨⟨Z293,Z3902,Z293,Z293⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z500,Z3991,Z500,Z500⟩,Z1197,(R u42 Z2238 42),(R Z3315 u127 127)⟩,⟨⟨Z682,(R Z4097 u60 60),Z682,Z682⟩,(R (R Z1496 u89 89) u125 125),(R Z2456 u64 64),Z3530⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2266530 ok2266530)
