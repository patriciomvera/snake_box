import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 132506252353681) (lf 1007715)) (node (node (lf 927837191354318982) (lf 14228676692) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390276241) (lf 14967070875) (lf 3350935)) (node (lf 88521223397525) (lf 1135012671898615964) (lf 6913040483) (lf 3522881)) (node (lf 24741763391523) (lf 1035941177349128326) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 10000343173) (lf 125355869110316) (lf 10000343173) (lf 10000343173)) (lf 11068532857727317475340) (lf 51132995625029) (lf 1728691)) (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 483379) (lf 105180088500219139439820828) (lf 3358995)) (node (lf 6375612447) (lf 106115691405471) (lf 13134568224772871192612) (lf 3457357)) (node (lf 125905692565667) (lf 7969930299079227113608) (lf 68726792478765) (lf 1105972))) (node (node (node (lf 40133315338245) (lf 1966132) (lf 40133315338245) (lf 40133315338245)) (lf 7449485359) (lf 990909030104334484) (lf 16980599019)) (node (node (lf 46732801122309) (lf 2031823) (lf 46732801122309) (lf 46732801122309)) (lf 20804255782) (lf 121510330736797) (lf 3178789)) (node (lf 4362346525) (lf 811075) (lf 13208364209916567371814) (lf 3375457)) (node (lf 6912532515) (lf 1053962173398220994) (lf 139104396091565) (lf 1966087))) (node (node (node (lf 42334217805837) (lf 12885450816) (lf 42334217805837) (lf 42334217805837)) (lf 8781505959783715651750) (lf 6510288969) (lf 139104999932092)) (node (node (lf 10404368998033204142098) (lf 138553766936676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150619963546) (lf 53332690051153) (lf 3506485)) (node (lf 864779649745649808) (lf 125907840344261) (lf 132506789404901) (lf 3211631)) (node (lf 10920940888539839889416) (lf 647239) (lf 132507192090855) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 16107503656) (lf 1597573) (lf 1597573)) (lf 129204227498147) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 82209907429036952849055752) (lf 15302418532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833297) (lf 68725987057755) (lf 3482023)) (node (lf 103914386186389) (lf 4362592287) (lf 15772459235) (lf 3211591)) (node (lf 55528894275619) (lf 99135164195684672269221896) (lf 1925227) (lf 3383707))) (node (node (node (lf 13221601413) (lf 138550008840236) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 12544200348022960848916) (lf 16712130777)) (node (node (lf 1220629) (lf 16644636744) (lf 1220629) (lf 1220629)) (lf 12550824099) (lf 139103322218715) (lf 3424537)) (node (lf 10805829787) (lf 1441187619047604256) (lf 128108474179749) (lf 3473749)) (node (lf 125905692565637) (lf 8560262142083443753096) (lf 68726792233005) (lf 12886007872))) (node (node (node (lf 2751602697) (lf 12482797626) (lf 2751602697) (lf 2751602697)) (lf 7449468967) (lf 188022394601542) (lf 16846119099)) (node (node (lf 116558702747794) (lf 126458065109076) (lf 116558702747794) (lf 116558702747794)) (lf 2031808) (lf 9298167940976811278492) (lf 3408169)) (node (lf 4362346513) (lf 1859779) (lf 135805726941383) (lf 3514795)) (node (lf 127004935774371) (lf 7315628109) (lf 130307497500845) (lf 16912449543))) (node (node (node (lf 95118293049477) (lf 13893107776) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 136904298930377) (lf 210014909087838)) (node (node (lf 120409073885339) (lf 2031856) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187741) (lf 12986944728738600517664) (lf 3424567)) (node (lf 2617548835) (lf 125907571875973) (lf 136905372803303) (lf 3359091)) (node (lf 11879653543) (lf 1695943) (lf 1080995317913600174) (lf 16107405340)))) (node (node (node (node (lf 1597587) (lf 102266124582956) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 5704933395) (lf 2023651)) (node (node (lf 10805715081) (lf 1966275) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 53332555767837) (lf 3178761)) (node (lf 121508719730837) (lf 4228341807) (lf 15772442787) (lf 3457353)) (node (lf 55528894308389) (lf 114912455614661) (lf 16040960235) (lf 3539327))) (node (node (node (lf 73735) (lf 1597492) (lf 73735) (lf 73735)) (lf 130303739076749) (lf 121510330785989) (lf 1024123)) (node (node (lf 46732801122323) (lf 15033172047) (lf 46732801122323) (lf 46732801122323)) (lf 169328347856932) (lf 139103053766813) (lf 3244315)) (node (lf 12819095707) (lf 12953575601) (lf 1044961022799544484) (lf 3408215)) (node (lf 1026915284114751620) (lf 1679555) (lf 132507057873069) (lf 647175))) (node (node (node (lf 110512261111941) (lf 13893058618) (lf 110512261111941) (lf 110512261111941)) (lf 12819243183) (lf 5973385289) (lf 208915598884956)) (node (node (lf 153937533730836) (lf 125359358771296) (lf 153937533730836) (lf 153937533730836)) (lf 11585104751532957909034) (lf 6510338079) (lf 3309867)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 9076843046387410583718) (lf 3457381)) (node (lf 1035923583015338118) (lf 15906513101) (lf 9298240007368015970476) (lf 10469408796))) (node (node (node (lf 9961593105864873607174) (lf 126456722931776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215841098488869093392) (lf 1794139) (lf 3162371)) (node (lf 981871590655615122) (lf 139100906021021) (lf 123709622460577) (lf 3359035)) (node (lf 87650737709102135901454371) (lf 7822338331541218279556) (lf 136904835915945) (lf 3539315)) (node (lf 15637749925) (lf 53331750395921) (lf 132507057856721) (lf 11274715176)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 14295916691) (lf 2056403)) (node (node (lf 14027071633) (lf 16913031292) (lf 14027071633) (lf 14027071633)) (lf 434227) (lf 68725718556749) (lf 3260687)) (node (lf 8117414157133615939724) (lf 4228341791) (lf 59930430971973) (lf 3244363)) (node (lf 55528894275589) (lf 119311039013061) (lf 9224444023324234498218) (lf 11275395112))) (node (node (node (lf 1368199) (lf 14227767348) (lf 1368199) (lf 1368199)) (lf 8707709976289488486540) (lf 121510330671253) (lf 1007723)) (node (node (lf 5704425477) (lf 15436734566) (lf 5704425477) (lf 5704425477)) (lf 169328347742228) (lf 139103322218701) (lf 3522847)) (node (lf 4362346527) (lf 869299194305052832) (lf 61029942616135) (lf 3539287)) (node (lf 56627600613411) (lf 1925327) (lf 139104396091621) (lf 15033171975))) (node (node (node (lf 900812293645844612) (lf 126456320278586) (lf 900812293645844612) (lf 900812293645844612)) (lf 16040452267) (lf 729161) (lf 139105067180221)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 138001528610971) (lf 123710025195679) (lf 3375413)) (node (lf 106113677893777) (lf 55531042021381) (lf 57731273498697) (lf 3408231)) (node (lf 57727112241189) (lf 15906611405) (lf 7449960551) (lf 13087506460))) (node (node (node (lf 1302663) (lf 13422362691) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 14967087323) (lf 3252619)) (node (lf 51129505521685) (lf 139100905906333) (lf 1013431976714698912) (lf 3375425)) (node (lf 11476983971) (lf 6912811079) (lf 136904835899593) (lf 3219847)) (node (lf 32438747504683) (lf 132505178579089) (lf 8892402629997261095088) (lf 13087604776))))) (node (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 8855446076609906966728) (lf 1007699)) (node (node (lf 1187857) (lf 15033172035) (lf 1187857) (lf 1187857)) (lf 132503030833321) (lf 9224371956933029675162) (lf 3416479)) (node (lf 88521223397517) (lf 1564735) (lf 7181475939) (lf 3547567)) (node (lf 29139809902627) (lf 1646665) (lf 132506789159081) (lf 3506557))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 11068532859376786243596) (lf 12544200349672429731908) (lf 1126035161941164210)) (node (node (lf 10109185075051814354963) (lf 125357748158536) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 417827) (lf 105181121531399715726917660) (lf 3490067)) (node (lf 6375596059) (lf 105565935485086) (lf 13134568226422339960868) (lf 3375445)) (node (lf 95119098552453) (lf 8560226109437932765320) (lf 68726792429645) (lf 12482723847))) (node (node (node (lf 2751537157) (lf 2031668) (lf 2751537157) (lf 2751537157)) (lf 3154468903) (lf 990910679573102740) (lf 16980599003)) (node (node (lf 117108525670547) (lf 16913129596) (lf 117108525670547) (lf 117108525670547)) (lf 170428463464486) (lf 139103053717661) (lf 3227943)) (node (lf 6509830173) (lf 1614019) (lf 13208337187768711561254) (lf 3408225)) (node (lf 6912598055) (lf 1679437) (lf 132507057627309) (lf 1966215))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 1450033) (lf 123709622493385) (lf 1139548160517701820)) (node (node (lf 102815008792731) (lf 16108011622) (lf 102815008792731) (lf 102815008792731)) (lf 9224218816401005428890) (lf 53332690051105) (lf 3522869)) (node (lf 1008894837821505680) (lf 112713432342661) (lf 136904835916005) (lf 3285391)) (node (lf 10920940892388331929608) (lf 778319) (lf 132507192090799) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 16644374568) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 1728595) (lf 679987)) (node (node (lf 9731940489) (lf 15435874371) (lf 9731940489) (lf 9731940489)) (lf 106114751733905) (lf 68725718605909) (lf 3514795)) (node (lf 121506572230805) (lf 532543) (lf 15369789603) (lf 3227975)) (node (lf 29140078370853) (lf 99135754527523827993837576) (lf 7449976939) (lf 3408255))) (node (node (node (lf 11074183301) (lf 12482723892) (lf 11074183301) (lf 11074183301)) (lf 130303739125901) (lf 12544200349672429617172) (lf 16712016089)) (node (node (lf 3556941843) (lf 138551887888456) (lf 3556941843) (lf 3556941843)) (lf 12550824083) (lf 123709890977949) (lf 3473689)) (node (lf 10805829783) (lf 175926223028272) (lf 130307497435301) (lf 3490133)) (node (lf 774711505958748292) (lf 647245) (lf 13429720636300764741676) (lf 1597575))) (node (node (node (lf 4899086345) (lf 13087752250) (lf 4899086345) (lf 4899086345)) (lf 7449600047) (lf 188022797303878) (lf 2072701)) (node (node (lf 116558232961156) (lf 16107864148) (lf 116558232961156) (lf 116558232961156)) (lf 2031784) (lf 1826911) (lf 3424553)) (node (lf 6509830161) (lf 1613893) (lf 9076870068535266394310) (lf 3375461)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 139104127393965) (lf 16912539772))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 123159866671304) (lf 210014909087806)) (node (node (lf 120407194820755) (lf 16913399932) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 12986944728738332016672) (lf 3473719)) (node (lf 2885984291) (lf 125908377247941) (lf 132506789404873) (lf 3391859)) (node (lf 11342766217) (lf 1827023) (lf 1076488969238724782) (lf 16644276252)))) (node (node (node (node (lf 1597603) (lf 105564659515436) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 745555) (lf 2023635)) (node (node (lf 11879456905) (lf 2031683) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 68725987057741) (lf 3162383)) (node (lf 6936696433977169445004) (lf 4228341791) (lf 1876069) (lf 3490121)) (node (lf 55528088969221) (lf 119311039013063) (lf 16846266603) (lf 10469212167))) (node (node (node (lf 319495) (lf 13422362676) (lf 319495) (lf 319495)) (lf 6936768500368374268044) (lf 117112149942421) (lf 8389615723)) (node (node (lf 3557007381) (lf 15301640271) (lf 3557007381) (lf 3557007381)) (lf 169328347856916) (lf 123709890928845) (lf 3326235)) (node (lf 14966579355) (lf 12953575585) (lf 1062975421309026468) (lf 3424599)) (node (lf 1026915284316102788) (lf 1794253) (lf 139104127639781) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 116560715481146) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 729173) (lf 1711436586065690716)) (node (node (lf 153937533632520) (lf 126458870415456) (lf 153937533632520) (lf 153937533632520)) (lf 11585104751532957909018) (lf 778331) (lf 3457325)) (node (lf 106113677910173) (lf 46734143692805) (lf 9076870068535266164902) (lf 3506533)) (node (lf 1384489) (lf 14832738501) (lf 9298226494919463764140) (lf 102265050841116))) (node (node (node (lf 1187975) (lf 16107700288) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 6376104027) (lf 3187075)) (node (lf 981886983952621714) (lf 106115557073053) (lf 1013431976714764496) (lf 3391803)) (node (lf 11208532131) (lf 8412634141899923931268) (lf 136905372803301) (lf 3252619)) (node (lf 11879653513) (lf 53331750363153) (lf 132507057856689) (lf 102265856147496)))) (node (node (node (node (lf 4630585349) (lf 13892943916) (lf 4630585349) (lf 4630585349)) (lf 59926672416811) (lf 14698569875) (lf 2056371)) (node (node (lf 14027202705) (lf 13422420040) (lf 14027202705) (lf 14027202705)) (lf 3959857203) (lf 51132995575837) (lf 3293455)) (node (lf 8117414155484147122316) (lf 516143) (lf 13134568226422340206660) (lf 3260747)) (node (lf 88255274378863047984037892) (lf 128107132035269) (lf 1941613) (lf 11543085063))) (node (node (node (lf 1630343) (lf 15033172020) (lf 1630343) (lf 1630343)) (lf 8707709974640019669132) (lf 990910679573217476) (lf 1007707)) (node (node (lf 5704687637) (lf 1966159) (lf 5704687637) (lf 5704687637)) (lf 170428463464486) (lf 123709890863261) (lf 3178785)) (node (lf 6509830175) (lf 565315) (lf 61029942616103) (lf 3359067)) (node (lf 3154452519) (lf 1794243) (lf 132507057823949) (lf 15033491552))) (node (node (node (lf 1155085) (lf 16107651130) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 53332287332425) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 7010609527555859234970) (lf 123160269275294) (lf 3391797)) (node (lf 123705863938193) (lf 97926681079912863791333380) (lf 57731273498665) (lf 3457383)) (node (lf 26940786663433) (lf 14832738445) (lf 7449960495) (lf 109961632350236))) (node (node (node (lf 1433735) (lf 13423370312) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 14832853203) (lf 3285391)) (node (lf 51129505521677) (lf 864795044787617948) (lf 1013431976446263456) (lf 3408193)) (node (lf 12013854883) (lf 98531217785703672605851654) (lf 136904835899561) (lf 3375485)) (node (lf 58827026571307) (lf 132506252353737) (lf 1085498367919390896) (lf 109962437656616))))) (node (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 102816082665643) (lf 8265082710607389065360) (lf 1007667)) (node (node (lf 2214731785) (lf 15033983072) (lf 2214731785) (lf 2214731785)) (lf 106114751766673) (lf 1810525) (lf 3449251)) (node (lf 121506840682651) (lf 4362592315) (lf 6778806307) (lf 3178821)) (node (lf 55528088969251) (lf 40136939708425) (lf 136904835670185) (lf 3539325))) (node (node (node (lf 13221568645) (lf 16107536428) (lf 13221568645) (lf 13221568645)) (lf 97318390292621) (lf 12544200349672429731860) (lf 16712130791)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (lf 417811) (lf 105181121517887267174711324) (lf 3375385)) (node (lf 6375858207) (lf 105015844126878) (lf 130307766132933) (lf 3391829)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 68726792429613) (lf 12483354682))) (node (node (node (lf 4899020805) (lf 16912449588) (lf 4899020805) (lf 4899020805)) (lf 7449468971) (lf 1540282755513466950) (lf 16980598971)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (lf 16711688361) (lf 139103053652125) (lf 3309863)) (node (lf 53328528777233) (lf 1630403) (lf 13208364209366475784230) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 139104127590605) (lf 2031623))) (node (node (node (lf 95117487743109) (lf 109964048269376) (lf 95117487743109) (lf 95117487743109)) (lf 26941189365801) (lf 136904298930389) (lf 139104060407996)) (node (node (lf 102814874558611) (lf 16644882534) (lf 102814874558611) (lf 102814874558611)) (lf 9224227823600260169882) (lf 53332689952801) (lf 3359031)) (node (lf 1008911880453079184) (lf 125908377215173) (lf 128108608659657) (lf 3342703)) (node (lf 10920940892388331913224) (lf 909391) (lf 132507192058031) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 138549740404776) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 696403) (lf 1666398938913718322)) (node (node (lf 10805715085) (lf 15436636262) (lf 10805715085) (lf 10805715085)) (lf 132504104607913) (lf 51133398294557) (lf 3547567)) (node (lf 121506572230797) (lf 4362592303) (lf 15772475619) (lf 3342663)) (node (lf 55528357437477) (lf 99135754527527676485877768) (lf 7315742763) (lf 3441023))) (node (node (node (lf 13221666949) (lf 12885426228) (lf 13221666949) (lf 13221666949)) (lf 103915728511141) (lf 121510599237843) (lf 136905708339416)) (node (node (lf 5704425491) (lf 14227767375) (lf 5704425491) (lf 5704425491)) (lf 102266595197074) (lf 139103053766869) (lf 3490073)) (node (lf 12819112095) (lf 175926223028256) (lf 1062977070778040516) (lf 3539285)) (node (lf 1026915284316102818) (lf 12175328519692063703106) (lf 132507057873125) (lf 13422362631))) (node (node (node (lf 4899282953) (lf 109963645616186) (lf 4899282953) (lf 4899282953)) (lf 91277957943850287122169894) (lf 1777753) (lf 1711436586065690716)) (node (node (lf 116558702747780) (lf 16644735060) (lf 116558702747780) (lf 116558702747780)) (lf 16644571304) (lf 6510338139) (lf 3457321)) (node (lf 6510092321) (lf 46734412161093) (lf 9076870068535266394278) (lf 3391845)) (node (lf 783718705347707014) (lf 14027432133) (lf 9298240007368016167116) (lf 92369446043676))) (node (node (node (lf 918820095555379332) (lf 123158187999296) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416605713) (lf 136354476007636) (lf 210014908956734)) (node (node (lf 120409073901723) (lf 16913465468) (lf 120409073901723) (lf 120409073901723)) (lf 103916399599773) (lf 12986944727638820388896) (lf 3506487)) (node (lf 2886000675) (lf 117111747289221) (lf 132506789404841) (lf 3424627)) (node (lf 11879653541) (lf 1958095) (lf 132507192107217) (lf 138548935098396)))) (node (node (node (node (lf 873787397950718084) (lf 11543273516) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053937981860438178) (lf 679955) (lf 2023603)) (node (node (lf 14026940553) (lf 2031811) (lf 14026940553) (lf 14026940553)) (lf 8855301943827497287824) (lf 53332555702301) (lf 3211535)) (node (lf 8117288054694580748428) (lf 516155) (lf 57731139264581) (lf 3162443)) (node (lf 29140078338053) (lf 128107132035271) (lf 15906726059) (lf 10470088732))) (node (node (node (lf 581639) (lf 647220) (lf 581639) (lf 581639)) (lf 8707709976289488486564) (lf 121510599237829) (lf 8389615707)) (node (node (lf 5704491029) (lf 15302516836) (lf 5704491029) (lf 5704491029)) (lf 1387137825643986964) (lf 139103322218709) (lf 3391773)) (node (lf 1318945) (lf 12953559217) (lf 1062977070777794724) (lf 3473751)) (node (lf 1368103) (lf 1925325) (lf 130307900350637) (lf 14227767303))) (node (node (node (lf 756683911430455428) (lf 123157785346106) (lf 756683911430455428) (lf 756683911430455428)) (lf 11745452199) (lf 6510288969) (lf 208915598770268)) (node (node (lf 153937533730824) (lf 16107962464) (lf 153937533730824) (lf 153937533730824)) (lf 11585104749883086422042) (lf 6376087583) (lf 3359023)) (node (lf 123705863954589) (lf 55530236715013) (lf 9076870067985174806694) (lf 3539301)) (node (lf 26940786663461) (lf 15906480325) (lf 9298240007367613317292) (lf 105563585773596))) (node (node (node (lf 1302673) (lf 16644571200) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 6376087579) (lf 3195139)) (node (lf 1286173) (lf 139101174472877) (lf 8302034753247350751392) (lf 3522875)) (node (lf 11476967587) (lf 8412670172895966150788) (lf 132506789388489) (lf 3449251)) (node (lf 8560081976655523119240) (lf 132505178579145) (lf 1085498367919587536) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 116559775957036) (lf 2483200005) (lf 2483200005)) (lf 59926403964941) (lf 1744981) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187619) (lf 68725718556701) (lf 3326223)) (node (lf 8117414157133615890572) (lf 516127) (lf 13134568226422340206628) (lf 3293515)) (node (lf 95119098552483) (lf 114912455598217) (lf 68726792478821) (lf 11543830572))) (node (node (node (lf 1122313) (lf 15301640244) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 990910679573217428) (lf 1007675)) (node (node (lf 46731190509573) (lf 1966287) (lf 46731190509573) (lf 46731190509573)) (lf 20804255794) (lf 139103322218653) (lf 3277089)) (node (lf 53330676293663) (lf 581699) (lf 57731273252903) (lf 3277149)) (node (lf 56628003282983) (lf 1925315) (lf 132507057823917) (lf 15301927012))) (node (node (node (lf 24740957921293) (lf 16644522042) (lf 24740957921293) (lf 24740957921293)) (lf 16040452263) (lf 6510288981) (lf 139105000063196)) (node (node (lf 32437539397651) (lf 16107995236) (lf 32437539397651) (lf 32437539397651)) (lf 9224227824150620029098) (lf 122610177917086) (lf 3424565)) (node (lf 123708011454621) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3506535)) (node (lf 57727112241161) (lf 15906480269) (lf 7449927727) (lf 10469629980))) (node (node (node (lf 1433759) (lf 647235) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 16846135515) (lf 3293443)) (node (lf 10478164982626875818004) (lf 1135012671898730652) (lf 1013430876934635680) (lf 3440961)) (node (lf 8338730055520019054755) (lf 927851487757353094) (lf 128108474212521) (lf 3391869)) (node (lf 32438613270563) (lf 123709085524113) (lf 1085498367650955440) (lf 11274936360))))) (node (node (node (node (node (lf 1335429) (lf 126455112319016) (lf 1335429) (lf 1335429)) (lf 102815948431523) (lf 8855378520966094717072) (lf 811091)) (node (node (lf 3288604689) (lf 15301640259) (lf 3288604689) (lf 3288604689)) (lf 132504104607917) (lf 53332555817045) (lf 3457285)) (node (lf 86322065875085) (lf 4362592315) (lf 15504023779) (lf 3342661)) (node (lf 29140078338083) (lf 48933166948361) (lf 8855486620552901755048) (lf 3359103))) (node (node (node (lf 10000375941) (lf 16644407340) (lf 10000375941) (lf 10000375941)) (lf 130304007577771) (lf 12544182333624451366932) (lf 16712130793)) (node (node (lf 7748434236364146507923) (lf 16107765832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840803) (lf 123709890978005) (lf 3408153)) (node (lf 10551960982613844549658) (lf 1581121) (lf 130307766132901) (lf 3424597)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 59930162339885) (lf 12885426183))) (node (node (node (lf 40134925950981) (lf 105565599039546) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 188022797303890) (lf 16846250171)) (node (node (lf 85771907383428) (lf 125358553464916) (lf 85771907383428) (lf 85771907383428)) (lf 1573032) (lf 9298167940976811344076) (lf 3375401)) (node (lf 53330676293661) (lf 1728707) (lf 131407143526599) (lf 3490145)) (node (lf 96218610196643) (lf 6241755205) (lf 139104127590573) (lf 2031751))) (node (node (node (lf 95118293082253) (lf 12885549120) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622121) (lf 136903762026697) (lf 7449862207)) (node (node (lf 120407060603027) (lf 138553901154406) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187757) (lf 12986944728738600517712) (lf 3408183)) (node (lf 1335331) (lf 117111478853765) (lf 128108608659625) (lf 3482023)) (node (lf 11342766245) (lf 1712335) (lf 1080995317913796814) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 11543150636) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 6107603027) (lf 2056439)) (node (node (lf 14026940557) (lf 1966147) (lf 14026940557) (lf 14026940557)) (lf 132503030800529) (lf 68725987057749) (lf 3383707)) (node (lf 103914654638229) (lf 4362592287) (lf 15504007331) (lf 3375433)) (node (lf 29139809902597) (lf 99135754527527676485861384) (lf 7449960491) (lf 3506559))) (node (node (node (lf 13221798021) (lf 548916) (lf 13221798021) (lf 13221798021)) (lf 130304812884133) (lf 119311307530437) (lf 2056315)) (node (node (lf 46731190509587) (lf 14228774996) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 121510733455517) (lf 3522841)) (node (lf 14966595743) (lf 175926222913568) (lf 1062977070778040484) (lf 3359063)) (node (lf 1026913085091496068) (lf 1695949) (lf 139104396091627) (lf 13422878792))) (node (node (node (lf 79791760605864921497911300) (lf 12482895930) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 6510288981) (lf 208915598884972)) (node (node (lf 153933775536136) (lf 138552693194836) (lf 153933775536136) (lf 153933775536136)) (lf 1531963) (lf 794719) (lf 3522857)) (node (lf 53330676293649) (lf 55530505183301) (lf 8781695141208057757862) (lf 3424613)) (node (lf 1035920284480454790) (lf 14832771277) (lf 9298240007368016167084) (lf 94568469331996))) (node (node (node (lf 918828891648401540) (lf 125357211287616) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 136354476007624) (lf 1720442135247568958)) (node (lf 120409073868947) (lf 139100906021037) (lf 123709890961617) (lf 3522871)) (node (lf 6644097059) (lf 125908377182341) (lf 136904835915977) (lf 3506547)) (node (lf 11342749833) (lf 1712209) (lf 132507192107185) (lf 94569274638376)))) (node (node (node (node (lf 1089541) (lf 13087637548) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 14698586323) (lf 2056419)) (node (node (lf 11879587985) (lf 16912449603) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 68725987057693) (lf 3244303)) (node (lf 8117414157133615939732) (lf 4228341807) (lf 59930162520133) (lf 3195211)) (node (lf 55528894341157) (lf 128107668906183) (lf 16040943787) (lf 11274616839))) (node (node (node (lf 1122439) (lf 1695796) (lf 1122439) (lf 1122439)) (lf 8707655931444491223180) (lf 121510599237781) (lf 8389615675)) (node (node (lf 3556941829) (lf 15435874383) (lf 3556941829) (lf 3556941829)) (lf 1387137825643986964) (lf 123709890928797) (lf 3490077)) (node (lf 2214846493) (lf 12953559201) (lf 1892455) (lf 3490135)) (node (lf 2751782947) (lf 1794255) (lf 139104127639725) (lf 14228185172))) (node (node (node (lf 900799099506311300) (lf 125356808634426) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819226795) (lf 794713) (lf 139105067180253)) (node (node (lf 1261056276323008520) (lf 16644833376) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 105015911211163) (lf 778271) (lf 3309873)) (node (lf 123708011454623) (lf 55531042086981) (lf 1908841) (lf 3359079)) (node (lf 22542605918217) (lf 13758931085) (lf 1957999) (lf 10469531676))) (node (node (node (lf 1433745) (lf 138551351017536) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3227907)) (node (lf 51129237069837) (lf 139101174472861) (lf 1013431976714764448) (lf 3350935)) (node (lf 15235063971) (lf 1630279) (lf 132506789388457) (lf 3187075)) (node (lf 1400875) (lf 132506252353741) (lf 1085498367919587504) (lf 11274838056)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123156845821996) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11068532859376786292772) (lf 48933972369477) (lf 1859763)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 68725718491165) (lf 3490065)) (node (lf 4228128799) (lf 106115691405487) (lf 13134550210374361710628) (lf 3342667)) (node (lf 125905424130211) (lf 8560262142083443769540) (lf 59930565189677) (lf 425991))) (node (node (node (lf 22541129293829) (lf 15435874356) (lf 22541129293829) (lf 22541129293829)) (lf 3288719399) (lf 972894631594852500) (lf 8255135803)) (node (node (lf 46732801187861) (lf 2031695) (lf 46732801187861) (lf 46732801187861)) (lf 20804157478) (lf 139103053717709) (lf 3457315)) (node (lf 2214830097) (lf 680003) (lf 13208364209916567371846) (lf 3318163)) (node (lf 6912548903) (lf 1925339) (lf 139104396091597) (lf 15436144742))) (node (node (node (lf 24740957888517) (lf 138550948364346) (lf 24740957888517) (lf 24740957888517)) (lf 16040583343) (lf 5973385289) (lf 139105000063164)) (node (node (lf 50031738724379) (lf 16644866148) (lf 50031738724379) (lf 50031738724379)) (lf 9224227824150620029082) (lf 1843297) (lf 3473717)) (node (lf 123708011454609) (lf 117111747322053) (lf 57731139051561) (lf 3309933)) (node (lf 10920940892388331929636) (lf 663631) (lf 13503516619794991923246) (lf 13892812828))) (node (node (node (lf 1695919) (lf 14227767363) (lf 1695919) (lf 1695919)) (lf 106114751766697) (lf 14832853147) (lf 3326211)) (node (lf 10478164982626875768844) (lf 1135011022429847708) (lf 1859683) (lf 3506497)) (node (lf 1351717) (lf 8486430125394151096454) (lf 136905372803273) (lf 3416479)) (node (lf 58826892337187) (lf 132505178546321) (lf 1085497268139327664) (lf 13892911144))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa64503447d88fa11fc16f4a85899e215253fc631053229a253aca7514fd1b8e38182990dc60aca1bac34306e92a0e09a833895030ad436681de8dbb18c436e4a7f8bfa17fc1ec85910781252e4a5877a94fb0c0c53dc5d70cd529e60cb818b100929de14c893294eb0d0c1a2839e84f70a2c13d4a7387da0f9c2fe4a718ca2180c2114a6f881a1122536c3bf098d29ae2ba852c94d31b7415949e18f4a020236ec6dd13c21942533c5070a1217aa2cbc597042929960d3852e94c70674103823294c3081c0be4a5f85360ada52ec6310cd919c63bb867100011cce0a184470d0b13a4342873294b716fc32e4a598566295e34e84248e3f1c7c1d640cf856624e40674a318a02156c5008a310a39295606b8a5392720aca528c299057d293e309843a949b12b42414a4b894e10f2524c48f0849245648a82bc948f180c2124a4585320ac2521c1911361290615a898b8c161092366c98b0d99274e32989d308492876142827701011abe2308a1c8d531dd4354468d8d1a1aba34ac69500e128fe49c80d6947b0de4280853e9477186427e83cd087523e609980f28d1f1a3c47c4a398ade18b251bc06b04751a2634486cc946b0f441e78664922324440f246cb8eea1b2a519c5610a5d244648886ca8e331c641d6493782820cb2392c9370e4928c63a686c889c7138c0684a2f817e28b62488a269457147c3038426944f116c5134a2986a2260a513c351085528760a18a1c944b06942974a23869610aa510c469143f15e43164a1d809a035a50dc2f50cc928662b3852e942f02ec2134a15851a17fa509c5830bfd28462e2852e941f0dac299471b8e7a19ee1d6867b0e352836035823c8d5b1d2435649038c2e1424481865c941724443544a09853624ca4f6c5070ace27b2503c1bf057528162ab851b0a4614040cb8191104615c43f74a0380660afa300c51d0c02193a500c55b037e077a4ddc1bf0aba07824dcc9b90cbe0f4c4dd49ff896a1194221472f81760ae20d9c7890e5d06b60d68007036527f61b5843a93f7141c1b285650a6127e60d3836f0a6127de2d785f493eb1784286854a93e705fc15849f186160caa4f7c92513c927b60cf852e8f0f1e1c3c486d893d716b4284852c8e2b0a4413e80808ce719cc38a83ac93d30a6c15849e78a0214724f2c6310c9d278e14d82b7124a193a4f0c7750f01277e2c885e904be096416e49b98cca19842d785bf13712776206844693b718f416849d98c0a19b24ebc90b05612756421819111bd274e3c087278eea1c9a4e8c3150579273e3028650939b0d9429646b78e2e0eb2345c68b0d6d272e43785b910e5272610382e2931f0c7c4c749c7899e19b24e2c2750101270e178866082130b7408482e4938315fc31649bf89860d9422149bd8c3a10f24ddc6411373190c1e049b789860bdc33049b5929a1dea4d9c69d084d26c614c82b4935f1a7415b47518a3e1d4434486df057126b6283852c8d6b1dfc35a49ab8b7214ba4d4c2830b8217fa0b0c4f309fa04bc0b049a787aa0f4c32e49a5865e1a0e37d82990d05268e31885a50c9d268631b8650933f18941c0499d8c2214ba4cdc60f05bd26661b28530932f067413a81c703e9265600a899386860d141d249919216147a036c233046a0f74036498f864202024c6c7510ece1ca2096c251025a02024c5c6890dbd1b4e3b386d284f709ec040474d8efe1d324c4c5c10cbd261e20b843c8e8b0e9c1d283cd06e91a163428744930b18c43354983881a109a4c0c49d0ca525fe0d281f492fb25f413f828310e525f6409828d104925ee2e3865e92f323dc37d4881910200524bbc3fb074d25d63db88af010125ce1fd84fc8e9f1dd43a7484b90961e9400a4971851a17da4b7c28d0bf925b631285630c5925ae267844692d30afc363c9130d8d259e18a866c92cb0344372c6e50f121a924b1c071075a1a543bc871689930efc26449618e020cba217c61d085e14c24afc6f90659257625b843c92b715cc316495988820f54332495388ca254a4abc64512ab130c3304953896a10f23bec6ff0e8f1d243a3474389d21df43bf8742928325043c3495186de1102377c68d0ddd253e2bd852e929b1e243c3494b899e1a3c39784468db7133c27446838d061b6c15749498f1a1ba63ba86e8928f1e344a2c7750e65250e20b862292831e2437c493f8b7a0a2411e808f0bfd24f634686e28a7b0afc29e84489277034c49cc6db126f1dfc35347698b36193a34ec72b0dc11a463b4860c809f01c402786930eee1a42340c0710d021a7249ac067010124ce0c582b09263065c158492f82f20742495c573125524b61a58426925716f4297492983220ac2493c29b0ca60acc492c8fd0f011cae345872a92470a6c1594921881a109248fc23d047205d410b491d865a246e37d89198efe1df248bc41b0c451d5e3c48756922b1be4489c7890dc924463ba86fc921f03fc07e805f01ba036c486c00100e219d43bc86948cf3000433bc6790ced242e36f89098ece1d42483c29905651c063468700920b1dfc3924903895212e41e0490180020eb433b87730e3123fe25a865c91fb1a1436e48fb8c6e193a147c401051e17f247cc6e5057923de3bf86da82b70bb416b823882ab056c0aa808091eb0bcc0ae8338877b0ef400a48f388ae1122478c4470c160af2477c3650875) (q (ReplayFast.packedGroup 6 0x2abc15a4adf85ea2ada157cabd055e21d44748ad9104e210c5048a7594ea1b6256ec8c10cca16bc2df890f15b7190c3304ad985ea2b362e08664921f00244874ab991822b1c55c46b5899a13444b142af957a1ad418a82ae83b7114c56682bf01a6076c1114acf80860782566c453081a109407d80d08147104405142af858e0a845678aab103a062c15786e705790abe45788f70daa0abc56680b30fc12aae45782f5158e2aaa567c2a115962abe34786d8955b206c41285bf0e070024381474180221c42399c7870cd51ad618a8acf105a20e435a883b10822b5c17b87d10e6613f41fd883308be2ab235ac80f107220d4417879f08ba210456b82f70fa21ccc55780b5028612442bf86b50e82035a56bc8370cca19842d785bf0c862b56009801100121c82569c2a10c7a0af4374878d138d2b46009801100121cda567c82d106e0bd450d8661158e16dc2e58643002600443904acd85ee1994330862f0c82190c16980d9022e046401383dd0022032a166c32705992b2e05d82b295931a843554305860a18f44e34ab790a22b1c55b400180021b441014ac78cc2199432086430b960022562c62514712b0e53a86f895830af454289d8957f16fc42d4abd864e0b1a381c01100261c0a55dc26906552ae633086650c82190c2e5890e956f198433286410c86172c55ac0130022212a559c01300221c4a555c6610cca190432185cb0edf004c3b74733905611343e88aab08d2103441d8491099e1cca555c0b5089a2aaa44ac3111129243e00980110e751ad615086a50d4e244c35a82bb112a03fc0db805d121d2ac60fc890c8e8300f453a87230e8210ac276834b07de0ea24f3c18d13cd2abe41587d1155b02d4555ca750d4a034c02688329553034c3528a759226299a0c0c1b703020782526c5630a0e14c429783d506e1278e0fe89da93371bf435480d0925f18942b4862c811301741f98088913306340f24895854206ec15d48918ffa1fdc486488d85da019c11948898c3210f2442c2071532004a440c3fd013921ee14c877710c70acc418c8f70dcd205e32484828ff30aac15483ba853b0a7414f86788fb31eec54a823907ae11023ddc3d907aa1102142c6490ee20b7a13bc2e704ee0a143d547b78c2a266a3d9c5050d211eae4c7808101c60b6a3b9c47f0c921dcc3cac2a905c51e2630c843e8eff188422047798f9a06443f2477785320af23bac29905751dce32483bb0ee20aac171454f8a9e18442a9477181de0eea3b7c0110ecd1b0631082a90ce30d0c220419b8ce219e436087190b46066a3b6c239046616c42de8013001206ba3b5c63713c500563e180148e931eec3a4473f8f961cfa39dc7c70e751cde3d487368e431e8439047678f6e220238ec7bf0e391c4e3ca87128e231ef4388470b8f321c2a381c79d0e051bde3d786f68eb7190c52643c18f660f021a2c03b068917a61f4892e870300e42f4437f87d20e021bec3e906f90dee1f4837e867b0f8419e837a87831eac1e0401380260f02004c0090781004600883c0802b224400a4749910a005239fc89900291cee44a80148e6f218c00a47219062005238ec88d00291c4e3ec80148e23222400a470b8ff20052381c81700291bde43d801487770eec00a4345868a00521a3c34700290ec61d8801486870d0c00a43498692005233fc6f70cfd1ace37b86b2875b1cfc1d640718e7e01c2000c73f00011b0e3b986c28de71dcc38546b78ef21ada33ac7790ce91a1e3bb8686824f1c0c09346cf8e061b3a34dc7750d351a5e3bf86968dab1dfc37946938e921a4a044c74901111afe3a487368d731d2438943cb8ece0f2a0b8c76702e1007e3b3801e8d471d9c3ad46a18ece1c4223bc78908ed09363c4824c81471e24051460d8ede183234fc7710c191a6e3b6860c8d2f1dac30644778e7611da1e5c72107950eb638e83ac849b1b5412641718d7e05c2093c6b9024d028e35080a28d271a8c05140898d3e0222038c69b00e11a1e34980708cfb1a5c038401f8d0e007a000c67d000119fe33f800093bf29cc53a471787ca1c5a4dcc3431371264e1f689de8e8b264c3a2404f8062013a553c45313b928ee2598a3a92070d244814a4d882e2932533c2a113a1071601981c486b70cec1ad45df87ca177a1aec33b06b90dee01a837a933f0fb4533492f868a267a1b8c34306e1015601b805480af00dc02b440787ce101a202c3e7080910261f3840888070f9c20145e984aa24ba0e6c0390399074601c81d086e70d0c1b945e787da179a26ec3ed0bd10fae1f584dc89b70fac26d4381868a0e021bec34506f917ae1f685ea839f00e40e7437f868a0dfa02cc03700b1165e12c8596954b14042a042e185c201c234cc49d0d312a8e14f829d031e19e233ac67500012a8648485228deb1c0c37a46f18f121bc2096c09702592a7e30482b48d231e243484279851209e40404a9d836a0afa54dc20705b92a6632382dc8ec308240be467781c2000433b86b08e2f0eb42ef87170ef21d8254bc2d70465262e4c582b2952b0f641ed82389527249415c49e190a22782548c3cf07b217ea547c19111b92a362de8534951705ec3114a6989ae134c4b146bb80e21a4c3bb86ba8ec716f40d28534864b01dc03a83248d3302fc534461b8c621942170c7630d310b6e170861b05b52a260c88820950f) (ReplayFast.packedGroup 6 0x1dc04b800f042e08dc0f881ae960714a442b8847160620ac5e58859179b15a442d4ae395c607f605d81fc97972f2c3f9858110b52f2e28085570322216c2bf884d06a2147c5e4c755178f24f45224bc589e604be09783ea9607215c2068bbf16062134234862d0c1e197424284bd0fa6114c05a8141178210925e1c191037e0a6415d883105611a4634886d8960711441a8840d16061f4c05a814113062f06396868d01a12c0e17c882b1022065c5814bbf90a2197c33286430c8212e455a4bbd8d3a1cba294c8470a52214c5ddc82b141f02ec5cf452990a2240c23284b50cba18643078a0f087614a43164b0396061cba5dcc1d3058d2ede2bc852c976b197c332864113552ece2238af301a12eae234862c941f214432186411756283c55a49ab90a212b44d54bb18b72197c4dc86170a591d7635f875c975f21445d786430c822eac55a84b90cc92ebe330865f09522eaa5d6c4b50cc12eae42885b30b8a2ad25d4c5070aa12446488832e935712fc55a43098aee26aa172c2e505ba0ba4078413d861204f41964ba78d3a0aca5d0c25517412e660cc82b48037006400d8b9895370aa454d4ba58556039416f4b69857a2da45534ba3817e2e7a5d0c17904290dee31685690afe0dea5cfc30b10f52e764898b9b85320c2c15e41fd832207f43048607173326cc15a4b97899604d427b41fd832207f25cac3fb07512e4e35186ea972310ec21e8b8f805a0dca5c6c4b317170fdc27e47898f120f4c4444b898c0a19aa5adc59f16b52e1e209841512011356224844b082a19e438c84d50cf92e1615182a50ce92e0e1b285310c3a10fa342c45d0d0a2a9a5c0c93303162dfe36f868913752df61438b7b85e60ce25bcc4cf0cd12dde327892505612dd60df82be96e7169457b496b88ba25aa5b8c6250aa2152c5b7c25d03992db6213872501a52dae1fd846909f91ace16882d30b1a0384359871e96d31afc3764b6788a6123c326877b036625aa5b2c81f05e61f8a5b1c7d105e6203a4c1c45313052d86229892081fb036c09b80fc92d710344b54ad3862a2b4a5afc45d14912d464588b5096bb10442134b5b8a062bda0efc2490482077a5acc2410e2d2d5e281851a86270a8418942738e32141433c426784ce0c3419541e38d2a01c433a86d704e6078a3afc6d704e516ae2d583ad0ebd2d56207842296a71f04447896296a31ee44418962969f09bc0a4832e8e3704ec06a44a18e361282382c5050e092d363218b129697012c06b4b49836611225a3c0e105a52d16021819303c9078e0f2816903c52d0e12382be86270c4c15e4b419186004c00480110e7d2cfe4a684f7099619b2457c14d0659087e457821e967b16e432e4b3b8c82190c5684b398c82190c3a0cb310e812cde13581e4966b2b442df8872966717042e58b2e966316e42e28b2f917a004c004801100291d0646e88b50b7e004c0048740965b21042dc883c8ce717043394b2b904a16e44104b298fd216e43f24b258c82190c56a4b21863a0c6c34a47b385ea1cbc0c588108e0b061428e4147828e0cb2251cb21084a2c9425141cf839e0982339c5c711b90d261a383490c450d6e38f86730cfe1c1415387b306b52c9e1ef83e309d52c9621283c7084d128e33d873d094511de20780df091a2c8423b4b23867e0cec2134b21881e11cc2124b1f8176248a343c6870d2a1c1433a8411084a109c1e3835a8243047c090866c8d771aec0a84b1d87ca0f8c3344b1b867e0d043484b058c7a134458242af855e2c6a589c7ff16252c6e3f9831510021fc458cc0bb10f52c5e2eb854c8d371a6c3c64b1581762c22589c009002600443854b118c7a1a42587c00701952c3605280ca890f103c2438424960b0c643364a6b86c229aa55dc3610aca14b2241c0d90996120a3b7c3071575087e004876e83fb147c3aa8753127a1cac15a860b142d01860c5872f0dbe1b4c3708223043e018402f81fc8a2f166c28b865d0c5e1a7a349cb0511a507f605d829b03fa080438c8679082203743494ad190d22b42585c5c70cba286c30b860f108e14b4316829b0696113456586e10e56103450b4b09924623dc37d8b07860e0cb2582c40d15e12ace0048ab29513062c5444b038dc21cac50b4b018062034a366c6cd03c92bfe35186de934b062c4d2430f861a0c3c33e4afd8df225341824afb8a02156c28e4af98b8a16cc56ac83715a92bde0c6851c95eb05340a087e295e706cc3524af188ba02d4248842495df141c2b1852e95db152c2a8825d09b92bae1a5851e94130d4428f42af957a0abc467887710be23b4504884495cf0a8436c86e1122606cc35682bd057e11240698313062206fc02680490de719f4379833c89c7103422e86d90dc206cc356872b154e138c2124a0981760a8418a88eb14120af2572c55f06a228aa504c63d0dce1ba447b878d14120ad433588290322175c14388e10b7a2b862b985f68bdf23dc50442af957a0abc423885315be20ac40882990176062c15a86d90dc21b7c48981b30d5a1cac3698ae115be204442885ef05ee1f4c572885510b62b9c32e86410c862ad41fb84f915d3132c5534ab580122ad2573c59b03b52b9622e85f3828603422f7c3030cca198419c86170c1e0afc0da81bf10b2216c2f985ef0a992b8e226845f0c5a15bc4264ae195be20440c582990176))) (q (ReplayFast.packedGroup 6 0x181c15f8b930a852fce39c87350dde1a8c15f86090a8513ee5c2869488f311a41fd839f074e009402a809101262dac27d847913bd2fc60a689c701aa2fbe346879097db074c55e4beb857e2fa63058448830b16740c2890097cf19ac4a482c097cb0de45374be381a62f8605680b90ce92f7e5c282be83ab06fc185863105321dd40ea86e70f0a1e4447b864f0ca219ac52e87d312660f242ec84730b55075614c8701127a1bbc0ea832a97bb184c21f4bdb891218d43284bd98ca2193c1e484890e31075615d81d5056109be0df89bb070a150a0a7c26f029e0cba5ebc0b3028228fe51f82b897ab02a4242843c97a70ae41588bd1816e0a725e7c46713812f2e25b84f694af1a5433e8675053a02ac15949cf8176273c3c28781127a1c9c4c549cf8176273c3288acb0c06295a5dfc35103f92eee2428424976b1d3c3c089e4975f103405d8a488e871d0c3284bab929a2972505c32d141603525cec5710aa52dd62ce89e495470acc55182b89693125c30d4b0b8afe2eaa48ec9e5061624723aec75d089525964b2877694f7253453d485190a222ba11bc6ed0dd21afc3c682368efb1df427549ab935614b2222c40d08892c0e303853e95f712b421e48f188ae23c2571c2b1173a1b62560c5730a5a0f34129c5ff0bea094c2f546af81661aba55bc5ff0bea094c4cf4ab583222bea51cc457115e1be40d9894d046f111c30189c6812f08dc42380971471294e1bb844a9473215418588af0df2244c4a68ac0937f1be44a689c6935700bc1b8492994a60342431c2990176218a479c3790a7d1c1e33f870690a325e415947d3853224a23d9c643095a1982387c62508ce28e21c5cab7102108de42d87b3012e215422b82370aae16042b9857f0ad21fcc42b884d10b201341bc87d310a610341a8838b0e1e06cc47947d390a22ed42d785bf13562b6c55a47b3846e025c42a82f705ea20ac3e988110166216c2c085730afe1fcc53c884d057224e435740cd8d3a289a064c0c9000a0332272c6410cbd08de11b88590c4a0b143f9862d089a20ac42887a509ca214c233884d06fa013428b80a9137e02cc3e982f7176a198430c86430c821eec55a451785322afc06981b50d4e154447b85071486215a272c299012e215405d84e3056a290c3d98856846f08dc272882b012e0c9c28b81e310a602ec0df829910aa138c15f82b514861b9c0c58857120a20445b084851615078e0df829910aa1e943d18849109e119c31685e9150a115c15f86e70dd61bb43a686a30d7e111c30384150a8217740f1803d074a0d2c1b2885715bf064428f41e385320afc37686ad0dd61a2455f81e101aa02dc0c5813b0296078a272c82b0532145c04b8855109a0b143f981bf009a139255fc2bf0dca034a272c46106f20afc37586ed0d421ab435f838d01aa139422549bf898602cc3e945178a2e20aa431c4e31595145e28b8299157e216416287f3037e218c15f45178a2e215c0548adf109a02ec05988530fa6119c4df4adf957e21642ae8236957f145c42b885110562afc0598ade957f145c42b82c50fe620ac3d9829912da025c42a8851056a1b843568abf109a1abc56fc85b0fa60bdc5d84abf88ce138c42947b382fe062c57785c71021145e04b88550a2e2164312862d058a1fcc415855f109a119c42985298176138c52145178ab608de16287f283b71afc3704097846e214c04b82c50fe620ac05d87b30dc21ab40ed884d08be2a820edc097046e214c16287f310561ecc36c8913053211a40ed885712da2dd442c41db812e20ac16287f30a520bd4408818b05ee1f4c11b88530f661b7c36986e10e561ab436c8913127a0a6405d840d13062d840ed84850a2d14a604b823710a60b143f9882b0f661b8439580bb0a5219842428b608f6702ec3d98a43175e215a294c8510c86190455a84b90a522afc332452990a2190c3208ab5046e214c04b882b05ee1f4c05f84b9058a0cdc3f987b30dc21ab4294844d08d22134550c04d01a514a627e83f710b508de04b885108ca12d411b86430c8214a455a8bbf066e28ea11bc465154218b404b84b50cba198419b82369543025c25a8adf102220ac16287f303160a64309862512a6216405481bf140b0ae44b0c831057d025e423809712c2214c232862d0c26254c054830b10f620aa4f3c55f0c4a0d44571498d8e561bb24b0cbbb108d085e4c68422812f025c10b85b910b5085e04b82170b82216a10bc21710a6215c04b859b102225843aa893d1056065c52249619022155c4b08351109a16142b787f313ce21624b0ca05105517c60cb82b8842f215c313862b0aae025c2cd8851096a14a410b85850ae220ac4268859053214042f8834b07aa0dcc28d8005000e00b43aa82ad137a24f44a182b1156a065c2db88108be30a6425a89ff087602a420582b30db211641bc8b48842f12d404b862b0a52085c330452990a21864321864108760f5455a42178fe6215c4158191096a18ac2ab80970b36214410b85cb0b6e0be455a87d3082e02cc21d82b906960db655086de842f215c4158191096a18ac2ab8097108e204417d8269042e08de27e85f110b5085e04b859b108e04d408789ff0696148c4b08754812f21442948bbf1606214c23284b50cba186430786430c82222421d862d156a0db41eb83cd1476043c0b080c705f6) (q (ReplayFast.packedGroup 6 0x24e415c49c985da03a432487f91391314623388ee989f0c7c16d4c4d8ae614d44ce85ff0c5a0f341cc840480df00a40374c0391fa300a625c5af0cc93126034823c988f19b41258668988b052c02480d49887191c620c31f041e0b7261fc61f0b311e563238794987b16b42974c3b8c9203a416f4a998b2a2a6261cc15900c6047261bc4b10cc130d62d7865e986722bc5d586f89863168c24986548ca318c45ba89e50ca2168c244896297a323dc48c82b905622f446084183831e060c33c4c2f8b7616b45a04a618552143c0ce8a609133157c44c426f8322140414c81bf057e1b9c375874d0d121a8c137851e8a87156c2a14aff8dde1d522a1c501037e290c57f8542962f06d458b4c2d8b8616c45a04c0d81d2046a5f2c20b0b6217842cc4b81892202fc206844f14b12c8e0748816959318742964ac1895a1972251cb23094529a62dd8ac092d7012c53442a58bd20a92051c0ad014503be00580ee8bab0fa41f6854e8b9f123c318865112d61dea1adc5cf076a175219dc33b06b51a1e591868689470f8c251426f8aba09ba51cc4cf147113ee14c8b80806300c427d4a6988c22b221a7c33b069d1d7622c875c8aa700cc2a9401b8182006a31fc3e314d111de31f84768d6b0f8c35a4baf88b230320f1c56103c52e1e19f8b8696a722ec5a9414583a60aba044c14501111eae17487aa91231e5c4484885855222125cec45117c9213e2e1884e88f311745d7437b8afe11e2152c03b06f5028e15280a28d830aac36040ef8c9203ba519c50714652cce3128b9c9577141c55d4a6b8b7629aa556cb31155924ee2dc893a966316dc5994b2b8b662cc2339c67316551c0e40d8702921f230448745e9807617a21bfc03b06fd220603388809857183c3088b3d0b72288e2428a230a5913ee024804309f5281614c80bb140930a615e86ef0d3d27ce47b89f295930fcc0a5838d15920352613c6110af22662612c20b05c5042630786150211308e2db865e9843115c2f94bf5837e2fd2492c9250ca90d561aa81990a3d24a622c8928980314042ac851c850b133c5b440ef81de0aac0078005077e0a1460082e2960706cc3ab8b030891307e062873a983b0d442134c1b8afa14b260cc5671751305e32085b30cbd2aae555881c86fb00ec1be4c1585ee13143324c1385da039408d4c1196ea2f621a7c34f06aa2402606c5010ab20d445f28c0d0a3d303e3188668813317dc2fe83d101321012147c05700ee0a3c20085eb0b2217fa5ffc5ff17fe17f2306c4490d7e1832606c6bf0ea51d761bc875d0a7d302e0cb82b694e3241448c8a70981310fc21e83d306e50c3618685dd0cd5301e1e88408980b0dd41ea85fe98071e044d14c0184ae08524b5c1b312d52ffe2c885ea85870a8418a82c297fb114c22b88c4937316e44dc865f0c2e14ca5e6c14d17990e5e2a683970aa92fee28685e10aa92fde0128374977f12745b04ab388be157c5df4743800a003c0d74497892e1d0a3efc7df15652fce46085b30b8a243a5f7c8c10b7e16bc4874bcd809a118406b4acb84ae096c0be42ad80260ab254fc0110012031a156c01100120f04156834892e7118c4b94a8597ee0afa523ca470c9929260c8829f01560ad2512c4270c0e146a139c50304e5283654f851e8ea310f421d80a906961d424f3c1890cf124ee2b089ac921b0644291485f898a16fc331484d82b2213242ec5e10a1a153242bc09710b9213e1418a0c909b054c04047f3822e044c1ed806e83c7141c2de8a24812f078c3f982c5108e20ac1858b190eee025c48986f9115d168631985a10c9d2126247845d139d1e962298299017624ec565409783c61fcc04b885f1092213c162884710560c2c3d1c2990c620af443d86e70dd202cc48c878d13ca194452e866b08e60f242c584a089bb137403b80568a731a3437780d5023e0af228bc93b1485078e0f18859179a20ac0f188590c4a14e442989e7150a145a2a9c1bb036e243228bc1e310b218943d2853910a61c3c1be89e710aa115c426804d0a2e02ac05b8bf30f4621244278553057e1b9c37686e911ee1ab435f878d01aa111c0a58603138e2c8433a81830561154e0f188590c4a1e9429c88530e1e0df44f3885508ae21340268517016e2fcc04b885f0f46212442781b5036e154427f850710ae06442af8553057a1b9c376874d0d7e147c28e8447069e16745c345538a72214c0f188590e1e213431287a506fa06d43d189e710aa115c02685170156212405b81b70cea154c2eb809710be213c5908457029603543188bef16f1279e232862c8a732fcc0f188590c4a025c42f87a508a602ec4f388570a722154510884d06fa013428b45398176114c2068a490a72138c39682b50d1a2fde0eb80d293cf078c42c86250a52215431689e708d221325eac2b317aa19424c6c2870b7a14b429785ff03520f341b841e3812e217c0df8bf703c61134234846710aa214c415853985322ebc4c682be83c72fdc0df81d3012e217c3d281e30aae156c42b885b143e17a423c882b0c622154542829908ae0afc37686e90d7e1e3422585390cd1078e41581e310b52fe61a5803d0749078e14c8bf7037e14dc5f681d3012e217c3d2857f06fe11e415f88550dce115c4828baf03c6214a5fbc1bf109a2fd62ae8b9297e70a644154b9388b20de45f984490c16) (ReplayFast.packedGroup 6 0x149c46e88411012290c36c891311ea0c0c3bb88408e9f081c11882ed001a001c4e482d9064609dc3b688cb01762102263c74f001a0b64003800f040e0bb41188277139205dc32584c70f13032c08e44c7952a131a3a7c2ed001a001c4e4820704ee0c8c118876d05b208e42cd817702ba213418f8a9b0c5e1d3a393c0bb091e117432687850f0224f43938a408e9f232c5b388d48d3724e40684511840e08c41768295047110ce103823105da08e40068007139228dc4424295840e003413b819d058d05de1188207001a001c4e482ed052a1444219823b047205fc0b98177033a098c13b82790fb2038c307862f0c8a0b6c4768845101a21dc181812d0d36044c47380a90ad2290c2a68a7b0db10a56003800d13920a5462c88ea8d9b0f6408c469b861615ba2c3c69d14850a562c388ea84a3094414a8075146d161e1768207001a08c411c82770c8a0aa416e82510f120b8a2b7ca010d8e2a1a288cc59185910ce176800d000e272410382310a4e238446e86450fb108c6006800713920bb4035823111090c8e0e48a6085b30c8c103800d000e272417682d9110a0b6c03580e30866202c27ac00d14c60a044e2443386460ea60e982ca872b2024547884085b308c41ca893505b21f6419188e8872b0bb400680071392081c1188323025a30243b688e886470aa4103800d000e27241768c610646119c3a7861d0c320b7417187d9060608c409885270a22161c0bf856f0472166c3878395020a0404221834b0666318a1cac32308ce003400389c9055231843a78619040e0bb416e87d905c604c411885270ade08e41ca83a907d610cc181840b11d618c446a884111ba238c5e6850105321a6a219c4b709e90ea604a86cc83ab22ec420888f03aa21ca1cac2ed0646119c3a782a9040e186416e82310866003417181310ade08e42cd858702e62bfc30e8511000e272429387d918c20ea41e880130b220e542aa86cd11020c0c40488eb11aa18c44e387910f1624f43a689190c9a121408e80a9137e210455a88dc937f236c521883e8d9b119c60383eb17950e561ca854d06fd15be233812d04a20204049809b08660ea61d483a10ade0dfa2c3c2ed0646119c3a7861d0552081c30c82dd04621444006823304ee0b1a219c43308620472288c2070552067453181e902f90c8e10382ed0552003428884650d9a187430c82dd05c608c40988323033a298c1408acb01010c8e176800d000e272410382a90a221194366861905ba08c429387d90c3a12dc57f83230b0d149e0d0852704750c8e154820705ba0b8c098800d07d60c8c096825109ea026c0404323840e0aa411c823302e60c8a2c3c4650b0e18b20eac1d511c5264e5e387848fb30aa410382ed05ba0b8c0988231001a001c4e4827918121db2288c207001a001c4e482ed0a22221416d806b01c61f6413c8a630ed91f66176800d000e272428888851536081c16d861901c6319c31788730fb2235418589bf06551f66630851105da2a6c10382db0c32003400389c9110a038c633887300d618bc13187d914c608e411980a90a4e05fc46a88eb117621043e0888f11ba264c5e886a698cf28743ec810106711446103800d046214440968277126a04c413c887304621444006812d126a04c413c826318c20c0c46a832b0df225345e6c8eb132f18c44e3499390122f344534935840e003400389c905da04643ca84c10025149e2da89348a2308c457f82a9040e003400389c905da265c604823904661db4293817302ee161c19186190c561d3a191c99306fa1552118c207001a001c4e482ed055201ac0338013131e14443ca864702620c8c565825f04621662604c207001a001c4e482ed05520674531888d00d6004c28887951596319a4cbc207001a001c4e482ed18120674531888d00d6015c00989970f2a319e098808098cb133c6194c09800e0164103800d13920bb41638333131e019c11c876d18120272630c00d000e272417686450986198c62cc5cb0b6e004a604c3d108052bfe30986290e9d1db611c85c30ed924d62e480128e9f081c006800713920bb415486cd18b2004c44285110f2a191c18181310c460fac49a8a3718c2302411c817f0b6e16c45318c6102160d2c312874f096e257408084f68e9f317c11c859b0e9e121421e80a910122bfc31888dd0a461d2c3aa894d127a290c4e3883a98c7317c4048aff18c62ed42914c63907a22cc44388db03aa21ba630c10d020e10f251bc251146d1d3e11c876d0b361d3c62fc80911ba156c471474f90122bfc318864d0ef61e04489874f0a4620f454388da95ff211447088e70a460a6457f8a069813081c17682a9001a2b2c1198a3784ee0c8a085c43b021610fa49ac36518111b36103800d000e272417682a90d9a28dc0d0850b159630241b580130b6a1e5411d81311269302628581a1087614cc26085b5002528de3668207001a001c4e482ed181228dc21d84c102161e540094a37840e0bb4006800706e60f541e983d7047204b4128827702321e2609883228d9b081c006800713920bb454d888505b61e24260806b01c602a421d83d506d628dc11c817f033a098c13c88090d9a317646e855f114d1b3642088a7009a1b3415c4c5b84ce194262cc35f098210ea62bc367018a10fa62ac65f07b21982536c3b514d913261da84c898a7)))) (q (q (ReplayFast.packedGroup 6 0x1bda526c50716e215440038173149931fe2e38bb098fb175c0da854e98f70d6428f4c7986ca15f41d24c718b0631c263bc00906e1319e14d8c6698eb0bbc4074c73865a1be437d894d11ee27641584c7187fe0e9a4dfc4ad137d31be0fb817c98db14042ad8b7298d70d942ba839e95bf156c56f4c6985f208d24bcc979160d19c61a38670842f14041a882170a3d319e34889e898c70be44c485c10c82190c33284c515952ec63228bb098c3215c4a0c30512822c1a4c5c8f7120a262a197c269065d248624880bf124131662de88d09893133c22246f387c21bca623c03514dd30be1e98c1f927616e41b8802f146519a662387170cd125e64bc89e895fb0c1c57e8146892f18c424b4b23882e2c8a604c827134b09a44d24c07831627a44bc876e97cb12bc2608ad492f70bd44bd4bd1904e170c2d8890e979316ec2d6890e978f069c0cf873a976b002400880130e212ec6177865e93e71f344f987ee971f158c5d4409b813617da5bbc58b16b12d9e320864315692d0625389de966b030c60f4aff8b6e243a571c1430fa9242e48585208d9b12fc565416581d22b2a095c41d0cc61b3208dcab50a61023608b811b025602340b24acb802200240098748958f00240d54ab586de0dac54fc3c1153700440098342951f004400980090e3929ee1b585c90a6929ce25784c1121d29863308c55095a243a520c0130ded28de43985af166928c62df83f50be9287634e85e6942f231425e87e093e712c42db8b129393141c0d28530938b05cc0e645e788be179a4dfc4bf15a126e625a8868931f116445241b983721fec2ac88068373157c2ad88a482e306e40b8496f882e2c4a3bec14d0efa0cb24abc2ab0e91253e30e859b0a5d07561b28ac918a101fe03f81d4825b01fc096427b80fe09ea49ac07f18b11db603f876c923701fc4dc490380fe2a7a156c07f0559213603f884c91eb01fc5d8400980fe0022008c07f0021230e03f8ac6918301fc50e427780fe09da3d5c07f0f55004e03f80128e2b01fc38a48bd80fe240a45cc07f131d020603f808082ab01fc0aa48b58f021da244ec2f112ad221621d802d0879220625684bf121d21a621d843d134e2e3a41bc45d08be228236ec6dd0561206e286864717c91ffe3208643121d1f6646e87d9114d1fce22f88a88fb32acc46547958ce620a42de88ea8f1319cc32f44eb919a1fac26188ec878b13a41e284ea8d9b233c3f684c1095e2d02331c4c3095a12fc3ef460191da209c47486450b82198a2f3c351142d1756472858111c508de26782368adf0bac32f44f5815602dc33f440388ce2e0a1f6c0a90a2d0f9e0bc81cc80ff230403f88bd07ce0fb42fa85810ad215fc3ff840311710fa6267830b1865009601280548773062c15c43b7837e0b020f4c1a3189101fe46081e90b3622f41db83b900fe22d43a085bd185e206c318883705b3062c14c8b7680ff07a42cd88bd05b201fc2b4857f113a22e440d883709ea2ad203fc81b031a074c2cd83e707da17f4131807f146222e203fc3e900fe0fb42b742d983d2074c45e83e9076e01fc1f68b31185a0b6445c85690adf18942a585d50a1e073216cc59b05b1100e5fa889c875f06440f042d98c0220da0f4c8bd0ffe07a446082830b0229ca0f4c7ff11820b6445e858107ce0fb40f485fc85b3206c45e840305b10c8e181899685b3230c1dc83af0ba60b642cd88690aee0c8a201c8bd080622e42cd83b707721d0441b8501032e15bc5e4851c8adf065c1f383ed0aae25bc434852785322b8a27ac18d0eaa1b3c219c04d1375100e2b685d4864729cc13189f11236279216cc577051a29ca14ac6d50dcd09e60c889d7156908ee285823a84c312f433042518532214204ec403013908ee0cf894e846311a41be41d5825a0034003808101c61fca0bbc32b1236268a096c12d052a10cc19185c3108104b621983b505b20bb40068007040e08c4007812d04ee08e454a85c30bce05dc4c781590f1105de10382ed0462003413b823302e610cc54a82d9000e003c130884d0f1104b621982ed001a081c118817703aa09440968279033a13d411d80e30d9909e600681d505da08c4219817704a204b413183030fea202413c80e3022602a43f8832b0a2325e44834251840e298c12841d582ee10cc176800d040e08c416d80e309ea0754128c2390b8620220eac279101105de0bb820705da0034288825105b6038c13c81d48a23074c219817705da003400389c9040e08c429382390466166c2e1817f18be2374288884084a300340968263060610cc16c82ed000e272410382310a4e003c128823b02fe032c2b7811301c609e2128c1d30b8609423a7cbf5114d15be47188dd0ade2102219c74f040e0bb400680071392004c3ca80e308651d3e00680071392004c2d882ed0462081c3ca80e309ea20240bb852711ba166c420829511c618065da8ab4898f236c0c8883e852b0a54176800d000e272410382310a4e23740bb84c70646166c4f787d28a231f4c36f88fd12121e0430043238462081c176851104750a561918231040e003400389c905da1f643b686470026170c14a823a898f131c19182ed001a001c4e4820704621fd414c874f0fb21db43238263002627c42e186fb13e608ea3a7c3231011131e3a784c705da003400389c9040e09dc19182310eda) (q (ReplayFast.packedGroup 6 0x15e40ea47958ace2722366c2c506f515c631285708d3b12d4366456f8a261e5220dc6450add0a962e08c2c846308c415243e787ae320a186c25507cd08fe303842882ef0a7c159414988362af40a48177197e08fc5938a0f061907b60f685fe861b20fc64986250462079c60c423f941e106c55e814902ee211441f86310c4a25b41858231183208fc0f3877b19662bba0bbca0f0a6e2af40a4857b0a26106c20e884106fe05dc5968b27182622f4532827106e211a40f7897682ef2af420d884102920c2c29b837f0af621140bb883308d20fec4bb8b0b03de07cc4ce891f0b36121448e813516d505de422879f105e0c320a4c14902ed176e2e08bb08b171144483869d1451128e2c0858a8493012c52a4149941e106c0a484a30bb620bc3cf845f061610344f887d10656025c31e82a114ce09245b486e70a0a134c26b86d5120a0b4c51480a1017219da4f8c45f028202d45e08a288bb720cc41f84691589128e20d8149157a107429b88410b020dfc25188330b1711a41fd897716160e7c30789a717ed128e20d845f173a1ce439886ef120a299c5148097016a162a124c2a1185105260a48177941e20f20a4c41b09be05242068453108a02ec18582990bb60af45b48c2917461b9c28184a28293283c65f8c0508362af441f8625061620d43cf882f0c6216040e98b0b0c5a20cc1be844d06a231f455384d309ae05dc0a4423f92262534160866b036a175c5994149861618c40a486f90df6244c4a6891914e20b043358b75093209220a4c30b0c6227c4196823f0291301665f8abd0b0233043cf882f0a6e106c20e837f061a20cc1fd839f12ee07cc0288c0499831e7c417841b08d20c3441945db85320c2c2ed8b68997f283c42044a3920a128a2edc2990176114c15e8ba30dce24142ed4cbd8dde0af265dc45f145132e60c58824996f17143814c818c862caa520c011001229025f3c819126a32023efc6410c861f7a534c5730b7222f4297852d005e0dc41da8c8f14d11b0e17c86648b171f44195c4bd0cf509c61da8a6882930524138426d8e02277a0e2c77b0f0a25343808a5d169e099c26b867c82ef0c2c3188177134608fc136877b0cfa244c36182bd05820a8c0e2430d861618c45ce87390e62251438089190f1a0cac19689e50c362974335830d010e162c5f34c7d8e722514377878d18fa0b02124c2490e2d32d623482a506f5277e19689df026a12ac5b549df87f611a42bf832b065a098c09a89df16d532ce2cd89e499632fd445145418c0e1502646cc8d0c8e00421bac9a706e932be25c865c89cb2b7425c84a9121e2fbc2724c338c1e18442bb85b91826269c6564c138aee16e445e852c97cf126431f49778b0625da5a8c5a30c7d2c9e2dc88bd06112bde280855b15ed2c5e0da82c288370c9c20e8139048220ea053c913129a0b0c58b866a811b03940468c13014e01ac30c841b19192c962ce851c958718e43e84a958e8e2c9a142c02906e109061858284847f08fc1208be6923f18c42fe85ff0bae166c48f866a850b133c1428aa71523251c4ec491f936a1932457ca9507b62a4412c891e91330c1c33f44218842148242fc48507171984322838a90a309a444c467f829a2b0c1964639908216ae592885e84a3091c2a041398272066e436886310d50626370872b16c104e631c8139118a233c1858631115a21fc3da88af18661be437d84cd129a23dc48c866b13ca186c2c583c90e3e1c645e98189030e0654428867e8313094438c85ab031206640cd8851853a02ac42842518322062c2d541398c72094446c830b0176241c31886d911fa253437e87810cd60cb419589e50c3609040a481390792162c2458b50928306d401e81f48c7318e450788c5029a232c6578941012d32be4628caf192b19141788c94995f0c2c3f08147828e1bec652c8f7094b02cc48343c58dfe1d1c37c894d078a12942744c2f967a30bc49d432984d2062c3418328990b02ec4834b158b6e082c11a4251861602ec12849c38152241a39ec5090a5d18e6466863911ae2124476463991ae23340a68b1510ae18e424284910fd619ee32289c28c73235c466845d0176262c37d830b115d176e30186390945129631d84a50e7a19ec31c866d0cd613442ed82e08c7718ec266866c878f0f1c1e48522974f24c4492c5a512492d7630c86490c8e3212058c0b1174e2d722b8c5710a1e329263ecc7d0cd506760ce81c903e932b65328370995330d446a4c03980624c257dc41715f526ce1858c9882d305a40e240c181820d644d98ca8995703041ac8ca90d3a10aa654c0c117312d760588b5c8f0f27a43c38304994f23dc5224ca583921542651c6e70e9a147a64bc2dd192e0b8a650c77913d1327e2bc89cc87e3177c38b876507e21a0264ec4ad1569326e36c8906993308dc3bb4acd85f22b3264bc13101e1245e1558916992b198462a865f096216bc10f4c919922203c4208989164b2c9456b4c93907e24bc4204c9185f2203a647c37d1499217e42f86610cbe12c42d78ad4991b0aac0728c2500212a960df8aa48daf06fc161427180e21b5c13845118a220cb263dc19318f51b3625686cc99172354644c57311e9321e05f8906990b2ad42204c8380520dca526c6250ac62932592c4c516492dbe2ae88a882e715442a5817316dd32062db80110012) (ReplayFast.packedGroup 6 0x192c4208b29065215ba0a2c30b027a051c42b863d029205143fd88331146227c0c887871142229c23284b516a222940dc8a38828b052451f8145100227fc26f8465096a25bc32086430ce62c4a0a2ca3f028a08ec0a68af51076318c603881e847708ec58386f90df6253447b8979060a234211dc83b15fa08ec23a46c3827220e2339c3f7178a28ea0a2c4df009a28fc0a4863d028e051423284b508b2240c09a814109ee132c33687910e0224f43b78475194225e441086730d8525e60c889e888eb32443e841458c9620e446384750322285c0a28978947f28fc42088d5072a1e1a51fcc49096a119431e8841072a25e459f89e893ff19fc40149c78c821a72490cbf50fcd240e31e832d096a119437c86fd129a1aa433680d7099602a427989ff15f622241fb837311fe16bc0044851829223120a3c9c7083a2ddc507814717191b2e0598a3e828f271c4818b77083a283c57a864516121b2c4b781470f991b2e20e8a0f0c8a1b2c32f8661131216bc54486830cc51b2e02682ef065a2a2437e86830d961f944288920961319145848c550cbe19842d784ad15a92e363fd883311461f6c0c8868296ef271c4818b4f9342210464c88d4961308ec63a49038c8a119425a832b11fe2eb44dc82ef0832105c58485bf0b5e0f044818009002619c2584c32b101221043f48825065305040598328938f05244008839138e227a4d2c149064e200441c8139065631fc3f0881d028202cc4d24a0b81661a6c15c49c7918e06444e3496f9006202423284b511fe21a42df85af12dd271e19388010272013422c832b17ae1f8211dc7f1107a157c026823a8943279430d83c908e62dda134c9e50c3616841e484a0827b04f4476826907d2235a134c4df027a23b445f889318ce210a11dc18d04d104f611d813d11562364230830b1932211248ecad310ad1e3e5fa88aa827b08ec09e878f0292233c1be89c7123a239a4e3c57b0c4a141c5a88c1915da152c0f38c04923b22ac22c83790292233c232830b12be1be44228777065a1bb409a81410d7e1fb4505844a8f1f08ec0a488cf027a2034455837d17ea239c31285630a0e2d44604423b847626843c786310616133c48e89c68f1f26843c7888318ce20ea551c5bb0a59048e23a829b0c621be458d81229343116422b88a08faf18942b185070a9605cc5b8852f0a6210bc15487d6929f22845fa88d28faf1644311830f8c922ad211dc13d061e2af411d84650af60c2c599894e8f471f5c3ee87a28d6706944954475828202cc584412385360c1c31886f90df61bc44a688f712320b4c52e892313ca2684091847501561aca11dc30f027a08ec55e4a0b89962f2a11dc83318fa119418587a11082256c309845906f2257c37c877b065a05043e8875d196608ea4afc9130366282a19fcbf510310c3e193830f02723142187c4df18a20524456887f18cd099e380893d169e0c3c0c1cbd3030602ac551413d827a0cfc13388ab11b211844d94267867e2fb409e88e118e2149c0cb882904ce215c40683070a221fb425b8b8d11d5099e19f813d11c231c429381971052119418582668f9702cc43d426785321f2c28887ed096e04b4176826708321cfc0628069057a0474489813512bd14460a080b30a21099e133843c947314045d14341818a047219fc13d06820cfc1f488a0867f18c422c878f06160cfc51c43418c620c2c19f8be9163a1e4414c8cbc867f0cfc1a0829918512fa626f87a2971b11942c082830c5a184c21d888506e60f3454ac5c30bfd1e3e3188b1d11621e3c0a68a94947331943d14911818603143a44683828202cc341832c827b04f4422426984d2244209ec13d1079282e5f482bc923b08dc4a388f08ebb12dc4ae8267887622140618342827b04f4638826718fa1352133c26709ab20ec1f8c30b1471099e419846504ce04d40a087f110821f442c084b7171a18b43098b9084cf14042ac875d0f3e20bc22c8379061624745c98a0b065a168c2ce81c10386011402586f90366135209ecc7104ce0fc4452889b10f21eb418588a716a2228409e899687e3099c638804d0c6231f41f8883a98fb20fc4208b5188ca24ba133c63117ea21e43d6830b076e1b9c48986e912321be43c6864f16ea2d3c1338b5114b91d761f283e30eb931c66288149119e052443f88ad064e04e426f8c6786161e8a1f8c30b07e1316e5fa889e98a3052441c4c498292232a61ec509187930b60178342978312d45e04c0995da152c0b98c058b222bba596c30b150e1b9c47b8b2c97e312d4510861318a12f5655a843a9783256c3078b3c965b0a6425a8933120e19cc0548b2c967f1b6409a8b3e9747319c205875097130c2c3e98b698db22cce4898776929f0a6431886d90ef629145ea89e502fe253a596c88911fd0236046814f898212bc48f413d8f221e2c3808919029e04f462d46b387921aca58ac5a30a35223607282d7019600ac4464aa59062290a538c8431812202a532c913129a2e2415e4145826a05121a4c00900260d224ecc94d1226048c4ec82bc92430bc417787ce842f156410b444f889e2482514c44f18911e8e58c87a287e3115c5f8429f87ca0fc2139c34104e502c614f80b0941f227464a49f38ab62a924f8c3d913e509be2ae826e8de70bbc58a4035806a1bca4e4c05318e1247e1768c8c83ab))) (q (q (ReplayFast.packedGroup 6 0xa964d5852e84db16e445e8c130aee32b2133c29b0d22248a130c195057108de33c829d030e0ac20f5c48b16a905362ba88e882831824290413d80da0c9c164406d827a01b438781408247115c11b406d827a048c0a0806d04da0534185826109a9053609e8123028201b4136814d0c1e32a434e8660829b04f423381eb157901b6036814d06160fa4422826188ae32620a6c8d904ce20ea036c13d0282119c1bf8abd00da31e40a6846703d71614316406d8282137c09e846706fe2af42c2812304c20fec585897713920e7c30886150c2600dc02881eb03e607bc1af85ff0bfa16442f585d304b205f43ae806c84c323ac420888f1176319a0a0c30b18e205044288bfd046f133c11b4141827a2af42c2812308d218b4628860f173609843738ca50281060e2338579030509b623484b5175a186432086430483221421d835f153d0716411812d123e1c720c1c365074a0e7c04a8055004600845c14123838a048c09e8abd048213540c183f111a20c2c5b4826c8307119c2c2818284db291448381970166207c17c87e2838b048c0e2812309aa0fa4133c8831162319a120c14907e2231211dc03d0e9a07b657583a483cf2d240598a92838b0fc446c41838e1e0d94316837f074a05360f78c26824704f40a48123029a15e45f888cb07f632d42dc81ed164d053609e8469024605340a482410b0a18b4309818312a602a45cf416187f627240b0418388d22b141bf84a31195048e09e84690476048c0c181e711d5060e091813d0476053426f863103aa1dec3c2894d0e022c74185851104ce1e8a091c13d0476060c2c2814d08d2048c47085270616065c41488eb07f62f3c14185ff0c2621ec15280a91495048e09e814d064e18c40e2885705fa0c2c0918b1d117609b43c84123827a137c091826793be223c63341c5829a18c409e830b038a2c7445d87910a221c044ef87dc838b0c2c0a684df04ce0714138c9a3032e264a133c88718cd07160e282ed0a221e8a0e2c81518cd060e11d814d027a32d412088eb111e1f0445d880903aa1e1449e8267030607120eac9e50c36166c24281d4848304f465a814d10122e2446e423b829a052426f88ad10fe319c467414d827a11a41938c51029a12d442083fb196a08c458589731392184c0b0810f12a5079e1fd823118d50536422813d08d221041fd857f196a08c41d381f30bfe17f4185859b0bae2794532877a828305243f0413d81ae04f40f388571132235c11d80d71086079c42b813d1152053441382f90fd602cc0a0830708b2266c49b414d83ce04f4193821905f612f40a680d7027a090413888e9167a2d9c609427181ae210c0f38857029a22a422c813d119a103458f80bb11d21b84609872b125909060f3885701ae210c14d8307101624543b741e781ae079c46b88a908b226cc42141e781ae04f411d80d7108604f417887eb016605041778645029a29c44748c130b722c9c4d381a711fe0dc20a6c0d704e2235c0a68c6101ae09c446b84cf029a090419388430272079c46f88a908b204f432582cd061623a418288270c020a0c44084eb0de605fc5054305832e31ca166c45905de0bc441387eb032e282a138c0d7027a08ec09e80d71152237c421827110ae0b34466830703ce23a418282830b820be447f87eb0c82190c059890f12460fdc36c89a90bf61d5c2ab856d0baa175c51e430591be210c42b829b104e065c55789e8859b103450e8b1e84e3035c46f8843027a08ec09e80d71152116417782f1104e1fac0cb8141141508de11b82bd152223c211dc4e511d1079e16680d783ce0c2c09e837d04e2035c4d0823b10ae0cbc1f984d50cfe0f1459e856f09861f8a11dc37d083a19145a783f3167a283c2428af5134208ec19686f90dfe1d1c36d88d306f2257a06bc0d704e2079c185813d08ca15ec316861312a602a40a3887b108109c60f3830b027a09c41958857065e2684336829b060a19fc4688c63057a207c3738197194d19b6569883a8657268420e8b4f141e1354182cc990ade1f8a11dc9a1047509c60f380d7061604f4138830510ad09c6232864504e226e42c086130c590c1625a8465060a0a8415e43058c7a244c37486f90f1a19b45cb8b0684e30cac45388410fd211642b741e781ae0c2c09e832706fa05243618305189230cc60985b9164e00bc45e81e706e23064138456f828211d60598964860b0c9c0a486c31072231c18287e10656215c14d8c49057a1b9c47b86d513d2276c0bf819703ee207414185c118d10c160598b9e828b23444628ab31075035e185813d028a035c42b83050292200423a814713fd11d6404830586fa0c9c0a483050d860cbc1f9867f129d0fce2b98625125e24ec4fa8435156a190c59e43c58c2e1904321827115950cbe33f88d4860b0c14624846512da144c4208b2d11c50ca630c86410c862f52182ca69028f11945e040d781ae1fec22c87f1028e326440141478292200432284b5167a202206bc9a5028e268406b823b9066326445040d7828e268420e8645009a08ec59e8a0f090a2bd419686fd0dfe1aa43a380d7060a02cc36d87e2860b1b6c41d423b828e2684322851310822354267823b03160c1211dc8bb0f82223c20e86450a26192c11d8305904a0bbc3c4423b829a0cbc3be868307e60f120a3c645065612d447f8b3d0a26) (ReplayFast.packedGroup 6 0x33a147c847045b0c5443d416187f615fc0618231196a0e7c21c8160828f0084432846708d208b2010c82d028e21c4010886d070602a44d0890706f21b640d98526828f02a401082c710da0e0c00b8139120e1b841be86ad184215c433f87d4824b290c36f89090d12157c0c885010a8626ec1c2851e80430494435802110de14d44164125804221bc4398b5110e2156423281090706005c05486c3172616040da862d105a184c30789b910ee051c4be85a50249051e14781f4804302a44398573004221ac2328109028e256c4ce859b105a049643b802d93de241a010c4df01521e9c433841d081a114441680c901ea0a643d2890709462c6402586d9024a244c5a186ba802f21cc0158021005a1a14436869910ca005c43785730a621844283895b10e21194435882d038f32140ed8b9c802f20b40e3887710e60084016868510da1a644328017015214d443580c516a21f5443885010ab221cc5a888710f4e219c430863108b2128c1bc8b93053221ec09f81c10c1a2c8420a86748d3311a437c45358152162a0e3c68510da00b4010802b015221cc29a882d05321a6443586f3125e21c428081c70df221941a885590de91be62bf8b94838f20b40cb8813038e032237ac991056d1bce234858b10c91a662328699096a28dc20b88848d0b20b426f86f3105a02a43428939120d1bce06281388d0b02a429dcc210fa914d6439886f139615cc29a422d827220b20f4c3030245023609682ed011a08b40f4873683ab142c495416f891e18c4267840d02461a14553831d0636052c39c87310d2a1bbc4828b5f017205ba0c3c573030e119c0ea83650df21e1421f893d1385061e14c86310f4e219c430886506fa061c43886250a0e152c2a885d7036a2de44a482be830f048c18d831d08ae133c14c863106f2112c39c8945127a1bbc3c68187057e2de429d896a892f050c24b430f8c8e0c3a361c7f5196a24bc4328bf510e11a6e319859d0c99199e1ff85fc8a4f133c225443785421bd437782bb05a206d46374301853624c217dc8b91531099e1058277047108be176884d040a313a116c12d011a031439b41b18c2e18643208b3b137e171422081090a65059e05a8c20822302ec059886b09861f52084c109058d043e23381830bd2287a084c1f110ea06c40cf800f02ce00ac063810f022204244368465045904260d8800f021108b6436887316d62e2c3168373149d06c601587370186059c43a81b110ee0c040d2822d045e21bc439882d015205fc15c88fd0f021b643ab80c30faa16045a4886d0bee17fc1fd8b510bae21942938870836302a40b3882d02fe0ae436c891303620bbc42381ef853627420d8c87502ce00ac39b80c303620bec2bd864510e616e432e8439086e14b40d6c61112b5059e41686fb10de21cc015817f02ce06b40d7874303de031c43b87f501521e9c4338861025a211c52f86d911fa1bc44a6878104ce186c5ba876b0792199a133c86d096e21d42328b51196a21c40dc85010ea2102c13346678c620a6c1228b0509121c7c34080490296033a122c31705a2091433541ef8de6031a0b3c87510e620b437d886f015205fc0b3886d08ca2d44118887103de26c44bb86d910ca244c0d9845906f215643bb844b0cce2c0a0b3c6fb10e61604416802b02fe042400780c303621f540f388770d36262421b86c2821320b4439802b02fe1cdc063816702ea02a44d886d90dc2244c0d986ad053202a43d3886710c2115c2678777088e299c15f80d101a60c0c123831d082a211c0a581090cfa2f3c33c804510c91bee439882d005602a40bf82c7033e1cdc05280c30faa0ae436c88fd12261e0443a8c8910ee2d24436846512b61ddc53383030f6e211a37cc3650c3a105c5648a6b0b5a2b4236dc6650db61982379c4c312aa199436dc64312691b0e307862c8d67191433046a98c8e325a34dc6650cc2190c51b469988ca12d447f86918c3210ea341c2990d3119fe06187368ce716845ec466d8abe2dca046c0c3011918265a48785127a12920a8c40d08a60a6405d830516321e9452c811f010a12740a8460196ea168441040f38832105c07945fb832207922ddc5bb0bfd0f1608a88f909ed02561418581034a1acc2de81e30a1617fc626809500ee07441e241e9834601a40f4884f0baa16c4004408d85da0aac04645d5895e30322c2c5b50e7915be2e58afe8a8b2ad455145278a021564479451b986a2982288c3d90ba113ae39c87350dde1a8c15f86090a8913962578b2e89ab13042578aca853b0a7415980ab046d06560cb8c00830f29140c38a45032a295a251c69b120d122e0cc89e687f32cc455685af10490fc60bf89b0878b15ec4bf426d878a02ec20e8b2704da05fc5de8b3d0b7222f42ba8a2287d302d45df43d79032172c5f343c58b7e32ba1b8c8d111422acc401424d83f209321a4cb2b0e8216bc46e42678c6e099a197c9a70b8a26b2196c3c100220d22144c3f905122a52178c3e305e10c2e2298c4715e62c02092c12506150cae08f80d082df2f845c2816f0d2d0c2e08f8bb2860f224c3e288bf121e0f0c4b1430581763214229869a85fb1b640d98aa685e30f84222416f82de0afa166c2730a3d0a9e15389e283d7190c00841c7897a2b320bec1c702f906160f582730a3e061428d42c98c8e3092142c3d70509)) (q (ReplayFast.packedGroup 6 0x234c05987e7096e119421e8419082e184c31089bd1112110c3df862d03b605fc0c584c706aa208c4ad852506d6025455a871d038a08243b0859904ba055427e83c500ce101a0edc385107e02ec46480a900fe234c05987e7096e119421e86130c5a102c221815d09fa13dc1cd84cb0532263c15881db088d0076158863d0039041e17a8c22819704f416288708193032408080a501c6041c06588c100562a5c19c4101820208ba03fc07f11c50a76054802c84b319141758660841f1b8c3c241ef8dc21ab40b041cf8dc21ab4357407f907e01fc42c829b053a150c403819105621b6448981ee80ff20fc14e8543100e064409e887108a20ba403f88a50372073c107833904c601342fd8ca70d91083e181807f114a20fc2308c98839f150c403807f114a20fc14e8191026a118402680d5194e1a9a03fc13d10e2114417485430f7e155445c807f04fa09643238c410bc6083c15481ce84b304f443887bf0a8611442aa88b905d201fc13e8339107e23942bf84ed053215c42ff85f707ea096454780e905b515c64738451053a144c09e88710f7e15c42e98a8f01d208ba2b8c29d107e170c601882280ff04f443887bf0a8611442aa88b905d2213404087ab16fa038c3db8571042a003c003807f01962f3c4724571827a21c422882e90f7e150c2aa88b90102038c3db884d16fa208c3d5883f053a201c0c885950596106c5e788e7119218c42d287268aab01dc14883ff059615fc5ff4451827a21c43f3845105d6239c41f829d0a86201c0c881e688a31f9c41f829d0a86201c0c881e711ce19143308c550cbe16bc54784ad08a2232228dc1430a3513b632284ed0cf5150e09e855510e1053e0a78116894321341178205020608e214ec8db027a21c441f85430fce0a7446484a11092239a250c5b9182a0bdc250865e853b150c3f388db027a21c426f88e5053a1b6437089130d5a15c409e8871107e22dc44588a5058a1184403804d0e360a6462280d3057e02dc0558552853b20fc2b98299056205fc16288071266208c2de828705e624fc62642618ce60a7405b82608b03130c2dc82f70cc9150e46d88e50a86229409e8871107e0a645c088c90ae30b140874543827a21c42a188070aab0b144724543907e0a640268143016620fc2308a548a37118402686ca89db12c4262851b0cbd133631e89668297177c3b284cd09a20a7c38b849309da052c34040a381ba028a01ac33d006a1c240dd8bde8a7704dc06845358082007a28dc5af151d12863218641151d114626f86930e4a059a201c63114ba1284335434180d20d021c2c13d10e10d7e176822f02310d562bc840285b318c416c42e182861b2a0bbc0ab02ed047e2838a18803302ec14c87230e5a244c0d9893d0d1a1ddc15f8a6f056a034c068832b048e2a1400c8085009e01c41bc86c5023d0a3e14d8b1084db2b7428d86411101091631e82d313b6036c06e8ab083e71d3434b8355033710542098b87069e2c520b5c2f513110076122801d13b60b4c335858f02d60284000418786ce0d7c54d415180da02a405981510c4a1c3c0c3819b05ea0bac3e781d7870a025a0cdc64b0336197c330812b0a1a16442aa419b8c96186432087df025625620c3c2f70986255433281698c32190c32084410f7600241b94151828e1f9417b84c312aa199430c86430c821eec5da4147802e21d208fc1d702d104461a58388812b03141b78442811b1cac2154017858e21cc2c0882d002e18a404688651616119c0cd408d90e6160400b882d0706044443b808d10de047c436846b012a061c409411f853211343d3886709be119443580bb0946241c43d87a502a2021408f86d90d7a244c5a182e0811b20b408888730b02005c0f9828f011a11942c5886a811b21dc1c1844d10da11ac0a38271011908c60a184a283e720b4088887710e6160400b80bb10d6119443680b30faa0a645698847180602360468872822321cc2c08017089a20b4118886b08ca21b40f9886f04da02cc08887d5141e2b344238813070b29d4180426d894621ec0a183150faa283c42341f3905a21cc2c08017046221ac232886d099e0e0c1be844d07e621c41bc844b0e721a343778a67108e191444e81f3167908c61c1844d083a02ec58c858b08d60c5443788470c8a09b20b0c0b3184104e62ba88f481270fd41294017802e21cc049886502c221b4230892f0c5a21c430983790a4e1ce4398868d123220b409c843d090a186c43b84c303e7044429d41618126219400b8873125e18b44388613105a05840e3886a82c3254c4ae843d10ee1f5424280b314fd024e00b887301260fec0b08bcf046232d430983a7087a07cc5a0416190d6114c4398093105a21ac05d83fb04620e9c1cf803d069610345b64093905a21b400b887302722f3c309843f087a0b1c22b8365090a21bc0498877098604440a3cae30945024e14c886d08ae133c439849715a62e9c3ea8847011b204c4be808c802f005c4164021812601dc1ff8bfe802f21cc010886501521e9c4338861002e21b409c8457083a04245e78c2710de0a64251887b056604ec0a1814b062a0c6c47e87d5108e1e04507865110ed005e00b886b0042219443983fb0afe051c58585e9074e00f43d240178042219443983fb0afe051c00b80a902c208c406383a7096e00f414c84fd026a) (ReplayFast.packedGroup 6 0xd9c44e83bf0d520a5c420819713ae148c62e80c911d1018e2cd88410532018c1a5836f005e00a41b388dd06b608cc13f8809072a31741b682b080c7166c4758841053a18c42c4800500c6076c24284b711aa19343bd8783036625343a382570c42042c47488eb0c62113403987c1111e119c4538bcd099e149c5bc831b088e139c1bc8413053d095e47583231531076e3bf8c3905f5018e1df86a90c421dfc21f84c908ca23a2016c22910e60f74016806311d6166c2f9406385b6095c03186210efe1eec23f8b2e80c70b7430c81da805b21040f6802d0fd203140318c390baa0f64597402d91d6166c059802c845321cc2ca822907bb096425f84ad165d08a62ca887304520f741ec84e487bb03142ca825711d6166c61c877f088607b461d844d165e0f7408e815d11aa1104205894b13c9095e1b783d50b9908a64758595000e00142cd887311d214dc1b782290a22174410a83b300fa095c078858b0be70a74420458b96ba1dfc16f422986de16542cd82290b92024c5978841082e27943c2893d138600ec16281c48a6f23a4475859b11ba21044f787d301930b14404400380060322080c0030201128600184a086bf000c1af42678006099a17dc00305f508be001822e830f000c0c344e9800630b226dc0030ce109ee001827a88ab000c42643f380061dc21e0c0030ff10ef600188c08777000c360434380060d0a1d8c00307750d560018994868f000c1de42e580060d1a13bc0030ee50986001827684bb000c1d8424f80061eaa0fec0030e2907b600188b88103000c04041db8f762cbc2e6847d12a1054612781cc82431eec59740938742150c298407f8392114203dc2f7098626dc59c866480e7134409084e88077119c21f4039816617ca01bc63104c1003624e80bf00160adc37088fd0e561e04523400b8c0a182c4e9400383b61f1c0068003001601cc01c86f70ace000c006800b0e420a64001800d00161c2c0df80730f8e00e437b8467007600dc0c18711057e14042ad81910dce00543a6857f03d901e665182be807300340058003027a1cdc03c873f002a01cc03d87c70e1600ec01c804d17ea0fcc03f872102a2145a03cc00b001a000c00a807300f61f1c38581fd0e92024c03c803b0072133c26d8bf515a614942c588570782125c3898355164501ee0068003001607f422a874880e70034005800300e601ec03c897503fa1d24431872083fb076c00680030016097401d87c7002a1b3437b870b17ea18940fe407f8f7a0b9403f41558a6e0552010c537004105460a8807e823f047c03f432f865e01fa33fc537129d19ee29b89208ce71f5c03f43f387e601fa053c0a700fd19464fa807e8c4b2d4403f45eb958a01fa0cec19d00fd1796617807e82e705cc03f45e3991e01fa2f0ca4d00fd177e60f807e837314dc0dc45d38f2a01fa2c8c53718bd163e40d807e872f0e5c03f458b97f601fa129c53704a5078e0f1807e8ae32bb403f456d935a01fa2b5c85d00fd15a6519807e8acf1c3c03f4565927601fa2b1cb7100fd158655d807e8abb2bbc03f4555925e01fa2a8c9ed00fd153e4fd807e8a9b25b403f41cb839601fa0e4c1c900fd152e2f2807e8a93178403f45478a8e01fa287c50f00fd150e2b1807e8a4b189403f450d8ada01fa283c56700fd13b62b2807e898f15ac03f43818a6e0e020e8c53703a111462a7807e880f153403f43ed8aa201fa1e8c54b00fd0f162a4807e8747143403f43a18a0e01fa1bfc53706fd0e6e29b85ea84c7158403f42098ad201fa049c39b0f5e098c3e3809308ca07f6006800b00061d9c09e87a90f8e0b143cc87a103fa0822049c0790766098c04983d107b20fac279439b84c6024c1e883d50f8e00ec01b84690741098e04983d107aa1f1c01d803704c61ebc1d1857f0f85098e13187c285cb1f1c01d80390c4a2e3a131c7c700e601ec03c8093001a000c0058749076a0ecc01d803903b6170c3cc8bf5042a1efc31285690aa204f40918ad30c2e187c3d4830305ca27820fec3830f8e00ec0e98bf5149a1efa049c7c30f8e00ec01b800d0006002c049855703b61e640fe87af07ea0e6c1d1846708d20d843b387490f7a14a43d041db801a000c00583c503b507f62ab87c7007600e42ae855f0f7e1ef43128ba881271f1c0fe80930f5e04f43d483c50f322fd403f41fd8f8e01cc03d807903fa25d409e87a9078a1e641da803b0072189438785690aa224bc3d786170c3a187c283844d009a1ef43d082630bfe0f3c1e683ed0881098e3d083c50f3201ec00680030016098c1438331066a17ec3ce821505ba1b2442588f7060107f609e87a9078a1e643e3803b007200dc20387bf0c4a15a42a88507125e1ef422687a1156607f43d7834b07ea0e8a203c7c7027a1ea41da807b0a6e17ac04987af0f4202ec1e28799037e1f1c092840715c21ef2049c3b50afe024a203c29904c60a1c3ce818b15010f1616287c687371f1c01d80370afe0e9a1c2c28d0aee17fa07cc0f901a90d5625784c10781097e05b8b9884bb0034005800303b5082655987bc83b704f439b41c58e9e202203fc07f11c9055612f85ea819712744c5407f80fe032c40340c9823a03241af407f80fe238a04ac04d0f4901fe04a81d3107e01fc4698cb5114a241c02686e10d5a263c0694095907e02ec46480a900fe))))) (q (q (q (ReplayFast.packedGroup 6 0x20ec0bf81a9024221544f486d90c6e029e18a80a682cb003400d88d5007616f4131856d048e0c3c0b28854848f003400d88d5007616f42b481a104c615b427484190742188c29288d682cb006c01d88d5107616f42b4817f011b29d44f4403b807600340ed88d7021e076c33f88028077076c40188d100762284137883a8077234401d88d680f3003c00380c6807714040ed88030ab623540068bcf1076184c0c88277053206fc054803b069601e2039c2e704c208ca006c8d5118a235c006883b026a0c12006c0730036086400688c5027a21b45b2828703b6200c104883b0672091c05d830311a22a943bb40738036086400688c5027a21b45b282870fc6076c401809d0c96235c41d80bb011a0a0442a816506720c0c14e8a8714da1b9c0aa88f70bee01cc62c42819076076c4018275837e248c060c6d912260b0a006c83b118a235c0468bfd001902360ed857f0ae60dc2006c08d001a231405f809d01961d6400d813d10da0a1c0ed8803018216f42fb8299037e175c2a08034818323140ed880311a200be0c8802e811b231405f809d11ae04f443681db1006006c104824711a2064415c86e10e560fa2006c8c5017e027406587310dce127446b813d10da076c401801b0aae030412388d103220ae400686e10a320232123c2870b7a0e842a6856d0bfe0e644c640c185320302115c28104ea02020a7c0e5029d059600d82f3094208bc2e185b102c9076e09e82fb10d9006e00d883a828b08441a3401b903e08ac46a801b11ad0306206853c806b02fc24e8a58803700d42b981db0a260a6445887b91006062c53b86d90dc21b7c48986ad0e561a2406088c5017605141c18bfd081a1e941958a050036012412381b70d0d051605d8a770dc21ab4450883715410306401810f114201344dd852507420df454e83ec806b0a6404e88d112621b7c344890903b6200c6368525041200d42b388a10abe19b4026837d09fe0ebc0da83ec806b234414c809d12621b7c48481db100631b437086ad0db206cc48988c5028a155405d829911061ee4226832b081a29bc25187a50182021401a422b827a21b404e881f04560d6c13888d086b70a641ad86d9129a235c1b388030532281c2a18775036a14941d084070bae261404e436791ae0a641ad88fd0f021b644a6857b013a18c433589e50bae166c4b888d486b7235c49981db100508ae1158299103e1b9c47b893305f6200a191c365170610bc22042fb858a235a14ec7e303da019c096815905d204741af891111190a4e13083bd044a038c1af4277853206fc4b08a42848b14942878943021508ae09e886c813b027441d42298b7215a204ec09d11ad089e34e8240841b19041d185490b3107ae286828d0b5e15242fb41e1854e09120ebc2f50b822b644e3865e829307b416f41218552255a04ec09d118a052404e88d910da048446881e105ea075c40f41e1824223440f081d7832e2314090886d03ae02ec46887b911060b14039829910061b6448981b317fa103415e80c1140a145c537831d037e012401a41e1918a048443680bb11a20b1440180730dc21cac46287b911622ff42068ae710be2d820ebc86d07060b141b8412190da048442b82eb19150486462886d19160bd417b812082fb0c5458c4121903e04843f1412986c22eda090c29b10da0b14401818b01e302fc53a82b6813b236409e886d01e21a74090881f02520b1408788a102fa185c3218acb156a171460a852d0fc602742a1417d967a2352094c8d1027a21b4078869d0242207c12c81d682430bd436d88c3143619843a485cb03d503c609e886d0c82041c4db881f0fc603c445081290cba16cc46881db100605f429280b3009a04820bec80302fa23420edc13d058a21b2078c13d10da159c0ed88d102fa03c20edc5b30a12327a0bec641027a21b45e1831519520bac42b4129914204a4292813d10da19fc0784129827a21b43208107103e26dc3f180b3013a0b14401804d024223442d9854d0a8610d42b64121832e0ae436f86890abe07840da88d5041215aa04ec13d013903c61628802813b02cc43682c51006062c1dc804d16fd01ce43682c51076290c4014063858a04f443940598a260e54404802f837e2812016c2a9041a05f2014c85b00e621cc0148841005a23ac01788e9058a018c02c84670c5218ac1be81c50a1e15c2031c59b0539016602c8417165e0f641ea844280b31eec21e8b2f0ba2081c13b402d91d600bc01680150832018c0908b2f0b9a174432482e305be089c115830303da0ccc42088e9058a043c0788059094e0272090c41907b20f543dd843b0152030c22687e9108223a4232823111a9042e0078207025a325a078c81706be132c3f480b3120e2eac36c40a5899e125a039c85b10e600a401783dc80c700541f980a5024100be01683bf15320c0c017834907f2210414c8b69126100be0168a9906062104475859b13ca2ccc3bd402d85520aac00a40298b3608a4016859300c60b8c16d8621108201cc475829d060621cc474812311aa119421f833106de00bc014823306b501ce114806310820b6c181889d0f961fa2031c873045200b41df800500c616dc039810b01e201f403a81290262076c474425791aa12d435941db90e60ce416282928217130c06281da80e70efc03183f9069216cc002859b0696) (q (ReplayFast.packedGroup 6 0xbd464480f1101104262328c81008e190c32086170af204a4296801109d103c606b8c81143601e430b80f10a5a0f4c15240f181e21194023817f0a86191404b829b017610f415a40f188ca035c17a8c891081035e322846500da320402380790c86190430b864b087e03c441680d7021103c63208643008e10fc235812908ca01e432280971902011c0bf8c1501e202ec14d846c81e30a6c07887cc88db0adc36c89130dae178a084c52d07a60424332446b88ca11a603680168253119464086170251119600781e1827a21d2098c13103c1052e098814a806f04c401b416f826205ba0cdc13103350066098801883e704c40f9418582620612222c131120109a60988268859b04c41664273826209ca018c13100610eb60988c10869f04c41a743618262154a1a9c1310d750cee0988b2080c304c403043378262258a194c13106750c1e09883ac855f04c435b427582621a52038c13100e109760988ae683e304c438c41cf826219f2027c131009d06ae05d88cc801f210c0d5800f008e05fc32288570dae1b9c47b89e883571ffc4218c810ac206ac007804702fe191420488571152073c60a87ea839f073c4f441ab801e074c03c8c81008e05fc32186410c8a18bc17b82f5087e0f0c42b88cd104e210c3f5829b017e0adc36c86df12261bc436b83150ac20b4c45480dd03e1042619b82ae81330cac1d5400f8132202a002c005001e06aa04cc7ff01320bd417b83c300f23204023817f0c861904322862f0c2e069c0cf825d013e042442b88cd104e210c3f588a9053602fc15b86d90dbe1bc418a81f182621f1444982d305a20a9c06d80df03f20804183890100ba0d4c29a410986c2306a04cc047101607c46408617013214b2023c6430c82144c3a08079008e042432186410c2e14cc29786650af20f4c63b410980f2185c32c852f08c6011c30b86590a5e15cc19488090212011c30b86590a5e15cc2ae864510ae04f413a887305ee1fa213ac0bf04e910f641886d6808f191442b83150ffe185c3218bf30a660d84454834b0786042403c83291016233432288570c5e011c48d88e8808f04c409e88750f8a224c14d82f705ea1fac41380bf03160adc36c86df0de20b4c16882a701be0374100890100be011c00f43298c2e0c2419482c511d10ca609e86430c82185c43a8ad10af628420a6c82d058a210a084c6430c2e2be4421852f01af15cc420409987a6199203cc0990212210c09e807910e90266194814d0706042406b8573013201e44204329821219043218ab50889053608486410c862ad40a68444821319043218ab50c32185c21e852d0a6227e42e286570022110457c813d06520422063c0f5018d10f63208643156a186430b81f10a66171432b801100260024220813d0e6e2be4194c0c701ea19043218ab50c32198c22086170a261d04299852d005601e42bb819f0fd22cbc061825c80f3190432185130e822ad430b852d065223a42c086410c862ad420e86190c2e16e4299843d08822b64015807903550ca60a685730af60ca4404414d829a15cc2bc88a6829b053445443298652144c026846508d201ec3f4446988c2013465c82e0865309dc137832888cb19043218ab50c2e171c50d85330cc609dc0bf846105c1118e46685731195111632186410c2e14b429885c50b8e10fe0098ac6887b1ffc25f88cc8007000c5be806703d910de09e881287b30cac17d83d8886b13b41d089cc88130ae4332440586b617fa098c1311069100613b866087fb02040fe854b0bf90fee1d98544844f098411343f78aee1d8a1f9c4df08d9058e26f816287cb137c23743e389be11aa1f0c4df08090f7e26f8408801b13e400643dd89ee00321ecc4f300190eae27e800c82bf057c006415782ae00321cac4ab00190e36254800c86f7129c006437189de00321b6c4f100190d9e200800c86bb0ff4006435b87f600321a3c4d900190cae1fb800c85f712cc00642f18976003215cc4b900190a7625b800c850312f40064277896a0032137c465001905760ae800c84c3118c00642478a9227da118c28d0671089e30c86410c86089a098c131117d047e0d2811e836324f4642413182621ff40d8889b009a0a6443e83ab0f620f8c1f083df08b2112c39c87350d1a1bbc35080d3057e0e241c680bb015602dc0db855f0e0e0d720d8c1310ffa06c429283e307c2159c45680bb0462114c222800d0e72288449e8a43116508c622e80bb053204c43fe82f109c61ce415a868d0dde2a120edc469001906c604e81b103b6003422b87fd037e0f8c1f283e109d6112a0edc2c5117d06c645f81b1058a0dfc3fe8bf511360dec45d41b1827a219a098c13d058a219a090c41b10ad03ce2b3837c813b04f40a340998c86190455a81b0807702cc118401b87260e4421f400d813a234401d88d5001a076c401801b11ae08242b3883b0aaa2284226804d0a2e0b1c05982870fc603cc22a854b013103ce006803b11aa235c10485250ace15541be8651107622840ed8803009a0274468844d0a2e02cc3f184d5003608641638b65050e04845be811d022e0a741f3813101e61102090c09d11a2076c40180a911ae20ec0c882b90dc21ab40904165862a10da090c0a90076235400681db1006159c2aa88a1089a2a8204ec16511aa006c01d86150b7a15a413183a1013a) (ReplayFast.packedGroup 6 0xf5421d85bf0c1e185c3158570888b0a6c02a80c3018a1c4453a8930871709b447440a78c7a029a18fc4870889013e027831b05790b7e18f82de86ab0a8418a863d05a6120c266419b8c0e066a078c26101e1049e4ec84d1024d0d4e1fc866483e318cc31a81f0867f011c330424f8a160d4a108c48b03e105d6055836080ab0154407833f02ea20a43cd808388ba11e202ac81d101e12a43f7805501062084413805506fa206425487ef067e2fd42a68673071501562548827104a05d4414833f179e15fc23385670c2a184c30785e9014a0b1c01087cf15a6048c1fa83ff18ae215c181805505d230ec16e8ba506aa0844381408386fa206419f8457104e20940ba8829102a01342af8bf50a4a0824328813d014a204c3e783110a2e2b4c09181b5016e02ac42b831d08a20fb41b0854b0a1e020c10a824e88f3006423c44d586f21326339854c897b06fc528443781e605ca0bac43702ea203a1c5cad3102105d641382c5097a1f3c17b817510420cfc3f78529103a130c569838a897b05d4410833f016612f43f781ef83de290a25ec2c5104d05d640784bd0f9e05d419f44bd808e0bdc32f8661096216cc65b44bb8032179a25cc3cd07550cfe4138437067e0b143f7433f904a209c0e9833f104215cc25a88190967076c1ad84b30bd512d60e9838317ea153413785e2867f203c4128827067e12d45598bf5103a149425bc26f0c5912d6412833f104e10dc3cd881903b60d6c25a8567023620741d580bb081a114c00c8bba896b20640e9882509670dfc010433f904e08242bf833e895712b4321841710d112a641382c5086d129e0ed85ea892f017c02e82a10261029622b80a487470e8c2cc446f8dc21b7c3958909144911b631e8733060111ae22780bf135d119606f80db066d118e1a68336887f14042ac8a0884af0bac12b43238afa0c8a172c41905c910f615c838d165d101628088dc87370e6c08b43fd84c20f4e1ad83aa879f046c00643c181da0b6a149c7e9104a0a4c42d439d882a111a1cdc0e303f9009e08b802702310e660da8a5308a1057e305844681a3011c59e406d81a201b406941578a0e057c08d815706b602042a581cb047f0df4228418f831e02dc4d840bd817a0d6411f8c7a872f1c6c1b04105820a08ba1b4c3c10291064e0c98ace86a715f44cc430d84ee19720a6c14d03b61782159c1ed05b9052e06e80df088905161418a1282531a8c4f9411382ae057c0404111827a21aa043c465167900e61758c3480472334001c839058a200414c8003037e25841628801000620e414c80230c5600e4158817f0316064440e88c70b0a2a342de839904a500e6011862b010e000c1628801107200e40bf818b0322207446382870b0a263454685bd156e17dc1e6839b00ee0f8201cca451071008e00182c51002316c04389c1058a200400181bf107218442f4862717ea227c01083ff00720e9401e8055004614c4463855b062100e616280030bd2189c4008bf5113e0084267883908ae0a640df82bf0dda1afc22386070dce1d341a5839d00720da456f88c68073000c162880117ea227c2f4862700420fd422b8839053206fc15f86ed0d5a00e43f086e90f1a183c30a87450222265c46782f711e90446181831510a60ba461d8ba505ba051410f408780060b144008111010e17a43138bf5113e00961ad8021873e0e9c01080248223076c62d4087858a200441c895b0251001618a868e8007000c31e82090a4a20e414c82c5100200144678087103a062c1588c030db2231c1d080a6810f29d414c82b10fa605fc46385bd0ab900161048005103a0a1c0b585c115b2190432185ff079e087a002c003062a0b1440088390eee17bc37340039072214c0438555089a000c4678a0f00761f82001c555010e214c1048525058a20e400188c7000a0e8430487e105d20444535821f01d2048c1818c3b05b60aa41e0830d06d20e5c29685bd0b2d044600188c70742021c31888390aaa11341048299058a200443f889f009a17844c68377103a062c15886dd0db21b8447e84890926253435c87810c9e16842cd86690ada13840884003810e214c41c8299058a20040c88c0303ce20743f0828705e6000c5be84a1045e03a4159400390a620e414c8087180620742c782c5100206440f387e105e618c42aa844d04121ed443f830303da0ccc03382890006087c242847f022602a452186d90dc223f4489894d0e8e1e043ba8a5d0cd61a6c0dd814a810f214c104852510720b1431682090a4a0a6440087b510fe11340ed814d113e178402688c70322157c28b80b3015602dc3f08a0f119e18c418881b5036e0fb433a84ff03e61b9c35386c9057a03542fd8087067507ce3a68b2503e50c4614c8969075d0aee0df82a108661b1c15d43058c6e249a15ac15d072a0032159c5c30b62087a0e7c583080905f602981f482eb050c0598457094505360ed837c82531f4c46340058742152461e89eb0b5a191c2cc858f000a05d4274411b82be055c1fe4109987a046a078c41706f623ba06bc679039d01e614d82b30db2244c18984e3057a0c143d2831100db02141a940478c8a01e4232806d012e011c162814d02fa21aa023c079008e118c03c8c8108ca01b443586410c86087c30b852d07a60f3433283350bfe232a023c2c7008e035c0d0810908ca))) (q (ReplayFast.packedGroup 6 0x1a2416180ad049e00cc10d8b4485671d5439680bf15c908161028054846708cc02a42a3877a2dea12bc8eb04ae216a14ac35b0aea17fa12bc25705d6232c02c88dd067e305c21e42878b720c32139c36306e901c6038875e847f172c17a8287115e2b62108c607083e104420782110de9046e1ad84c7023508be2bb82a483bb16f402a41d980761f6a096c44d04b2106c325803b025616bc3f441058166128a080c321078101ce096810502b211541178101040a0394081807309d21dfc2208619056505d614382e7067105362b28087193a0d82019c3a9006200cc5dc83a903b205d40a689b082eb02ec222414d8dc21ab40ee814d089a034a0a6c3a9037e14942ab862c80f705342a64033837e0ea42928557006212dc13983a9083a2ee419381bf0a4a07642ab81b506fa11441f685d7074218b4226829502ea00cc11f818100f508fe2678c0f02461e4418e823e806707740df81b70066157c28b833d09ea1c3214ac8870abe21e20bac29903ba149c39c868d0a7205d2139c3a9037e159a11fc68d02e9053e0968b350682053c39d423b8c620a8418a8a67052a0b4a0f4c641186906964a3866e804f0b9c324815d072a03a408c802700ce0da20d0c3a1179227342b68ab50a9208fa0c9c1a100a905d60ee80d3188a02dc0ba418d802600240088344830305840598c52822b238423084cf022900864558467101a225c3e4810f0ace23841bf81bf031a156c28088eb0afe00841ad8031032604ce188823b0dcd04562af804d112e1f24018851703020c4405b80ab188a0e5a037c26f02ba0a741ee83ab0886261c1e683eb00ea04cc08b811505e601ba0b3c29b1701057e0d2805481ab00c442140ad85420c544ed403180620a8c41e80d506a204f4416884106760b143f8804d0abe08242aa844d0a4a1e7c2068b6d017202b405a87d102be2a9c26981670c7a0a8418a81e91852063427f8b63058216ac422416782ce03520f4c40d0c7a0a8418a8a6718521b9c13989050e9a0f1c211415f856a0356018813d105a210419d82c50fe201341048555089a1494151883d0f3e20e413780f30ca2133c0af818101a60354054813502861f445f2812315a60c0c42b82e907360ce20c0c18d0abe1a9435386ab03661d34344839d088e0604303841316b60d3c28f415f908204f4416833b0412155413784cf00620b143f8804d089a01540f480d50d4a244c0d9894d14ce215c0af85db057e21141cc85d7181d07a602a884106761554137813d105a04d40a187d103d22df219dc13d105a0cec01842a3827a20b416282a2871f2a3402a4361808e1792151c7f106c20a8c018838317ea0df41f1867315a620aa1b0c13d105a2104018855506770b145fa87f0854704f44168031096a0a8a15ac73908f21bbc533882a830b0c7419d836117bd059e42b803108be10741c1813d105a10341be816708f2111c5ce84cb058a17843f8883d009a0d445b680b50fa20614422828104b1061609e882d083a00c41c1837d058a17843f8804d081a117c41e835116da02d43e8815d015a02e42af8525105e1e7c0c288410e5208243508651071e0fbc00682b505e22b5223cc13d105a059c018845f105e1e7c39c87310d1a241423c884507d21f440ae82c50fe2013425a80d3107a02e4056855f030911e609e882d0062106c12c838d05022be43e8883d016a32ea0b3c13d105a20bc3cf84cf02de2a9c422873905d61a340b38ac28063121c42280311066119c41c840d03b6133c09e882d154e1cc44828af108f21f42243c0311066119c41c81db105e1e7c0b7418586a210342118485093206143a5875303661ae4223838f09960fbc0064483850e01521e4c4bf14b50ede173805485470b143f84031806204f4416428997620152094c28900a900c6419884113820b143f8857f105e1e7c30785250bd200841f7835b08ae133c1518129107a043c24188390e721a343778c45006104a6417879f03261bac1e481288327156c2678457037e0afc1db815f0e721a343678c4503262e1419d43c98bb2156c2678457037e20bc3cf86e70dd61bb437486d50e9a1a2435686bf0e8e1e340c98c45154e111c1ce88390c16104c243831d06760cdc33a84e707921c12243c82f0f3e2974422816b136e01543e88af70262166c09042a38fe20c6c2ee83b70dd61bb435186bf13e6120c41e4031837e0afc1db82a306360c7419d803117c5120e0c18aa710710b06026845f0abe0d441c1882f0f3e0df420683ed16da06d405c80ad05821b9c482874d084612640c242af85ea015213cc0b30be101ee43788c711c201ec3f242518b3e169c157424b84960942127c63d05a60a9c0a5409b81360f820b2c63d02c905a60cf824e8047008c0b4887505ee0e2a0b4c48300460654261801705ee0b144db833f0cca0a6430c86410c86166c0b4827907ab119c12042798ff609e4451416985ee159c0b480c501861bdc1be83d48907210c00b847985ee18e2011c86b0046232a0cac195119a065443584458006232a0cac19505ee051a0cac195088a21021f2c3e5088511162618ad6832b051c0ca838302d3130c19f866502d226da0cac14709860e0c02a838b04b2025c19f8665136e166c3208643088a004c2df837d07aa065436f830111b90656484819500f50f5626189b70c32199432086430026) (q (ReplayFast.packedGroup 6 0x20c37086df127a1cac4848a27145e307424287cd0c06181c1a082f714f219942cd8372812b0a440ac83250671020e642803080f700c44248024809701ec025857f058a1e5c0188025021e287c22284530176020c00c8c2a80f70e0c01882c505320c9c0128805006a10745e7860f00f6300c0108a79004606043e6407b858a0094241816b101a02940918ad30f9a01be181809704ca01cc19c4035806200d4012404b80620094233803590c61112012c2c7004a15fc259402580de012c012803108d20b1c01a857300f606b41ec848303ba17dc2ff844506ea02ec3088509133e256c0aa807d089a0db40ba823f10ae0afc06586e70dad01be025802500620b1c01a857300f6077425b899d02fe0a6412e82b0809700d42b9802508d2120c0ee85ff07de00c4163807b03261fec14c845906f201bc25b8611133a14b41cd817f0696027c15886d90dc2244c4af86b914a20c6c18e838903820114025889080df0b1c3fd8469006a15cc03d837908b200940188299035a0f64318844506ea103427f860c80db02ec24e80c9085500d6018846900de111405d82c7061600d4402843d0ff500d6012803108d201bc22280bb06161034229832703322acc0c881f113620a6404a86d90dc2281401a89130d5a06ec15e831d00d90666012803108d201bc22280bb06161034229837d11460a645fa8019009a2afc104852516c2034c0da84850d1a0fb41a084ff012a18c434f406f858e0dc403781b919622012037c469058e0dc401281d707b200c4137806f100a1e5c3fd86310a020a6422c8379172607040e1860d0816104c20a812f06f60bec14e8b130f9a162405987cb09460d3c37a831d027e0664448412f825e10ea037c3710062111c5fa8370804b11a4163842100de15fc1bf802480df108416381c7006229e4193806f07b20a1c40287fb175e000c01182770f9a0964219c0b3045b08b442b42878842071c14380308843129c1be8371088a00c416381c714f21cbc370872b0db2244c25380bb0a4a0824037840d06162d84242809504b2215c14784ff162e0fb204ac8ab087a2382037c06f00620b1c0e38a7906e204f400b84450e5e23f43c084a71346228c04a880486e309bc2aa406f858e01bc01842c7858a11a2037c1c714f201bc2bf82c7050e1fec3fb879708b20de42108a44858f29e439786df12120dc4484868918da10cc451406f80de0b1a1b8c7fb087e2012143cbf5088d071e2b9813d002e0b1403d837f004a06b41ec81c7006106b62b9813d002e0b1403d837f004a011c47a85b9167a0a1c19a85ff05720dc40d682a487b31e3c406407b8a4a12dc03d41c7827a005c162857300df0dfc1ec87f70f2e00943fd845906f2071c0018421120e02a4059806f0f99108636c88fd0366257c3c0844908960c6c20982690b42186c24f80b3094604fc31f43d994ee09760df825c804b076c012437388421a7a097c88506e60ecc19583d9025e0eaa0a0c5a506a202ec0cb81410bce182c303890b181505060cb85a50e5a1ca449e89090282302a03cc0bb00f111560c5851a875b115c29387390d1a11542df8c150759115622a8641169911564db83ad8f9a058401841f1881e05ac1518643043229020eac3ad186207c20c9c19303a90e6e2b981dd073613a42964447914606fc12e87d281071e5c041880c887b116420684ba880b018c2f5810f0809108e0318808882315dc61e40af882202bc21240b986b202e451542bf8cf61f6a151c641020d015615f8054847f0a8c02a4219847e0152039c07300a905d60ba8054829f053c02a4027804e01520cac2190329008e10c8022828b051402a440f8bb60152122c24500a9042e0858054845708ac02a41d783ae015208fc11f00a90fde2e98054833b067402a4107820e01521f5c4a100a90f8e2c7805486bf0d7c02a426784ce01520eac1d500a90f1e10c860082d705ac02a43c18ade01521dec58500a90e761fb805485930b2402a439b925601521ccca7b00a9078e0f18054872f1db402a40ef843203ba1bac98d00a90da610c8ba086c72df402a434d877a01521a0cad900a90cfe55c8054867b298c02a433b94360152033c06700a901960328054844b089402a420b84160152180c5b700a90bfe2da805480d301a402a4207840e015217cc2f900a909fe13f8054842b086410a42138432084a11cc23900a901ae035805485eb172402a42f38b96015211ac23500a908f611e805482b7056c02a42ef84320bfa176c5b100a90b9e2e0805485830bbc02a41a3834601520d4c1a900a90a0e141805484cb0bcc02a424d85da01520efc049166d06f63ab81df04ca06f4125824c84bb1b644898a5084af0c0c15e406380c623a20d8c643186d018609e887307d2018447541378e5a24f409e8873016623a403088dd1486018c404406180c203260d8872c80c3113c47480b30c961f0403088a7094e0b144048453081a095c12e8c8480c323a415f8055008e02cc4c18b61069a121432e859b00c2096442b406181920a6c246845f0166223c3e0804d031624cc0308a550dbe0994135813701f61b4c5a9820104410afe023897a806723a4234859b0b4a23ac15a80330fd10ad617b8c150cbe19043218b2e8067166c47484690b4a23ac20d88570536169c2cf888f0f82018c40483010db21b7c18a89130de2) (ReplayFast.packedGroup 6 0x17e41c88450810f12c401d405f895e00ea02dc2fb13f9009e16882d30406037c0aa401f817e2332007c003083a003c0d58c9a801f000c45486f112260d442388003001a23b43e28893028204f405d845f10ea0a64036803b02ba009c1b1839504ca215c181863712460c4c169877505a202c436f80d901c205b408c86b10cf2016c2458045003d0036001800f0c860e34043805f11be035446680f710ae2c7c36c86e10de22534395800d1152179c2058354801b017c00188cd001e0e340bd80d501ee215c58f86d9010e237c1ad800d02361404206828e801b06cc1d5800d089a132c4ee40f7801e0e340bd82eb15b502e623786e10dbe1cac484815b0a4102662a585f680ff02d4059883880bf05ec007864308020bac4db803b08660352021c3150f95003e001800f03c100fe1be807e801f000c01f855717de003c146812f0bfe22a4195890f0ffe07ac18685590086237a007c00317de00fc2ab880b00be003c46f855f11520d6c0c485ff121e0cd4204400f807e155c0018087001e0cbc13b890f0312177a02fc5570006156c5b788df06b604e420d808700aa094c55b82f710ae0354242827713d602e401d829b119a0d2c05f82b70dc21cac2068428807f026402f803f0075017e14082f7189500fe04c85af0c820c3400188cd01fa00fc405812f0fe5010e2d783b50a1208ba01fc64101aa000c01f88df020e010c1a589eb0aca15d4454838709f5010e2d7864101aa0c3400188cd017e041c0c5841b10ae297c36f86890dc21a2c36c865d090a010c02f818b04d6017407f808503c9017e37880d50536000c3e28893062a04c2021c05f0086007a01fc5af0c8203541868003119a02fc3e288930b12064409088570c7a0a6c52f86d90dc21b7c378872b1212065430385010a0a08340fb82d105aa0c5c18c80df01ba06b4214849b01ee052c19b803f003d06b61a8835706b20ca20cac28f083e147a090c5af083503f604c85af01fa04820c4c35b098e091a097c28d039d03f604c85af0c82035414d830d0006233405f865d020e121407e88df032e062415b40fd853602fc00187c51126162428480b9056e1b6437086df0d161cac34480fd08ee10ac212834b0c0e27ac2b285770aea202c45481df037a118a05cc00302fe062c184880a8133000c5f7890f00060ae404388df08120354175885705360d040cb8c1500760f0c3e2889301660adc36c86e10dbe1bc43958909033204bc466809901720c54127409985720d04001808711be065c14d82b70dbe24240cc86d907861f14449844d08be084404c88a9051e140408d412f88120bac42b8c1500760ae41a08003010e0f0c18682270c3222a40ca844d025d065606a80b30536065409f8248832b000c04388df01aa065c14d80b3056e1b7c48481990db21bc431e87c511260c540ca41998a06167c28e419585a20b4c0fc846481970bdc0658906801702ec229840d001629620c9c22b034608ca0bdc00303c105d6405816b8006108a0b2c1ed05b505861cf83a704e62fda0adc6070a2a109a0aac3070da104ce05f85f080031634000412d80060ad417b81b1069104ae132803a822b0a7401d40cb816600ea064c26102360f4a04bc15d0075020e4bc8856807700ec3f5407b89160752025c57711e900ee00187e8806b000c136402585fa3212011c54912e1008619585ba800711a4025800304ca009401a812315a60c0c04b807302e9000e012803100760a64001818b004218c460182b1110e1b7436c88fd099e124c2448913129a1e0425e83c70cd100860258035083a0c9c011803b00060b140128115004100ee01a82c5021e0df402585810ae6000c01284cf00761e3c29283a10992158c1f683d102e6215c0bd85d70c7a0c540b287910cdd00ee01a82c5021e0df42b9804b000600c4012863115a6025c2648bf5097a21e43d686e70dd223dc48c878d006e077401d404b806a000c16280250096043c1be807b057e1534339891c80f7000c01880250106012c01a82c5021e0df42b98003006200941d0854d0ac611340c9845503b1012e03d804a812b0c545e1407b800600d403d856700620094041c1610dca12f203dc0030062009403d88a30166029422b804d08aa2aa406488e080f700c40018025016607ba037c0b3009a145a025c035000600c4162802505321e4c3f2877900960afc3ed837d041214942aa804d0abe0c440da81b708a20fb42eb84ff0c2e01bc3f6816b025a215c18a846c80df133c31881f30f16303a025c031006a000c2bf84670ace14040df84bd06fe156c099403b89060ba41f585f714fa05d2001c031058a009402587fb08c2000c2b9803b101a16e447a841b05ee215c3e68315028611d201dc025014a0094018803b1092111201dc025058a000c02587fb08c21e5c3fb803100760df4569809700de1354293406f8e721cc449e8919006d00ee16287cd004a000c2b9804b0062120c0ee82650bfe00ec42b8095011a0f840bf839880770994241807302ea07b4033812902b6099c1af84af1625000e01882c505320094402807b000600ec40680a51806048c56987cd090601ba01dc2c500f6000c025837d004a1fec2308031075a0de410485250ca200ec04140c9881e025a041c64b064e1f340958195068101ee01882c5100a009402587fb08c20a6405d807b101a)))) (q (q (ReplayFast.packedGroup 6 0x9f404c40138072002415782eb0006004c10981b11101004e00d801f007212b425f84c70a1e004c2a481b102f21144203839317ba02a400482eb045a035200dc039095a002432d82af05d6007c2638187087210c42a481b1048e02c400d821302f2114201cc00903de0bac0068003007208a40bf88cd10ae035414d846a807300240f782af05d6003400188df119a215c06a829b032e11aa004c0390012190c01a800d0006010201cc01f0072002403a86430c2a0f14330847f08fa0524198822e80eb00243218003006a003403a82970cc2021c4668b8101a901de1df807d042a040203ac0090c8601dc03a80ed029101de00f803903fa0024321807703da08bc2a38adb08f6188a03bc64308fa1982020c6610022021a01cc0090c8600e4330847f010e185401a801f0272131c006800307e605841ff8149002100e600486430cc2021c23d80390082022400f84c7001a07340a8807700fa04c407a83388113143c54540418072002401a801f001a000c0e5804101020fcc4e440418c86197c17383bf06d2198404381010006004400640398012190c00f8139006a131c32f84510bda0584006800307e50046466885702ce0352004c01f098e0104004803903d200441fa85bf1462093c2a581cd0cbe185c30783ec80730104004801f098e07a400883f50b7e17d462a862f0c8a00e2020c04103d2315400940418a1e007c09c8003098e183c31786450c82004c1fa85bf049e17d401c83ed036a237c060880a8073175c01a800d00060222004c035003e131c0068003008200e40f4800907ea16fc2fa85d718aa185c307862f0c8a0fb4044c377119a215c2678a29062a069201cc4c701120fd400486410a9216bc0d880390bee095410984828113131c12380090b7e093c0a885fe8083000c39d401f81aa023c00f800d0006224c3e288df115200d417582af03de215c0cb829b0082155c07b880b03d6220404d808901be190c32e859b126211c418a863d0db21b7c378894d0da602b41698497054e08040fc80d901ba036c111834f0eb6132c3378b59053e12541e540df800607ac440803505d6215c18a828d053618f4157819703de1f14449800d035a243c12785f707860f342eb844101520adc36c86df0de2253405682d3092e0a9c337820103f2037406f814b0d6a0d3c29a409b800607ac440808f095606b4487824f0cba0f3434840418006007c04788df008222a2044c619082e10b40d6865c808300d4175885705360abc0cb81ef00061f14449800d12620c5431e86d90dc21b7c3788909015a0b4c153819903f2037406d80df069e148c2d3821b059a08fc0208088811f0034023814d0b72098c19785490135007e0de818b003e023c06a4251877e03a4077814905c6056410a8b0f022d023e1d9800306c2003446f88cd10160a3414c80b9049e096c1f080bf145a0764047872d055e08f449e83f08173003400188cd08b60d440d582e7032e166c05c89b083b3065c05f89af1459007e0c581bd06c203dc06a8003001a094412d801f119a116c46f825303b1007e128825b0006007a12dc1ef010e1992128c251000606aa128c59b001a000c46f88cd06a2116c2378a42837b062c0de85af001a07ac001836101aa237c466880b049209442c38a2684a724f452142518b5e190405f81ef0cbd093e2868a14837b062c06a8003119a000c1b088df0006243c1a8800d0b7e093451780bf0e5a1ca449e8909049e06f41608341090628d41ed85ff047a155c0bf8a0c849f00342df824d145e1cb449e8132849b07bc09d866484931214248824583de199211fc275066e09445ab422f898e199a00bc259002d08ae1c6825903c1089e033803a844b00ec11282da841f083c32a42198322275c4864053874a0e7c02983de82b7056c103810b01d20b8a069c45901a5084648981b317d5058e07282c881eb03d40b1411981ea0bba01dc1190075045e08b803a841b0be401d4209850200ea101c2f1007507de1ca803a82a7054c01d406780ce00ea034c06900750316062803a82b3056401d41f3898600ea0f8c2e9007507be17b803a8187030c01d406b80d600ea0f2c4c1007504ee262803a81d303a401d410d821a00ea071c0e30075040e081803a81cf039c01d40e581ca00ea093c13b024d01e609e807883bf000c202406f88b201ba0ecc1910565075e15482448033114c00c40ff892203fa0a6c00302990756241829280b3018c02c41c580c607120e7c7d90845071e0018adc82232aac08841c38c92245a078c64701e106f61da821882170aa408541bb80062f420dcc003179106c62d7820c835b000c5f741a3888a04420cac65d05120ae4156418b9152000c45341898f8a000c3e0417b9126000c447415d832e2494522401d929a1bc414d801d124503fe05a814301fd019603a822b00ca068c11e415b849a00ea078c20b0745016e078826106ca0d6c2ba8c6b13d606341fd861d00b5055631b829b1635053e05983b88283241c06a409b813617d208ec11d007504c62a5825b08a104b61618831190d04861db82dc80c3000c289812d007604dc030411b8b9e23b2083ca730075030642b80d501821f4a039c03b04ca03544ea808d020e01cc42b410783ce00ec0468265029e215a07ec003059503de62e80031152157c46f40e18ed215a2058c27d04aa) (q (ReplayFast.packedGroup 6 0x76c2428ae907b9020e09582090162129c330864307ad0126057880c802f00cc09e8147000204ac4768209067d0006000849d002e009e01881890181005e1d480010c62005c3418030802f03544058631013604f40a384a5084623f43c089810b3604bc01c88a906a201b2000c09b006604f40a380d50002009c55981d3005e0b2c29280cd002e191420d84a7071a0c040764027827a051c019802700920b1440680f5071a005a024c03311da08ac1e04027827a051c01382c508362032013c13d028e106c47640018136215c05a8001093a035405f8083060a05ec36c859d0b460a8418a863d0066244c3788895058606dc013400190ae02d40e9863d013603540c8808305361b6437086df0de22c6c39589090002033400680e3043214741ab850300910006019813d028e035404d81d30b360334157800d0cca038c24280bd053618f458d86f1122600cc0968a030146225405681b7000102d604d80b5093a035405f8923060a1b642ce85a30de20554024c29b0c7a00cc18a812d015a090c024406f819e203201ec03d013901763238128809305b401340438c32105c085403d807a00cc03782610092010c08a809701aa23a41d5856706ba036402e885681b304ac16781ed03aa0ce2038c2e507a9012606a8033007a0624037826101360c9c0e98191094a0b2c36c86df094e077c48987570d12156c54381bf1402092c18e83af009201c2037c0d5007a062c026817b0136064407b80d900de215c4f4831505761b6436f88fd129a1a243c084030bf501be0c5806f012e00cc0958115007a074c04d82cb0266000c13780a9018a030c09d8125002a18640eb4133812e04ac08a810104de0b2a037c03d00de026a06cc03301b2000c47582af0265036647682af01b10516323810a827710ec25c8b90826709dc3d983528203222406d810082531864324824082030474221811700d203941a140d984ee0cfa067c2c511d9032606181ac8173036c19e86490c8e01ac487403d82ea05ac0f08423016a05ac06a829901720d6c02182610b0604bc059800b01920ff409a837f074e00f406740b981aa0a640c48033050618c40c581010a1a02e422c80ff022a052404b83030eee1b9c47b86d501b2215c1f181ed044e04a40ad40d9924602a406c410181aa00cc141809b0ab2140414c8631006611641bc8b930c1a070405c80ff02920c0c3bb895f0dd61b643a586a304be14fc2ec819a81ff04140c387ca817300cc09583b7086502d6211816b001a23b202cc05902e902be15181670c8603d41268b1280b304f40a382c500b1025609d819480b323b42118033027a051c157827f01360b9c1a08095017205fc11e83db00b1025609e814700660b9c157814507ea01663ff865e809f07ec0ff80d68087025c08a83fc806700cc04d827101a900ce02c809b01aa013c021800302d6068c019814f0dbe242457b856700df01bc0c5405d812a026a021c0d5019a04f40a3804f006a0bac42b804300b1013e06680590136035420e804f000605ac019814f039e1b7c4848af7016a129a027c0d500b2026c0cb818902f604f40a388e9001a00242488501009e156c09986e10dbe1a2c395890915ee02f45ad85a708ba03fc57880af043a182c0b8404f813623a400680d500b204f40a3800902c2124405f8197053226c436c86e112261ab4345845d0a7603fc65582e100ba013a02cc0d50302016201ac8e9006a233202cc0cd02f2074c04d80d5053207340de800d01c623a402c80331196129c080818a839b0a6409e8147019a07cc12c8a7710ae001436c41bd837a071e0d188cc837b05e406a8529013505e606a8179019a060614c8c03013505e606a816b027a051c211809b032e07bc01a81810db206f40f7864502f106f648981b594ce215a0d8c05f0902045a081c10305b506b6062873a8357017c59741a5928229420ccc7c901810166465805910810656043821e830f0c0c54140d986060ccc06c82d2819b23b400188ea8083054c02040b588aa09e40c586e10ace1cac22781a2815f124405a80af063d02e606a8003006a062c05c81810356233412480cc830303540d589b082f3197c0e38087035905860cb849103b2182c0b041638556058a07ac2f301e9059e106865f13e219820b0c45b042d0576106865f0cc2021c1fc415b81d2243a0a8c85701aa01e4466414d844e2c3408e414b8f8a035406088cc829309fc09840d981b2045a09cc09703e20ce2098c09702560ce207cc0d308b203e2080c351043101e605d830b00f103d61808b1281db0f5c0ca40e38b2203dc25388e881bf01ac11c40dd81c6089206dc2a902b503460ac8148818302ec00c8b6081630824122409b91be000c46e4099892e03fa047c643158101f60f2806b023901d60a480e3010101060ac8080801f039408b400b801a000c476800b0372237c0dd848502ba0352005c0030016010446f800f01a90106001800d11da166c24281b906f607dc46680d5017e083a005c00d000623b42cd848501aa010402d800a8083003400188ed01aa166c242804106f6002e00588cc8083000c46f8003090a003447680d502ba06ea007c00306f6003c466403980061fca00fc1f7121d002600980d1001207bc157800d01aa000c46f81970301004e004801f098e000c32d80390036004c12388808037) (ReplayFast.packedGroup 6 0x9e0148026809303c400080ed011900fe1ad8483005217fa004c00911da00042e788cc805707c412880e905bd009e03d82850479000604e8027008e000429280d901da0b1431680f302e6158c1f6809b0111009e000802700560334018859b0c62193c3c2893d14ee05aa015c0010a4a036407680dd058e10da013c00101b2149423480ed004e017403982c5005600fc05c8649012606340b9402b804e033442b859b005500fe01f82c50a4a036407683b703ae158c1a281c3031900fe0218125012500ae29280d901da23ec053877a804f036429280ed01ba047c21b401b808603141f2400191260004004c00903c1001e01380628003027400088ec800b105c0f880e90362205a000c00701aa18c4000817f0f8a291437086df11fa1ab4369878111d200fc00288a903ce006c2cd80490242002c3298471082e127c22087cb08b203e4082802b018e0c6c18e8085008a03ec04f8337009e088200dc0fd01be006c08980ed007a010c0728971049e0a3408682e50a920d9c04a808106f60d1c07583dd102e113408c80fe800b05fc52288fd0f02037c36c894d0532107436e89e50b42166c2d48079012e09a4002847108e6006c42b811114ba07c44e28303046101e647e87810db225343188bdb099e19a201fccb30211000606a8631000223a425288fd0f021b8435686d9122602cc07188a90182166c329803f01be038c454828d034a03e2000c0d5000e23a4060859b00020b64405400181da037c03780430202017c20b80e3051a01e40e481f500ae02440458001007707c4074803a80f303b406f806f0086040402f841706860134000c85701be18c407680010ef61bc44a680a70c1e0d52026c1f101dd001e476800702460b2a003c0d501c622a400384a501661b8447e86ad0f0227942cd811f007f202c02680d2800f038c06780790596001c078827f016a00fa03cc2cb01c603b4078807901861cea01fc0f1007e13740ce40c38186043c07880b5012a09fc07680790256017c073811702a6056402b8081039607d2067c0cf01f90006070800080b7016c000406180c20002096c385000104a620880008097012c000402180420002092c1a90001048e0af8000824306e4000405580aa000208fc11f0001047614a800082230684000410f87ee0002086cbc70001042e0b48000821310d40004047808e0002081c15700010406084800081ef0c8c00040f593d60002078c507000103b61d0800081cb154400040e38a9e000206fc263000103762ae800081b7178c00040d98a860002067c1e3000103062b480008127024c00040bf96ba000205ec10f000102e61878000816b0ef400040b1873a0002057c2a5000102b60c18000814731e4000409b885e000204acab5000102361ba8000810723d4000407d9656000203dc38f000101e64fc800080e70bfc000406f8a620002035c19f000101a60d3800080cb15d4000405d85ea000202cc36b00010126295800080870dbc000403d8a5a000201ac52f000100ce2858000805f1424000402983ba0002013c5770001007e2dc8000802f0d9400040158afa0002009c5790003004c0e380d5013a00cc00b800302d60004157801f0f660a8c5974001802a000404d819103ce033200fc09d00660bcc25f833a803b0abc01a40178066027406a801d11da0abc00b401d802a18240004017802600d200ac09d02f60054019801703e60d040134015802a01bc000809b006600bc00a80d502d6108c0c48175003a120c09580b90192007c0a9815900ca02040f681bb040a03a416d401f890604ac00f802905da082c11c8067021a059200ec857062a023453a801d02ee1dec03d4029803e01f402f890e802b0334017805901aa026c0c88033053206240468857007a000c01480a9018a030c092801503161b7406d8467090a0172014c0330136064404683270256000c0148065008600cc10586470002048c02483030bae30fc090403d83a600cc095800100e623a40f2805f090600f202cc0d5005e00cc0958327013606441d480030532062404688570052019402c80c50186005436e81d7040e1214324864703aa037c597405980b2010a032c12b02a605641a681ed0102081408182388087000c019804300fa06aa02cc03301e2175c024c0010c62026c22b812316f21e4449e868d0dde063c5248c450309010e0198101022e047423380e500d20f9c26d8043088100f648781bb0416051411a839700d206ba017c013038d005e009803302220a8c04a4013802e04f40008033028e004c001803111d6009c09b844e804f0a8c0ae864307f209345974013802e23b40008059027a051c019809b11d20d04009802f01a9002600488e8802f173c000c03d038e00f409e8017028e00cc0008065009212140134049812e04ac024833103da019c113814d023a0b5c01582328093025c024813080cb000400b803100f2215a024c12b01ba0d3200bc3a9002d007e08e811700d601a407280e9121e051439d4017802e192c01e813d028e000404b80330256202c13f81490092215c0f683210172019c00f80650406002c2e6820b0326058c39d406580ce089c0a682d70325007e033823900ca082c0a68203003d0126000807901a9005e019813d028e035405d8001012e026c00b82c500922acc521802f0db206cc04188ab0332))) (q (q (ReplayFast.packedGroup 5 0xc0c0f6887b06ce02a409680050241002e09f8b4a800f001c095800a80230a64494400b8016004a007c00f002a23a400f8017083610740084015801e0024454845b11da123c4e780d480270024031828d0029003e007800900260354454880b0032115400e4019919a07bc1c54013801e006406a80b302860024454846100260bac42b831512c9006600781ef0025003e165800f119900560918063000e009a007c0d5001e1824476400f800e018c06a8299001623b431880150032006c42b81f1001d006e44987c5062a008453a801b0281008631d89b517b5006e05580b7062a18c453a8037046e1dec3c286b10de2049c5a34019890a079402f86dd121e05fc0944015815203240a0803300d623f445a8034801f002400d83e50776016400a890f0252310c0868041001d005605f80e901a20012005c001051a002409580290162048c11e8043046a019c1c0805703e9002600580310002002c1bf80150016002403081a2802f011c0f786610cbe021c03e400b8012002c00640138096018a005c8e90016002400f80650106015420d81ef0f8a224c06a88cd10ae032c18a86d90dc21bc43458098801723a400b800900ca011c00f83c9007a023c00540098012004c16280bd006203340d1818900320fa2009c8ed00260024011807f0041008e0098009093a2332009c01300b623a2010c61b0f0a24f40a040138026033200ac2c50159004e0528009801200540ed82c5017a00c4000837f0026000c0d1816b0f820a6405d81bf08a6006455f8bf913050056066800100120dfc00a80130006005c23380ad0146014c085805107660ed40f28070802b000c0d187c1111e05ba004c00900420ea4474880b00b604bc090801502a100864748065007d002608d8008802b013400a806b00d20ec200ac00101d201341df801503e2008403b83b104f601440fa81d106d2313a010c0e90c920efc00a81f1006600b41548075051605f41b482e280130024466400b8c22002a004c0090595002e30b861f005e0cb2004c015002e002407a88e88013042c0648107002e03dc22084190219000600484690016002400082c501b5002e0048031094e218c00480030002232a004c0090016003600688e880170b2c0f0800b01e20024474828d0042243c090802280170784005885701aa0c540008b191199002e06a88ed001223a4012804901e20a340108001119a03b43248c850dc21cac01c8615015e002c1f4802a8073000401c8485029500e647680d5004a0024474810301e2000446680ed03860434037803906960a14036803a804b23a4146800901e20004466835b023a002c1e784cb0049) (ReplayFast.packedGroup 2 0xde422c87cb01a60844224853b00160c6c02281c1082a035a002c1d308460a3406a800f000a233464286d9122606d464286d912260a6412b8138800b00040e98423000e002445488930f8a0de422c800510ae0c5411d8a6710f6028437386ed016e1b5435f82a70892112c20984d70ced001608a828d0272)) (q (ReplayFast.packedGroup 1 0x240e24005801e001400688ec800b0b2c06a80091152003c0028135012e02cc008400581aa002445488930f8a001425286d90dc21ab400081b30166) (ReplayFast.packedGroup 0 0x27400080050006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h30 h43 h56 h58 h60 h63 h64 h90 h92 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1032,Z2057,(R u57 Z2923 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4086,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1220,(R u101 Z2317 101),Z3328⟩,⟨Z679,(R Z1552 u90 90),(R u57 Z2490 57),Z3619⟩,⟨Z865,(R Z1817 u107 107),Z2691,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1101 u30 30),Z2122,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z392 1),Z4107,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 (R u27 Z1248 27) 57),Z2351,Z3401⟩,⟨(R u7 Z714 7),Z1582,(R Z2566 u58 58),Z3675⟩,⟨Z897,Z1866,Z2762,(R Z3904 u90 90)⟩⟩,⟨⟨⟨Z154,(R (R Z4030 u56 56) u90 90),Z154,Z154⟩,(R u7 Z1139 7),(R Z2168 u122 122),(R u121 Z3136 121)⟩,⟨⟨Z460,(R Z4127 u60 60),Z460,Z460⟩,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2373,Z3488⟩,⟨(R u12 Z770 12),(R u37 (R u1 Z1678 1) 37),(R Z2616 u59 59),Z3758⟩,⟨(R u27 Z932 27),(R u101 (R Z1904 u69 69) 101),Z2794,(R Z3931 u56 56)⟩⟩,⟨⟨⟨Z267,Z4065,Z267,Z267⟩,Z1177,(R u12 Z2241 12),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4156,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1497,Z2437,Z3569⟩,⟨(R Z805 u76 76),Z1750,Z2674,Z3820⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),Z2833,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3995 u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1056,Z2061,(R u57 Z2927 57)⟩,⟨⟨Z360,Z4092,Z360,Z360⟩,Z1224,Z2332,Z3335⟩,⟨Z684,(R u27 Z1559 27),(R u121 Z2519 121),Z3644⟩,⟨Z873,Z1840,Z2700,Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4015,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1109,(R Z2142 u58 58),(R u92 Z3088 92)⟩,⟨⟨Z440,(R Z4111 u60 60),Z440,Z440⟩,(R u121 Z1279 121),Z2358,Z3434⟩,⟨(R u71 Z733 71),(R (R Z1627 u28 28) u30 30),Z2583,Z3712⟩,⟨Z909,Z1870,Z2773,Z3910⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4051,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1148 7),(R (R u43 (R Z2194 u11 11) 43) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4135,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u92 (R (R (R Z1443 u76 76) u90 90) u91 91) 92),Z2379,Z3509⟩,⟨(R u12 Z775 12),(R u101 (R u65 Z1704 65) 101),Z2637,Z3763⟩,⟨Z947,(R u37 Z1913 37),Z2798,Z3935⟩⟩,⟨⟨⟨Z290,Z4069,Z290,Z290⟩,Z1193,Z2266,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z635,(R (R Z4162 u56 56) u60 60),Z635,Z635⟩,Z1529,(R Z2458 u64 64),Z3575⟩,⟨(R u1 Z814 1),Z1754,Z2678,Z3833⟩,⟨(R u92 Z1001 92),(R u101 (R u71 Z1997 71) 101),(R Z2856 u127 127),(R Z3976 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1067,(R u57 Z2074 57),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z365 71),(R Z4096 u56 56),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2342,Z3351⟩,⟨Z697,(R u27 Z1564 27),(R u121 Z2532 121),Z3656⟩,⟨Z879,Z1845,(R u101 Z2729 101),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4021 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1121,Z2148,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2365,Z3445⟩,⟨(R u71 Z745 71),(R u92 Z1637 92),(R Z2591 u122 122),Z3718⟩,⟨(R Z915 u90 90),(R u101 Z1890 101),Z2783,Z3917⟩⟩,⟨⟨⟨Z183,Z4055,Z183,Z183⟩,(R u71 Z1163 71),(R u43 Z2225 43),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),Z4147,(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,(R Z1469 u30 30),(R u63 Z2392 63),Z3524⟩,⟨Z782,Z1726,Z2644,Z3780⟩,⟨(R Z969 u91 91),(R u101 Z1934 101),Z2803,(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4074,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1205 u56 56),Z2276,Z3317⟩,⟨(R Z647 u69 69),Z1536,Z2479,Z3589⟩,⟨Z833,Z1760,Z2682,Z3841⟩,⟨(R u92 Z1011 92),Z2026,Z2897,(R Z3981 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z369 71),Z4100,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u27 Z1239 27) 57),Z2346,Z3386⟩,⟨Z702,(R u63 Z1569 63),Z2553,Z3665⟩,⟨Z884,Z1855,Z2748,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4025 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1126,Z2161,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u12 Z455 12),Z4123,(R u12 Z455 12),(R u12 Z455 12)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2369,Z3467⟩,⟨(R u12 Z764 12),(R Z1656 u128 128),Z2600,Z3724⟩,⟨Z921,(R u101 Z1896 101),Z2790,Z3925⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4060,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u71 Z1171 71),(R u43 (R u12 Z2232 12) 43),Z3193⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1489,Z2412,Z3563⟩,⟨Z798,Z1732,Z2650,Z3786⟩,⟨Z974,(R u101 Z1939 101),(R u63 Z2817 63),Z3967⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4079,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,(R u101 Z2304 101),Z3322⟩,⟨Z665,Z1546,(R Z2485 u128 128),Z3614⟩,⟨(R u65 Z849 65),(R u43 Z1773 43),Z2687,Z3868⟩,⟨Z1025,Z2053,Z2908,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3992,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),Z2058,(R u57 Z2924 57)⟩,⟨⟨Z334,Z4089,Z334,Z334⟩,Z1221,Z2325,Z3331⟩,⟨Z680,Z1553,(R u57 Z2493 57),Z3620⟩,⟨Z866,Z1818,Z2692,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1102 u30 30),(R Z2138 u58 58),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z410 u11 11),Z4108,(R Z410 u11 11),(R Z410 u11 11)⟩,(R u57 (R u27 Z1250 27) 57),Z2353,Z3408⟩,⟨(R u7 Z720 7),(R (R Z1604 u91 91) u127 127),(R Z2567 u58 58),Z3707⟩,⟨Z902,Z1867,Z2770,Z3907⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4031 u60 60) u90 90),(R u12 Z155 12),(R u12 Z155 12)⟩,(R u7 Z1141 7),(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z473,Z4129,Z473,Z473⟩,(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2374,Z3501⟩,⟨(R u12 Z771 12),(R u101 (R u65 Z1692 65) 101),(R Z2618 u59 59),Z3759⟩,⟨(R u27 Z935 27),Z1905,Z2795,(R Z3932 u56 56)⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,Z1182,Z2260,(R Z3209 u122 122)⟩,⟨⟨Z628,(R Z4158 u56 56),Z628,Z628⟩,Z1498,Z2439,Z3570⟩,⟨(R Z806 u76 76),Z1751,Z2675,Z3823⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),Z2836,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2064,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z361 71),Z4093,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1225,Z2335,Z3337⟩,⟨Z685,(R u63 (R u27 Z1560 27) 63),(R u121 Z2523 121),Z3645⟩,⟨Z875,Z1842,(R u37 Z2703 37),Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4018 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1112,(R Z2143 u58 58),(R u92 Z3098 92)⟩,⟨⟨(R u12 Z443 12),Z4112,(R u12 Z443 12),(R u12 Z443 12)⟩,(R u121 Z1280 121),Z2359,Z3436⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2586,Z3713⟩,⟨(R Z911 u90 90),(R u37 Z1873 37),(R Z2776 u56 56),Z3914⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4052,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u7 Z1149 7),(R (R u43 (R Z2195 u11 11) 43) u59 59),Z3158⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4136 u56 56),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u92 (R (R (R Z1444 u76 76) u90 90) u91 91) 92),Z2382,Z3510⟩,⟨(R u12 Z776 12),Z1712,Z2641,Z3775⟩,⟨Z950,Z1931,Z2799,Z3936⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,Z1194,(R (R Z2271 u76 76) u107 107),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z638,(R Z4163 u56 56),Z638,Z638⟩,Z1530,(R Z2460 u64 64),Z3577⟩,⟨(R u1 Z817 1),Z1755,Z2679,Z3835⟩,⟨(R u92 Z1004 92),(R u101 (R u71 Z1999 71) 101),(R Z2858 u127 127),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4002,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1070 u69 69),(R u57 (R u43 Z2076 43) 57),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z366 71),(R Z4097 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,Z2343,Z3382⟩,⟨Z699,(R u27 Z1565 27),Z2541,Z3658⟩,⟨Z880,Z1849,(R u101 Z2734 101),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1123,Z2152,(R u57 Z3110 57)⟩,⟨⟨(R u12 Z452 12),Z4120,(R u12 Z452 12),(R u12 Z452 12)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2366,Z3449⟩,⟨(R u71 Z746 71),(R u92 Z1638 92),(R Z2592 u122 122),Z3719⟩,⟨(R Z916 u90 90),(R u101 Z1891 101),Z2784,Z3920⟩⟩,⟨⟨⟨Z186,Z4056,Z186,Z186⟩,(R u71 Z1165 71),(R u43 (R u12 Z2227 12) 43),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),Z4148,(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,(R Z1470 u30 30),(R u63 (R u43 Z2394 43) 63),Z3531⟩,⟨Z787,Z1727,Z2645,Z3782⟩,⟨Z970,(R u101 Z1936 101),Z2804,Z3964⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4075 u56 56),(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1206 u56 56),(R u37 Z2278 37),Z3318⟩,⟨(R Z651 u69 69),Z1540,(R Z2482 u128 128),Z3591⟩,⟨(R u65 Z840 65),Z1761,Z2684,Z3854⟩,⟨(R u92 Z1013 92),Z2029,Z2898,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1080,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z370 71),Z4103,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1242 57),Z2347,Z3388⟩,⟨Z703,(R u63 (R u27 Z1571 27) 63),(R Z2562 u58 58),Z3666⟩,⟨Z887,Z1856,Z2753,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4027 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1127,(R Z2164 u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u12 Z456 12),(R Z4124 u56 56),(R u12 Z456 12),(R u12 Z456 12)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2370,Z3469⟩,⟨(R u12 Z765 12),(R u37 (R u1 Z1666 1) 37),Z2601,Z3733⟩,⟨(R u27 Z922 27),(R u101 Z1898 101),Z2791,Z3926⟩⟩,⟨⟨⟨Z247,(R Z4061 u56 56),Z247,Z247⟩,(R u71 Z1172 71),Z2234,Z3204⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,Z1494,(R (R Z2433 u107 107) u127 127),Z3564⟩,⟨Z799,Z1735,Z2651,Z3789⟩,⟨Z976,(R u101 Z1940 101),(R u63 Z2821 63),Z3968⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4080,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1213,(R u101 Z2307 101),Z3324⟩,⟨Z667,(R Z1547 u90 90),(R Z2486 u128 128),Z3615⟩,⟨(R u65 Z851 65),Z1788,Z2688,Z3873⟩,⟨Z1027,Z2054,(R Z2909 u128 128),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1051,Z2059,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z339 7),Z4090,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1222,Z2329,Z3333⟩,⟨Z682,(R u27 Z1554 27),(R u57 Z2497 57),Z3632⟩,⟨Z868,Z1822,Z2693,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4013 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1105,(R Z2140 u58 58),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z418 65),Z4109,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2354,Z3432⟩,⟨(R u7 Z725 7),(R (R Z1605 u91 91) u127 127),Z2579,Z3708⟩,⟨Z903,Z1868,Z2771,Z3908⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4032 u90 90),(R u12 Z156 12),(R u12 Z156 12)⟩,(R u7 Z1145 7),(R (R u43 Z2191 43) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z484,Z4133,Z484,Z484⟩,(R u92 Z1438 92),Z2375,Z3505⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),(R Z2620 u59 59),Z3760⟩,⟨Z940,(R u37 Z1907 37),Z2796,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z285,Z4067,Z285,Z285⟩,Z1183,Z2261,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z631,(R Z4159 u60 60),Z631,Z631⟩,Z1499,Z2444,Z3572⟩,⟨(R Z809 u76 76),Z1752,Z2676,Z3825⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),Z2839,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,(R u57 (R u43 Z2067 43) 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1226,Z2336,Z3339⟩,⟨Z687,(R u63 Z1562 63),(R u121 Z2525 121),Z3651⟩,⟨Z877,Z1843,(R u37 Z2710 37),Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4019 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1113,Z2144,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u12 Z444 12),Z4114,(R u12 Z444 12),(R u12 Z444 12)⟩,(R (R Z1282 u90 90) u91 91),Z2361,Z3437⟩,⟨(R u71 Z739 71),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2588 u122 122),Z3715⟩,⟨(R Z912 u90 90),(R u37 (R Z1888 u5 5) 37),Z2780,Z3915⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4053,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1151,Z2223,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4137 u60 60),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R u63 Z2385 63),Z3512⟩,⟨(R u12 Z777 12),Z1723,Z2642,Z3776⟩,⟨(R Z964 u91 91),(R u101 Z1932 101),Z2800,Z3960⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4072,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1196,(R (R Z2272 u76 76) u107 107),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨Z641,(R Z4165 u60 60),Z641,Z641⟩,Z1534,(R Z2461 u64 64),Z3578⟩,⟨(R u1 Z823 1),Z1756,Z2680,Z3837⟩,⟨(R u92 Z1007 92),(R u101 (R u71 Z2000 71) 101),Z2888,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4003,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1072 u69 69),(R u57 (R u43 Z2080 43) 57),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z367 71),(R Z4098 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1233,Z2344,Z3384⟩,⟨Z700,(R u63 (R u27 Z1566 27) 63),Z2544,Z3661⟩,⟨Z881,Z1850,(R u101 Z2736 101),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4023 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1124,Z2154,(R u57 Z3111 57)⟩,⟨⟨(R u12 Z453 12),Z4121,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R Z1312 u28 28) u58 58),Z2367,Z3452⟩,⟨Z758,(R u92 Z1643 92),(R Z2593 u122 122),Z3721⟩,⟨Z917,(R u101 Z1892 101),Z2786,Z3921⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4058,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u71 Z1167 71),(R u43 Z2228 43),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),(R Z4149 u56 56),(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,(R Z1472 u30 30),(R u43 Z2395 43),Z3536⟩,⟨Z788,Z1728,Z2646,Z3783⟩,⟨Z971,(R u101 Z1937 101),Z2805,Z3965⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4076 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1209,(R u37 Z2291 37),Z3319⟩,⟨Z652,Z1541,Z2483,Z3596⟩,⟨(R u65 Z843 65),Z1763,Z2685,Z3861⟩,⟨Z1019,Z2049,(R Z2906 u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1086,Z2117,(R u121 Z2942 121)⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R u57 Z1244 57),Z2348,Z3390⟩,⟨Z704,(R u63 (R u27 Z1572 27) 63),(R Z2563 u58 58),Z3668⟩,⟨Z891,Z1857,Z2758,Z3902⟩⟩,⟨⟨⟨Z141,(R Z4028 u90 90),Z141,Z141⟩,Z1128,(R Z2166 u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z458,(R Z4125 u56 56),Z458,Z458⟩,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2371,Z3472⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z2604,Z3746⟩,⟨Z924,(R u101 Z1899 101),Z2792,Z3928⟩⟩,⟨⟨⟨Z261,(R Z4062 u60 60),Z261,Z261⟩,(R u71 Z1174 71),(R u12 Z2236 12),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z605,(R Z4154 u56 56),Z605,Z605⟩,Z1495,(R (R Z2434 u107 107) u127 127),Z3566⟩,⟨Z800,Z1737,Z2657,Z3791⟩,⟨Z980,(R u101 Z1941 101),(R u63 Z2824 63),Z3969⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4081,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1217,(R u101 Z2310 101),Z3325⟩,⟨(R Z675 u30 30),(R Z1549 u90 90),(R Z2487 u128 128),Z3616⟩,⟨Z859,(R Z1813 u107 107),Z2689,Z3874⟩,⟨Z1028,Z2055,(R Z2910 u128 128),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1054,Z2060,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1223,Z2330,Z3334⟩,⟨Z683,(R u63 Z1557 63),(R u121 Z2516 121),Z3641⟩,⟨Z869,Z1833,Z2696,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4014 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1106,(R Z2141 u58 58),(R u92 Z3087 92)⟩,⟨⟨Z436,(R Z4110 u56 56),Z436,Z436⟩,(R u57 Z1253 57),Z2356,Z3433⟩,⟨(R Z728 u11 11),Z1606,Z2580,Z3710⟩,⟨Z906,Z1869,Z2772,Z3909⟩⟩,⟨⟨⟨Z157,Z4050,Z157,Z157⟩,(R u7 Z1146 7),(R (R u43 (R Z2193 u11 11) 43) u59 59),(R u121 Z3149 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4134,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u92 (R (R (R Z1441 u76 76) u90 90) u91 91) 92),Z2376,Z3508⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),Z2632,Z3762⟩,⟨Z944,(R u37 Z1910 37),Z2797,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z287,Z4068,Z287,Z287⟩,Z1187,Z2263,(R u63 Z3231 63)⟩,⟨⟨Z632,Z4160,Z632,Z632⟩,Z1528,(R Z2456 u64 64),Z3574⟩,⟨Z811,Z1753,Z2677,Z3830⟩,⟨(R u92 Z998 92),(R u101 (R u71 Z1988 71) 101),(R Z2853 u127 127),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3999 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,(R u57 Z2070 57),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z364 71),(R Z4095 u56 56),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1227,Z2341,Z3341⟩,⟨Z690,(R u63 Z1563 63),(R u121 Z2529 121),Z3652⟩,⟨Z878,Z1844,(R u37 Z2716 37),Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4020 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1120,Z2145,Z3105⟩,⟨⟨Z447,Z4115,Z447,Z447⟩,(R (R Z1309 u28 28) u30 30),Z2362,Z3439⟩,⟨(R u71 Z740 71),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2589 u122 122),Z3716⟩,⟨(R Z914 u90 90),(R u101 Z1889 101),Z2781,Z3916⟩⟩,⟨⟨⟨Z164,Z4054,Z164,Z164⟩,(R u71 Z1161 71),(R u43 Z2224 43),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R u12 (R Z567 u11 11) 12) u28 28),Z4138,(R (R u12 (R Z567 u11 11) 12) u28 28),(R (R u12 (R Z567 u11 11) 12) u28 28)⟩,Z1447,(R u63 (R u43 Z2388 43) 63),Z3515⟩,⟨Z778,Z1724,Z2643,Z3778⟩,⟨(R Z967 u91 91),(R u101 Z1933 101),Z2801,Z3961⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4073,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,(R (R Z2274 u76 76) u107 107),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z644,Z1535,Z2472,Z3579⟩,⟨(R u1 Z827 1),Z1758,Z2681,Z3840⟩,⟨(R u92 Z1010 92),Z2011,Z2889,Z3980⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z368 71),Z4099,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,Z2345,Z3385⟩,⟨Z701,(R u63 Z1568 63),Z2547,Z3663⟩,⟨Z882,Z1852,(R u101 Z2742 101),Z3899⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4024 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1125,Z2156,(R u57 Z3112 57)⟩,⟨⟨(R u12 Z454 12),Z4122,(R u12 Z454 12),(R u12 Z454 12)⟩,(R (R Z1313 u30 30) u58 58),Z2368,Z3456⟩,⟨(R u12 Z759 12),(R u92 Z1644 92),Z2594,Z3722⟩,⟨(R u27 Z919 27),(R u101 Z1895 101),Z2788,Z3922⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4059,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u71 Z1169 71),(R u43 (R u12 Z2230 12) 43),Z3192⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4150 u60 60),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1487,(R u63 (R u43 Z2401 43) 63),Z3550⟩,⟨Z794,Z1729,Z2647,Z3784⟩,⟨Z973,(R u101 Z1938 101),Z2806,Z3966⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4077,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,Z2299,Z3321⟩,⟨Z661,Z1542,(R Z2484 u128 128),Z3613⟩,⟨(R u65 Z847 65),Z1765,Z2686,Z3866⟩,⟨Z1023,Z2051,(R Z2907 u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨Z61,Z4010,Z61,Z61⟩,(R Z1098 u30 30),Z2119,(R u121 Z2943 121)⟩,⟨⟨Z387,Z4105,Z387,Z387⟩,(R u57 Z1245 57),Z2349,Z3397⟩,⟨(R u7 Z713 7),Z1581,(R Z2565 u58 58),Z3670⟩,⟨Z894,Z1865,Z2760,(R Z3903 u90 90)⟩⟩,⟨⟨⟨Z153,(R Z4029 u90 90),Z153,Z153⟩,(R u7 Z1135 7),(R Z2167 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z459,(R Z4126 u60 60),Z459,Z459⟩,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2372,Z3483⟩,⟨(R u12 Z769 12),(R u37 (R u1 Z1677 1) 37),(R Z2615 u59 59),Z3756⟩,⟨(R u27 Z926 27),(R u101 Z1901 101),Z2793,Z3930⟩⟩,⟨⟨⟨Z264,Z4063,Z264,Z264⟩,(R u71 Z1175 71),(R u12 Z2238 12),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z609,(R Z4155 u60 60),Z609,Z609⟩,Z1496,Z2435,Z3568⟩,⟨Z804,Z1749,Z2663,Z3816⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R Z2829 u56 56),Z3970⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4085,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1219,(R u101 Z2311 101),Z3327⟩,⟨(R Z678 u30 30),(R Z1551 u90 90),Z2488,Z3618⟩,⟨Z864,Z1814,Z2690,Z3875⟩,⟨Z1030,Z2056,(R Z2911 u128 128),Z3989⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
