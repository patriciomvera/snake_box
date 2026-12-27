import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125356540198966) (lf 286725) (lf 286725)) (lf 216195324652584968) (lf 5839167571) (lf 69826438291503)) (node (lf 10805715081) (lf 11879702697) (lf 14967087323) (lf 8523833435)) (node (lf 972878684850667656) (lf 106115691372719) (lf 53332689952801) (lf 3260687)) (node (lf 88521223381137) (lf 44535120453641) (lf 7584161893) (lf 3277151))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 8560118005452542083208) (lf 4353854988144777773126) (lf 1974385)) (node (lf 237587) (lf 450611) (lf 68725718556749) (lf 69826438225983)) (node (lf 121506840682637) (lf 35738289045536) (lf 9445746397715736690848) (lf 3277089)) (node (lf 11208532131) (lf 8560226109437932765320) (lf 132506789388489) (lf 3252619))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 129754184630412) (lf 53332287348809) (lf 8892402629997261095088)) (node (lf 47832446984211) (lf 531454995955236886) (lf 139103053652125) (lf 141304359002337)) (node (lf 12819112095) (lf 46734412161093) (lf 468429893160960036) (lf 3326269)) (node (lf 11342749829) (lf 7315628109) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 16040452267) (lf 119311441764505) (lf 1876181)) (node (lf 1253401) (lf 4362575901) (lf 12913288357382577635358) (lf 3219847)) (node (lf 53328528777233) (lf 125908377182341) (lf 130857454854310) (lf 3244363)) (node (lf 10847144912193109418018) (lf 62128917192721) (lf 16980484331) (lf 105564391079976)))) (node (node (node (node (lf 1335429) (lf 139650191573046) (lf 1335429) (lf 1335429)) (lf 468400752277356552) (lf 5839151123) (lf 132507192090855)) (node (lf 14027202705) (lf 132503030849705) (lf 1810525) (lf 68727732019261)) (node (lf 87421711769747) (lf 140200686117023) (lf 436900847076114464) (lf 3195157)) (node (lf 123705863938193) (lf 3837319128084159954952) (lf 7047258153) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 126456722931776) (lf 40133852209157) (lf 40133852209157)) (lf 163834346455083) (lf 122610110881991) (lf 62129722499121)) (node (lf 696345) (lf 3691405331) (lf 105181121517887267174711324) (lf 572024230268092478)) (node (lf 120957017759884) (lf 141300197744825) (lf 6778806307) (lf 3309861)) (node (lf 1351717) (lf 876621) (lf 1080992019110461608) (lf 85772107743256))) (node (node (node (lf 900803498022609028) (lf 131955623329876) (lf 900803498022609028) (lf 900803498022609028)) (lf 3288719399) (lf 48934106505241) (lf 1007735)) (node (lf 10256777044239291965458) (lf 855785096552431766) (lf 9298154428528259072156) (lf 141304358772929)) (node (lf 12819095703) (lf 55530236715013) (lf 1892455) (lf 3350935)) (node (lf 1368103) (lf 14027432077) (lf 68727060930667) (lf 105563585773596))) (node (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (lf 8781505959783715651750) (lf 123709622493385) (lf 974935)) (node (lf 2214797321) (lf 1423205656265465884) (lf 123710025162911) (lf 3285391)) (node (lf 53330676293657) (lf 56630687899719) (lf 130857387475110) (lf 3178833)) (node (lf 100617059377319) (lf 123709085556937) (lf 16980517101) (lf 123156577386536)))) (node (node (node (node (lf 73733) (lf 1753174) (lf 73733) (lf 73733)) (lf 101716168335497) (lf 5704933445) (lf 140203907735727)) (node (lf 221203) (lf 16174686377) (lf 68725718605909) (lf 68727664771132)) (node (lf 119857371906203) (lf 1144019320927797406) (lf 141302345490653) (lf 3227927)) (node (lf 123708011454617) (lf 114912455614601) (lf 62129453998121) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 116561655005256) (lf 40134926016521) (lf 40134926016521)) (lf 128654538793122) (lf 122060287959190) (lf 508967238012370992)) (node (lf 10182981046451145162756) (lf 4026941476) (lf 121510733455517) (lf 140203773386943)) (node (lf 6375612447) (lf 141300197695649) (lf 13060772241828668530722) (lf 3326247)) (node (lf 2751766533) (lf 1925325) (lf 1925227) (lf 105563317338136))) (node (node (node (lf 10537246853) (lf 125358687682646) (lf 10537246853) (lf 10537246853)) (lf 4228243495) (lf 5973385289) (lf 1007699)) (node (lf 100615985504407) (lf 855785096552431766) (lf 69825498701915) (lf 141303419248833)) (node (lf 1318945) (lf 11953940561512800755716) (lf 61029808136231) (lf 3260741)) (node (lf 30239724216359) (lf 14832738445) (lf 68727060930637) (lf 123155772080156))) (node (node (node (lf 5435957257) (lf 138554572243056) (lf 5435957257) (lf 5435957257)) (lf 62126769446959) (lf 1008925627905638600) (lf 8523800631)) (node (lf 119307817394327) (lf 69823350956087) (lf 140202699612319) (lf 3178761)) (node (lf 87046201075363972919820312) (lf 127008023060679) (lf 57731273498697) (lf 3227987)) (node (lf 127005875298467) (lf 132506252353737) (lf 16980484301) (lf 138549740404776)))) (node (node (node (node (lf 565253) (lf 1966192) (lf 565253) (lf 565253)) (lf 128105521160329) (lf 1761367) (lf 140203773452463)) (node (lf 5570224147) (lf 106114751733905) (lf 53332555767837) (lf 2089087)) (node (lf 4093911069) (lf 35738356162593) (lf 9445746397716005191888) (lf 3244315)) (node (lf 2617548835) (lf 119311039013001) (lf 128108608659625) (lf 3244399))) (node (node (node (lf 9740205152083120300036) (lf 126457259802696) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 15906152589) (lf 1777753) (lf 141303419363505)) (node (lf 30238650343447) (lf 34638307581975) (lf 139103322218701) (lf 1153061708313116862)) (node (lf 6375596055) (lf 1153027620231053472) (lf 59930430971941) (lf 3326257)) (node (lf 10773348921001831055364) (lf 6241787981) (lf 7449960547) (lf 123155503644696))) (node (node (node (lf 385041) (lf 139652339056726) (lf 385041) (lf 385041)) (lf 12819243183) (lf 6510288921) (lf 679987)) (node (lf 118209782145171) (lf 101717107875993) (lf 69825364451415) (lf 1157563658807279808)) (node (lf 53328528793625) (lf 112713432342661) (lf 4353927054535982366758) (lf 3260743)) (node (lf 56628540137507) (lf 53331750395921) (lf 13429788191944845590604) (lf 138548935098396))) (node (node (lf 2951695242168969035784) (lf 62126769446929) (lf 6241869907) (lf 8523849851)) (node (lf 119309428072601) (lf 69823216672799) (lf 1144036915530088606) (lf 3244301)) (node (lf 123705863954589) (lf 1646665) (lf 62129454243881) (lf 3277149)) (node (lf 1035927981531652258) (lf 1080987069898653896) (lf 69826572574823) (lf 109963377180726))))) (node (node (node (node (node (lf 286739) (lf 126456051843126) (lf 286739) (lf 286739)) (lf 468400752277372964) (lf 6107603027) (lf 13503521126143666995246)) (node (lf 14026940553) (lf 12953460911) (lf 14832853147) (lf 13946306041455445885018)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 53332555735073) (lf 3293455)) (node (lf 106113677893785) (lf 3837319128084159971396) (lf 62129454227529) (lf 3318163))) (node (node (node (lf 882795696314450053) (lf 117660629778496) (lf 882795696314450053) (lf 882795696314450053)) (lf 8560118009301034123400) (lf 4353854988144777773078) (lf 62129856946257)) (node (lf 696339) (lf 417827) (lf 68725718556701) (lf 572024230805094494)) (node (lf 87971467575436) (lf 35738154827808) (lf 9445746396616225063072) (lf 3326241)) (node (lf 11476967587) (lf 8560262138234951729288) (lf 132506789388457) (lf 3187075))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 129753781928076) (lf 6510288983) (lf 9445818464107209818288)) (node (lf 47832447049751) (lf 531458844581478422) (lf 9298167940976811344076) (lf 141304359002305)) (node (lf 10671579287) (lf 55530505183301) (lf 486444291670442020) (lf 3211583)) (node (lf 15369314469) (lf 14027432133) (lf 130857723322538) (lf 92369446043676))) (node (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 123709622509769) (lf 16913301716)) (node (lf 2214797335) (lf 8389140541) (lf 123710025195735) (lf 3227907)) (node (lf 53330676293661) (lf 954875284611965060) (lf 1071984270166769830) (lf 3260747)) (node (lf 96218610196643) (lf 12396644407632368042000) (lf 132507057823949) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (lf 92919941079177) (lf 12470404365078758055954) (lf 140203907735787)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 53332555817045) (lf 68726792364093)) (node (lf 120407194837147) (lf 140200551833775) (lf 436900846807679008) (lf 3227925)) (node (lf 123708011454621) (lf 114912455614661) (lf 57731139051561) (lf 3342691))) (node (node (node (lf 40134925950981) (lf 131954281152576) (lf 40134925950981) (lf 40134925950981)) (lf 11745452195) (lf 122609976533143) (lf 508967238281003088)) (node (lf 237573) (lf 499763) (lf 123709890978005) (lf 572022031244836926)) (node (lf 1302559) (lf 141300197744817) (lf 7181492323) (lf 3211559)) (node (lf 2751766563) (lf 876635) (lf 1049465172316979368) (lf 92369177608216))) (node (node (node (lf 900812294115631236) (lf 138552693194836) (lf 900812294115631236) (lf 900812294115631236)) (lf 4228259887) (lf 5973401625) (lf 974947)) (node (lf 87421443301523) (lf 104465954168998) (lf 9298167940976408625308) (lf 141304224686305)) (node (lf 14966579351) (lf 55531042086981) (lf 61029942616135) (lf 3178821)) (node (lf 25841275035683) (lf 14832738501) (lf 68726792478821) (lf 109961632350236))) (node (node (node (lf 5435957261) (lf 131956831289446) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 123709622493337) (lf 974903)) (node (lf 5972959257) (lf 1564735) (lf 140202833862815) (lf 3293443)) (node (lf 53330676293649) (lf 179226167279687) (lf 1908841) (lf 3211601)) (node (lf 127005338443943) (lf 132505178579145) (lf 16175177933) (lf 125355600674856)))) (node (node (node (node (lf 2483101701) (lf 1835104) (lf 2483101701) (lf 2483101701)) (lf 97318121808009) (lf 6241820741) (lf 140203773485287)) (node (lf 417811) (lf 12953460881) (lf 68725718605853) (lf 68726725247036)) (node (lf 119857371898002) (lf 1581121) (lf 123710025113761) (lf 3277079)) (node (lf 123708011454609) (lf 119310502125705) (lf 7047028777) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 117661166649416) (lf 40134926082057) (lf 40134926082057)) (lf 15906201765) (lf 118761685827734) (lf 508966138500743216)) (node (lf 1237015) (lf 1499191) (lf 139103053766813) (lf 140754603065566)) (node (lf 2080595991) (lf 869299194036617376) (lf 1876069) (lf 3195179)) (node (lf 6778331173) (lf 1925339) (lf 7449976939) (lf 109961363914776))) (node (node (node (lf 13758603405) (lf 126458199326806) (lf 13758603405) (lf 13758603405)) (lf 7449468967) (lf 5973385241) (lf 1007667)) (node (lf 118208171548823) (lf 104465886920854) (lf 69825498701911) (lf 1157564759124345056)) (node (lf 35736342749213) (lf 11953940565911115702276) (lf 4353927054535982596166) (lf 3342661)) (node (lf 56628003282983) (lf 1712209) (lf 68726792429645) (lf 125354795368476))) (node (node (node (lf 3288604689) (lf 139654083887216) (lf 3288604689) (lf 3288604689)) (lf 35737416572945) (lf 1008925627905638552) (lf 7986798679)) (node (lf 101715094462601) (lf 69823350956079) (lf 140202699579551) (lf 3211529)) (node (lf 87046201075363972919820304) (lf 14362935495) (lf 57731273498665) (lf 3277139)) (node (lf 127005875364007) (lf 123709085524113) (lf 1957999) (lf 139649252048936)))) (node (node (node (node (lf 4630814725) (lf 2064508) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 52232641470487) (lf 1080995317913796782)) (node (lf 10403111059) (lf 132504104607913) (lf 68725987057741) (lf 69827243663455)) (node (lf 6241394717) (lf 35738221944865) (lf 8302034753247350751392) (lf 3178785)) (node (lf 6644080675) (lf 128107132035209) (lf 132506789404873) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 131954818023496) (lf 92918464454789) (lf 92918464454789)) (lf 96768433094796) (lf 53332287348821) (lf 132506789224625)) (node (lf 47830836387863) (lf 279253416822489110) (lf 123709890863261) (lf 1153061708313116862)) (node (lf 6375858207) (lf 9445602264933327044768) (lf 59930162274341) (lf 3244349)) (node (lf 11342749859) (lf 7315529805) (lf 8255299691) (lf 125354526933016))) (node (node (node (lf 385055) (lf 125359358771296) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5973286937) (lf 549504032302579762)) (node (lf 118209782210711) (lf 106115288604825) (lf 69825364418591) (lf 3162371)) (node (lf 53330676293663) (lf 125908377215173) (lf 131407277777095) (lf 3342663)) (node (lf 56628540203047) (lf 62128917192777) (lf 139104396091627) (lf 139648446742556))) (node (node (lf 10805715085) (lf 11215908654132681310224) (lf 8255152219) (lf 8389615723)) (node (lf 828750302635278472) (lf 11732417495893667069982) (lf 1843297) (lf 3162383)) (node (lf 106113677910169) (lf 44535120453701) (lf 7047274569) (lf 3342685)) (node (lf 1384489) (lf 1008921229187940496) (lf 62129856897071) (lf 116560447045686))))) (node (node (node (node (node (lf 141839281831940) (lf 131953610063926) (lf 141839281831940) (lf 141839281831940)) (lf 468396903785332744) (lf 5704933395) (lf 13503584177088541573166)) (node (lf 11879587985) (lf 16174686383) (lf 14967070875) (lf 2072701)) (node (lf 972878685320454280) (lf 140200686117047) (lf 436900847076180048) (lf 3326223)) (node (lf 123705863938201) (lf 3837319124235667931144) (lf 62129454227497) (lf 3342687))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 4353827965996922093590) (lf 62129856946225)) (node (lf 237593) (lf 417811) (lf 68725718491165) (lf 572024230805094462)) (node (lf 120957017759898) (lf 106115691389105) (lf 6913040483) (lf 3178789)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 128108474212521) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 125358553464916) (lf 110512261243017) (lf 110512261243017)) (lf 129754184581260) (lf 53332287348761) (lf 9445818464106941382832)) (node (lf 10256632915856673923090) (lf 105015777091735) (lf 8265136760400524181660) (lf 141304358904033)) (node (lf 12819095707) (lf 55531042054213) (lf 486445941139210276) (lf 3277119)) (node (lf 15369281669) (lf 14832771277) (lf 1941613) (lf 100066027552796))) (node (node (node (lf 11678236816) (lf 131956697071716) (lf 11678236816) (lf 11678236816)) (lf 16040452263) (lf 123709622509721) (lf 1040503)) (node (lf 1677910025) (lf 68723839311901) (lf 140202833862875) (lf 3252619)) (node (lf 35736342700049) (lf 1026932878649892996) (lf 127558852591782) (lf 3293515)) (node (lf 100616656707747) (lf 12396716465226405969936) (lf 16175177957) (lf 116559507521576)))) (node (node (node (node (lf 10872832132) (lf 1638472) (lf 10872832132) (lf 10872832132)) (lf 128104447402149) (lf 1744981) (lf 140203907735783)) (node (lf 1204243) (lf 12953460905) (lf 68725987057755) (lf 68727664902236)) (node (lf 120407060603027) (lf 140200551833759) (lf 436899747296051232) (lf 3326229)) (node (lf 106113677861009) (lf 128106595147973) (lf 7584161865) (lf 3178861))) (node (node (node (lf 22541666230281) (lf 138551351017536) (lf 22541666230281) (lf 22541666230281)) (lf 15772016811) (lf 122060287959238) (lf 508967238281003056)) (node (lf 696349) (lf 417829) (lf 139103322218715) (lf 141304358887615)) (node (lf 2214846487) (lf 141300197744801) (lf 6913024035) (lf 3227943)) (node (lf 55528088969251) (lf 181426532859980) (lf 1080992019110232232) (lf 100065759117336))) (node (node (node (lf 1207006483456303108) (lf 139652204838996) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 7449485359) (lf 53332287332425) (lf 974899)) (node (lf 100615582834835) (lf 104465954168982) (lf 1826911) (lf 141304224686273)) (node (lf 14966841503) (lf 55531042021381) (lf 61029808365639) (lf 3195205)) (node (lf 30239321546787) (lf 13758931085) (lf 68727060930661) (lf 116558702215196))) (node (node (node (lf 2214731785) (lf 138553901154406) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 119311307448473) (lf 8523800679)) (node (lf 396334361072549896) (lf 35738356211759) (lf 140202699612375) (lf 3326211)) (node (lf 87045020344130017658339344) (lf 179227241021511) (lf 62129454243941) (lf 3342673)) (node (lf 127005875314855) (lf 132506252353741) (lf 16980484325) (lf 126455112319016)))) (node (node (node (node (lf 4630585349) (lf 1867876) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 414379549934633028) (lf 131407411994799)) (node (lf 679955) (lf 16174817457) (lf 53332555767885) (lf 16980484317)) (node (lf 1286173) (lf 35738356260913) (lf 141302345474265) (lf 3326231)) (node (lf 8265006124671624773776) (lf 128106595147913) (lf 132506789404901) (lf 3342701))) (node (node (node (lf 9740061028098951421956) (lf 123158724870216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 11879620749) (lf 999917878962077846) (lf 141303419363565)) (node (lf 30238247673875) (lf 34638307680279) (lf 123709890928845) (lf 140754603065534)) (node (lf 6375596059) (lf 1153027620231119024) (lf 59930162520133) (lf 3178801)) (node (lf 55528088969221) (lf 15705260236) (lf 7315742819) (lf 116558433779736))) (node (node (node (lf 918820095555379332) (lf 131955757547606) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449600047) (lf 6510288969) (lf 811091)) (node (lf 118209782161559) (lf 106115288719529) (lf 53332690001951) (lf 1157564759124213952)) (node (lf 53328528793629) (lf 117111747322053) (lf 4353927054535982596134) (lf 3211591)) (node (lf 56628540153895) (lf 53331750395977) (lf 13429734148749317144652) (lf 126454307012636))) (node (node (node (lf 5436088337) (lf 139654889193596) (lf 5436088337) (lf 5436088337)) (lf 62126769446953) (lf 1794139) (lf 7986798647)) (node (lf 119307280507017) (lf 69823350956063) (lf 1008928926708973726) (lf 3227913)) (node (lf 88521357631641) (lf 15436677319) (lf 7584161895) (lf 3195229)) (node (lf 819750800968704162) (lf 132505178546321) (lf 62129856929895) (lf 1490998)))) (node (node (node (node (lf 13221568645) (lf 2080894) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 47834326425623) (lf 1144046262788374702)) (node (lf 10335994003) (lf 132503030800529) (lf 53332555702301) (lf 69827243663423)) (node (lf 6241624093) (lf 35738289143856) (lf 9445746397716005191840) (lf 3211553)) (node (lf 6644097059) (lf 8560262142083443769540) (lf 132506789404841) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 138551887888456) (lf 92919001325701) (lf 92919001325701)) (lf 129754184630436) (lf 48934106603593) (lf 9445818464107210014928)) (node (lf 47832447000599) (lf 531458844581576742) (lf 139103322218653) (lf 140203706269886)) (node (lf 3468267126628559306774) (lf 1153027619828400288) (lf 486445941139456068) (lf 3277117)) (node (lf 125905424130211) (lf 6241755205) (lf 16040960235) (lf 131951596797976))) (node (node (node (lf 148437157003280) (lf 126458870415456) (lf 148437157003280) (lf 148437157003280)) (lf 11745452199) (lf 123709622509781) (lf 2072805)) (node (lf 819742003801809042) (lf 105565532897448) (lf 12913153249393756520478) (lf 3187075)) (node (lf 35736342732825) (lf 117111478853765) (lf 131407143297191) (lf 3162443)) (node (lf 10846928735012546469922) (lf 53331750363153) (lf 16175177963) (lf 100066832859176))) (node (node (lf 11879456909) (lf 11216124826914795094032) (lf 8255168603) (lf 8389615707)) (node (lf 972865490711134344) (lf 11732696719620923834398) (lf 53332690051153) (lf 3211535)) (node (lf 123705863954585) (lf 40136939708425) (lf 7047274537) (lf 3211615)) (node (lf 26940786663461) (lf 1080978823225868432) (lf 69826572574767) (lf 117659958689846))))) (node (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 468400752277372936) (lf 6107619411) (lf 13503584176538450182190)) (node (lf 14027071633) (lf 106114751783081) (lf 122060556427418) (lf 68727732019293)) (node (lf 1270031589472165906) (lf 140200686117039) (lf 436900847076180000) (lf 3178773)) (node (lf 106113677893777) (lf 3837319128084159971336) (lf 7047258185) (lf 3195235))) (node (node (node (lf 22541666164741) (lf 125357211287616) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 4353854988144777674774) (lf 62129856716849)) (node (lf 204805) (lf 3691405347) (lf 105180088500219139439820828) (lf 572024230804963390)) (node (lf 990879889489084556) (lf 106115691389089) (lf 7181475939) (lf 3227941)) (node (lf 93469629776035) (lf 8560262142083443753096) (lf 132506789159081) (lf 3277179))) (node (node (node (lf 756688309946753156) (lf 126458065109076) (lf 756688309946753156) (lf 756688309946753156)) (lf 1433647) (lf 5973401673) (lf 9445818463007429755056)) (node (lf 10256777031044749778962) (lf 105015642742935) (lf 9298167940976811344028) (lf 141304358904001)) (node (lf 14966579355) (lf 46734143692805) (lf 1062977070777794724) (lf 3326271)) (node (lf 1026913085091496068) (lf 15906513101) (lf 62129722712165) (lf 1277980))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 119311441666201) (lf 974951)) (node (lf 48930482233367) (lf 8389107741) (lf 140202833862871) (lf 3260675)) (node (lf 53328528744465) (lf 1630279) (lf 1071984270166769830) (lf 3342667)) (node (lf 127004935774371) (lf 12396716473473078755344) (lf 139104396091597) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 1736788) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 6241820755) (lf 132507192058031)) (node (lf 188435) (lf 11879653521) (lf 53332555816989) (lf 68727664902204)) (node (lf 120407194820755) (lf 1144019871287591070) (lf 123710025212113) (lf 3211543)) (node (lf 123705863905425) (lf 110514274869385) (lf 7584161833) (lf 3195245))) (node (node (node (lf 40133852274697) (lf 139650862661696) (lf 40133852274697) (lf 40133852274697)) (lf 15771984035) (lf 999917878962077846) (lf 508967238280806448)) (node (lf 696325) (lf 499749) (lf 123709890977949) (lf 141304358756543)) (node (lf 4228128799) (lf 141300197695665) (lf 7181459491) (lf 3309863)) (node (lf 6778298403) (lf 1794253) (lf 1080992018976014504) (lf 1245208))) (node (node (node (lf 10537279629) (lf 123159664394326) (lf 10537279629) (lf 10537279629)) (lf 7449468971) (lf 6510288981) (lf 1007715)) (node (lf 118207768879251) (lf 101167352037526) (lf 53332690034775) (lf 141304224555201)) (node (lf 8191210140627843104918) (lf 11953868503918762827780) (lf 61029808365607) (lf 3227973)) (node (lf 56627600613411) (lf 15906611405) (lf 62129722662989) (lf 117658213859356))) (node (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 123709622395033) (lf 8523800663)) (node (lf 88520954929289) (lf 35738356211743) (lf 122610245099679) (lf 3350935)) (node (lf 87046200935750735069642768) (lf 179227241136199) (lf 7047274597) (lf 3195219)) (node (lf 100617059360931) (lf 132505178579089) (lf 15906676941) (lf 131952670539816)))) (node (node (node (node (lf 303109) (lf 1884262) (lf 303109) (lf 303109)) (lf 128105521160357) (lf 120960776315076) (lf 140203773485231)) (node (lf 3422740499) (lf 16174686353) (lf 68725987057749) (lf 140754468831452)) (node (lf 2214830107) (lf 35738356260897) (lf 141302345474257) (lf 3195163)) (node (lf 1335331) (lf 114912455598217) (lf 128108608659657) (lf 3211631))) (node (node (node (lf 9740205143287027277828) (lf 125357748158536) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 15906250893) (lf 122060220711062) (lf 141303419363537)) (node (lf 47830433718291) (lf 30239992635415) (lf 123709890928797) (lf 140754602934462)) (node (lf 4228112407) (lf 1153027620231119008) (lf 59930162520101) (lf 3260721)) (node (lf 6778298373) (lf 5436448837) (lf 8255283307) (lf 117657945423896))) (node (node (node (lf 253969) (lf 138552827412566) (lf 253969) (lf 253969)) (lf 11879702695) (lf 53332287234073) (lf 811059)) (node (lf 100615985488019) (lf 106115288719513) (lf 69825498701855) (lf 1157564758318907584)) (node (lf 35736342749209) (lf 125907840344261) (lf 4353900032388126785574) (lf 3227975)) (node (lf 30239724199971) (lf 62128917192781) (lf 13429788193594314408012) (lf 131951865233436))) (node (node (lf 5436219409) (lf 62125695639569) (lf 6376104027) (lf 7986667575)) (node (lf 119309428007063) (lf 69823216672815) (lf 1144037465621479582) (lf 3326217)) (node (lf 106113677910173) (lf 15436792007) (lf 62129454243913) (lf 3244381)) (node (lf 1035923583082487970) (lf 132506252353681) (lf 69826572574827) (lf 105565330604086)))) (node (node (node (node (lf 13221601413) (lf 109964048269376) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 52232641372183) (lf 1144045712696983726)) (node (lf 204819) (lf 132504104607889) (lf 68725987057693) (lf 69827243532351)) (node (lf 121506572230797) (lf 35738289143840) (lf 9445746397716005126304) (lf 3244321)) (node (lf 3615787041520735256611) (lf 7969930299079227113608) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 139651399532616) (lf 110511187370117) (lf 110511187370117)) (lf 1062946280492531852) (lf 5973401685) (lf 9445818464107210014896)) (node (lf 47830836371475) (lf 531458844581576726) (lf 121510330736797) (lf 141304359002353)) (node (lf 10805829783) (lf 1613893) (lf 486445941139456036) (lf 3309885)) (node (lf 15369281699) (lf 7315497029) (lf 15906726059) (lf 138548666662936))) (node (node (node (lf 1302673) (lf 131956428636256) (lf 1302673) (lf 1302673)) (lf 12819226795) (lf 119311441764553) (lf 2072789)) (node (lf 963870386419851410) (lf 101717040758936) (lf 12913288357932669026334) (lf 3195139)) (node (lf 35736342732817) (lf 125907571875973) (lf 130857454854342) (lf 3195211)) (node (lf 10847144907794660253730) (lf 62127843385361) (lf 15906726117) (lf 1376296))) (node (node (lf 14026940557) (lf 11216124835161333678096) (lf 4501428942933745877018) (lf 8523833451)) (node (lf 972878685320454294) (lf 11732696719070564040734) (lf 53332690051105) (lf 3244303)) (node (lf 123708011454623) (lf 57729796874311) (lf 57731273269289) (lf 3244383)) (node (lf 26940786647049) (lf 1080987069898653840) (lf 69826438324327) (lf 123157516910646))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b43e24a11836624ba507c1510671283630585dd0c85278e23189e294170a844514a09880210fc20a474f88220efc32d83510b6a1d343a5874f0f4a1e8c3d086f30db61e4400285d5039a080c1028277006d281e05180af055e06ac4ef8005077e1bb41a887490ea528160a4809c937b113c33582a1137a1a4c4ef853b056126f61578a01137a10543448a038a6a196a500c655082215024ffc1c30a8d27f606a8430922b0b3416580d111e9202606a80fe8c2b1994334866b12e61f0442c88090b36119c4f9837101aa185416b8955086a010c0f9891493f707a416549f98c8a191c4fbc3cf0b7a0ed24fac1830322131a4f9c46706e227cc26189e5890210b24b9c66512e51856237837109c627cc1d289a3076a143c1f9861513ca10d24f9c3cb078a0e72463c3710abe10d42f988c693e302cc16849ef86060c0403249e38d92139c29083f313c527b619f839c93d70bac45249e991821f0a45cc8b90b2615ec3f648b991721f8a46ec29911b9279e185830d00c92796069806493c723ec35b49e18082022a44ac3b11129277e34889dd8ca210524edc401084927661ed86328997245c15844c789960ebc26349d78cf21a424eac29b0675274e05989d1899a10c24e7c1eb0c1e15824e6c407099e10824e5c6790d4d272602781810251271e33e867b075927163d186db0009270e3d0874e938302a4056816c937f24742828507025a0f6c1f0835102da1d343d2871c926b125c31983db076e24d237ac7a10de926f624b895b8d261a34157895a93770d9c21049b98c1a157a46fc2d511bd26de24f8690936b0b8c41749b38ece0eb24d8c1b30b0a08224d7c2a1058126b61ee838691c30b3c166826311c10e4e2188393086d26ae17582d2935306a410d49a7808a0e8a4d2c52b0a5a225a4cec0251339268e1b8855e934302e405a889892fb0d144be499f899a10da4cec1c9040d266e0d98868933302f433b82be932f0da42ab488f85260a0c032427b84f6223c02e49958dfa01724c9c5250aa5090e029824293230f9402e87690f461bea4c7c1ed059526360b183229317195429f498985d60b324c3c3db0a19261606c82ce930719ac40449818ec20eb24bfc401082925f6292853c92f703542194583868a160c2a24979804a08224afc09b12bd25de06a82cc92eb0bac16549738cce21ba4b8c0d505b20b324b7c26b066525b614d864692d703bc10d49698b4e191a3b1c7790dd30eb4374876292cf07242ab496580a609124b1c1d50aad258612e81a50461257e0a1811292bb17944a2854692b7193c29f49598c620e0c2f983670ad122ee0be88ba92af16441ed838692ab0354167495386e2165c2b248a58cea22924a8c66f0cf224024a7c64f0d1d25362b981d50405252e0ea857f040925260c6829905b60cea3a2c7010f361d124a3c5cd0d1d1c1e00280b10db61e8c3834945838a06fc006494389ce0dca4a0c0d3086124fe2ed863c927b18242af44e389c610b249dc0d100c90a261448064927300fc1ae83a2926f07b42b0428b853e0a2c032425b810a096c03249358d1a194433e867b082a0eb405783510eba1e8c3a546dd8dba1d741d6493381aa23b2498c5f909a61aa2497c5250a7d24b615f82bd0182076c0ec889892571e9436f492984f20f84319492786ee167c1b949258cf21a3a491c06f00da0c82490c5b30b7214f248fc147090a13da48ec40108451aae1c2807107051aa635586490d51246e32686530d4d241e2378906923317fc35149178ca61a4248ac4e900c9244e143833304c6088a488c371086d243e3af83ac921b13ac35b490b89ce1ada484c1bb0435241e0c280fc920b1c54481c3ad0ddf1bbc3b3490189a61a9a1f4c3e90a4523fe25e818511fb0fc4237852291f70c1c184806491f3088c0d0822491ef125c28648f583d20192479c29103860892478c46f030a040a477c2910bd2191a3acc79b0eb123b61b8843291d7183c32041e383c6087a474c1e5059d239e18286b491cb14942b7854091bf07a446f48e384b223860a0806491bf0c0416448dd850e019246dc5e5052a0fc4368864691b30b9434948d786e2159238bc7a50e2d235614682911055234e0e185a5043d234623681008e671e9439948cf904e064442d48cd88de064408148cb80ba0eb437e87a50ebd126624c81630a0d23262cc856081bb050c04d80dc82bb057419148c7899a1a8a462c1ed0ac9230e0ea8554918312ec25783b4917f112c41948bd89461a4245dc18f00c922e62be8838916f0a6c0bd833a916b009407648b38cea155432b82c091631d6c457c05d0dde1c12456c04f011522ae0d281f891530a5419c48a782fe064c03248a583aa0af2442c6751109228e0d982b09143100432d41a3848a09040d18230913f12d41da489d82d20c7a44dc163063d2266002805d0dbe1e9437e46e5800a1b943714897800a0eb437187a10ec122561d984c891270b6c19e489180ba09f4447c6fb0f461cd2446c18902f20192445c18b067122262b78589107207b43f14887901a2054407834508291b8637e86ff0dc21b9436f8711000a0734062488583aa155432b82bc910712cc26083b49103076c2fd855490ff030c26a82ef10fb108c32c82be90f70f5c24e850c90f3123c267850690ef21dc2218455106521de42784471069210e42084431085) (q (ReplayFast.packedGroup 6 0x20644c38a53138e1d843af87a10f4a1b8c38e8005138206ac5284a5381461a3434885c9055e0eb43b0875f0f421e94371871d000a2704528c1cd006208123aec50506f610821cdc48901ee28a440687df10261fd452588150542202c342840d098e04541758a3711f628d415f82bd103a288c09c81c90cf21344352868d0be616cc2b4856106ce165440c89870ba2255c1d680310eba0e6c0b64a4f8d0a10344fa82a105b6070c19e833305d628dc47d82bd0da607242d1821c9497161c4de4a2988a2113c41a49e3839a067a466c1d50582252c1018031018e09fc389879b0e6d1ae64de85890b0e1f8a30ac05d02da0e7e37d839b8f461c6a194c5e513fd03de40580f7065222b210cc219073d0ca6342840d13ea0ca451689e313050ca630a8329051a0a4c141826b07361fd42378685081a27d424488190fbe163c03288cd103a1b2427585210d720f4c2f98630919b163c23780e106f219e44eb868d0b9a28fc40880d309d210bc1b38371149a205a44ac0d309d210ba1cdc46f0d0a10344fa82eb06560c9403288fb0fea05340a48521119a0e441cd82a1146a28a440e43298652292c44a49e9815a1f1a44ac685081a27d430a833306720b6c36485170a221a14206889508de03841bc8489015a1f5c3e289e90fb60a842c7867913ae1a342e687d3147e1f3c527842f016603cc16083a503aa165c3ea4a4f86ce0dc43ea8a4d83aa17e42ac4a4b8d0a10344fa832906660b6c44585110a2e1b2430a80e106f2122440c87f5103a1f7c150867913ae163c34685cd102a292c0798a3f0726204251fc2a1147d292e237890701660b040e481d5102e165c4a983a710220cfc5044a3f941202bc05182af0e9d0ca630a8328886b0dc421a4329815a1f1c2448685081a28fc175846f13ea23ec51188190fea207426682a1057a0afc33c86a5039202cc34685f30bf2241c07f85cd102e0ca440a85970a420e442b14a49816603fa51fc46f13ea0fcc02184c909021484194810481ef03dc4564a3b8dba1d2a51bc685081a131c03081870526013c091848309860ec41e781a2945f02cc4f9c02501f903de342840d101627d430a8a3701ee0a3414189f3140f19ac3fa49f384d603841bc84891026113c50380250fea20643ef89b10b1e081c4f98815039207544df8810940f122413580e106f201943fa88190fbe204c4f9881108ce034c07e49f38b1e26f44f98a07041127ce2c789bd0542282449a80150146281c3a78689056103de4058685081a27d430a8a3b06660b6c19c86d30fea19ac07b8025145e122440586150fea19ac34c80e1081a1a1440c87df1026163c4de8815147e2044524859713e529263ef82a1146a205c0ea82c1040e04dc523c26f04ee290617e87458e8a0172380c79b0e0128fe33587df0b1e26f440a8379080202bc0518a07040a07240ea88170b2e159451f836705721092503c2af140e1a4a07bca2f0d0a10344058615147628dc4fa833305b60ce43698a41091220643ef87f51026163c15089bd102a03dc23380fd01660b040e481d5137f254c40b40f78d0a103424488130b1e26f440a82a1098e038408a88110802282419f80af014603dc2cb881703aa0b044df83bf076e1a34282864f148b107c2ab49bf937e133c20f89a50aad03de26383a1074e0d9c1bb80f708421334521811f029e1af430c80649487131c091848309860ec41e7824103460974130856094830f141ff4a3f8fea0a843ef8a35057a0afc0e481d101861b842b0805d0be628f61f082770c6128ee51b8a3b051a122447d8a38947728dc342840d13ea122447d86d3067a0b6c51cc98305d628d440c87df0fea204c511858f05420af44de8a250392254c40a4a378d0a103426389f50526010c027808b078a130c24181228c2b18544564a31930618841bc8913146a166c1b887f5103a0a84514c2bd0cf21a940e485f30acd260e33289829433113c22987b8915b02a43d74615943222b4021804514520094342840d13ea0384310837909120a5419c86c70c2a244c51b8a1a945f113c4094a1b8fea1f7c40e881713ae15f40ea82af0409244e3fa881d144a204415086790d461004346865b0b72286a456c40d1432244c5188685081a131c4fa8295115a28a419c86c7145e28dc342840d13ea0a5426388ad1452038419c86c70c2a1fd43ef88170542075416080b301f928be4278a2e94530384342840d05d628a451a8a378b3627ca51ac7f50fbe205c519c2a1114928a62068a28909f113c21f884e94631a142068a19098e27d414a88ad01c210e42338a2906721b1c517c489145a28bc2b585a110261fd44de8814945f12244098811144a1004504850508420cfc1e98367074128b6334866b0ff928a647d86850c2a288c512c813103a287e2698810915b0fd445649138d0a27d4263829b0b4e0b6c11288f91226287c1994a2185420af250fc1c1001a03ec0a4809b00ca013c0914a19881a28645108a2505be28a40c58a1e94570b9c3e34a29852a1b4419e4a278bd6190a512c29507e21b4434280e113ea11bc30a8521099a0ce4511c2eb13962072264c08b07a2013c2644a218d0a10342d388db0cc5287e05680a90f512876175833894371004504865b077e14d405785d506a2270c3c84a198da20fc414a8a0d015a285e46087c6942b166c30686449427) (ReplayFast.packedGroup 6 0x170a121c8130d0a202c11c83390da618844c180f306660b6c37e849713921fd43ef8129024a014c0288761102a2284032822b048608f42c9857d128a203448988170136119c47648a1821604241da800d128a1e2e117823c8487260c24b87f5101608e419982db0fbe1d8440a80f301c20ce437e86850da62074094805100a6049433c89c90c42090c1bc85a11226119c115823d128a026c07e88c7004a286a115c22d04560ed4188c10d0019090e22784970fea1f7c3b0881513ae0abc051862107f6203412188cd0c1e0c423b0c4970b1226f237ec7610d8e204c2e28497089e1ae43fa86510fbe20642c789bd082a205405780a3126a290c094812504de09dc0868051001a065c00286ed0dbe1d243d287670dfa271c02e83d711ee04c428247618b8a204c24b8a1710391d7e26686bc8d73125c3464239901603cc35c89c911f608e43af876113060bac07087f5103a1f7c40c82a10cf20af415f88a514461a940e681390bee28c405780a30b06001429986ed0dbe1d243d2878b0e1e14c445080c6946306a411e825f00ca051409247618da223f44c182eb0fea20743ef880d054219e42288593057e229451186a5102e13342f9851d0a3e18fc23283d30b2a204440a841f068a0e0a3afc4fb0472272447d898305d617143fa881d0fbe0a8433c8a311032285c24884a1057a0afc51186a5039a04e42fb83ad0ec21d7c3d087a50dc61df426e80c1015e0012518c5c50da2179447e87df102a20340d9858911c70d142a246b981e6202c11c89c911f6204c4c182eb01e6125c22787f5103a1f7c33c8a170b8a288c47184d109ae014c35c8a39103220342c785d1130e02bc52946b99306125c40e86790d4a17cc50b85c50fea28d451886b907f62054188c5950c8108e64e488fb05b60cf452588130da208e409281450622097c11e81a90386160e40e8819102a17342c08a170826151211cc12913060bac2e28239024a05141888263043a086c022881d1032203433c86a5124a17e415788170b06166440a46ef875a1bbc3984a4b85b60cf44c182eb0d0a13ec24b86d30fea20741508679142e171415f8a230d4a02cc51285f311c6014c07f8467101a0fec52586410b462052471c1270482051412f8310810b02144714a57892e1a4252ac6570a7d1b6e00281b90db61e8c3924a51852e0a1403240cb81960272521c5ef0bbe0ed251bc3ad0c061d7c3d287968e6f11bc1f8851a8e431cdc3cd872081e703cc4f44515879e0f44120451185ce1a42079c0f30a221454405494381aa10ba28ac943031628dc141829314860cdc28a8065115a034407f4a438606019251bc18b146e250c1994a37915a27bc027818b095e0b5c19e85150246257c07f48f1808a03544784a178cf21a32288c0f310161444149828300ca27bc50b49f585ae27d250bc943115a27d606882cc92b31734346494385ae22b2486c29510311446079880b0d0a103428888ad13ea0b5c1994903878a0f3c321488b8672145e40e86c71031144651b89ee899306cc43243478bca151a0a7c4030cb503ce07988ac81ef0b7c19e40f38fea03dc0798451101903ce07b880d09121a14206880b13ea053c07b80f304d60a541468283052620643ef8065068e207436488fb12190d1e2c680e10cf2275c34683471022119427480d31206295a079c66b13d202b450b82a10d0a10344fa8a5105b603cc364888b05d60af451a81c90c261acc4a1856881e712243358685081a27d415089e914a20b6c3ef80ad142e16c425780e1103a256433c89d70d1a290c40c858d0b9a174440a895d1022240c2328a5505d6222c28b851114ae034c06780f3128a132411e8a59845a019252bc0fd085e00941b382090c520e1a52ac2bf0d4a02cc31289f294a30ccc19e82eb0a2a293e52482be948719e415080e1081a1884368888b067a0bac16d82bf057a272c35287df146a04e40ea81d10be6180c31f87990b2a1e844438711080b100420280c693e727cc10449c1880a100c44b495d8b1a19ac1a3826f04ee189435186e189b6136446543478cd61004504834701460abc104820300620df40e8842501861b8402e49598912171434686510cf210541a288c10bbe21a2263ca0108290e6e1d686ef0e45090e2008a0909a61d720a7ca07115a2574135848901ee28a4406880b052a20642c6881307b618c42f986330ba2171428284cd0d0a10342638293050601940bb812b130e0a343ef87f514962054070839b1382034c0a784830212130c4a283b10796090c2a382310b5a06944ac83470d7a207433c84d114a5270626689c10d7628924aec8ad01ee28a4342840d1016122440688130fea292c40a82a101c227d452787df0b260e6c19c89c112ba206436983db130e141409884cd12060ac452186890d7a17cc3154a43815e12244098685081a131c08a868d0b8a1744529847509860ec41e881a30246091c4af843706ce255c0188614873f0e7c02e4903814602bc0d582af000a1a444ef86ed0cfa19ec1a0890292bb122407b8a29101620343fa88131496205452787df0d0a10344fa84c701c20e6c19c89c10832164c31086c7103a275c05182af119a165452183d1023e01441b1895d019e0272466c7df0fea0a8440b8a3505f20bdc46649c18b26204c408840114120d041a380a30eba289426784d50d8e))) (q (ReplayFast.packedGroup 6 0x297e0d98a5e961b0d9c2134a53891612545294b0b86d2154a584c3db0b2218c2583c65115cd2c1614c833c96071a84285496386d2258a580c2ef15ff056c18f4afd85820af437381370e26031a57dc2470eaa0daa14ec67115f50a2614e828895f70a8417882be95f31d5c4c04af78ca61a9257ac2d713de0b2c16681f312752bce15382a9048d2bc61a7874d0de5258e2bf89630cae22924b1c67512c5289e14b83ef144d2bbe273842c95db07541034aeb8cf22ba617886710d4d2b9e33784d30d45298e337842114c61a8a572c53d0caa1052571c4910d212b8606c88ec82bb09d40ae4adf8b72196a56ec2eb0d752b6e1b889b892a720544a9880c95b304b409c850695af0bac4544ad5849a28da569c5270a792b4632a8556959f182c3594acd930214a43724acb90322b2614a822a958f125c4eb4ac58572081a561c6c910252b0613682f306392afe4c087571196136c1b54abd83e2158255dc25511951e4e0d582468bab17541d687929573100c20a4ab784e605941914ab582b202e40764ab388b620c23b1c5f70d49129e3b184a695631284557c5d10d192ab60728204951f14a45474aab860a242a554c2eb063d2a9e39a827e954b05943754027804e06d4104402380a2008a551c2090332081a550c1e1040d29d65358a75153f173c3b94a9d8f2e181a54dc8ad101d2a662f883b4950b17a45424a978cd2247254ac275152705a41914a9185f20bdc4ca4a8f835a14fa546c65d10292a2e0b0850c946318cc51883e11329004e1018013040d2a260198204950f122c2834a858bda2192541c3d7092a1412540c2470e5529fe13f820294fb19744134a7b8efa137253cc4030916134423f46fd8dfa032253bc12f02621a9a0b9c39f02e528c6319862d07ae28c253aca6b0a8a0d2c3b94a738b9e2602538c5f90cda1a8a537c3d30a1529b628586270d5129ae2e385270a7d29a62fb85c70c59299e19e83370606223a532c0331361298e1b385f30abd298617982f50dd5297e29285730a7d29761f286dd0ed1296e19f854094a7028c057889694970d142a04a47891612544d94a3f8be618b251cc6b304ce1ada51ac3dd07aa271a518c5f70ee524063378900847319b411c4a238dd61d5c1b64a1b8cea07542b985250aad27fe1e98632939f17a434b49c789a2135c46549bd8066164410449a7804e08124c3c05d0f3a180a4b2c3d7119525762668367085d251613a8320927300cc4ab49358066115c4ab48b191620dba06fc6130abd026e0a1809b01bd24be13885c9119508460e482c1016603f410880fe925b19e44e5831f063a1a44098847709ba01cc495c8af0f091abe29186af0a35243e147828100c922fe14682db06651f063e0845b107d1ee63dc88bf0f651ee6223845b0f6d1e9e3d287b908b620d23d2c45908aa1eca3d1c04307ea022a3d0c2a3054a1b923cdc4d109a626cc37487030dda1e3e294865a8f131fac2e687ee8f0f1a4c3478493094a19ec4c0478385420afa392c9c50dca1c944c085d303711dd62ee83b48e9311544c346ed8e921bb23a3c7490e8d1d063a487408e731d2439c47318e921cc2391c7490e451c563a487148e1b1d2438646f78e921bda1d6c783075901763c1805c800b1e0c00246e78f361b9a3a8c79b0ea114c63d0853088171e84205472d8f421cb2393c7a10e4d1c463d087108e171e8438547578f421d5a3b2c7a50ec91bfe3d286fe8ee71e9448742478f4a091a3b8c7a50f1d1dbe3d287748e9b1e943a647098f4a1c2237dc7a30df51a0e3d386828a631e2429847658f0e14c2205c77108151c0e3b9840a8dff1dbc20543ad8eca0eb202ec70300b91bee37d805c8dd71bfc02e40058dd60012373c6e700091bb63768004922b19cc496475d88821d72489c275148d23ce16c891490ff19dc43f48818cea220245bc2db116d236e2cc89fe919b11b449c48c78ade24ba455c5a311e522862d088da9113161c444484f8b3a273a421c25d11551d9e4278842845708ac4f447618a4a15523a7c8170af620323a2c4a313ad1c161b889a68e031c0402e46fd800a24ac38746df8cca207217dc74505f5185e05e82c084d307ac1344583817a2042123c6df0009090e316862b00ee09ea115c22b115900ee01d821a8457202c079822b05ae0ccc4e489ee847317e4352422b901603cc11c833906660b6c12186c90da21fd437e8983048e10fc22884390fbe206440688110b1e27243828583025204940298051045608f44a2809b01fa23b401288170a5f07541024247854220643ef858f1392207430b867901c21c142c180af014614cc094812500a60144450822b00ca0ac411e8247128a14bc04d868d0ba217243b08a3f0e9e2034408841508de23b432a88170bf2230a3b0c0e106f22574025881108ca03f2382c1a9036609144b2823d102a0144092822b914208ac03246fd930627243fa82a10b8a02bc051812510321f7c2c7881d142e249430b82af0b0614bc52182470216019230bc2f9057e04e44e5452f8cf21244250868b081e185c297865a8dc716242c788648a5f14bc02e827700e20822297c7050dfe1d243d087670dc60eb429780048c2f18ac31985f704ee232a121c80b04720ccc16d833901e61bf4121881313921fd43ef8761102a04a4092805300a22284032822b047a251408683b50c2e) (q (ReplayFast.packedGroup 6 0xb844164bd58cf226da5e9c2e317a309d418e4bcf86d219bc26985530c9e1a8a2b3c59f06e2159a0d3c25f04c6069a5e6c5dd0f152f2e04f80190e952f2633d85cb0d1d123e24784d10a0d1c0e4c087030cfe196a5e3c4890a192f160f682ce978700345e0c0cd059d2efe0f68816977b0f6c2824acd8a4e2b325ddc299050e27bc03282d181a20b42468c0cd11a123be5b488ee977317343494bb7831a27ba5b4c2e70f0f2d3c0d781b701421b943c385d30b962604249c49316d12d3e17382b1014202ac32982a3122e1b943478493094a2d3a5dac4890d2d2ece24784d10a092ec61df874b938a1d2c1a744cb893e132a5d7c2e71249132e17384ca975b02b44074aef86e22bba5d5c0a50f5d04fe082813f02012ea616c81ed008a0b3c11180d105112e9632f881a9743092c286850700ee04ec3754b7b8e5a1baa58cc24d049215524ddc1ed05b20b2a4a9c1ed05b2255247dc657114523be40d88eb815a17b2469c6cb11dd18d60d781b70c69228615886570a811d3e0d786e48c6b02841234231848a08ec2ee82308467061c11943998c12268a134c6090ac101ee03d86670cd219ac332881710221fd440e8269103218342b589a30ac220340f685930fbd09a62c7826903da1f7a03dc56b00f6206c1cc8635102a16042c3856f0b12206440688170fbe197c427880f05c21f1c2f482910e9e182431f89a30abe1b2c35f8811144a0d9c58d474f852217a40d1888300a6013c34b83b500ca1afc085881d090e1d3c26684ef163220444dd85648e9f1944200881106e2268c2b285f303da1a9431bc2f10fe918d603d865d10350e6603d881b0c6a1f7c1cc88170ade2a3231ac58915190e6603d881b073207240f687f514420bac546880b1036160440c86cd05360cd416d8b988bdb197c4074399901601ec40d856b051a0e640e181c1102a16042c38819101a1b342f488ef07d60fd42f6863f0c12183c1da81a3096601521ccc80b051a01ec40d856b043a087c16a82db004a1fd43d782a107320b0415f80ed04a20bac0a8812f014a0ce417486cf0e7a204c0b38700873315ac146821d05b61ebc16a87f5043e02cc05e881104d2206436688ef174220341cc88ec84d316342c0895280f701ec40c85810b1e20543ef82e310160a34330880f145608ac0c188ac846705dc032407b80f60b8c405407b8e9e15ac45088150ade162440b87df053601ec5d2881304660f4c1fa8635103a09a44d188108c6b1b1c47d86b484d319e4269863502a2142a119c29b174a204c32286410d8e171440e8a170cf2127c3e389a31022289448082eb0c6a0cc40bb818700ca09a40f58233043918d648082eb066622fc16a87af16f61fd203dc29b062617cc304860f0c1a207433c86a30d4a1334175863711d61b4431a8a2503460dc403d822b11a52e9e22f842c80f701ec032813f086d23ae266881d0c8e0ce42e288a7142e204c512849706e2234e216845f101d18de266860d0c1e18dc1f883f506722894032813f122122863a7856b1142205c2be87df053617940e188eb068e08f42e082610c3e08c436381a50c8e0e5c46948eb853617940e18641068e08f41cb821f11560b5442148a186260a5445085e5102619844078a2b0456125c0a88177030e143403283d311d52e9636883f10c891d3e406874f0b0e16342c9881510321f7c171880b053617940e188db048a2e8e00f8661079a0d8a5d0c587151917b634b89cf0bda2e7e40c858110292e7603780710c652e6e0c1889297331ebc5cbc65f172b02a44074b51860a0cdc19a8b5104b52e4e330880e9723198440a4b8f802a0d4a5c6c59513712d665ac868e9717139c36286b2971301c4036850a970f2b442104b858216121a5c1c36908412e0615082b096f702f45bd4b7f852218fa5bec199056124be17682ef0df61cd4497848d09362d0c13e492f8df61cd434886930cfa24bc13e4b7b8ce2108c2138ae70cb20d9c2f982c1039215442b1c563102d2de6150899896ef06bc1584b7584f224be2e8892e96e70da421344df8efa137a5b8c16701d92dbe0e881cd1131112633a80bd08920da4160865908492b1656280ec96db0bc43388a2096c70a845b1831c96d712345b4c67d0d212d9e348868f07822d96246898096c70af40fe82b096c30bac0a8833296bf0c741918b0105da05ac4654b5d84e605ac1914b5b82a203ea267c4d5099e232a5acc64f0a792d5e1588b55814e1e825a9c995013e091a52aca55056128462e68a1096a304fc1664b2b93de2caa5a7c5cb13012d361a2880c969706cc2a24b498b0a06cc1014b4789b219bc2fc86a2968b0bcc17a88ca966f15e459b4b418b922d025a1c271125e232c5a0c67b0d1d2cfe2fe85f7119516fe122823b0b7e08c259ec267061d2cee0e48558967315dc59bc5fb0c612cd604780c4966715dc1b48386966312243484b2f86da2732596c64f0d192cae447833496530f6c2854b278a0218c2592c2390c9e154a591c3210d5224040ad816b0bfa17dc34088cb146225941e08504964313342854b1f86d21562589c67f16252c760d98814963710042104b19839207b43fa867105e2246c15e4b1785e609c41904a738b8e29ca58ac3490f41025e04b80c496271a04465442f816610ba588c6550aa52c3e34086a292cb0f844b24445817a11144cc86590845) (ReplayFast.packedGroup 6 0x215c335880708b2199c436864b0c42150429f83bf099220f42d78033127208141b381c90ac9132619f837908be0dc45e588ed085a2b8420b8197099a13b4244800d0a0e01440a8895f0245118e30988e68587192c654415d82ba1f7a0f0c66110c5057640580a90586266c326815d03c20b8c23184c916622f4c66c88a310893366273845d085a335c1ba4bd38cce198466b8846966319a4333864d14ca3332264c64d10920ac433084c888c70b8c33486670c922f4c36283f119b2139c2318b310a313366334864d0d5e3336451885097a721544248ccd10d507860ae86690cce0b0c4cd81e117a621b442b887119af18345c54bd38cce2f4c66ac6690cbe327a666c46915dd2f4e27386b30cbe211c306884894cb0dcc4298b8d10a91abe330884083c31b04362887082bb19ac333864d04ea163c0ae82e317a60c8c55b82b1025e03a40d5820704a207820aec27502ba33342f6886714ca20f20aec58f02ba09d433486670586266c6668cd70d823364273890b0d660bac2f9894519aa18c40a888470faa0f4c3574cd98cbe210266bc64d10ce334c4514ccd8cba333266ac46315dd3336330884a98df02a441042c3972a192432f82c30fc21fc43f482e30cc21fac053809f15b72d543a78c028587202c330865f0c9a0b0c430885b05c6228a161c6490c9a11640b482c319a62b6c0538c6f00660c8c139826d063e0ac466680ec98df31bc41b4adb8c9a228c4334a95816603b2161c6490cce0b0c4cd8cd315290b0e43682c316aa218a54ac1690cd2192456d8cd506e22a544dcc59b137132ce2b589b90dc52b6e65988570b362b6a66acc6f10a1334e171881a99a3164c2c7883a999f179c1f5863c933719943f98cc90cca193432f89b5056219844cd4ccd835604dc5a94ccb93ce1adc35a84f30c2201925a8cb5111cd3326054884c998f02a44184cc5826e03b2661c33f197133060e48cbf85d60b2265ec649128d32ee30685609973122420b4cb78a1a11dc2704cb58152212a54ac64d05622a542644cb390e232c613a8322995f17146244cad97420c7a655c86d05c620a2628cc51100d120e09181290906044a654c1b30b9a14fa653c0a90ff5329648f843097af2f5c3ec82e30f9126d64da887499472f240d78724803b070410f801d082d328604180890445327e05488408b0b161429f4c9d815221220aec2e102b9326e54285e510e10ee628383b90a1532660388630992f05ac13c832295170f8454547418e820ba24f8c1c913e13256376875a9927060c45f4c9185aa0b2a647c28d0455323616a82c8991712345ba4c8983322262618c5d11861321e2e88692823b174425286928233047408c850696f71c5452341e196f60782642c65114e1320e61689809903134c24c419f8a52067a63fc1a503e931f6059842698f7193c2aa4c79897a1a5a44dc2e1113531de03b88ca98eb00dc37a86ea96ef1e845bb86e498e700643d04c718f420ac2637c1b316a931b60b588ae98d7125c634c34513bd319e0ea82ba883b10742ab4c65849208125b0c4d312022d842834c6383660812630c08f0581317e15480b505811eee42280a90f75317605787a0858706cc43142bb8586193415d4c5b85c62b1a62cc3451079315e32b864b0579274e4e986a698ab028c1234c5385c619ac5b14c5185c61fda120c241047617140d4853e899313243f74c4f85c62492626c4b70a35312e2e68544989319243474c47806226b2622c57f03aa0da433b8447114a155c2ac86550d421082621c0ab0f4126f634084d10d46188c28243498b1e00cc4de82050ada1514547826f0692091c620c72b03c10f1e32283c70c7d30fe2ed8696987b1a9c12a86a2987701743ce4217842e18fa61cc1b30e4930de380871301912d5e1718b56986b194c1584c338ba630c624d8692985f19e45e489250d22174c24688ca96ab0b8c1588b55180530b60d881ab0dc930ae16b82cc9853139c232851c873f0e7c0b746af896e11a43574c279236229252fc2a10cea075416049798ae614940d98a5f0a82171419f8647074e09ac4bc4c258bd61dd2611c5810c612dc60168b7088af00bc22b4b2389a62c8a5a1c279168524be18a892e98430b844c6445788ae26b25ffc66f17fd21f633b887c888b19dc2224c1f889a2a0a508c57914212d1e3408b46966f119c4994ae384de2cda4bec67d15c51e2e2ef878a80770a3c01d45718ae225f253cc68114f12a5e21f8a968733166c1cc4c1d8bc22a6260dc6cd139d1e2e0df878a949714942b88a4a98330ac40558792982f17143494c15869206dc2a04b118aee0da4588462f80ea01cc3174b1196221092609c1ed181d00ee0e0803a982307b446bc59f11ad303e2cc8564981b130434b4c0b83ce1582604c0d9086d301e1ee816b0a1930161ee850a932f15c4292899698072f245b34c0187ba0e221a1c3430692225a5ffc4d3120219442104149859e05241654bfd829a10da5fdc6790d452fe60f4830b05952fde0e0822495a32b442124bf58cda0bcc30086a497e719e411c4bf18ed20f925f7c6711522265426b86a68adb14942b6853e97db173435c4beb8a4a15b42aa4be9808a08925f3c4e50d6d2f96304856897c71fc4288c679093e14425f0c1f1059d2f7e3f287e908761f9a5eec0070016071a5edc0ad17b302943da4bd785ce)))) (q (q (ReplayFast.packedGroup 6 0x1b9443140df945a037c4608a2d01be165c0c28caf0a8e0d5c1af83b509ca146c1c5856503e20c4424340df8b2e184c06f85df157a151c1af838f001a0334483482b85c619a4326866119991e4e21a89270dbe1b043c984e70d66184c30c88bb185212b425c83b48f27249c21a87930cd2197451488508f271b7c360866b05c20b0c27386b30c26186432587c5110622ec28e464b89ce27f221ac64d10be25cc41381b3086a227c158443590be25cc41381b30c9a0ac442f8973104e06cc32f8821086a00ec40f443592e62094227885f104e06cc2c489270cd2208c33587f701aa1b7c3258371086a13344dc882b0f2614fc20985070a0a054431489f292e7260c161885f124e19ac3fa89f912e528a60d984c893f3204c4fc8815036600ec40649f9889e035436f8371086a32cc266881503661e4c209850702a20c6c4f9498390be17b444f89738c9a2c7415849379146200242fc6491726217c41289730cba295c416485f8cd61fd45c982c3124e1b7c32480d512e6197459b89f9145220d443089830b26217c3068595171a0d9c348868f0862104c2e284f314a224da4fcc65d0db31b6440d49838cd6199c13a858f1962054407e802517a20d24551820704a231024b9c65d113d24de32083d30705249e00e87ae92170b640f682c89213013c24148d7985a0d044c048c5853e191a446c18d02f60192435c59d16fd218e34884910d91200e07f810501a6010403247d785da09c418e47bb830201923c9c64b055e150236cc64914ad0226044863e8d9319245a08ab11301156e17184c98c9a0ac21cdc39b02dd118e4f388f288a701840ca43498c9a0ac400b80a30f250b16021806483c309d4584415d85b22f12074c03d0201036e2d98ad48077192c1a2858b0a8100760f0801d0cce19ac36f86c9007613245558802807719ac0ae801d0dbe078436c86c909ce1fd418286b6803b0074333803b003a199c335880303c225cc26484e702ba1174216843106ea036c07486c50b4e0fc41448519095627e2074c01d0cce197c43680e910c60b1465e886a81d300743338661007702a4423401d803a00ec3358ca6807700744c182c503c219243358a2d0cbe201c3308801128e335c402401d858a2e5c2ad801d18de05740f6846311ae0d243068cb5007605740f68c0f06ce32740ae859908a61934663858d056231240d485c50a8e0cfc1c2838301d218a4191434982ba078423188c9171632d401dc3490075114e2298ab2869319244a38c9c807703843dd401d8cc2156c5cb815d03da0b140f0834909ce1174218842d01b2036c3eb860d111a007465e803a803b07840ae80a5003a1f4a446c1e102ba029400e87d88faf05742ad82c503da2e5c330834903c22e2c446803b814a00ec3eb488d858a2e5c2ad815d03da19841a4888d0c92251c0f0855b058a05740f68b970cc20d24052803b0fa522360ae81e1014a00ec3ec43498cd20574324834910ad1f064a388548f4f15a449385608ab72e5c162866510ea3324332866910b205740f680e111ae20fc3e0866103da192432688690b0e251c439859d05220ac462488c5035214ec1b387a6858b281c485889e8077139c22e842d03da10c406c80db003a1af418589e7058a2234147803b189a00340418908803b12dc30c855b00ca22341478c4d003a020c00681bb043d242e0f08665103a1b0416184e71216257418586c1126e279a4aec80b05c21f1a49bc4bd111a147c03f8128914f1b0c5a8489f99a6202a42ec82105c6212a0f0c1e11729216e059895c83c3078433388168fff0a6c19a44c98cce19a442941e18cd6078436f87f50992057236cca2d099307b41828c9083c3202c5d286670c92132442e80a7013e216c0f044c9974a19ac32484c90ffe029c04f86d910b70b8c56d44c98dbe1324306815d0b3a24da3d3c21f004a0e12264cba505c619ac32484c9100a251c36cc661100113265d286850db2132417186df02ba07ec07086490c9a30443d38661014e027c158868f0d22227c42f894710b5227e17181691526123418f82eb0d6e1334285862919462192264cba505c619a436f815d0c9228b40f68661069321444a3834910a90fa632f882c8693167465d42c38cd220420aec7df02ba0c4c1618ae11662296c36483e90cce19ac0798349060a28b440187fb09ce12ac44f86130d650d2618980f30d92242c334834910810fa60ae82c314b61b241f48305060e19ac51684e7114e147422e8ca687d305741618a5b0d922cc457083e91216118e3348c9e87d31b2448583498cd619a433386c917ce28b4429885108c606cc1da80a5013e1f3c0c583e910660d242644a5b96620b0c33288691796296c25b80a50fb52f2e3328cc894b71994334885908ba296a1a4c5cd0691296e2c481b30c96296c20b4b3182ba0b0c36f80a90cd62cc418286610ff52cc633486c912161aba1f4c4b508d20fa2570c2c302ba2cc436486690cd62b8433586c919aa197c4858305194d2cc633288750cbe3322570c8071556215a4cdc65d10e90b0e05482c291cf164c2c488368587203c33388170dbe19ac16187f502ba239c40c493987ca1412264c669145a239c42a42c3899219842c782c31029132636f866b0cce0574330865f10c2201c43688e710e2132405287d891cf1b1c30688e68993219c2c481b30cd2) (q (ReplayFast.packedGroup 6 0x2b1c3f2846108da1f9c3f184d315ce0da42ff842710b32d9c41ac7111669074e06c8439022a03d415980e111ae230441a89b510de2164426857d137211b441f83690842109462384d5166a1c4c380826d03a60c7412a8558906b03d406c88d71182045421c82b301c226a423688b901c20acc21c80f5022a23044d4846d13fa20e4429886d195620d24fec11501c227f41718c4f13ae2b0445d849b091a289452bc67917f629c42ff85d5119606cc1398a29971208224fec857107a134c1b48bcf17fe27342108c470bfe180417a89b911960c5c1dc49f989a626e45c149a9908e212c420885d0cf2275c26989b911762b9c24d848d084617fc4b9c77313f123064b989b510ea216452b84970ca619ec33e8a0911821a4a46bc461101e119c06c8439135226d443a883f14ae125c329867b0cfa277c05188d7056126a606c897398b6206a49bcb130cb5031638980c481b30364405493195ce153432d40d981b20354059865f1022289454b880e81b3036440944c98fa2120e17080a1124e2b0449b40f980da0e7a06cc81d01b203d421c80f909061fb43e187e70992058c17084d308da22e43f18a07179e22ec18f8879077217fc55d448381f2036407a82b3090611b4485843909a624c417a80e10f8e0b844c6827313f924c6269890117fe1aa433f8681070a04340b1891f8faa0da43e5490b8f9e058c17088878142263418f892712e521ee50389fc8c73134c49889010d5219fc340860110f604321a4c7cf015a210207cc65f01f1043619083b9086e09b41b48a3681f303643ef847106f203d421c82b301c2221c17582f5144a20444078a97045e12241a482d3059a03e409489c9024a07bc0d081a500a601940858c1d076a1a5c31c823c81f3122407080f9025204940288053001a023408683b5018a16c45bd48879022134c48086a9102e203c33f86810bf2180454b843710f7056c0b588738e021c4c59a443786420ee4285827314b90e1613a858f164508be17a84d3152e141c59a816b0e22298206cc0d9059e03d4166826308ce0dd45fe830e81b3118424180d901f210e407a846706ea118432e8437099a247c092838509121a5411785c30be61a8c32888868c731b5c31c85c281b3118406c848393d2203a0fbc16312ba0c7a06cc0f508ce0dd406c80f903ee014400641f790d2120c169806303ed21a6241814502451d1617287448ab7203c0f0c0b3152d03d6405881303c228a416c81ed087225744a98a5306e6303c53287db10b220fc434855b02c6161c4398323063e21ec5948c9704e209ac17584cf121629ac07a89a894cb07b44a98a5306e6303c5328a9391de2052514c11503c228a440e8a658872294c16c81ed01c2254c2388373081a303c40884d3102a20342c389750ca6193c32882b1182a108c0d78a5b811e1c1a4bac1ed12ea2402529c2d903da01142cf822304d625d418e4a2983c2254c514880f0cbe227a514c2d903da103423880450b3e088c147c281051e052403249fd8142249c4fe8c3d0dd5281e0b08c0493fb028432986511832108c4fcc70f166927ce59a870f0e261dbc3808c3d0cf21a0425449b98cb2102415881b103561c1a4c1c5930c9229f20f0c1e110151dee3bd879f09520eac30141e183c2204a49bc93706460c7c4b9c27314c124de0a9815f0dd5249e6168340920f02bc37248c181460efc64182b091770bd457f485f89a62c6a0f0c1e1103a11b4407843908ce0de42a482b301c22044512885e90c7134c4808bff1412141433f868106da0edc57c485f88022a5c210809786da1d543ad871510be141c1dc848b0ee619fc57389010b720bd404b865a90bf056c59a482b815a2b1c3ec434198860ac20f0c3411056227c2a4881d101e118440d867913ae2494246849b101a28945fd85b303c21f7a41ac67913ae313c2698ae7091a126c2d981e183c210d2415c3410bd91e4e4af8124868310e43c987f3107e164c32488690cba26d443a8a57092e277c349867b0cfa0d040f085d48f271b643b5c89f0dbf2b1c40d46d98cba10e4364c7df11ce203432488148c970b8c3f8464983660d142a084c70a4e14a452944c7868a131a2adc1ed0b3a1592264c7e70fca32043e14435987a28dc35143e781e20c421c2c88302490d2607c83118302238206cc0d9013a247c60442c381b2329404e41f186ea25ea00ec667102e19ac00e87f482bb009407d40df870a1aac01a401d924e0b0c06a815d003a1f7a01dc65f0fc9007650386df003a0c14493866910220354615401d803a037c161803b08ca1eba01dc03b03e20b0c06f84390cd2199c324864d124e1184233880f0622218441a859301460ac41a4868f0d2230b43aa876b0782124420986c906de0e0c35583e68623037c0f8803b124e0b0c23086d9101d07866588bd1192e07845a0815b157507c644f803b8cba2c7416180df124e119c32e8461101e203401d881481bf1b7c3358669124e10d406f88230c961fda06fc435124e19ac3268793113e037c0f8893681bf19ac36f89270f2610d406f889f03f619a4333864903e20b7440384c9036206ac57787f90b2619843fd80ad08a21f140c280a3020a1bb434880250eb6104c1b7838483e31b7c32580df8cd2193442b82e3199a19a4324882b108202b43e782e30dbe199c2ad81a9036206ac06f8a650146) (ReplayFast.packedGroup 6 0x3640c084430ece21dc42b804506b619e41718101027e21441a487c08303020401180d904c602cc0c080451181060613180d1019a0b64082818100ca07a4229828104360b360e0800c84c70b6407f882b11c1020601182d901b202020a4c149101507be26984230ca225d20a0c44309a6036401182d903da25d432884230166050407f414981b2008c0f782d901d207b43d38149167a0b2a074c1ed05b203544c288e901d200320f7c65d0cbe008c16c80d904c6156c0f782cd0ade149406a897b059e0d9c4b3455b908a0c4605687d284c7197c01180d90b521d9c40884d30cbe0b6413180450ab60c440814263951a134c40b82d90ade098a2d4c2d901010d2602285a7051223341a4435b86b616941d1426384c60da440644ef952e109c1b48830869323e400641ef86920b340f787c6828305041644101819a0402131cc7d04c50e561fa83a48727267408140238046204a1c8c1370845008e011880a871f2e2410342cd859a211a0fbc1f70f8d0e36200875d1411008e3ef8023022a058c4ae8886812f09cc12c86ea80470acc070838f0046227c40d88bb0dbe275c24d8a251022110c4dc8b5d13e6108a011c38f0046038432f82b3101e1d9c5128811123a217c200838d06f2025a1c7c02301b20e3c44f86df101e205c499839108aa20321c8c0d508660d9c56088bb102e24cc330881b101a205461788e7188d0e3e32f880f089e036406a8023102e23b41c6c65d0d910e2e33c8c4f17f622ec4dc85b310b2108a161c8fb0a81008e011881284b30284493422f86b616841ce41f190ae2f543e741ef85c207c20e9c7671036074c408408181aa040407f808111c1008e4058023045e1b543ef889f01b2203c0f780d504b107be40d81ef102109662be854908660d9c1ba8661120a206c4eb8489082e205440c838d071625e2117c0230bd907c60b184d308860c8c45d831f0a160ee443c886e83df19e4269844313ae126c2468bf517f622ec2ff88cb02d60c8c0dfc0770a15069e4e5831f02c61f62011c0231015053e05687c8810b20b444f8ac68047113c01182b301c21f7c42f84d3152e18e417a82f3045e02140a78b8910e5053e2be84d3040e1544351867f148e1c5459a408585ea09cc41a8a608047008c408403f89a22a1a011c9e901b2008c1ca80d9010a00fc0a780d504b2152406a80d903e20b4c0e4897b071e069c40a85250ade155a0d3c547148613bc1c9403f81b215240f88085007e053c16180d5034e0b12042c14f01b20b0c06a80fd02ea06040328085034f00340f781a705a502160328c5b010a0b4c0e482570fbe206c2be89050aae14940288a8504890216042825f00a208ea0a7c0d90a9207c416180d5029e00fc0df800d03420b4c12cc14d086106fe01f80d501b210cc1628391001a07bc169825904ce316c3ef881b0afa241440c85e90c81053e2a481f10586035407e815102ea060403281a90b5200340f782d305d60c7c19087df00f609d40df814f102916a601083a707a62744285439586ce25ea011c0d90a9207c4011839512f5008e06c854903e20b0c06a80fd02a205d40c0843306ce0194011800d03de0b4c175808504be15ac18f889f120a20642f485a1047a20540d4814f829e0d34472402388660e341b3856b0a9223d429985a90046188400781a9029f149462d88c70aa623942ff834b0bae1e443c687a10dba1a040a748f588660e3447a8022920b17e42a985590c9e07244d5823891eb071440a48d78f2e181243dc1990aad036606c881c88a706ec487821a861f0d4420a41d389a6074a0a0c14108a60c3a436c2e10f9d2176006803d01ea0a040e0883983d2086a06cc0d910251eee123872b03b9098e21086510caa1a9c660855681b3036440540f5807a20ac07d817500c9036613180d901ea21b436a87bb0872119c2368841108e212c42e84d30cf2275c24d848d17f629c45fa88bb124a17cc2ff88490b8a232c2d3816b14de18f23ddc86d04c603d421c87bb143e1f5615980e1113e21ec40b881b117624944eb8bfb166a0f0424685ff1209123e24788390faa058c170832311760c7c5038b2905e62242247c48f0846109c3288407123e1a9c3518bf502c60b8417a85ff0646142c1dc8c76891f20cc3e7816305c2281c45d831f05e6123a460ca2510f7205c4068b73102121b6131886d08da203a437c2f300ee2c4c48c88ca891f0ee43e78b13115e123c35185ff136521b613187bb0cbe11c2415c041030203ea3ddc461101d0f9e0ba87ba84c7098c1f384670166287c3f9ca9710210f9e13183e701b1126647a82c887cf119c022840d05b210e41f3834909a612643e343e787ce03ea131c0f501b2098c4f442cd815a1f52131c40d08e20dd406a82d9059a0b3c1f3826301f601045fe80648fdb13fc18f41d3958e125c3f640d981ea10e407080d903a620bc3f08825105220b4288889f158e2084230846d104627e440f47db80ea18520e9c1d310251f3618e831f04e60e7a0e9c0d901ea0acc0e9843917ae1f343f988750fb6058c24f898d0142249c65647cd8f9a2f8c3e147cd887220ac3e6846d11721184070890b09a62b0445d886d0a22275c492849b091a295c3ea486d89a61f6443d883c8f9b1f34288884a8fdb272c18b850683a7036407a8439056603840e987f30fda192c3f888bb0cf2))) (q (q (ReplayFast.packedGroup 6 0xbc432d8b6d0a9e1a920a9c153068110be2fc8b2486b706ec0f3821e853b09240398c888047008c409410d815a0e7a011c80b004604343fa889f05e22db414e88bb063e0c745c0808f02d609240cc80171131043632f810c86832654375863506810436011810d06b61fec410884b05c618e21adc76b021b203c086880a869315bc4c9414f889e161c263410d829e2db4086881105e2113c269860106b621fc42f86a902d60da412984c9069104360a7844f053a02cc5b682f10e2a04340fd80e108321924218867f0d0213343548253015e1ca43548a47085e1ce421b85f9064206fc13e442f892a1aa45238a37086e10ba394c2f1089e2db414e80a315b2031c394871303ae1c040b5832100ee14321adc2f109a60d6c42f86a91236154415e4715901e1c5440547298dda1b9c1238713018e016c02b8ad917de19fc52347158e2a11c40a782f108720de415080af102218041ad887f02d6245238ac4670832053c21c810d0cba1d84394880d16da0a740fd80e101461c52394c1b710291c560cc8715000a161c39481b88ec32db414e8467083210e45c080af014620340fd80e100f61c56178871500b6015c26b815b15b22ba459483210cfe09f439c8a468e2b031c38787130e22091c3ac81d703b20dbc37589231359043608688128db311042bf8369170d1b262698441177919264e98782821b043440546018886134c1788ae90ca6194433f8681057a21fc21086a90a16094c2a8838d92ca180c51b879f07b222ba086c023021a18041c687dd0c961fc431cc67905e2275c3f68ae8871b18e4330838d10ce06cc44f8b808c73314440386790cc220042c481b311f61a3c2e58b67056231cc2a046018cbe043206cc5f901b1132635486a70bfa307c589442f94da0c821c6c2f10c710e2e2268648870b073452d42cd8bb62a6215dc1d50afa156445981f786ce10ba086c10d101507be0ea876083a7104c5668540834f2bdc15e4181840e05260098036821b053c1788023029204343f287e717be134c0f7835b15d219fc3408a21071a1aa41298495148e28dc21b8b28821b05240a780e10ece060408681d283030bc442084d310fe2ffc48081a7070a07da086c14f02921d9c07081810cba239c08682cc832b094c15e410d85e228cc510864903a22144269887f070a1e4408641818ece0bc407083790db218040ca885282931f7c0a4814f05e206020a4c7df0292113c4074149829e1064178814901c206541c5881706e20aec05988ec85770aec15f81c90ca61a942f9856887171974364880e859b0bc441b8b63144206cc16680a3015e09cc18d8b6f09ae0e2a0a7c0230fe905260a4814f0fd21f442418824829f053c405448f893a2c4a0a7c14f08da11840a484390046123c26487dd0fce1f8c26982f102c62ba432982bd10fe0c8450383b904922c4a264c023029e11842368149091e1fd421c81631022043626982f1128a2ba4328867f0d02108408686a8891f10e43e287c30f9e1f2c17884d312c60e1443f8bff120207de48d86a90cfe1a043ea82bc829f053c41287e9029213220a7c14903ee053c410443782b631b21c5c2f1128a2ba433f8681086d07de0a4838b05e207da1c5c02314261fea0a4c8131016052423080230e2a0e2c3ee87e70fe2134c575438b822a1184206838b0f8210e417884d315d2194433f8681091e2db443f84210d520e143eac1d1069205ac08647c185e2118431c8856871710e407087fd100e134c628838a8e2b197c0a44365803e0d9231cc2e316c5052640987df0292202a229c5070fb614120a4c0230c6e10e401180e102921fdc4108a330c720de4233882310be0db43aa87570f32114a31cc439144207440e48a3310521e0c4108115103e164c31c882d0cf2125c35c89cb0d4a2b642d985f3146a15a42868367188e185231cc8211306207a0a4c439004605242a4863906f2119c38a87fb1082134c57483850cfe1a04510887f086e07443c8c16b06911c5623384390db11b7e64a836c8db30de42a4835b102118e640780230fea1b640c0c89f16c5052621c802301c205241bc8467030218040d388468c03069c1ad41818302214a0a4c8b900461fd4238841901c2052440b45d7869628242d4c3c10a89156e03a839e891f07542be8c2718ce315c52241bf80e606fa229c4d31202246c354867f0d020af43b981d11506180a1adc85f12020db433f868110c61d5424a877286932ba4354867f130d0b362c48321040608240ad816b03a21bac37a8263802200da0f8c65b0d3a15520f7c4d30fba1f941788ae90ca60af442f85510d51069e269890117fe246c32888a50c72108a0c0c0e10302119c3fe87e7032b15f4178814883031fe43f182f1117205260ea88a518ce2214154891b0c02135c063870f0e262bcc3808273002505060dd82cc827f0a8c152870681d31bcc01b40238046207206cc5550c9e29c2040cc850845008e409880b0046036404080e9027e0504408413f85b2098c059813f0886204209fc1ef102104062f987a68103052401180d90102040409f844310da07c209fc13f09a6060402287d4830304fc2698bd7034e0bcc17a82d903f6060405980d1091e108c1bc865115ce04140a881950646142c1dc80670c4e26420c0c2d917ae26240d3413f90ae14443e74101829202041bb802305b2) (ReplayFast.packedGroup 6 0x18e43da46ef902a334c37787af101e18dc332851510360bd417888ef0f8e061439b84cd0fe615ac2b78589102e2ea43ef47f391de1f1c33c86650d1e174c35189d709221e143e787df10220b64478478588260b0a377c81519a618dc40782f305ea0bac33287af101a206c2c38451068a19e44eb80a312fa1a3c25085cb11961bbc16180670d5620443ef836701aa0b643f984988ddf10041a280af159a196c15685408dcf1dcc53d8434858706cc16146a7857a0afc0ed81d913411a6e25085d4888b134c222448787722fc428540dd81ba121a06dc92513ae0f0423b80da8c0316cc2fec52b0aa5175e00e86008aef2d5c04f8c2c8acf0d9420b4483880e108a21bc5a711a50086010800c82030bcc17a848302020c8a062c6e7018910161b4843d0d42154a1cfc5e918f105960158436821b15ec2b78836820303e410440e98152199431085150736188428a85770c7213ec056865d01d2016402d8271162e17f40b788150d4a18b438e8a690d3503a631c86210aee1ebc080851509f603a4150878302ca21dc32e8b6d0392205c40a839f04f2043409c80c30d4e1aa4408864f0be618942b38b4d0a790e7e31c86210aee1ebc08084fb015a0a843c18165102e21dc5b681c90642069c2ad80f90c6217cc3d385690ace0d9c1cf880c82cb17e421786a9083e1334408846502c9040608087f4821b017445787010e5e1e14389810d080a077c0018199033a031c2eb89368d371a0454f439f88a20e1a0f6c55b0c6503a605686210aee03a428a41a7825a29dc32982be826b17f40e881a6826704d4099891b057d04362fc883482031ebc43b86210a2a15dc086839b03da09e4138839f102e254c408810109b613644ca82af14ea2a321cfc85f15190e6e2c08a8c83db18842bb83210c721ebc43b887309f60e6c40b89531022040426d84d903da01642fe816f0c6218b4352871d077618d20f6c69b073d04060f681010d511a6e098869b0ddd0e7e0f682d90d4a17cc43c410d8c4215dc439831d04f209c43d7887705b2043440b8a530c7213ec18f8151101a1fb41cf8451025a24744088465101121e64aa87a6873717e411c86310c5a1aa433f8681077601d4098839a821b18842bb810c90ef21cc31085770a2a1f7c074c58f01d22a32439c62111d614523f6c31f063a01cc3f6485f8bf2149411c842f0d5219fc34082af0a7e292c2e78abe853b0abc14e415385c2054a15dc6750575131e0578c54889b113426347058b0e238a0f7c67503dd10ee21d885e8c93167c382409785c2025a0b2c66d02c9162e00e86488717162c1c546d98ce61b6206cc66d01b110be336842e883719bc20d44ef8ce613ba437c44d18d515ce3398b1083df15cc0f7485f8cde217a382c4670e0921b600e89ae887b19cc21e48638ce6265a3c1c01d0f05209600e8a208fe7119444a44c989f613223eac53319350d961e6836484bb097463f40e984ea0c8431c84fb03662d244d88923015e028c4128a770c9e1a042a08a75068a03a23c9c041043515de17887f5015a0bac28a87930f5e0b642bb85750d3f263c40b45778f5e1f1c31c8185097a0bd417987d5062a0b64175898f12ee205c40885f9087e18c434f857707a629c440684cd08de146a3eac7af05b20bac4c78977102e204421f869f0fa91e4e05685150c721ebc3e384bd030a1f7c2c7827505d6197440a89b1169207243c9803100e2203431885f90d42205c1698b3701661fca3c9c275169207240d982f505e60bac4ca8a7508ea1e4c16948598b1e081a429c62d0c620eec1f1415f84f2057c191484795e60afa28ac5151035043631c84fb0bf21aa418e831f026209e4138810c906b08e4354842f0ca61a0415f841f09b91a7e2fc82eb0c9e1a7c2aa89f101011f562ba85f908020bd4179863909f602bc05180ad0faa09e453087a10dca14b432d47d58dde0c8a3e7c43f0d4216cc4b9891c8f8b19e4352863909f61f1418e824d12591f1633c89cb0d4a0c7418f84db0f89145640c82e30faa02a417885150fea0bd417982eb05c61f3c3d789bb102d1f3e4eb84910cf22ac45a187ce905302cc4ed47d58cf21a943ea868e8a2b145440d482581f205bc0e586e50e3d208627d81088a2b206428a82e30cf2275c5588491063a0c7c53b8b428a2b14543ef47cf8cf218e427d85f90aea0c8c3e786ef8ab618c228ac0a904ea0bd417982f105c619e431c84fb0b1e24942e485d106461f3c4eb80f90922156c31885f90dde1f6a084c1090d4d07de250851482cb10bc0fb82be82af055c0b24153863a0c7c13c827102a51fb6098839e8fd3055c55247db95462a823eac62506391f36019820682132b0418f81310f99035e06b810901391f4633c86a48f9f0b9445e443d880210f45c1457786d217e42bb8b470c6218b42a983bb07be14ac46547c580e60934448416582ca265231cc699062618e23e0c01f06c51e462f286468edb172c34645158ba61a321e8c51507a2240c13081a28ed727b420a4767915e271c3b689388ec309442aa47398dee1db2394cb8901d91c563d0840b0cb518e601188ac8c6b19fc3b9460180462a6a2d4c68109a21a9a2a7c3bd0b51132622c8a190f690a7600b8783011e0a7221bc03116dd008e011881c853b0c7418f829d1441025e04b8322883719e417884370f06106c4e544378542)) (q (ReplayFast.packedGroup 6 0xa644f0425784ae07d24c8c4970d25263e24f8692931b135c53b850693172f2404f89170d221a4c15880a70cfa234e0d78c388b830da42bd85f90ae602cc65f842e8a9315242e0481791a6205a110c221102d24f649e88169313302c40b49879826205a1adc35b102d260e5f088169193232440b486b90d6205a324c649102d1e9e3d388169223244440b497b981e205a4bccbe5102d25de4d1881687330e6440b426984d2205a4baca63102d25ce57a8816909f213c40b48b98a9222e246dc8db102d258e50a881691db23b440b41f383e6205a0f5c1eb102d15762ae881683cf079c40b437186e2205a307c60f102d186630c88168c27184c40b46098c12205a2cec59d102d16662cc88168b3f167c40b45ab8a9216aa2cbc597102d166e2cd881690871524421461b8a92186a0fcc54903f115a62b488168ac3158440b45658aca205a2afc55f102d1836306881686ef15241bb461f8a92187a1bac54906e916562ca88168b5b15242d6495b8536168c323495386720cdc14682de92730f7c318412d825a0c7a1e4c3c907f924de101806f040914be019852e8e53059c3944933918e006c29e492d811e108a080c0a90201249e146833c81f303e419149239316108a48fc2d7066609ac44780d101f62674164491d87c209dc31949198082118a48ac4970b9a256a485c6eb1216232a404c3db17661b24269849d0a16281c0aa8b3f101218c2487c63b16822494349849b0ee62a72078c88d01e2237a112c04505b60892485c74f14d5241e3a78980920b09543184715803a1c52119c6c7052a08ca31dc67d091a1a3209ac2f7026908ce19c82330c2218fc32186bb099a0f4c31d8a0f0a15240e24485c5142d23fe19e8337060623723c9c2d903ca1e4c23148fd85b203344158462888311041ee850481f30c741018209025e094407c48f58e9e2d5a478c67918061d3c5aa48e382ce00b428680770411234e2cd86090c7d230645881d5186d1b662c9866903aa0da436c87d3139a156426a86570a5a14ac62b82c104aa0304460449181461242110c0450b3e088223cc4790cb5138e00e842d09c613b401148cd84de09dc38040cf819e10ca460cc47119626541ea824700560e1a45dc2c1057a04dc063421984320e72452c721056102063378080912b00c4443c277040d097e35a825f0b8521fe2668b728f9b15fc3e6487984ee09bc465476d8cf61db2312c3f50c89036e33c866513961a9418e89250c4a036a43bc4d3084d180609780f88bfb1a3c34883c10c0217522fac5f50bf921ce2c08c4a90c3173441a485f8c4a253241acc350d1d1b7e21f8401152e108406086de9043108c21080c31445202635186a904962c4a3f9c5a30f2111362c380a3015e074c22647db82721e0a1cac5a107291f4e33483690af6155a3e7c1b304111f2e0978cc48f8b30ec30240e7863e039c3c145e38bc6191a3e1c99f16511f064c0867d16cd1d3e0db874e8f5313c45c241d3892a122c0e9475f8b9a28fa3a2cb2d0a7d161632785848e6f092418e472185421fd22bbc6eb0aee224234dc97d0c9e149429586910d361a3a38dc5750aa91bbe35f89ce8c730f8428646378c62142c2f9875e8b831704130861a8a2b1f6425d8860892325f444b44378cd22c6a114c5d30d25067e114819e880b128464343cd804a2a52166c3cd0f8104061cf881b0e8a0b3439082cd086e19e43d781090c72275c24884a1124a040431b86650cf203a429988110baa11943774101901a164c3328401014603a408485330c7213ec2ea85b50cb61014151810104e6241c530410181460bcc17a82f10646040407c81b115021f6a166c2cd0fbd10de31c86650f5e145421b871a8e4319e433288210c711c6e33289d70912272c18f84cd02a21cda21bc7450f5e18e4084866508de19e4074853313ae122424884a1124a10dc31b88110baa1bbe06a85b313a21a8a21bc66505ea0bc416685150f5e18e421b84010cca0bd417887af01d2042429986390baa1f3c2da86a30cb6133439b8151064609cc62e8a60886f19943e187cf030a1a8c2668736859b206c21b86790e8a07ec074863909f60b3221bc6650a2a04243d782eb05e21fd416c88ab008223ca1cfc65d02110b36332872082130424407416f89222ae2084c0e90c7204240b788650d9602b41cf87d282df1ea408486ef0c7209f416680ad02de1f141f88809086e1f0a0b7c6cb01d2161c2288345014605bc38d85c50d2e122420a82af14011c6e157870482df13ec0b742cd8d960c4c056871b059a1f14404895c8f8b1b2c1cf87ca859b162436582cd0fe51c6e0d9858908a20d1438285c514022ed420a42cd87e211bc365831d063e09ac0a888fd0a4212b426686a90be60b34321427d81d220620b7c31d063e228403981af036e271438d873502de016c13e47a9821203a431c87bd0d962f6c1cf87a88f0b169c32241098dde18e427d87c50f0a042443347858f8a1bbc31c84fb0f0a20d440d47858f0a206a41ac66501d219e417187218d4a0c7418f824d00e629dc13e872102dd1e162c482e30f0a275a3e2c8ef0e8a219a084c2e30cf2199407481090f891bbe40780e90dde18e440a88190d9623bc1cf87c690131b2c47f47f3836623ec161853f068a171463c87ca8ddf18e43778489103619e466986908c73199434c83130046) (ReplayFast.packedGroup 6 0x158c2b582f705f21ca402e879d0e5e288c203865505e2077c0cc87ef0d922cfc1e0827b14611fbe2b586030b6614fc3f787eb0b3a21923f7c5990b2a1fba36ec06b09a6110c33586dd017a0ad42118427058219442a88ae68dbb01ac26984430cd61b742a6c1d50afa10740f882b58cb20ad421141f183e20b0220ec4d30caa153421041f1883a07c22a6c64f0a9a2b9a43ec7df0f5e202c40c87c705361b345cd408180d6134c22180808dbb01ac17882eb09a6110c36e8081810215d415c80d88dbb1f7c3d7880b10320a6c36689af11d61f1a222c04508da0412035c44509a6110c335887d12021aa448d80c301821944340867f0be60af421081c904a60d9c2a88563071a15ac282806b0df601744108b130de21cbc1de838902ca00d400081de80d7134c335844312021a04354867f10fa030c48d82bd04a619442108551071a141428581c90be60d9c2b1856b12a229bc5348b8902c20e241de8a370dd21b7431987790f1a12a41a285d880d301a4035850a94ef01d42824a6f80ae134c22189010d5229a432886810cfe10841c6836d0a0a1d543ab87730f320f04319860294db0f6c5de8b3f077a0e221c7c4d3071e29a626981be94cb0bc40964a6384e62bb234fc2d50d3d28fe16a829b147e1b4419a4a3f8da228fa517c8350b960ac44508b150f81278e1f68362934f179443541ad8dca2b340d682a713c506d60da89a6910f00b444349218542318c51782c08f4f0fc40c2846f0a451d2e1758a3286870b9c347864f0cf619f429e86930f4e02841de83430e951f162e985cb0b9a0b9c24980a1120d16d62da85b314ad188e1b48525068a10f44ed88630aa615c435583830272094c49086230f890e9e2d383f1074d235e2ce8bbf04d120ae3b988d681af033441580d700c92986051897d0d22277c34989170cf60efc48382b094bb2c045ae86eb04da0bb418e4a5b839215824f3c6b507ee279a52bc57b1615294e3058acf09d628620c4c18900c9291627289aa947f27bc0c98812946b0dcc2af4969852225a2512c3d3164128860ea857d017a22ca50dc665139528665288642942b05fc0c9806481cf0bc40734a1387e20e92507c3f70a4127f613f82089327169c4c949f9851219124f9c01d0e9e14dc15280950cb517561e085d4895b12b425c83b48bab16cc2ea47598eb21e024f8c49b13db28ec1a7403995e200e244cc6c504d6294418e84eb15b912d625a84ab076900a61b483db1666109421380290812135444c49e98b1a1f8a356c6cf0d2d160e16085830f5d05ee0bd86ac856f195c15b855693c3119421649ad86e22e9a4c9c3f10c8d0f0e20680a9073d0e8e1d283a307860ed2370c46f0322148a36fc6710dc11a9e33b86de8ceb19d435342cf8cda0b3a410c677104125ae1898ac8834f0c4c647412f825e069a49fc6730aed14be2bf852e826b19c409a41338ce204ca44ac2db12d505ee16b817a90ef19cc5c145918b222252337c66f10ed23fe23389ac91e306344c9481385aa23fa369c68519a50ca62d1832880471b3401144fb89f61b4a36ac4fb0da911c627d847088e713ec23944c589f61312261c4fb09851b5e27d86d687f713ec1fd43ff89f60ffa1fcc4fb07f113de27d84f689eb13ec27a45218a42204a28dc51b1025147e28f88128a3b147440945198a32204a291c5231025063e0c788128327064c409417982f2204a0bec17d102505fe0bf8812895f12bc40944ad895a204a255c4ab102506460c8881288bb1174409446588ca204a237c46f10250fde1fb88128a27144c40943f387e6204a1f8c3f11025143e287881289d313a440944eb89d6204a272c4e51025139e273881287db0fb440944b5896a204a25dc4bb102512e625c88128d8b1b1440944b7896e204a0c2c185102506260c48812897b12f440946d18da2204a235c46b10251b2e36588128d831b04409418b8316204a367c6cf102511a623488128d7f182449f40238d7e1b2c011489d86e2159237fc68b056106e615880170371175e00e86a28aef111c5c141699742126c5b240c9987a0bea011c0231036197c2eb4023803a008c3d7881308b2202c0b4801d05c6027c191889d049602a405389e1103a19e44eb82f105ea313c478848d093615dc2ea81bf00de16d426980ed0dfa0324151870f0dfe196a4f0c813101620740b482e3064622744eb82f51916313a483c9070ba91b8635286a305ee1b824a5c8e512960df450d49d383662d3a2c2c5cd0b0a1a324e8c2e301462e044be84051682320a4e7cc2d015e31c24b5c88d03d225ac46f4869800e0144434412d854200745c0812d057d26ee25084909373169c5f4498b8b02173405482e310c21a3c0db81af0c9e14f404f898b077a1d2a4dac2550c0926be16d818306751e9e17384a30d2505ee3d3817b051526b61b880ce9357183435949a984e20bb419049a38b3a158a22fc45f11d9267e30485c292131674366829b0bb6182431f48fd88ea0ed23d3c6ad176e0cd2356c2d7066e0cf414f89ee8b83122460d446381661e0a1f3c2db06560b4446e42cf8bf215d41b48b3b0b810a765df82d9059e0b2c06a86ad0f4d088616c8bbf0441017e16c88fd17f2118c1f3805f121104b6096829c933b08740f58064932f028c0578acc929b0754150801d058228cc09b894d18c6092c0378c749327))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c0818041041e0f564f78332858f0cac0f4888d05b2034416388dd06650cae16c83e7043601044f783d481e303c416c832b066627bc020821b058e03ea195c299065623ca1f2c48109e90f7647787c687ab2254199439f8cba21c21cdc6910b0e126c34785cb145e27cc5b3417d831e05f403242b5969e06dc0d782b4871f06ec006438d889e125c530437f831e0fcc29042b58f8a0d0a13fc2491121079e0f3889c840328e403241f18cbe0e7a0b0c46907e2148a08cc68f077e0d4a040c3f10c79006e0b08511056a006c1ee806b83061f1a00dc66b0886134c150801b056a0384040840d02c22fec288806b05e20be417b8453093612341bf889f0886134c03582f105f20bdc33582a1056a03840b0851108a6006c040840d17f6126c246837f0d160bac34c838d073618841ea87df0cd6110c269838f02c20ad40708081081a2fec288806b05e20be417b811915221bec0f887090e6a164c058827f0022082208cc1190cd6110c269816117f617cc0358b8914d22404100856b0ac50f5634c806b05d6006c15a838d01021f7c0d98b9087371a6427d833904d6206403d8a30871f1024060842286ff0dfc158438d85b60e3427d833686ff249400b85b313661c3405880951259058600d881a81030ad4150866b0886006c03582f705f20bc42698161105a212c0568a970fb20ae40c1808102ca110c200839b09a610dc1758699092a122c1bf88cb07aa21c41c687f10b260e3a1eac6210b2213ec3f882db066d0e6e33f8adf15cd0dfe1bf836d15ce18d43aa4081856a006c03582f102c220b442580ad0fb2060c1758081023221c43f8838d85b60f521bfc69d0cb610741cd416186fe0584407437f8a220e3215ac2b50f5d07c617b82f905e2134c0f88615139a0ee41bf42b58cd6110c26983e517f617cc03580bd056a21b4213836903920d9c2b443e58cd6110c00d84d30f7e02f44368423084e0724328836715ce17cc2a88568873716e457c836c856b134c05e8729084e07c626982b505ee0be4511841d0a9615440f8437b888610dc504837b0a090e361cd838d092e203a1eec06b05e2202a1eac29b06650e6e00d84d30cd62fec40d438d80d60bdc17c82f109a6110c3358a170a0e0f6428285b30c2a0f5405e848311950a1e143888c86ff134c37d88af167e232c3b4875b0bfe0f941b6850b0cde02f430a41618cf201ac17b82f909a6110c3358401092e0ad421d8931088610dc1ec8a22823301ac26984430cd6153200dc01b0fbe01ac178880b0886134c03582eb05e21b2400d811902c20b6c1bf416587b2100420a875d104105863d887ab071a1ef208cc4430cd6046436486dd00d60bdc17c82f105d6134c34c862102ca29a41ec83e10912142c31981610b8a0f74203839b0f5d101e00d87de87bb1b5c34b439b99261f1a08cc01b0d921b7403582f105d615ac08c81a90fbe1ebc40583dd073620621eec2db0d9a0a6c45b894913390e36366829b067205442e0850686ff1f7c40588190d9a1ffa08cc01b0d921b7403582f705f20bc426984430cd6046457386510d0219fc210837f07b20e341b687550ee60ee41e0849d0c5e21f21c6c443140e163443e437f94462c4c1bf844082331b74335806b05e20be417b86c9003604641cd844309a6180c3cf88af071a142c0b0887c871b1e7c45787990eae0e341ee8b2e87b329dc283411980d60bc400d866b0886134c2fb82b50d9221f408c82b080371b2436e868500d60bdc17c82f109a6110c335801b0b1e164c1ec8a910df6017451188210ede1da43ce8b1b139a1944573860307521fbc1f285050236142a1ecc01b0b2619ac22186dd00d60bc4269840715ce1944340867f08420db43aa83d90ee5101e335844309a62e24534801b0b2616242b5806b056a1b742f9869d0ac608042548407091d12a6210865b06da066c2dc87650ea9123e269844300d60bc424783d987b212a4282448f89a6110c03582f1091e01d428384a9891212a22b1c1c905722c342b144a98cba16243718c1b104d123e204840109a6110c5c48a690b261b74342806b091e1ddc3ab836d0cde0ae46168200803719ac22186c90dba1a1403582f705f20bc4269801b02ca0e3c13b83e1057218c42828633152e108c2d983c1080e1ba43bc848e82cb134c0b28a231042273458385f7167e2594220c3b90a0a127430a416589a6202430a8b288037006c0b241818b66180a00dc44309a619ac36486dd0d0a01ac17b8181071e2e2415c81cd152e108c213865108122b9c25487550f2e0db43018a07088230041d4877b00361bb2254c1b1048d123e282850b02c212a20c0c4d3056a0bdc17c82f115221bec39a81811236108c21080c1057209fc0098207048e0e040cd85050a16196c247861492371bac2048c2c83030be417b86fb0e6a1bc41788a230cde0ae413f818082cb01ac17b82f905e2240437d873514fe01ac17b82f90886134c33589010dba0ae4211842708120594511490189a6110c5348a2882cb01ac17b82f905e2110c0b2820914d223ae37d8aa68fdf185425485068d931b7403582f705f20bc426984430cd602f415a8423084e1ca416086510812101c1b38a230df6072457387350be6158c2b586c900662dbc536801713f91b2626980bd0cd6110c213836700d60ad416081c90dba108c3288ae70be6) (q (ReplayFast.packedGroup 6 0x1c4380871303fd08ce3358341062e004c52e84270dc901c65318071006207f43ac836a83fb32dc2854119884214b432b857d110a075445981370cd6039407081190352080c1cf88cd0e2607f40ffc08f117507f609b80c10775046611981fd0dc61084296857d110a075445981370cd6156407280e1103207fc06083bb0232080a1ddc24b04ee1bac00b86e483ff15f40fd83bb04d6092c13b88af0eb60dac1bc83db0b5a18ac2e282451746151a08cc4210a56193c2be888503aa22cc09b866b0ab207bc07280e1023203041dd824b04ee07fc457847f0eb61e541b583db0c56101c2ec447f8c72244c212887887772c24318836b07c21d6c37b8148823306c4210852b0a5a195432786570afa22140ea88b3026e19ac2ac81ef01ca038461682470e321c3c08c88bb0c720b9c20f89a5020e123423f42c1804a0b02119c6e30cba08ca1cfc203126e092c4754233903607f44058a2b0dc617942be888505d603943358183046625ac40e801b17f61334407881108c20aea0fec6e3084214ac296864f0cae07542be888503de19ac07280e10562109c00b8c2d048e2d9c33584270e1e22ec00d82b105d604643ea899b073e197441682330cc21f64056884a823319ac08c824b03f9046658482070c5a18c403883bb029217643b886f281cb1ebc51087af0e5e1b8c29981d50afa19ac62f88b308421564442864f0a5a039422d836b0eaa029c12340e58afa075438480e50e520daa072c1d50afa14bc072803300ee0e2400b86ed0ea602a415781188e5f1b8c33087af196a197437147298eaa005c12347098f9a004c57d40e581ca038c00b8ac504962682371c1ef10291b8637081d50afa297c0478421002e14b434d87068dc307542be8a5f011e108400b8b410c9e14b438389bb0d211b762138afc87a317c4366829507a2306a36bc6f3006e265463289b08d3b1b1427389aa83ef0d2c4ee81f685e719e45fa82f301b5135e171868e887709ac3c8424d8c660934315438792fa1a4434989df0cf60efc00c843a8693199c1a4438387e21a72112c5a50386089209ec387171e0e0a099c4d705f22b64099812f02791b2614a8646897312bc25c43c787e21b82030c645078e0fec65080610106145647c81f889730ed425c85148d57199c63d46a98b1a27621c8c4d507211a760be85208cdf12344de863a8c73126c557445787b61dcc465875506de1aac1c3806f002a01b431c88f700e9112661e83d9132900a61b484570ce6112405e81d903b600a231cc5cd13b118d630589e70bba294a317c3d9187a1d9a2e0c6cf124d0d4e16a88a7103901d651d8352805f00bc1c3807501d915de22e842c8aa7152c3b9440988121432212c4d1161d102623b850a82d7056c0b58994850f199c1b4855304a60a1c3dd872f0812017421281390aed16e62458414807700ec3f845af93821052234c2550ec106263058469159d05e60bc81888b270fc44f14579973a00d2044c08907f5158e1ef86328aaf0abc29fc09f0e8a14fc24d8acc84b715d42fc866b0472194c21782bf10b61aa2107c66b041d05fe0bf825b0669051e0a384f48aa319e449285cb0ba60ac44eb89f30a6e11e44c0454d8b9a16045ac454b8b762b7a0cac2ed0329137e56c84a985de0afa0cfc2a110da209409b89950dd61ccc123874f033d12760b586388293052442c434186360c64096415f85c2054c0af87d705de0d02084c0a902110596281850102ca023c063446388c603ea247c62b049a09ea241c76d0d1a174c4d944698d6a053427a4441899a24fa21dca3b06a110de33d867d1301005e00880170409109e1548c608823104432d42c184d6081a0fec70f04ee07f44ca88bb01860b02210c66b0afa230a20ec5931511101e1df83bb07110fce234845d0b5e28d212cc2e7023a0b9c2498259168226021f3cab716a50f7629285551632094418e43d5865618121c7c6c512c50cae12a824d06390b461b582878aa6155c12981dc8503027c3dd82a316f9084e15888a114aa0a8c152801917610836431820d14ad079e2cf81e6807f1344340803f187a0f644c68614841f15e4526420b813202f420541458da2285419d40d78b4e035a081c291137102fe26a80bf152d03d63b984de81af01142378a12813b0b64408810308ce02741ba8bbf12a9027640880d7028a0b644c281e90139035e40880d505b223a4006881101aa083c06b82d9042603d410581630f8d084e40882d903d22552105c0d71022082c0a24103828a040c408815101ae082e1058aa88207051440880d505b2040c022804112aa07a45df821300c9083e0a2881101aa0b64232895503d22efc10788e100ca0a1c109c14d06ea250a107c041031e040a0a2c971102104465ad850681af0334405409d85b2035406b809d18120514242811084170b6406a88e9019a2574105885c841b094c3dd420b85b225540f480d683830f7440a41a1850220e2078c2d9052203bc00681e503760872077c03d17ed033607880cd04260b6410580ef041d033610681a101e2070406641a181e20b640d08bbb11f10b2618182d0819b003406682c8841b03c410682d917820e3c0e080f085930b6446f888d01f5082e07882d9041601044f782c8850f0114237810281e303c4409828711290b1e3338ad0841f01041ea40f181e20cac0f4888d05b2) (ReplayFast.packedGroup 6 0x14dc23c84a68a5f0a6c368852e8123122c04845af87620ecc26141c7838e16fa044c0890c7904a609487c6824b04943e345ad87ea23120c1c0e1030628aa12ec25d0b8512ce25987c680a7014c3e344b989721f1a2bfc67915cd12c60e0883c895b12c43e340e785c6039a143c52d10f5097e11685c2841b210405e87fa805f0da44318587041a0a1c05b802e838319740e0865f04be20744078109101507060e084ac8aa7176c4cf825d12f1150623284e91281070632e81c10d9612f461f452f8322224a256c4ad183514a61a288a084bf097c36585e9095a1a5a12fc6cb0c161acc2ed860b0d9613ac50c84eb0bb61b2c1fb825f00c9138e2068101103a1b1405687c709c6206a25cc115097114562cf8976871f0fc41c74509948a2072271c4bd0f4d0e8e23380450b4e0e641b884e3074504be00e8119025e2ca20c2c1850f8d0416020810488d311a409d824289cf00f400644b783560734556886c89531e6437586071479078e1af8648837b06f40f14487815e160422780a3040a06bc3a786ed090e24a421d82af16021baa243c5c70b9e291c2d7447f896e1f1a07fc17d020a03fc020893a889302943e342c38b120b0a0c5c18b0f8d110e2b785810c1a206221dc11b0c5a09241258824884b0bac5f9442193e6084a20fc3db08aa0e2202ec6790cca0bcc4eb82f5168a017423b879d0c061a8a112c28d0449106e149833283cf079c47f800c88170cbc07f44098cf6172435c43fd814625f42028b41139e26021f1cad916dd0f7645889350c290f561388b2713510f1e1488992878b06ac15182b087771b441e343a585f2090a1cfc01710be231a1c0c2d714ce2234180828306690df6133817c86d72d2c661868c8693221c4d0419b83362b3436d42fb803a11644c683490b521344212825508920f6402e824705f61e740cf81d90c050d264c087a1003a11644c68773089202a43cd418392d6060c3d740c98b521344064431187da178a160c09f11ea0aee6018c33086d0ad606184a8850317ac1da4273813a1ff2119c40b1301088e2bf8b0a841f1454111420b8dca05643754189876606220abc56f0a4a14f4349868f077a10da049c01d0ade0b8c5e485251702231c47282b10ba6006415180930f42124415a82470f321c1c10983d508b6295c1ee83490aaa055c1be8281063e03b43e58ab71181081653585450a82173c0e985290b5d07fe2288c6883fb1c941a141ef933221520d8c2670c3503d63f6813b01e90526290851d078a0ff208dc25304aa209208cc13b0fb50256227845508b202540db856f0a4a0abc5e481190d2614f431d89f082330074227845508b202541578bc9036e06bc15084430b9a174c38385510f82109c3ab89f303b60dac33e882b06910256150801d0ade149447288c7042600641df8689069e196c3a98095022f1c34058410783aa0462039c3e10c6201cc284409189a21a043328a79131a11242838717022e024408340e58bf2005a06cc67f0ec501c605e81fd0a1a10243bf877d0936125c105855280db18540368073040d005e0728071002e119433584210576193c26684e70d462072060c4e71039005e00b81ef023615f40ea80d9040e03040d840d9823601c407280e103aa15f433580d90ab20814318838102921ce442940d983de005c08d827501b229f441640d981ca01c40c8801703de046c0d8826b04660bac0ea857d06721b3c5618875041e297c20f80d88363215c32e8850802f046c03880e501c207542be866b046610842ac88b30cae04dc0d88273119a1c4c00b836903fd005e11981d50afa19ac4598137040a156407280e100e209cc13786fb0de2005c01b4273840a18b431885d107020f8c39c8148840b09dc64c41b1902215f40ea811b040e03061378233116604dc13b86eb040a0304616411b84e60ddc08d885500e2039407081d50cd628cc21082eb0a5a06c4171882303221b4445441b185420ac40d886dc845f0fc42d0864682370b0440c822f01ca01c4335857d03aa2c7c08d881f03222064188834195ae28ca08dc57d03aa08cc17786ab02350c4636886c5103e106c41f422f80e203940ea846f07e208bc4368a33084207bc09b82eb0c9e046c41386d10621046e07280e105c60bb434886e10236025a188c07101ca209c46788a885832064210852506820b041888844868301c40ea857d0cd61b443628a5f08421564327841f0d4620bc1a0884c858319ac2be81d5163e01c407285e5062220c423783f10b420e941608646862319ac2be8a3305d610840ea8b1f00e20394056834106220644454434185c61a6a188c0f30f921e9c40f427386ee01c407281d50afa19ac139885710e22c7c41e846f07e207bc433822f0b42212c1d28341004a20b4103831108750d06368843f08022c7c41e846f07e20f1c2d084890ed50c4603886c504660bc443a427384e619740f7886484e717a40f7865d00e2197c42286cb0d2e12f418841198366005c4a6407180e210e4335857d03aa15641b388b3016610cc038844303de113c08c42338afa221208cc6af10a101c60ea857d0cd622cc2108559110a04dc296811905da01c436c80c1083e08cc13a827306321bec24342338026081c3728b890dd501c62be888502321084296865703aa22cc335855901ca038417682f1026e07542be866b0466))) (q (q (ReplayFast.packedGroup 6 0xc1e309881c860b13c440e42f586122072179c30710390b86185881c85930c3440e42b789da207215ac4f310390aae30c881c853b0c1440e42978c222072147c60b103909f6306881c84c71ac440e42538d8e2072111c6c3103905ce1ee8172826719c409942098cca15420dcc2a103710806339862283ef149449941f185ca263a0f2c6710b05076e25081f683af19a42da41cb8ce6295a0ddc6670e35067e3398222833b163420f419b8cee0ad207fc2d901fd062623783828073100c2dc4015802a00e20bcc64d056d05961d883d082b711bc1bf413b85221fca088c2d7059104262ed899e8203116c40640fb8212203a03fc07f0791031e080880e817f017c5c040ab813a261c20c8372812705e43e3407b89ca2072017c02f01522e4a017c815005e2e5c40d405f99a62e6466982e10f8e01ec02f8883139101ee0708cd30376334c17087c700be01ec32f800280f7220c3608093076a1ea4272820080bf178432f880f0006070425e827d0d2e016e360881c806f02ac05088968007017c01b880f0006016c3fa844f003a141c0ad80a30a0a0f6405482a1015e01ec41282ed02d61bac3a687110e9e22ec1bd8a09076e0d4203dc2af0332131c0b582ed0e6d016e073803700b61fd202fc03701ce000c3fa8b81101e028c05782a1003a113c054805b0a0e0f6428284df062e20943c1805f098e1c3c0b580c703b60dec353405f83ae0764375871102c9016e407807b0912104c3778a8d090e206201bc80f01ce01ec00180ad0f8e113c05487af00b6017c08884890a0e0f6428280a302a20f4c05780fb0fbe00dc40c80bf110500de05483db0b1e09d41018209006e1bcc378824703961bea07dc2d9013a2a5c059891901f50446407844f00f602a43d7805b0dde2a3440c8581089a04ec3ef82d9013a2a5c059880d008a02bc05181d3022104ee054827504061f3c5c480af006e1b5c37886fb0396131a02fc0e700be067205fc023141a062414b8cca80bf203c054807b0f5e02b402f87c680b7203c054807b0f5e0acc00e844f00b6056c28383b90a16122424586ef10322ca409d8a8d033a06bc0d981b7013a100458d80bf0722091c3dd819b06421d54313871b06d9067654681b30fbd04ee0ad880f003a113c03d850709121bbc40c8b290916015c05487af151a160453a87550de604ec04e87df04ea098c3e7413b82b6113c594850b08022c6c1c8836d064218a42b640e78302206a001c1811036133440780ad0f8e01ec001828f1031000e5468003033a203c227807b01521ebc07385010276196420a834d05561e8465683228277203c03d800301521ebc0ce80e707ae14042c0844f003a028c24e84cd015e04ec0cf827106420bac12a82510d6e2fac5a4829d0fbd04ee40780a900061ebc26a813b013a25143ef419f803a242c1d581e481cf1604227801d0146127405687c7099a14340a8815b033e308c31985f30b66173c35e82eb10d20c7407388cb080611f42dc82ab1405039e12985fb16921f7c16c80e7177e2f0a0f2c9951196091c201847d0f1d067e138831b0dd602bc5bb419d901e113c00e807b01521ebc245849509fe13f45468581033e1f7c04e840109aa06741388279099e242c2e382a50a9618aa0cec19d0641067e13a8945033b0bac31b4003901e01ec0c08003033a20643fa880f151a04642278581090e067c0f28413093907962638994833f046c1ea419d901e1334011807b015a07943e3407b87862072001c2a3101e133400e80ad0f8e113c34c81f1051e20640cf8199033a1fd408c81d705ea196c17983a90b7616dc03d8001089e000c494862b0dd613f41ed89c3061d0bd62018401081e138424e892a85e711f434187010dd2125424e40038546000c000801d089e121c53581d314020d2c24e865b08fa232a0cfc80f015a1f1c26681f1051e20643fa84cd104a0c54176882505d61af42f98a8d000600042c081af184629ac1f0819e858314b438d428f804607920f8c2a3056206bc54641e58dde1acc3058882837707c440e418185c6203c22784970d222dac4c889df122e19ec1df81810ee60ac429d8387092e0e342c6874907b60c64482816a83032dac4c8831f063a056c5ba838c82af0af4124816a827f210c11f40eb827e0ac2073c2d9037607941478792812717c4606406f8d8a2072017c0a9003a055c017845b101a024c2e6881900de172c2e982e3013e23d41588213122e1e6421b898101d615bc073847706461a8c135838f1039024e0ab802f08b6024c4c5881882af0b8c1604093812600bc22584d70cf2207434e881081cf0cac301409385c6027c47a815680df06cc3ef82e3003a14e404f85370b96174c2e2802f08b620341f88621035e06dc0d9844b0522169c1e386410d8a17cc40e867905e6039c35289d70d460bd43dd84770aaa1b9a017c02f077a1122017c2e3179202a4329865705460a8448b89470d1e20642e285d3055a0294253847508ee00bc40e80930d8a183444c864307da0ed431a8720805f007417180a70d1e251c1798a1b0d460bd41f3801d05c60bcc053809f015223d45a987990fd20604191856f00de084c076802f0df90ef6171801d1792027c08a80a90562029c23c864f0cf219f440e88d30d26129c1de853d0a9a161c2b78443103222641c7880c88f32f24348868f0ba6) (ReplayFast.packedGroup 6 0x138c41e44c18366162429440f984ea03e225ec185105a016c1d486970cbe171460e880f00f606cc28e870508de207a0b7c80b0d0a20540b7880f08d60f5c19f82c31032153425e864a858711fc0c2806f02c20d920b7c80b030a2054161816f08de089c40c87890981089e03783f10a42148c185807b071e089c1da828f14311306342864b10c206bc0db86930d1e076e250867b092105be161880b102a1a143f18587068a11440ed816f083e172c4c0864b1142028c3a7441f868a161c20f42c3901620540d9805f05620b0c2098916897b12f440a44bf8a3a03f4060809a897b06cc342889f10c110ce1298433085112ee16a84af051a0fba257c29d05aa27ec50a414d829a1462142c0d1111d06261428a5106160622255c0c11285127619b848b85ea223a1f3c28d05aa0cca1b2c47f08d60d920f6c05f005e04b419182ed05de07b2182c305090a223c1f38487834a0ce2116c28d0229047e14a8bcd047a09141168121023e013c028806506722814006426984d2148a240c2630a3d11f628f814d0c8511e619c85130c8510c62f9801704f90f061c1805302510c76335861685c3299c0bb818716550b4e0c3806485070cd419b828314290b2e0c98b0485330a640d2427f85c20b2a0f9c05f18a6209413f831c81ab202c07d8321005e03543d7881500be275c62783c10cf200742d8862108f211ac5b58a1f086903562d884190c42202c07d8321005e017c62787af13ae11841e0847914ca036c40082eb00ba027406a82d303e6019c3f5843100ca2d74274447980be275c2448417067e0b0c02f87df14ca235c3fa445f831622a222dc309032201040d2833b11ba112e18583148893263431743f587ea190a214c1a50851110e22a8323165206fc448443d80660672215c30704ba15a220dc55f07320dca0c6c29d05ae25cc0c6841a853f0a7c129833a885309f4129830e87f70a7418743ef853a0c2419d41e786ce20a407e41e383c6079a108c2a10cd608421f5c46110ad0f3e23f845d0797062c1d0c56702510c86190881a873b03ac60a821286cb0d941eb43218cbe03ea134c2270a42190c240832104c5095e2ce8268829b240c0a64227829a17142448a1702cb070440d414d838205941c3814d044e206a0a6c06f029a0a5c0868165090206241c384ab03822f6407981fd81521efa0b2c9f7029b01bc12b85dd079e0ed2086c5e5079e0e740868845029a16f41da80ad070d0536086839d108a20dc037839910a2053421e84cd02c9053603783cf0a121dd2086c06f03fa04342c388e704fa05343f141fd8bba0f3c0fe83b5090205920fec39d038212242e283a1079e16f413e83b5118e11d41c381b703f90e8641e88671096161c228834515c90e762558c248733030418b4267818215da12bc481062d089e2e2848911b1083e3f88017100d07d6133834d041e01040d2c2f505e601920a6c59d062e0c3c287814d13f105960378316821f16745df821c810f1b440bd4083853a0c52023c6cd008e09f418b80830902306a041c6cd008e09f418782f505160bcc032810f076a070402386cd04fa0c3c17a831709ea0a7414582f300ca24242ed85530c8610a42158083010e0cf407e82de821f179c1f7864281970ed408780ca808f17a402386cd0cba2a4c0b241099022022600d87f4808f02242cd86cd0212095c00381a5127a0ed41f585e7199e16b434b84430c1e0f2c1d0804702f607d42b241a58112166c36681a50aba333c1da85db052a205a0d2c0890b361b341ce410981121b342cd8227073a166c0d2855d0212333c1da42278112166c2af80890b361b34304822684af197c04486cd0b3600341cc8257073b09a411342578b361b3412b83eb076a18242ed8359852a18fa12bc59b03821b3435f83b50bce0d6422186470c7a095c2ae817b08e60e721ccc0890d9a166c1cc8227876a0fac2f386c88297117c0a589ac8113197c044865d0bd21b341138c1b11de12ca113c845015a05962598696822b0b6c035833c81131b3432e81c1062605941d885b1121218242ed81090112089c2b58115106e20c43f1801d089e2ed40d980a90f6602bc05680a3140200fc20a817b06961fd40d68980822b0454407414f824609145ee8112822b197440a86cd038205942ed83b10c122ed40a781a918360a5412281150c86013c1fd44438b3a25b20b2c165076910ce2cd8624883f265c29e440f84fa268a201c45d018210c21f3c04f024d0f7602781288103166c040436586ca04a2008c019002206721ebc47f082d0f564f6853c86a310cc0a5c14b06a10efe1bf83be87a30abc10143c98be60c32151c2b1015e0a8c44b43c3860e0c5c2b480c106e506c618b81b106290efe25983b4877b23cc170806483fb0b9c5e48b4f13a602840d781fc85930b2418a407f80fe04a2144c2890f090ede2ee8a1887570a5c1874115822a131202ac11500a9048e09187c6824f049c3e343a9897a1f1a1c7c4bb0f8d0e1e25787c682eb05d43e3417782ee1f1a027c04f0f8d048609087c680a301443e34187830e1f1a1c1c4bf0f8d0dfe26087c6823f047c3e3410b82161f1a1bdc69909f50db634c86d486a31a6427b434d8d32187a195c6990c390c8634c84f886371af440e43178d66207218ac6b710390c3e35a881c861b1aec40e430b89d62072184cac31039)) (q (ReplayFast.packedGroup 6 0x1e044c0872d0e161dcc02f8835035e0a845af8b01129e06dc058812d02a6109c12589b50886077c0e584e082af0b8c34941538632055a01ac80b0086025c40a87af0b0217340fd805f122a06045dc854d10c21a3c0a9849b091a06dc33d8437087211844f686f50d520f6c64b82710c5600d4487816b166609ca0b5c3db0b9a18cc13c827100be173431d8c31179224bc3b9816b063d084e34586870735064e2478632804311b402285a71372234465c88f90041058e1d18822812f025c0a6c5ed081a064c4054005951e001439f82e8812f025c075c02f1015025e3ef880b029a09fc3df840d0086205400e805f0366162447d821308aa305445188a101d619643d0833f02c6308444d826d1742025c244839107d6105a13fc80b029a010c40a840d022f162402f81b3106a172c2e988a311422dac1528917003226cc24f811683df0194162808a8327000c021417f809e1e8a0adc4cd06350536021805b81ce202a021c04300b60534184817f061d0536021805b061206940c98293067903de44088ca8087010c02d814d102a0c2407b88ef058503de0d2832701ed05360a6805b053a056c549818a829b0b7c0a6805b0322056e02d830902b5053602d8043064e069440a80f791de0ea41ee404380b60c2402180f705aa12bc1f7814d11b903de07b805b03de010a07bc0f700b6010c18481458596069207bc05b0086051440380f703df2a4c16440f780b60bac0a2804305420b6c3df866b1332215c15f80a901ed0516021805b097607bc021805b061209fc40c829b06fa051419d8063052e0c3428983090536190c186807b05010df6021827f103207bc02d829b06120df450a8297061a11e403d8c2486fb016c16d830912a509fe0f7804300b6205413f82c986120b0e146837284c709fc40a4105832611ac08241ef902a23bc02d81a503260f7423f866282ff05fc19b410585b6041207bc0b30806212a041c1ef1009010e021826300b60c2404180f684c7016c02180f706120a7413140f780b60c2407b82c306290a061db828085870c24131c30b111e02941b940f781ee016a114c3f700f6098c51382c281ef06940c982f5111e038418480f68087010c02d8309059208a43d78201100d0b2618487dd0f56080616b8191040108a6021805b0612205411487ad053a0b241b9827f0f7a0df450a8387852e0fea1bec81500b60c2414e82c906e609fc45487bc86e7062c19c42c98b120c24135888f052a0c2c3de875f06190a0e402828f096909a60d982e710c108a602d830904520a0c16b87f484530a743fa4043902a08a43d788ef008503fe183830e808720543f8805b03660644159830901fe212c021815b8672112c447404383220c2417a81a50592223c02784b90086056c41e834508a2292c183842a80871224060850f10ae022c21f804318b225fa0c7c19106120bd40c781a484532a4c114418f87ee063c06082688453016c15980ff102a08a43ef42c983160f740d2422983160c2411482c90687243419c42c983160c2417a81a507ba0e1c1c7881908620fdc161c3b7076908a62c4818b06121734114833904d6223c316830b079108a60c5831305ea223c115880e84030fbc0afc88f029b0c2c04140ff80b6062c18480ff05be254c245833c81ff11fc02d818b061211ac1b283d70a4604941cb84be81f30b5c170405b80b6197c405802f0f5e03e40a6805b02be201c16c846b03d203fa0afc80b00be016c235881502a6206425282c282a715346618bb8829b206c405881500be08a402d846b102a0b0c262405b81f2053440780a90f5e20540a988ef00b606141d482c907ba0ef20a9c14d038220644058815101e02a43d7805b02be0304232831506fa0bac0a983a882bf2054405880f029a070440c8a2d1022057c3fa41ff84fa1674322414d829a2a6a0cdc05f0259053640a80f91016206c0cd880f029a01bc1a18818829b1194060880f04022064148814d0da60dcc25181ff1019063e0c78a0e829b0fc40a6899286e720641cc84650182061428e8227870e0e3c1da42018686203a0cdc80f040201bc40c83431035057e21f84010b02017c150815f1702028c3eb819b0e9e1bac13c81ed0a7629cc29b822712fd080640780a90f5e203c26b82011035089e23d865a8403080417284a303fe2ee440c8c17078e2032100c05f09be20641138373040215bc444840e8403027426f8819087e133c2e284bd0402203226fc5810b9a133a164c30b0591135e26b881a844f0614237822689af0d0c40c84d70ade12f42ee85eb0a120ed226bc3431032017c0518bc912fa133c2e285d3078e12f426f843f0402135c3fc44df8ffa135e48380be899f028c52a86930d1e1d3c2508436868717342c0805f014629544a384050e9e10da13fc2e70b9a160443081af036e0d0a0f4c1e904fd0c7600e82a113320c7405e82eb03920c3443f89a2898b0f5c40c833f0a9913064b0823e897b09f443544a585ca1e1a114c2e5045202fc050874f09262f244c04037892600da114c4a5045103e654980f887330a3c1cc437d80b603041cc851d06fa0c5207cc4bd0fc203e401787aa897b03e44058815115a0e762c4805f036600bc47d839c81f303e43ef442b891225fc1cc885682df0dc421540f9902a05bc25e858901c2017c0d980f910320704161884b0982) (ReplayFast.packedGroup 6 0x1c407640e393420452058c0e1016207ec16f80e302ee061c1988065070e2062071c90d053a222a058c4591032094c058815102ee061c1938065052e0c34266850b07a6038c07fc2d50fbd038e0c3817700ca0a5c14a82530c8617ac1db8327061a03843fa82df076a054c14482b706ee203418e881081630a54129833905d60a740d287df0fea1c84033804f0f06029c33a81ff07a602c2023c12d052605044474019800a0084021881501fe011c0d984cb00321eba034c253052a04b200cc1b30b1201ac03489150b9a16144398a6b0c76122424d8019025227b402786a9034a25ba034c51701c5011e3d7881511de205400280ff0b12010c0d98047122a17344398585142229ac31d849b0ee626043cb89c300320d3c35483db04de181c31540478042145c40a80ff008600142c4802105ae1fd40d9806b00d215143a28019092e011c4868a1c80d303fc01081fb0b8a0d0c01081a505e60c94034804f0766068a01ac1b30b1200d206fc0df07f503fe54980fe82070a5c31f40ff8042010c081810701fe094c3d7880f0fbe01ac45f8445034a0f041fc804f11e1041e3d7802105b61f7a081c815000a008402181030f5e0c4c035822b122a2432081c005004220542b78b9f02a625aa07fc0e3025a0a343d540e3825a01ac24e40dd853a0b541f38177030e07a403240c38166038c3e14005974a0012058c45901c62f1c0944063860e1582023c825070a1e0a01ac94b020d00165498035109607f440a8043004200d40238253173e01ac03987f1000a0a7448f4005804220540218035008e094c5cf88711096113c00e80730fe206cc53580af0626201c1508a0b01462804102834b000a171429a865b00c611d4374868280c7010c01080351096113c40a804704a62e7c03987f1100e02bc05181b303a600e4438839f071620f40358097076a018c029826b065e223c09189b10286057204bc3b1060e05bc261831b028e0492031c021006a01cc03583b500a6048c1228bdd0346018c089407380d6033416d88bf100e0bac0d2804108c5011e425804703fa212a023c44f01c201ac11687f1036603e42c4844d100e20f408380af0146074c023887104fa0a5421940478b1201cc01cc2eb034a20943c1806707c500d654d803503f60084111806b0072011c04b4073861e0c5419c85f3099a09ac4478073169204ac5b7409784461a5c094804f046e121a023c69509660dfc1da806901fd00e60108223070200d401c8819008e1fd2034c02105ea0694447804f029d011e40a8b1d073d00e60108223070201ac0fd85e9052a1fd419c843101ba18fa01ac021008620540588103008e2e7c08784c9101e0d4c01c837f096602a4023881904460ed405780ff060e00d417a83170f6614541f240398fea02a411186970bc217c42e2804710320c4c1da843b00721ecc04b87b70802030c26683051042054403483e1171206fc03c40c388760c5c18a85f305d6090c06187828207010c0588021102a040c087c7e501521eaa081c56f0992088c1a9828d0206188408787b50ff60a84053811f099a048424483d90a0e19d40a882eb12a504861468223023e13343da812d06a6149434b85c50be2178429e83b5067e0c1415b818706ee11cc106884107fe0864277410f86a6040c310856f0992088c146812d021e122434a811f099a141428383d302a2254c0d2804f01160854122411f8a4a088c18b83150a9206940278240821f088c2b783530a4a040c31086970b8a17c42f085710a7a06c419f80a9051a04b41da87b3060a0adc0c3837708e60ffc10c4103851a088c40c85e91836043c08181a3009e04840d2895282070a3408f812c8163008405887de81bb040c2d54097856e037404b411f823e0a3c10b415782ee0b4a0a9c187085105363f280cd0ff505060d28177066d04b619a833d030e069208aca41108e2652087c22305e60eaa06fc29701bd040e17a81a505160fd206fc2d7053a223414f89f500c902c603582db04460cdc14c8114813b058c40f4021829a008204bc2b7122100e6227834500722b9424a841e812b05d4085812480ef02bc05182b1035e1d3c44b8a73092a01da047c2d9177e2f040a0822080ef0d2c5724035889e16041a2844d014600e40ce81af0e9e271453986f10af10086405802f1036202c04b8043102a00d407380770f5e0084172849f03e2245c29c82b0804320642c3856f0ad60a4402f808f0a7202fc15889170fea0b64010880c811f017c047868f0ca60ac40d48094811f00742068291017e06a40db81af0e0e09f44c4808d084e0724273821e80ef039c3d78819011e2da404e840d00be01dc3438421057501de02f8917056206a403b80958fea203416c810280ef02742e985cb081a07ec00e805f122e0ac40d781b716d60aec3b9870703362d7c396842705da24bc0a981df00ee0254286409d881a017c41a86930d1e06dc24d848d0c9e19ec1ea408f8f5e023c1098455180e174c2e5881900be1a4448b864f056230540d4853b01620aec14881fb0dea037c3fa82d9013a0da408740b180be2dac58081f305da232a047c7af03e210340ab805f129e14f419f8cb908c22f2402f801d0d1e194441a81b7093618ec22a81fb130226cc3858747025a02c40478273084613fc26a8323063e092c17f412d8cd618ec1d6879d0dd2)))) (q (q (ReplayFast.packedGroup 6 0x1433c8815010601ac336852500360a8432d803f00860e8423088108087038c3ef403f902a020c002801b00d6008c2448a170eda174c3ef88bf05d60afc2d48099046500d60108815006a1fd2010c0230bda008403b87af0106001407c806b05ae03341bd829506660c044f78303009e04a409184ad12be044c4c18bdd04610086010803b8cbe01da010c7af007e1fd4021806b0046020c002801b004200ec42b82db045a11841bd884f1005008600280830036010c408806b0782020c002846100420e8424484ad076a032c40c87df04ae0b6c0f588028087008c04180050fca0484116862106f500fe3d7803f102a162404180050cca0c4c011806b0086212c403885708c2008441e83a105421154244811f11462484099836705d2074462387010e79010e01f87f500ee01ac04180050086115440680211021010e40a80050106162403b867900d60c4c0218379102211842c5836b0742047c17c82f70b96174c109836708a6311c4e34043902a001433280830b12010c505867901120dac2e585d30d161124266880d135a2042044c46d08c220ca021c8150366001433c85cd008610e41b540778046203a021c0050cf2020c40a85cd026a29ac31c866f123a271c06a403f810602240024023815a02a40a18005081a03ec021882d00ee20642f48665102a020c227810f0b1206cc057802301461a5c0e98a01077e00fc20a85b1028d010e056814b029e01dc40c80431159053e0a181fd00ee050c438829502962054041840d021e01ac16b833313de013c3d1838b1079052e05687f501520014041801b0cca2054206814300ee043c07d80af1416028c174873b0e22052c3724077902a23bc03b414b839a0a9c45d407782960ab415780a3000a199440a8083089e1604048874f00ee29cc293867f08222b4a0a5c0af0146020c2278005102a16040488a6b0286103407d8205028f0d2c4d987410545050e4568005081a03ec4058083000a144404180050cf220545f6840d01f603fe0358aca8107020c4078005010603ec40580ff028e2a4c0c5814281ff205407f8005028e173450b858908262d2a0a3c81b028e070440c4147952603fc40a81b30b1229ac40d83a90d5a17142f885e1151e2d2c057834b014623f444b40ff800a020c07d80ff1015050e4b5881881ff1f7c07f8a930316069a07fc7df1526062c45682db0b82206a065c0cb000903ae61582850665035e2f98a18819719e44ac8814816b064406682d70fe21b3c53340839526205405a8083081a0e72041c80b1526020c23f8147077620640658ba481ab1dcc07f40b184ee158a041c0b5102a2e9406589d3010602c440c4083902a02d45d289d30196020c23f890d0316206436880d506e5020e40a80b5174a07ec4e980cb121a062c16f8721067a0ccc36882eb0f7a0f3c04140cb816a20542c480050cf206cc33281fb081a18842c285cd04d22844535854f094e11dc1b586a30be60fca05cc4b1107502d63ef80cb01ae02d440a80eb0b9a1a1400280b9113e2492075c005028602e60718263174902d606588150172173400280b501b3313c40540b9800a050c05acba5016a032c40a85cd000a249450b82e7091203aa05ac0cb174a001418980d7081a1c843d787f5028202d42cf85f312ee296c0f240b5902a00142e6858108760e9415088150b9a16040028665124a0b9c50b82bf139603645bc80b5017211dc26e84a70efe1d3c2a7414386420fa206bc0cb01ae20540a38ba50b9a2ebc00240d781ae00bc3d740d7974a032c40a80050cf21a144a380d7113d050640a80050cca16042e686790a4a17e45f9846914e1035e00286790196199440a894705ce062c2e68581142e12243d781010282117440880d70e421fd44cc843b017a0be412182af0d42248a0a0c0cb000a19e440a89470b9a285c24482e7079503ae0c580d787ce03561ee89ee81971f7c40c8005102a0a440a1866501d611ac0a083f10b4e011406b83a706ce0cfc1aa835d02960d6c00680d5109e032c0be806503de23bc027414b8a4a15bc47281a912ce087a0a0c0eb028220545b48147830a0d92075c14301d61eba0a1c8190a5e050440c87af028628fc3fa4143800a199436880a508fe0b0c0c582eb13962de4266851d08ba20420a0c165103104b6246868b0aad048640788ad0242043c40c800503062b1a090c10f000a206407d87e111aa1a1440a822b0242207c44f886e82430544002868506da125c2278005142e14342e283d312d1043e087880e823f279408cc3510859043e08787de822b10b426685d6821f001407d8819115a02b4405822d0046206a083c2610699038e16d80e281ff19c454889ca81c701ac22240b18da2062c23f81608043052c01089ac80871b340bd4021895a12140924019834a0bcc193804f034616bc094401582b2059c2818192800b00640528019102a00140108043016200540d9807100d2206200ac0691032005414e84590fbe0f9c038815102ee061c0d4806509320f340d0401580d2005440c40b18086001400c8815004202c407181b300e1038e01080ff102a010c0028019004202c400ac313002901c62e6863b0b02015e053853e802b007422c85cd0c76160448a87f50e4210ec053853f035e01c402b811902b22ad415783b9165200542a640718486038c0b383e1173a) (q (ReplayFast.packedGroup 6 0x8ac0a7826b0526223c0958819101a1f7c54d813501c2013440884010cb602bc01880790096022203cc1cd0356080a026c46509d2034c205814880631be438f86eb02e200c41ef8277016201e42e8804c8123004c02880010056058440d80e300b211bc0c583130026203c115888f0a820c4c0c58013101e08ac44780f3103209ac3ef881107fa163c04b8093007e01c411b80910769025e11a8128812710fc2008679006a0cfc4ba8a09099a1a2c4ff851a80b31b441f88295005e191a025c5c90bee18b2000c02b000201640258092812b09f4037841a8127206c00980951032203c44f880b101a10144be80930fe9025613e806f0241024e3eb8085968216340cd877305de1e5c5a188cb0c0e24e203ec01300a101ce66980c680030074015805901ce024c0b0846f008a00043fa8013101e204421f821103ce03ea02cc01300960146405805f018d012e015818b01aa069c40d402b8056004c01cc003101500ae01187f50056206a010c021006900ae042801300e6007418980d5089e125c07980ad01b6206401c814f08121f7c054880d0e9200ac0a8841904560494094847100fa026c028804b01fa1eba015c3db0e921414098802a807302b424b844f01460c4c07980130fbe02bc05480390f5e01ac1158129046e223c0298095012e0ed2015c02b06de1d6c3ab8723095201640b6402b92ae311c015817302da0744137871d16122bcc12a82bc81b709f406c8253005e0d62039c08501aa039c06d80ad00e607f2073c2ab021d036e0568157034d0356009880e8123042c093408580460244009880f01ce0212048c0d5024604240b080d50232036c20c801302de053c40c81131096113c04881628227004c407844f012204ba06dc013022604f414682db0266036c10e82cd0762130208cc46706e2046206ac16501aa042206dc13b01b503560b0847507660ebc06a80db02c710640b7814f1032206c097c0130cf218e40b185c90026203c3fa87df101a113c097813508ad05be009881b0a2201ac4b5880e81b7004c089828d05b605ba06ac46701c625dc1b880db11da0994069832b058a0354032416f826603bc1b1416b81e6203a0b2c5c50026206c0b1c6790d72203a0b0c0131535020e04182cd0489057612c87de821f07ac08740638786038c031415386f6144407c4027804e20620a7c81919a227a2000c1e3000102ae05580008297256c0004147862200020a1c1bd000105060e28000827b070c000413b844a0002005c00b027904ce46d8000825b08bc00041239486000203ac00b00e904864d38000823f002c2ea4117801606e2089c5990001043e464800081f725ec00040e38b2e000206dc9bf000103662ca800081ab0e5400040cb801617f2064c13b00010276194800081331e2c0004089801614c2041c347000101de455800080e3177c000405d8b42000202bc35f0001010e00585d8807f17bc000403b86c2000201ac547000100be2f28000804f168c00040238cba0002010c3570001006e2d2800080271984000400b8a660002002c511103500065498023101e197c00080050036002c62780128017000400d800b0046203c40a8013005e1ebc013856f0041009e002805f0132275a010c8150106008c017811700be174c2e585cd000a036c175805d13ae019c479808880270004405400b8046203c32f80050002006c06c800100362054005856f000a02644eb805f1015002e00280010036202c62780010016202c00d87f5102a174c2e585cd000a1994041858905e21f442d48ad5146e26040ca81d1049e0aa400981ac8017002c000801b1016313c002400b8002006c002800b0f5e008404c889f13ad008600d88150b9a20642e285870a7200843f080bf0fb9008600d800501060db443585f30afe027405f87f907461ff200dc005064220b2005c001005e006c3fb400180ee197c40d8023101e001433c800b01061164332881500420acc18980010b1206cc04f8071006a1a343b6898d11c600fc2e980c91196009c12481b4806b20542c480830366123404c80568003008401d87df102a0014041800b0cf20c4c15980cb0d1a174c3b686650ade050440c829508b20b5401a8b61090626043988757008614940008c1505a1032e40a8005010615bc33c848d01321a3c0fb85568133020c24d848d000a19e401188150b96084c3458421130100ee0108099019620643ef803b11ae0e0c25683b481330084244803b0fbd0226041849b091a001433c8665102a17342e58213086a1f8c0418005099a134c4d687e680770b54170869f13de0cb41ee40358106001426885a90a0e0bac0a883e68043206c00583130fea006e1508083102a008401d8035091a126c00d85390dfd006e40a8587000a19e449282af102a001404182a1014e006c3328023013e2b3438a85430e061d441a74043813e00fa01dc021007500fe40a8005010619e450b876d0ba60bea01dc2a1000a20541048083014e04b401ac815000a020c0538679142e1db42e9809f05f5008604180050cf2116433288150b0217344a3866f014e155a005c03b0f5e0084041800501f201ac16b80cd00ee0dec14a8333060227bc181804f0252048c2568113000e002c0e3402180761ebc0108077000a19b4041806b006a1fd400d803f05421fc442b82db117e11841758a4e807f) (ReplayFast.packedGroup 6 0x12c00484190f72006433380230aea17e400587af107a0da42b9842f0ab202cc05e82eb03923234403400b8002002400c80050bf219e453884d900160b9c5a0811d13021c9c01080250002012c20c87b905aa0b3c4064025814a1eb2010c0010cce045c0ec82c08017000402584190f7219e453884db09b217e433385750fa20bac0c583e700161eb43fc83690ae6072c2ac80b70a5a094405387ba801700040c585f9034e19e42ba804b062601442e485d10dbe26044e1880d06d20f7c005401997560062004c005001205844088001004611940c88021016a1fc440388bf05d6096a010c621002606440258313002a1f941158293009a223a00ac001084a22fa004c009002a1f7a004c04b001204043d9845100261ed2004c00100322064002804b004220cc3f3857b001100860008019000a20640e0804b06ea00842bd80090fe219e417380ad13ae249424987e5023e117408a400980020a5401786d1004e0274064813d0c7e051c19f83d307ee0e240128077043e0b54421826503f208fc00480548043012c03e40199032001400887de802b033402440118da203241fb8027045a0b0c4f78030800b008c002801900e20054008802102ba206a010c29d003b01ac16b80ea8023012c3d28019002a01b400083db00960dd43ef87af103624d457188ad06d20044408801d000200cc04f82af018610745b880ed039e082a00ec43d18622d045b5801100e9005600280cd1756001403880dc800b008c00c8071000a0054036800107b60c4c3ef8ae30fea0074000401580da010400084550cce0f6c2ba881b05ce127c6188b4116d626dc545850d0c9e05544658b191671001600c807100960c4c3d28015000a0f6c01080010f5a1eac571801d83aa297c5198591003900860008575002a0084403820f0fe217ec0ea8a5f014e12dc1a440218626008401680130ff500861898020800b012c189883d0f661fe400287e2802b012c00a80010aea206c173849f00fa029461889b716822dac54587490f5a193c0aa80f6802b01b43d7800107b60a3409e81fb0aea18840258313005206940338187009e09142e2803f0c66093400a83f904f6022c0ac8139116900a63fa800107b60a3409e81fb0aea188418980291022014c2e2862b002a17cc0ad40538002091411e804f00a6152418d82b7056a29641da401580020f6c2ba8b29002a1412020c001051a04f416d806b117e0694020804f0436210c11d40198046006201dc00104a60d0200cc0710076006440c825301bd006640c807100760064030881b00e20b9c24f8691122e028433d82b10fea1f7c034c001185a005c3cc811b0c090186000825300960b6c013829b0102018414b888c803320640358253005e0a54034833900260062040c00104a6012c16d802705360cec030828f03e900ee4568bab007501f605287b2807701c401d804b0f4a01f4009884880fb0a7403e407f80261f9203ec253005e0a5419c815102ae0a5c3218a25061900ee01d801317b101e605287aa807701c440c806905be009c018c03b006101c6011881b000201c4310837b02c2054c288822d0fbe03943fa407181aa058440d83130a2203fa018c04b00622062036c04b1019018e00088770caa067a02cc099076900c614d813d1032009c0184049804e0b6c40c829b000200bc09e823d1086087201dc0010536012c017809d027a091401d823d009e210c024821e8097008c02540518876090a025c013175a206c000804b02c201642be846f03160c4c009805105ae203c115826b111e0444068839280a31fd4025805102c20164237831300c60354079808080c70004072881880b304ec3ef405786120a740af837280a3017402c404b8002058406a844f01c20c4c09d805100961fc4403820f0afa07545198a5f023604dc036805710e2039417e89130e8601e426340578be600bc14a805d0c8218fc1e98b0304a501460b0806b05ae03e4028837b053a03aa028c2d700d60a54199817f13dd012e00080d5027601ac18987df0afa08ac135890d0fea0ff40ea83d080730a2c0818064805b113c3fa87af004300143ef401d826e290200dc13d003600fc01040058002199c2be80a7096e075400b8a3314be317c08d81371342091c372802d02ce1d0c10381690bfe0bf2000c02300a200040b08013000a203c01c801d1032202c40d804b00be0ff43ef4051800a01f2025c08f015500160b08001031a012c0b08001000a206c33c82e7019a004c04388bd0055012e40d816100d6000406a831304560a4c4b9403580ae050401a400180460004021c0ad01a900c6017808280571f9412c8848803b03640288094800300ac000801d0062004c407807100c6053c40c804b100e20b441e87f10152017c13a80bf03361144057832303da06ac17682ef014618042ad89c50c62101c3c685b30085012e00980631032203c0258013101e1f843ee87e30c961f5c202897d010901c640d801300a2206440787df0097012c62883fc8097004c40789d1101500c600e80010056062c18480db008e0b7c01882270096020428f846f00fd00c61838071006102060c5830900961472031c0d90129014613e806f005e0202025c18b06120c2c1ee888f034a0dca018c25d00c5007600980510fea0004015801d0122035440d82a103160c4c009867912d6))) (q (q (ReplayFast.packedGroup 5 0xd8c11f83b1020d0086009800102c20ebc1d98363069a01140a1401f82c2000409e803d003e04fc10f401d81aa00140098003105a227c1c6401980021ff41b480ca802303840b0400b800225f405182a3050e02bc24840099016001600280090022002c18482008017000400280110012012c1ba800b003a009400c8020804b002c011880680430c240258023002b000441e820f0fe2215c2f981d500290076002800900220c2416d814505b60644184828d0675006606089e08017001400880090032000400e81910626008417582f5111e08ac005807e804300743108021015a004c0154021800215d40c8830906260dcc009826b111e0c2c18685f30c620f4c0b5851e803b0b6c22d81fb03220c240d3828d06760bac0d28463020a053200cc1910612007401082f5034a223c00c880504520fdc014847c8033000401082f5111e0bac00e8a33003220640c780ad08d61f92010c01d009606441848021002e1fe44028295004a17cc01484cd01821ff42238062805302b43fd846b05061472012c02f061a190c03d830b0049005e00081d5002e17cc186807b01820c2c09180291076005442a4029943200961fb83ed00ca097c1da4021803202b403f401d8032064418987f5003a06941ee80f308fe212401d87e4803b0c2422f881880330644184802705b6206400c89d4802b00042bd866706d2111c1638179057a1f4c175865508820c32008c015000a002400e84bb0022008412c807880430074002800900ad007600080110aea012c00280090cce0dd400e82e7015a04745a0880f04ce01f405287ad0f6e2e041b48287006d007600080050316012c004830906ea011c16f8953034e1c8417587af0fea203c4cc8267102100465d580090022001402b4011800a002400881fb05be0004025830906ea011c17388a5014a02845ed87b30f5a01a413381d50a561f4c408401985360c2402581a507ee052c322810d0901004640c800500121f7c0178309004e03241fb81a5089600e2004c01502c200240028001002203945f982eb04b200743fa40118086000433c866710320004368829500220dcc39089eb0fe90056011881a80231b4414a8373005e1b44175830313de1a941fb80d6801728cc3fa4009800a002400581910046004440d80010aea17e4333804b0cf200543f1844706d208e42b9855905721f7416b82ce802320643ef8001052a00bc36880270192004406682db027a03bc0a383f7043a015409f400b8002012c00484190f72199c1898023003217e42ba800b0fe21f8c3d587d106d22d1c2b981cb0bea156405e80bb0a5a09440ee82430e5617443b9400b8002) (ReplayFast.packedGroup 4 0x3c1ba8025000e01bc006808d0fbe203422883c514c202bc25086e5086e009c2484015802600040048003000a001c40c801f00de003c1ba800d0036005c00a8806802f000400980d5000a0024001801f1032003c1ba801b000e01bc006805f1172199c4be87df002e1fe42288019015e0f140ed8a608037058423280ce801b004c04e859301910016011800101aa004440c800500360acc333801d001200340cb801f001e0dd43ef8025004202e442b845108020da449f89db014600a6057802a804303540578028801f0584037802f031204b2006c00101aa00440048819000a006c00e82b30cce0034007802106ea007c012805f0fbe00a405c885708a210041b483c5127e276c051802b82720312014c0d50002017c051897d101a11441e28a610dda1b9425089b3086e009e34781d7102100960b084650955007e00980728037058401380f0800b008c00d801d000a1f7c3fa8017903201bc0178431002e0fc402e863c800b004c00e8073000a0354000816105ba1f843fb801f015a297c0c28a48802f000440c806f0e96005a010c02f00ba00d200fc161000a0004232846f0fc21fdc40f88230542311200ec013000a016a00dc013103200bc013813d0522027400e801f001a164c064864100de0084012801b00b100960098001059a)) (q (ReplayFast.packedGroup 3 0x17c0008003103500063ef80430001000e1fe80d48003001c40d8013000200440b080d50012017c00285750cce02bc0018185014603a4202897d168212444d2800b054606641b481bb101a17ec237804501ea078407e40078002058406a801100120014333805f0146001c1398857054202fc202897d1682260405787110dca066445d400790360584009800101aa002402f80050aea199c0748003018211942028b4100160d9c21640058046004c00080d50022005415980090006001404680071032199c00f806f001e00341ba802500be005c3f880b910ae11442008369127e0f1401489da802f000406a805f1032) (ReplayFast.packedGroup 0 0x118009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h22 h26 h28 h29 h33 h58 h60 h64 h93 h94 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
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
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u86 := (R (R (R Z4001 u22 22) u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4044,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z991 u28 28) u148 148),(R u57 Z2067 57),Z2824⟩,⟨(R u71 Z365 71),(R u86 Z1209 86),(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨(R Z596 u74 74),Z1584,Z2444,Z3386⟩,⟨Z795,Z1825,(R u60 Z2658 60),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1020,(R Z2191 u171 171),Z2859⟩,⟨(R u26 (R u10 Z446 10) 26),(R u57 (R u26 Z1239 26) 57),Z2346,Z3231⟩,⟨Z693,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3472⟩,⟨(R u65 Z840 65),Z1867,Z2685,Z3854⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R (R u86 Z1126 86) u94 94),Z2228,Z2908⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),Z2375,Z3293⟩,⟨(R u71 Z739 71),Z1723,(R (R Z2565 u58 58) u178 178),Z3604⟩,⟨(R u86 Z902 86),(R u37 Z1913 37),(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1171 71),Z2253,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z546,(R u26 Z1512 26),(R Z2408 u39 39),Z3320⟩,⟨Z773,Z1758,(R (R Z2642 u113 113) u123 123),Z3665⟩,⟨(R Z943 u3 3),Z2031,(R u86 Z2788 86),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4049,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z996 u28 28) u148 148),(R u57 Z2080 57),Z2833⟩,⟨(R u71 Z370 71),Z1215,Z2329,Z3167⟩,⟨Z626,Z1589,(R (R Z2459 u64 64) u176 176),Z3413⟩,⟨Z799,(R Z1844 u164 164),(R u60 Z2662 60),Z3769⟩⟩,⟨⟨⟨Z156,Z4074,Z156,Z156⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2201,Z2875⟩,⟨(R u26 (R u10 Z456 10) 26),(R u57 Z1251 57),Z2354,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z704 u74 74) u94 94),Z1639,(R u57 Z2497 57),Z3495⟩,⟨Z864,(R u37 Z1876 37),(R Z2695 u124 124),Z3939⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4136,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u7 Z1135 7),Z2232,(R u57 Z2919 57)⟩,⟨(R Z519 u3 3),(R Z1388 u89 89),Z2380,Z3300⟩,⟨(R u71 Z748 71),Z1728,Z2594,Z3613⟩,⟨Z917,(R u101 Z1935 101),Z2755,Z3965⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4157,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1177,Z2260,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u10 Z557 10),(R (R Z1524 u22 22) u29 29),Z2415,Z3324⟩,⟨Z777,Z1773,(R (R Z2646 u113 113) u123 123),Z3689⟩,⟨Z948,Z2048,(R u86 Z2794 86),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4057 u29 29) u93 93),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1004,(R u10 Z2126 10),Z2841⟩,⟨(R u10 (R u1 Z392 1) 10),(R u86 Z1221 86),Z2335,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1605 u93 93),Z2464,Z3425⟩,⟨Z803,Z1851,Z2666,Z3813⟩⟩,⟨⟨⟨Z160,Z4105,Z160,Z160⟩,(R (R Z1075 u69 69) u93 93),(R (R Z2219 u105 105) u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u10 Z462 10),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2362,Z3257⟩,⟨(R u7 Z714 7),Z1651,(R Z2511 u33 33),Z3506⟩,⟨(R u26 Z878 26),(R u101 Z1892 101),Z2700,Z3945⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4141,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u7 Z1146 7),(R u60 Z2237 60),(R u57 Z2924 57)⟩,⟨Z525,(R Z1392 u123 123),Z2385,Z3310⟩,⟨Z758,(R Z1735 u33 33),Z2613,Z3637⟩,⟨Z922,(R u101 Z1940 101),Z2767,Z3973⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4163,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1191,(R Z2270 u124 124),(R u57 Z3012 57)⟩,⟨Z579,Z1560,Z2424,Z3351⟩,⟨Z781,Z1799,Z2650,Z3701⟩,⟨Z958,Z2054,(R u86 Z2799 86),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4061 u29 29) u93 93),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1016,Z2170,Z2850⟩,⟨(R u1 Z402 1),Z1225,Z2342,Z3211⟩,⟨(R u10 Z664 10),Z1614,Z2482,Z3445⟩,⟨(R u1 Z814 1),Z1862,Z2677,Z3821⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4109,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u86 Z1121 86),Z2223,Z2894⟩,⟨Z499,Z1358,Z2369,(R Z3261 u125 125)⟩,⟨(R u7 Z723 7),(R Z1656 u94 94),Z2554,Z3551⟩,⟨(R Z887 u22 22),(R u37 Z1907 37),(R u37 Z2712 37),Z3953⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4146,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R u60 Z2242 60),(R u57 Z2928 57)⟩,⟨Z535,Z1428,Z2394,(R Z3316 u124 124)⟩,⟨Z765,Z1751,(R Z2619 u179 179),Z3647⟩,⟨Z932,Z2026,(R Z2778 u22 22),Z3978⟩⟩,⟨⟨(R Z360 u136 136),Z1202,(R u37 Z2281 37),(R u57 Z3106 57)⟩,⟨Z591,Z1572,(R Z2434 u103 103),Z3375⟩,⟨Z788,Z1818,Z2654,Z3746⟩,⟨(R Z969 u67 67),(R Z2058 u103 103),Z2811,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4045,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z992 u28 28) u148 148),(R u57 Z2070 57),(R Z2829 u39 39)⟩,⟨(R u71 Z367 71),(R u86 Z1210 86),(R u101 Z2311 101),(R Z3129 u29 29)⟩,⟨Z597,Z1585,Z2450,Z3388⟩,⟨Z796,(R Z1839 u164 164),Z2659,Z3756⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4071,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1021,(R Z2193 u171 171),Z2862⟩,⟨(R u26 (R u10 Z450 10) 26),(R u57 (R u26 Z1244 26) 57),Z2348,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,Z3475⟩,⟨(R u65 Z843 65),Z1868,Z2686,Z3866⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,(R (R u86 Z1127 86) u94 94),(R u60 Z2229 60),Z2909⟩,⟨Z512,(R (R Z1366 u28 28) u155 155),Z2376,Z3294⟩,⟨(R u71 Z742 71),Z1724,(R (R Z2566 u58 58) u178 178),Z3608⟩,⟨(R u86 Z903 86),(R u101 Z1932 101),(R (R Z2748 u113 113) u125 125),Z3960⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4153,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1172 71),Z2254,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨(R u10 Z547 10),(R u26 Z1513 26),Z2409,Z3321⟩,⟨Z774,(R Z1760 u97 97),(R Z2643 u113 113),Z3666⟩,⟨Z944,(R Z2033 u39 39),Z2791,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4050 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R Z2086 u33 33),Z2834⟩,⟨Z386,Z1217,Z2330,Z3178⟩,⟨Z629,Z1597,(R (R Z2460 u64 64) u176 176),Z3415⟩,⟨Z800,Z1845,Z2663,Z3774⟩⟩,⟨⟨⟨Z157,Z4075,Z157,Z157⟩,(R u86 Z1050 86),Z2214,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u26 (R u10 Z457 10) 26),(R u26 (R u10 Z1294 10) 26),Z2356,(R (R Z3236 u64 64) u191 191)⟩,⟨Z705,Z1641,(R u57 Z2499 57),Z3500⟩,⟨(R u26 Z866 26),(R u37 Z1885 37),(R Z2697 u124 124),Z3940⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4138,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u7 Z1137 7),(R u60 Z2233 60),(R u57 Z2920 57)⟩,⟨Z520,(R (R Z1389 u89 89) u123 123),Z2381,Z3304⟩,⟨(R u71 Z749 71),Z1729,Z2600,Z3632⟩,⟨Z918,(R u101 Z1936 101),Z2758,Z3968⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4158,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,Z2262,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u10 Z559 10),Z1553,Z2418,Z3325⟩,⟨Z778,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2647,Z3690⟩,⟨Z950,Z2049,(R u86 Z2795 86),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4058 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1008,(R u10 Z2135 10),Z2843⟩,⟨(R u10 (R u1 Z395 1) 10),(R u86 Z1222 86),Z2339,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z651 u69 69) u93 93),Z1606,Z2470,Z3427⟩,⟨Z804,Z1853,(R u60 Z2667 60),Z3816⟩⟩,⟨⟨⟨Z161,Z4106,Z161,Z161⟩,(R u86 Z1109 86),(R (R Z2220 u105 105) u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨Z493,Z1341,Z2365,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z716 7),(R Z1653 u94 94),Z2541,Z3519⟩,⟨(R u26 Z879 26),(R u101 Z1901 101),(R u37 Z2703 37),Z3948⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4142,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u7 Z1148 7),(R u60 Z2239 60),(R u57 Z2925 57)⟩,⟨Z526,(R (R Z1393 u89 89) u123 123),Z2388,(R Z3311 u124 124)⟩,⟨Z761,(R Z1737 u33 33),(R Z2615 u179 179),Z3641⟩,⟨Z924,Z2011,Z2770,Z3974⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4164,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1199,(R Z2272 u124 124),(R u57 Z3013 57)⟩,⟨Z580,Z1562,Z2427,Z3352⟩,⟨Z782,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2651,Z3703⟩,⟨Z961,Z2055,Z2806,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4063 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1017,Z2183,(R Z2855 u103 103)⟩,⟨(R u65 Z424 65),Z1226,Z2343,Z3225⟩,⟨(R u10 Z665 10),Z1620,Z2483,Z3469⟩,⟨(R u1 Z821 1),Z1863,Z2679,Z3823⟩⟩,⟨⟨⟨Z179,Z4110,Z179,Z179⟩,(R (R u86 Z1123 86) u94 94),Z2224,Z2904⟩,⟨Z500,(R (R Z1362 u28 28) u155 155),Z2370,(R Z3262 u123 123)⟩,⟨(R u7 Z725 7),Z1657,Z2560,Z3601⟩,⟨(R u86 Z891 86),(R u37 Z1908 37),(R u37 Z2714 37),Z3954⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4147,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1165 71),(R u60 Z2243 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z538,Z1437,Z2401,Z3317⟩,⟨Z768,Z1752,Z2626,Z3651⟩,⟨Z935,Z2028,Z2781,Z3979⟩⟩,⟨⟨(R u71 Z362 71),(R Z1203 u22 22),(R u37 Z2284 37),(R u57 Z3110 57)⟩,⟨(R Z593 u74 74),(R Z1574 u29 29),Z2435,Z3382⟩,⟨Z790,Z1819,(R u60 Z2655 60),Z3749⟩,⟨Z970,(R Z2059 u103 103),Z2813,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4046,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z994 u28 28) u148 148),(R u57 Z2074 57),(R Z2830 u39 39)⟩,⟨(R u71 Z368 71),(R u86 Z1212 86),(R u101 Z2317 101),Z3158⟩,⟨(R Z598 u74 74),Z1586,(R (R Z2456 u64 64) u176 176),Z3390⟩,⟨Z797,(R Z1842 u164 164),Z2660,Z3757⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,Z1022,(R Z2194 u171 171),Z2863⟩,⟨(R u26 (R u10 Z452 10) 26),(R u57 (R u26 Z1245 26) 57),Z2349,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z701 u74 74) u94 94),Z1637,(R u57 Z2490 57),Z3488⟩,⟨(R u65 Z849 65),Z1869,Z2689,Z3868⟩⟩,⟨⟨⟨Z187,Z4134,Z187,Z187⟩,(R (R u86 Z1128 86) u94 94),Z2230,Z2910⟩,⟨(R Z514 u3 3),Z1373,Z2377,Z3298⟩,⟨(R u71 Z745 71),Z1726,(R (R Z2567 u58 58) u178 178),Z3610⟩,⟨(R u86 Z909 86),(R u101 Z1933 101),Z2753,Z3963⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4154,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1174 71),Z2256,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u10 Z548 10),Z1516,Z2411,Z3322⟩,⟨Z775,(R Z1761 u97 97),(R (R Z2644 u113 113) u123 123),Z3668⟩,⟨Z945,(R Z2034 u39 39),(R u86 Z2792 86),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z4053 u29 29) u93 93),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1000,Z2117,Z2837⟩,⟨Z387,(R u86 Z1219 86),Z2332,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z632,Z1598,(R (R Z2461 u64 64) u176 176),Z3420⟩,⟨Z801,Z1847,(R u60 Z2664 60),Z3810⟩⟩,⟨⟨⟨Z158,Z4077,Z158,Z158⟩,(R u86 Z1053 86),(R (R Z2217 u105 105) u123 123),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u26 (R u10 Z459 10) 26),(R u26 (R u10 Z1296 10) 26),Z2358,Z3246⟩,⟨(R u7 Z710 7),Z1642,(R u57 Z2503 57),Z3501⟩,⟨Z868,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2698 u124 124),Z3943⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u22 22),Z4139,(R (R Z272 u5 5) u22 22),(R (R Z272 u5 5) u22 22)⟩,(R u7 Z1139 7),Z2234,(R u57 Z2922 57)⟩,⟨Z522,(R (R Z1390 u89 89) u123 123),Z2382,Z3305⟩,⟨(R u71 Z751 71),Z1732,Z2606,Z3633⟩,⟨Z919,(R u101 Z1938 101),Z2764,Z3971⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4160,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,Z2264,(R u57 Z3010 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1558,Z2420,Z3327⟩,⟨Z779,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2648,Z3696⟩,⟨Z952,Z2051,(R u86 Z2797 86),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4059 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1010,(R (R Z2138 u58 58) u170 170),Z2845⟩,⟨(R u10 (R u1 Z396 1) 10),(R u86 Z1223 86),Z2340,(R u122 Z3201 122)⟩,⟨Z652,Z1608,Z2473,Z3430⟩,⟨Z808,Z1854,Z2674,Z3817⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4107,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u86 Z1114 86),(R Z2221 u123 123),Z2887⟩,⟨Z496,Z1353,Z2366,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z720 7),(R Z1654 u94 94),Z2547,Z3545⟩,⟨Z880,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2706 37),Z3951⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4143,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1149 7),(R u60 Z2240 60),(R u57 Z2926 57)⟩,⟨Z529,Z1425,Z2389,(R Z3313 u124 124)⟩,⟨Z762,Z1749,(R Z2616 u179 179),Z3644⟩,⟨Z926,Z2022,(R Z2776 u22 22),Z3975⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4167,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1200,Z2276,(R u57 Z3014 57)⟩,⟨Z581,Z1563,(R Z2430 u103 103),Z3353⟩,⟨Z785,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u60 Z2652 60),Z3743⟩,⟨(R Z964 u67 67),Z2056,Z2807,(R (R Z4034 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4064 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,Z2185,(R Z2856 u103 103)⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1227,Z2344,Z3226⟩,⟨(R u10 Z671 10),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484,Z3470⟩,⟨(R u1 Z827 1),Z1865,Z2680,Z3824⟩⟩,⟨⟨⟨Z181,Z4112,Z181,Z181⟩,(R (R u86 Z1124 86) u94 94),Z2225,Z2906⟩,⟨Z503,(R (R Z1363 u28 28) u155 155),Z2371,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z728 u143 143),(R Z1658 u94 94),(R (R Z2562 u58 58) u178 178),Z3602⟩,⟨Z894,(R u37 Z1910 37),(R u101 Z2729 101),Z3956⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4148,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1167 71),Z2250,(R u122 (R u121 Z2977 121) 122)⟩,⟨(R Z540 u67 67),(R (R Z1442 u90 90) u124 124),(R Z2404 u39 39),Z3318⟩,⟨Z770,Z1753,Z2639,Z3661⟩,⟨(R Z938 u3 3),Z2029,(R u86 Z2783 86),Z3982⟩⟩,⟨⟨(R u71 Z363 71),(R Z1205 u22 22),(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨(R Z594 u74 74),(R Z1577 u29 29),Z2437,Z3384⟩,⟨Z791,Z1822,(R u60 Z2656 60),Z3752⟩,⟨Z971,(R Z2060 u103 103),Z2815,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4048,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),(R Z2832 u39 39)⟩,⟨(R u71 Z369 71),Z1213,(R (R Z2325 u105 105) u125 125),Z3166⟩,⟨(R (R Z620 u5 5) u29 29),Z1588,(R (R Z2458 u64 64) u176 176),Z3412⟩,⟨Z798,(R Z1843 u164 164),(R u60 Z2661 60),Z3767⟩⟩,⟨⟨⟨Z155,Z4073,Z155,Z155⟩,Z1023,(R Z2195 u171 171),Z2869⟩,⟨(R u26 (R u10 Z454 10) 26),(R u57 Z1250 57),Z2351,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z702 u94 94),Z1638,(R u57 Z2493 57),Z3491⟩,⟨(R (R Z859 u89 89) u113 113),Z1870,Z2692,Z3870⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4135,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1129,(R u60 Z2231 60),Z2911⟩,⟨(R Z515 u3 3),Z1384,Z2378,Z3299⟩,⟨(R u71 Z746 71),Z1727,(R Z2590 u113 113),Z3612⟩,⟨(R Z914 u90 90),(R u101 Z1934 101),Z2754,(R (R Z3964 u29 29) u93 93)⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,(R u71 Z1175 71),Z2258,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z553,(R u26 Z1519 26),Z2414,Z3323⟩,⟨Z776,Z1765,(R Z2645 u123 123),Z3670⟩,⟨Z947,(R Z2035 u39 39),Z2793,Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4056 u29 29) u93 93),Z35,Z35⟩,Z1002,(R u10 Z2124 10),Z2839⟩,⟨(R u10 (R u1 Z389 1) 10),(R u86 Z1220 86),Z2333,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z638,(R Z1603 u93 93),Z2463,Z3424⟩,⟨Z802,Z1848,(R u60 Z2665 60),Z3811⟩⟩,⟨⟨⟨Z159,Z4078,Z159,Z159⟩,(R u86 Z1056 86),(R Z2218 u105 105),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u26 (R u10 Z460 10) 26),(R u26 (R u10 Z1305 10) 26),Z2359,Z3247⟩,⟨(R u7 Z713 7),Z1650,(R u57 Z2506 57),Z3505⟩,⟨(R u26 Z873 26),(R u101 Z1891 101),(R Z2699 u124 124),(R (R Z3944 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4140,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u7 Z1145 7),(R u60 Z2235 60),(R u57 Z2923 57)⟩,⟨Z523,(R (R Z1391 u89 89) u123 123),Z2383,Z3306⟩,⟨Z754,(R Z1734 u33 33),Z2607,Z3635⟩,⟨Z921,(R u101 Z1939 101),Z2765,Z3972⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4161,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,Z2267,(R u57 Z3011 57)⟩,⟨Z577,Z1559,Z2421,Z3328⟩,⟨Z780,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u60 Z2649 60),Z3699⟩,⟨Z954,Z2053,(R u86 Z2798 86),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4060 u29 29) u93 93),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1011,(R (R Z2165 u74 74) u105 105),Z2847⟩,⟨(R u1 Z401 1),(R u86 Z1224 86),Z2341,(R (R Z3208 u94 94) u125 125)⟩,⟨(R u10 Z653 10),Z1609,Z2475,Z3443⟩,⟨Z811,Z1857,Z2676,Z3820⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4108,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u86 Z1118 86),(R (R Z2222 u105 105) u123 123),Z2893⟩,⟨Z497,Z1355,Z2368,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z722 7),(R Z1655 u94 94),Z2548,Z3548⟩,⟨(R u26 Z884 26),(R u37 Z1906 37),(R u37 Z2708 37),Z3952⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4145,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1161 71),Z2241,(R u57 Z2927 57)⟩,⟨Z531,Z1426,Z2392,(R Z3315 u124 124)⟩,⟨Z764,Z1750,(R Z2618 u179 179),Z3645⟩,⟨Z928,Z2025,(R Z2777 u22 22),Z3976⟩⟩,⟨⟨(R u7 Z344 7),Z1201,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨Z582,Z1571,(R Z2432 u103 103),Z3359⟩,⟨Z787,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2653,Z3745⟩,⟨(R Z966 u67 67),Z2057,Z2808,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4067,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,Z2188,(R Z2858 u103 103)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1228,Z2345,Z3227⟩,⟨Z687,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3471⟩,⟨(R Z833 u145 145),Z1866,Z2683,Z3825⟩⟩,⟨⟨⟨Z182,Z4113,Z182,Z182⟩,(R u86 Z1125 86),(R u60 Z2226 60),Z2907⟩,⟨Z506,(R (R Z1364 u28 28) u155 155),Z2373,Z3292⟩,⟨(R u71 Z736 71),Z1712,(R (R Z2563 u58 58) u178 178),Z3603⟩,⟨(R u86 Z897 86),(R u37 Z1911 37),(R u101 Z2736 101),Z3958⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4149,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1169 71),Z2251,(R u122 (R u121 Z2978 121) 122)⟩,⟨(R Z545 u67 67),(R (R Z1444 u90 90) u124 124),(R Z2406 u39 39),Z3319⟩,⟨Z772,Z1754,(R (R Z2641 u113 113) u123 123),Z3663⟩,⟨(R Z940 u3 3),Z2030,(R u86 Z2786 86),(R (R Z3983 u29 29) u93 93)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1206 u22 22),(R Z2299 u173 173),(R u57 Z3116 57)⟩,⟨(R Z595 u74 74),(R Z1579 u29 29),Z2439,Z3385⟩,⟨Z794,Z1824,Z2657,Z3753⟩,⟨Z982,(R Z2061 u103 103),Z2817,Z4043⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
