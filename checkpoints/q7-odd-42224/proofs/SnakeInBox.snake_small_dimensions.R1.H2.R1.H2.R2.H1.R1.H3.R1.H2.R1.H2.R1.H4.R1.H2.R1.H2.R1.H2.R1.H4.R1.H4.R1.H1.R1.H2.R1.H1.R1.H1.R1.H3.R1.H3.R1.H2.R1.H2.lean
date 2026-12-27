import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1695936) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 14832771277) (lf 16980582593)) (node (lf 95118293049477) (lf 10994736881380318601250) (lf 15101272277) (lf 3309863)) (node (lf 117110136316053) (lf 1387141674337476644) (lf 57731139264581) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 106115691405471) (lf 139104127639725) (lf 12214255623))) (node (node (node (lf 4630618117) (lf 2031683) (lf 4630618117) (lf 4630618117)) (lf 8412526040113556504708) (lf 6510223437) (lf 3482023)) (node (lf 5436088337) (lf 130304007577741) (lf 53332555817045) (lf 3375413)) (node (lf 30238650327059) (lf 12819292311) (lf 1892455) (lf 3514795)) (node (lf 6375596055) (lf 1613893) (lf 7449976881) (lf 92369177608216))) (node (node (node (lf 581639) (lf 16913186902) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 12544182333624451366932) (lf 3375377)) (node (lf 1220755) (lf 16040452267) (lf 8265136760400524181660) (lf 3178813)) (node (lf 18143619768341) (lf 855787295844155546) (lf 7047274537) (lf 3391851)) (node (lf 10625473221738958618640) (lf 12027736546106338197510) (lf 811091) (lf 12886278184))) (node (node (lf 11342585993) (lf 128104984289447) (lf 122060287959190) (lf 3244315)) (node (lf 46732801155093) (lf 97318390276241) (lf 53332689952801) (lf 3195211)) (node (lf 50031738724379) (lf 139101174472885) (lf 7449960491) (lf 3252619)) (node (lf 1368227) (lf 1044953874766004360) (lf 16980353213) (lf 12886376500)))) (node (node (node (node (lf 1597573) (lf 15302393956) (lf 1597573) (lf 1597573)) (lf 125906229436579) (lf 15906611405) (lf 139654889996480)) (node (lf 253969) (lf 837765199746654370) (lf 16711950553) (lf 3424553)) (node (lf 117110136283269) (lf 11363464596172608667668) (lf 57731139018789) (lf 3342681)) (node (lf 8117414157133615939732) (lf 12953575601) (lf 139104127393965) (lf 1597575))) (node (node (node (lf 10000343173) (lf 17047249022) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 6107603027) (lf 3211529)) (node (lf 10805715085) (lf 8707709976289488486540) (lf 53332555767837) (lf 3506485)) (node (lf 84023517546408279781031942) (lf 31339772813337) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 14966595743) (lf 55531042021381) (lf 7315529777) (lf 117657945423896))) (node (node (node (lf 1630343) (lf 126459138850916) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 121510330671253) (lf 3162391)) (node (lf 1220629) (lf 1450033) (lf 1826911) (lf 3326269)) (node (lf 84628054252200188107210760) (lf 33539064438813) (lf 128108608659625) (lf 3408241)) (node (lf 106113677893785) (lf 14564253893) (lf 8523800631) (lf 16644374568))) (node (node (lf 24740152582149) (lf 1044928033423917192) (lf 1777753) (lf 3391773)) (node (lf 46732801122309) (lf 1532085) (lf 12986944728738600517712) (lf 3342667)) (node (lf 10404369013426501156891) (lf 139100905971885) (lf 16040943787) (lf 3416479)) (node (lf 55528088969251) (lf 1925325) (lf 69827243663423) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 17047224446) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 647239) (lf 3227907)) (node (lf 1433759) (lf 1417261) (lf 6376104027) (lf 3195179)) (node (lf 7822230220957683957892) (lf 34638441930791) (lf 13134550210374361710628) (lf 3539291)) (node (lf 1302559) (lf 12953460897) (lf 8523735147) (lf 15033491552))) (node (node (node (lf 11074117765) (lf 2064463) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 102157552558725185994768402) (lf 3260685)) (node (lf 14027202705) (lf 4228259887) (lf 121510733455517) (lf 3424567)) (node (lf 118208171548823) (lf 34638710399019) (lf 130857454854342) (lf 3539301)) (node (lf 1318945) (lf 15369609413) (lf 1657385143260282928) (lf 12886179868))) (node (node (node (lf 9739988966106397196292) (lf 16644882534) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 57727112241189) (lf 120960574849172) (lf 3326231)) (node (lf 29139004465171) (lf 3288703017) (lf 53332690001951) (lf 3178821)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 16712016101) (lf 3506545)) (node (lf 8265006124671624741008) (lf 15638143173) (lf 16712016089) (lf 12886310956))) (node (node (lf 42333143932933) (lf 25841543503907) (lf 53332287332377) (lf 3359007)) (node (lf 99516339626131) (lf 1499299) (lf 12986944727638820388896) (lf 3375445)) (node (lf 102814874558611) (lf 69823216705591) (lf 7315742765) (lf 3441023)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 14093884496544902529086) (lf 16912924726)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 1695943) (lf 3326211)) (node (lf 2214731785) (lf 90673421238057828838834188) (lf 14967087323) (lf 3457325)) (node (lf 47830433718291) (lf 11437512784544570728470) (lf 129757943210148) (lf 3408225)) (node (lf 2080595991) (lf 680003) (lf 1144045712696983758) (lf 2031751))) (node (node (node (lf 13221798021) (lf 16644735060) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 48933972254741) (lf 3244303)) (node (lf 1812127763) (lf 4228243495) (lf 121510330736797) (lf 3359035)) (node (lf 6715326495144419672198) (lf 11585104750433446215706) (lf 130857387475110) (lf 3457383)) (node (lf 18143888220177) (lf 125908377182341) (lf 974947) (lf 16912711708))) (node (node (node (lf 10268778629) (lf 17047715966) (lf 10268778629) (lf 10268778629)) (lf 89464347826474012186542088) (lf 103367511432038939215151126) (lf 3473689)) (node (lf 29139004497941) (lf 97318524526761) (lf 9371954918371161129118) (lf 3227975)) (node (lf 972865490711117960) (lf 139100906021037) (lf 1925227) (lf 3424627)) (node (lf 11208532131) (lf 972891882010476680) (lf 8523833403) (lf 16644407340))) (node (node (lf 9887797112474236461060) (lf 58827831877675) (lf 136903762043093) (lf 3359011)) (node (lf 99516339658901) (lf 1482805) (lf 7181492323) (lf 3490133)) (node (lf 981886983952621714) (lf 69823216672799) (lf 7315497005) (lf 10470088732)) (node (lf 29140078338053) (lf 7315628109) (lf 17114833145) (lf 139650460008506))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228652116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130211) (lf 15906513101) (lf 16980385985)) (node (lf 112711552966797) (lf 102816082665643) (lf 16711885013) (lf 3326247)) (node (lf 99516339626117) (lf 1387141674337476628) (lf 57731139264549) (lf 3473751)) (node (lf 85837127663781805736230924) (lf 106115691372719) (lf 139104127590605) (lf 12214919222))) (node (node (node (lf 2483200005) (lf 2031811) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 6510223377) (lf 3514795)) (node (lf 5436219409) (lf 130303739076749) (lf 53332555816989) (lf 3391797)) (node (lf 47832447049751) (lf 12282290327) (lf 57731273482311) (lf 3539297)) (node (lf 6375858207) (lf 55531042086981) (lf 7449944145) (lf 12886147096))) (node (node (node (lf 1122439) (lf 16644833376) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 12544200348022960848916) (lf 3457297)) (node (lf 10403111059) (lf 12819226791) (lf 9298167940976811344028) (lf 3244349)) (node (lf 13745439023113) (lf 1548349) (lf 7047258153) (lf 3441003)) (node (lf 106113677910173) (lf 15503909063) (lf 1666398940256026706) (lf 13087604776))) (node (node (lf 11342651529) (lf 792726454291169416) (lf 118761685827734) (lf 3277083)) (node (lf 29139004465157) (lf 106114751766673) (lf 53332555800657) (lf 3244363)) (node (lf 50029859659795) (lf 106115557073053) (lf 109412288176133265261609002) (lf 3449251)) (node (lf 1351717) (lf 12175328519692063703106) (lf 139104060407996) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 15436611686) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 14832738445) (lf 3162371)) (node (lf 9961593105864873607174) (lf 1053937981860438178) (lf 15101272217) (lf 3457321)) (node (lf 6641530511650192507012) (lf 12148056213) (lf 59930162274341) (lf 3359067)) (node (lf 8117414157133615939724) (lf 12953575585) (lf 1135037413930401964) (lf 1695879))) (node (node (node (lf 11074084997) (lf 15033172047) (lf 11074084997) (lf 11074084997)) (lf 56628003282983) (lf 5704933395) (lf 3227913)) (node (lf 11879456909) (lf 8707709974640019669132) (lf 53332555702301) (lf 3522869)) (node (lf 100615582834835) (lf 31339772715033) (lf 108203214782563847118798886) (lf 3424613)) (node (lf 10671579287) (lf 11953868503918561476612) (lf 7047094321) (lf 123155503644696))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 120960776315076) (lf 3211543)) (node (lf 15944596496403) (lf 3288719405) (lf 53332690034775) (lf 3277119)) (node (lf 84628054252200188107194376) (lf 33538661785629) (lf 16712016103) (lf 3441009)) (node (lf 106113677893777) (lf 14564335815) (lf 7986798679) (lf 16912810024))) (node (node (lf 24740957921293) (lf 1044931881915957384) (lf 53332287348821) (lf 3440925)) (node (lf 86321931657363) (lf 1482915) (lf 12986944728738600517664) (lf 3440973)) (node (lf 10404369013426501148690) (lf 139100905971869) (lf 130857723322538) (lf 3359103)) (node (lf 55528894275619) (lf 1794243) (lf 69827243532351) (lf 12886392886)))) (node (node (node (node (lf 1597603) (lf 14227767363) (lf 1597603) (lf 1597603)) (lf 125906229469349) (lf 778319) (lf 3252619)) (node (lf 927837191354318982) (lf 33538393350187) (lf 6241869907) (lf 3244331)) (node (lf 1237015) (lf 34638307581975) (lf 13134568224772871192612) (lf 3178845)) (node (lf 2214846487) (lf 869299194305052832) (lf 8523735143) (lf 15301927012))) (node (node (node (lf 13221601413) (lf 2064591) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 1744981) (lf 3326221)) (node (lf 7674638256168252833928) (lf 7449485359) (lf 139103053766813) (lf 3473719)) (node (lf 118209782161559) (lf 34638710399003) (lf 130857454854310) (lf 3359079)) (node (lf 18144022470681) (lf 15369674949) (lf 1657385142991847472) (lf 13087506460))) (node (node (node (lf 9740061023700435124228) (lf 16913317990) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 57727112224777) (lf 990910679573102740) (lf 3375385)) (node (lf 46731190509587) (lf 3288702993) (lf 69825498701855) (lf 3195205)) (node (lf 972865490711134356) (lf 106115557187741) (lf 136904835899561) (lf 3539313)) (node (lf 2617548835) (lf 14564237449) (lf 16712007896) (lf 13087637548))) (node (node (lf 42334217674757) (lf 32438747504683) (lf 1549291054346977304) (lf 3440927)) (node (lf 117108525670547) (lf 1499283) (lf 6913040483) (lf 3391829)) (node (lf 120409073885339) (lf 69823216705583) (lf 59930565189677) (lf 3473791)) (node (lf 29139809902597) (lf 6241787981) (lf 14093884496544902398014) (lf 12886425658)))) (node (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 125905692565637) (lf 1827023) (lf 3350935)) (node (lf 3288473609) (lf 90673421238059478307602444) (lf 14832853147) (lf 3522861)) (node (lf 30238650343447) (lf 11437512781245968597014) (lf 127558718357668) (lf 3440993)) (node (lf 4228112411) (lf 811075) (lf 1144045712696787118) (lf 2064391))) (node (node (node (lf 73735) (lf 16913170516) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 51132995510293) (lf 3260687)) (node (lf 10109185061857406386195) (lf 7449468967) (lf 139103053717661) (lf 3391803)) (node (lf 7895918115861830975622) (lf 11585104751532957843482) (lf 1908841) (lf 3506535)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 974931) (lf 94569274638376))) (node (node (lf 11342520453) (lf 89464347826477860678582280) (lf 103367511405016791359471638) (lf 3490073)) (node (lf 46731190542357) (lf 106114751783085) (lf 1843297) (lf 3293511)) (node (lf 1269787) (lf 139100906021021) (lf 7449976939) (lf 3473779)) (node (lf 11476967587) (lf 1044949476048404616) (lf 8255135803) (lf 16912842796))) (node (node (lf 9887797121270329483268) (lf 58827831894059) (lf 119311441764505) (lf 3162407)) (node (lf 117108525703317) (lf 33538930286629) (lf 6913024035) (lf 3539285)) (node (lf 1286173) (lf 11732412989545260630046) (lf 59930162339885) (lf 11275395112)) (node (lf 55528894341157) (lf 7315496973) (lf 17114833089) (lf 1572931))))) (node (node (node (node (node (lf 1106053) (lf 14362869846) (lf 1106053) (lf 1106053)) (lf 99517413499043) (lf 15906480325) (lf 16711950529)) (node (lf 918820095555379332) (lf 102815948431523) (lf 14564368537) (lf 3375401)) (node (lf 117108525670533) (lf 1387139475112755220) (lf 59930162520101) (lf 3490135)) (node (lf 121506840682651) (lf 106115691372703) (lf 139104127590573) (lf 1572871))) (node (node (node (lf 4630814725) (lf 2064451) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 1008921229322190992) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 6936768500368374268044) (lf 51133398294557) (lf 3424565)) (node (lf 84022336846697872777953286) (lf 104465886920854) (lf 61029808365639) (lf 3309923)) (node (lf 86441664369572614550798358) (lf 46734412128261) (lf 7449944113) (lf 10201096216))) (node (node (node (lf 1237127) (lf 16913268832) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 12544200349672429617172) (lf 3391763)) (node (lf 1237139) (lf 16040452263) (lf 9298167940976811278492) (lf 3277117)) (node (lf 84628054252200188107210772) (lf 33539064504365) (lf 136904835916005) (lf 3285391)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 8523800679) (lf 125355600674856))) (node (node (lf 6198790635083801870468) (lf 1044931881915957412) (lf 999917878962077846) (lf 3326235)) (node (lf 46731190509573) (lf 106114751733905) (lf 53332555735073) (lf 3260747)) (node (lf 50031738740763) (lf 139101174472877) (lf 16040960235) (lf 3187075)) (node (lf 24741763391523) (lf 1679555) (lf 2089087) (lf 16644472884)))) (node (node (node (node (lf 1335431) (lf 2031808) (lf 1335431) (lf 1335431)) (lf 95119098552453) (lf 15906480269) (lf 3187075)) (node (lf 1302673) (lf 1053944578930204834) (lf 16711884953) (lf 3506473)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 13134568226422340206660) (lf 3391835)) (node (lf 8117414155484147122316) (lf 12953559217) (lf 1957999) (lf 14228185172))) (node (node (node (lf 13221568645) (lf 2031695) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 6107619411) (lf 3326217)) (node (lf 14026940553) (lf 8707709976289488437388) (lf 12839352759550854397980) (lf 3359031)) (node (lf 118207768879251) (lf 31339638497305) (lf 108203214755541699262988326) (lf 3457381)) (node (lf 12819095703) (lf 11953940561512599404548) (lf 1657385143260479568) (lf 16644243480))) (node (node (node (lf 22541666164741) (lf 16913301604) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 120960776315028) (lf 3227927)) (node (lf 29138736029715) (lf 3288719401) (lf 69825498701915) (lf 3350935)) (node (lf 88520954929289) (lf 1423171021246398492) (lf 136904835915945) (lf 3457393)) (node (lf 106113677861009) (lf 15638143175) (lf 7986798647) (lf 139649252048936))) (node (node (lf 42334217707533) (lf 1044931881915941000) (lf 48934106603545) (lf 3490077)) (node (lf 99516071190675) (lf 1482899) (lf 12986944728738600452128) (lf 3457357)) (node (lf 102815008792731) (lf 139100905906333) (lf 1941613) (lf 3383707)) (node (lf 29140078370853) (lf 1925315) (lf 69826438225983) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 14228676692) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130181) (lf 909391) (lf 3285391)) (node (lf 1187857) (lf 90673421238059478307651620) (lf 6376087579) (lf 3309867)) (node (lf 17044108140563) (lf 65425170161703) (lf 13134568226422339960868) (lf 3318163)) (node (lf 4228128799) (lf 565315) (lf 7449927727) (lf 15436144742))) (node (node (node (lf 11074183301) (lf 117661971955796) (lf 11074183301) (lf 11074183301)) (lf 88859811120685952352403462) (lf 51132995625029) (lf 3162383)) (node (lf 1204243) (lf 4228243499) (lf 139103322218709) (lf 3506487)) (node (lf 118209782145171) (lf 11585104751533025091626) (lf 127558852591782) (lf 3408231)) (node (lf 53328528793629) (lf 14295801989) (lf 1657384043480219696) (lf 13892812828))) (node (node (node (lf 92918464454789) (lf 2064632) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678582308) (lf 1761367) (lf 3408153)) (node (lf 46732801122323) (lf 3288670225) (lf 69825364451415) (lf 3342661)) (node (lf 972861642219094152) (lf 139101174472891) (lf 15638241449) (lf 3359091)) (node (lf 2885984291) (lf 15638143185) (lf 8523833451) (lf 116559775957036))) (node (node (lf 42334217805837) (lf 32438613270563) (lf 123709622509781) (lf 3522847)) (node (lf 117110136283283) (lf 1532067) (lf 7181475939) (lf 3424597)) (node (lf 120409073901723) (lf 69823216705567) (lf 7315693645) (lf 3506559)) (node (lf 55528894308389) (lf 6241755205) (lf 14093884496544365527102) (lf 16644522042)))) (node (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 1958095) (lf 3424517)) (node (lf 5435957257) (lf 130303739125901) (lf 122060556427418) (lf 3178801)) (node (lf 47830836387863) (lf 11437512784544503480342) (lf 129757741613220) (lf 3473761)) (node (lf 6375596059) (lf 1614019) (lf 1144045712428351662) (lf 2064519))) (node (node (node (lf 188423) (lf 123159664394326) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 12544200349672429731908) (lf 3293455)) (node (lf 10134659219) (lf 7449600047) (lf 139103053652125) (lf 3440955)) (node (lf 7896026205551422750854) (lf 12819325083) (lf 7047274597) (lf 3539303)) (node (lf 53328528777233) (lf 1630279) (lf 1007715) (lf 98967321215016))) (node (node (lf 92919001391241) (lf 89464347826477860678565896) (lf 103367511432038939215052822) (lf 3522841)) (node (lf 29138736029701) (lf 106114751783081) (lf 53332690051153) (lf 3342663)) (node (lf 32437673631771) (lf 106115557138605) (lf 7315742763) (lf 3506547)) (node (lf 1351843) (lf 1044953874094915720) (lf 16980484317) (lf 139649520484396))) (node (node (lf 95117487743109) (lf 10994520702001000833058) (lf 16711885015) (lf 3211559)) (node (lf 99516071190661) (lf 33538930286613) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 15944730714125) (lf 106115691405495) (lf 139104127639781) (lf 11543830572)) (node (lf 55528894275589) (lf 100344827939109294114897932) (lf 17114800321) (lf 1597632))))) (node (node (node (node (node (lf 1335429) (lf 15033958496) (lf 1335429) (lf 1335429)) (lf 125905692565667) (lf 13758931085) (lf 139654890193120)) (node (lf 918828891648401540) (lf 129205167038635) (lf 136903762026649) (lf 3408169)) (node (lf 117110136348821) (lf 1387141674136010772) (lf 55531981545509) (lf 3539287)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 130307497500845) (lf 1572999))) (node (node (node (lf 78582687194285503361908741) (lf 2064579) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56627600613411) (lf 5839167571) (lf 3178761)) (node (lf 9731940489) (lf 8707709976289488486564) (lf 53332555767885) (lf 3473717)) (node (lf 84023517438318590189256710) (lf 31339772813353) (lf 56631493189671) (lf 3375461)) (node (lf 10805829783) (lf 55530505150469) (lf 7449747505) (lf 116558433779736))) (node (node (node (lf 1368199) (lf 139653010145376) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 121510599237781) (lf 3490067)) (node (lf 1269907) (lf 8781505959783715651750) (lf 9298167940976408625308) (lf 3309885)) (node (lf 84628054252196339615170568) (lf 33539064504349) (lf 15638257893) (lf 3375473)) (node (lf 88521223381137) (lf 14027382981) (lf 8523800663) (lf 126455112319016))) (node (node (lf 1155085) (lf 8560081976655523119240) (lf 122060220711062) (lf 3375389)) (node (lf 46732801187861) (lf 1499317) (lf 53332287299617) (lf 3293515)) (node (lf 10404368998033204142098) (lf 139101174472861) (lf 15906726059) (lf 3219847)) (node (lf 29139809902627) (lf 1794253) (lf 69827243663455) (lf 16912908340)))) (node (node (node (node (lf 1335443) (lf 2064576) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 663631) (lf 3195139)) (node (lf 1433745) (lf 1053944579064422562) (lf 1794139) (lf 3522857)) (node (lf 7822230218758660702340) (lf 1499191) (lf 13134568226422340206628) (lf 3490139)) (node (lf 8117414157133615890572) (lf 12953559201) (lf 7449960551) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 2031823) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 5839151123) (lf 3178765)) (node (lf 14027071633) (lf 3288719399) (lf 139103053766869) (lf 3408183)) (node (lf 100615985504407) (lf 1531963) (lf 108203214782563847118569510) (lf 3506533)) (node (lf 14966579351) (lf 14295867589) (lf 1657385143260479536) (lf 16912678936))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 22542605918217) (lf 118761551593620) (lf 3277079)) (node (lf 46730922074131) (lf 26941055115281) (lf 69825498701911) (lf 3547567)) (node (lf 720660063086346376) (lf 1423171020843745308) (lf 15638257833) (lf 3482023)) (node (lf 8264866511433774596240) (lf 14564253833) (lf 7986667575) (lf 102266124582956))) (node (node (lf 24740957888517) (lf 1400875) (lf 53332287348761) (lf 3522845)) (node (lf 117108257235091) (lf 1532087) (lf 12986944728738332016672) (lf 3227987)) (node (lf 120407194837147) (lf 1564735) (lf 7315742821) (lf 3408255)) (node (lf 24741763391493) (lf 1925339) (lf 14093884496544902529118) (lf 16644489270)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 1712335) (lf 3293443)) (node (lf 5435957261) (lf 90673421184014633310388236) (lf 104576584825608357357961242) (lf 3440941)) (node (lf 30238247673875) (lf 11437512784544570728486) (lf 129757943210180) (lf 3375457)) (node (lf 6375612447) (lf 581699) (lf 8523735087) (lf 2031623))) (node (node (node (lf 13221666949) (lf 123159530176596) (lf 13221666949) (lf 13221666949)) (lf 100616656707747) (lf 46734814781461) (lf 3211535)) (node (lf 1543675923) (lf 7449468971) (lf 139103053717709) (lf 3522871)) (node (lf 118209782210711) (lf 11585104751533025091610) (lf 1071984270166769830) (lf 3424615)) (node (lf 53328528793625) (lf 15369543813) (lf 1007735) (lf 16644276252))) (node (node (node (lf 92919001325701) (lf 17047683198) (lf 92919001325701) (lf 92919001325701)) (lf 89464347790445215167578120) (lf 103367511432038939215151174) (lf 3424537)) (node (lf 15944596496389) (lf 11215841098488869093392) (lf 122610245099679) (lf 3211591)) (node (lf 972865490711134344) (lf 103916399665309) (lf 16712016041) (lf 3391859)) (node (lf 10699552938607316860963) (lf 1044953874766020804) (lf 8523833435) (lf 117659287601196))) (node (node (lf 9887652997286160605188) (lf 58826892337187) (lf 14564384981) (lf 3178785)) (node (lf 86321931657349) (lf 1532051) (lf 6778806307) (lf 3473749)) (node (lf 981871590655615122) (lf 69823216672815) (lf 7315693613) (lf 3539327)) (node (lf 55528088969221) (lf 5167947789) (lf 14093884494345342271550) (lf 16912957498)))) (node (node (node (node (lf 2483134469) (lf 15436636262) (lf 2483134469) (lf 2483134469)) (lf 8412490009117514285188) (lf 1712209) (lf 3449251)) (node (lf 3288604689) (lf 97318390243469) (lf 1810525) (lf 3244337)) (node (lf 47832447000599) (lf 12819292327) (lf 1062977070777794724) (lf 3490145)) (node (lf 4228112407) (lf 1630403) (lf 7449976913) (lf 17046757502))) (node (node (node (lf 319495) (lf 16644751446) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 12544200349672429731860) (lf 3326223)) (node (lf 10403094675) (lf 11745452199) (lf 9298167940976811344076) (lf 3522875)) (node (lf 1253401) (lf 105015911211163) (lf 57731273498665) (lf 3359083)) (node (lf 53328528744465) (lf 12027664488512300269574) (lf 1007699) (lf 100066832859176))) (node (node (lf 10268844169) (lf 128104447402149) (lf 122060287959238) (lf 3195163)) (node (lf 46730922074117) (lf 106114751766697) (lf 53332690051105) (lf 3162443)) (node (lf 32437539397651) (lf 106115557138589) (lf 7449960547) (lf 3539315)) (node (lf 11476983971) (lf 1044953874766020744) (lf 16980484285) (lf 100067638165556))) (node (node (lf 95118293082253) (lf 10994736874783114616866) (lf 14564384921) (lf 3227943)) (node (lf 117108257235077) (lf 11363464596172608667668) (lf 1876069) (lf 3408215)) (node (lf 85837127537679366701088780) (lf 106115691405487) (lf 130307900350637) (lf 12080701492)) (node (lf 95119098552483) (lf 14027432133) (lf 16980582625) (lf 1572943))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29231ac6410149022e31e808a8c3b18d404546178c72022a013c61d004d000e30b80028c331864001486b869221aa46ac03d128d1a9607386a490fb0e6c4a543bb91aa0eea438c53f10e121d601d887c90bb11b44a746df8b9a21722cec47d11c5166624286de8557160415544fd873e242a11ac03f0469049601e8124846700fc1194431873210c220bc39b09f90eb61ca83ac87570e541d540538076014a028c03b00a10f0602083c0877f01041df4129807a04a2093c03d024d100620b840080cb010c0324425882e109209dc045027504f6022813c8273011409c44d9857e21d2124c0470491091e02382468497011c125441b8836136220ec41d0b31166e20e859a8ad310742ce43c5873e0f12160c2c10ad1223e022888e9333164c4cbc4f30a5526561e18530929f109c08f8458921b0f0c4a7463b8c76022a365c003121a192a1bdc6cb06f5183e307800280ab015413149938b5a16d42c882d5113d1afe36786be8d731db435c47558eda1d524c8c4c908bd263e0b3800104fd102e204840b0551263610682628383022c0e086350eca19da4c5c223062d26261e184648d971b2c045463b8e8a18ea200c4010849261e1d0841f077a0f6a4c2c3c308bd1a2e182868b04a910de2e084370a21260e09984609303109c21f4979877a25e24bfc035022125f624c845e92f70e141c1809292f30e841eb48c985ca23224bbc13302ad02ce02e80b292eb16ec21f44c7884e116a261c4c707ce130a48cc05b123125ce0898971899211822b4c569051525be10a851892db07fc14282a492d70184135460b8eca182c001496981c2039c0e0496780c609aa315c7610c55231608f81bb08b213ac380c8c50e0125961818881087d258e25d84508dd31ba41f1496188e203844ae495f83ea150c12e495d82961a8c181495b8ada178a4acc4770899255e23083cf08cd25561af830c92a7108c04d85b492a312342ab894f80c60f724a6c58f10c5252e27c84fb10c525262df843e928f046c08b8612919707d4182468b91961a2a4a2c11f0b9e0c624a1c5530a350b8e17182db01251a7616b869d011519760dd84f08caf1d8c32b46258c4a197231bc637011525060fa832d05ff0bfc351814a927f13cc294486790ce0c1a49ec13302a91886310868a8d131d8c3444883877a14d2371c6e307c51bce44186f2927704cc2314939891a174a49bc4df028924ae061892a926b14442e084409267215c30088109263152428c492f81c211020a6c14d04c51b960f7825c8c2b0f8c30a86e4925b0afc0ef828e925706ac0bc465b8e42196a494c3b70a35249e1a2887885570d6414382aa9227152448949258786151c29a49238b9a08b418b49218a7e08b412a491f895e114248ec0e106111bf63b686fc8d9718ec3a286ca9237154c48cc21504d1245e1d985470a35245610a83b90a35244e10185188ed71dac3b686a0922303fc22746df80b20ed41ee460d8c1a1b7c1f1490f8b26133c2fa490d8ece183a485c54f0789242621384588bef088c11f885109e6171429545f58bee16dc2fa49078bb20cd2482c8670601240e3f281f510951bd63b186f491ef0b7c47b49018b920dc418c48ff85ba0e4c161c2c304d523f61d9851691f7164c2d646e18786119a336c6e107c5188e311866c91f30dc440848f783fe098a47ac0fb0ca312ec226461b8ca20f8c30d86e891e7164c2d948d186fe2342478c4cf0be523be46d880691db18043d748a584d607641364733914a1cca475c5570ba523a6440844091cf220418348e58b0a1462334c7690cd1238e1e1846291c30b7c105826c91bf0ecc28d48dd8d560c1246dc5ff101d236611b826291af005446ac39d073e0f72469c30510ce1442206c2a5054e103404248d18702024a467c23b119b0e0c19248cb8c421a9a352c4a9030619ac30fc61f0d4a0c1a337c6250cdd1a663a7869891930b7404948c78e921ca63b48728844309b413581d904410eee1ef83dd07fe0eea462c61f0e35230e2138440918313cc40548bf878614d232fc7670cbd22ee45d86a4917b11a42e948bb8ec61a5a44cc8990de522e616f820b04c522de24280ef02a91a463b38690902b205400a48b5891a121441c472b8ec61caa459c213061922c63f088af8fce18043f248ad891a11fc41f46498eca1922455c5ef1153224c38b48a78226228418d48a58eda1d1a451c3710be522860a286ad8d5a1db4329489f81160f8c31b87670dc1227625a844c8e3f1c8438f489b890e174a44cc7690e31225e2d785ef112b224c3a347378ec61cda35bc6250d6d224e3b6876a91231cdc3b18770911f06ac0618138911b133c275488b8976178a444c7710d631d8c35848878ee222163b187008d57189435546a38d46220e3b4865491031be4354487f81de11323aac7550b8521f604580530c6a1d94313487b8dba18fe045861b0c7d21e60f6830090ef07ec180487583be092a439c1f506011be631186f890e3173427981f1045a143c295872710df1db4399486d8eda1ab2435c183030201bc0af815d0c27000c045860f0ece18da308c0030c261842434c50f10cf1a9c396c74f0e5921963b486f290c7000c1f186110ec21b8a430c61f0d49217e3b486a28d3b18d43b2869c83b7076c14583ed87da005242ec2310b2a14aa255c421095613c242dc3b30895) (ReplayFast.packedGroup 6 0x17643d984710b9220b43cb88210fb20d94129886d0d72224c48083170be617c408b8225099a1644038804f05aa06fc211806d04a2195432c885f014a0c141fd801f10c501c6266832b0b920c5c11289010236045c2ec878b00e60a8c0f98071068e06ec352425185aa108c03686550cb2217c385830504a216d2151c08b0c761a54331827f02ce0cea129c0e105f20cac3508305120607be2c285e2828320e43d6880d0c06210c2fd8857105a1e5c41087e506c20a8c03487b712b6009a039c4cd09a6227a036c04f037e052a034c4710bb21724195834901b606ec25487610b6e05143bd814a804f0b4419585d90f6611c42e4882d0f2e2084129886d1126240418b85f30be2045c11284cd0b22009c06480df0282050c0c7878b0c32019c21186e9014a129c38e84f0804f0cac480811708e201a43c581ef004d01a6168804f037e108c0a58659014a01b40348862804f0cac480811b0f1618fc02686e90842129c03983a5004e0ff2129c2d1065617643d985c9105a1e5c41082530192033c06f818f0312019c0ad86350d5e1aec19d827504f2186430884dc8c6b0cac480878b0282050c211863489bb1acc35887710be6133426986e90c2e108402781bf0149094e3a3865305a20cac2ec87b308e21724416882109ba07bc0f28815037e1e2c46a86b10ed21dc412985f309c216d226ec32b0bb21ecc23885c9105a1e5c41084dd10961e243bb86b7128a248c18b883f10a2088c49247898e8e1a1432985c9065620b441085f30be2133c2c68593107e21443e9825504ba16d4112804d09c22052151c80d0fca0d8415185e28ec312a40dd832b0f6611c42e486530de21c5c3c484ab09d613c435884cd0ee217c42c884d30846227a151c7d9101a17ec42b85d90b92180c421832b105a1e5c410856d0b0a212c151876110da224c4a28923120217cc41f88510226132437047618376036c19585d90f6611c432986f10e2e13740a5814503d207dc027876085471f643f282a30f6d2056195814b028a013c46a44dd8e8e1c9c37886850a860cac2ec87b308e2172440a85150a1e1ac41d185c10ee210fc2f984a109a613744c945618ac21e5240cc27509f6075a40bc2cf00d60a6a3c4c47109b60cac0dd8788902b0cac2a18515072a0ea43c5804f05aa09723e1c42b087d15862b087c28ffb18042fc88108fdb004c00880090e711f0e19586010efe17e440885c90bb21f0c35887710be617c4267858d0b261f8e402880b0786152c29847d38a7626522b0c6010bf223e224ac5d90d5e1ac435d8771066e241c2f985f1092a15844c747c3928a248c48088050ebe202a3d9c5c90452165c3cfc317111217c23cac6010f450a8e17583690f260c340c782a30bc51e4e08180f10e811e4607083028f1f086428d40c78312031c17587428f1b108444f478b86e2172419589010ef20c5a387c01300221c3a3c4c0db02960514026804f0f1212a42788445081e0e543bc8975062d1e2640c882b108e1d743bcc2290ef11e0e00980110e811dfe30085ff100d16de329865510da1ae433483170b6e060c112806b10d51df613986128ef7013c026886d0d720c5c2db8779844a23522cec59d10151db62bb88708ed3051c35689008ecf1ad4382845a8ecb0b442da47638d121d2a3b0c0db095213c4222840f072a23523afc1130b391d762e483168b6f08a413983170b6e0cd23adc1ab018604f23acc2df07251d5e18c830310be1aba205c2f705ea0faa204c40908160aa420384508813102420284508e9f0bd41ce84508e9b00cc042428590020a1c0048801050a0a1c00887388e8b173c42e40158f2200523a1c79d0e851d063cc87408e7f1e0c39f47398f0e1ce2392c77f0e491c863c688148e2b1e3c39047118f2a1c52387c7790e211c363c9870e8db71e7c38646cd8ef61b6a27ec77d0d99106620c84fc87e31e2c1f8439f80920e7a26cc04709b10f1620c83c4878310441e043bf88220efa1e0c39707810efe1cb83be87e31e241f8401380260fc2004c00907e1004600883f0802b206c00a4743904e00523a0c82300291cfe3f680148e731ff400a47258fc60052390c81700291c5640f80148e231ecc00a470f903a0052386c82900291b6e3e180148d9b1f4c00a43eb87d600521cfc39f00290f961f28014873b0e7400a46198d9a1862364c6cd0d911a0e36686828ccb1b3433246338d9a18ca316c6cd0c590f8e38a83e281171c5404540038e2a000a36cc7150db518c63a2863088631d84218467f8ec219fa326c7610c991b4e3b086d88cdb1d9c336460f8ece183a367c7670da518763b2861c8cf71d9433d41a58d9e0692347c6cf0d1d1a6e367869a8dcf1d8c37340278ec6009a33cc7690cf119ce3b486728c8b1da432246398ed218e235dc7690d75191e390864681771c8405d47058e421c12321c74f0c8502963a780a48e171d3c3a646ef8e9e1ce233ac76d0ce9125e3b6849683af1db40eb463d8eda18f22e1c75b0b851bb63ae85c28dd71d7c2e146e78eb2170a33cc7570b85158e3a185628ceb1cfc2b146738e82158a20bc725082d125e38584968ce31c4424b46478e1e125a322c70d092d10c6377843087fb1bac1fe46438dda0ff21f1c6e707c5075e33c81d6834b19d40d246418ce6069231ec671034902ee32380ba8c73191405d40a58c86)) (q (ReplayFast.packedGroup 6 0x1b44b086830dc62104479847d069e214a493c83b0f5e11c43f887f70fce0384196879d106620c4412856d028221344c98791124e0c141a387db03c61ee42c3857f13360e4c1c1897b00fe0a940c7818b133b0a3c05f8007021d266e15082e3031e062c05f816f0012043a4c9c47101c20cb441888250f361a8435486ab1126196c37c806d0dd71a0c35288408d0725842ec84270b8e1d7c267843f0dd617bc1ba8373094e157c44f414183ea150c182868b0d521a9c37c872d0e16258449a89870a1e16bc1d186e309e613dc2cb867f0469045600f81410fea252c08a461b8b2617142f741158fca1eb441c80e1065a20b43cb8821101a180c42184710d060d0c1b2836706061f643db86a905a206ec254865b0c461be438f84ab028a060421f896102ba057c2138115025215c430d4683901a180c42185fb0d06215a4c7c1ab0315261e2b784f50a1d258621484a1087d253e2c8856f0b5d1a0e41c87ad08e217643f280e1065a20b43cb88210bc615b44a7884b1206150c18286a10d521a9c449865b0df21cb403689350a1e0e8c2dc85c109e613d427b843f09421ba43418961059a01cc31f897586ea17ca4b0c3050d4e1c2c2d7868b057608d24a7c56d10721eb423885d90fca0384196882f105a1e5c410878b0b0a160c3ec802703da0d141688927091e1a8435486a7022a1ae432d86f90d321edc036829b052a019c13a8273031e062c0ad80bf066e043c1ba80170c3a185c31786110856094a4a5c2e70fdd251e1d885470a2d225e2a08593112d24de12a82230a65249644a85ae9053012c0a5478b8afa178a0a0c1410c02200a0a0c79502821e2a08ac1ed065a247435386990d52205c14d829500ea01bc070827504e609e437186e90c2218fc215815f022a02ea3f6c8010fd91c3e2a5880a87ef0024387403b807a00ec0a34253925e00841fb807882831804070832d0efe1ff43c287fb0ffe1fcc23885d904a60b3416a81410a76154440481f5060a1a8435486a711261be439689350746152c40584f30b26171441448f186da178a3bdc77b08c50506300825305a21f4416a82cd0ffa17643bf84710ffe1fec3c280e1065a23c440481f50a860c1435086a90d4e1bf444986f90e5a24d41d48141100a109c2e384cf0ebe11643aa8375023213dc30948f389e6164c2e2882691e31dfc3008847124a1ec421381bb11e22012129c7fd0bb21dfc23886010ffe1fec3c280e1065a094c29d8551101207d4182868b0d421aa435388930cb61be4396806d126a0e8c2a5880b09e6164c2e2822b1053143c2f7856f00e5094e3fe85d90efe11c430087ff0ff61e14070832d04a620240fa8543060a1a8435486a71126196c37c86210e5a1c2c036895f126a012c1d083a31052201421385c70ebe1d5421f837306ea13d4250889e905311f41ee83e10786107c479880a84a71dfc23887fd0c020cb41298805084e171c2678829124a1f441a2892712c21a84354804b0dfa1be438f8457125e261c27749258efe180419681ef108e0d0c3d8879111021da2414c77f0ffa133c2e384270bb211c4300832d03761ec442387d1124e1a8441486fd1126202c485c4570bde23e61de858d0a61211e1b681ee84a71ff42ec877f0c021ffc3fd878501c20cb442388f10fa20d1449389610d421a9c02788930e160e9440585410b26171403885af0bde0dcc2b8825291e31dfc238860101c20cb40f7834306da1e443d886a9095221c632d871f08fa21ae0a2897309d5211e3fe85d90efe180419688470606249c1a1885d83de1f42423c82910570e9440548298d4e1c2c35088930a82164c2e285b309c217ba413c6d3077e0c1429488238dde1a9a40fc4f30a7e143a40ec1f10a1d206e38f84ea8fa71bf4329478b8c02007c3f5878985ce22c23c1c8c70b5d1dee09b841b08bd1da623880db095210fa3b0c2d10fa11d7e2ec83fa8e3b151428c46c18bb201c2352c5510281198e2988535058a166a31ac367031d16de2f78561910e115a26ec4a1094e1ba224ac58d0b5d0ff62c8866c87f7171c47843a588fa0d3e2a585d280e317142c985f0803f007c41d87af00e21fda063c6170da60f02052c11f084e11c435086a90dfa196c37c8745126e10fa038c855101e17f43028845014a22c4063835f00e2036c3dc40a590b20cac41888250f360294357834f10be249a052c371065602921a7c0e106560dc42ec87b308e2172435786b510da1ac442f86bb10ca196c3b08771060a01b42f985f103ce07cc26984cd0b22205415184df0f85031e42a88b100e2032406d830d0f72031c128c031031d01c6407832b0bfa21641b885d90f66181442284710b9201c412880a484a715e4039425185a220c4412879b0d661ad4358870b0cb61dc403685f30be2133c2c8884100e615e421085b50a76050623e85d280e3203c30288450bfa21641b8832b106220943cd8071014b2514491890110821d7c429407186560dc42ec87b308e2172435a886d0d62196c3b0877100da17cc269861d011618ec36086950cc60d3c24a401f803e1fcc30087f480d3152c299401f8ac2203400f83710bf6215a013c0090f05007e3d6832b105a1e5c41c8821101a17ec3018857108617242ec84710f660504070801f00d2249c3db86a10d520d9c01388930cb615c42bc85f300da01ca00fc0e10656) (q (ReplayFast.packedGroup 6 0x1452539c1cb0386024a04ec09b013a16d2538c09d013213ba537ca170fe929b623c85d294d711e42264659837e0b540a485b50e161962309c229044a184a534c24f028d04e60d7813894cf21b4437831b0a5a299608983bd08c522a62f988a909d5298e24c841a924b24942f84a618ede1ca42864a5f828e033c06f860e94bb01c42c989248f3f172429a8531044616343cf4a5b9126280252cc5530ba5295e432843c94ab15142e94a5389a2132c44f4a518a8607d412a4a4f87421142526c5571497120c2e94a498b2e164444f4a47805200d41344a45805a00e4134428f841a020415682a50ace0a3a4ccc47d11d50496448852e816f02dc092493f8a7a17142c9893e910f14f44cc445d9402221c22e4a17942e1fda450c8a10631290e231845f035e02f409c4a2f8d6a1ac43828771145d226644c84ea948311f41e240798c3a18bc03c4a3f913210f251bc5d5146d28f62cb85f49477109c22b49278ade249a51cc59300e217d42ea8072946f175c44f4a3581fe113c0168154946712bc2264a318bae17ba488c3b512211e36211878c903f07d440f4a2f88b216fc1fd4a2d877a1172515c0e1014a1e42512ca250b6528a62bb85ae944f219421f4a258e6614a2511c5bf1401000e001834c8d5b0c6c3568146944312a4213843f08ae219437f4a1f8e0a1aa23abc0e10ead206e070881a943b0ee401a851e943711643e9814493d715041168593063627ac2954a198376051250bc6010fe52856103821b07d9283e22782ed05d6283a509c477089d2846242844e941f0ee41ce4a0d91020c0a505c47908bd282636b83be83bf0afc0ef48d383fa0c1200ec01b003a234a4fec94513fa1d120efc1df0515167e2cf8605101d25361d083d890370cb40fa881b0b82234e4748304914f0efc36986e2903707d4469459f8b3e206c3f885570f960cb417387e68e5f14ac294822b10f5167e504853b108a17442a8884d0a96214c0dd84710952036c39787690dea1c6c27584c90df618940a2811309e2052c37b872d0de221bc3ce859f0b961184420459f883e012c2cf83a107b211841e2459f89e61444286824f0b3e14aa397c4f308e220c4412879b0b7610a42158427108221ac39d872f114e144428681f703d215d42b78862914f13cc1d483a3114e0efc36b860f03d22692453c52d0a52089c4a6486b8cb61c7c435481b90361544426481b81b621140dd84a90ba2282c238853b10621e6c2ab87cb0a96214c27985cd045a28344fa8841114e08b42e684f308c611841de84c90a5a206c39d4a0d845a173437886fb10de189436f852d028a270408f811b10f721ec1df4a0b865628262ab87ca93d71bbc35940c5818a04f206bc04d01ae052a2b9c57313d5281e216842f10c5281617882f30739280e2f788950b59195e32b871a9403171c26785ee9217171c37e8893121527fe19589f28ccb14d42988247858a091a2aec50d0b8210f20b3c33701720cd419b855d02ce199437449fd8e0a1ad2455c8ab09d127ee09a88e2918711b446149f986561faa4fbc2ed05d61d024fac46d130127ce1b8875f111225124f8c3711246222436049ef82c226ca4f6c42b088127ae27a881c93d3064c0d084ea8e43040c078872093cf13dc33c49e5885619e24f1c6e309ee18424d3c66d137e269c44f4243848614ca4f0c3710be1277e2c885f093bb066419b49db8296111402683ac93b3103c20a85ac937b13dc4de49d78a8e146201dc03b136e227a2c7c58f0a51275637e845a93a7274430886e5809a1b924e8c1e5044a09523bcc3170ef20c624e7c04d03ee09724e6c25d03a6096a4e5c23504b526964c389a50aea19b24e4c5750ade142c37486190856033c22049c79066004c00480110e85271626485f293870e8428e49c1809e06e40a549bf86f20ddc31b49bd83d2143a4ddc1bd09e10ff62da83fd084618da4dcc4a109d50dae1b0836b0f611b1e16682b9057a095428585ae8007000c36349b58842129c27443f5887e0fd422044978852058425289b5092d26de1cc8395088125d62ec819712ea05124dac429092210fa4d9c4290942133424b49b1884e10ac365812892eb17640d08974935f187431b86d10c1e10ac21f844107ea0eb20cbc195032e17ca4d6c415082617ba4d5c5d909a625d21fec5b50b5e10841fe49a98bb20dcc4d3c5970be126964c38515074619b24d1c7cb02821f224d0c58d0a65267e3738770933b040c4c9c2170619249e2ba86e2828318043e041158b9617642c985b6803f007c08a88550fe20b9c0a048f3874a21020a0c1410dd72164341c5fd101d050640787f70fce1ebc41d80e1065a1fc43ce88330c0a21140a082c905a20b3416a87db0d0621343758791060a0d0c1a381e307261ee41c1897b00fe0ab4152818f031615fc4ce46eb88e2038441888250f361a8435486ab11261be43754683908a11c4070832d106220943cd81f50a860c1435086a90d4e1aac449865b0df21cb43418961126a261c42083a30dc61ba423e88f30c7e214c0db83c3028a044c23141418c0a21143fb87e70f5e20ec070832d0282249c426834313260c0a493c605108a1fdc3f387af107603841968927028221344c9830503c6266e2a8851882831814422847101c20cb441888250f3607d42a18141060a15d42b786a10d521aac449865b0df2) (ReplayFast.packedGroup 6 0x21ee44987f58bde1764233c2ef0fe911764178799047e153c45f883f08de11744bd806105ca09aa22ec5c7064a044c17785350a661fd41de858d0bb2117203ec82d0f2e133c269883f00fa119c4c687d910f622fc428487b8b2614f451188c70e4e1cac211886f0e9624fc578887a88cf133c41f84c9044608fc11b88510b8a164c29e87ab0e6a21bc394874714b616bc0f182c912ae1d0402d826d06462bd42334957826a280c4ab8461079a09b203ec4cf107e132441787990ada15dc42a87d906ca263411b807d15ef0bcc3a0407d80b608ec16f820d04da0ab403e8093026e2b8457ac3cd08c1263616f82f305e21d0402d898c95e72b4c3f248bf847e153c45f48a7899e133445349198aaa2462578c577059616ba577c3b315db155428b4aeb87721472574c5490a692b9e19687e495cb0114024846295c71cdc3b886c08a1707ac2854ae18646119a463c5771446231c47d4adf847e14d256ec80915b718044264ad990162b56300885295a72b14458832d027e2a74567c6010f952b1609f8014944707ec2bb8a5a8f7f1efc3f3c7e506521fba3dfc13f144618043f347bd8f7e1f7c19587bc8f7f0ca419687be8fcf220c3f34ac3806e146a501c13508cd268601c845091072b0c3d7486786da1f42422c02d04c500362bb81fb10ce296a005c2f3027500160058005001a1ce2399c265005609aa375c20d04d9005600a87fd002a1baa021c7330b5d005600a80428eff1f9c373c6010fc1005641a8329002a1b9a38ac8ef0c0b181442246e78efe23b45114015802a17645674015906a1dfc00a8a23158a010e3bf88b0802b1dfc02180150fc1045602d83b707b5005600a88350e2a010c5678a4d100626644028427099e171c23885570dce2024441880b0b260454500876f0ee6219433c870b125e148c1d085af0ada145a441c23f1342220a373ca4d100626644028427099e11c42ab8a030de224bc1d486e69407171c3aa84f31216202a373c7ff0ff6293440184710aae266440284cf084e1b9c405823f1526163444146e7884e171c07084710b2628043b7877110ca19e449783f512c213cc37340438e2a20d43bf8acf15a6280c56a8042954301fc0c540438aae2a84021826495ab155c02d804304d9280e30082df14062b5456bc7e7068a1f6a501c60114052b5623885570fce1f6c07089991082109c2678ad5060e1a84449890b1402164c4294ad583c607ec494884c95a71804568ca4d10752b3e1778a1695630e8420f804b07b52a863008ab08187030c55047158e2a011a422c60110891c562ab87149107171c44185b6959b19e43b78a008dcf0eb4368860d09f21b9a565c05b042a09b255dc40308491dfe3bf8834955b08041088aa88eff0b9c3bf8aac92ab17e440747a782061ed23bfc9991576172452688eb0f4e2afc24480470efe2b2c420880f099e231417682eb0f721d0c0818954959717243008805099e23141b587b1061a2b2617682eb02061ce2462c42711892b1e1b8875e95771fac476c6010fe11ed6108830c879f1ff44074015957600541648043955a155c0218999100a171c1e7880b0b261ed413588a5044623b40f18215041a202456387d08f6b00ac17888ec879f155c2e9823f04d60f3c3da40438aae180430280470086214c11f826b0056280e1788aae8087155c02185930b8a14842ab82f105e60bbc2e989990e86285c52088410072016c10a820d0bb20f6c267884d0fb6107c29e857714052b1e3d585770e6a1ca452d4abb957622c441a8abb14462b163008ac386521fc2560c6010e852afe401860110752af61b886c0957700543bfc77f04220804559477f842208043008aa8808f1dfc42240438086011c1354ab98e2e2ade37e8908956b17244df863709a617ca52dc4f30a7a143a45ec8a5049520f62c2851e802b005441a473f8b8a221a388ca5b0de1005641e8557059209b402d8265155a174c1e984890e2226641e780148e23155c38882c904ca09b402d8a23046e23b238ac4890ba51c462ab82c904da016c55a8264802b1794023822305ce0784176851b002a0fb438a870d0e7e198c2e3811f117a1c4255ac60115620784559c2ed0e852ac63f383290fe208dc557c2f30e852ab63418aab9022180442c46838bf21a0a554c2ed0e71288e55487ea91db0bcc39c48c58952231245ec4cf0b261eac39d87370e0a1dc45118458907b155c45e483786e20c7241ac8ed0f451eae279853d0a551e9e3d3860510061e8c3d4c46d10091e9e3d387a9106e11bc41a47a988e211b441e47a78f4e1eac23587a895531f8419487a2954f155c552c06304d92a8e030826c8b4f1e342d38674954306ac09d489d81f61214229447588ea227254fc1530052055a54ec7c115370cb43d14a998f822a5e19387ea952b0bc41cf4a93847e153429947b5847e153429a43f78f6a0fda51fca3f09d12a462a685d2951f16fc2f74a8d905e15f42c180269517153c1e18536938b16fc4e2849c95130d2419b4a6994d20c6a066c1f5019a0c12543c441150b1704286450b8a16272421484409507128c26684ea93c713d44f14a818b2614aa53fc2e505ba25ec0498a7d825e0c9245bc12b116d29ee099847b08c5182e22680c906090eae30586d1075529e60ac81a702a919fe33f861685670acc157852a94ef07ac3084a7583ea)))) (q (q (ReplayFast.packedGroup 6 0x20324aac0f701d61d020e3c9551469017e02f81c702b12d3640885c90fd528d651a880c969704cc2994a35946a202c2e28810946b0e9440285c7102114ce53d8a3515290f3611f82f10799106629c84190a6517de07985f6969316040134b47896612f40134b458afa1472399c23f0a6a1ccc54a4ae9889a0f24228433b867609bc152482f847e2a5457443f788660fdc4174b43831206340d380a903a12a561798a9496830fc4008801307392cfe42b8aab8bf62152022caab008a215259dc4b10972009a022c0451556215c2fd8b3a967b0ed42294b3b901a2aae341804515552ce625b87ec9193127c27641398272117a400c801119115fe400857e94ff200453f4a73900229ca004c80100110046400801085c7200417140139002004a4bdc80112f5234640088d081272004049486990d20c0259bc7eb0b9e201259ac4b30fd905e60c3818f093605e2599c7b10b730d1c53740458b8e16e441f85c90fde17144288045117e1f22598c44b006e1132596c4af096e009a2dccb2d0b7211f4597c5c710812cb62dc847d0b8e2c9e3008804964b00dc019818c8b7317142dc8ad8949f02b4058826a8b730114548814182821f2a022cb250b8e16e42e485c50bca011223ac0c9149d011642a84330fde20fc4288477008a12d423a844a964b16e42e28ad595b2152c525485b88ee216a479c36503dd16e62e285b9164a2b5459285b90b8e18044794b258b72171c2e2887b90160e9440245b9865a171c2e285e50b762034428883f1072038442a8b27108611c443d87d903da0c1435486a70df21cb43b48af70f6e127c1b38b2d109616e45924b2d8f160f0c2a3866290f721542e2885105f221ec406883910aa0d94593884308e2038419685bb060a1aa437c8af7093e2cb40f7884a965b20e4593884308e216ec070832d060a1aa437c8af7093e1a9c39688550b72150c4ad850e9657150c2874b2990862c9e42a860310192c962bb8543103921ee0f189030b0a275a24cc2ef0fdd11d623a803713f621ea022c851107e1fbc41c88e30786011422f877b0932112c22680371409271e41c87b7097621521f9c4eb07e613ba417c83b0f7212e425889c687ef12ec25784b707ed2006400882e945f153444d4833899e28ba400c8010c0220ca591c72914452c861ac85e29377108c4dd4b1f8d920d3258ec6190db92c6e0e48758910f08b44434879869621e233fc1c9072508d633f8234963316fc30d4b1794a226f411a4a0f8202121c5074b1583da0c22589c0510c56185a588c20d005e0ab2587c20b06192c360fa832704b12c2e193892296130c9c43c47838aee288c29e8782960f067c0a24ad395a6296a582c22d0d152c0e4c3861496030c9c3f74aff8ede17c2351c6a302892a5e54b87e095fb150c569881e88b7109c08f845a95f721bc449893f0c360ef44c849739102232a424c9730be51b2e07087ac816f03a406a86cb016d1f1e1f083d90a960f122bfc57f0b0e004a3e2c7c50a86150442447c58f8a14f43e3475d86e21d7257cc6a30611142e07088d30a160c1257bc0e1087d2bd606787c295e70b54166807295e319f411a4ae78c021fba1bfc37f06812b4e2c9878291db23b43f74acb82e6062a327c5f3057a17ba31dc283054907ce31d864f0251079e0f981e70c212a8e17682eb0f4e1d0a534c205042e1d0a515c53f09e6173411688cb104614b24dbc4a901ce109c2358964936305cc24e440f8b92103a32cc04f0cb123162e788c48eaf0ca43ab48a7872e229a4d7c329145526b61cc89b090e70c9c43949a7936e26ba207c9ad134d0e0e20783828cb3108c32c4a53865629a24e9c32b13a51de619587788d8f150c36349c58b762712462c4711189292620a8a488f1b103c3c648a186522282520c41314a5184e01f861293d717244f5401d81d2007244bc5c5112d125e2ed84968b6f171c2db4073882601ca453c413114d0eae1ca83aa851f001c1474a078732281a4d8c03d1361033619680cc91970c9c46549ef8bb627ba3a7c2f70e9d04562aa811493fb155456548378b9220da4d9c5d713651d3657387c88e43041c3904027905e009a024c0491481101e203874c8833012420c43c580920f122c7c4290856186436e86e9077e163a379c6f30ed11efe05e8156827b29e409e45a78d4e1cb451145678766113a233c11f08de286222ec08d00ba04f40ab43838b52169a03ec4cf13f901563df8ad308ce2b4c57987bf15ce1f2403e884b0f32203426d838300aa11741e28567131b08541018af68acf155420e856712af0bc457b45678aaa0edc08a8abb0a3d0f3648c8af680ab2b4c57987bf15ce1f2403e884b101a136c45f8055046e0f342aa82f312521d0220ec2e515450e0e5798ad30f7e2b9c3e4807d1096203426d84cf107e22fc02a823707060f3610a8af687072b4c57387c90f7e136c579880d00fa212c267883f117e01542648ae1064611841e483cd0a350b1e546885480ab0cbc2f282f100a90a362c282ac80ab0bcc41787990e82085402a897b064a04dc049841d051901561728054851b085416e8383058e098c016851d0ace0a342c28606883b08542b4841d05ba1594131802d0a3921ee17887408feb03cc17885f7820a1d0203ec80d00fa117442885930a7a171443d872714461f6442885c5131a17dc39b87710fe9) (q (ReplayFast.packedGroup 6 0x20143e087eb0b86054406480ef01fe1ce417a87f316661d7c3bb86ab10e60c2440481e3122d05463e08a9911ea20142b0880903ea05443f98b33156e1d7a2e1c80511f2202a2b0ca990f821fac232880b0a8a0ecc47e85dd08a500b60f3893b0fd62cfc016834f86e205443f9425185ea1ce20a8c2f512220bdc39c402d8f8224ec59f81e7101a094454b87e111ea1fac01680c901de03fc39c82f50fe62ccc2ec80330d4221cc184880903c607b43e8858502a100b63e0893b167e079c4068251152e1f8447a87eb089e00b43f98b330bb200cc3508873076620220a8c71d08ca202a019c86d1126212418c402d94d612bc25b87ed1276094454b87e111ea1ec401686a105ea21e43e8844f05ee00cc39c402d889e24ec3f5886d0632044c17a846105ee106c39c81a9005a0542128cae5020229ac22785e1061a0bb401c82eb073900ce01980390555079e304880303ce201423584cf101a0d3c49d87eb06e21fcc17487e10f822a5c1bb8379167e04fc2e1880b04a220242b080e712e626022b0c54303ea0de41bb83710fe6170c23587850ff61ffc3d8835b0ac2127c25384a10bc615b45bd86ff0e9210441fe82d5018d158623584cf06ee0de42b08b1d0dfa1c8c48484110d1e0c4c06382d504a90946401880508d624ec17487e10bd60ef451087b106b60bdc12882f5073d17ae2a281d90cc615f438e45c388d6133c3c287fb0ffe08b42a0852b0d421bc438b87270e8e15844c089b5093e12843d88b7506b620242f181ef0ada1d841fe41e7900620341a7893b0fd60dc43f982e90fc21f040f385eb074a202c2a086a5101207d444384f30e7a1cd437785c30d561ca421b88ca83cf1154401880d069e24ec3f583710fe60ba43f087c1152e0ddc1bc882b024b1e143fd87ff045a164c2a0852b0d421c5c3a3812511f616cc2b6876105aa0d6417a86170c3a19dc0f389691191079e3c287fb060a232c0f181e7101202d42a887390d630edc28f41258b26108c2108617146e1b4c30d83bf0249158638b86f10d4213a458e842316de185a295c5930a550d3e1a7860888cb22245bb434f901a200c3e0893b0fd62cfc35885610fc20d3c26788050ba60ba429d87f310561324116859315761b0441b877302261bbc23283bd0a5d0d3e49d87eb124620141a7846b09521e143fd880b121e1dd43b987050e3e1bbc48484eb110e048c0de88090aa225e2491c5d305d21fcc2ec85f30ee61bbc2a586a51016221c40448f9921e1ddc35b89228d6320343e08b3f0f6215843f080f906d60ba418682ed0fe60bac2ec85d30e7214ec10b821d0fa21d8440485770a9629744054561901a24ec5bf8b7d100a1fac54c88030f822ddc405854b084e11ac2b08223062e1ad435887050ee2104447c85f48ac3152c03485350b1a0ef42b085f496fb24ec4068b7d16ff2a643e087eb099e2014444882a96fb1fac3e08a9916ee20aa5b1ca49146e17c24bcc427136a13a420f8b630ede1dd44328705087a25e42084b638bea17cc2eb8a488f8703543e1499381fa264a444cabb12451d762ec875d111217ca55dc6b10ee21acc377822d0a822d8c03847c78a9624e2128c54501ee0edc02c85170f8e146c2ee8abb015e09425bdc85f0e522dd25bbcb7712452de61ad81ef096612f4040821b055600225bbc5930d621dc42fa4b178a8615dc5118b168cc310ac4b240978952039c5b7843f0cc2185c21581bd02d613c404b817e932f08b44cb4b7583ea232c06a80e90876278c2884b73877600e41ee4b6d8bb229ba0fbc1f716d92dc6104821d0e812dbe0738305087e10ac0f34b5f81ce0c0a58ec4eb16be13a2123cb1d0781076629a853103b2091a5b6c3a90a2124ee49d881096d707ec184494d883e253249dcb3f127623ac4064b4b88d620e2295c86f112614ac2de861a96332c6422c4acd81fe1d0249dc93b100d21a62de886892770b9c304880d167e174c2a58b3f101a24ec5a58805099e174c29d87e10f82202c2a8880903ea13cc17787f30bb2186c3bb876f0d561ca452d8a230a2215b43e883a1089e23c40648b33060d24ee4068b3f0ba6200c17787f30bb2152c59f85d31016164c2a8880909e624ec4028427159924ee099893b12e30ef449f87370ee225c430d48c98ada16a446485e296d31be43ba4b39895e2ce25aec19f08b10b3e1678b5c96cf133c22c48f1897623c24dcc4cd13712d9654a893a9443039c5104b638b7a179c2954aff8cf22bfa5b0c85f06052d7e05081c096bb29c412e4b5b8b0a14725acc4cf1081260625480e713012d56402889316aa2d5e2ec82ef0fe52d56267823f0bde163420c46818db21a02208c4cf1475031e20880c681db03b407e8740967f12344064ab78eee1aac18049dd82262ada48cc8810611214e10082110e81059e4ee8166905f08fc48c882e846b00fc11a41c7965e091446640758af201d414d404590a6071c02288510b8a2cfa022c853038e2aac0224b53847e29fc13543b987722d4610d851c808b214c02287ad10ae171c41f847f10a6071c02287ad10ae17243f785c7107e04cc5a8838b153e255a5a8c799064a255c1228a9f165f07340e2809290a7071c2fe8601165e21642e28852965f071c1d285fd0c022cbc42c4b47968e1eda5a7c21504061d02472c20f11c928d60a981590262017404941c7838e) (ReplayFast.packedGroup 6 0x1ec424f8003024a1fcc1a2885c824b1e2c403836f005a11943d180e10bc607bc2c187ed02e60d0417782f505820c144d887eb099202941bc8377024a1f8a05ac003005a02d2151c35b054502d64038803016a16743e040b189d6133c058459d88ca1e8c40680e1060a1aa437c841393ea02c2129c34305461fcc1a287d1041e07bc12984bc8547154c17b82f50e72212410a84bd0eae178a05ac8030f46201c23282a3016a202200bc4eb099e005a151c0e108e2204c32a806d0e921a1c2a1881b0d8e2374406847101c21e143fd87ff12c20c144fa86a90d4e2014396847d134a21ac0db8636816b200c40687a301c223743d189f5002f1a944024003805a201c23280170f46200c40680030826127c25487b100ee1f0405a87f30f221a8443688930b3902d63e0841309521ec424f81e301c20d6c17a85e30ada1d5c40481eb03fa07ec3e888890b021fb41518a0d01690a8e151850784f61dda05ac1fb0fa207f40f584a90f620d6c23880e10f0a1fec3ff85bf0baa0c0c49784dd0d4e142431686190e1602d439c808111d206c44ae895300a501de0f6886700ed104e0708b610ede21ec37d827b8d561e42001c80d100e00b4232801710061e8c1a18003093e01dc3e0827b0fe617641a287d103de20240f581fd05461dbc43287c10bb207ac0fe82a30ede128425384710f0a1fec3ff82d713c619e421380b085af27942838412854711c407087850ff61ffc2f8893b0be616443f584df09ba228408b861884f7201c00184a90f621284253849f0686078c3c287fb0ffe0cbc2f182f50eae20240f581fd03f60d3436186c50c22185421585d509ea164457f407783ea07b442e88088007201c01684650f4611c43c287fb0ffe18cc3e080030fe617641a2834700ee1bc437a886d0d72224c38d89ab135217c449d85f30b221fac266878d12020c5c08b84f103a606fc15140778fa217643e081e308e203843c287fb0ffe258421f844515ea27d443d85c107420094402876f0eea1dcc3858077101207ac4e483a30a12186430886e90d3e11f42c88673129e21ac13d81bf05ad01de2a9883c800700b43d1880708ca18cc3e0847101c21e143fd87ff00061bc437d86f51126189438d80770f6206ec541814b09e212ac00d84231122014c2ea860d0c4d01de37c832f0686201c0f187850ff61ffc01687a302f60bd433085e30ada1d5c40481eb03fa07ec3e8834d1112160436186c50d921fb4308863100ee123c21586e90baa13d437640778dea1c6c37b847108420e8c2788643037e01da3abc5530afa160c3f6817305ee1ce4592851a8cc3078c25e8253101207ec3e882ab05ee020439c42538aa61982001c02d0f46201c23286330f8211c4070844515ea27d41d08025100a21ec3ba800304a61ec2001c32f0f0a1fec0bd8757101207ac0fd80028eaf078c4a1463383c611c407087850ffe07d40f688090fa2161438e880b0c66270c22244bd897a2cd2319c5930a821bc437d886f1126189448780710bea01b42de84d30e5d11963d182f900a9005e4018465002d094e0dd8870802f094c3e08807005a1e8c070880d123a1aa435088930df221ec25487b1094e127c23889610d4e1cb443687fb0ffe16743f9835b0bc60bd42b682ef0fd61d5c4d78113002e20122cec5d90ebe24ec40287eb131625e2129c807005a1e8c070880d123a1aa435088930df221ec25487b1094e127c23889610d4e1cb434c865b0f0a1fec3ff806d112216f42df85d90baa1fcc26e835b0bc618cc2b68253165620242c287d10ec20a6a232c80308ca1f0440689690d421aa4353886d11261be439689730fd600b43d183190226201c070880d10f612a43d884a7093e11c44b083430ff61ffc03e8317100a088c4bc87f30bc60bd42b680178b3a20243c585830fda05cc4e2849d125e132400b85f30da21754306459d94b6167200bc2f70e72005c1d649798bb21b042f8880b0b1a2a2a4b9c89316ae24ea4b7c80b13322d5243dc47110f525a601687a301c20c1249dc5f100e21634549880a88cb200c49d8464912317c444885f290f710fc4fa85bf100a17cc038847d099226144054465805a1e8c403880d0fd601f4232887a927700b43d18807101a038417787f3060a1a8444986c10ebe21ea491c7d106861fec3ff849f0952129c0f7834d10121b142a18b02829329c40a4443188621d52000c471134e000409484cf11860fcc1d648dd91ba1bea47cc581050e0a9a47acb7907d923a62598aca91931b8c2c88672917b0e8c222489b894e1084278489189a62922444c4bd10f316242f1481390be0c123d2c60f0c52014a367c6cf07590e661cc8395102624bc3d2402d805a2042439c1ff0472099a424c57d12dd1e0e2a4851a8cef16041ac828705560a9c170808481632664402402d967e00b4406893b152219dc1e280630aae25441ef83ff084a023c05888bd149d19de0168999101919862be85188c77074c119461d81d20ea447485608bd703a41d48561110211122e1c0d50cc1158607488d2882b0bac076830d05da214a209c0d513d90d3e20a84130be9079e2c9878282a30b6431d402d900e18240f3880d0f822cfc016880502a21f841a7854b11350d3e49d87eb05d21fcc1b88101089e202c1d98809121e22444434151805a203449d87eb03ce2cfc1a78a9911ea))) (q (ReplayFast.packedGroup 6 0x13245058461077a0f0c05e880b127e20242a886090ef6177420080ad143a266c46b82090215214e402873d083e1dee2f286090bba12bc42985570a9615443e0880b1012110c49f87eb077a1dea429c3d7077a0f0c405893f11fa2022424c48308a5211e3ec86010fa104f609e8154907b20243e881f10f81069e0d3813a834306841ad482f85e624541f548278b122d22351c6a3060510ee0fe8a76862f129c250843b062d02a60c680a90311206624f89648fe7129c45e47ed81c225923f1c429087d1f4e2a181f104a907960f2822710311eee25481808633065458342018096080218bc39b0a2108c613a890683f307e4184422f862e0c64118822f11a91ece237888c8f270ecc2aa88df040617dc22846d5823e11bc36a475d8906154403247579662112c1d78b408e430f0c471845f1486223c0d78a63168501961d983dd07ae02b4032802b11bd0b0629e82c08ddb17640ae8a888dab20cc4a242ff81b20bfa366c10901ea1d02000c04500011b16362844c8d9329a43ed46c782121d0a362c44b166203cc1ce469f861a0bac390467781de2b32339c55511bd090612083248cc303fc59e403980720e72326c58d00d1190e08386508a5b010401f852c8173210409987ae8163066405c80b08327064c18c463990da08a418b463390da066418c459d855600bc2ce420b874615d410544158f921eb420a87e48a931524472458f884e163a0d4c2d10351154e2e485528a0b011428244df8b9a137a318c46b130110462358410897b153c25e45bb840e2d6a2c7c5bb0b1d18b60228826869f0d3c5b14033808a00ca313c53d15a506a629f81a88c330ddc3d94615891a23aa295c5c50a5516761f486768aa70dc43ae439b8736278a282c46b1441140e10a8ac289eb14f446344df8a7e265a208c5c7082112f623f890c88871714443441386b223e2063c041018d0f662428910872f12cc423435b808a0c621abc045062d0cce1ae8b0e85af170422142c180e213cc53042b594ca24fa151c6a1084e11b44ea4253939a272a03dc7b901e201ea108c02904c5082e5428442826304c40ab405d80ba0562100c41f07b107ce10b82050e8107461cb839b0a5106a60f8857715a5066e42987c882ff05fc1058201042213f20bfc7bb042e081436641698412146203dc07b0f7104963c987b681770d5c55140b1807a07ca03dc1030e8501de26387d3028d005e03d817e800300043044003913e23744b040018002000c016880708ca200c3d1847101c2203400b80bb00ee1ec459981bb09522d8405840778fe60dc4232837306ea02ec3e085d906de1e8c40184710f0a1fec3ff8077101207ec3e8836d024a127c25384a10bc615b40cd885f02d20cc43c8419b8942129c0fe81eb0f821fac23880e10f0a1fec3ff86550ede06a40a2819b022626b437883250eaa08fc46041a9837e137c52485ee83371d2432a81fd03d611c40708145029626b4497850910ea026c1fe416983fa07ac2ec886505ae18444f188c8824b07ec0fe81eb0f820dd41b985d908e203843c287fb0ffe104c37886fb0dee2194355870b016206fc31b869d0c1e10ac3aa87910a06141419989b307f901de3f983710fd611c407082530f221a8435488930df204942094017900e11943d1880308e21e143fd87ff065e01dc3d881bb095202ec00b880903d607f40fd80b110be05a2058c7c10e3202c20b4c47101c221944b0843f088a2bd428585bf0b820e8c30886930dc6164433982b504f9005e3e084a9037611c4070801702d22d8200bc719002d05a62a9834b11ca1f4205dc1e303ea07b440487d10b0a266a03bc32f100e11943d1880308e203843c287fb0ffe05ec1ad82f700ee1f0415182f51012198439c81eb03fa07ec2f187d10b02162417780810fda1fac24788e906f20ddc0d889b10352074404a863711aa197c307814502d210ac31c865480ef1e1c0fa81ed00ee20243e884bd05ea23d205ac5890fd90006001802d100e119440187a308e2038405a849f09521ec440682c1123a1a8435388930e5a00043e080bb0fe60dc43f58125101216742b6857710ce178a092c2f10fe6176452c882f101601242c9861b1402132426f880512ba280c025873915c2246a05dc35b054613d44044001805a1e8c401880708ca0b0448e86a70e161cb431086a90e3e1be432d80b5101a12a43d884a1094e127c001847101c21e143fd87ff00da02ec3f9801f06e20dcc1ba81b10c7e18dc30b895d028a1b54326804d0002150c4d240bb805a1e8c070880708e2119432d806d0df21e143fd87ff06b6178c092856d1012150c595881b130e26f42e083a90d8e00ec37186110336067c05d42c1900600b44038465016a203425487b1093e000c3d180e106860b043e08253101213d43f98371060a1fac35086a70e5a178c2b6859d94b625ba27ac7a301c2201c17b82f50bc61ce42b683050d4e1cb452d880b0a9a016c17787eb014a201423e83c311c60f74447803716850b064018807016a12842538003005a11943d1847101c21ffc16088090a86206c21a859d0fe617641b98375060a1a8435487550cb61be427a806d0075167601687a3100e11c42a1881b08ca128407087850ff61ffc19788130caa1a1c3a4806d0d8e0c14353872d12462694168867d137e2c5a160c3431006201c05a880d0952) (q (ReplayFast.packedGroup 6 0xa1602280d906061a8444989ab0d521c7c0dd85d908de133c500895d15060fcc5388a4884a320442ec8afb105502ae2ec87eb11120dc4019880480d3203400082f705ea1ce4241806916621f4459c8581015501a6023880d118e202403480b591d61f02055c00106b223c405540ad901a011c0008811015a0d141a58a6f0f6212ec23282f50d8902b61a18047102220340008045005a1e8c3e880ad097602d453785d904a20e5c445880908ca15b422586c507420bc43f5888906e22014160872084a300043e8863b11e102d625d886b0bc6237405a40ad8fa20d0c000880d1022011c59980ab016a12bc2328b31081502ae0008b21096e12bc59c82850156104c154803105ee0942055c80d0002011c022802d10221194463880916422ce43d187b101b20f3c05583050d5602b422782f5076a0bdc1ce40ab83c607d415587c10156101c2ce844e82730f2c1e3844e801f0f0c332800f02710b6617082d9012505364c0823b029a233a4e1c3c31485096e4e9825b009e185a4d9c555125101760e6805c922b153c03189149363152c2e949af8766018c3398203042a235c077844e934f0bb40808487061a0bac01c844e91d30f0c474484388ee1a02023c0471085211601c8844932f15f457745e184621df20dcc5e10725051e0a58147037223524cac3470601262e1a58b6a917b0b4445e4989868e0c1a490cb230e69212601a810a833f155c536409b845a0c9c022831b1616067c4908b0d0562026c58940b385ca02ca002c005109106ae00281aa930b001450748dd800a237201cc005007120be002882e8d8b00143624981800a2cba4bdc0051469071e00281c6922b001448a4801800a20024bcc00514fd25de0028a7292e70014502496f800a2852205c00508150b8e00282e28e9f00143a7439d800a0e721f5c00507d5235e00288d687db00141f643e5800a0f924b4c00512f5234600288d08127001404941db800a076a3bec3490ef9254e5b28133153d251e2a2851a92770d2c58a4937847214da0cbc4d3032e13aa498c483089d198e2e88662924711dc22f491d81b2286209cc13908c51f1e2fe87388c6b1f1c31a491b926218d2134c2690c69245e56f86348e431c8431a45498a9218d23c1c7830c6921ce439863483b3076431a43cd879a18d2399c7330c69071e0e38634897b12f431a491596a618d220cc4190c69244e51786349223262431a47c5952218d2290c5210f8922fe45f86348dc31b8431a490d951618d2024c52100911e7e3cf86349217265431a46638cc618d21d2c3a50c6923e652a863491c7242c31a46658cca18d246cc9fb0c69234e4a386349147275c31a471d8e3a18d2121c2430c69227649b86348f3b244c31a4799922e18d2340c8e30c6909161228634847b08f431a4239847218d21e1c3c30c6908fe11f86348a8b151431a454d8a9a18d22a7c54f0c69152e2a586348a8f151c31a44d98a421362124c5210491092e290824a8a7314e431a45378a6e18d229ac5350c6914c629886348ad314842b443c58a420f122d3c5a710ed08ce1e08681046505260df814881bb0374469450d8a760e84286854f09e618d2002c0050f3a18043cc484980c604cc42488cf165d223e21182d50b69202e022880a90bb080c46c41ab83120e4c0d5880090a3292410485ae909311fc4bb480b8bf218040164431808a10c2372c2d10dc918e61bb8638900f176445146ed823e2d9a341c11b0366051232ec4a90cb9193637a888e8c6b2b64428449586ea1bb2123c0fb0c6901a626d804500d221744074069849a2a742bb854300d2207440687310d1e100411182d10e561d2c40785f9102206a42d7864d101501a626d85770a86093454e87a303da203440780690d421c9c34183050a2a0004064880707422122034c6fd09e6202c2bb854305a2093454e82470d4e1884385840104461254034424789e613dc2e0824d153a1e8c0f680450f0a1fec18280c901ba201c07085f910062044535880508de133c22c84570232091a17fc1bb05fd09760df804f09e2028c12e43af89720ebc44e426980c6153c13446b18aaa1ac247ac11f01c2011437886fb10da1aac312894506360c140a3814506320ae4529801b013221d245dc1ed05a20c1c45d829a91d304b4231477d8bb20cdc483815d02be1df246ec173031a020420548db84460d5a464c2d10d1518ee05a87d087e30fc4009800900220e74225424f849e18ea2cac5c70dfa224c58c446589b617942418000879f11941e7452f8b2a08ac29748c78aa2174a460c5d913c122f60f68254914317fc2fc80009123136c30448538ed62802233c0d908cd02d62c080b48de7109c3798852911f1c6c3d9400180022042446cac513f21f02444c7eb13e627fc56287c0910f0b54166889e90f7236c40785f9005a0b9c5a6419d86ea0cdc0ce85f290e307ec1a2830090d70bd417b81050e71219e2a8893888931124407485d8bf200b2429c0db08cd201e07080d9100612ec3d846838d06203215bc373066a0adc2f847d389be168449044498bf217fc01640ad8976112405687b08f0f11e4225477b88b2115c09180c688030b443e942098bde17d41588a36815b201c2f282090f4606ec391849f0f6602b2104c101005a01143f040ad900a111c24f817b0e7a1c8c40385e50f0e04fc0dd885309da) (ReplayFast.packedGroup 6 0x4e41f887ad10aa02a4192808d05e60bc44ab813b026e211410881b90976073c170413b92ae0bcc19281a703720ed4108408d8f5a02a4192808d00c2098c17982f112ae04ec01c8035142502a642a82c1014f1f941be8a6f070e215c2ec896906de2154219805505561ddc3b786ab0d7e1ca405387d906ca07e41a387b7138e072c03f818f015217dc0ad81ff067507e619b815b01521edc06c830281530d9425d81cb1541029e1be8a6f070e215c2ec8969012a0dbc42a84330f2e20841a28a23066e212c0ad81f90f6e271c1b381cb031602a4053885d0bed07e61a280d903f216721e6c5e507e50aae1b783870d82215a151c80d0f9204e442a82df0fb20b242fd885705ce1f940f386eb109504e640687c907e204e2108c95708a200d410841398f561f641778a6f047e22fc2a7883f070a0b9c19289170fca255c089841900b6291c522858d02720f344254139868a01141de87ad03f604e4319883905460c1a09cc1fb068a10cc09c8ae907c20aac42a89c70bf6036442b83070bb2214a1c2c38512d220044b547d580aa0b023e7c6a90d4e1be43968a868f57153c16f87328efb18c407388e68dd7221c4ab4037806e05621f8c7c9000a20320aec16102ba1b2a190c5850771053602b86ea808f0e1453e4005808e053448a8063000a155c5268867091a0f145b94047808e0c8417889548643018c1f88321008e018c1f8812f100219fc1b38854808f09340a6804703361f94002883f03c61edc1778a6f0e1a20e407389890d521be431883228e4b00343ec470d87b2255a1f8c8cf1302053a023c005107e018c0a681e305ce22dc09587e51072233c4c08047029e032407587b70c621bec3558989063d0f3e1f683eb07ca0f3c1f846db8c0a215227ec2310ef9011e031804702ad101e267852a86471814130431f85de29ba130c2c110a90536031826104c609b40a6822306460c7c1c98157029e1744386840709fa147232fc677107113f62ef8854880f174417882e7122a13f4203804710ae1f94425867707e60d9432f44fd8ba22aaa130c06305de0b9c48a880112f207140978261029e13f42fe870d0a361b6a386c03712e51b6e06487e505be212c3ec800d14dd13f640081c500c604bc0a780c912f2098416f82ef05ce245427e80ff006e146c38685c50db51c363f487f9109e1f74006c34500191b6e17388af12f2088c16f865f15b6212a32fc9150b260bbc3d584f30e6a1ca451187cf0faa176433c8427000a1f5a27ec97904c2088c16f82f105e60b9c48a89730e4a13f436d851b008a164c38689210f5505ae32f816a8eab08e412146a384862444111811310f917a658f86a282eb05d41a0455f814207042754525912614941e08a010dae175433645258bd21d54292855f078222263698662910f08544d940a1814213aa189c223062628b429b452591261bf426785c108ae16f42928a0085af018c24281588143028427441f781ca0ea416b81f690fb011418d48758c76297c31b486b926621622aec8650e52157236dc2f105e61b6a1ffc3df07fe0f72431c8fb112a1b020afc15f02c21f42389c3c312f912b6256860d0e25092619282f10491214635b8900906701841334831836e00ea416c361061920ae3088616902b145c28c83a103c62464222480b865627c212dc6090fc100b6016825a8b3b00b42ce4147805a051a04dc02d013508d601682348a5f00b42974807805a249a3ffc02d110d082601682088efb00b43be4317805a0c5a3e8c02d10c508be016822e816300b40584003805a000a3c9c02d146d0e6e016839a86f700b41bd41c1805a070204bc02d012d163e016858e8a1700b4285469d805a1a7226ec02d09b91dee0168ab48ef300b451c4613805a184a03cc02d00f1059e01681668e5f00b45034721805a1cba374c02d13910ff601683fc8dc700b43bc46d5805a26fa365c02d113d1b1601689a4807700b401d43e3805a0f8a306c02d0c1919b6016866c8d4700b4374463f805a18fa31bc02d0c6d022e016808a8cc700b43714617805a185a330c02d10291946016887c8c7700b446a4639805a21d2319c6cb1071182630088a08c0f181c401410b82f6042a303c6011071180e2a388fc8bff0f0c49145e193b221422cec3490bc108be2e6822e801f152c00745838b9e1dea297c32911e9136e2fe8662856f176415b419d8bb206720cac3290d45064e0ca8192898b172431c44c38b9e1b52260c4830f2512fe2e48632896b171c419448b890a26ba233c32908cd091e0e4824689131504297448188fe23a2059c1cd016511962e488c0889f1724403442586521e4220dc4850cc1101e2e2885687e7136c30341cf89b6073a1e7c4db09890f2e26d84c0878f136c25f439789b610921acc4db08350d0e26d84c2808f122c02342e1896a011a160c603008d0aae2408046850b15f447e42518b06234a121c3c30a6902b6107891a8157122402340698bfe202a016c02d106100062ff8000805b20b430087fe800318042fc8609015a011c408880d008a00b41e780010f4601a453782510976090c23c86510d8a032418186a105e202aa121c4bb08ca090c064844c848720141e787a3099e222425d85d906061a844498a010c36152c2c682430d8909463d884830f4603641e787fb0f0a2044463880906061a8414282511009))))) (q (q (q (ReplayFast.packedGroup 6 0x14de0e0889a8a670b440e74529844614da292c6010f590da61b481ce8a131e543d644fd85a228a227cc5770ec909fe47981ce843308640e741ef843a151c49441d583de073a0c0c34701161b2c34a84a302c2176c0c086670cd61ae443083390612075413f420f8aaa083c5524011884e01140088908899715042c9842308421bf44378893048e122429585f50bde08ac2de85bf0baa1e4c294866d08ea2822244c5410b26108c21084cf09a61c8427c8073114e1222248c83f115a254a0bac38102e911764ff83ff85d229ba163c427023e25142368766840f0b1c3014013840e073a008ca570dfd0026009800900220e7a1efc34b136d03b61b082eb05da03b45b8830c80ef047c070846d00ed0d0e1a181ce871b119c06c8af88177047c59388408087173453340378a86010a012c455078a00943f888250f3618142fe8859006e02ec3d7801515a20e26261837706f2047c267859308d61d142ca88850ca61c5c3b889b502921e4c50040bb8aae12344a8806307620f7c1cb81cd08ba1efc02e40378aae2134526883b01761234031803707be0ffc1cb40bb804a1fc43d78015017627cc50b40258aae00943dc80050f5e1e2430285fd08de06ec42c84cf149620ec25481ab913218c2012c0050f5e1e6c0bd82ef142e06ac2e585fd0c0a216423785d9099e186c3bb876f0eea155c00a8a4b0d561c1438f883b121226d42138119004a0ebc458402590ca03844978679060a258401241ab8a9a06ac1c68732835708fc2a682ef142e00143d784910bfa0b9c30282df07120e4442c88b100aa11bc56b832505e6292c0d5883b093e109c3f644c189e6267c30d44918a9a1cca05dc4cf104a1e6c17787f1118a111c3bf80bb0f71111e07084cf084e171c23884c3023e1d1429780a506f2286c3818885060a11041fa850b12c206fc38587710a1217821f2c20f039d0f3e452824a86870d0c40743c790f61e8a1a1c35d05d618141a182ed14d20bb4219830d0d3e0f3a1a1c35d05d60d0c176899d078d0f3e0848447079d0f1e1f283eb078d11d62688b5c88af133c44986fd1402091c2fa85bf0a4a115a230c371120d10f627d82271501106e5a881ce8833159429840af802a1ef201bc3df07760f7405780368087010c26f43f38c1e1b521f8c46b08790ebe1d7835f0f4e0ed617682eb15810ebe3db83858c021ee21b2c365039d0e0e27983a30b1d0d4606c898a85270d441b287f683f307e42784247899a28c20fcc49109dd04e621e842b08521f42051c2ed07d9017e1018672801b181c0e7800d048e0a4c406805f0f5a028c16085fb03f204e41d9879912c607742fb41f9897611dc4ac87f503f104e60e7884b0f5a0b042fd8857107e04e453784bb05ea0e0c2fb83b508a104e623784cf0aee07ec022834513e621c43f786a10d521a9c09c86b911261c7c310872d0a860adc0ce8401137a0b3c11a438385ea17dc3a7405f8526017a051c5fb10ae164c16084bb014629bc1a285d90b4e212c1d9885b12c620fc0648a0113e61ddc3f786ab162a0232051c5fb10ae028c3e482d103ce212c1d9896305ea17da051c2c10bf6215c3cb882109760bbc3f780a310960ecc260844a8527181c0e7860115aa120c2fc88c71022202405ac1a9016906962418756814701142c981e7144613cc27a853d0b4e0b4c16582930e4e1cc4395842110de224c0d2874b127e08243c983830996028a123c607048e181c25d8384801b181c25d800d048e0e1640687e506ce1a7c4fb81071341091e24186430dcd0036123800d049a2a6c3008386801b0be41d7800d07090ebe17c80150bf21f043d087d50f99091e034805f8c0e03ec25d880d048e22d41d7841b00be021a051c593077e1b7436983f111f616bc05184210c7e0de43bc43f18ae215e44538a310cc50f8655f8838870f0be43a687ac870b0be419dc7e70f590cde00087e0865f02343f7432192c21f420bfc24d105a0bb40bf42e1899214aa155c4c902262442151c23d12cd06960db837903490a3e06b866083f3270c51981f8851b29042c141a5823612fc26981a484b3232c23a8a74804711ec23040198032008c12c42378b5e08dc2d6428988fe24f20d5c393000a06ac400810f005e263a12fc23f0a9e0e120fcc47703f108de051869c8423153c3aa4197899a175c4dc864f0142065c0e041f987861a0422f81af06b1073e42387da837308b443e41a7895e112a0adc42708d6133c471413b826611ec299413780de01ac27e40a785da0bac0cd86cd06190236173800d901a2aac42b87c907e204e4151880d011a04dc41c87ad10aa00341b282c1014e0e4c4ab87e507e21eb43e4808d047620344bb87b701b20b0402a8139054604dc41c822305de29bc1a3813b0642212a09dc73f10460c0a006c23b026e21542b488390f5a0b04053800d06ce25dc1c9400d85de1f643f287b70f5a036409b8839046e08ec5378289001a212c09d81a70aaa056a0d3c5e30ad62cb20adc82f151904ee09b88390bbe04ec12f8aeb12ad04ee4c68518826f215418f85fb0fca1eb411d822310ae0b0402a813712ad00960128650826f0cbc07089fd1096003439f87d90e7a0d9414786ab0f6e0d1c3c840a986ca0a32046c2e7011a1f941f886330f920a8c09c895705de29bc375805b1096098c1068724811b0b9c3e4880d0546) (q (ReplayFast.packedGroup 6 0x66e0cd830c89672c040f682d116090e4606d81bb0305081e2a083b30f32081c0ee891f10a907760ee84330cbe0e42103c541040d04c622a8063115a2a9440081c5026100fe01e803f10fa1e02258c4e509ba16cc2ad85b4890f12142b5444981b224ea181c8b10fce0c0a220c631115904f63a08059027910be406835d0d0227da0c7c18f055d0aae22782ab106d0e0e06d84a9070505ae0b586d488571eb41c384711239106e59d82ae86a322c43a68350872307742fb80c1061621221c7c4b3055d085e25882ae82ff085c1b0817f005200bc2cc82df125a15e219ac3b708350b6641d87cb10821ebc3f880e103da1d1450f830482bb0cd4544827302b90afe34d8706852301142e487de85130b6410685788087010c3424151841a0542083c107055d08f62fe886a825711dc2b340258bfa009201bc5c10a021102012c025086600dc304860110f622c205ec6ab131102e603189670ce608f405e88d6806f21ac01b812b0c2a02e212dc371057902e605c8938827718d42c98018817321ac01b813b116202e4537854b0f961e6c09f859305de00643f840b990d6009401b82910ba21f2c407879b027622c40228433027e17642a5859300321fc405c8427099e130205cc13f108202e41798b6512a601644c081c9071e0e4414488cd057e25fc01785788277001c095c6150c6a06a43e54037885600942198037101d00e6267846b0b2618c40d581bd0de21bd40da88930e36280448789b506ee1e4a01bc87b04b50096435813f004a2afc09588b1078e269c1b08037130a213201bc13f078e269c1b0800705a215dc56a8593006e00e2095cabf090e04ac09d842b8c02219c4264363845a003445e868710be2c2209dc8c7101104ae55f812b15a903163ad8341035a0312095c86b0b2621ac09f802506c610ac022844909fe0094126852103ea011455f886b0c0220943f8813b0c0a21040d484cf05de29bc09585d9055e280426087770ede1dcc216842f0d561ca43778989103e261c21e80e30aea1f42215c79b0c021e121b1c4f3064e164c4f5803d00330c9c00c4025957e0d8c0128069101d009630087cb122600941b4c99910810d8e243813f11620f1c4d3810106c21f2c031838f02b103ee07d82ae828f0d8c157409d8d06068c0a3809d0c710d5e0df809d029505e61db84bc82a711fc215400d8696003415740bd930202f2095c363039203ec2438153025604bc17181790cfe01fc4b4407585a207b403a42b194de07d44ca42af86d21eda0d1c1a30b5e0abc1588356841f0b7c107442b8a9e018c108848111ad10663098a50879f100427e82230b1a14e2024c0490ba50ed647c84db08321c7208cc2870551032e08c80cb0289006629f801884d70f3c13543858c2206dc30b40d38856034c21f42198432161428e43838376043207ec471124a0ff42c8878d0ea21c7c32e4007800e03f417387ea840b0e94402810d8c9a27d207ec601000e00e617387f0800f001c1e38039076903d61758ab28073001c07a80fd1069001e1748a6f061e1c540038205101e1ff44f9880513320e9440587c0800f1c5401c80f505da0434003813f0bfa18041c2838310810e1603d8859099e23121c1c47d0afe174a01cc039157d0da61c287b0821b04fc07a8039021a0bac5608ac881eb03d41ae82eb061a085c1768ac086870ea41c140f585d603d410b8aa88273261c28a89350a2215d418b84f70271037e1d480df126903d607a830c8213154449440f586d2203a01cc03906d20d7440740398072167c2fc8342807303d422882ed00720c3207ac0f50212167c17587c68b3f1a7c2cf836905d62aa4084821706191a7e300859f8b3e0bb4364459f85d6167c1ae82ed0d8e0c322cfc8910e2915fe3d7859f00f50a46302880e840b22341e341cf8afe146201cc2050071015e02b81ce841f083c0e7414d829a073a006c29100190a4e14981ce815302a40e7469d90f2073a1dcc3b9039d1a064c981ce85b30b640e740ad815a073a339c873039d19ae148883c82a305440e74651904e073a0f9c1f3039d193e59081ce8a9315240e744138826073a2ddc5bb039d190e47281ce86670ccc0e746079622073a2bfc57f039d077e14881de8bc325bc0e745df8f1e073a2edc2910ec117363ac81ce85c70b8c0e744098812073a2e5c96d039d171e47b81ce8b5b23840e745999172073a110c291044101fe03f81ce853b0a740e742a18542073a14fc29f039d0b6e16d81ce850f0a1c0e7458b8522162a2c0c581039d020604081ce86db0db40e742df85be073a10fc291043d021e148808685170a4414541db8522076a154c2a9039d020e04181ce8b0f161c0e745898b12073a153c2a7039d0ab615681ce8b0b16140e7420d841a073a0ffc1ff039d081610281ce842f085c0e7421b8436073a1b1c363039d0d761ae81ce881b2194394843f0b82207215ecae30e7d0a9604881c512f5073623d81cc85070a0c0e741cd889621fc598839c835712a426781aa80af0a941ab887d06de044c58d8759039a103402b802f02a9098e031826283470aec15e83568343068c0d0448b8aaa122a2bcc2a5039d15ae24083c300c6153c108859911ad027e21185b3013e13b22b4c5d513bd02f60ab80bd02b1006611684df03ea1cf435586b70d1e232c00c809a8a6715b42c285330b5d) (ReplayFast.packedGroup 6 0xa5a1dec46b099e208419b81c90d421aa437e871f082224244da83bd0226115c0a7858d126e14c22bdc3c30af616263d680010f5d15ee22a8337115a04c40318b728acf224c436844f06b22402290c5c90dd90e9e29b83a702f1089e253857b0a41079611383aa82fb088c02340bd82f207ec40f817d017a1cc20bec0d101c614dc2ec834b02f207ec40f87270e621ae40f2869b02fa184440b82730b3a0dd430b4565839222d426fc10312ad131e41c883f08ee270a186c35d020e07ce18682ed03e507fe082874083f3051c171816d05ee131c0c340b383fe19da03fc07f016506e603687f312c200ec31d8a53130d05fe00389a305d205fc4fb41438a9e2a9205dc145022e18ec3088357084607e44034043865a150c0fa84f3045a106426f81b9028602ec58684790085137e27986af0d661ca431086ef0fa62caa20cc22d09e6150c0fa88cb0d161a84353886f0e5a137c2d08b2a870b12a40fa824d10421e5c3d683870fde11c42a188cb1026206c2f586a90d4e195434383a30df21cb434189c115ea25844c387ff0831010625480e70a7e232c51586a10d521a9c020886d0df2188439681f70135027e57a809f070a13aa10fc39b0a1d03e6238853d09e60c1435486a7014a1be439687f312c2261c316866280570d7c0e480f905d20c34175821f005600c40a7818f030e126c49541538386054a16bc0630a9e22d416b8a7910020a8a190c4a901b6034c190455d91620cec31983048a8b2b3c3e4453785320cda1e3c3c710a90ce607d82d68533132c11e885482fb0a640be833885870b0c13545358c7221d2298c0f701d61d02268c9e909a22422290c3a30ab9131e040874088c70934553832e8017002c192445b82f213cc290850e88b30d0c2224415907e22c43f782a9107110161ae80a6880318d43d043f5800e10bc3d643ad87420ad21c7c1b709a622a21b5c4bb12b2081408282f107d50c6e1b78969012a14dc1a742c78aca242a041c58901050ae60b9836b0316234414ec29d06810aa6070846d13e9093e0e4818f029e061c1c7892a82f32b7442541538396024a04cc2a9054e00c40424053804a215200dc11f10fa1ad432d86af10ca217c42686ad060a05140f1801b0132237c029883b0c52109c49783f50d9d01de0bc8152803b0384213811f058e131c03b8707003a1aac35b83ad060a0c6c36882b90cf6093a151c2a313010fc604082f505ee1d0a1eec1710e850f661ec840b04090f6e25d810712b106be23b8487035d0f5e3898204874f0dc42ce83a702b90f2e4308300868b29bc1a288b0851711dc0d7417590520f6a048c3ef01220a2c0ba4205908608142ff43c791620d8420a40ab8c0202aa1b5c07f03150d6626481130dc10cde406830b8156203a15ac1f5120a29d2030c3dd07ae01841cb42af8b2611943bb87730d6e1bbc15a8900816f224c37e8045023e133c23780b708b2163454740b78dfa21b408f84cf098602dc43e40b58906270c53540ab866e02ac40180b50906231a05ac0ab100602d456a41af908617fc4e181af14660d6205ac8090ffa02ac4018483016a001a156c5950ca508762318205835e0d62084c21b021105a621383f08207016407b815881e315dc0fd87cf0609020e04182ac815702ac3f08001101d02ae07880ab06d6203a055c45b020602ac4d84103878e036c22d84a90376203c10287fc81e30b9c10e830b078e159c3f5821d08b6040c3e282eb01e20e9405586f31009040e0038169101219ac22d83c70ace1f04003854b020614d429882230b1a10043b184fc8207116c1e1810282d3116c2a28519128e10140b483c911f105a62a2800702d214c43fe85650b15087618682e708b6078c55687c105da0bac39c821d1012152c1d281d902072cdc1e38567000e176c3f5845b02060f2c27e87030b1a0aba081c7eb0e8e1bf41e540f1820603c439c445b901e1ff417388ef0b260f1c00387fb0f0a1fac2b38389100a11f447587c10eda1a9440443cb87861ea41e541698a8a14d42988665058a14bc2b2816887970ef41e1845b10090abe2a186210e1e227204ec0d9013905ee0bd83ca822305ec088408582f602120bbc17b02ed061e0c382ae8317062c157418d831a0aba0c4c189055d0db61b682ae8387070c157407f80fe0aba040c081055d03de07b82ae820b0414157410382060aba0e5c1cb055d07260e482ae897712ec157435386a60aba1b3c367055d0d7e1af82ae81d703ac15740f381e60aba078c0f1055d03e607c82ae8107020c15744b989720aba0b9c173055d06160c282ae82df05bc157416d82da0aba0b8c171055d0d662f283588a5f17942cd44cb8bf621aa016c32b005905761a4815c813707d404d44c18b82163a223c329088d0d8e19383628913171426543158b8a1222189c5c5098104de1a48136816f0c54189400f88fa003a01ec03d016d0e36194838c835711ac0d542c78b9e0b1a03bc04500ed11b6236852e832717240c9439189520e4203ac34b00e90ed62a283b489f3150c27c44fd8a8613f221ec5c50879073e00981ce8aff11c432e44bf86f212fa224c32d089106e619381b8815f02bc3f341f3800e07ca2b5c2150d6110be003842e8acf223440644b38a821fbc41c88b101ce12ca2adc3e51285140625b869c89cb17ec55e886a897b260423d867712f5))) (q (ReplayFast.packedGroup 6 0x17240dd85d908e212a41b888a9099a0e3c1a486b9112604dc4d4856907221e3433487190afd01ce1e18567007f11c40dd84a901b6194c378871702961114558857e806f215419b82c10f9205e4458800d06960cbc0fd883901ce0c1c353872d1446153c29b877d107e15ec02a88b1107200dc01f402b879a14da006c337001a181419b800d04c1008648582c704860b14297400d8a6e0cdc0bc807b001a0b9c4768021019e2b541ff89a3045a096a010c537066e003403d82e711da215408183db049a20fc015845d0f59003603d8537066e003401288b1008a05e456a84f50b2613cc29e81e71446108c21082cb0e4e1bf443788930a5a24fc0e882470ef20a5c1df84cf140208242df847508de20d2006c179116207ec022807b086614dc19b857710421e5c42a89c706ce0034062824d05a2150c0d481a3070e21a41e5874b0d2e1dc427c84fd111e253c14d84210b2e019c03985f306de00843f780790372063c0c681c30396030c0498245064906e6082895680f311dc46c836a804305e429b8379056a008403c41a38866121407d856508a62c041d640c5916210cc29b833702f21f24197808d018a04fc02a85a710ee153c35080b702eb20fc2638958818b1f243d681c9067101ee29b8337018a01ec01280cf1346066c0bc81a9074a1804420817508ba14da0cdc5250f5d033e1d7833680f705e419b80c500f620e4081824d00561eb4067817585ce23b2067c47105a21e5c410853702f215dc2e4832b02ea20fc26784270986148408f837706f21c1c37f87030cb218fc30b868f0e16066c06789d28337109c23882d10aee286c258840c82eb0cac29b817903520f0c0ba86850e8e0f3a0bac53702f206a4195856707fd03d6044877a80f70d7c2a189a305d6040c300807b0f6a03d2081c35f05d60494176819a81e3009441a40c5818a040c0ba8abf020614dc062805502f222c40fd847101c200fc07881a910360e540dc40f19162031429b8055020600fc070847102ea05e40fd833705fa087a01fc0e108e205e40fd85370aee0c3c18280f10d421aa4353839510da224c32d86f90e5a1c2c01f81a282eb14dc02a813f02f222c40fd8821107218cc2388175037e0b440db81b9860a07ec2bb86a90d4e1be4310872d0e16258445e89bd09fa1b1415d8af0836f11c440d83a9008a232c34586a10d521a9c114822510da196c37c872d037206dc33041bf907211c409f88b10c661e5c410853700aa05e40fd8577065e02342ae86a10d521a9c43688930cb61be4396870b03472584287835703461b142de877a82eb20840bc81fb0a6e164c0d480f9065d040e06288b1006e05d429b88b1018a05e429e8037037e150c02a81fb066e0384081821f843e08fc0008b59044d08fe00087ca844f011400087f110820c1411f825f0d422774192421f8c121fc445f87ca820722c406280e10a6e05e429e8037037e14ec02a813f03f615dc18783050d421aa435380a510da224c32d86f90e3e1c2c01f87f30732040c264821f0002210210fc47d0d4506fe23881758c1220ea01bc1790a7a150c29d853700aa04fc45881fb0aee20843cb88390c660cbc046855d0f92111c23886a10d521a9c430883f10da224c32d86f90e3e1cb438583c30fe600dc28983a10752040c10f82270b62107c2708174820711c40228103037e168c21185ef0bea17541bb8379000506fe23889610b6213bc2cb8591037e20c2113c58d0bda236c486421f89a611c416582d30b4a01cc29a879304ee158a081c2d30b56169427781b70411031645880c50f5a18243d740c58a6e0cdc0628179043e089c07482d1116207ec02285770c6a20843cb88551072040c41f84cf16960b3c3f7840100b20afc1778344857f0bbc15f40598c6a01644ab42bf86ce07240a7824f0226019c48482bf053510061788530859f109c29b84cf05a205e40fd83270c3a100406a858912be274430786d70c520f0402884110e020b3a2c4c4270a6e133c0bc86850d0e1a3437e84c50e521c7c2c183170141100619381fb11961a2c35086a90d4e08a437e871f0c420b3c2c14103866e072431a8179116211541e1847f0902124458087ef04020d1408183bd85ea1d02100c2d103f615dc58482b507961a9c1d0874b0c4213e4100895e844f14dc0bc81a905f9087e2a1853d01d310043e440c591621624458824d0a6e0cdc06282fd0a9e15ec0bc81fb008a001431a81c900c61e5c42a8839107e2d2c1b38427099e0ef407483070b160d12074c537099e05e40fd80450aee032406a80e9029e044c3ad890903121bfc37e8885093e1ca411387170ee2065c10f42fd82f222c40fd80450a6e15dc27a859309e6296c0f3842308421c9c16586fd10de224c49f852d03a2091c3bc8297077e133c50082090b7e0de423a832f08d62afa14bc6d70dba19b431f85d509a6186a062c8b102f214ec29e857b0b1205e429e853b116207ec0228537066e15dc00286350392018c42a8839107e0d9c267846b084e0ef40628297068a0bf42c5c58b029e044c3ad890903121bfc24f8a268b170bd4298429788d6011418380c9029e044c3ad89090312061c38386fd093e019c34d871709d216ac14d40c588d622c40fd80450aee21dc18283450192053c089875b018a24240c4818704de1c1c37e849f00ce1a6c38b84e90b56) (q (ReplayFast.packedGroup 6 0xd9416f808304da104c013805b0815019e19780050f5a20e43cb853702f22084223883f07860ca42ec83710f3d015e29b88550b26003419b8365000a1eb419788390f2e208416f817900ae019c458817f07d20fbc2c0817b0bc5019e25480db037614f4238832901f217ac0f5806680af14dc2c987ad08e2003442a8365011a0cbc3cb882102f2040c458833b01c2111c07c883f03c607f40f5808300ae29bc2098b47004e05cc24e864f09ae0ae40e5838b01260a0c1a040678952019c3b4844512c21ba41a1873d10de189435b87470139019e29e84f30de21bec37b86f510de1894385871b0dbe02ea02bc5370b2605e429e84f30b92176423280570ede1dcc25386790dde130202bc5370b2605e429e84f30b921764232876f0ee6219433c86ef08b1001619b8545001a10bc4588067000a14dc19b82df00ae011409f80630a9e18d40a689670af619cc151832f10aa088c41f874106ca133c1c9836f00d2044c091814f01d606ac3188505037a1bc40638893147901a625a831c800b14dc19b8005001a0b7c21788b102f2018c034848d115a20843cb832f10aa109c267803906ca0c4c0e485d9072629bc16188d107aa01fa034c0630a6e0cdc002800d05be10bc458806f01ce01ac0348557154e1e6c41287f1029a0eec0f1803901160f12035c537066e01bc254800d085e22c407382df00ae05e44108797065e00e441f808b03c607f40f5826304461cfc39a873b0e6e219438f87711292034c4dd83f300e1015e006842f1162015c033c83900d220ea02bc00d085e22c419b813f08d6151402b854f0c6a15ec41f405788d611a4006842f116201bc07384a9066e11a4037806b001a10bc4588057011620fc034884080af001400682df08d210bc458853702f2078c553846304c6215411184d906ca1cfc15385790e7a21bc2b680670d6e19bc3a3805711f60bec27381828117018c29b833700de00342c9806b085e22c402280790ada022c2ab832f10aa0d940538a6f01720a9402e81550126234409682830682178c24d817681730b7c30380c10221029e4c4876b08c9022e0318537066e001400682df085e22c40bc814d0586259c1dd88a5044613641cf873f025a1cf40aa86ab017e26245378293068101e60bc84f30a6e164c52d86270e4e1cac43788930e9624fc0e8852d0566091c47d83bf0842108c14b406f866e001400682df028e07242e6806302b20b0c2ab853103c2171a035c00d027e05e429d853d01d20b7c0a680b8806f28cc598810a801b01ac037800d15aa00da037c06f0a6d01ae00680370097120c47589a2801b00dc38a8037157e00dc29b8337009605e40d48635001a12a4300819b074a06ec06d8050809700dc19b804b0c0901460868840809714dc01b800d066e00944d189990c0220ec3d78383108100de028894b00a20ffc18780790a6e0cdc42a806b058200dc02587ad13fe0312025c30f00f20144035803702020bb4242804b05d604f203cc537006e01be0d4817880d70cdc42a82c100a20ffc028894b0a6e17640bc803703e215dc16886271072003425485430f2e20842e4837100f21eb4037883f099e2d2c563806b11521ddc07281bd0d7e167203cc9250b2e12a40dd847111520e3c26680fc80df012c01b406b8a6e05e42a1857716962b1c206876e809714dc2ec81790aee1724168854306e224942c681f1078611fc29c822300d61a14393874704ae145427c804b129901ae43688930555014600688210f2e00dc458806f086601443f7831f05a205e4458853703ce00344108797086601441a580450a8607c4126857700f21eb41c380d906a21a2c1e588bb0d4e1af43b8806b0e5a12544d489bd046901e600688210f2e10cc028870d0fdd01461a581790a860b440f88577064e2c2402883cb056a1a9c07180d10d2e188403a89d1075501be00688b1006e1e5c410883901ce01e405380510fde0c7c00688210f2e039c02881790aee07c41a582d10c3e1a5c14d806f052a205c03a86bd0a6e17644c4827304f209d42ce86a10d521a9c355815f06ea1be431082350d9618fc5288429094a125c3388709065a1354239405182f215dc0f8834b05a2187c34b829b00de0a5440b80750d7a150c29b832716121a2c43482b50d421a9c114822510da1884396895f0ae60e9c14086930d2a1a44315861101160f8c36a80510242058c0d981a10c81029e0bc857711621e5c41084b3017a0c7a03cc03705a205e40f88577001a0d2c2a18797104214dc05381e714de01e424c40a781ce01144c486a10d4e1ae444989ef0e1606744d483fc80f3039c1a58543061e0c9c1c289b7115a20fc1e18200806f215419b803700f201ee1b080a680f300dc42a833705820034458834b02f207ec046832f0f2e208429b807900f604fc1c680c5851620fa03dc7c910421e5c19788b1001a0d2c03c854f0a6e05e40fd8433011a0cdc3d6848500c6121c16b883f019203bc07f8677060e088411c86a110020b741348893038a076c563815714de1d6c0d68355068101e629b817909ea079c51185a708461084165872710de224c39f83110ef100de42a800d066e20e401b82f9078e0b0406d8537065e17243cb882102f212a40dd847105d229bc2ec837106920e3c45484cd00f2199c378871707221fcc4dd813714921aec3b7846480f3) (ReplayFast.packedGroup 6 0xdc41c7832b0c3205e42a186850de21c5c393825d15ea037c31b86130d8a13342a9402980e610cc00281790a86005c3f7832b0a6e1724238813f0f2e20840fa8633036e206c46582cd05aa0e8c1d480038d421aa4353886d0cb61cb437189870632000a00bc00d07ea22c401480e700e610cc00289030f5a208429b833702f2005c1778a6f0bb20d1c4c4877d0d421aa43538543107e1bf44f786f90e5a04cc36284410dae2bec0e380a2802f00341fa88b10052039c03984a9086600144818797104214dc0bc87ef1602232c35086a90d4e131431186f90e3e1cb4385854303ee261c105803f0bae18343178041011206d425f8016808314dc2eb81790a8601cc3c987ff0f1a06f42d985e709d900fe00683f5116201cc2198005160200a4410817901ce1fbc46586a10d521be429b80410a8612a4353872d0416240c4c387970c6220fc1e187ad08821c7c2628893007e1b1407a80730a6e103c3c681bd132213b201fc0730a6e123c01f40298f5a14dc2198337039200341fa88b1008a01cc002890310aa0d943cb882102f200a458082ef14de17642a180470e52261c04d80810942129c26e86c50dae02543ba87730e0a1bbc05184f301421442051c7ad0a6e01cc24883c1082102560bc85430a6e17643d681c9001a0fd445880450f2e208403989a9135618fc3ff878d012a25a41c982e3025e028c27985930c36029e4538a248147072402c895701ee053a04dc1c908d2137a040c00d07ea22c40398433000a208402387ad066e00a458082ef14de0c9c0e4804501021dd4382871f0922134404d40a182f2150c29b84f3087a0d0c33c409b90ca14dc2ec804502f201cc21384cf1212279c01e843e810300341fa88b100e610cc00287971042011c29b87ad066e00a458082ef14de0c9c0e48045135226ac24888650a6e1764022817900e6109c26789e7087e157c01e8ab8808f1eb40068433066e0fd44588073000a00a458081c9014201cc04084a7094221543d6800d0a6e10cc19b83f5116200140148b0105de29bc022876f135626a43a487190d0e05e42a181c912060d943cb882106360e4c16482e3129e011c365822304ae12442678a708103003421983f5116201cc002802901362c02014c7ad08660cdc0e48073000a00341fa8903116221541b28797104205e401487ef05de29bc2a180810942129c051885f0e52158418280d5062d028e02280730a6e1a1c3b789a91356028c1c9836f12d202541a740a3801a05e416482e302fa2942040c073086600140bc87ad0a6e0cdc42a80290fde150c00683f511620bbc53785d9008a240c1b2809b10be1ca418280c9086e19e42798059049e02044ab409b8f5a10cc19b81c900e6026c050cb4b0921026e3d6800d0a6e0cdc1778a6f07ea22c402280730ede26ac4d4871903921e5c2af84cf092100a600683f511621eb429b8433066e07240398005120621541b2879702f2150c014849f013629bc4f880a110be1ca446580d50ac20c5a050c5370ede029c227409b85ea14c4051402980e610cc00288210f2e00341fa88b102f2150c48188550a6e0cdc0148b4b107e026c42f87290ac2232c18080d5086e10e453a85110aea16f427b839b0c22183c26686450d86192c1a6844f02ca1ddc093885081371eb40e4800d06ca14dc0bc87350ede110c24080a7089e29bc17a85310e82028c0fc8081168e160408c4029801a0fd445881790bd601cc21980050a86240c3cb853700520c0435086a90d4e21b4262871f0c42026c05384eb0326157a014c00d07ea22c40bc85eb00e610cc0028543008a240c3cb88210a6e0284432872910261f0c09c8437074602e42eb8028817314dc0bc8073001a186433c84f70736184426686c30c8a0d3422781650eea1c7c2af40a1801a0fd445881790bd601cc21980050a8601143cb88210a6e1abc34387190ede026c0cb80a7136a13ac0508029032618640e040a78f5a01cc29b84c9099e20fc45683c308bd00ae01580728147063c0c4808102e20ef204ec37d0716007a045c2df0285020e006853702f213cc2c986df046d01fe17a818f08a606240408171073901ce191833680df03cc082874280d3001c202406781e607fa02bc97d007f087422f4029801a14dc2ea85d90bd1001619b8545005214dc0068007000a22c419b803f00021ebc41d88250f360b7c0bc80570002153439987f0807f00a400280ab10761ebc00680071162019c3f8831f01c214dc006800700aa11c4412879b0b2605e429e84f3008a1764034876f0ee600fc33c86ef074610d429e85eb102607ac26040698a6e1764500836880cf003400388b10a6e20943cd817900af111c1b4402990aa015c014403f81c21ddc3b786ab10ca1ca42858a8680530cdc006854f007e22c419982eb02fe16b401480a2807f153c29b8839000a1eb4238832f0f2e20840bc832901c2111c41f83c300ce12a4039803f0bd601a40f5807f0fe601bc2c8832080ff06ec19486fb0dea189438d891d029626ec08b87a480df14dc2e48893048e05e40f5832908e212a42f580e1001a1da43f980d312921ba42e08321087617c433a869306ee09f2034c4a90376038419484711026195438c891d06b213aa033c32f000a1eb441c8537066e1e5c0bc8821088e20fc108854f001a019c5378069041a01ae17b874080d3)))) (q (q (ReplayFast.packedGroup 6 0xcdc0318003116a0b7c0bc81cd0c9e112c452856d0a1901060bc853d0a6e164c0398337001a0b7c4378893127e1cfc12383bf04461b4c131880703c601e200bc0010a6e00ac2c9800711620a4401f883f0082005c5374041800a22c406c8537068e11943b58302807f14dc0398005004711bc2678467023e0ab200bc8b1065201cc00281bb02f2003429b83370a7a164c3e482df0f2e115400b86a10d4e21bc449870b127e091c1df86d3100e020c2698379023612fc31e401788ee001445880d9065204fc006830503c6104c5968959166203040854001800e22c400b87ef00021fc200bc00711620cdc00b80230c0214dc19b8025064e001403981790f5e036446584830a961a8405b884107ae02d2011c0071162005c1938537052200140398179007e1eb402082b114de1a842ec837110da224c1ad83fb0be6044c41f84c90045010601f87ad00820bd400188b5008719dc17b813c808314dc1ec8072807f14dc00388b110aa005c002807302f204fc06c88cb0d520a2c32d8467107d005e00388b1066e00fc3e480170f5a0cdc001800d05ae02cc045403f804a02ac3d783290a6e001403987cb0a9a29b44208467016e194a00bc537000e22c403987c9000a0ca400b883f08ce194c2a780b6802f01cc09f853705162152003c537066e003400383f5080a1fbc195801713e20ffa00bc00d000e1fbc1fa8537066e10140398855002e00ee22e883e802f14dc039800d085e0a2a007c53702f211ec099897114f5001619b8005104218044124005801a051c039853702f200fc007803b002e12ec17380411162015402286010f2e02342a18903000a256c52d8afd0e4e1cc416682d510de224c355843d13560374066882a800b0034007803b0c02005c173808d120605e42a184bb0f2e22c402280410a6e176401f807300aa0c3c00180430ada194424782f100ce113448f83a114ea0ad439387310e56224c355868f0e9626ac4d480dd019a0014447860f0c2e13dc218875f14020cc42c68ae907a214a40eb403b801e00fc0238ae7065614dc039800f008e003400b8041097600fc0a3817913e227cc03488b10bc615b402986a10e4e00ea034c017001a0c32023c00f15ce00fc0078017001a010402380430ada14dc039806900aa22c4036853706e201cc0bc86c110c61ddc21186ab0d6e0374117406d801a003c00b80410a6e00fc039806900aa27cc25d813f00062b540ba40538c02159c41f40478a6e01cc006806900aa05e429e8ad50fde1f244f981af107d010e007800d002e12ec0a385e2808312ec0a38a6f0156193c17a865100ce0ae40b9838b053a0632007c03f00e614dc0bc800f0f36215417388b1008a010c3e5854303ea011c020845b0e4e1cac3a588fb00f211bc244404182f2011c279800f000620ec1738855116200fc02080430f9607d42a1853700e601543cd82ef142e120c2ec805308de210457d86a10e4e0c1428880c9074224c2029c1790ade15d427981f50a86011400180730a6e014c24485a90d0a1a843938255139e03340f2851080a714dc2c9817909e6150c03988ab15e6029a020c179001e0b9c42a88b10f3601cc29b804100861f2c2a181f5008e116c393872b0e9623ec2718488808f000c019c0331075010e0018ad0808305e400188550a6e01cc1fc856f095a175c26684930626000c56a883a801f00fc09f8073001a14dc0bc8041001e01a445887f110aa1f2c44180330086285c4f9884108f20aba021c00d05be051c1f885cb00de010c0e181cb0716024c141815107ba0d02021c00d05be051c2e580470726061c1fb838102e20cfc14483ec80672b5442a400f807e010400681790fe2215400388b1008605e40068855000e22c40fa853700e61fc4195800f0bb20dc44f9884108f200cc350860b042e0812007c00d10aa051c537800f00a6070c0e588d101260a0c1a0818509061132007c00d000e22c43f8832b049a04fc039853702f2032446586a10a96003c05b884080a700341f88147030e05b4171833d0725011e006848300fd00fe0148509007e005a020c003107500fe07d84bb090a113201dc54304b1005e00183e0800b19f431b804f05aa094a001c073086600140bc85430a6e003400b8007116207d402283370c021e6c412803f08e20384196881b0746000c18286a10d521a9c449865b0df21cb401d4003863e000a01fc33701e2005a014c0530f5d000e00b80290156000a01dc9a9135601b44b089870d95000e0bc807308e210cc0028543001a005c00388b110360ea41d18395065a03840fa80450f361fc40db88cb059a0b540014029866e005c300800d002e001c45880730866001429b81790f361fc409d87ae802f00a43c4807302f2005c01d8433000a06ec06d84a90a6e043441f8471027e1e5c410824d03ea0cb440987350caa1c64215857f09d6044c26483150dc100a601d801702f201cc21980050fde0cac29b81bb01b612a4086883f08e21e5c4108029008217644f886190ace194c01f81e9051d01061ff88b08077005c0398433000a093402082e70e9a22c40398433000a05e42a18041002e11c409f8537008a07d4319881b10260e8c32a876f00da0bbc537897513520c1435486a70df21cb44b0898700750106006833710aa0d9401488b105d604940f9403f8a6e172403984710bb2) (q (ReplayFast.packedGroup 6 0xc2c2a5803b0042285c01781230f5e02bc084402f8002152c08c82df01fe174c1e9826c804300042a582f705ea0e741cf81190cc9000600082e7165220344588001011a00bc0f680b910720084177834500621df401b40318002215401082ef14de132c2ec8367116200bc1a2808d05a207b402280b9107202ec02c809b006e133c0ad86a1060e032412782bf12ae15b401880bc804300bc000808d05a222c40f680b9049a20e418787ad0c660e1c23880210696112425481bb05fe02ec35486a701a6013c026865b0c461be434c856d08561eec3b48631052a06644d682710161008642a8367099600bc00082ef068a02ec05c88390f5a11c44588001011a09341c38633005e07b418486a10d521be44b0804101a627d4010883e80831bf442a88b1008a02e441c8821093e129c2f18021107e133c0498a3a805f21540178000806f000441f8037092100ee0208101009500de09981c6805f02ec0788037024225ca00cc04102020062000c0011651009e1a58b5e80230d7c092400190aa042c4068855000202d43e487ef01da1eb4091803a800302b43f780b9107202ec0088a6f068a0dc42ec8027107e0f0c010879f00020cea013c5d906e217242138ac70eee1dbc3ba86bf0cf21c142308231082209e41e086d900b9004605688b110aa20343f780b91072009c19d83270f9203bc41f846b099e00440d586310a0a06d40de86f1018e224c1bb8a3c804f215406280bb015a1fbc45880b9101a20e44108797010e1f24091883f016e109c23584cf07be1eb40e48027093e2d1c2ac8053006e0e840b48a3f0de2108421186fd098a0a32013c35500da009c0b98077031200bc2054087815a22c44068855017220e4077883f08d6133c05b87ad07be004603180ef107e033c1aa80c5017602e441c81c911fe021c24f85dd017e022c29883a1029e044c008408786aa01b401382f7010e037420e40b7907e133c05c883908d6109c05d87ef1162172420a846d016e01f408f84a7125e194c38b837706f20524063801c81df033c108806a815b22c442a87ef01de1f24193880d10aa039424f80ef0f9203c43f780b9107202ec0568037107e0e84213846b099e05a451f86f108461bf42628582824b01bc17582ed00fe0e72007c00f0031048e0108122816b0d842a782eb00de005c176807f073a02d2049c457078216444444087810e024c0b7818a8003000409140ad815a048a010c0bb0041048e05d83c303b202f2085c4cb1019038e25d836d01c502e656a80b882131fc44f98840817302e442a40d589760d9c2f140b9801a035405c808903ba247a075c0f101d6042c17682eb073901de1a981730315000603b80008037042400040038006006a00ec0030039048619a80008233156c0004115840e0002088c3b50001043609580008217086400041018436000207fc3e5000103f64cb800081f3083c00040f78bc2000207ac533000103c62c2800081df152400040ed81da0002056c0ad000103ae1dc800081d3073c000401380260002072c27f0001038e0ea800081bf07bc00040dd969e000202fc05f000102a6054800081ab180c00040d3902a0002068c2850001033e4438000819b122c00040c584a2000205fc79d000102f645180008177151c00040b98f32000205ac783000102ce4a38000815715ac000406580ca0002053c75d0001028e4cd800081432d1400040998b76000204ac6430001023e42d800081172bb40004089951a0002041c115000102064fe800080ff140c00040798d4a0002039c5df000101be459800080db1e2c00040698006276a02ec003082d014e2be80008097146c000404784060002021c215000101061db8000807f161c00040378a2e0002015c519000100a628e80008033147c000401784260002007c3b1000100361d98000800f155400040058aa20002001c4ff00030cdc00088210c022094000c00307c20cdc0078601001e00142418000800b00a419b40018002005c00382e7116201cc3cd8005001a2102002c32d0a6e00140158178801f005c000800f00321eb2007c5370b2601cc3cb8179000e14fc17388b103ea00141778a6f0bb20d1c007883f099e280418987770ede1dcc35587290dde0c1c40f8987087a038c2ba872e8033005c000800705ce22c40398797065a006429b8179000e0b9c458800508ee00ae1778a6f0562176457d86a0802f2b5400080170e1a1eb200bc797000201cc09f8855002e006641f800d88de0bbc000800702f2150c29b8073001a0b9c458832d000a03640dd81f5008a0ac453786a10d521a9c1a389410d72224c38f872d009e0adc4d584ab130e060200bc53705ce00140398843040a0f0c23b8057026a00da003c04b0119000600183e100021fc405587ee8003000400388b1066e005c01280190c02001419381790f5e036420c4019866e180419b8029007e1f2c0cf8840802f05e40008007116214dc0028797002e0c9c20c859301b2006200bc0170f5a14dc19b8001001a00ac1b280030b26001c45887c905be05e400288b500c60104537834706e2119415e87770ede088c35f872904c6171c23081e30cee09bc52d805d081215b404c4041800622d429b800700020a4402082f500850106006833706ca140416f800508aa01043938047165a177414382f50132023c25e4047801a) (ReplayFast.packedGroup 6 0x16dc33c86b70d7e1c7c38585230a4e20dc23089b50b5e09cc0b384a10abd0086002802105ee022417a80ab0e8100760018063000e11fc09880dd025a03040aa401b800222c43f7800301f21f2458089f1004a29ba009c00100060014219800d019a12143e481a7022a022401483630026007a00cc00501e211fc0908b64801f1c2c007401588fe260a007c0010b260062005c0fb0976114a001c323000a000c3d684cb05ce00042c9800f107211c441087970fde00540dd84a901b6002c00e87c90a820cac00d82d10ca61a1438b874701ae05144e88a83095616bc08b85710fa100760028361000e01bc03f89f68017000400582e90f92202c53740158002040c40583fe801f252c0008005001e06ec075807b05a2045414c88210f2e08b4405832b14de005441f84070986194c342837906ee00b423780ca802b043417a86cc801f003425d810708a1000e00284cb00060074007883f0f5a22c400a8838801f000400e8003000a0d9c0078797104220fc3d688b1011a20e45a584cf00aa18cc2138593004e008c0f685e3093e2bdc40986f10e3212242744027800200142c9842705de0394537849f0bb21c4457b401d8006001422a800f061e1424458808d107218cc196801d004e000425481bb08e20cb412688210f2e122421086530de21c5c034842b15ea1b444f486490251009e2bf871916c20bbc2dc401d800211c4458808d065a20843cb800506ce164c2a0801d03da0b4401185e3093e204c39a86870e321d2421e88bd0dca16cc1158489062a1bc404f4023800202342a088b1065a03d41778753068a09ea00ec00501e204844ab401989120b442d9400f8002000c19d879710421eb445887ef107218cc23880230952006400787c913e2006c32986670d421bc438b86830fc6252430c8096803700042a081bb10de1224262843d09e2195c1474019800212a40dd84710b260d2c0138b610b8625940ca86a90e321dbc2df84290236188c4dd8465003601c2007c001000e00140788365001e0b7c07f8019003a02a2011c00111621fbc319833b00461f242a089f1045a29bc01281ed1191009600280f105ea04840354023800200141b388390fde22c43d68023004a0224010834514de10943b584e4804b001c45886331072178c24f808b00560e840f1844511021572011c007012a0012001c001000a000c011830f00121e5c410883f0f5a22c404684cf08de1d3401281bb01b200bc3d984ef093e122407286a1089100be000854108de133c2c987170e46224c20385950c4a243c500822b023a27042ec837a804b000404680e301aa0b442b6889705de2db2004c00d011e043423b84af096e015c00480a1006a2a52011c001000610cc0028023107e1eb445887ef0f9208b42a08363080e038c329846680470004001800d08660014047810d004614ec59688b10fde1f240508363018203da011c08f096e12bc23b80d100120192001c00501fa0094000824d107e1eb4458832f0046000a012c0fd000e00340478477095e12dc0048060800b001436d401d854e0074042401f8cee2842005c35d000e0494039400590aa009400587af000a20ec06d84a90376215403c80510479001642a80051495006e0b587ba80172154012800a802327a401e400b90aa18140008855000a002c03c8049005e08f4173801111da05043cd88250f5e2afc420832b0711002e42a823d00022154458800500361e6c41287af00aa01e40248841005e20ec07083890fe200cc00f81c302a6002c111823b0f9607b416885410d15007e000885500361ebc458805500f221040028049005e20ec412879b07121fc421380e108de00c43e582ef11620d1440c801e8063000442a8079108220943d7879b000a0124017883b07121fc4178803101022aba019c00100aa22c41b7837d121e0d14283403185ca0bcc3a180ab0106100c1cb402f800a003424180a700c20f9c1f484b90349006e00088551162011400280310f3620943d7883b08e20154070801b0362072c0a980791082133c1c484270fe2286c4b4811304820bcc01d87428037000442a803110761ebc23888b1006600bc11f8079003621041b7809d084e243c24f8b6915ed00ce00088550f5e0154018883b104a1e6c3f8838900f2210200dc079028e0e4c1798033006e061c00d810e806f00041c982db01860922019c29f0542028a018c005001a120c01880a7001e0182018c001001a00141e28787021a085c08280f301d20e7a00bc47f12a5004600380170022012a017c147000e0b7c07f8265083a08ec4b481530b99008617b8021008e010c1f54021800205cc17b83ef000e0d4c17a809107d6200402d82670496077c1bf401d89b220ca007c0ff000e00fc007400380be019c20d800d08a10006000830b000218040014015837606aa001c00305ce00041858003002a078c03c86350a96181411e88b100660bbc50b85d90f5e2104070805502b61a8418240158002152c01740038002000c185800101be152c17585d305da0fb41cf84da8007000418580150006181200ac6350001000e000830b047a22c405c80210006048c3d780af16b20b62001c0330002005403c87af0002152c2e98469049a22c402280e10fe2210403e82a908da029400188c306ee129c18281d304660072017c0b302220f242e940218002))) (q (ReplayFast.packedGroup 3 0x127c537883f0bb22d2c267842714021dbc3ba88650cf21c1438f843f09f62424268803c801300042c98007011a150445888210f2e000c002800d090a002400582ef107e29bc26785d914021ddc3ba87730d7e1a6c385801305a201d42d785b30ae2108c0ae837506e61b2c2518161085a191a009c00d0132007a003c005099600043f788b110421e5c2c9801b000e1f242a0822d16020b4445e86850d1221bc295874b062a16ca003c001003622c42c987ef002620e402288210f2e000c09f8005000e018c00e883f1696133c213803906ce072447f826b059220040c88021068a29bc27285d906e21ddc3b787750ee6) (q (ReplayFast.packedGroup 2 0x421384cf011a0b4445881ed0b260c3c0228821027e0d9c1778a6f068a176450088970eee1dbc3ba856d0d5619e4382871f0bc60c1c27d8909093e0042006c001002e0bbc09981c9130229bc07388cd1312088c00a82e10d41002e00080091072164c003830f116201144108003027e001407282ef0032) (ReplayFast.packedGroup 1 0xcdc0028601000a0b04001800501da00142658001000e02342a088b110421e5c0018005001220e400581ed001a20fc5a580110c621bc400786f68023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h62 h89 h92 h100 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4069 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,(R u101 Z1933 101),(R u128 Z3303 128)⟩,⟨Z290,(R Z1049 u5 5),(R u100 Z2260 100),Z3505⟩,⟨Z482,(R (R Z1310 u25 25) u58 58),Z2544,Z3719⟩,⟨Z675,Z1582,Z2788,Z3905⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4097 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,Z915,(R u56 Z2025 56),Z3335⟩,⟨(R u7 Z343 7),Z1118,Z2330,Z3563⟩,⟨Z505,(R u89 Z1379 89),Z2594,Z3763⟩,⟨(R u7 Z723 7),Z1712,(R u56 Z2863 56),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4145 u62 62),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,(R Z2141 u58 58),Z3392⟩,⟨(R u89 (R u65 Z421 65) 89),(R u71 Z1171 71),Z2377,Z3598⟩,⟨Z547,(R Z1497 u125 125),(R u56 Z2654 56),Z3803⟩,⟨(R Z779 u32 32),(R Z1788 u36 36),(R u57 Z2926 57),(R Z3984 u32 32)⟩⟩,⟨⟨(R u100 Z186 100),Z1003,(R (R Z2219 u105 105) u123 123),Z3445⟩,⟨Z456,Z1220,Z2444,Z3663⟩,⟨Z609,Z1539,(R u37 Z2716 37),Z3854⟩,⟨(R u89 (R u65 Z851 65) 89),(R u100 Z1870 100),(R u128 Z3200 128),(R Z4019 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4073 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,(R u101 Z1939 101),(R u128 (R Z3314 u120 120) 128)⟩,⟨(R u7 Z304 7),(R Z1070 u69 69),(R u100 Z2266 100),Z3510⟩,⟨Z486,(R Z1314 u58 58),Z2557,Z3732⟩,⟨Z701,(R u128 Z1641 128),Z2799,Z3914⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4102,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u57 Z2070 57),Z3352⟩,⟨(R u71 Z362 71),Z1126,Z2342,Z3569⟩,⟨Z519,Z1397,Z2615,Z3776⟩,⟨(R u71 Z740 71),Z1732,(R u56 Z2875 56),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4153,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z2161,Z3422⟩,⟨Z440,Z1182,Z2382,Z3604⟩,⟨Z571,Z1508,Z2677,Z3827⟩,⟨Z796,(R u100 Z1846 100),(R u57 Z3012 57),(R Z3996 u60 60)⟩⟩,⟨⟨Z259,(R Z1020 u92 92),Z2223,Z3452⟩,⟨Z460,(R u121 (R u89 Z1268 89) 121),(R Z2456 u64 64),Z3670⟩,⟨(R Z623 u5 5),Z1544,(R u101 Z2742 101),Z3875⟩,⟨Z868,(R u101 Z1892 101),Z3226,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4078 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,(R u37 (R u7 Z1971 7) 37),Z3321⟩,⟨(R u71 Z330 71),Z1076,(R u37 Z2278 37),Z3519⟩,⟨Z491,Z1346,(R Z2565 u58 58),Z3741⟩,⟨Z705,(R u128 Z1652 128),(R u56 Z2808 56),Z3926⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4128 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z2086,Z3376⟩,⟨(R u71 Z370 71),(R u7 Z1137 7),Z2362,Z3575⟩,⟨Z526,Z1449,(R (R Z2641 u113 113) u123 123),Z3783⟩,⟨Z758,(R u100 Z1750 100),(R (R u56 Z2883 56) u64 64),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4159 u60 60),(R Z163 u36 36),(R Z163 u36 36)⟩,Z974,(R (R Z2168 u105 105) u122 122),Z3430⟩,⟨Z446,(R u56 Z1195 56),Z2389,Z3632⟩,⟨Z594,Z1528,(R u100 Z2687 100),Z3831⟩,⟨Z809,(R u100 Z1858 100),(R u128 Z3095 128),(R Z4002 u32 32)⟩⟩,⟨⟨Z265,Z1024,Z2236,Z3460⟩,⟨Z472,(R u121 (R u89 Z1276 89) 121),(R Z2461 u64 64),Z3707⟩,⟨Z631,Z1566,(R u56 Z2757 56),Z3883⟩,⟨Z877,(R u101 (R Z1904 u69 69) 101),(R Z3233 u64 64),(R Z4048 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,Z908,(R u101 (R u71 Z1997 71) 101),Z3327⟩,⟨(R u7 Z339 7),Z1101,(R u101 Z2304 101),Z3531⟩,⟨Z497,(R Z1364 u25 25),(R (R Z2589 u113 113) u122 122),Z3759⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),(R Z2853 u120 120),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4137 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,Z2132,Z3385⟩,⟨(R u1 Z398 1),(R u7 Z1146 7),Z2373,Z3589⟩,⟨Z540,(R Z1472 u25 25),(R (R Z2646 u113 113) u123 123),Z3789⟩,⟨Z769,Z1758,(R u57 Z2920 57),(R Z3978 u62 62)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4167 u62 62),(R u100 Z182 100),(R u100 Z182 100)⟩,Z994,Z2193,Z3436⟩,⟨Z452,Z1209,Z2432,Z3645⟩,⟨(R Z598 u92 92),Z1535,Z2700,Z3837⟩,⟨(R u65 Z840 65),(R u100 Z1866 100),(R u57 Z3118 57),(R Z4014 u60 60)⟩⟩,⟨⟨(R Z269 u5 5),Z1032,Z2252,Z3477⟩,⟨Z478,Z1288,(R u57 Z2499 57),Z3713⟩,⟨(R Z651 u69 69),Z1572,(R u56 Z2769 56),Z3898⟩,⟨Z881,(R u37 Z1913 37),(R u128 Z3291 128),Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4070 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,(R u101 Z1934 101),(R u128 Z3306 128)⟩,⟨Z293,Z1051,(R u100 Z2263 100),Z3506⟩,⟨Z483,(R (R Z1311 u25 25) u58 58),Z2545,Z3721⟩,⟨Z678,Z1584,Z2796,Z3906⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4098 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u56 Z2031 56),Z3337⟩,⟨(R u7 Z344 7),Z1121,Z2333,Z3564⟩,⟨Z512,(R u89 Z1381 89),Z2597,Z3764⟩,⟨(R u7 Z725 7),Z1729,(R u56 Z2865 56),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4150 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,(R Z2142 u58 58),Z3395⟩,⟨(R u65 Z424 65),(R u71 Z1172 71),Z2378,Z3601⟩,⟨Z548,Z1500,(R u56 Z2660 56),Z3805⟩,⟨Z787,(R u100 Z1799 100),(R (R u57 (R Z2929 u25 25) 57) u58 58),Z3986⟩⟩,⟨⟨(R u100 Z187 100),(R Z1017 u92 92),(R (R Z2220 u105 105) u123 123),Z3446⟩,⟨Z457,Z1222,Z2446,Z3665⟩,⟨Z612,Z1540,Z2722,Z3861⟩,⟨Z864,(R u37 (R Z1888 u5 5) 37),(R (R Z3209 u122 122) u125 125),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4074 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R u101 Z1940 101),Z3317⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1072 u69 69),(R u100 Z2267 100),Z3512⟩,⟨Z487,(R u89 Z1322 89),Z2560,Z3733⟩,⟨Z702,(R u128 Z1642 128),(R Z2803 u120 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,Z924,(R u57 Z2074 57),Z3353⟩,⟨(R u71 Z363 71),Z1127,Z2344,Z3570⟩,⟨Z522,Z1402,Z2616,Z3778⟩,⟨(R u71 Z742 71),(R Z1734 u36 36),(R u56 Z2878 56),Z3953⟩⟩,⟨⟨⟨Z141,(R Z4155 u60 60),Z141,Z141⟩,Z969,(R (R Z2164 u105 105) u122 122),Z3424⟩,⟨Z441,(R u56 Z1186 56),Z2383,Z3610⟩,⟨Z572,Z1517,(R u100 Z2681 100),Z3828⟩,⟨Z798,(R u100 Z1849 100),(R u57 Z3013 57),(R Z3997 u62 62)⟩⟩,⟨⟨Z261,(R Z1021 u92 92),Z2224,Z3454⟩,⟨Z467,(R u121 (R u89 Z1270 89) 121),(R Z2458 u64 64),Z3674⟩,⟨(R Z625 u5 5),Z1545,(R (R Z2748 u113 113) u125 125),Z3880⟩,⟨Z873,(R u101 Z1898 101),Z3227,(R Z4035 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,Z905,(R u37 (R u7 Z1973 7) 37),Z3322⟩,⟨(R u71 (R Z333 u69 69) 71),Z1078,(R u37 Z2281 37),Z3521⟩,⟨Z493,Z1358,(R Z2566 u58 58),Z3742⟩,⟨(R u7 Z710 7),(R Z1653 u92 92),(R u56 Z2811 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4129 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,Z2117,Z3380⟩,⟨Z386,(R u7 Z1139 7),Z2365,Z3577⟩,⟨Z529,Z1450,(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z759,(R u100 Z1752 100),(R (R u56 Z2884 56) u64 64),Z3967⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4160 u62 62),(R Z164 u36 36),(R Z164 u36 36)⟩,Z986,(R Z2169 u122 122),Z3432⟩,⟨Z447,(R u56 Z1198 56),Z2392,Z3633⟩,⟨(R Z595 u92 92),Z1529,Z2688,Z3832⟩,⟨(R u1 Z814 1),(R u100 Z1859 100),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4004⟩⟩,⟨⟨Z266,Z1025,(R (R Z2248 u36 36) u60 60),Z3463⟩,⟨Z473,(R u121 (R u89 Z1277 89) 121),(R u57 Z2490 57),Z3708⟩,⟨Z635,Z1568,Z2760,Z3884⟩,⟨Z878,(R u37 Z1907 37),(R Z3234 u64 64),(R Z4050 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,Z909,(R u101 (R u71 Z1999 71) 101),Z3328⟩,⟨(R u7 Z340 7),Z1102,(R u101 Z2311 101),Z3534⟩,⟨Z499,(R Z1365 u25 25),(R (R Z2591 u113 113) u122 122),Z3760⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),(R Z3935 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4138 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,Z2135,Z3386⟩,⟨(R Z410 u25 25),(R u7 Z1148 7),Z2374,Z3591⟩,⟨Z541,(R Z1473 u25 25),Z2647,Z3791⟩,⟨Z771,Z1763,(R u57 Z2921 57),Z3980⟩⟩,⟨⟨(R u100 Z183 100),Z995,Z2194,Z3437⟩,⟨Z453,Z1210,Z2435,Z3649⟩,⟨Z599,Z1536,(R u37 Z2703 37),Z3839⟩,⟨(R u65 Z843 65),(R u100 Z1867 100),(R u57 Z3124 57),(R Z4015 u62 62)⟩⟩,⟨⟨(R Z270 u5 5),Z1038,Z2253,Z3498⟩,⟨Z479,Z1299,(R u57 Z2503 57),Z3715⟩,⟨Z652,(R Z1574 u32 32),Z2772,Z3900⟩,⟨Z882,(R u37 Z1915 37),(R u128 Z3294 128),(R Z4065 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4071 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,Z895,(R u101 Z1937 101),(R u128 Z3309 128)⟩,⟨(R Z295 u69 69),Z1054,(R u100 Z2264 100),Z3508⟩,⟨Z484,(R (R Z1312 u25 25) u58 58),Z2548,Z3722⟩,⟨Z682,Z1585,Z2797,(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4099 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R Z2061 u120 120),Z3339⟩,⟨Z360,Z1123,Z2336,Z3566⟩,⟨Z514,(R (R Z1392 u92 92) u123 123),Z2606,Z3773⟩,⟨Z728,Z1730,(R u56 Z2866 56),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4151 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,(R Z2143 u58 58),Z3403⟩,⟨(R u89 (R u65 Z427 65) 89),(R u71 Z1174 71),Z2379,Z3602⟩,⟨Z569,Z1505,Z2675,Z3823⟩,⟨Z790,Z1817,(R u57 Z3010 57),Z3993⟩⟩,⟨⟨Z188,(R Z1018 u92 92),(R Z2221 u123 123),Z3449⟩,⟨Z458,Z1225,Z2450,Z3666⟩,⟨Z615,Z1541,(R u101 Z2729 101),Z3866⟩,⟨Z865,(R u101 Z1890 101),Z3211,(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4076 u32 32) u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z902,(R u101 Z1941 101),Z3318⟩,⟨(R u71 Z320 71),(R Z1074 u69 69),(R u100 Z2269 100),Z3514⟩,⟨Z488,(R (R Z1340 u92 92) u122 122),(R Z2562 u58 58),Z3735⟩,⟨Z703,(R u128 Z1647 128),Z2806,Z3922⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4126 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z926,(R u57 Z2076 57),Z3359⟩,⟨(R u71 Z367 71),Z1128,(R Z2354 u62 62),Z3572⟩,⟨Z523,Z1408,Z2618,Z3780⟩,⟨(R u71 Z748 71),(R Z1735 u36 36),(R (R u56 Z2880 56) u64 64),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z155,(R Z4156 u62 62),Z155,Z155⟩,Z970,(R (R Z2166 u105 105) u122 122),Z3425⟩,⟨Z443,(R u56 Z1189 56),Z2385,Z3613⟩,⟨Z577,(R (R Z1524 u32 32) u62 62),Z2682,Z3829⟩,⟨Z801,(R u100 Z1852 100),(R u57 Z3014 57),Z3998⟩⟩,⟨⟨Z263,(R Z1022 u92 92),Z2227,Z3456⟩,⟨Z469,(R u121 (R u89 Z1271 89) 121),(R Z2459 u64 64),Z3675⟩,⟨Z628,Z1546,Z2753,Z3881⟩,⟨Z875,(R u101 Z1899 101),Z3231,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z906,(R u37 (R u7 Z1974 7) 37),Z3324⟩,⟨Z334,Z1098,(R u37 Z2291 37),Z3524⟩,⟨Z494,Z1359,(R Z2567 u58 58),Z3756⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1666 1) 37),(R u56 Z2813 56),Z3930⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,Z2122,Z3382⟩,⟨Z387,(R u7 Z1143 7),Z2367,Z3578⟩,⟨Z535,(R Z1469 u25 25),(R (R Z2644 u113 113) u123 123),Z3786⟩,⟨Z762,(R u100 Z1753 100),(R (R u56 Z2885 56) u64 64),Z3970⟩⟩,⟨⟨⟨Z179,(R (R Z4165 u60 60) u62 62),Z179,Z179⟩,Z992,Z2170,Z3433⟩,⟨Z450,(R u56 Z1201 56),Z2394,Z3641⟩,⟨(R Z596 u92 92),Z1530,(R u100 Z2689 100),Z3833⟩,⟨(R u1 Z817 1),(R u100 Z1861 100),(R u57 Z3116 57),Z4008⟩⟩,⟨⟨Z267,Z1028,Z2250,Z3467⟩,⟨Z476,(R u121 (R u89 Z1279 89) 121),(R u57 Z2493 57),Z3710⟩,⟨Z641,Z1569,(R u56 Z2765 56),Z3885⟩,⟨Z879,(R u37 Z1910 37),(R Z3235 u64 64),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,Z910,(R u101 (R u71 Z2000 71) 101),Z3332⟩,⟨(R u7 Z341 7),Z1112,(R (R Z2325 u105 105) u125 125),Z3545⟩,⟨Z500,(R Z1367 u25 25),(R (R Z2592 u113 113) u122 122),Z3761⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R Z2857 u120 120),(R Z3936 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4140,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R Z2138 u58 58),Z3388⟩,⟨(R u65 Z415 65),(R u7 Z1149 7),Z2375,Z3593⟩,⟨Z545,(R u89 Z1485 89),(R u56 Z2648 56),Z3792⟩,⟨Z773,Z1765,(R u57 Z2923 57),Z3981⟩⟩,⟨⟨Z184,Z996,Z2195,Z3439⟩,⟨Z454,Z1213,Z2437,Z3651⟩,⟨Z602,Z1537,(R u37 Z2710 37),Z3840⟩,⟨(R u89 (R u65 Z845 65) 89),(R u100 Z1868 100),(R u128 Z3198 128),Z4016⟩⟩,⟨⟨Z285,(R Z1044 u5 5),(R u100 Z2257 100),Z3500⟩,⟨Z480,Z1300,Z2511,Z3716⟩,⟨Z657,Z1580,Z2784,Z3902⟩,⟨Z884,Z1931,(R u128 Z3297 128),(R Z4066 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,Z897,(R u101 Z1938 101),(R u128 (R Z3311 u120 120) 128)⟩,⟨(R Z296 u69 69),Z1058,Z2265,Z3509⟩,⟨Z485,(R (R Z1313 u25 25) u58 58),Z2551,Z3724⟩,⟨Z699,Z1586,Z2798,(R Z3910 u32 32)⟩⟩,⟨⟨⟨Z61,(R Z4100 u62 62),Z61,Z61⟩,Z921,(R u57 Z2067 57),Z3351⟩,⟨(R u71 Z361 71),Z1124,Z2340,Z3568⟩,⟨Z515,Z1396,Z2610,Z3775⟩,⟨(R u71 Z736 71),Z1731,(R u56 Z2869 56),Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4152,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z2156,Z3408⟩,⟨(R u89 (R u65 Z430 65) 89),Z1177,Z2381,Z3603⟩,⟨Z570,Z1506,(R u100 Z2676 100),Z3826⟩,⟨Z795,(R u100 Z1845 100),(R u57 Z3011 57),Z3994⟩⟩,⟨⟨Z247,Z1019,(R (R Z2222 u105 105) u123 123),Z3451⟩,⟨Z459,(R u121 (R u89 Z1265 89) 121),Z2453,Z3668⟩,⟨(R Z621 u5 5),Z1542,(R u101 Z2736 101),Z3868⟩,⟨Z866,(R u101 Z1891 101),Z3225,(R Z4032 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4077 u32 32) u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,(R u37 (R u7 Z1962 7) 37),Z3319⟩,⟨(R u71 Z321 71),(R Z1075 u69 69),Z2276,Z3515⟩,⟨Z490,Z1341,(R Z2563 u58 58),Z3739⟩,⟨Z704,(R u128 Z1648 128),(R u56 Z2807 56),Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4127 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,(R u57 Z2080 57),Z3372⟩,⟨(R u71 Z369 71),(R u7 Z1135 7),Z2361,Z3574⟩,⟨Z525,Z1447,Z2619,Z3782⟩,⟨(R u71 Z749 71),(R u100 Z1749 100),(R (R u56 Z2881 56) u64 64),(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,Z973,(R (R Z2167 u105 105) u122 122),Z3427⟩,⟨Z444,Z1194,Z2388,Z3620⟩,⟨(R Z593 u92 92),(R (R Z1526 u32 32) u62 62),(R u100 Z2683 100),Z3830⟩,⟨Z806,(R u100 Z1853 100),(R u57 Z3015 57),Z4001⟩⟩,⟨⟨Z264,Z1023,Z2230,Z3458⟩,⟨Z470,(R u121 (R u89 Z1274 89) 121),(R Z2460 u64 64),Z3701⟩,⟨Z629,Z1553,(R u56 Z2754 56),Z3882⟩,⟨Z876,(R u101 Z1901 101),(R Z3232 u64 64),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z907,(R u101 (R u71 Z1988 71) 101),Z3325⟩,⟨(R u7 Z338 7),Z1099,Z2299,Z3530⟩,⟨Z496,(R Z1363 u25 25),(R (R Z2588 u113 113) u122 122),Z3758⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z2126,Z3384⟩,⟨(R u1 Z389 1),(R u7 Z1145 7),Z2372,Z3579⟩,⟨Z538,(R Z1470 u25 25),(R Z2645 u123 123),Z3787⟩,⟨Z765,(R u100 Z1754 100),(R u57 Z2919 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z181,(R Z4166 u60 60),Z181,Z181⟩,Z993,Z2191,Z3434⟩,⟨Z451,(R Z1203 u32 32),Z2421,Z3644⟩,⟨(R Z597 u92 92),Z1532,(R u100 Z2693 100),Z3835⟩,⟨(R Z833 u25 25),(R u100 Z1865 100),(R u57 Z3117 57),Z4009⟩⟩,⟨⟨(R Z268 u5 5),Z1030,(R u100 Z2251 100),Z3469⟩,⟨Z477,(R u121 (R u89 Z1280 89) 121),(R u57 Z2497 57),Z3712⟩,⟨(R Z647 u69 69),Z1571,(R u56 Z2766 56),Z3886⟩,⟨Z880,(R u37 Z1912 37),(R Z3236 u64 64),(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4094,(R u1 Z41 1),(R u1 Z41 1)⟩,Z913,Z2011,Z3333⟩,⟨(R u7 Z342 7),Z1114,Z2329,Z3547⟩,⟨Z503,(R u89 Z1378 89),(R Z2593 u122 122),Z3762⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R u56 Z2862 56),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4144 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,(R Z2140 u58 58),Z3390⟩,⟨(R u65 Z418 65),(R u71 Z1167 71),Z2376,Z3596⟩,⟨Z546,Z1487,Z2651,Z3801⟩,⟨Z776,(R Z1787 u36 36),(R u57 Z2924 57),Z3982⟩⟩,⟨⟨(R u100 Z185 100),Z1000,(R (R Z2217 u105 105) u123 123),Z3443⟩,⟨Z455,Z1219,Z2439,Z3661⟩,⟨Z605,Z1538,(R u37 Z2712 37),Z3841⟩,⟨(R u65 Z849 65),(R u100 Z1869 100),(R u128 Z3199 128),Z4017⟩⟩,⟨⟨Z287,(R Z1046 u5 5),(R u100 Z2258 100),Z3501⟩,⟨Z481,(R Z1309 u25 25),Z2541,Z3718⟩,⟨Z674,Z1581,Z2786,Z3904⟩,⟨Z891,(R u101 Z1932 101),(R u128 Z3302 128),(R Z4068 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
