import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 116561655005256) (lf 96218610196643) (lf 96218610196643)) (lf 1794255) (lf 136904835915977)) (node (node (lf 1302663) (lf 3162479) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14430134419) (lf 7449927727)) (node (node (lf 47830836387863) (lf 16912449543) (lf 47830836387863) (lf 47830836387863)) (lf 12953493673) (lf 9150562459341049888920) (lf 1007707)) (node (node (lf 53330676293663) (lf 117659287601196) (lf 53330676293663) (lf 53330676293663)) (lf 55530505183301) (lf 6778806307) (lf 3522835))) (node (node (node (lf 4630618117) (lf 3260753) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 16107044943) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 15906513101) (lf 109412288176133265261609002)) (node (node (lf 14026940553) (lf 3252619) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 117112149942421) (lf 111225344864161882050265136)) (node (node (lf 10330573011789929414664) (lf 126454038577176) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3959857197) (lf 53332555767885) (lf 7449862207)) (node (node (lf 123705863938193) (lf 123157382692916) (lf 123705863938193) (lf 123705863938193)) (lf 125907840311429) (lf 59930162274341) (lf 3359007))) (node (node (node (lf 581639) (lf 3178845) (lf 581639) (lf 581639)) (node (lf 1053944579064422562) (lf 131955757547606) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 11289668610479358230546) (lf 9076798002144061571270) (lf 1007715)) (node (node (lf 981886983952621714) (lf 123155772080156) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592303) (lf 6376087639) (lf 1157563659344281824)) (node (node (lf 1351717) (lf 16644522042) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 1892455) (lf 3522857))) (node (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 138554572243056) (lf 3288719399) (lf 3288719399)) (lf 123709085524113) (lf 132507057627309)) (node (node (lf 117108525670547) (lf 1597575) (lf 117108525670547) (lf 117108525670547)) (lf 1466535) (lf 53332287234073) (lf 7986798679)) (node (node (lf 6375612447) (lf 117659019165736) (lf 6375612447) (lf 6375612447)) (lf 12953575585) (lf 12986944727638820388896) (lf 3482023)) (node (node (lf 125905692565667) (lf 1695811) (lf 125905692565667) (lf 125905692565667)) (lf 7969930299079227113608) (lf 62129454243941) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 126457259802696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1925339) (lf 136904835899593)) (node (node (lf 2214731785) (lf 3309935) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 51133264076883) (lf 1080995317913796814)) (node (node (lf 14429708439) (lf 94568200896536) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 6376104027) (lf 8389615709)) (node (node (lf 53330676293661) (lf 131952938975276) (lf 53330676293661) (lf 53330676293661)) (lf 55531042086981) (lf 15772459235) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 11879653543) (lf 16912449615) (lf 11879653543) (lf 11879653543)) (lf 1062963875027648652) (lf 16040943843)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390276241) (lf 972894631594852500) (lf 141303419363565)) (node (node (lf 10268876937) (lf 92369446043676) (lf 10268876937) (lf 10268876937)) (lf 4362510365) (lf 53332555702301) (lf 1720442135247568958)) (node (node (lf 1335331) (lf 16644472884) (lf 1335331) (lf 1335331)) (lf 8412634141899923931268) (lf 13134568224772871192612) (lf 3522851))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (lf 53331750363153) (lf 110016824868412175078228012)) (node (node (lf 15944596496389) (lf 10469212167) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 9076798002144061472918) (lf 811059)) (node (node (lf 85837127537679366701088780) (lf 16644276252) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 11732417495893935505438) (lf 123710025195735) (lf 3162371)) (node (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (lf 99135754527527676485877828) (lf 108203214782563847118569510) (lf 3391789))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 8855446076609906966672) (lf 139104127393965)) (node (node (lf 99516339626117) (lf 14227767303) (lf 99516339626117) (lf 99516339626117)) (lf 1368215) (lf 119311441764505) (lf 16577781975)) (node (node (lf 86441664369572614550798358) (lf 131952670539816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197630113) (lf 141302345441489) (lf 3178761)) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (lf 8560262142083443753096) (lf 62129454243881) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 14227767375) (lf 57727112241189) (lf 57727112241189)) (lf 6241787981) (lf 136905372803241)) (node (node (lf 5436219409) (lf 3441009) (lf 5436219409) (lf 5436219409)) (lf 62125695672361) (lf 51133264076821) (lf 1974385)) (node (node (lf 13745439023113) (lf 10201096216) (lf 13745439023113) (lf 13745439023113)) (lf 104466155454618) (lf 14967070875) (lf 17181941996)) (node (node (lf 53330676293649) (lf 105565196386356) (lf 53330676293649) (lf 53330676293649)) (lf 117111747322053) (lf 15772442787) (lf 3408153))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380318609451) (lf 125358553464916) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 778319) (lf 1941613)) (node (node (lf 82814444134824463330082835) (lf 3473789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030833297) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 10404369013426501156891) (lf 105563585773596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 8389140509) (lf 105181121531399715726917660) (lf 141304224751809)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 56630687899719) (lf 130307766132933) (lf 3227943))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 126459138850916) (lf 97318390243469) (lf 97318390243469)) (lf 101553901283135817486237712) (lf 139104127639781)) (node (node (lf 46730922074117) (lf 11543085063) (lf 46730922074117) (lf 46730922074117)) (lf 12550824099) (lf 48934106603593) (lf 2023635)) (node (node (lf 720662262378037388) (lf 102265856147496) (lf 720662262378037388) (lf 720662262378037388)) (lf 12953575599) (lf 1004422578034032798) (lf 3252619)) (node (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 114912455614661) (lf 127008828350631) (lf 3326257))) (node (node (node (lf 918828891648401540) (lf 3539303) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702699) (lf 5704933395) (lf 7584211051)) (node (node (lf 6641530511650192507012) (lf 15033171975) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482905) (lf 136903762043033) (lf 16712130777)) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (lf 680003) (lf 1153045214564909264) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 16107044931) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 876621) (lf 57731139051561) (lf 3506497)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786647049) (lf 15034081376) (lf 26940786647049) (lf 26940786647049)) (lf 5167947789) (lf 9150666052578913616040)) (node (node (lf 11879456909) (lf 3539313) (lf 11879456909) (lf 11879456909)) (lf 62126769446953) (lf 12544182333624451366932) (lf 62129856716849)) (node (node (lf 48929945329673) (lf 116558433779736) (lf 48929945329673) (lf 48929945329673)) (lf 4362559541) (lf 68725987057755) (lf 8255299679)) (node (node (lf 123708011454623) (lf 12080242740) (lf 123708011454623) (lf 123708011454623)) (lf 117111478853765) (lf 59930162520101) (lf 3522841))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 138552693194836) (lf 129205167038635) (lf 129205167038635)) (lf 1827023) (lf 68727060930661)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (lf 3959857203) (lf 103367511432038939215052822) (lf 1007735)) (node (node (lf 120407060603027) (lf 10469629980) (lf 120407060603027) (lf 120407060603027)) (lf 11658900736126495326236) (lf 6510338139) (lf 141303956250849)) (node (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (lf 127008023060679) (lf 1062977070778040484) (lf 3408169))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 131956831289446) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132506252353741) (lf 132507057823949)) (node (node (lf 83418980840616371454885892) (lf 12482723847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3557072917) (lf 48934106505241) (lf 135255098540210)) (node (node (lf 87971467526284) (lf 109962437656616) (lf 87971467526284) (lf 87971467526284)) (lf 1581121) (lf 53332689952801) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 131954281152576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107668906183) (lf 9076843046387410583718) (lf 3424565))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 14430150867) (lf 7584210991)) (node (node (lf 7822230220957885309060) (lf 16107044871) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 2040001) (lf 136903762026649) (lf 1153058410315186392)) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (lf 1728707) (lf 1153045214162190496) (lf 3260687)) (node (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (lf 1695949) (lf 136904835916005) (lf 3227973))))) (node (node (node (node (node (lf 548883) (lf 3375433) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 117661166649416) (lf 127004935774371) (lf 127004935774371)) (lf 1925327) (lf 136904835915945)) (node (node (lf 1695903) (lf 3211631) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14698569875) (lf 110620845065368920025317422)) (node (node (lf 10256777031044682629126) (lf 16912539772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953493657) (lf 9150593986187843141784) (lf 1007675)) (node (node (lf 18143888220177) (lf 123156845821996) (lf 18143888220177) (lf 18143888220177)) (lf 55531042054213) (lf 7181492323) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (node (lf 10920940888539839889416) (lf 16107823216) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15906480325) (lf 16040960235)) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 10330573015638421454856) (lf 131951596797976) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 3959857181) (lf 68725987057749) (lf 1720442135784570974)) (node (node (lf 123708011454621) (lf 125356405981236) (lf 123708011454621) (lf 123708011454621)) (lf 125908377182341) (lf 13134568226422340206660) (lf 3178785))) (node (node (node (lf 1122439) (lf 3195229) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 16644751446) (lf 1417261) (lf 1417261)) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 15944596496403) (lf 3539327) (lf 15944596496403) (lf 15944596496403)) (lf 1482931) (lf 8191327264458147414166) (lf 1007699)) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (lf 4362592287) (lf 52232909938719) (lf 1157563659344150720)) (node (node (lf 29139809902627) (lf 138550948364346) (lf 29139809902627) (lf 29139809902627)) (lf 44535120453701) (lf 108203214782563847118798918) (lf 3195179))) (node (node (node (lf 9887797112474236461060) (lf 3506533) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 4228259887) (lf 16913465468) (lf 4228259887) (lf 4228259887)) (lf 132505178546321) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 13422362631) (lf 117110136283283) (lf 117110136283283)) (lf 1466519) (lf 123709622509781) (lf 16712130791)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 17248559295) (lf 141302345490649) (lf 3514795)) (node (node (lf 125906229436579) (lf 14227767363) (lf 125906229436579) (lf 125906229436579)) (lf 8560226109437932765320) (lf 57731273498697) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 1053962173398220994) (lf 136904835899561)) (node (node (lf 3288473609) (lf 3342703) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 51132995625029) (lf 1080995317913600174)) (node (node (lf 7895918115861830975622) (lf 98966247473176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228341803) (lf 6241869907) (lf 8389501021)) (node (node (lf 35736342700049) (lf 16644407340) (lf 35736342700049) (lf 35736342700049)) (lf 55531042021381) (lf 15369789603) (lf 3277079))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 16913129596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695823) (lf 16040943787)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 117112082825364) (lf 141303419347153)) (node (node (lf 7969714099905612644488) (lf 94568469331996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389140533) (lf 68725987057693) (lf 1720439936224313406)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (lf 8412670170696942895236) (lf 13134568226422339960868) (lf 3178789))) (node (node (node (lf 1122313) (lf 3342687) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 131956428636256) (lf 130304007577771) (lf 130304007577771)) (lf 62127843385361) (lf 132507057873125)) (node (node (lf 29139004497941) (lf 10470088732) (lf 29139004497941) (lf 29139004497941)) (lf 1532083) (lf 9076798001593970114710) (lf 679987)) (node (node (lf 88521223397525) (lf 138548935098396) (lf 88521223397525) (lf 88521223397525)) (lf 12953575611) (lf 123710025162911) (lf 3187075)) (node (node (lf 24741763391493) (lf 12885549120) (lf 24741763391493) (lf 24741763391493)) (lf 99135754527523827993837576) (lf 128108608643271) (lf 3457325))) (node (node (node (lf 112710479126669) (lf 3424615) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1728595) (lf 8855504637150434525356)) (node (node (lf 117108525670533) (lf 14228185172) (lf 117108525670533) (lf 117108525670533)) (lf 1107989973884518550) (lf 123709622509769) (lf 2023655)) (node (node (lf 10805829787) (lf 16644374568) (lf 10805829787) (lf 10805829787)) (lf 1153027620231053472) (lf 123709622460577) (lf 3211529)) (node (node (lf 125906229502117) (lf 15033172035) (lf 125906229502117) (lf 125906229502117)) (lf 647245) (lf 57731273269289) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 14228774996) (lf 26940786663433) (lf 26940786663433)) (lf 7315529805) (lf 9150666052579048063144)) (node (node (lf 82209907429036952849055752) (lf 3457393) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62126769446957) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 18143619768329) (lf 13087473688) (lf 18143619768329) (lf 18143619768329)) (lf 104466155389082) (lf 14698569883) (lf 2097405)) (node (node (lf 87046201075363972919820304) (lf 12080144436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 125907840344261) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (lf 909391) (lf 62129722712165)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (lf 132504104607913) (lf 103367511432038939215151174) (lf 9445818464107209818288)) (node (node (lf 10404369013426366930962) (lf 10469531676) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3557138461) (lf 105181121517887267174711324) (lf 141304224686305)) (node (node (lf 12013838499) (lf 12482895930) (lf 12013838499) (lf 12013838499)) (lf 98530627489893313900199942) (lf 130307766132901) (lf 3309863))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 131956697071716) (lf 130304007577765) (lf 130304007577765)) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 46732801155093) (lf 11543830572) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 48934106603545) (lf 1859795)) (node (node (lf 87971467575444) (lf 105564391079976) (lf 87971467575444) (lf 87971467575444)) (lf 12953575583) (lf 1843297) (lf 3260675)) (node (node (lf 55528088969221) (lf 123158187999296) (lf 55528088969221) (lf 55528088969221)) (lf 119310502125765) (lf 9076870068535266394310) (lf 3277107))) (node (node (node (lf 253969) (lf 3211625) (lf 253969) (lf 253969)) (lf 12819243183) (lf 6107619411) (lf 62129856929839)) (node (node (lf 7822122132367603810436) (lf 15033491552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 2039989) (lf 123709622493385) (lf 17249018089)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (lf 811075) (lf 1013431976446263456) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 16107724912) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 745539) (lf 62129453998121) (lf 3522881)))) (node (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 15301640271) (lf 57727112224777) (lf 57727112224777)) (lf 7315628109) (lf 1925227)) (node (node (lf 14026940557) (lf 3359091) (lf 14026940557) (lf 14026940557)) (lf 62125695639569) (lf 12544200348022960848916) (lf 62129722499121)) (node (node (lf 48930482233353) (lf 117657945423896) (lf 48930482233353) (lf 48930482233353)) (lf 4362559533) (lf 53332555816989) (lf 7986864223)) (node (node (lf 88521223381137) (lf 13893009460) (lf 88521223381137) (lf 88521223381137)) (lf 125907571875973) (lf 55531981545509) (lf 3195163))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 129205167055019) (lf 123159664394326) (lf 129205167055019) (lf 129205167055019)) (lf 1958095) (lf 62129722662989)) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (lf 3557187619) (lf 122610110881943) (lf 974947)) (node (node (lf 120409073885339) (lf 13892812828) (lf 120409073885339) (lf 120409073885339)) (lf 11658900732827557789724) (lf 6510338135) (lf 141303956250817)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (lf 7896134315035445444742) (lf 1044961022799544484) (lf 3424553))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062944631225090188) (lf 16644882534) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709085556881) (lf 132507057823917)) (node (node (lf 86321931657363) (lf 12483354682) (lf 86321931657363) (lf 86321931657363)) (lf 1387137825643986964) (lf 53332287332425) (lf 2023543)) (node (node (lf 1302559) (lf 11274936360) (lf 1302559) (lf 1302559)) (lf 4362592305) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 88255274414894044026257412) (lf 16644571200) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 128107132035269) (lf 9076870068535266164902) (lf 3473717))) (node (node (node (lf 1302673) (lf 3178861) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 14698586323) (lf 7449960551)) (node (node (lf 1237015) (lf 16107233392) (lf 1237015) (lf 1237015)) (lf 1384601) (lf 136904298930377) (lf 1024123)) (node (node (lf 1318945) (lf 11543371820) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 1859683) (lf 3293455)) (node (node (lf 56627600613411) (lf 16913031292) (lf 56627600613411) (lf 56627600613411)) (lf 1679555) (lf 128108608659657) (lf 3162439))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15503515811) (lf 123158724870216) (lf 15503515811) (lf 15503515811)) (lf 1794243) (lf 136905372803301)) (node (node (lf 927837191354318982) (lf 3244399) (lf 927837191354318982) (lf 927837191354318982)) (lf 1450033) (lf 8043744303020015894674) (lf 132507192090855)) (node (node (lf 14429659287) (lf 85772107743256) (lf 14429659287) (lf 14429659287)) (lf 16711688345) (lf 9150593986187708924056) (lf 8255266875)) (node (node (lf 35736342732825) (lf 125355869110316) (lf 35736342732825) (lf 35736342732825)) (lf 46734143692805) (lf 6913024035) (lf 3162391))) (node (node (node (lf 4630814725) (lf 3227987) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 2031695) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 13758931085) (lf 15906726115)) (node (node (lf 14027071633) (lf 3187075) (lf 14027071633) (lf 14027071633)) (lf 132503030849709) (lf 118761551708356) (lf 13577312605488242360368)) (node (node (lf 10330573015638421438472) (lf 16644243480) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 8389091381) (lf 53332555767837) (lf 1720442135784570942)) (node (node (lf 123708011454609) (lf 126455917625396) (lf 123708011454609) (lf 123708011454609)) (lf 8412670172896167502018) (lf 13134568226422340206628) (lf 3359011))) (node (node (node (lf 1237127) (lf 3244381) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 138552827412566) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 29138736029715) (lf 10200743943) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 9076798002144061571222) (lf 1007667)) (node (node (lf 2214830101) (lf 126454307012636) (lf 2214830101) (lf 2214830101)) (lf 4228341807) (lf 6376054815) (lf 1157563658807279808)) (node (node (lf 55528088969251) (lf 12885450816) (lf 55528088969251) (lf 55528088969251)) (lf 40136939708425) (lf 108203214782563847118798886) (lf 3244331))) (node (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 86321931657349) (lf 1695751) (lf 86321931657349) (lf 86321931657349)) (lf 1564839) (lf 119311441764553) (lf 16712130775)) (node (node (lf 6375596055) (lf 125355600674856) (lf 6375596055) (lf 6375596055)) (lf 141300197744801) (lf 141302345490641) (lf 3522821)) (node (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (lf 8560262138234951729288) (lf 57731273498665) (lf 3277119)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 16644636744) (lf 26940786663461) (lf 26940786663461)) (lf 1679437) (lf 128108474212521)) (node (node (lf 5435957257) (lf 3375473) (lf 5435957257) (lf 5435957257)) (lf 62126769446959) (lf 51132995624981) (lf 1080995317645164718)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 105015911211163) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (node (lf 53328528744465) (lf 138550008840236) (lf 53328528744465) (lf 53328528744465)) (lf 97926090784102505085681668) (lf 15772475619) (lf 3326231))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (lf 663631) (lf 15772442795)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 98966515908636) (lf 1269787) (lf 1269787)) (lf 4362444829) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 87650737709102135901454371) (lf 105565599039546) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8412670172895966150788) (lf 130307766132963) (lf 3195173))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125925) (lf 16644833376) (lf 130303739125925) (lf 130303739125925)) (lf 62128917192721) (lf 139104396091627)) (node (node (lf 46731190542357) (lf 11274616839) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 1777753) (lf 13651140118577370775602)) (node (node (lf 88521223397517) (lf 94569274638376) (lf 88521223397517) (lf 88521223397517)) (lf 106115691405487) (lf 1008928926708908190) (lf 3195139)) (node (node (lf 55528357437477) (lf 13893107776) (lf 55528357437477) (lf 55528357437477)) (lf 99135754527527676485877768) (lf 128108608643239) (lf 3457327))) (node (node (node (lf 95118293049477) (lf 3457383) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 5839167571) (lf 1957999)) (node (node (lf 117110136348821) (lf 14362001415) (lf 117110136348821) (lf 117110136348821)) (lf 1581237) (lf 136904298930391) (lf 2023639)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 565315) (lf 141302345441441) (lf 3326217)) (node (node (lf 125905692565637) (lf 15033983072) (lf 125905692565637) (lf 125905692565637)) (lf 630851) (lf 62129454227529) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 14362992726) (lf 57727649128487) (lf 57727649128487)) (lf 6241755205) (lf 8855486620552901755048)) (node (node (lf 9731940489) (lf 3482023) (lf 9731940489) (lf 9731940489)) (lf 62125695672337) (lf 12544200349672429731908) (lf 62129856946225)) (node (node (lf 48930482233367) (lf 109961363914776) (lf 48930482233367) (lf 48930482233367)) (lf 102816283967642) (lf 122060489244826) (lf 2072812)) (node (node (lf 106113677910173) (lf 13087703092) (lf 106113677910173) (lf 106113677910173)) (lf 112713432342661) (lf 1876069) (lf 3473689))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 102816082665643) (lf 131955623329876) (lf 102816082665643) (lf 102816082665643)) (lf 1712335) (lf 68727060930667)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497287824) (lf 103367511432038939215151126) (lf 9445818464106941382832)) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (lf 8389042221) (lf 1826911) (lf 141304224686273)) (node (node (lf 15235063971) (lf 116560715481146) (lf 15235063971) (lf 15235063971)) (lf 98531217785703672605851654) (lf 130307497435301) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 792728653582860428) (lf 16644866148) (lf 792728653582860428) (lf 792728653582860428)) (lf 132505178579145) (lf 139104127639725)) (node (node (lf 46732801187861) (lf 12080021511) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 53332287348809) (lf 1859763)) (node (node (lf 87971467575436) (lf 11274838056) (lf 87971467575436) (lf 87971467575436)) (lf 12819325103) (lf 53332690051153) (lf 3285391)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 128106595147973) (lf 9076870068535266394278) (lf 3375413))) (node (node (node (lf 253959) (lf 3228009) (lf 253959) (lf 253959)) (lf 16040468655) (lf 5839151123) (lf 7584211047)) (node (node (lf 7822230220957885309074) (lf 15301640199) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1581225) (lf 136904298930389) (lf 17249018073)) (node (node (lf 14966579355) (lf 11543273516) (lf 14966579355) (lf 14966579355)) (lf 1614019) (lf 1153045214564909216) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 2031683) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 876635) (lf 13282160193960349040712) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 15302516836) (lf 57727649128457) (lf 57727649128457)) (lf 7315496973) (lf 7449976939)) (node (node (lf 10805715081) (lf 3391859) (lf 10805715081) (lf 10805715081)) (lf 62126769446929) (lf 12544200349672429617172) (lf 13577312605488510992464)) (node (node (lf 10330320810210796666888) (lf 123155503644696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362559517) (lf 68725718605909) (lf 7986864191)) (node (node (lf 106113677893785) (lf 116560312827956) (lf 106113677893785) (lf 106113677893785)) (lf 125908377247941) (lf 59930430971973) (lf 3277083))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 125358687682646) (lf 129205167022243) (lf 129205167022243)) (lf 1712209) (lf 62129722662957)) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 119311441649815) (lf 974931)) (node (node (lf 120409073868947) (lf 116558702215196) (lf 120409073868947) (lf 120409073868947)) (lf 1564735) (lf 53332690001951) (lf 141303956119745)) (node (node (lf 15235113123) (lf 126456320278586) (lf 15235113123) (lf 15235113123)) (lf 8486430125394151096454) (lf 1062975421309026468) (lf 3457321))) (node (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693858444) (lf 138553901154406) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 132505178579089) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 12885426183) (lf 117108257235091) (lf 117108257235091)) (lf 12148056213) (lf 53332287332377) (lf 974951)) (node (node (lf 2214846487) (lf 13892911144) (lf 2214846487) (lf 2214846487)) (lf 4362592289) (lf 12986944728738600517664) (lf 3416479)) (node (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (lf 128107668906181) (lf 9076870067985174806694) (lf 3506485))) (node (node (node (lf 1433745) (lf 3195245) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 14295916691) (lf 61030076833839)) (node (node (lf 17044108140563) (lf 2031623) (lf 17044108140563) (lf 17044108140563)) (lf 2039977) (lf 136904298930329) (lf 8389615707)) (node (node (lf 35736342749209) (lf 13892943916) (lf 35736342749209) (lf 35736342749209)) (lf 1613893) (lf 6913040483) (lf 3326223)) (node (node (lf 56628003282983) (lf 13422420040) (lf 56628003282983) (lf 56628003282983)) (lf 1794253) (lf 136905372803303) (lf 3211591))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 125357748158536) (lf 15503581351) (lf 15503581351)) (lf 1925315) (lf 132506789388489)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 1744981) (lf 132507192058031)) (node (node (lf 14429642899) (lf 92369177608216) (lf 14429642899) (lf 14429642899)) (lf 1116998272785121432) (lf 1794139) (lf 2072701)) (node (node (lf 53328528777241) (lf 126455380754476) (lf 53328528777241) (lf 53328528777241)) (lf 55530236715013) (lf 15504023779) (lf 3211543))) (node (node (node (lf 78582687194285503361908741) (lf 3375445) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331913224) (lf 2031823) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 15906480269) (lf 15906726059)) (node (node (lf 14027202705) (lf 3219847) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 118761551708308) (lf 13577312604388730732592)) (node (node (lf 10268893333) (lf 138548666662936) (lf 10268893333) (lf 10268893333)) (lf 4362510381) (lf 68725987057741) (lf 1720442135784439870)) (node (node (lf 8265006124671624741008) (lf 131953475846196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7822338331541218279556) (lf 13134550210374361710628) (lf 3391779))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (lf 62128917192777) (lf 110016382146554406048989228)) (node (node (lf 46730922074131) (lf 10201653272) (lf 46730922074131) (lf 46730922074131)) (lf 12148170915) (lf 9076770979996205891734) (lf 811091)) (node (node (lf 6241361941) (lf 131951865233436) (lf 6241361941) (lf 6241361941)) (lf 4228341791) (lf 105784551419033653416149022) (lf 1157561459784024256)) (node (node (lf 55528894275619) (lf 13087801408) (lf 55528894275619) (lf 55528894275619)) (lf 44535120437257) (lf 108203214755541699262988326) (lf 3309867))) (node (node (node (lf 95117487743109) (lf 3359079) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 8855446076609906966728) (lf 130307497500845)) (node (node (lf 117108525703317) (lf 1695879) (lf 117108525703317) (lf 117108525703317)) (lf 1564823) (lf 136903762043093) (lf 2040055)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 12953460897) (lf 141302345490593) (lf 3547567)) (node (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (lf 8560262142083443769480) (lf 62129454243913) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 138551887888456) (lf 22542605918217) (lf 22542605918217)) (lf 5436448837) (lf 136905372803273)) (node (node (lf 5436088337) (lf 3408241) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 51133264076869) (lf 1076488969238724782)) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (lf 104466155454634) (lf 14967070931) (lf 17181941996)) (node (node (lf 53330676293657) (lf 102266661453876) (lf 53330676293657) (lf 53330676293657)) (lf 97926681079912863791333380) (lf 15504007331) (lf 3375385))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 647239) (lf 1071986469458690218)) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (lf 132504104607917) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 10404224882845128286226) (lf 102265050841116) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8389140525) (lf 51132995575837) (lf 141304224751841)) (node (node (lf 11208532131) (lf 12482797626) (lf 11208532131) (lf 11208532131)) (lf 1630279) (lf 128108474425541) (lf 3211559))) (node (node (node (lf 40133852209157) (lf 3408225) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 138553498501216) (lf 130303739125901) (lf 130303739125901)) (lf 101553310987325458780586000) (lf 132507057873069)) (node (node (lf 29138736029701) (lf 11275395112) (lf 29138736029701) (lf 29138736029701)) (lf 1466515) (lf 53332287348821) (lf 2023651)) (node (node (lf 86322065875085) (lf 98967321215016) (lf 86322065875085) (lf 86322065875085)) (lf 106115691405471) (lf 1008928926440472734) (lf 3227907)) (node (node (lf 29139809902597) (lf 116561118134336) (lf 29139809902597) (lf 29139809902597)) (lf 99135754527527676485861384) (lf 135805726957799) (lf 3309873))) (node (node (node (lf 112711552966797) (lf 3506535) (lf 112711552966797) (lf 112711552966797)) (lf 91277957943850287122169894) (lf 6107603027) (lf 62129856929895)) (node (node (lf 117110136283269) (lf 14362402902) (lf 117110136283269) (lf 117110136283269)) (lf 1482921) (lf 136903762043081) (lf 17249018103)) (node (node (lf 12819112095) (lf 98967589650476) (lf 12819112095) (lf 12819112095)) (lf 581699) (lf 141302345375905) (lf 3195149)) (node (node (lf 125906229436549) (lf 15301640259) (lf 125906229436549) (lf 125906229436549)) (lf 745549) (lf 62129454227497) (lf 3473729)))) (node (node (node (node (lf 1597603) (lf 3293515) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 15033172047) (lf 57727112241161) (lf 57727112241161)) (lf 7315497029) (lf 9150666052579047833768)) (node (node (lf 10805715085) (lf 3506545) (lf 10805715085) (lf 10805715085)) (lf 35737416572945) (lf 12544200349672429731860) (lf 62129856913489)) (node (node (lf 18143619751945) (lf 13892780056) (lf 18143619751945) (lf 18143619751945)) (lf 855786745484361882) (lf 53332555817045) (lf 17181941996)) (node (node (lf 123705863954589) (lf 109963242962996) (lf 123705863954589) (lf 123705863954589)) (lf 125908377215173) (lf 59930162520133) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 16644735060) (lf 102815948431523) (lf 102815948431523)) (lf 1695943) (lf 68726792478821)) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (lf 1466419) (lf 103367511405016791359471638) (lf 9445818463007429755056)) (node (node (lf 102814874558611) (lf 109961632350236) (lf 102814874558611) (lf 102814874558611)) (lf 8389042205) (lf 53332690034775) (lf 141304224555201)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 98531217821735768159698950) (lf 1062977070778040516) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907620) (lf 138553766936676) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 114912724066449) (lf 139104396091621)) (node (node (lf 46732801122309) (lf 12080701492) (lf 46732801122309) (lf 46732801122309)) (lf 3557187621) (lf 53332287348761) (lf 1728691)) (node (node (lf 86321998758028) (lf 13087604776) (lf 86321998758028) (lf 86321998758028)) (lf 12819325087) (lf 53332690051105) (lf 3293443)) (node (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 128107132035271) (lf 8781695141208057757862) (lf 3391797))) (node (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (lf 11745452199) (lf 102157552558725185994768402) (lf 62129856897071)) (node (node (lf 7822230218758660702340) (lf 15435874311) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1581209) (lf 136903762026697) (lf 16712016089)) (node (node (lf 14966579351) (lf 13087637548) (lf 14966579351) (lf 14966579351)) (lf 1630403) (lf 1153045214564843680) (lf 3244303)) (node (node (lf 8412526040113757855876) (lf 2031811) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12175328519692063703106) (lf 132506789404901) (lf 3178821)))) (node (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 15436734566) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14027432133) (lf 7315742763)) (node (node (lf 11879456905) (lf 3506547) (lf 11879456905) (lf 11879456905)) (lf 91882494649641645491191824) (lf 119311307530437) (lf 13577312605488510992432)) (node (node (lf 10330573015638421454868) (lf 125354526933016) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 8389140539) (lf 51133398294557) (lf 7986733119)) (node (node (lf 106113677893777) (lf 117659824472116) (lf 106113677893777) (lf 106113677893777)) (lf 117111747289221) (lf 59930430971941) (lf 3522845))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959840803) (lf 122609976533143) (lf 974899)) (node (node (lf 981871590655615122) (lf 117658213859356) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592315) (lf 6510338079) (lf 141303419248833)) (node (node (lf 8338730055520019054755) (lf 131953878499386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486466157489704943750) (lf 1062977070777794724) (lf 3506473))) (node (node (node (lf 7379454317793297612932) (lf 3424613) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 16644964464) (lf 1433647) (lf 1433647)) (lf 132506252353737) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (lf 99517749035156) (lf 48933972287513) (lf 974935)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 1441187619047604256) (lf 12986944728738332016672) (lf 3449251)) (node (node (lf 99517413499043) (lf 13422362691) (lf 99517413499043) (lf 99517413499043)) (lf 8560262142083443769540) (lf 1908841) (lf 3522869))) (node (node (node (lf 1695889) (lf 3309933) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 14698602707) (lf 7449960495)) (node (node (lf 47830433718291) (lf 2031751) (lf 47830433718291) (lf 47830433718291)) (lf 2039961) (lf 9150593986187843240088) (lf 1007723)) (node (node (lf 53328528793625) (lf 116559775957036) (lf 53328528793625) (lf 53328528793625)) (lf 46734412161093) (lf 7181475939) (lf 3490065)) (node (node (lf 10847144907794593103878) (lf 13893173320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1925325) (lf 132506789404873) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8e41874c03920e074448f4c0183a2294a5ffc37d17fb196c2df4bfb8a8a150456447a38e4a1c3433686310d65132603c8773114a1e8a261c4c30da213223d6c8a70f592fe637483b90991203e40783f697ef1d2c3fb4b4f969e01e23bcc8870ef12fd638681c10c6209725f9c1d113092fc64dc853b136d2fbe0348150875b0dd41d64ab191722ac25f6c3b909812fae16d87bd04412fa6236849697cf0d4c1a8808497cb0df41ef4be383aa07244b24be18d7616925efc46d096d2f7622386a697b7161c2e94bd981f614d42624bd788da2d825eac5870b121a3a5e9c62b047d2f460ee823704a92f3e11b81be8a6f11cc29b84b2979b22bc3864bcb8df61c9a0cdc069033605623a4c8a50e9200123fcc8a10ff120a6456837d1052125241bc58f0db11d7e2ae875f106d2f2626384c908fe15325e3ca810f6d2f1625584ad08f2140a40cc81907ed2f0e16282de952f07442f782268faf13740698523024a2a5c3eb4bc1843e07e41754bbf8c621c525dec47909ca129a5ddc4f309592ee622483cc976f21442b04bb58b0616145384bb38a46125a5d8c3e70bb6012c5d54baf8d86125a5bcc38316f11f5e3eb8829175b0b6c365849695db14d426547bd95da1ef25d5c1f904492ea61d885c6974f0ab41518084974b061c2b047938f26228c4288ba389c22e1a5b1c4e116c51e6645187928ecf1d9c3cc47758eea01e25d0c3b1173f15f42e14b9d82ea05025cdc6010df12e66037825a8ec31d843de4b9780f2206c45287728f77228c3dd4b9583d60b7a5c9c4250b792e462fb85b8971f03345b14b8d9582158253fc22706be29fc3dd4b8b888e063c1e7835f171329fc4034b87888e1582409c81307ed2afe55f8b6c970b063c14c8055044e2e0e0928b818f7a22543ca4b7f952e20a25bec5ab16f721743dc4b798afa168a5bbc3830bda16aa5bac04b044d2dce26e818f023d2dc62d386c709312db626d8b6c96df0e0c56f4b6d870612725b1c18716c52dae1be849c96d313ec5b3c6090df12d9626f8b6380aa04925b0c0d3093120561c985b68397072c113475587ee1d5440a4b5f80de09725aec63d04891e5e42b879696b70e6c2dd4b5994fe1e4a5abc23904b52d562f9844707992d4e2c386e9077217ec2ec4b518dc6180459d4833917220ca0fbc2cb06960c420f9c1f3001607da5a7c779110e1f925a6c47b09552d2e2c383970bf616ea5a4c54908fe13025a3c47b0949203e1c7880f114a1fda3a5c74b101e0fda5a2c6750a761ca25a1c57d0b492d06453874c967f0a7422686a6967b188c345828104f60c3a59dc3b915f22ce636985d88117022c044835e8e5705d4288854c8e531cac35c8728966f1afc3628726966b26a40e88a549057228c4154b3396460214598c13506ae0c42591c23516452cbe1cb85b6965b11bc28e849a965719d434e4b298772132a56ac13715a92c9e2c585b8964b20441fb4b2386aa0c3a590c23706292c7e23c84a6963b19d4352434f869a0d3a58dc53b0e4d2c1e0b5816f86220c540b78b0696330a840424b178c1e1be258ac39709592c4e36984a696230c9c18c89709597148c2b048679596219a587c5d513ad2c3654a849896170cac4934b09864e0cac4c64b0784f20212582c6750b892c0e2c385b69603077c16f4aff83d619942dc4afd8c621ac257dcaeb07ca0f9c1c9846895f30ee437484c695ef1b8c37283be84570e5c2dd420183ba0a84100822a95eb1f7c16d4af380322bc61ba837707c929ee16d8a7b0b4d0d3e1a7808490c3218444a882c95df09cc0b7808495db1d843ed4aeb886a10dc1f3479f8ece1e7a3e5c8950f952ba635385ab15cf223c42ec8ad10b92b9632f871095c711ec2534ae187ce0f9420f83ac8ebf1d7c4284adf88da12623aec85d0eba1fac1af4add87720f9a3cdc8a70f351f2645687c8957f1584159cabf10510a9e15982a705562762159c9730566262256dc6650e212b6653687ea8f87229c3e149e593ca006256bc8eb1426021256ac47d017d217e451885e95a726444d5873113512b4637185f90df11e164528784959f1c8c566cab510992b2e45c888c959301e41fb8775114e2042563c37d09512b1630286f89587108c38b4ac18fe2215642b8854915722ac55fc8ad109d2af623c84c695772a1c4474aa98d3e1c8c54ecab5111922de54e88b68fe71fcc554872690d7228c4354ab98a4a06242ae4ab790b62ad645c88b6956721ac45188bc9563219c2e24aaf8cea1a7a556c53b0ab92aae29a872295531d9c4614aa7917a2a964518836954711ec36c4aa18c621c4254fc18f06bd2a7645c87e88fbf1d9c3ef4a9b88f2130254cc7d7152f22b43c84a958ec61f7244dc89b0d992a4e0e085b8952301e402b8773114a1da2547c0ed05bd2a36034825c8efb20043adc0790eb61df2545c069010914ae295855c905f18144174a898cb607ac2dc482f8cb616e23b1c763105d090612e825903620902543c8ad11552a1624186d89507216c540c8b910cd29fe45187ec8ea3001403c874d114e1dd23a7c0050ea21d3a53ec5a514f71f6c53cc89510c129de3b387f294eb22b44144a7381820b7a538c00507ee1d3c45088128fb31d7c3ec4a6f82760c52536c8ad0fad29ae1868258832f06840cb808494d306c411f8407880e0062533c51b0a6e1572532c3970949) (ReplayFast.packedGroup 6 0x188c1cd85b698ff0bcc4cb4c638bf20a64397805509be17cc11387bf0f761ea44488c63088e31f617989a097632efc5d84c7b8ba6176413f868a97631a7c353866d087a2ec263cc221044e07e402585d907ca15ec1be85a698eb243463a8c6a98ef1c8c553caa7096531d618c82f9121d2ba6148863d088e2ba2639c3830b4d31c628b8521103131be3188c6d8cda1a7a635c2f3121531a642e888f155d319e338880a98c7161c6314c658b0e1e843d38c638d4e1a94318866d0b6e174c630c37d075e0f2258dc6df1635317e36e86750e4931763ab87ff0769316e3e9889098b307e41114c5789de2d9a62ac6010ba92ed60068bb498a714e429f8ac898a301440c68124989f01542f98226989b1ba42ef85f30ba60ee45064c4b8cd219545138b0102b2054c0368bb502722122624ca4b138e2922623c97d131219743f3c00d0fcd311623884969887005c00a800d107d310600b8015001a210a61fc9d709de30ae1dc8601185530f63e0880c987714842b04c3981d2037c4244c3789da1be261ac601186713bc37c4b8b80aa0a642f98b8a9863110c5644c278fa621546134c2f8dc62e6a616c18f184d1f9e00a80170fcd30ae2e98c298da61302613c4dd00aa17cc2238b65079e124c2b04c2580aa17cc14c8b7716f6089a539c1c114e5308e02a8b549073005c00a8838980b01542708b54976b005c00a8848971f1cc439789d2970b12742b0837d087a0fa2592c385093927ee35389f78f7622424f9c42f0efa0eda4f6c6310b4927a62fc858713cb16ec2dc842300b5271e371872d132b17f437c4977839a089a4abc06904a924d64f58a1711e21d42489c2d3180a005247dc2d3026e0c42477c461015123ae09e85490a29239e26184c50dd20ef2470c5890db1234e16982d10809232e09d81f6918f0aec15e874e9173108c25548ad910e0c42453c13506ae0c4a452c2a3055a227a451c57f113522864b2863912d1227e1a78085026a0c4a44ec2d10629225636b84aa912724a40e889428bb70b4c18a45d78bae1b3c2ed4887827a10123d5c375095507663a4874f0f56204c32181d89103096412a864f0cb6005c00681f490fb273411c800d139a08dc11c80151085020e2708b8481030204041401991f6006243ac8f310e921b6481886c90af231c42b484991fe2122421c8df108520fe46b883e90f323ac4f2483d91de20f241cc8cb1071209646788248fcf234c3f3440b91ce102a1bbc04906ed21de1408b8e874f10dc1d343bf886e0efa1ddc43707750ef621b83bc876f10bc1db43b5885e0ed21d9c42f07650ede1b783b6876b0dbc1da43b386de0eca205c8e10815005e00b840a801b00342054015802a102a00cc9f3003121d64f6801890db27ec00c485792260062424c9f70031210e4e38018907f265400c483d93d2006241cc935003120964ab80188fcf25dc00c4405880a00621bbc37700310de61bc801887f70fec00c437586ea00621bdc37b00311d663f387588fa31f9c3e847b58fce1ed23c6c7e70f191dc63f387708edb1f9c3b643f790920fda03cc84900f1001642480048ea7221c3a94821910e208223bc8a108ed205e45088748f6322843d8478991421e223c1c8a10f051ffe45087fe9017229c592474d914e1d32404c8a710f9201e45388428edf229c3b74765914a1d923fdc8a511011fd645287fa835b1fd40d640b18fea02c2013c7f5004d1f063fa87c08fa7228c4034781915a1e023bfc8ad0efd1dee456877a8ee722b43b9409390ae024a3e6c85710711ea642b880a84df225413747a7912a224a3d2c89510d91e8644a88088c4322e4310450d917214323bbc8b90eed05a645c81688d9b227c3664781913a1b32310c8770c411dfe43c86208a1b20f4286477b907e143223bc82508ed0fde40b83f685831f4c160426f8f9a09ba0d6c7a903591dde3d281ac8ee71e9c0d641698f4205a2058c7810161024e3bf809280f31dec03c47658ee601e23abc77700f1009e3b28026800b1d5c00247538ea600123acc75900092e3e31186a90d152e162f98b8496670b2c59948118866204259ec37317692c1e26d8b8e95e310ec59e408381062c1a570caf115c12a4601d8a9096771ba459d4bd588f614525a8c4ef16a12d5e32a8b5696470b2c5914b01858e2c020ffc03f03fd11de1b8847688a310b4228438f86da0e3a341c4330d05151e2188546871b0db41c640578076015a1dbc041076d0ed602083b4876701041d9444f885a113a081c03d02052bde21d8bd4874f0ddc57b405b86ea0e9a021c04300b50176021805c88d310d42344467886a119a085c0450215082602382088a9b10e42a6448586f212121d2c37507490ea61ba83a887570dd41d5468988761a22345c43b0d151a3621d868c8b270dec2c94551887215422a7c4390a9d0efe1bb83be87770ddc1dd468f88761a3a1dec3770779017e021805e97a709ec5e9472b88721caa610c6750afa171260fc6e90772174a60ec78b0ef31de403c4b41800a2d043c34c1b8e4a1a7c14587230d3e059c14d8b4f969e0d223a6c74d00092bbe34e86a70ce20a6c56440a381462bba60cc5a5182f1b2416d489b9172226a60ac2b1054a0212609c237061d30461be849490230fdc3418811114e220a607c6d30ba930361868254981714d42604c09820a130a603c2cb180b)) (q (ReplayFast.packedGroup 6 0x207c2d287f9071d342e2288d0990aa157a683c37906f61b62682c28b04d209b411085a10d3d340e14586a50d4e09ac2d082209a0310b4218855e99ff0134012822699fb110c290855a99f7125c20a849899f31d54423853099ef0dc41b6849899a31c0c0b08cd1023d33d60be8165023d33ce2378509092d33c629d81028a1b11bc28b85390a1933be236847116832d040814cd18e06059466844c98eca1dd43fb874d08e2125c24c8415071d05860af81610e4d064e264819299db10cc218872299d71c0c29f8cd098cf1a9c34f844318cd33a638183450cf21c92673ccd70b560e244054cdf80c6337c4b54ce192ba3382672c8bf0f4a170a66fc95119be338e179894e99c3003400b80151049337e17c831912a5312e19f8c7e80c7018c4e18a631896337617989aa98970be418c89dc97bb17cc5ee4beb8f6207fa031c0631382312c5f54cdb8cea1b743914beb8e2626a45f58a5f0e6a0c644ed4beb93520c644ed873717d6293266cc55f0d321ca266bc6330afe169266ac46f0a2e125a669c36305d5333633886330d3d2fae51b892509ba1c0c4d482b901a6289447e89f50e2a18c46668a55166a17bc16d87d50fba1f6c55a87970ec629e46288b710b4a0e2435d86c70afa15fc2c084970a2e20643da8beb0516314c3ad8cd1868e1c9a5f5c2db0fb61e9c34f8beb199f09ac0ff4ccd93521994190898a9897312c665c2ed13b5332642a87be998f0e4c2fd85b6955317a433a8aa8989727046258a5f1976331632f87149897270465d89c11896330e18e894899831b7c5214cbd8b4a08842bd81f90ba9312e65e8a550bde0a644e087150c62312c3758cc114b5312e65e89c11896295452d85ef05321c543188cc1867e19d463f8cbf953a1a7a625c2c3144e1c5432a866918962ed416e8c390b1e08140df86d9049e144c0aa4cbd9382328465dc31b13152fde328871480c7018c1798bf718eb0be44e74bf7936a0c644ce47f397ee0e32031cc7500c61fca65cc5a710ca218c3ef876305b61b2c5b04cb783f203ec1754cb585f22722620c9cd188120e6006883897e707245f94cb188b21ada58ec03d00760482031cb1d0e2500865b080210832018a651c1c9189d2c76398872d163a26fc18c89d8963b1cc40698ca3171e23744e289cb135a137438182b9163a0a44145829b12e632d42ef8ca113aa074416d87d50fba1f6c55a876314f22dc41c18389139218044eb857d0cea1b746584c899912131a65ac731163a0a444b9829b05160ae43818b8f09ba272c4e288dd01a632844ea81d10bde0b6c3ea87dd0fb620cc55a876314f22dc41be838b070632d44e8846d0dbe14ec64184b511360d1c07f85810ea132d639889c905720b6c3ea8ab50e06272c4e288dd0e5a1cbc25784ef196e275c62f8cb5068e1d5a65bc3b907ca0f7c05087150cd211a265ac57d0cea32ce36e8cac963b1bcc58e4cb18b4a1c8c3198c52963b0ae43818b8f09ba1cc44e589c511ba034c65889d503a217bc16d87d50fba1f6c55a87970ec61d8453c87a718a22a5c5b8804b00aa0df41c489c9163a274423686df1906226c24b8345068e15fc28b8ac8963b13bc1f283e9077210f458e89d699631cc4655cca1064225ca651c72f01a60c6446c89af136626e426e8b1119462fc44db86df191611b407f810119521b7c0c7829903a217bc5c18083009a01446558ca50eae0d7c33c8caf8fd22ad43944cab8ffe231c3a782db17d61f540fd8833076a12ca651c4dd031e26cc4d788d90532034c2578ca30bbe32ac4dd81d11706020c0268051136218044de857d0cea1b746568ca506be1fa43f58ab514da317c36282da995b1ffc46383b305b6170c3d287da9957177c30485f9136226f433a8ad299472c446518ca9994226ea651c4af09ba063c4d989af11b20a640698b83009a014465186bf0d8a0aec15e88c70ea61e2c652835f0fd21fb455a87990e4e2dcc653c53f020532961a083430ead328e0698299031e13745c1804b03a2020c4d884ef0bde0b6c5f587dd0fb607e43cb876314f21e9c5b98b7101f60df45a883e9137a10f458e4b8397062a5a650c6650e29327e2be85e50b493266228874b10352c1e066852519322c1a64ec5a710ba201264dca790b4d32663c88a7516d91fce3f98712992f19d41d886e108da203441d8871079a0f2c25984b70b8611041c2854101fe2cf264ac6630ca2310e4cd8c42992707342d24c91831e06144a04c2d8532063c616835e986b1b9461a47f38e5a1fcc647c2f3134d1fce3f98c8d85e6263a645c46d09ba2dcc25a8c2790661e3a569c4470d4a226444888970ece309a3f9c7f305e62b4a573cae70d3d3226084854d0981321642a8896976313740668525092d1fce3738c7505322ec417987f299071c0c58d4c638b0e17e42dc47f38e5e26844cf8703067e1b7c29d87f319052ec65d882f318c531fe3818c5e98c70a644d286dd0cea1c0c19f8725116e320a5d8c2990e5e31f46428c2d18fe18045d84c2d8fe221543f687d30f3230b25d8cc6305321cbc27783b905e626844d1818f067e17bc1af87ed0fde1eec3d38bb0990f0ba42634c85867e320e397835f031e31f2631c72d0e5e161c2fc8c8118fe137c63181c10b760df417989a1067e2e2a640c5f90b0e13bc1dc8b530ba6011c1748207040a2be43458481080e) (ReplayFast.packedGroup 6 0x1bcc39689bf05f226b44dc870711b226bc4d984871b4a0d0c1a082fd05e60bfc4a8898f121a063c6f288510abe1574194843d089a110c3b288410a661c0429b847318ee20ec41a866d0d261f0442e8def044e32f402589bb072e0fa26f7c2f3131e0bf44a881d11bdd37960c786df0fb22a9425c84b30d963874028804d02221d440e182da9b4b1c4c36f872d137e0be44d68dd5137223644d789b3083e2a94259846b0d861c9c4618a771b4a0d7a6efcdd51372135c6f2407d8e2626dc6ea8bf10dde1bd4379872d05f226b438382ff00f9107e3f68851112222f41af8729163606040c886790ce21c045648c671862106c2ad407d937e01f404ac2991bcd01f64dc890d09ae063c4df8ded05fa0bcc4a8898f065224bc03e804b1c3a21442af843d07be00b4021809d012a337c0ac839701822e0c4dd407d937e26e41f383e5087a107c2af846910a601f405380690f4e1a94353866d0cea377c31889bd04ba09042e980390b1207d270ec7bb0f32049416c82269c370acc2ae4e198b0e0ffc3288e1798c637e66fc85b69c2b00dc1fe83a89c270d7c6e286a29b070d0433c828d1b061ca2708c6df1c222b241da86ff0ce231da703c6ff1c0d384640087ff0eb6329433c87289c1f11b425948039502200a706c341051a0d7a705cd27045d382623c84a49c0f1c045644af5901a030457a4db18a76314c4f983810791156614c844d0ab236c43be4e058b1a1b62701c7010e4530c62268c309c031b1c2d44dff9502170a6fec6b70d5a09d43474c338c1e30ca6fdc0cb16c52bde35b86ad04ea2bda64fc1d1193d37e601c805a9bef0ec42e14ac195820d7a45bc35f116e2d126fac4470be61a926f8c4471be137ce31e869e9b4b063c0c4890d125e13e46d24b9b8dc613dc5cd4df189b6158255fca75092d21be2e1886f10d61f3445e84b30d86363a07cc4e1088e03340c38525157d03d607a800901f137be6f789ba98671b946194def83820724631866512e137b64b88deb864e32326f4c7c1189d32e60698cb89bcf0bf44a84de585fe24326f1c4e11bc3063c14c8055088e17cc09287950f321e9c3f688510d4a0d7c390855e9bbf19b433a8d5d1379377625a8c27023d376e27d86f89bb3061c08f4dd78f9a21ba6eac72f0e252e061138b8102452e2e2708b8a9ba71e844294dd18532313a6e7c1e103da101a6e6c0fb0a6a239a6e5c6d7094d372625585b50e29371e195831f131d37163d387ee9b870bcc18c89aa9b8326b41798d569b7f1b942738a9a96db1ff41d9445588aa10a2430c3830be22db443085aa9b7309dc6dc4daf819e36bc092879114da29d416d802516c136f60eb82da9b5f007400f8dae9b7723ec4368c1385a2304a6dcc1b7047d36de39c86f90bfa183c1de4db59b26157a6d9c2fd12d936c61af87a50fdd32e60e88cb90d921b1c6d7cb0d05b536b61d98dab8ffe204a6d4c1c50c6532e60e88cb88efb17142e181fd0ef92f663cb8855023e2f642ae477d8efa0eca6d3c45f07d1369607384a69b4712946d0c4a71b3f00dc1d440c9809a0324092454388e611d453844b7896e12e423a874f0a8508f611e81be9b3b0b3416783748a87204c2a187568ea3040407f87509b370e5c2dd86d30951366637d86750dba365e3918d95953a1a726c9c79910a13646157836a9b1f1b7c29d87229b1b136c24e8cd506fe2b22322c645192530de3728c369b17162c5444d898e72117c27d85789b0f03340c28b649b0b14d42594d83953a1a92567cacf0ab5043e26985230e1a22a445788b3106620ac42a810e9b03041c2408af895bf134c56f4d7f81be0b7a6bac4dd0a4635d43864d7d885a10bc6898c5b079935ee3d0882c858f0b2416388489767134c5f4427f8772174c2ec8c8904fe1024345410f8a4611b436f853b176612d4087855c9af3265c30089a49aef13745d94d75915e20ac24e4d73940a0ee451d4d7180d205626b7c15d02ca15726b6c17f02450afe15f85810f0121fe130887e9ad709ac13282209ad305740904d678afe168a6b2ca0b14822d4c52c4d638d8e171a339c28b0ce5358640985810e9d357e2ff8d5d8dd6163c10285d49ab7217453a838b03a62dc26acc1030245355e18f8325132121fe03c87cf8f9e0a7a323c64707ee21fa6aac67f0e49354e296863f0e19354621684310ab533fe67f838e9a9f2d94092849d009a0e3a6a6c81b089d352e21684330d39349e2c08d2696d718c43858b6b0b7935262c385fb0b712c7658e8cf71591351e4bd88d112ea2b22594c6e91651072e02681ca9a8b062c3ab4cb7996e048a6a1c58b06f535062c585bc9a7f01340e982268357089c0d582249a7b014469dc1ff044919ce339869e996f32dc1124ce799ae339c31d880a8c6718ec31985a110321d6423880c709312e5e5cb844e9a731a7c336862e9a6f28ac00b800d002a21b269ac5350e4d34ce21e85729a63195c3874d2f988219744ec418380a2060c0924d2d8cbe19a45118017001a005400c4d0f8cbe343a695c9890cae2612694c291053225ca693c1c50b4934963a78ca49a4707046274d2180a2062c0924c678d4e319c22687749a3f33cc24b8cf999f633e268ec74d0e9e1dd433988129a37145c2ae4d19807a00ec0914d1788a2158268ac2c305bd344e21684330d493446208840f0939343e3328a529a1b))) (q (q (ReplayFast.packedGroup 6 0x388c6448e150949385e2c385d318f60ffc3118e16877701241dd4e89894a129c01b80b306f52afe55f84949d0f21540bd853b0ab13a160ea863d1cbd3a0e2f3867510dd132e240810709953a0622481910ac139fe224855e9cfb04dc0ab4ba98bc615f45d44e7b87020e1c5384e798a762c6c36184b29cef1bec3914a839506170a433c1e712e505c6433869e817702ec0b84abb8c72148c34f8abb0e1939d636e83410d021c92552c6310d4511a62108468831306242928aa49c431bec31c8e209ce7133c291853b0df622bc42888bd0e1a156c3498d8e9ce30df456f4e6f94721cb451a4e6d9cda1cec3988a609cdb276439689dc9cd71ce439e89d89cd3273c3988a389ccf210c39d80189ccb129c25280e306e909e613c823e9cc718e472f4e618a7e1c9a72fc57d0bc21692552caa50ab91a6637d853b1cbe363c34c86951155397e45d88c1150e2154386869b0ab539764e9873b1495396e2be85e10b89396672c8e5b145e135c5164e5b89ba134c51d4e5992322474267891a87f30fe421a8437075a0f7a72bc37106da126a72acc310d321882729c18f1c8505c60b8810a87b317541ec85dc809f033c02781249ca3138c25343ad805a0eb2727c2cd06ed39366b9891d145e258c5238c2189be17c46104e4b8012004c0fa4e49866e0ca44ee4b7194ea21745b8493b858a0c4241cc93b107131de16586e30b0e17e42ec8c7b0ba60814311862b0db2318c2db8317017a00e41bc486f87621b7c26a853b10de1b043638c769c8f11e42718da29c8b289c328866317691976513865d0c9a2ed2721c05509c2049269ac46b0d8634d428a427d84f209f40df4b93884e2e4a720c483016a145271fc015001a03c271ecbaf0e1938ee0e882bd018a0b6a71cc4990d8e168a28dc51b0a7215726b0c4470ab513a62bf8d60820b041437684e9157905160a281470ac138de25284a706fa030460b85a69c6b1d243fb838c9c67169c2d28417071938c63d887569c5f099413085c49c5b17dc5814e2b83a216aa714c65d0e29389e0cf8e26938301f44e042ab85562d7a3fac7f51035389e0ca80849c4b0234044855e9ac7358c2594e2388f2139c2534e218bc235ea70fc67b159138460c6829b02461a9c3d387949bdf1cf427a86f89bdb07042dd4deb86fa012c1f24de7831e362626e85230ab9117e27d845f07be0f9c0168043013a36226f2c18f1636048c6f0c7671185377e3938acd0ab9376e31b81c514e132fe65f87249baf22ec42e85a29b4b031c068874c98b71a9c62d83ce9af7317c33a8cbe99fb1e9c34f4cad8df61c3455d8b2a99531e944164c8d8cda363a643c4f7162d2d0e31c81d1168531e6360870c98430e0c65c4bf18bde07441104bd78ce208bc3104ba186820d0c5644b9f8cf219c45644b118c6e2b22295c1870a552afe6bd83ce954b2afc42749bf838237424dec053089626ec62d86a49377179c1d883cc91571c34455855a936f178436e8675173d26d62f08c2093671b7c33a8ba09363154c3a2407d80fa270c17c88d9135926be07684a692e3183c6ed48db86fa168a46cc2f31b8d21ae16686eb040a0baa34bcdd709711566223855e80fb375417c89ad0e261cb44df807d0ab21bd44dc82fd05e60bfc4a8898f121a13846f080c101a62c7c4da45599372111c4db8bf109aa0bf44a882990be60bcc17f898f121a063c02a855f083f3874428407d9bce01f44d887130dde1cb44df85e90bde26f44dd841f1902161c17c89ad0e261cb44df8dd5137226dc5f8855910561c4c37982f9135a37544dc8deb12e2199457f82ff0b6e263c486837d072e135c5eb89b48ab323644d789b310a222f43948d8f06860d0437f870118620bfc486818f09ae157a20fc7130e5a26fc03e85e9137a17bc4dd858713621bbc37982f9135a37544dc88d9135e26cc33686790d2e174c1d783b9136e2fc436f8ded0cca16dc1be8397136a133c23684b3106a20cc5528a75109a22f424a855f19fa145c0c081911c2101f6646807d13621c4c37786f50de61cb44df82f9135a379c14c841f112215644de83b9108219b42e985d70da6321a420cbbf0d3d156617c89ad0e261cb44df89b100fa379c14c8dd51372156417f890d083e2c4445e889106820d0c25788d9135e26cc33a86dd0d4a1134420875710e21f7c3e088db10d6088411381fb009a1d3c0628cac90d70be44d68b1103a232a220fc713136201f46f382f9135a156442f87bb083e26f436e872d137e19d443587d905fe24341a18299095e23644d98b1111b61df40288a971951236e38986f30af61b242be89bb0cca16e42db81c1072e0b6c06989b490831b7433a844d08861df4360858318a61c8a2acc2f9135a1c4c39689bf136201f46f38299095e37544dc88d913660bfc4868a9f0fd21fac3f687ef156a21743dd87a7083e26f433a86dd18be1ca435286c10a7e156220fc2f9135a1c4c39689bf05321bbc37a86f3077237bc6408c791375025662f86c10b8501f6389872d137e0be44d6809511b626c403e83bf0b820ebc38989b70dbe37545f8872d137e0be44d689b911b226bc4d98ddf108226d423684b3107620d44198aa50f8229d442688bd083e33f41a1834105fa0bcc17f8def12a2263c486822701a6014466a8e10908326dc6ea871317e2236c03e83bf1bbe0ebc36f86ef0dea) (ReplayFast.packedGroup 6 0x5cc60a8273010a0aa477d82d11dea020a77ec90b134e265c627894e81073c2404180c102b108f602e80111e0605cc60a8273010a0aa411b88a5050a0cf47838efb1dee0b4477a800b1642094c7878ea11dfa0b9478681bf047a030436988b9002d3c3e168858f040a3b9a786cf090b661fa43f68ab50f323c344b68a0f1ca6249a786cf0b0656267a785c6fb16353c267808a4e9e0f11e42738ef08b6716cc1af4f058d223b742f689649e0708dc44e4ef38ca63bca2d9c18f1616242a02ec4671dee0b4477a82370022002c590805d0402096412a88810b6606bc0da86151dcf1b6457885dd08f20eea233c01100d22cca100c2370022002c59082d103ba2f444ab806f002e164444e827d1dcd017611b80110016119c0ee895700ba080444e8ee782e60212233c33d1df63bdc1688ef5046e00440058b2100be229c1a58355010a01a44ab8259110206bc0da87450df2139c1dd85d91d9a119c21080a902f63a847818a4f141e29847418a5c9d433b9c5224467846e255c0e0806905a23bd4233889d015205ec0a58ea11dce3c0e77e8eff116e3c0619589a09dff0cac4d248b79db20a6445b4efd93a627644e48e8313ad3bee008800b16421c5477cc6690caa005a77bc6d10de23bc2440c2590cc2220277ac1df151d3bce33380169d9b258c4ac89611d9a259a778c01100162c841688a8b1da2005c2c88ede9ddf269c62f89a49dc33b8c7704eed929e3bae4a98ee9865625b2773c99f06562742771cee31dca29442f48a529dcb17942f78a589dc725944b485e112cd3b864b1896112ca25a44b385ab156e2d12545c2370022002c59082d118263b840f0858b04fa12941ce80170ca6227412d817315153b86252823705a2002c1d48423173206d476fc6e70db13b7676e85ef0be6281a76eca530be2282a76dc32b12153b6619589a69daf0cac4d14ed58c7216aa5bec9d9121e27244ee89d512a617c431c8b7d189d020e041832b1216269c4cb8de3129d020e4b68927141e020c5304ed3949e268419589d29da30e4425244a9873203ac2544ecf83e200ac1f44bb98656293a029c05317713b36741896880e3054c0ab809700e12c8609d88d316413b2e27b8a649d93034c24b4d5b81a2356a622c0c718893b1e14d828b18a51a4e34986790ac2156c0c68c529d8b1c0429c87230d26156a761c74d1d831ebc0ff434d869a0c4a75fc13b02a93af6291849c9d7701b412e4eb98e4e09b43914eb7831a01440914e3d94ea2a1c71e4eb594ea2eb2759c23504a93ac609d83109d5f189c1874ead8c9a1c42755c7790f16040a754c2cb0dda11e455e8dbf191201143958aa3062e06f471a4ea78d2217a42f78a331d4b32045184659839e070c3a7464b8cb2192c69b4ea194c2067c0cd81a113ba249c5278299153e298c3f684f70f7637445074bcf979e295c6108cdc979f2f3c7508a4e9d4704dc03781549d43301c1658ea114560c446dd813b07420032750cc070596240c5158b33062236ec034813b001a199c22d8428979f298453182f31356034c6f14b1796f62dda4cac2d10b1e07745e749778be225da171ccdd05f20bfc4ee8b170c2225b430285fd0c1e0ef450785df132a03ec37282e314ae249c6108a39153611e40e88a5d0afa1b647518ea114f2169c1be84a49d4703045894ea1917e1f6c3ca853500aa047416d835d166d2c5e37286f8932b1b9458b86e5141e265455e8a390df218143088a5712da39ec66e4a739062219424c8a730b4d2656372899507793a7e330864f1a6d3a7609d81569d1308e432786850c5d39ee6108e5785fe249a728c13b0a2938460288e10992f179c64b4d1f99ee347a70bc6e31c2d26f614d89bc95d307345744dad86de36b2677c37119dd36de1d38db684f3003c13c4d4b88f2394211ec5910479306e6768c1a899333dc2644aef9a962bba34dc42d0d35363672b8d8c9c2311347084c9789a2325a68fc4311a3d09fe376827e95a717cc5694d1d88663472640c6eb190126f62f989bc9a0717bc6814d058bde3412574c5f315d139e61b68e7a9a6b1af469a4e5d8dbe39e25cfc433173d30c62168c308ea300f43a84aa98dba2aa25fdc43117f5314e2188c529b5b10c46d64e358da63a225a1c5e9168537061b68e348a870dc42a14cef807a33ba644c6ed191126ce2f089b285571984155445f8c1e117a6dbc0491b6d2de62f18b7887f30fe45754b918b0e2e424b8c73912e135fe46c8dc0847b0b4411e42c9859235fa286c7010a19331e2c38cc69b870c7c6e149f3808227ca475c48111d5311e6958c46810301ec04044cb8dda132a716ce6b1cb934b632b8e2c9a5719546964d0f9a1e34aa62bc6e518ad25f639a8ae48fcf25f43f34bb5944e2ed21d3c049074d0efe02483be877b01241de48ef80d223ba74dc5e90532088274cc72d15c92b1e0608ac69d2f08e418a4e9596b2047a749c38703ae169a72ac9971d06267a34dc69b1ca93a463f6835e9d1f28dc23c8a42897f15f42f185a4897712fc25d83e0915b05e4287854c84f304f4169801300121024456827906293a3616788489d1703ac4244d959b2a1ca26d6c53b0a7236b2306c60d0b6d36c62f6844709c21bec31c870d115622bc45888b30a7e1f4c3d388550d3a15843388679031a36c2630c3c109ce11e470a8c610949385637384e708f2)) (q (ReplayFast.packedGroup 6 0x42e00986010baa176431183b90d160a0443582ff02151d7602e801100162c8411b84671bd2077c0ee81b50382080412c8285114a1d7445b86390bde2df44ce86fb162e0cf413982b5014e0eac30085d50bb219b41dc8cbf17a31b7c4cf43ab933a18e4005899707562ddc00b885f112234e258bc2850b8207740ef81c1180e300417f8d5d0c0235e458b8efc96fb08dc0e081b503be37a412c88b7050a077438388ef1802357430082ff0656273c4e4838316f923be2f78639180e18bc19e866d0d3e1bec4478cbf10ba2f8245bc9a7065627621d5c3ab08511d7611b8011114e3052100c467046e00440058b210eba23bc100475d8022002c5908d4d1df2298c17c801100162c846a68ef9046e119c45b825503be26ac5e8896d14c237a452b863113ba0a643ae8e7b14b91d7616882371cc60c3c008800b1642353477c8467116e09540da81af03822f446f4805d14c628e43188af10dc605ec19e896d13ba298414c8a570baa1804507875d16ed39ee2f78c69193d398e11b8467116e09540ef801100162c846a68ef914c60174009815905fe03da45bc00b00222c8411b84671bd2353477c8a630c620b4412988b712da0d8409a8314916f0a1452b8a6119ba17bc11b82d103a2398c11088b703f2217c0df88910b1e2abc52e4e6383a21ee442e8c9f0b4a29742bd8205037d353611b846704b21c545308d4d14ba398c73d8ea1867a304a605ca81156a26dc66d83af181539ee008800b164208dc233825b036a3b4c0e08259050a37a452b81dd12da19d42be85ef1cf6216c44685a70d4a0df47504ed38c5e005a750c43d085139ee233823704b60964008800b164237a452b81dd12da0b4436e867514c627e448081b515022ad472d8c5f0e5207f437f8535061e2ccc31780a3010e029c00b840d17f6314c5228a4f09da15ca731c2750d193536233823704b61c54531801100162c8402e81b5035e0b4400986e31a9a37be30085d90772366624286d89a9b1c54233823704b607744b681df135600440058b211bd2295c02e8a39141e39ec5314c0184ea1a2a5f5c90f1842272258cc9231842282a1eac3d50bb91da63a48768932b034c49248ef9df23a7a100c20103be096a45bc2210b4a07e42bd81be8c2b2fac65244a18e96353202ec05d1df6298c1688ef5182601744d4832b0696276a101c20313290f6e195895286c300445e882a9163108f619589da845325a460089a68297295452f863914c504ae19e8a631dda3b8c52f8a5b013f1bec62f8d7b11760a6442e8e6313a901761688ef5046e00440058b211dee3bec783805d09ee3bc4369830f062a080419e846702e637a411484a1038206bc04f82590c620f5c11e817b029612b41be88ef0df20d841ed85511d4215c47698ee10c2a366445b812b13b136664d28ab78656275a477cef700ba00441688ef51df608dc27b8ef1061e08043698467094206bc783831502e6027c12c83d7047a0d943a28355032d0f5e3008b9b10ee175211ec01100162c841688ef51df63c1c02e84f71de208dc1878201062a05cc2338de90da608a425081c1047a23bc19e85510ae60f5c4b1896112ca25b44b489671e162adc73143d780ba13dc008800b16420b4477a8efb1e0e3bc411b830f04020c540b984671bd21b4c11484a10382027c12c823d11de15442b9804b0c620d2c1eb8ea091df028459943d79dc60cf417f83d70c2b293c4d58a6114ae29745a28ab7193d0f5e781812b0532089c3dd87ed0b663c02095c9d3132227544eb812b1e1508f602e84f71de20b4411b830f08ce08f40088f07062a05cc04f82590c6212840d78ef70da608a40058b21067a3bd41008efb0c2a10f421080170c460f5c1f285dd0bbe2ccc477834b05fe3a846cc8def149e3b9c5304def9bde3c0e52589d914b2248c0c788b69bdf3c0c4e98def13ad3c0e14c86a7065622344d08ab51e153b9e52e8def8a7619d46ca4d9992c625844b6896912ce14ec6cc4a8b92ca25a4710896687af0f5c2ea83be813f13dc0518273010a027c053823d0c2b0fa41f08601077d128602e84f71de21b4c1688237061e09f617281be847b12840ac4229846e0b440ee8bd1045206fa02ec23705a2004402e84f515161b4c187831508ce05cc11e81dd17a20aa413e8084847b00440058b21046e0b4402e84f515160c3c2338de91dea08043698f071df63bdc30a823c9bd30784779825a8c2b0b4411b830f062a05cc00885510c2a028c1398573014e021230ac23705a2096412a81af1dcd08f619e84f50c2a1be46f7823d1bd23ba6774894e9bd30cf46f48ed914c137a66f48eff14b937a614c8de9134638844d54de985320cac5078a4514ae07444d982ff10e237a4493423d9cd626444ee89d512a6275c37d8c5f02572adc5a1405d9df63bdc1688ef5046e00440058b2100ba039c27c8a8b0da60c3c18a846704020bec095825904aa3bcc0d7823c860b269c14c894e847b13e477386150df20c143a2412b82e6028c1398085013e0b9c095420185a208dc187831502e6119c008800b16423054100888080bb0174609408392c60a64525405d9df608dc008846700ba0a1413988a51e0605cc04282a9182a08f412d81c103c2020c4e989d9121e27244ee89d512a618e42f68f09989e111c4fd408388ce08dc11e825b0382017400880a31e06) (ReplayFast.packedGroup 6 0xbcc4cd85431bd20bfc1058403086e01fc21a8699143a22746048a1f1b323a0c511469985fe245c29d84d714320bcc4cd86e7080610ec2f781d118aa28ac37d86990e1a22ac55488b5115e111c50f87c110be27fc3008cbc98ab0bcc4cd81d1080617bc17f89170a76135c50c86e70a8610ec39889cd0532063c73d855d143e216442787c110ba1bcc65e4a199432353450e4a1985fe082c201843700fe10d444e8a1f1b32315450c8e831812288e51189fe98ab0bcc4cd8c550a853666179899b0a8636646f4ca1918ab1cbc39e8c549b33133417f891705e6266c2a184031d0614ec4ff84f7142611b4764882b10a239cc2ae8a2b031e1cc44e64d4d880618c431c8715145534e65f88d2703fd3026201889d0c12287c74189fe89e310dc21c84f1181131a632c8812913f11b429d81888a87150c44f4aeb8d4e32142ac4a2387be2bac1cd80428a87150c45b48a59b8a1a922a1c32b0a8522762fc88a48e7718ec40c45438e2628aa201ca2708060bfc48b4403944e227c44e89cd144e288c201872d065628aa201c73b143a289c2018a2311ca10ac21a843b0d5a1acc2ef86110bfa183c142895d143e27fc2be805518d2285437083b109b20bcc4cd81d1044e1edc3dc87bf10662a04536885d0f52171c2e18e3b193e169c74983cd03f6187420985431cf215042594c699446289c30789ff0c22257439d8a1d086e10e46df8a131842227a39dca27113e100c51184350876289c30286ad0e761cb462aca2b06562732623c3df005a010a614c1eb17852c8661485dc963304dc47d82e7017d2b9e0f28eba955f0794545c02f04b923be21b807f086a13dc1ef8aeb0732010a452c43708761b8c5ed475d85fa289a201c40108061d746238a27114a22de17c89cc914b0c9c44fc2f313351d76515875d139a227617c8a268ebb289c179832b13351a6e34f869b0d391a2631e8e850bc22b9a233ce8510be22442f082938c7a0a4c55743db89f613b41dd43618c02307a095c0a7013f004411b84670256229c0948ea1013d0a0e0b1811e84fb268c4d2863904e731a472f42539462034c48f41278016004c09380f6825330543308258813f119c11b88a706c204ac1ff82010022002c5908de91dc61a24094809f03be095412d82f3050a18c452f86fb1af6296a04fc253013e18c412c828504e627544eb8e2113b109ce76c86391dad094e0e0822904aa0a14139827d116d027e77187071dda027c1298ed882530d2c094409f93ae027c4ec4129846e119c00888a504aa077c0d7812b04b2108402e800b00260a0c44f8e270152056409480f684e70a1460a8a8a825700440058b21046e119c00b8c130b22227409a812b04b218bc60a8273014e1a32095c467046e227409a836102560f6c62a895287b70b4411b801100162c8400b859107b6077c0df82e518250f6e23382370022002c590812b07b623bc6f488b70eb923be008800b164208dc2338de90bde31544ea48b78382095445289d503a226423aec3db025618c4008800b1642304c19e8201046e119c6f48c55014e027c4eb43db825600440058b21002e193c609834b13b104ae008800b1642005c327812b14be00440058b21002e193c095820107570bcc76c412b8022002c59080170c9e119c11b889d026a0d846098de9040204ac05383590e0e0eac0ef8eec87570cf411b8255050a2a2a095c2010022002c59080170c9e18c42338237113a04d41b08c13067a37a414c80a71dc604ac179825304fb09d41958e21134509d652881d11349094e1ac809f1dfd04ae05383590022002c59080170c9e18c42338237113a04d41b08c1304021c1c6f4812b046e164416881df04f904ae59a812a840717bc0e9838b1da9077653b8a9e821713ec30083e8814f080c2c7805d0022002c59082d10026081437580a7021637bc4b5410b83ba08dc008800b1642119c6f48c55040234e4100823705a2163c10281bf0dd6042c129875d03ba315411e41dd846e229c008810b182a002c59084671bd20b442c78205037e077c37582031346269c4a781dd1351029e11b88a70022042c60a82d10b1e08140df81df0dd6080c0058b2108ce37a405382751346269c0ee894e84eb029c11b801102160b442c78205037e094c0058b2108ce37a43758c55040608041ed875d1a71029e11b88a70022042c60a82d10b1e08140df8253050a01740058b2108ce37a40ef81c118aa080c10086191aba09d460082b5014e0eac52a88b711de0f6a1d5c9a3134e253c2f783aa82170b4411b858f040a06fc0ef8c550406080402e801100162c842338de904b222046cc810b0c322bc46ae410b9a9a0bfc085832b139d042e101823705a2163c10281bf0382077c12c8d4d07b61bac69c810b16313666008800b164208dc168858f040a06fc0ef820308ce220412c86eb1b320ee457885dc9b330b442c786eb00ba00440058b2100263662731c6230db217741dc84849a9b08dc12c82d10b1e08140df81df03821bac10189a3134e042c4a74d398656275262ac34b18252fae66b875497c31b8c62a4b7d91761c925bbc0d30a46137438688b5115e1f7c4158bac83bb119c02e8201038206d40ef81dd0022002c59082370eba094c440810b8c6208dc45382f902162ddc17f832b17d6273a5bbc991133a265c5bb88650f82374458bc2ff1215)))) (q (q (q (ReplayFast.packedGroup 6 0x85413a8a3f14ba28cc30f847901823b2c5048de3046108560d6813303a2082c36f86dd021a0b5436d821514ae28f4518825308f2139c18c89c7138208a41658de30db21d745034215839207440e085f90b0e318c2dd84230f8e1a4410a86650ca225fc3f38c7b07462a8c0248d9c842b1a441f982150182378a3e3cd0f131a196c530421994b6262c52f821914a90fd609981c103a2072414c83f48c3f28fc7118a3284a703041298e2314790fd636e832b046229744c68a6114ae086632d8b90835b04cc0e481d10382063c36e86bd01a60cac0d68299043204943c88a7516c20df444241ad831e0cac06981330386073c0e481d103821b7435e81ad0a42145c1fa87eb0fda1fbc3f88a750f321e9c42a8cf716c23464729811f024a3144680837d071e086c10787f70ff21d2c3a48ca501fa132433f826f0c3e19cc44243f5831e0cac06981330386073c0e481d103821b7435e835f06820d0c1fa8859109e214c3b38a750f4e3464729812518a22d8410d84c906fa344c4418a2487eb063c1af871f06860d0438e81ad0a420cac06981330386073c0e481d103821b7c36e8d010abe1f1c418882d0ece1e9c1fa47c781a61b7c36e86bd16c20df43e388859106296c52f8a551a5a298a441c23114ba26345308a570bfa2ff23e3c69115a6113426488fd11ee23b44718c8111e90fd60c78d191ca6049462887650436206c22886910d3e18c438a821514c506b60c786bd1d9220c44158a7710a20fd2099c6df035a0304069832b064e04cc3e3482189ce271a3ecca5d131a29841c6c58d1d11085e396894682d30b2c1884133831e05a409981ad0196034c060821707190fc651983f114590fd62ae871f06bd0e366e886910aa60d6436f86dd0db60e342ca8a9717e2012c0fc83f50f631d1c2a143f580fe0fb451f8a2d140626043008b9b09ee129c3a28b13095a11ec23e87150bb20e6477c804915e50fb67118a33140224f430084ef077217641f28ae10da600cc64484c10a22055a1c6cdd10d220e340fc83eb07da388c51983f19d4a28021f5ca5b148628345a98a54842f06b406280cb01a6063c0b481330f721efc3dd879710aa1fb444883191a020d7c195871f0aba157c2268216871b1a446e882210bbe0e341f583ed945a280c51e84f716290fae7118ea714010e3652d8a431d1e28dc50684e504ff1d7413f41ad831e05a4099855306b2082c36f86dd021a0b5435f86db06320b6c19589c10fba1f6c3ec83270f2e1d8c42a87610fda3464729811f18a234041af80fb067a0d041a1871f194a1d943fd855f0f121ec440d845102061a4400081ff17e2132418381ad042b291452e8a0f1902295a0d6c715035a084c23c84e7098a0b2c3958310842725fc6508a30835b28f4332898082d31afc02680cf024a2a6416d413386b2063c147828905320a5c1fa832b06520c641ad81330a7e0fac36f86dd0d7a1afc44e82db0fba1f6c3cb876314f23464729811f024a33ec3ab80fb043a1fe43c4838d0f8e1dcc0818231104202ac52e8a3912960814075886c82670fc41f783eb0aa61b7c36e86bf0ff6213442c884f10a22ad43ef876710ba1f4c39482db1a321a0c06980c5110a220c44587f90ffe1e6c3e1875b076e04cc0d6816903f2084c10a80fb07da208421f83cc90431b7c36e838d1042343c388872d1aca294a410ca4514ba2d4450747fb8aba10442af43f5852e0a64144828f031e1b7c36e86bd0d761afc195832906b6227416d87d50fba1f6c55a87970ec6215453c8d191ca6047c0928d0101f608743fd83f510422d8445285350a7e1d5c3fc838f0b4a18c438a8a63148a297450784ef17f1229635d855f0e52114430e8d0c9043229429f8d6f0abe14cc2288821108d229668087790eca211c40d85331a2d1fee68087fb0a7e314c3ab80030f12040a3fdc55f0e52114434187fb1035227636f80c101a61f1e3b983f30e2639bc3968e2314811dce531898b198a297a1f9ca451c4628e21f6c89d14c508c66878714835b1aec35f83ed07e21d3411881ac871b1aec719421788220d0c1a0871d031e346442e86df0d761afc65287790eca01e43ba87f90f12211c40d887b0f8e040c299812307e60fd402a874d04620e342288773042e169c324869e913b03040698e8f146e12ac389871506fa1d1c31886571c562952420c48116311d762c786d309ca2be40228e348d332d8416d837d1bd9150e195871314c513c61c18b60887722941af443980720ea221bc759100110d606280cf0eb110ae22385e70a4632b2201cc310abd10061d884b280ff01fc3ae895c80ff01fc51343f99c6207fa03fc2f31336150c6f488b700fe13c448b8437087236fc50985530a860bcc4cd80d308061a44200843b06b20a646f1874513fe13bc2618c8901f61b4c5b983610f2a287c3d385e90cea210203fca1505fe22ac2a1820b143210ac4ff807f0de60fe203fc55308061a4421b807f086a30246238afa87f323bc1fc442b915614ec36f82ff122e135c34c82f31336150c20189e111ca10ac2f984471d06107c50f89cd113a1cc450e8a2b03a21bec28c85270c72365c33c86711016288c42c88991186157c0b08aee9447015426b840311ca10ac3b387c1189e0a6c3ba81011ad9286637a8542883f063c14c85f300aa107c2ac48ab85e6266c6f485428d33) (ReplayFast.packedGroup 6 0x1af435f87708c3f034c4ec86bd0d7e271c4ee861f13aa2b4471687719aee20c419a87df12e60b6c32d81c118c5187e069820b021a1af435f81d118420b6c4e487dd04321d8c6bb89d286d30be40104231952a0b6a04cca530462282a010c07b0dbe1b7435e86bf0db6276c52d8a43146e034c30f8a630132293426e80211316072416d87dd0fb61d8c3b08a7916c20df41b48a55024e18a652f83eb8e6a1c4a093c6bb024d0da62c38bf71a5a297c1488c4f141a0ee42fd8c7a8043008451b861f14c61b7452d82d506d2070459a85870cca16f46a4825d00662e4c02d436980f6276c51b861f14c625f452f8369194229521b4ca370d7e034c16d87db14f2187c53186bb0bde0d9e5df85a484e317bc2d240998c3e298c03d809913b5008651b861f14c601ec4ed802101322932093c63d0bde324a04cc7370e25008651b861f00f6276c105810d0042298c66f83690e25008651b84dd050a187c53180d300f6276c4fa8a250d7a1afc1a582cb061e08b404c861b180e3abc4c581c905b61f743ed87970ec61f2c6288ec9176231c45fb87170ee2295439a802116ba297a04cc07b13b60d2c51b82cb061e034c36e8a5b0dbe0b5435e86bf0db602644a48bb110621f7c3b382db16c6074459a8a0d07d636e4123824b1a91026603f834b05960c3c13881f711f604d43148db9047e0bac008812706ce021404c81588c5301fc095888a8c3f034c36f8a430dba296c03d89db05aa1af435c86bf064a0cdc19a89c11292262c1a582cb1196301c5da86290c3e0a141578c0114be22745268d770f7a20c441580550fbe22bc50682db0e1a2cd43188cc6913b01fc037812b034605640aa80b5026a222e4248007174d1ef606982d50d7a1afc36d84dd1aee20c43ef87670f820b6c0908b3501f6161c1758c4d1755187e314834b180e232c5da806f01a61af435c86bf0c3e29346bb883110561f7c4578bf505b5187e03f834b180e232c5da806f0256068c0ac8155016a212400380350052187a314c07f0696301c4658bb500de04ac2918a4d034605640aa80b5026a2124003803500522e9c30fc25d084202a4599407b865601ea2b2c601186e13b46c0861f0c02159230fc07f09da0ee45a486010bae2d442ec8629008a163c1bd800d072a114c1ef456580fe0ee46c08047040a0b8410382e91a0e2fe42a58565010a01641f343f38bfa30da10cc3b908bd01ee03d86df0dba1aec35f82191206298c5278a4514ba1c6c1718a6105320ca44a5861f07e60b6c3de87db141e1d8453c83b9063227043d0860114ae17bc54b8deb0b4d1e861dc8b5305ca31da1f9c0c101a60fca30fca63038207440e48a57131a318c32986671a6e152423f8e511155086603d86df0dba1b6c44e8219147e29243978c370c3e1e845288b690c0a282452c87bd03922b6c4c347a18dba1b7c10c861f00f6292451f872f186e177c35d86bf03a2239230fc0c101a6187a10cc07b04161b7c36e810d0d7e08643d089c7111638246ea8a2f1892020c06988ed148e39340e885ef18420b6c50287db0c020f943b08b7491db32042c385f90b7628140e087bd8d7e0b6c3de8dd091cb0b6c3ed8a7915421692445c07b0dbe375451d47a18f4228ec1ed84f509f628b45018c21147a17e46968e168f4313b427384ef145e28146108a470bf22c0c33283a5864e260a10cc07b0d7a1afc1be83a5099a1e8427684e709de28bc50280d304322d823d0c6df14760f6c27a84fb0e5e28b45018c21147a17e46988e16874b0df403d86df0d761b6c4e383a5147629043978ad10df228f42ef860103a2169c5018b7b1ba10e964e3837d00f61b7435d86bf1116034c1d28c490f42320452381d10bde29ea3d0c4870d7a1b6c50280551842137c2f98a4716c2161c2fc8e19105a31ec3d083af07950e96243872f186a2b4456183a491570c644e0488b938e0df403d86bb1156222c3978c37186a2b442ef88b7146a2804518829900aa074454b8b7b0b4d22de5618e4691171b6c51784791c4600dc4458874915701ec36d88ab145e388c19480e1128122ae2408107098e0b3c3978c37114b172c36c489d86b2082c08682d5060d222e1668836910b0c9c441cca1131508666108831064e291c3ef89830b0e086243cc329127d1c6e5318a4f09da29121facb5305d22fe2171c73905c50fb619489488463308451a42198bf20b6c3328a9282670ca44a0407b80fe1b7c36e86db0aa604cc26684e109ba0cac10a8219146628b451c8a010c020ee44e38d8119020ca418c8327127a27044bf820110f2001c599807b00b22f241f282e9006e0fb210cc6db0dba1b7c2a98133099a138426e832b042a08c425284a7043200dc5048a0f0632270416586d90b0e0ea4129c4230e2908c636f832b08f611f423c807f148a0ca418c83270e2a24fc4e089810cd21954100800d1079086636f86dd0d761afc76584a5094e0df40608319138208641188a3d148a07444e382db14821f6c2f78c9a84632be41dc82e71d51086616a86bb0d7e09d452e8a5105b61f6c53c85a90b4e18c4772872d0e1d085652d8a431d1e28dc5068af90eba011436c84a5035b129c01b8d9c826704cc195821482670fd40d68133039207440e0818f0dba296c51b8a5504322d2c506841f0be6111c38f871b087508560d681330392074436f86dd05aa)) (q (ReplayFast.packedGroup 6 0x12b2433c6310c82219c63148f78e2a09ec2528669075104ae23c88f680ff01fc095409f80fe027a094c07f0251029e03f80a6943301fc77c4a1580fe3bca440c07f1101080603f820080bb01fc02e4a1380fe38fa4ffc07f1c4d003603f800c802b01fc00a491380fe244a4f0c07f174d005e03f8016939b01fc5f340a380fe028a4cdc07f1829257603f8bc882df01fc0b7495180fe2cca1a7c07f069d021603f8084832f01fc0cb4917956e2972410c667104123b639584c491cb2c2447689dc914b199c43f48a1865625b451c8bcf141d222e075839f095921fe0f68821874216fa3e8ce4912960cac49847b18646270214fc07f180e244c0068d06847b034c5b9407b805212b2010c07b053e298c010896b05ea08f23aec75d13810a7e03d802112d60bd44ed88ab00f600844b582f513b61b7c521829f0ebb0c9c194898b12921c5432a86690f7a2ed230fc7470e25094e1298e46853f01ec010896b05ea276c383829f0acb0c9c3b9429f80f600844b582f513b609fe34887b084f7129401b84a682bb12942538ac31b3d01ee0ae80210dbe09ec276807a84f70bf413d8021053d09ee17e802112c609ec4b4872d05f2254c19387110cbe253213dc02102ba1b7c4b084ef09ce257c13d8021064e253465087d0842b161c5fb8c7a82bb008436e821502ba008430f415d8db61b7c010807b02ba159413f82fd12be1d7401082fd053d1d764ac84df0d7a1aec3978ad112ca3c142788383105a29e455085a284f70be44a9415d80420bf44b1827f12be137434886bd0d7609ec2ef815d0bf218041b384f1070620b453c85a311421f444b6427b80420bf44b1827f12be1a4436d86df00f61be417c89530e8a0c644a882cb04f61f442c386d908fe1d723e8c95909ba1af435d89651e0a13c41c1882d14f22efc2d1475d9c32338435fc6630e2909ee16583b90d7e1b4c2c68af909820ba4173872b0bae0c5c13d868a8d7f0ee4165836118f6176431582e905ca0c5c3958bf884ff008436e8215004209fc30fc2fd12d2271c14fc2f91dd509fe36e8021042a0a7c17c86db0dba008436f807b04fe0f0435f85950eba187c3018eea8ebb11e448b461f8db6187a35fc29f05f2008436d83670c3f1be417e872f1dd50a7e36e8021042a1b7436f802100f6388c23c84a5006e1b6c13f83c10d220a7c2ca83a907fa32240248d9d0846229430f46458632254230fc6db0df20be438a8744853f008414f83678c0617e44b2429f8dbe008403d8e2308f2129401b86db05fa25942c387cb0092222a13fc21502ba0bf41b48958842b0bf44b3415d8c0618044ac407b85fa2582010c8e504fe295436d802100f61b7452d86df1486121c74782150c3e28342f8805506ce0b5459a88fd144a043435d875d099a138c526815d018212ac1be85a710ca218c4ae87c10f52112419a822704460f2c13083b7053e1f44400415d8be2015435d86bf05b61f743ed87970ec229e46288121024a089c111864502ba21fa30fc4e51b022be402284a7094a00dc6ce883710910d9e13f821514be01ec4ed83eb14c5085603f88e504fe295436f8021090e3a3c03d89db042a187c06080cb064a0cd44a489c11316232c1a5812b180e2ed40378e7d10920e7c25542158db61b7436f802104fe0854521882109c6293422384cd11ca01545318a550bde0b5459a810d0d760d9c4aec3c10d7e219443187df0f520b6c1e780c106fa2f12410c6df004209fc4728a550bde0b5459a84871d1e1d7635d86bf094a1d742534215890e290c50684e5042909fe472802100f609fc17c86df0dba1b6c4eb89d113aa276427381d10bfa0da44e485f109ce11e435d86bf1c4612943aec0c106fa29ea1b4c75d07721f2a13fc6df00f60084472827f05f227444ea861f0182388a13fc02100f61b7c36e88f504fe0be44e889dd1042276213fc07b004223941b486db0dbe1b7447a869104fe0f0417c89d113ba274c23c84e7122f1cbc45bc8b709490da617c86db0dbe082c03d80210dba23d4348827f088e13842a983c111ca3c144e889d503a21afc6308af51c4509fe65a827f1736154c397836891eb0be44eb427f996a180417c89d1139211e4273827e91cb23d44e0832511c923de2728a6491cb239447b8a628b6316c438748f791ea27044728321110523d636e88e514b6161c36f8021090e3a3c36d88ef85961b62476c33512e5239617c807b0dba275c01086df13a21b6c27385870bf21f2c02484791c46129401b888a913b07e43ed87610445222e6ce86d88f972af417485d88d33011c2ec461f8d761afc0e885ef0c7229f416d4369949e1594522402186d2187c010807b0dbe1b7435e86bb0d7e1b6c4eb89d1139e034c34c89d503a230842f782db13921f743ed85650ec629e44e98d770b4a2efc4ee4699939e034c46e89cb0d221b6c2c385f90d32274c61b8565171e272470b89dd00aa137c2f983af066e1f2c3ee87db0f2e1ea43b08b6502420f2c1e6815d06fa112c0c985bb0516348a3e5c07f0d7e0cdc49882db1afe0cd40e0897318c627a43298667001a1ef62a4877188fe394234cc5f90b0e273c06986910d7a1afc26e8c811392385c02a83af16aa203440287df14ea1a6230fc02100f61b7c36e836913ae27444e789d90c3e13b427789d3139230844ea87711cda34c44ee477181a6) (ReplayFast.packedGroup 6 0x20e20b9c30f02e60c524c2c7e717ee2612786c4230cd53c1e16886d89e070ccc4984f0198f619446314eff873616fa716c6751c592a9e30086e317c2176433683af154e1ca277dcb9f1c0e1c9277cc7290e4e1c045cf4ef799b20d7a0b9c173027d321614c84db1bea32145c34ef58cea0a6429d853f06be10ec3f48447089a110c5408ab50efa1b045bd4caf853219d4657835e9de71cb45624ef18b2a161c3e385b90b6e07b40f08374950b0b4c5424eed92de3a644d34c65934a265c2fc8c6494a7294c74c89849dd73b44773cca1131131962f98c64930f32844c34ee5934a271c4d34ee193123b5e39687129dab0b4c09b8e9700293b4e09d800c9d0b0c6403e4d398bde18f47428d389da31cb46984ebb846a0212754c47f027d2ae629d8ab89d4b0c7c19789c113162f0c03f8ea49d4f2c04752c1e9109139d638189c09c6b074c71a48ad97f22be439586d711593266046856083031c9c39486c30dfe1c0434086751932060473a4ac185322b042ac4aff8bf6161c57f4ea18b061712749cd1713153a3601983a89d171c2c24a4437886e0ed2408c6ff10213a2637d8d53173d30261698c089ceb06443ad8e0718e2156c20784949cab3a644c14e4f8276054a726c2c50db138fe33681f90bad38d61c585a69c6701b40ac4e31930a0e0c4bc41ef83de078c4244c09890230225cac285051e262c5ca865b03d6097403682c69c5b2a0455a85c50d82336a6cccd991349389e7418a0c9c1f383c4c34e19978e172255cc4cf15712ea623d8da28d2f2ea426a83b10d2d25164a289471d0624da70bc7631181383e4c089791d0626220b1c163096937be28984849bdb0ca44d44deb867a17746f4c66d0e51367e0438950915b22b41884d1b8ff6299c5644c7385e231ca0dbc2cb036d31ce63989c0900714e468d42fb90060f2a053c2fb014d366672a89a690f321e44cf4c49956a20cc5e58a0f148a0ec472e47ab86f21eaa5bec2cf18912dee3928e750cf6314a38cc6c10e321712053c2f1014e0bfc4ed47818b0619ec3c08b7c814f029c17f89a8814f029c5bd4d778cb6266c12e4b7b85fe2e4a053c0a705fe25aa4aece99128d029e053895d05fe296a4aec2ff12ba297c3a3829916f629545508e7a9adb0dbc1b889e70a7612ca6b2c7150e26195c3a341b7836e09da6a6c03d008212e264cc35f0ff6157c14b8c9897df003c09b8bef010906de17581b7061d09de175830f04ee08225f4c7250e521bec29d8a4481ab149406a8be89a93161c4ea4d2f8aba1fec28b880a98bb14ec707442f885e317241ec007107934b655a883306de39744f34d238eae3294144835e9a2f1c4c38a865f0e8d343e58489ab065e25ba420c2cb108134360c0855c99bf371c4e189aa8c8b19144a74cbd9a5a195c02d80391721029e17882ff014d32d675c88110e4532b62fc8e16993b19c463840a79352276c05383ec993711ec72840a79352029c4ed4c89826e0542639c31913513186375820706aa0baa62ac65d0e293136193898a9893120408380bf0e56132a476c2cf0902041c47680be988f1af41be802d092a0f9c5dbc82b087a2eda3aec58f0eb93056015803907c52b4e0c78021129e269c1828c2d0e3a2b4a071c0e301de341a5e8c02117a1302609b80be980300dc2dd4915801a005c48a4bf5806e16f25f3c58f0bb90fe601f83f8853f102c14f4be3864a27025e7c3a3079307b42de402180422f3c49282f707912f3e17c83c897931b7452e4bc58dbe29125d5c98b0cc2193c5da4ba78cce194c5da4915802a215a06dc0e501b62122053c327063224544c589c101ca036c0538848922b23fc1938319131624544e0475d840a17622a1c6bd0706136c24a43c980420f2417e82fb12490f261e489db0a862e4c36f875d14852c2e35d8b0a8ebb0c643ae45438792276c2a18b938656298a59dc33f1381150e1e489db1676150a5bdc32715b6262a59dc3c913b60084492895d0e8d2c2e2f88c7292bb1c1c47f82d506520c9c18c894913162704100865f12a20ac45468885033603940fa49218ec208921e4c9211baa0f24490c02105fe246a1e4c3c90e25246e585890e922b066c4a847cb8dba1b7c51f43c980421aec36d82ff0dea1bcc483891d121e1b7436f892112360cac193831916f6249c484890d05ce0b94396835706aa257459d8923075e24542f984470f96247c60188f71232136c1c18c9d079123de23c88f68f971cb437986f50b0e1f2c2ea8e190d151f2e23c85870f962bce13d8af30db12dee487832906560c9c18c8905124e242448682cb0622080460388fb0276215c0068b758cd21c525b4c0e11d152cce32a8bb493870b544e18d57065626b24e1c9c313b924be5998329063224ba4e1c31913852d7600780070022240c195884296a3273c1958a38966726b41918930963319a45da4b158ca216f20b6c4a707a612aa04bc15302ae05b404b81a695f711e42728ed095eb120436c4af3859e393a0d6c47909c61b640d68e0895df0054006801710e92b863338cc6958707041114ab788a2156a54cc3a3073a2a562058a93802a005c1ba4a7d8b161b6253dc39906e929663d981fe946b03ac255464d859a3a32024c9d90c9a34ba022c0450092131a515ca57184228e2513c84f0ab1288e17c89d2943f11ec6704a1d97c62fcc4a645b18b62))) (q (q (ReplayFast.packedGroup 6 0x22c043829f07d111a653a8cd514da33c416d8521056e1b1436488c70e2a0c3c4098631045a19c43bf43e989ba0b2c5988311034e04ec1f487151d5e1f9c33182fd14390fa61658311027623ec53a8a6d01a60b5416d86cb0e261c545b08eaf08d20df43f38663084e38c40ac86f50de603dc01483e881170c6403e833d06820d0c045829f96ea01fc37382cb180e0c4409d829e8ed729d466a8a6d19e20b6c29082b70d8a1b2438a8b9f061e33b4318822d0efe2b22045c31900fa29d426e80d312f61d6c165830f045a022c4c384f189ba034c6f181d1039e329a045ca7519aa29b467882db0a4231c436286c90e2a2e7c318877e803b211c2ed818f06520c9c00e892b1d32251c04588c314ee0d7c14c80728117063c4958e99128e24cc49c88c909ba022c3f5884f06be200c14e8978811724ac74c8947031e1374069808b053a0d7c3f6879904533144039408b89ba034c53a8a6d128e24cc4648c03122a01ce17e8928803b0c9c42385db031e13740698975003a022c46188bb118229dc3ef876710aa0d7c5b981251dd6294c74c89f111f20b54114885d14ea137406982db0d9201cc38a821d13d9022e0c784dd01a61dac27887eb0f22022a3b5c975064e13c47758e9905aa08a40c784dd109e034c3c8812516e61fac7758a531d3228844f888f90ed63a6417e89688ed7063c1af8289043a3c4429087150c621dac3ed8a790b4a1b042bf8c530e4d1dae06982db1c7626e2278c31900fa0c9c4ba8eeb1d32034c16a84f104530bf411444f194da0b6c3628b370e2a2c6c29a8d2b0ee22902137c67904dd007642385db031e0c6403e897516ea137406980a7119a20945f988c31176230453b876714ea2154706835f16e604941b88d0105321dac16b8c1d0a42328438a865505fa063c26e80d3024a007466a8b7312ca071c670875102762584278847f19b314d47284c1d831e137468081911839209603f818f010e0a744a8835f001e001c3f682fd0f3231444124bf38862063c26e80d317e60dbc0018cf7104e20c4415883314ee1d9c4288c5d1c1a0d7c5b98cd90a7e3aaa5f9c431031e13745f987eb109e200c4bcc979193b1484221856097e729b453a8bf2919b23143cc87ed06be0a6417e88cc97e71374069831900fa0b2c373897518060b5c48a82fd09ba034c66a843116ea063c5f9852119421c544b286310caa0a34670853f02761da42784bf3892e127423586c30db2317c392872712ce19e4338858718a60e244b2491589ba034c66a8431031e0a640e781c3153e1fb43f787f10f321e9c42a8b73024a327410d85210e2a18c4146869f01fa24524bac3271dc20c9c4ba8986851b2e7c77d828d1df1261e17e894c851b0a342aa8e1292f338341af8efb0a7e33623b5c18f09ba034c5368a7519e20b6c6018521118623043b387cd10aa2dcc3b5812492eb0c9c4688975031e137406982991bc62a7c4bc87e90fd61fb43f78ab514da29d43cc87a716e60494628804d18062fcc0e1821b0d2225ec4ba87150c621a7c33c86750ea2261c6408980993b064467784969807335416d8bad0d8a2cdc2908725124714fc5cf49158eb232722edc8470e0e029c194832706322414484807d04022dd42ed833d11f6215c1658c071d6200322edc847014e0c9c4848ca10bb60bf460149079c0e2b245cf857f0efd176e0538329120a0c9c4848847063201f4483817b0e0e080438a86690caa245409d815500da093c2ed8856920f241c423491f973e1c92483c0a7064e242418c807d1d32248c194890519421c545f7891f0c62030460c82fd120d306614c85ef06be1fac536885d183133c65368eb497df2c8c1658b310e0e080438a8bef0cd219540d3891500d23a72423c8471725329e0e184c8983b00740698ec9093a158467783c7011a070c548408b811604923b4c78f0f322ad43f688511ded13c60eb84dd01a6063c09287690fd22ad469a84f08ed3063c26e80d3024a2dcc0eb81c706be383460e88c110aa1564548805701fa1da260ec1d709ba34d466c84f1109926e659b853f0e91211e1938e92908b1b0c37f8d1e8f1b250418c89b901a623cc47889eb142e0b6c36286cb12a233ec5b080870716231c4228ca50a621424393476b80e6007a299c9110a66211c3aa86ff0e4e1c9429f867f0ef11d263a48b1b0e4a040c1328c1c8e93148437f8e0718e209943c68cf10e51007e36582bb057a2d8400f874d0e921e1c3fb838f078e0f142af8c5d194d13c62788b6100ae166c3b5889b0dfe202a039c6cb05760af42788b6107161d343b5878700ae01cc6788e2497df2fbc0ac806d10ad244638085390e4d0dc61b8836d13c62d844884f1189ba034c0c781910aba348c29d87891e2220c46228bad02061f743cb823c9e231f7c3b38e3b020608f2462c03d11d208f44624d438c1216fc2dc839b1a853c3e5ef87fd0769025633a8a81156a025258ac589162925164a2893e9b4336847044e0180fe210a686c8af161b217c4158e010929035e06b838b161a3c3a0c8c53f1a1902460c8835f01221582787c0d71b7910c621984310e513ace3d386a48d1319d434442a185423aca6b1c8c1117e1f343d284d50bd60ec46b14d618a7613546b048e191c20b4c421405d80ba1b5c23d847d06f20c3c4458239001920e636b847b08fa05cc11c87150cd2) (ReplayFast.packedGroup 6 0x616a80d309ba007c18c807d00fe0cac5308a29120227e43ab80010382074432c8a570f8e02ac3028bfd0b7221b401b80330daa38cc0408d7680030b5406984dd003e00021e9c04d0249007e14b8c5116b216ca000c32b145224044fc818f09ba034c3ab80010fd21fac3f687f1106629b453a8cf10f32215416d8521047a0494203801e80030cac4808a290eb61d5c4fc818f09ba034c16a85b3050a0f4c0008a57080e0b6c3ea87dd156a1e5c42a823d1e22148463887491c0e15fc264c4711135000618c807d065629842ca86050002297447d8ef080030cac4808a290eae1e244fc818f09ba034c1f882db0faa1f7455a87970ec6215411e8e53024a0604026853b0992000408143f1920227e4463801b1b750f4e195890114521d5c0c7831900fa29844fc84dd01a60d5c1aa808507a629742fe83f114ae28ac507842f08c6101c16d87d50fba20cc3cb8c5d024a291402584ef15b9101e06986cb118e01341c5812516fe2d821f8ca610bfa0d541ab808500d20b2c373865b1de2161c53586d90172055a1e9c32b120228a43ab831900fa27e426e80d30b820f4c52b85e519720e241c58e07118e0b6c3ea8ab516f61c9a1e9c0690c0a196c535825904721a3c35880a502a9079603989c300e62ee40f28073108e0cf41a1834106e22d7434887450fa223941ad82fd065628a44fc818f09ba034c34882d51dd222841e981c303a2073c52b8c57148a14ec6458751089a36d462843d3865628a448089f9031e137406983d314ae17bc5c1804d00a21dd43ab88c705b61f743ed876314f2335467343d385961b9c3488c570c122d9c522853b191603ec17581f907e229742c38c7707a62c0c2dd824d061d0fc62f48e9b1c5a1eda1b8c0a7123507960398bb9108e01cc16a80a70d221d1448d81e504270bf477441e5865628a448089f9031e137406982d5053230b42d98a0f0fd21fac3f68ab514da29d43cc8b73024a31440268c030386074452b8c57148a2fa433c875080e7211c383800300e639bc3894073800601cc194893c811708a46574073908e022c039833d067e0a7c03e4073908e3a14423800300e6022c00182cb16622c8c56b8087108e28bc053891906e2138472c84d703ca0fc412181d104250fc614c8a2f014e246454f87eb14da1fa455a8691031e278c474884705b61b1459b8c5f0e4a14e429f83f1173e18ec60c4371853228bc54f87ed0f320b2c5988b2315ae021c0a1818f1422278c4748707042e14ec51681e5023e378c07d8a0109de22b451982298bd23bd20f2c299145e2a7c3f787a70fda1eec3f5885d0fd22ad416c80cf1ba2079210bc7f110aa1fa455a87fb0a6615720f2ca011422278c6508a310bde2fc466681f9013a317c3928a330cda18041dc85d6813b1b0438085a70b4a18ec3f9408b80060072039c2fd12bd0076193897e8007000c423801d14960c9c72a401d8006211c00e833d067e01f4194832712820a7c4c1401d814e000c48e884706520c9c18c898300fa00743f587b9117601cc348821680e725045ba807f01a623cc47889eb0e0e2544043806900e605ec0be8ebf15de3b5404e861b080e07040f6801b03ca291c4b185ef19720e2477c808b0fba1d8c68f8cf30d86247a045c2db1c761b1415d87250cf224d200ec8470006029c48e801d0116396204ec07f11e62bbc76a8b5700da101a045c4df140a134c266832713060ca44a0831900fa2dd44798951013a022a10bc2fd12c6020c1af811b152e3284523409d80d201fc02c809d10ea3afc76a408b91e6254403482cb140a1b945ba807f0e2a328432a8aef1d7e11fc05286d90b2635cc30083e6803b211c001832713060ca44a0831900fa2dd4053891d11e62544034801d118629dc039817b1d7e2bbc32a871480e71a441af82fd01050076193898306522504479831900fa25440348a7514da2dd40698707003a3284523878d03a20bf44b1401d94ea33c424b81c108d61b0c5ab872719b22bba001c01d06820cf442385db031e0c6403e84dd01a6029c00188c31176230445f876714ea21543d388c516e604941b880730452085c193808a8453063c26e80d311861d9c0928b731182215445d8a75183a33c2039c0fb031e137468080d314ea33541a08343067a0c6403e8329064e0d6c114876b0e7601cc27842178a4a085c38947e796e6007c0924003803a0cf4423831900fa0ca4193800301162574495408b85960a7c188898902761cb47148ead0fcd000e00e835b064e0ca41a08343067a211c2ed818f063201f426e80d3014e022c41a87910f72213c44788c516e604944018d0101f61cec6528789000608a43b586e705960bac17e81f912522fc4650894280070dbc0018c5d02051dae19e84dd031e200c1a08343053e08a239dc44d0ed638921f4c75b07d2319c666873a87d317b42f78a908453137437382cb05d60c3c17e8db9129a186c0288d47186230ea045c01d06b60c9c194834106860cf442385db031e137406980a714ea0dc404583e9089a08a43ca87990f4e21442af876b8e422a9438a422989ba08a2278c939119229d453684dd01a60b6c23486cb19422d841c5894287d30c6403e8939119229d426e80d30ed601ce27880728117007419e8847063201f4045829f11a1022e42385db063201f400e833d014e137453a83710d22)) (q (ReplayFast.packedGroup 6 0x3622104c33d0416237c12f826304d209b475c821f1b1e14d416586e700aa27444e48c5709de0fd410482eb020e350c0f68e668303243c06984dd19e21e4462888dd13962d3a0b4c9dd0df6274c46e89c5014e243c34886350c7e18e43a2869313aa39dc6c78ec713a2313c62b89c8804f034c26e852319e21e4462888bb13b61bec5bb833511ba27144e587250e4e2c6c336861d0a6a14e429f89d10dca05a40138c210c86272462984ef0d0230ac4eb40278c3a034c67887b90c8e105c20e849d10621f7c16d82bb057a009c463874d0eae21cc1328d6b0d0209ac2fa8055043d009e026802682d318fc5cf407380e600041b88338811b19a46204073800201cc040c7070302276a039c00113b609dc00089cf13a6023428b852100e6029c48784dd01a6272c0b489d50bde32e42458081135a1c0c15c8345068e0b6c3ea87dd11361e5c3b1857f18a22c72040c0a7121e274c26e85ef19720e2c28b8521067a034c46e89c513960c2438a84690c621ee444788bb1a0a0f1c3ed8a790102339c14887af1a710f1e16d86c5118e306c338881282d300044e789d3011a1494498807302d232ac4d6416997ee0cf40b4408d800201cc05389db04ee273c48780d313a61374678884f0f22276c348833d041631441e389d5011a24c4497818716c6047c2ae89c901f614ec4e886e5190206da1e3c0d309ba33c43c88c511176223c42787b911ba27144e585ef184232e44e4838b071234141e38831105a1f7c53c82db19ae1b2446382711d8a204a1e3c9db09ba034c46e89c5139633545d6849717661f743ed846b13a229e437284ef19ce2f640bf8774811b273c48789db01a633c445d8791067a1c1c46e89cb011a26b415c8ce9068e0b6c3ab87dd0f121d8c6228bb30206047c11dc17b00c5023648780d319e21ee447d83c710621f7c16d82b7061e0c4414f813b011a1afc620408d9a52313c4e488df0ca2023411d8d43007229a21e3c8fb121e12741be808d02d31c543318c41027605a2046c8df0ca22c542c48dcf0b6e34a43048c4f1391015e26e849d0ac204940468d11078e114402b876d104501ce19c800100e60dc613b81d1039227546508972841b19d42f48827106220b45408ab50ece1e9c5a28c5f0e52314436087190a7e1df41068df4867300044ed40738002276c039827785fa254a0f2c4dd19aa23744e289cb092e2ecc36189d10e4e1c94372853f0cf219c40f28c31139215840c68d8c848b254c109c2fd13b501ce00089db0e0e01cc0c0ce6d0e2501ce00080a7121e274c4e789db09ba034c46e89c513961b9c039833306420a4449889ad03020b6c3ea87dd0fb62ad43cb87630ec229e46288cd5189e27240f285210e2a18c411e86c3042636bc0bf85571df108f639289230e4d084e36086c30dfe09c44078b6083cb125c5d9846b0d8627443938c5f09de14d45f689d68303000416582910486029c48789d313b61b9c16a86c903021f2442e87150c6209c44ea8bf70cc6310409d827906220c541aa822d047e0914005806101ee055a0c0c6c50f7222ec6278b370e4a2c6c62f89c90a6a19b461f89d080e71a44053890f13a6276c26e80d311ba271403989ad0e060ae416d87d50fba2ad43cb87a90ec633ac6748c7f19061c946288cd5173e27cc4eb89d10a42308c24e89c9071232044ea407393b61b9c26e80d313960c24165807305b61f543ee87db156a1e5c3b18a7918a233540408497093a11ac36186d90e4a1c9c62f86790ce214fc4eb8b1d0b0e0e244ea408192e61c1c4e289cb0a4a1484650833913aa1f8c2f78bea80e70b2c4ed86e712e6137406988df0102254449881870a4a01cc67887910305020618489730e0e237c46e89c5010e01cc0bd818712620ce45ba807f00d21f8475f88c71daa006c6834073861225cc38384dd11ba2714039852519420ce44ea84070fc101ce15e82bb0d8a13740698cf11bbe1e4442788bb0a7214fc09285610e4a01342218d1c800301cc0008b5080ef231c23b889a800301cc0008bb8803f196c4a882b115190006423807303ca0dc45ae82d50fa22394000835b04260cf418c807d0656301c1658a61003e07040e88a570c0a36ec18888211da5007e18c807d1b3e0cac373834106860cf418c807d00fe28a448089f901a632943c4881707e20b6c56c875b04160b2c26e80d305b61f543ee87db10661e5c42a8761047a394c07d82eb03f2088400f85e51e2210bc2908c7118ba381c2bf84c90205007e16580fb0bea170413b400180e61f4442381e506e223945ae82d5014e084c193832b14c228a448089f9031e137406982d5000201dc14485b30fd21fac3f68ab514ea1e6411e8e53024a283c026860f003e07040e181d119de295c5ff8b60803f29d466a8a6d19e20b6c29086c5118e1c9433f881280030b5406984dd003e0c6403e832b14c200040ad853f133602040e081d114ae1f1c54689508103034c04087e90fd62ad45368b3705b502061958a29120227e40c784dd01a602042ca84f105b61f543ee8ab50f2e1d8c42a87270e52394c0c044f1831e137406986c5166e377c46188bb118214843b38a750f9a21543f34081865628a448089f9031e13740698a571456020416d87d50fba2ad43b188550e4e1ca40c0ccd503021fec408408189ba1b142038b371bbe207c46085211a15) (ReplayFast.packedGroup 6 0x13746ba8e3d10c20e24427826d0ac10876291853f05120a5c0c784dd0182031c6d28103172a295410e83f58c3a190c629421d8e1a22d4457876710be048c10e8d26847b1bec531407392d6063c47e84dd053227d45318a9f0df6148c3f487eb1bbe0fd455a8a870a72354c11e402780e60bcc013441d97be309c09044179d2a0d7a013c0271499103e67c8bae804f01cc179802687eb0a742268b8d06bd009e7498027067e0cf403983f51381101e196894887eb24ec19689490e2604ec62a874687e3314c5648e070aba11bc3bd884e80cb1d9c3cf80c900ca0522013c02712920dfe1968e9286e30a641b6c2ef12d5009e013861e84d31dc462a420d86e60db42d489ee804f009c1778072804f25ac013818f041a216453b835f051e33144c5420d804e063c47e84dd00e63404401820d0fd21fac3f68a77156a21743cc87bb13ea09a41b885211aca29541bf8c5101a2031c24984e9177e16a21bfc9f50d220dfc29a853b14861c5468b865d13161dc41e3c31b13810dfe680855f0e4e114437f8d2f10390dc60138073041a29dc3f48ab50fda1e643dd826913ea063c26e88031a0223f434881910ac20dc414b8d6504da0ce452a4371804e08343f684dd031e157429d8a430a6a15840c8807314ee1fa455a87990f7609a450689f51006340447e86911aca295419c826d00a23adc113821f01f6177c2f281f914b61ba41dc8b3916510ce62078413161909b6228881d1036202c3b286ff1aa909a60c784dd014e0f0402a8e530a0a048c06080fb1a2a09a42ae8727091a124c3608d65058629542f88a7284d30f0447f85350a76290c26188e7077a12047148ea7197a262c52a828f12ed0836013818f06be0a3c7494073800208344a782fd00e5098e17e894e841b01cc013820b000226840c784dd014e083449680cd0a4a098c18289a70302099c19e833f00fa1b9c16583110e5609a44d1889f0bde267c277826d0c020ee445684c105d22ce2136c9a5177e09ca134c9a1031e082c2928181060a033426e8269113e267a134c6090dce269c10589a109ba13bc64089a5036e17a407d8b81023e012c3c8879914ea21445c24267800205ac4d04263819a13743968ed11346227c583899f1866265a106c073004e082c00089a109ba26644c988d51dae0c144d3820d0a42145c131833d067e0d0c1a0807d0dce0a7c38a82cb0c623abc188830f027608b46dc8c9505d6268c07d85ef1c22319c483888e84c7269c1058305031e13744cc899311aa2a7c61687e90fda265c4198ab50f76022c4d28d790dc608a410a89a30bde08840fc85d70cda10ec2aa872884530ebc1dc8c5d133d083605380011342009c0c7820b00e63b5c0c083c1134e0c140b5833d067e01f437382cb11f60c4414f830f0e5604ec4b781d7134617bc31e8273134a35e40ec81e58596121405d8e0510d6318411f41d98dce13bc1dc8bf90eba13041748bd3181d075e64a87148303269c18289971dfa33246f8416b934e082c182818f09ba26644c988d5153e30b43f487eb0fe2265c55a8a7510aa200c2b0855d087a110c226853b045208f44cf89a51af21b0c27783b917ca1252039c0011351015e02a8996809b1bb44764031806230540ab815908c605ac0d340278002009c0538c6a804f029c4924001814e000448789cb138a23744e988df139e034c03989dd0fa223944e18335004e070416b804d067a06044ec89db03b227540e881c703ae254c15382ab00ae18c412b825d10fa01b409d88d30621015e29186fb09ba35d43868e3d0b360e2445488af0f22213c44d882b00ae0ce42378471031a1d343ac8775103209b4133862083b301fc302865b0b721b542c4831111f604ec421887f1881060600080a7121e274c4e78073004e01344ee86910e8a276c13b81c10a461bec06988dd138a272c0e889d5030218c431a863f18c6275c33a81d9104e20b44158ab50f4e39cc66d89d11d8e315c6fa89c883b3137406981e48303148c37d84dd11ba27140878d750e1a38f44e888af0f22213c4478c571056314419c89c919aa111c2f9837f173e1a72026c9dd05ae07043e889c311ca01fc19a80d311ba27144e5818113b2276c1068953054e0aac02689d5038e075c13186310c6e095c12e887d00da141c42180ab03b1098e29186fb09ba23744e289cb021e35d43868e3d13a2166c1c48383115222bc3c8884f11761b944e4889b1056015c392872709de11ac2378471031a05fc29a84c10eb21d341dc88190eea19f44eb404d8556184446f865b0b72095c546804d0da608d443e808502f23942106c1c1138623943e888df03a2007c4ea41818382148c37d84dd01a6276c0c086310c6a18fc106863912a6275430588670b7e275c1be8c5f1c2e1272106c9db0382137406988dd138a272c0e889d518c6275c10681e599aa311463441818a461bec26e870d1c7a22bc42788bb105607920b4c0d309ba148c678884f031a32643eb404d8c22079c2dc82ab0daa16247588c40804f0914053890f01a6274c26e89dd0a4633c445d884f0f721e4437d8b770c62276c3e889c311ca01fc19288dd138a272c628802702d20ce40c089d5184218dc321820904c609a475c821f044214e4026859d10261274463823084131d6c6298823156d060648780d309ba33c445d87b90412060219cc53f02be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x214c28687670f3e1f0453a87a700ae31440928149093a329410d83e908321fe467f4065819a378c4cb85250dce0d0c1a084dd031e26644c988d510062ae464e8561133e113461884ef194a1dd426287f90ede20fc032801b1062226424e838f0bde3332048c2f306da009c00282f314c60d6468b898b039a359452a405b90aa3402002c359090e000412389a9048e0d64243800104c6091c3838359014e121c000890b000a343c6e38331125a26644c988d711aa148c01381c102d61a4402d801f1345016e29186fb031e13746ef853f0a76074c0e2805b0eb21d4c3a788230f16040c048805100aa348c3f587f1150e215438685610c861142002c359090e000412389a9048e0d642438001014e242c383802703820bf44a78d0f06620d6c496800513461b9c19f898f09ba063c46b85230df61c1c1ac801f134e1d140578c570c12267c087846d1ce618c44158c110b7d02be4cb8df1088e3214429867518c9001619f84dd031e26644c988d50a461bec0e981c500b61d4c1608005021e11b429d85990aba21543664005838a074c37d805b0e9e32943a9878b06861374002885902061d9c75b405b89ba148c0638471188a0604413882b015e22bc44d85990e1900166f387210a4613740c78561100607140e9834106860d6c37d87590ea600143a788010f161ecc65281031d6e3a0422282650f1e0ecc27481ff042237fa019c03300b502460e281d309ba063c291812303021e6406387ed10a21d3c0488d2284cb137429181c5030236943ba8eb700a21e443ca8a870ec21c342cf8224830313742918180848f009c0e082f306620cbc18f89c1058a064416f421f85e624920c8c98b08d225220c0cb730f2229d471e85a1093904be01e8eaa804f0d64243802680e701fc6148a8901d2037c1bd405781a20f4a013c027000201cc17980a70322132417e890b129e060419f807d05961b9c1a08343067a26ac29186fb031e13744cc899311aa213442c884f10661d9c3e08a75150e31143868d0f06620d6c3188247133e087c02b8eb71aa618d43bc83f10f3a04ba123c4dd0a65015e03e82cb0dce063c26e899911aa12bc1fb821f09de015a0c0c94f1356148c485818f1bce14ec4cf8247134e0c140c083f504c9091e4d58de70a76267c29a84dd031e0cfc03e834106861a444d585230ac210f437389991326235446b8d0f066211dc49684ef0dee265c74083391346196c57b86b70b72266c12388a689930644053890b0e8a0bf44a78691067e01f416586e706820d0c19e89ab0a461bec26e86f50992213442c884f10661d9c3e08a75150e31143868d0f06620d6c31883f7133e14ce29d846d176612d408880fb17810fde03e892d00fe0b2c373818f09ba26644c988d5095e087c75b853307ee268a10fc0fb02060bac3c581f90ef2014410f45338dce063c26e88d716e6048c060805511da265c41f81ed1a8513261a083431356063c26e8de70a6a14ec4cf8477898a1a444cc899311aa235c4d58d0f066224b403f848d107e01b423b89a31b3e0ce223bc1ed1aed064605384c905fa0642132cc571345064666f894f0322242c4d5852302d61a4437d831f09ba063c6ef853f066226644c988d5109a21644278ab514ee2a1c39285b30e1a19b41328285052e18c41fb86af0c0a268a0c8c90b1356148c0b586fb09ba063c6ef853b133e0cbc4b78331125a01fc29f853511ae158421e8477032213c6246899a88ef242c26e818f1356148c2b0843d0d221b94197896f1332264c46a85b3012211dc1428289107e0ce426289a30dee196c35b44c9814e1d1417e8cdf0992253a02bc0570245132634889ab0df6242c26e8523031e377c29d899f0dca0cbc4b78331125a01fc18f853f0a6a26644c988d511ae1bd4379848d1336131441f806d099221644278a77150e16cc3868297051218c41fb825d03da268a264c9ab0df6242c26e8523031e377c29f856108ee10f426444c58902041c26244c98df61fa43f58ab5150e1c94386866d15f912361658b3088ef242c4d5832f12de063c2918331125a01b434884dd1332264c46a85b301220a1414483391346196c0f6825c88d301fc61c4073800226a4177807283231bec3f487eb156a2a1c3d140738002009c4d4807304da0644531898b067e27044a4807f18720cf447d8ea487ef148c37d84dd0eea1e6c19c884d109e29d45438c450e1a04bc32186370a1a2b2219cc75b1046148c37d88030ac20ce456484510c6e0e0c686870c8673190c19c8bcc87eb148c37d86390bde1c3455d88b30e4221546f3433b85d61bac3768a3e80e7029c00080270e862494039826d865e298a039c96b00e606461988a6280e701cc0c788fd09ba06443f487eb0fda1fc455a8a75150e1eec42a8431100627d45318a5f0df6148c392870d188a1584336861d0c6210f420986b30d5a0fdc40c8647050a177c4448d3f1ad6088434181fb0eb106464a48073047a06444d4423d94c6087618f89c083232a7c1448297031e23f426e821d1176230454388551a02200c11e89f51316298c52f807f0a4630e438681910ac22e542098b1114a908761848a9f05120a5c47e8431047a1c9c29f87790fc60cec4fa8a5f031e23f454f8289052e10c4393853f0ef21e2c3ba87251636262c10e807f18722e5452a83f50a461c9c29f85390862) (ReplayFast.packedGroup 6 0x235c165820705ca065c7588c07188601bc333887f0386055405a883e83c7078c31c81ce83c70c7c03e86fb06620a642e080050aa60bcc4c988d51a1e24b44d185ef197e19c433c81e31aa61c3428e81ff184a074c05741ff93261d2c40d88d511ae0a646cf8ac9089e05f43538dc506bd078e2f78299116a22bc53b885f06be349c0be818b00f2296410840af8df60a642f78cbf0cf219c426f80550706309462d81c50882112c0f1870d0a3a204c564874f02fa02ba0f1c8a9116a22bc55a8a770fa62f2c1af83cb17f605f44f9412f822a009419f807d067a0cc400282cb025e18c431c81cf0bf2318c58182f30072235c687892d18ee01fc6038eb106ee310c09b806f03c60c4a097c33f00fa0b2c1ae834306820cf4198829903fe073c2fc82f311ae343c4968c7700fe301c7588c430cce318c5818cc710fe07041be8997077620fc26f84af015617cc02a8c5b089604bc5c041ff867e01f4165835d065e0d0c1a0833d0df60cc414c86e30b8200142a985ef05e6264c46b88d51a1e24b408e8d530e1a14746cf80b0823b17bc45a88af04221d9c42f81f91a4e0bac0ff80fb0f5e1ecc6d2807900a20472108c5ef116a22bc45887c11056217c3d38d3f044a349c353805104ca1dd429683891b4a1d34238849a83c708d40edc19702a9073e17989a2823700ec08d81171a2209920e1c07f02b2054c0368137107d04c609b8152822b0cac04940b186820d0c3ba87c3067e0a645d08b9f199a15fc446888f0c422174705409385e62c5a012c0050aa60d64012896d120227e4514890314c2297414c85e90cea0bcc17f8dc31356249c03e80d31a1e0ca43e881db0126254404381e30d821b0c08a81fd016205f41af843b0fde104c67e41158b8a21c44348a770f8229d41af8225023633ea058c2990bd2078c36186c507de034c33a87750eb61d5c3cd884b0262084416d81cf03861964058841b0822105434f8d95111e151c53a8ade8163034c33a82290a8e32bc39488c3117602c453a81151d9108a65d98751016220c2108c7d50fba2ad43b18729108a134c2a341e38cea317c6bd88bf08263aca049c32701a619d42f48299000a154c04986c10dfe1c044a8874b1016021c40d887b03c607f43ba817d195e10ec0b2844f09be105a0f1c5e903c61714324817081270c9c33a85e9053200142a98c5f1af6230c45f8a770f821e9c1af86a502fa062c04981d1039e070c16b8211103a1dd422781fd00aa0892108c8090e9a1924238878083b70094530896d14ba0bcc4d58359120227e451482ff124e370c03e82cb0fa2343c4818487067a0d041a18c071142083c20681db1b3e381a107ceb11a6d076e1e089011452370c03e83590fa20ca406989031b3e0d0c1a086750bd20a640028553194a1dd43ad87f9100e212c411844f0d4a223444c888f15022ad43e08a7519b6076c284846f0a82126c3be857d19fd076e2988bb30a8d0096012806185e63ba2012c3ab06b20bcc01289171349009617982ff05321bec00285530bd219d46e1832f04220854687832b1216264c0308c5f1c4235ec46188bb117e18d431f870b14ee1f0453a87a50f4e0d7c352817d0316024c10781ab044a07f43ba8ac90f5a369423781db004a126a107c11b022e083c24b86c70b89024e2f482991d36089c0fe826480c301f41958331125a027c4c9890b0df60a642f482150cea084416586e7000a0d6419e835d180e08a412386310c6a18fc385827d03820a34352888d112e2ad466d8267010e0144049806104ba096c11a82b484cf0cf460388d713262e841338507188612345cc845b1d750a3646b8d9f087a0d0c1a089930df6154c5d0875b04ce141c237882319b6310c22788bb00de10a426f882884fb264c48586750bd20a6413e86a5111a226455a87c119b63bf411380511742099c2838453188509f61a1834111ae17a414c8553087a099411387b7156a336c6cf82678a6a0d044c986e717422fec283899f188613b4262806f08520e8441f426580a201545cb4247867a1bec14c85e9042a19d4108832f0d3e223444c888f15021d9c3e08a871aa61c3428e824704ca08940fc82eb01f6048c248811c84cb01441078ea11741091e1a183410cea17a414c8e9b044e07ec0288ba10eea160c3bf87c3045d08a62f489a304fa18e42be869f111a22644478a810ece21745438e5b0437168c386820f091e124c092421599da2a746894211808200ec01f8e19044905be0a9806902dd02462f4809083c7396c5e38bf083bf119435b418188822fea0b5c513062905260f481df1091043e1b783730b8503f623684d10801025e7458b788123073431e82728117078c5934065826e025c73e80bf00de009e2418ed4800b0d642438001000a26841798a4c800b0d642438001012226a41ac848700020244131809106b2121c00080051356029c485802700ca082c26e818f1332264c46a8ed7134e0c14616808b153e265c4d28d790fd21fb43f782670dc620cc55a87990f4e145c290822900ae1c5410a8631134607142f78ccd167e31c41468759015f031c07e841680cb242c131833f131e0b2c19e83110e5601940e689a3065a24b409d81d680cb0cf419f898f05960c44096820b06860d0426e818f1332264c46a896f053e304c74c892d134e0c1406685251bc601944268859109e)) (q (ReplayFast.packedGroup 6 0x2f4436e89a513521b7c19e80b1134617e4097899715a62684197896f00fe301c0ff8eb10676310c08388a5107d02c61a083430d22096c38e833d02160a64010821f11aa26644c989ab0dba1aec35c86db0c720fd42f7832f0d3e0d7444c888f023a1d9c42e8d530e1a168c28e8493091e348405843fb8706168c62d886510c6217c2258a770f5222441af83cb0d3e05f433c89f2843f0bcc531821d05e61a4412d8a6306622524660832f13160644420819b82922f0a085c21f0336008408582ff043f066c010821f12150fe6374858715ea07ba1edc587160616ec722827903dd09f628f852f07b5066e0cd827d004a31ca0cdc69103350fde18e89c087af16341eb43698dd60da204bc4d1012d0fc61488090835b1bb40d643ef89c2107a06ac4cf01a908266a8820887d3340468d43db88623bea1ebc4091cc5046e37d811a87a7135c6f2436989ca0da204bc5e3012d09ce2f0827283b318040ec43d18dba38b204ac6dd01290eae3708d6286e70dcc27443938dc21a5a1c7c6e307ad0dde399871281fb1b8407e436f808210ba171c4ed05c50ce637684c485e30d6466f42d785963182164c6eb0eb90b061e08f04856b197c74f429d8cae192a132c4251d19066e132825b004a066c13e42018bf60eea0cdc70712920bc44d48c4d01b723fc100895101b6066a132c27d004a0992146c6eb14b509f6012892484cf1a7c3528413089d09961788dec84b700940578a62848f0614066811e815f0cac057421b99ea33cc58e41eb83160a741af41df98be15f46eb416b80fe23fc18788fb046a21240cb8e32815f02bc01282ef135102be01280af14c5046e37f87010d86103a057c32b004a298c0128a5f004a25ac0b581df03d60a6437d802513ea23f451289a914aa052c2f7821b015e046a10dc33112920cf419f89c1065e0b140c88eb11316301c5da806f1cfa3a920f1c33103c50856036884884230bc449241df804a077c53181eb804a0cc4197831f03c726a44c589c1032230a20efc16b03be009453141df804a297c2e08ee3004a2954012896b0c7215f433a86fb0532388434f827306ba223444c888f15021d9c42e8a87043626d20b5c025124a042e17889a8813f16e44f286670ca60032049c6250b2501f62d1869f0d3a0e2414e84a0804b0bf4012405f89a22dba013cc5f156626ca012c0251baa0012012c005004a0bfc0948093004a009c17f892712da121c5078a2b0c0a001402f84af0776240c34886e7013e161c2e985d90d0e1a1417082e50652252c18c819700fa0c9c584820f1d463bc204fc4871456181461082d51206001439c869106b20c9c58487d119be1f1c00f809f03da042c4364093804e337202fc5530e360b8c52240278656338c0028025004e1b8c4b8802501260bcc08680050662371c687892d11ae2c8c4a8819708ca0ac403480a900be00a40e14027812604340028025004e04a627d8db708bd009e0128129004d01ce49f898103d601cc6c582c9107904a630280050e720bcc46b83311b8e343c496801f00fe196c0f6883f0217042c1aa83571336077c042410b8596301c7588dfd08b2244a013c3bd0126001401287390dce0cc417989a51346265c49685e5065e137c02a896f1b8e025c4cf84ed004d025e1c1846d07620f2c4028a7510ba025a013cb4911ae01fc01382e706aa0d5c263819713360214240837908ca01a40548029110201861868150804f235c6038c4308b201bc2b885790a96065c11a8128804b00142438359004a1b8c030896d120629840f1821105aa0854193898d021617e42c387d119be0b2c1238027160616ec12686670ca634dc0b586d8804f08041c9839b10da009c36c424786b20b5466f87d10b0e17e43718cad0776228461b82e506aa1754345887707fe10246318ed51b9d042e193898d0532240c51489f912020014243835914ae28ac2f78a0f063201f43e8825b152e012c123810a84b707442f780d305321edc3dc87bb156a29b442e8e3b05b61b1436482bb0e4a38d43a786791d2205f46a2424788c2254210ac21103c60184530896d004a121c1ac833d067e01f4165821516121f4460388a115c2083a114c1ab1a75085619f807d05960cf4069829912060014243835914ae28ac2f78a0f0c0213ec58487d106ba0804603820f08a6042c0258b8309a629146c083b907f600b41ef410b89f618041f3810b07720df452284d3197108460308cdc840717bc26f83831ba22dc43dc41e380c2395a08acc6318de1752030c3ab022a0182097c7a1008e2d4a08ac6fb004a0a6408a842d086633b410a88bf0bbe17bc3d38a1b065e1a8c2c3897b0c6216e40f5832b133104561958114823732fc1af867902fa062c08d8e890a3a1c32057c2990bde1fbc3d386a70fd6217469382030fda1eec37d8cbf0cf2046c386851d1aa619c40028553015e206440587b5103a34f4227411b8bde0a640028553116a22bc4588a770f8220ac42f87a706be349c353817d0316046c1fc8224822b009408a812f063e01f437d833105320434371800503c617e42c382f311ae343c49681ff0bb217541d783db0cda1c9446188c114ee1f043e6835f02f608a431885b718c6070477e87a107a20842114c6fb0e4a22fc3d388c10f9a0bcc46b8cbf0be6265c35187a1087a08464cf857308da134c6c241ff80fe) (ReplayFast.packedGroup 6 0x294348835905e6187c03582f300be1b7452d8cc102160294383810d090e01f44e0808700c632ec47f8197040e0b0c389856d0ace0ce40a482df1872163c11981be810f017c08580a505e6330436e8a5b00d601f466189c080fb23fc16182990d22121c03e406b80be0bcc36e8a5b19820294085869106b20cf419f89c101e6187a02fc05f000a0bcc0858299014a1c1c086848711fe0244375806b13821c0c04380951292018c0bd819706be081c3f487ed156a1e643dd87270e4a14d4336809b141a2d9462780c10382345204dc3b909d62c8204ac06b07ed021e4e087030dd6170447f80050aa6042c14c80a50e0e04342438a4309a611b418e894900c605ec0cb835f04be081c3f487eb0fda20cc55a87990f761c9c39285450cda19c404380950b0e177410085d4812b29d44fa88fd14aa347c2f782bf022236943d78228810f134c5ef812300aa01441b7406b81220bcc47f805f000a0b0c14c80a502161a44243806b00fb03cc1ab8355010a01f44a481970e2a04743188af105ca021c506809b012a295204dc1cd1849021e37588ff08c20ee42758d810ae62d242ee83d70da6163c1bd8bb515f20e5402c84ba80fb0d543758143030a0d7c3f687991b0e28341dc84eb1b022d240b9871515e2189c5da86691b722f9c11f406b814a024437582f311fe017c00282c3021604343488487148602c41ab8355010a021c03e8949032e1c5408e8af100d6161c7228e4d1c9e3afc2878c39013615cc10283d90a0101ae12187150c621bac1618691090e29540e68c25141a01ac61c80df0b1e08141eb8e4d0cd60ff4242406b82b2054c035821b1c0a19aa03ec10b014a0a640c280cd06be1fac3f68a750f32361c506807d15fe17ec73883da80fb042c269818505320d7c3f687990192361c3f787a70fd6217453a87e9156a033420b810101fe11b451289f511fa00142a980a514aa2ecc67d85ef199a09f428f87150cf20dcc318807c8163042c1798a4309a6024437585c1144a27d447e805f000a0b0c14c810d090e24ec18781e50176086c116894905d61b640c280cd03f2161c1af841714aa1fbc08081d304de060a048c05f05e6042c14c80a50e0e04342438a5b0122270462588c314ee08ec1af409185e6296c47f805f000a029405884af01d20d5c1aa80850122096c4a48715012b1ef47224091810e28944fa88ff11fa154c14c8a550122262c04a89490322065c6b840958bd219d40858299030a074c1af87e90fde02543d383b30fea099a074c2f305860a6417d80e8816302941798a5b0bd219d451289f511fe017c00285530532042c52184d301620d5c1aa8085021225240cb8715023a18c40488d7b0d3e29544478e4514ea393c060811a823b25244c581911ae1042608584d30bd20a640c280cd06be105c65787e909620252058c3bf014a0bcc52d800505860a64105869105f6184c058812e80bf0cfc4e0811d067a0014179810b014a017c079c6eb0586043424381090b0e07fc1fc8e4d05be120423f80f31c8a2fd2084c8ff05860c3c49d86eb0d222954084894911f63ac438a86311d5e2bc45da8b750842108c4c58db9039a309450683b909d617741f0858f06f630e40158d148213295451289f511fa1bac0a181d3141a0ee42758d81169204fc084817517f1074e06685ef09be0e0c6c382030f2207140e98a7510ba126471c846f0c65017e08e86eb0586121c19e893b04361b642c3810b021a02ec17581f9000a0bcc52181e500be252210dc0bd1bdd017e1798a2513ea23f408e85c106820d0c1618a5500be060a0f2c93b017621ac161830f0dd623ec7588c3902d607920c1c5ef0216134c14c818504361d9c06481828437042c06685ef08da134c14c88311076226467d8497199a147c10d8ac90f2a01444904183819a134c3b387c1048e060c11081c50ea1017e2f7846d0216134c14c8055070608943dc87bf0f8229d46ad87a914e6017c1e78581018e112c692411d867e270419e82f305860bec08e433b801a005c683411d867a0474179829901d3082c37681b7020e042449d82c314b62954048898b1826301c0a4859310920b7c72680e91d51047619e82c305e6047417dc0a503fe252412dc7150cca087e196898a83ff3ac435f8bf71769047608e820b077e0bcc348861303fe296a10dc46d1a4233ec10d836f096507fe052833d000a0bcc14c812f85860c3c49d8a55141a02444c58c130e2604bc5e1824d0e2904be05a8849006e00a41f1856907c9047617988fd14b619d408584df0be60a6402a8d7d06820d0c4fa8a43192e26f43b387c10eea0d740d58da516c902c61798a5b0216137c2f9805505e6290c52a89b307620e0c17d40a58d22096c010821f1352098c10f82f1043e1a4412d8021021626ac198892d0532082c5e886dd134a26a436d810d090e02c4197896f014a17e40978587195a265c1d784df15a617cc02a89a109da07fc2ea866d023a1a7c3188c63160607041be8efd187a0f2a08ec88d1132224455a8a770fa61ca41af83cd0a6a05ec69940a5843e1a4412d802113560cc449680b1065e25bc03f8bd10dba269446b89a9134618e408e8d79132e13bc1dc8d81107e254402c83e707ca029401b8e32823b17bc08582990dbe1b7435d84df00aa0fea058c69104b6008410f82cb021626ac198892d0416))) (q (q (ReplayFast.packedGroup 6 0x804179899717a2253c4cf8be90a76230c56087671a1e269c729865b018201940c140ad8596139c26684870df6091c63e818f04020bcc46a8999132e253c4cf80550a76363c46188c10ece215472981230abe030405680fb089232943c180d900362b5441f424798fa079437d853b1b1e2b34295423389ce091c1798c7d11ae265c6cc894f133e26940c780550bd608cc687424786620806179892c83870cac0e140f38b0e17e437380f2822b0a642c385f90dc601542f981151ba1070e0e1821c822b08940e081f90229070e0e1807283ff14d46df407386b2080403981dd80420002039c2fd0402015c064821d03ba009436f86dd0d7a07fc198860518fa148c26e818f065e0bcc1238073132e3ba4687892d0b0e196c03f882f160607b41be883f092a210441880c10ece2d92039c073133d091e17989a48403015c19586e7048e0424100424789da0bcc107c99d17a20092097c94b12060d6414488e480af0a5c6d9812f052e283c064805700aa0bc4527818f06320ca44e0820f1296295c50785f103a2240c123833d06ae0d5453f8085050a0a3c14c898d14c201fc034821108fa11ec43682b501d629ac0ab424786b2252c481828d11c9017602e8210841f293c2738a450a760fbc530805514ae0744194894b031e17c4105890305aa0c34193898d04661f6453f8285041e11ec24f8951056a34dc034845d0851083e03f82cb1206091c107835706aa153c0428e51056a2a32107ceb1041e0ad45af42338a7613841d8886f045a19b421e8232861b0b2c2738a450a760fbc530805514ae1384194894b031e17c448089f914520d6419e8343068223941ad8e1d1d621bd437b8851117a0ad42af87fb087a11247038c8d0d590bc627a832912962c2417d82d505e10bee481828d00fe0d5c1aa8211032e021423e806910da03ac0ac42bf867a0cfc14689c08553198435b405b8df633b450b88c1031e016a14bc32b025d0a3602e828884c734646138d4c848f07d401c8a34840f14ec10382468033129c13d80e10031073e27080550f321f4c7298ac7079504be66e81cf025e0bcc131428980fe084213ec27b1cc909be14c8c0517122a7a097c31f13820cc402b812f05e6099e687892d09ce01fc3738479008a0842097c31f13820b2c37380c906621bec02b83bb03ca1b7c0e18c7d031e14ec26b82f311aa264c4cc88d7132e343c4968055048e26942f8825b134e099c0978f0b1bbe0f4c46188bb0a4e1c2c28c810114ee2174693835f05120a5c3a88ac9070e359a097c055031e0cf41ad8cb7035608943cc812f10a239fa133c5fd09ae14ec0c786e70df61edc3df8ab50f2e21546c78e530abe19b4060843d0ba608cc589425b8be218e414c844715d5091e02a84d70a76063c36f86fb0bca0ec4437867b0d0208b421f844904762e84564810107a508ee29b85190ebd08ce37a86f70d5a1ad44cd824b114d08b62af8dd30799070e19884f505e6235c687892d00fe084423e8379164603ac0cb81c28423129c252827b01c20dd2103c03d007e0e4a101c4e109b228ea0f2c2f3133d031e11181fb0ea1015e1ac8057004200945a8405785fa080c06481e50d761af4179899d11aa264c4cc89a31356265c4a789a100aa137c1c185f10a46063c2a18abf106220b4415843f0ece29e44288e5300ae2c2c2d18803018e376a101c2010e72079436e82f317a20fcc4d2420183ba07fe0358c8e83cb00940eec2f313390766334865517522ed209fc12714bd03a61bb8a5e81b71ccc69840c981d203244d488ab027e03a406489a9124a1c1c19383291316036c4a441d3972626a20dfc6750bce170a09fc0e9027e298a0c1c5870bee2e442db82c902d700e41ba413f81920472097c3410c29049e399832715ca262a08ec32b1351046e3368be0822312942d786d881d30bfc074410b89fa029a074c0c912163b6c4938319121a3754010802512320d6419383291212241403f80e917dd042639c8ac481e71a6463b40e981c203ac42b40c985e60842058c14905bd029650c871481371b9c1464095808200fc2e3407d82620522035c07d00d622aa03ec05f13520bf402f89a9004a1b744d28bd10d7623544cc8993012a042c3488305129e026c4d0818f09ba2b4c54f8d79132e1fac3f687ef0fe213bc64083b914ea21743cc87bb0f4e215403e89a28137017c4d48dd50149025659d806b80be026c01089a905fa042c04d802100be0294035892d135237544d0818f0dba26945e880950d220c144a78ad306be265c3f584ef1902217445689a305ce049c14f896e813701ac02f80a5021604342438005004a26a44a4809b189a23fc4a880b1034201a4154815502b204dc18680f7006a255a04dc0250135025603580a500be042c348833d012a008436e8bd1135224b44d2829f05960c3c1888dd50e56268417e8ad303b2265a04ac33d00d6029402f810b021a001401289a91292025462680b185963ac447d88ff12a201fc0b58c070552212458c8aae80d701ac02f832905fa26a204dc10b00be043404ac359060d01ae02f80a51bda0094010894f00d602466ea89a0810f18b40de859280bf017c179836c80fb015c64e88030bde333440587af00fa168c6d485a680fb17bc1be83e507be012c21e8d03045101ae08584dd0d7a0a640668bb1031220c438f81dc80bf) (ReplayFast.packedGroup 6 0xa646578a9f14121fa42fc85870ba6045655a8de880a73b4402989a7064e3b9a029cdd500a6051c08a818f19420e9208ac2990be6015453f835f03921fb43f787bb0f4e04546508144809f024401180c9009e2704179817d03170c644cb417d82fa0bcc348818a838f0c644d0418b86320c6c7764183800226720bec2f3009e3754029815d0c8a0c640a3415d8632269a0a8c319133d013e76b804f0e25031e063899681e7081c4d3404f81e60bcc6ea805317a2121c383804f12b2265c4fe89df11c6281c5018a0b140a3b7414c81d10a76063c54f832914fe014410b404f809e269c10a8327091a262438a854f193634aa027cbd1058205444b2895b12aa253c4b089630a76063c22387690ab2360c027884d10b2213c4198ab514ee217458d872906be07ac36086c30d2a169425a81c70ea105461608bd10532015438a8631028e05440be818b031e28ec52388f113d6074454b87b70f721eec55a885d112238ac66b869f070219e45fd8ef882a3015414c835f1c3a1fb20a3c99f134214ec0c78ac081e70d641798bd1004a074c4ce409185fa0324011833f1382024407982f3003a044623c84e70dca0b2c0c1401d803a00844ce806b1da2269a079c0c900460cfc4e0833d01220bcc5e8801d0222043437382cb012e051c76883bb067a03cc1038ecd018e04cc4a280cb1bc5051e39784f50e1e1be433186510b5a16c45518a1282231b9c165811113423b441dd80f31b31044639784f50e1e1be464a847b022100760128359133a00043978adb0039024617e8090828b383c4c1409181221b941798145132e00840128a0109ce08cc39681e3018d051604882f30dca051c2738479008a0574119872d03c632441ad814506520c9c0a889291126251c27083ef00aa3b746e68b80828b11e4273894f134208044d3892d1c2a3b742238de3075e05140e7885083c711e402288f704221c540f18e088467139c23c815d0dca1be41658e150db2172c1de42158e5a081e194894682bb1cbc0ae41e39e0e1644786414786b2051c01081d39baa00020a3c99d00d63b5c4d34091867a04341ad835d05e602444cb8329012e24da048c10d0386024404b835917a23754000832910f2054449589290a763a641f78946812304340e1894f1346267c4b786e70596025c02a85f109b23a64188892d134e02ec17581f9044a1efc3cb8855024a051c5c3809083870c9c196892d012f1b9c14f809682a324ac4a088390e5e13d40ae40c7865224da04bc2cb06221c5418780bb1d5e36e41754057858a2a3a011c02314c6015c18f832b012d02be03f81590262085204bc32f03c5015e057805680c3018404b40578046298c10e802314c625ac19780570662252419589a9032202ce4208ea480af008c0648a6314aa015c526832f13162834270818f144a27d40868a431982140c29d82070662001412d8a5b129228dc52f838d00c2025c5da835708f6153c728406180fe01bc445806080af008c02b823c80e705ec0c28949151e03b40a4815908fa01ca02bc057015f008c17781d2812f0b2c6038eb11769018642480e11cf9015e0118a63023a008c531832f00ae01840578a3680c30cbc4c588ff00d60cc404b8a5f129206441ab83551082266c0cb8085029201a4030895680af008c02b896a815f262c16588ff0662025c4a4819106aa2a3c03ec19700f9025e165832f0662016e4c589490322301c02d40578046298c08e8023141a298c52a832f00ae28dc198894903223a9423e8e7d00e709942554057859633045218a6311fe03240578c2113520cc419789490322262c02b8a5b071a016c1ab8355133602140cb806900fa30340a8405b9d622ed45e1806f1cfa052202bc055012d008e17e802300ae25b402d80c70dca0b2c0398587016628e423c86d8816700940108cdc80e72f240128a3909ce02ca02dc0c9004601cc02b805b018f370c4e0405b978a009451c8a4f148a14ec1dd8a0f09c2063c0638a5d0b0e17e43718a4f06b2016c16581c304062c0c551829c8407127c36c41c394c203cc19e8ac0818f291429d8bc5141e0154270818f120227e451483b10bd63a0c116886f14c210f421f84490cda19ec34086050dce0b2c17989ab038631243c787b71ca6048c02782d9018d070e0c7833d1742141c29b829d10761ac43b387c1050a32da039c0231b8627040398a3909ea0bcc4d58359064e2634056c2fb0fa101ce035802514c20b8c5e2402385fa070c0398057019202b4011821c8403265c27089a083cb1b9c23c8045157a041c704827b06ea367453e40238dce0b2c0118479030702cc2c386d881671b9c23c804505960ef47118abd0166382413d86d90b160dd2011c3590776016c011820080b70b2c37385f90b0e2b442e987450d521a145818aa31531008e195802280a7080c1198a0480471f2c37d8c7d031e08cc02d818303ca0bcc29d8b1b1326265c4d288c3118201541d885eb07561d9c3d483d30796014c0fe81fb1c86008c3a842338406135c501418386820d0c63e818f0f96016c0f2853b04c60bcc4c98997134a01540c140ad838601cc02b80c9015a0872100c32b19c5060e29d83b10bd608ec116886f087e112470f40ad865602b206cc5830b8502b616586e709ce0eec266810d06b208cc2fc85870592174c2ec866d008e02b41988c7d031e)) (q (ReplayFast.packedGroup 6 0x2efc73d407b8192043419e833f13820b2c18880bb036d017e3808daa80bb33345338402805713dc304802a805b009c011801d06b200b427782f3018e04ca021c72d186500b601382f300bd009e6ea8022804b09ec25283911529008e00e8359004e13bc011890305e626ac0108025147211e44e188e50fa20a3403f84a905ce010c4364023804e008c179802d0656371c198826680870384604402d803a13bc0648359026601ac0128ed900421b7430788d7134226940c7852309ba371c1988d0f07723604496807f107e311c1f2805912a1008e00e802709de1b94064810d05e6008c23c8129008a04ac016832b0662343c4d38305134a268c49682bf1c4100b627786e508f2011430083b915f201ec164810714f5008e179832b0045009e00e80c906b20bcc5e8802700be13dc0218903149e29144d584d70a760c644e0832911ca1f44016828d025e0cf417286d308d62a9a016c35905e6010c4d588e5004e293c4b680c9003a017c522831913821f4403f853b031e240c27b83bf14ba0a3419e835706aa32bc0428a6108c6183c1f383df042200b423e886c80870d64064810d003a0bcc013805f008613dc5e886fb0656371c77483311a1e267c46b89a1134624b426b853b031e01fc02e833d06ae0d541728f0b1bbe021445d870b10ba0844369846b154e0efc4d285e50afa32bc4d384630c1e236c1ef405d80fe235c02e404389ee18241cb802b074e0efc5b38b4b16061d14354865b0d56357c767402b872e0f941ef80a1008600ac0148d9a804f009c00e84fb05e60d6408889ab138602b44724111804e007427d82f3065623641988d0f11ae24b4146807f06ae0d541088085032e11ec23085510ae502461658eaf06220c3c05d81b1049a0b5c11f407b87ca0f7c050807b0085009e17980230656009a039c72d190d017e1ac8bd10002083a027c60106d1009e51c8bc50049008e00e80c9021a26740358025134e1b745e889a505fa086200ec01d009e26a4455802300be00740278027019204341ac80731d260074027805280e711e42718d4b0e2a129413d84231c8e39142a488eb0ee203c202fc01d009e26a4010802306b228dc000805780d603a2027c2ef003a013c01183591aca009c00e8a0d019225ac02a804f149a063c011835914aa17c4749835901220c6c196833d1382252449d87130e5609a43a3404f8046009c257801d11fe0ddc52f806b146e3a3c271827d009e162c0d6404f803a009c257802306ee297c0358e8f146e138c12984a4804f008c013801d11060f1c013801d00460d646b2801d0046009c02788851351013e00e8023004e0ddc52f805f146e328438a898b1c8a09e40f78057080d009e00e804f004e26a401187070aca0d6413f4053864e26a2027c01d004e26a4455801d0046009c4d4804f146e1c5438983271316076432a86690ac62ed45ea813b07d9013e00e802300d604fa013c2ef003a28340648a4309b2008c3838027149a14ec029804f0aca26a2027c01d004e008c1ac804f13820c6c749404f803a25ac0138a4d004603240c78a43141a1364660804f0a76014c086850314aa17c402a870700e61dcc048c28f039a29fa039c2c5004600740648a43141a136429d805314be23fc086833d06860d0449d80bb00e61bac43580e315c63152039c01d12d603240c7853b141a015426c88fd13ea296c0db83b110de1b440e7822d0cf6214422483e9135e2522029c0c9031e00744b58a0d1bc60fbc2ac80c11352216468a87c1137d009e011837700a62704381833f003a33040278a55141a25ac2f880c900aa0eec5218a5f0c320a64013831914b626a4048831b063a0d7c4c5894902f601cc076815904ca2252048c7e90fda2ad43dd87251c7e0892029c023003a330452a8a0d12d617c40648a4309b2289447e89f500a62cd438987330e2a297c31882991ba21edc3dc87bb1066217444885ab1a4e335c34f86a7070e0e041e1867908961d4425b405380460074660804f14aa28344b585f10776290c16283770e2a2bc452f86190c620a640298a5b11fe026c16485d301c61b4c68a84ab117210e2029c9b30cea05c2027c01d004628dc03580e90009007617e804f00a60074048895f05e604443224091804a0bcc010894e803b014c02780910046032400e84e705e6375408881e513820ebc0c586e51de6057413781c6803b014c01182f30039031e03580c70049014e027802306b2014c08a82f3129e008400084e7028a013c0118053022a0d64179894f0042000427386e5065224a40f188aa822b1cbc27682f3129e0084012811512bd05164e383bd1c29014e0298ed7004504ce4ce80210305031e01086dd1dc9014e064804f0122008c0a280c713820bcc0ae80530316139c58f80c11bc6071a063c6e505e6014c273823303c6031c0998215134d04ce648829906be1fc442a809909c209bc2ac83af03fd026609989a080a73b74029809900aa01ac14c8a3111d2278c5178a9f031e13842238b8b0fde29fc560843b070216843d3853f0a722cfc5cf41459baa008a08ac479116d026604c89a680a728040358a0a809f024401180c9009e014c4ac896109b237544b1818f0dce3b444b089630a7625641dd89691d9a15642fc85870ba60454426405387760bcc6ea80531406281429d86e7028a3b445054145831e) (ReplayFast.packedGroup 6 0x1b8c29d86df11861a4436986f50dee174c63d866d0c4639dc38789dc810f230c40687291df219b420a85d30bbe0f3a041c6df118620ec25284ad0da611ac23e80eb096a210c07d82051bd621aa03ece23095a274426684f70a7615644e4407b81c20196169806480e719a4599406b88d62bb2030cc790b49017e38686c104e1016e0d5822503fa1d42029c40b00a5015e237849680a7005419d404f8bde0734110404d88ba0ac4154404782be0a0a022cba71315010e3158db8806705bc0ab403184a20a940ed4027884a00ca00eccb1000b37e42dc400380320d64064810d003a009c00180051aca0e5c279805b14ca11f423d8e450b7a18340f78306800b009c00c835900623a4c00c8053003200144a48031004e000c00e8359078e03b4389848d0e2a1d1c32e847b15c63944272854e8063000c00c80051292007427980311352010c4c5804f1155010e00c80530063007400c8027000613cc002894914aa0b0c1bb80ed135e0bbc547871514be2eec58986d108fa25ac0e0863106fa0e441cc80b1109217bc2d5866b131606bc42f862311220a4c52d83d51ab900160028019004e0d641bf402d89ae2ab2002c019004e03a400c8ded00320dc400c8a55000a0b0c00e8027000613cc064818511fe0d7c3f787a7065a262c177871512d618c432a86690bde2ed434f847b0cea09f452d809b106d00160018019009a087a001c01d003228dc0358a5f0006181c0138657005a252406d800500421b7466089a914b601141dc80df16f900b600e8019146e01ac52f80030c0e009c32b80c900ae293400284dd0d7a008436e8cc1008626a452d8535008a0ee42654003803228dc0358a5f004e0d640168003135100b60238019146e01ac52f8027003a03240868359058600b44a48377000a1b746608a5b0bfe36041dc82c9187200c2016c047003228dc0358a5f003a03240c280cd00ae293400284dd0a4a1af40168bb7092d015e00c8a3700ae009a016c6dd198200b452d4047899a006451b806b14be009c00e80c9021a0d6403089a90586011c1bb800509fe1af436e8a5b0bfe0ee4164807300be2522039c377149a063c161832d1762010c4c588310a6a197c53b84cb06be21240588149050a2a2a030c019146e01ac52f802706b2000e01081270005017e61c8b7d00630b7c0188848808f009c2668019146e01ac52f80c9021a0cf419f89c106ee24ec526800509fe1cac35e871f008609a44a44043819a0622013c01914c604740218019004e298c198894901da032408683590586011c4c58a8f02920c7c03289c080b713cc3698a64809f23fc030807f06aa2da40cb80ae809b0b0c00e84f300320cf419f89c1182623fc13e86d108fa038c0cd4047803209b2022c08b03de3bfc4244043803228dc5318027000a087400c8cc1065626a41978331032202cc4a440278032298c013811c805b0ee46c085ff05920f7c1f38849072a0eb2013c01914c60064198832f043a25244c582c311fe009c0c8835500fa0b7a013c2c300b5008e21e8d0880330bf40168019003a008c02186e509ee009c027804705e6253c095801d0192043402288aa808f00b400c801d02560324013801d00460064021802d08f21b9427b810d008e0bcc041804513821c0c0ae8299153e1fa455a83191ddd011623c804505961b640268afb0e2a0844312807f0cd50136165804d0b26004c00581bd01e22b8c0b9404d859610243168173062a02d4026405d88f206d436c4047867a0cfc4e082cb0db2021c187401985e6006432280c900460074016807b129e233c08683270652253449484f7012e01fc38a82e50122084200cc02d003a01ec300802305e600642ca83971606198c3328ecb08f6075c193898480330074011802d0dce01cc17984f70032032402e818f008e01ec2e0801d07820a6454f87e90fe220cc55a8855086202644f78a3d09ae14ec72e8b1b0ff60ed437f805e8133011c00e805d01920a6454f87e9156a10c43f888550fde1e9c419818f00f617041e085ef199a026426b853b1cba2c6c69687fb00be0ed204cc5ef00ba0074011802d008e032414c8a9f0fda1eec3f5885d14da01ec17984f7021a05444cf8879138207445f880970e2a07e471b80918da60e3a02ec02d003a01ec3008b9b004e008c17984f70192043447989a101320c644e080970e2a21dc1728d5d17c21b4c1084047803a01ec300802d0192043419e833f1382011c1cb8b4b01222c0a023c0c9003a009c01682f300461b9c039807b021a0cf419f89c1012e0264165831101760bac02381f910d6324427b80f310f201744d18329128501765e8833d021a070c02e892b1072129c36c827b016a0dea02ec5ef09ae14ec131829906820d0c19489991326017469f8225044201440e28ca50ea21d3c06184751bb9017629d87bf0f762154448805c80f7009c00e8023005a1b9c03980c905e613dc08683bf005601ec04e88cf129e25944b3896908ce253419489290c8a01fc38a821116ea195450f409d9dc6121c041809d0033269c0ae832713822624194894700fe006438a847b1a5502765e8801d0782032414c8a9f0fd21fac3f687ef10662ad442e87bb0f4e10c405084d7168a2c6c6b6827514a21bfc69f809c814310c44f38a3f133e28f462f81d11a7e333404e40839496020c52489a1148e)))) (q (q (q (ReplayFast.packedGroup 6 0x17e459886300bd049e3b18bae823b1cc438940af93fe02bc11a814d04b101de01080768237296c00188f4822f1bf428c870c822b14945d2402d905600b2056c7310159044e5fb83a3169a0032088c0e702b1042e50a8d4082130cd44ee407d803a154c053804f8c7a17bc148890f004223744e2807d1926216c432885f156a1f7c3e088911c760c8402781cb02121b1415d874d0f5e18f42f783f1199e306a084c63d0bde01f464989db10ca1f0402781f90392243c1488c4f13921f7c42f88910486239416d80c101a61c4c4e786f507e21a7c589811b13ad01f62a9863d0bde0a4448781c904861b244ed88e502121edc3ea884d10b6089c16d85ab03ba030408b837d00f90426419857d13ae15ec31e85ef0522243c0e481090fb61d843d38c4f009e27240fc8c6d17c104262be85810d8e1b2448781c9004223744e282db0182033c0698713139e388c37a89d1095a135c29d837d15d203d625a84b301fe10da048c07f012201fc0ac815300da04dc42140f38bda039600e89da81c703fc78740dd8a222e72019c13b02ae00cc03688d281b70e641c88a9281b301944b940d18cee07f42e4409d9baa03442fc86090139034600e869101b20bf44a980db0dce02742c3808d01a20eec0e08f0081b71cbc08a40d981b21b4c76540d9872e08ac02e84ac81a32724053890f00aa274c00e85f30dce02742c3808d13a20eec00085d90f82316204ec9d3139200744eb83bd1d0607944e8408d89ce11e4372808d13aa161c57981e4811b029c48789c900aa274c27084e708f200742ca8e15075e2d5440688050fbe217406385f303a238da03dc6670ca63102017c1c90441007603d801c803f3a0c4e4401d818e0bf44a98713013a00bc3e8801d0dee007a00ec2ff121e01fc00e89d911be0474302860f13aa272461089cf094e11ec23e8951108601a444580d880cb1954046404d8b0e080c568401f803e031a018c0d11649007e06d807b0e26270c04e87d100fe272408e801d13b2237c02684fd09ea243c4e78c2113aa196c00f81ed108604c409b856b00621ada026c07b0e26270c04e87d1023a00744ec810b00fe0194421806d1d3a0364026815902ae04d40d340db823a13dc27d81dc816300842be85e51506327a00ec01d018d00b6428802c803b01ec4ec801d1392036c05881dc81b700744e489d90dce25c2058c6e7190d00be03d80b0803b00bc17980e305fe0bcc01789cf121e00744ea8991184209da017c2f3132200bc03d871313861f4404e80e11c01027603d871311c900764ec801d139e13d43738108803b0bf41798991090e276430283c1005e01ec46f82ff01ee03d400980b5013a27a42c381f10cb600c400e409d93b201ec30288df0e2623944e1865b013a37f42328950805f276401a8037022200bc4ea80dd05e623944c8402f818e2764014803701e6274c08989c9022200bc01a88df11ca270c3e880e501d6243c4e78c2112a6036c15582a10c9e003409d81da823b01ec08ac6e70df1044e27d860f1b4d03ce07989dd022301ec38940f38e0e03a44e780ef01d61f444c840e985e6121c2a980e383ba264206ec60517f9032605a831080f7032473589d900f639b206dc243054e2b9a03dc0a70e5a35fc179899103ba1f4404c807f00f6210c0368e9d01b21bd444540d991be310443e864f09e20962064c2f313b2264439688e4818f0bcc4c840c385360a2c56440b38cde0362057c9ff046a0d3204cc07f00f603ac421409792e634a465140838e5e0772040c72502ce1c8a015c4f700560e9c5b3405d85ba2644041805d006a084c0f981f51c96020404c807f1385020e02e89d913b63b4404b405d8106272402e80af0c12276a057c05d015e06cc2c5808313922cbc04b86510cc61c4c62089db0dde2a8a057c0af12e60b744c880351086038478140af8106272402e82dd006a079c0f0884301720374765830680bb084c16e803503e607d472581b3036a06bc16e8991006a03040e0809901ce01fc18389ad1386375437382b90e26274c02e82db0de627443ea87030a762ad46c78cdb0cda2c3a04cc0af13b5020e4ed8083012e0bf404182dd006a0262041c2dd006a07044ea82fd03e607d472580830de602bc4c8807f01631c4c4e1408392a617b44c883c10042030446e89c5015e039c03f890f135a0ae416d87d50fb62ad43b08a79189e335c4e18703010618c431d86950e2e1c8c7638b8e8107327c2d589d706fa020c16440af85fe03c2056c72f014d028674189d0813b02d405b8e96813326445fb8ca10e2a25cc0f8866306420ccc0d881b3188226b45378930812f0b744c880350fa2239407081e11085022e3648270810f0ff4204866a81070eec2738e08809f0a44027400189ae14ec2a986df095e216441d880d13920eec6b084471d0615644eb818702fe06343718931012e12d4089808701160bf44a982f30be626441e7800106fa020a04bc6e31186219440688dd138a1b0c363850b0e4619b45cf84150836025c1e785a300aa27541b38bda812f177c2f68d490ba5021e29d885909ae27242ac818712623a0c4eb86e3031a05fc6b08447095e0eec2a986df1186203446e89c501f6044c04b833d1df2021c20a8587079e17b44ea409785fa0bcc4358953132217cc00083cf06fa12ac048c0eb01c2210a045ce8313ae) (ReplayFast.packedGroup 6 0xa0c23c847b0e2a0d7c4e886310092275413284d501e607542d581591d0e218a1afc6bf17ee31021a7c0ed069e0d76256835b8e261bd44ed434f81da0f0468a80390e2a108c2da83a8869b0b14389809113b50d1623c8278831f063c1a241c183822daa1a2c47909ca0d121a3c32518350b361668a7c858b023438942c38c720b12080c67117f604041e282c302410d160d381ad153609d60bb8274858b38ec2f7885d022e09c42d58d271b821b2400741fb83f62c1208bc6390be629b442e8a871c76349c7158cd7022e0b120e9c19703a50a0e4c582f9050507d602681f486870c044b543419c4e290a19fc1e50a290cee0a3862e866325ac197c00305ea276a196c10914bd0cae23e820e865314d412240ef81de044a064c0b70191019e156806704b908c626e852301a62ddc3628231175d049e26e852301a6074431c805f024e2dda18fc197028a05c2080c4b3097211cc0808b9e842314d421e8210840b080c18741a5840a1aca0ccc199034a021218ec003139d0c6e17c8a368633029c37c430d809a029c1dd4307989e30f4602401597ee1afc00a419d831e11e40ce42fb809a2d9a178c09901221be2171c991003a0b8c318866505e2273c04e84cd0de2026427c84e709ee1bdc48789d113920eec22382fb04ed0c163a7829c85f734a42f9809700aa1efc3dd87a9112226ec35081450cda059a178c991090e0bbe041871285cf11b4268849685c70b8c041871085c7027437a870e82eb041c26580bf02ea09d200cc01905f22642170c2ff121d016e00189da805700ac02d42dd805629c216cc02b1c0d0b5e0158372859300ac5a742c5805639e2161c02b0ea10afe015877c832700ac0c942b58056339a158c02b16390aae0158754855300ac40542a780562062152c02b0eb50a86015877480f300ac03c429f8056204a14ec02b0ead0a660158b3c852f265451b429385da26a2041c73101050a3e046871682870bdc49240f1828603c2000c0010e25068e0d183e0851b143c36c42898a261b62141c00312e507fe23c8da0833b069c0ff405f8c72017a088c19d022103462f480d0837f1b740df40018e6a000213fc5530e8109f62a9850484f3154c28142758aa61532129c5530a9d091e2bb8246848b15d412342118ae2091a0d2c1a5048d06660cc824683cb152412341df89d6091a0eec465048d075e2b782468347118412341a18ace091a0bcc1a1048d042639f824681871ccc12340b58e7a091a053c4ed048d026627a82468127068c12340918e5e091a046c737048d01f6279824680031ccc000404d89f6091a015ca2500060be44e5400180060002005c8910d3900064ed82770016276c00e800113aa1a443a281dd014e082c084802b12e61b9c03e8197028a02341dd81d702de194c170804d0b6d01f64e4801d048e04c474189d109ce0792000c00b13ba1bec4ed801d0d221d141238021014e23740ee890f0c72091402781d10bde25cc19287d1138600045a1867510b6217c55a88911835000600e85ef0c721bec12389c511ba272c0e589c9011a13846d8844700aa274428c85270a7600040488d970ece1f040bd8671189e048c08080c280cb02844e44033809e09da005c9db048e077400587130dea02744ea807d04ed002e12389db003a07744e288dd014e25cc00580331382011c2838ca108f61c4c38a89d50dea18c4252821106fa1b9c12987030af6066c33a85e103be168c1858347068a216c42f88910d35011e06c87148067026438a803300c9002e4b981dd13b6029c16a892f0e2a1994334806508f61c4c37a827b15c6129410e80f100160ea472080b5062205e42a786e7038e024c36c4013808e3982005c013001603c2137c66d183509b626c89ba84d3162c10a42678316066c551817284c713940d64247848e293212dc19b0136094e16686d884a3080c188402f852200ba123c003144505ce009823700fe05ca119c23313b108fe04d82ea847b11e40c786d88477189c0974233823a297a057c9d905f2297a003c007015d00ce003803281b7001c06d416b800e05aa108c007042108b600387aa8457001c6ce4225800e373a110c0071a0d087e0038886843b001c4694219800e278210bc00706e90856003837a8427001c202420f800e0de2103c0071399028e00380a2840b001c4cd4203800e0d3a042c007010908060a281970b7500f601e8b4082c314fc0b0855c83ff1394260411b81963762046c08d02350136026811a83eb30bc08d40938b82024a0dbc5c1036d07ce656811a83e30b5c08d41ef8592046a0f5c3610235079e2e08ee283c70e3408d41db9652046a0eccc1f0235075e63d811a83a72c0c08d41cf90d6046a0e5cb9b0235071e6c0811a838b331c08d41c398c6046a0dacd5f023506ce6ae811a836330d408d41af96a6046a0d6caf90235069e1dc811a8337163c08d41978bf2046a0c7c6e90235062e371811a8313180c08d41858c02046a0c1c5fb023505f62eb811a82e3175408d416f8bb2046a0b3c5d30235057e2e7811a82bb170434641518ba2046a0a4c5cd0235051e2c6811a828b161c08d413f8b820efa099c5c10c2504c62e083bc80af170430b40118a3a015a007c0cf1b79001e0088007001e04c417c88fe8263000c42140dd816a0372044c089079904be1a582cb061d04a6226829b0d4d)) (q (ReplayFast.packedGroup 6 0x13460581b085bf16fc19f807a837b0ec456f8ca9037d06ee179899105de0bcc4c88713037608ec02341bb81d6038402e8843046606f40dd82df1dbd08ee04186f515c505560aa823a82af055c11d417982f208ea0cac195047501a6034823a80db01b411d40eb81d608ea0cfc19f04750386070823a80df01bc11d413b827608ea0a7c14f047504d609a823a829b053411d4137826e08ea07acd4d01e90b0e09382c2811f1b7404741a98dba06a2144c2cf0511035626780d4818f1374063426785a2099a04bc003012d0d36370834c840b058c10242118bde0842088c6dd02210b060b182c0822b137408a417385a205ca018c4df006106461798190850f1624143439186b62eaa18fc18b063d0e3e0018e68871b0be418e4387941a0d6c505438391fa0d6c47c433b84720cea01fc47f11dd00ee01d803f044507a62538dcb03d105660ac823a870303bc492407f82120d2c19a8242800f0c9419a800703c62702003ca5503a2082c1928335066e08c44e08087047618c4003807f11962ed21bfc2ed0225054e0a9823a86f72f8c08941c5838a31021bcc34f05ab0b54171411b924a137408d437782260dd619a8a6281df000c077436d8006276c176836c86e7000c665437182260cdc1b7c23b11962f8a146c9d90be62722143c28706050a26083847905120a3405f84a306710db619a811286d30c9408943679dba0d6c50685f114a903ce1cd80f28187030c38943638666044a1b0c2f704190c8e191811284ab27244ee825513b103b6076823a83eb02440fa432780060bfc0774009864e0ccc004823a84ab0a443208bdc8127024c11dc3611291081611b82d1040a08ec12a426388f2098a186c705114507ce1ad804d01320c340f9436180060be4498412589c21e4c092435f8df62aaa161c1d105850d7648885391d720b22085c16302150d6e34880de869f0bcc00c434d8bd637da016c02d17650d163048b5a868722540f484aa86032e8c6c98e4285bf11ec05241e986020b7c0f4832a81731b4c05c8c01041d0b0616085b88507108c25242439b220a0a03fc07f050500261218008806700cc14141a5834a0a0a18ccb7505050c0e5e7828280cf019c141426784ce0a0a0b9c1730505001e003828283c7078c141407b80f60a0a04bc243012d0296052828286032c04141407380e60a0a16cce970505010e1218042813f027c14142cd84862392163c8a505050b0650a8282857f304c1414225844a0a0a10cc21905050abe4be8282855b301c14142a396460a0a034c0690505093e127828284930924141424b84960a0a14ac2a3050508e611c8282850f194c141424d849a0a0a036c06d050508de11b828284830904141425984b20a0a037c06f05050976333828284af19a4141425584ae0a0a122c25d050508fe332828283d307a414141ed83da0a0a11dc2ad0505037e17c80de846b08d414140d58a4a14ec06a423384aa0a0a085c10b050501e603c87ce844307e40be4211852237ca0f2c1e504890836001890f05f224920fdcca1050507861be8b46839b196c141408f8bd219d4223844d088620cc5408ab5002a06a41e887290e4607f436086c30dfe0b642e182a9011e2db20d4c5e90cea111c22684430a7614fc15f858318a636b4068419b8006275206fc003003901fe157806f16be01fc72580df191101fe1578b5f00de01fc0b5845482c70784141414189a6107209cc00305f22772073c1cd0be20a4422380e681ab386c06a408f8a7a058a044c08f0111044e00c89a8822316140fd41018dca0c62079c3c90505031e0c380cd022a364c08f4087855e0a0a024c6fb112222f434e82110e4500ce36b847f09020c3c60982210472229400640158a72380a004c04900120a0c043803313b6283407980c7022204041cb86bf17ee00545da8b6908f6096a088cbbd08f2096c5b441018506000419089c102020ffc1c8834b02220c3c1888db9017608fa088c2d116d22252080c715047619aa079c03301df0bdc4ed40c781e6000452f871505ea25ac148868914aa232c7224033810e0a0c08e8032804b13dc01240338e260b5417189d5003a02b40198090810f021c17c80c6810f0a4c4ed40498636273a004c009146e31d4004c0490012047404383031351021e0248009069a0a0c04387150d7e26a472280ed01de11ec1638dc9151d021e31480870582111c4d48343124a295414881cd01cf18f44fd8c4e810f0c044d4407189560d14256400980920d34073871505ee0f043898731010e0024089807117ee005454c8139045a2b8c23d8279002f1bb4166401582262fdc5a684ab002a005c10740878846109c45c84ad02220d12004c3c10e261cd404387310cd6002425584ad08f20bdc13c40098c4e0f0413283a902b2055c0048195025e0502073c049023a0384075884900920d3414180e706421c5438989c105a2295472283631d61039e07380f386422702073c1d50b2a06a407380c10042000438a82d1046618c422385ed069e1f543ee87db10661e5c53c87a7041a03cc25f86a70d3a0e041c3819b047a0a5414388fd124a290c2708100869f075416d86c90b4a217c44886a705220cc2024c34d05060d3c4c8804913b6039c1ad89d5006600721adc71313b61bd404e4049869e26441a6835d00920d6c25340f383aa16aa024c37d0782) (ReplayFast.packedGroup 6 0x1c5406c847b047623bc13d82150192071c720835704a5012e002831d139202b40e5402b807e062c002831d0056243c27c80ad0df100ae00e844707820bcc4c8837913aa07442f789c511ba00ac024804b03760a1462787bb11222efc353404b800a0c7438986f500da01bc1328da3168e0294195404989c201540e885ef0196061c6fd8b8306021e443cc852910ba214466b8ec70ab100fe1bc89d5000a0c7400e8189030a254c4e482ff121e00ac38a80d904ae11ec6d186f50e2500ae07380910e25009e13b801d0bc22efc64f885f112221943ef885b156a2a04002831d03a200844e288dd0e2a009c38980d90dea02445718675165603040d482db0d8a1c8a013c3f10039004613a84c6800b0bcc4c8809f13ba0cdc1798991000a009c4e4809f01d20044367804b13aa0bec166804d0c12162c015813f007e08541cd806d07ca0f7c01481d702b100fe1798991013e27740748011059a1b544c88325135a04dc151831106ae02140bc803180d20552015c0271392027c4ee80e900221b3c37d8005003a19d402686d30af60bf44a985e905e62644010802b020e0ce42638535075e3394391402b85e6264404f82cd004e272402589d50022162c10a839b01d20bcc4c8809f0c12162436982c703da310416f813b1385009e17084df05fa254c02a82f31322034c04f89dd002215ec0028021003a271446e8e49004e148c092818d088e148c2f4842b0cea1bec567863f0c6a3b1c6298df503fa2ac4446402785e6355c26f82fd12a601544c880d3000a0f0409880110da61b3c2bd8021003a271446e86750df6009c4e880a7098e130407d85350242378439140278cea020426f80550bd20ec40de834d137a050405c83850055004602589d505e60b8c01389c90096275401f82ff121e137c17e895300aa0bcc4c880d30062277400e80050bd200844e288dd00f629d419b8325002200f4384870b0a5a01244e883b115be19d40a08385137a020407f8299017206fc015cbc70055012626f805501a617a401080a70cea020402480b91c3a2aa40bd832880f700fc17f890f05fa254c01389c900aa137c179899101a61e4409080fb16ca22ec402883510d227740028131003a17a401089c511ba01ec4e883b104da03f405980d10112060203dc0a7098619d41af403f8dce277400280270262272400e82fd12a617a402589d505e6264429184db088e0cd405082ff121e034c02a8325135a00fc03d803d0f2220144278121079e156c07d837d0a6a16dc37b84c2807b29d471e81c119e100c61ad89b113ba009c4e4801d05fa254c00285e90096275417989910042271446e82ff121e19d437d80d300aa137c19b89c31aae020405c80bd024203ec079833d18be35ec46188bb0e161f0453a82e7006231140d5803c81e71b9c00282fd036d02f626f86fb0f1e1e443ca8ab514ea1d843d38c4f0382306a040c0bd0f1e2ad404040bd89be01546b48b6481730a2c14d82c90326317c6f08b64804f0bcc4c88027059a027e025837913a9009e02589d505e6264416a802705e6270c4c8402780962754304800506b6027c16986e7150a01ec01382390db218bc05e83170502057204fc2f31322027c02589d50342182442181630b7208fc724409f809627540d08609013e03cc09d821d062a08dc421409f8096275430482d3026e0b6401386e71509009e03d881518810016080804b13aa065c179899103160b5472489c3059a27740a28487003a0b2c0b789c909b6111c002807b0582027c0e9837d004e05ac09b815502ae05ec0608acb05663af2002c2cb07fa04ec4778005062a093412782370172055a0b7c145032e062c0b780f302760c5411b8843034307b41a240f380f60b04079884282df0514542813700f60b640e24101809627540cb82f31322062c16a8e4913860b340a28487020207cc0b7803f00f60b040e981a10386071c0b541a18582027c0b58027026e0ce40d0815482df012c4ea848705e6264416a89c302023924166835b059605bc1728355063e21dc34581c3044a04dc16c416f80962754179899103160b544e182cb028a121c0414101828a065c0c582fb02020eec165816f05ca020e36c821b0621012e17082f31322012c00e863913ba121c0418aa080970bcc4c8848700960bbc4ee404b85fa254c00e82f313221c1c06981d10bde271446e81b107160e2402589d109a6038c71d82db064a1b1436482bb118e0b3413887c510b6218c42f87631122004416e867317ad038e2698c2101a607442f780210faa1f743ed88330ec629e40088c9f04e20ad407182d6809706c41be82f305fa1b9c4c889531842272400e8127009a034c0e885ef035a327c1388185034e15ec36483e502de0b6c025889c835b12bc0d8838b05e60bf44a9801d132207440938c211392034c01089c511ba216c432885f15022ad43ef88911c760b6c19286c505761d6440083b3035a17bc4db86d304de07aa0d8c2f305fa254c00e85ef132207440938707184227240698021138a237465c8e2b09a6216c432886310be274454087df0ec6224471d82db064a2cb436286c90d960aec16689c3093614b40d686d3090211fc0b9820f0036231c3ac82dd0f8a2004339822f07661884059866d03d506b655a86e7009a17bc0d886f31816306c0d381ad0cda0ba40be41b18dce))) (q (q (ReplayFast.packedGroup 6 0x306c364867500da071c00d80f680530cc40178047006e000c048809300fa064459a8113007e14b428e830911fa27d449286fb0e0e012c03f8a5f029617bc65c838b091601b42be802880db012c2f785a510be224442d8021156a226c15d82bd05ba19c460d4029809600bc0238037004a000c048809300fa0644089892506622cd401f80c100fe297c2f78cb907160df4383814b069600746108a0d0a5a147416588fd13ea1b2416b82db0156038c07b8a4300da00d401481df034e08cc0d1823500b9007600e8218808f270401f804706d101f60ac815300da04dc09d8173109100fe0018091006e083406c802f0006024401f80d30042024c02589f50662298c03e820b03a23084061808d0e2e270404f80970c6201cc15c80b505b6290c3ea87dd0fb611b426988330ec629e406b830d1a3e327c04e40b583be079201bc037008e02c619b8112806f000c048802f006e0be403eca63011a0a8c1a5812f03320dac125828e806f00dc023c2f306e500fe08982f30191009604c80b1007e044c049802f008e01f407283251382037c075834b055a013401580b306560092058c2ed01ce044a023c37f005e039c0498047014a0be452f808706d60d2c018c20703ba00c412340a5816a0cb2023c0e7004202f41b380e50df60d6402586910c720c944e080471686010633a885b10be02c455a88910082306a023c02f06960ab404980bd04160be430c804700ca02940a94047805e0d2c15680b3046e073c0d981ef06261a2c1dd84bd029e011c14a825881cf0cdc072c2f9019100fe0178093007d037e0268159095a054c0368137042d02ce07080b2817708d40f8835501760c4a008c0110981037626e85230df605a46788791109e22ec0098208817b000c0568090812b021411a8312802b012c2be86751cbe09cc42d885f15022ad444889b7021e0254717801516560ecc221844d0179032e571827b01e100be001809105f20db40018091005e032c06cc139016a1c4a065c003012200bc064c2c514c500be001809105da000c04882f9022600bc243800914c500be001809105da0324065802f0153000c068402f81520434025811303aa000c048863d13ea23f451b829709ba0364198829119720e2c1c4802f05b638ec01c82b70d920aec1a5831104e204b442d885f0a1a224466682dc805f075431e87dd0fb61d8c3b08a790f4e33540178d2704220ad41358ec081b3012c05483f10661032e00180cb01a30be404840cb809602a42f7833081930c9c10640bd8ffa200415482a50dfe14fc66d40a9800603941768113066a037c00180e50c5202a205cc38d146d02de0a68312816703ac42440ad85f20cc2030ca8710ba0182054ca6306b62982053ca4306b62902052c13b176900c6034803101ba0562051c09306d5028617c8a62813f0be44b58c211419027669380f48133000c04840978096079c1b385ef14c207d452f4091800a276a044c06902b1007609a801c8097012c0cd4081827600c40aa820300f7093c189404b85f2295201fc0ed00960d0c03e803e80cf0864042819f06d50196037815880bb094409a808480b307b412e8066809f016422b80a8809703b40f4403f84ca056201cc9c10642044a006c399001a0f8c0148b4c806f0c8c4e0402b827607da013c0bb17aa05dc129401f823a009a00ec15504920c4a002c02b003e001418e84ad004e0bcc4c8802b003a007c002831d094a39244e182cd04ce03ac195402b8056007c002831d007200dc1cf8ae3188100e601c82f31322009c72489c3059a012c01f4039804e0bcc4c8801f000a0c746e580b710860b444e1402b800a0c7401583a3072e00740cb81470316001418e80390c46059c0b883bb047a388c05b81b9108500e600e8197003e001418e81c300ba129c711832b077607ba015c3ff003a0bcc4c8801f004e001418e8e4913860b34133823900720e6401540398752368c13280eb00721b5c0ac823301460c3a00ec2f31322009c002831d1c92270c166801d01c203ac0268842803b009c1798991059a270c00e89d5003e001418e804f15c6019454c84ac80cb0a1c0b9832b11c1013e36884a6809b0b44025401d85fa007401389dd0c7217841798991004223744a98c9f10b6217c55a88910df619d41a3404b846e05cc09d8314807f007c002831d0057210c19580e1094d007e13b834f000a0c7427c890f09ee272402a801d004e277401f89d50c7200ac00f8099088e139c1dd88dd03a2045c3dc888f04461a740fc866d0dee05f201fc2fd12a60134025803f10850136002831d09ce13dc1dd801f032e07ba025c01f000a0c7427c890f09ee272404c8027003a0d6c1d1820105e607b44c8825513ee025a01fc01f0316001418e814508fa0b3c36c402b800a0c7427b835b051a09da00fc005063a026427389d1003a13dc00f4027800a0c7400e802b007e009c27b84e700c9009e01582f313220014013831c807f001418e82f3132200ac04c8027813a009c4ea402b800a0c740c5803f05e200ac13b404788f20a0c0ff402b809a0de44ea82f313220074015804b009e001418e89c909ee17bc02387db14f21c5431880d903c238aa023c2f3132226b415c8005063a13dc1bc89d503a20b6c0608ae3008d01361bc89d505e6264400e802b0096013c0c58005063a272427b81cb04ce) (ReplayFast.packedGroup 6 0x16dc00040218b72000200fc5bd0001006e2c58000803316240004015839a0002007c3970001003623d88ee801700040a28303040a0cec195815f0db1001e2ca8001813200044fa811d000227d41798019004627e2000c099000e0c6c04c82f9017a026417681130016006c02588fd004e298c3148327124a0124506800f017a082c0178099004e298c1768113000204cc00d86290016012c0c38015148604fc26b853b004a0d2c0fb82ad057e0c645da8715027a084c318800d003e327a00ac3c10036012c05e85e501320bb408981d1004212bc5df8014804f0264176811300470cdc005400f81320be404c814311fa012c017809905da044c05e800b0036043419b8a630c520124506800f1486135c29d87150e26008c039402581320bb408987b10015008e086801b001602641768113001e061c01387b101321c54318847b04b610241fe801b0136012c1768113017a074416588ef03ee334c2bd821f02a20524138800d003f008c431400f81320bb4005801b08f2098c0c784e5020e032a005c09900160be44fa400b805e006c0258361001600b401d82ed003e044c15c802105f223f419885ef166a00945df8e5f1cf6216c432828b05362a0455a87df022233ac0078e3b06090096017800b05f200b41768331166a00ec02585ef11fa044c010801f05721c0c1b0801b021a001c01f863100e6141c23d825b0166129c5a6837d1c56216c432885f156a1f7c3e0889119d633a40078e3b004a04a43a6829d0b0201dc2578c831b1e09e4185866d02da0f741108776807f1c54005403b823a18a200fc35913821c4c00f8715009a01cc059808102760d9403d81568017028400580070171002e02580ad0016179436e86fb06b20bb4089803b0c722d0c192804080770bb40898325009d00a61a58046801700fc00580ad00361bec025836106b20bb4089802103a20c9402786390bde017c014870d00c2215406280cf115e1ee444788bb10be00ec60d8d270cf21d347618025044604640b0404f938200bc1768359009e02bc1b88390809f00bc1a582f9008f00dc52f807d010e02cc11b8313029e0962005c01b06c200fc176800b09c2135c17c801b141a0dc40c78a42807f001c18d400b808e006c29380ad06c2012c176811303a200fc00588c311761f7c3e0803b0585002e025803f0c7202b4176811303a20084023801b009e19c466b8e7710be1554005404f85da044c0568361003600fc19286910042149c28c86fb06b20aac3f2804f00a22f2c75c834900ea05fc03182f91419018e02581d10036045c51340518036149c28c829f0ffe012c056836103a214ec1db82f9003623f45068ec7060d013e4e0834b005e0bb4089802100361bec086835905f20dc413f818f148602ec29d8f0b1d720d240ad8066807f012c056802f05da044c0e88361008e006c293851901361bec1ac83830e160c944e082cb0696013c2bf85a510b6219455a87670f8200fc1c38055044e088c13081f905d603ec75b812302fe01e201fc2ed0226008401f8e770cda0be4017834b055a0bb452f8371036a0e445da80b3006e0192027c3830096074401082ab054e0a7c3c587ff009e32d446188bb0fbe217469385a5086a305a027c01b009614ec29f85550aae00fc1db838700aa0f3440687df0ece38ec6ac4047815a00bc02585ef05da044c17c8a5f008e078c5f14047800e012c2f780b906ce00bc52f837107222ed406d806f08a900fe00380b9003614d429d819d014d00de0ca819f0432080c0428235016e0962016c707000e28dc1c78712804b1ebc1508051053608a2003c00301220be40034013869606da003c00714c6000c048802f004a000c048837f0036012c1c0801301f2283405e85ef030e0334292802d14861bb426e810d11fa27d40e88cf110d21e44427811b022a146c2ae80fb02ca14d40d481db034e11ac01b8bb1056a20c43c387df1c76040a01bc4dd10ca218c3b3876310aa047c24b855d01f601aa009c02f000602440038a63002600961578a5e80270e0400d8487000e02f4017800301220bb426e810d02260a5c0258b351842283400989c105720b6c3ee879718a200843ea8ab519a21d8c2f78cb9004a0e24245851700c606540cf808504be0c3415840258036121c05e804b0bde0e0426e810d00060244017802103a20a5c6108cb919e228341c487911176314400989c10572334467482db0fba1f6c3b18a7919aa335c1584013854601340fb82cb069600ac09b813500ba0ab4424821900d2067c0278bb4800f000c068809901de249405e801b00960bb4089812714be004c1bf804b017a17941b380ef124a001c00d40138d22006c077892509ba23f44fa80bd0a461bec24380030096008419281d1052e308465c8169046233c450683890716165c31b87910f7222ec06e801306ba3ae46b5829f0a7632cc003401b804a02e401b82ff003500de077801b8006024417c803f0006024401b8093005e249419880470696006c1768113166a034c01480a50486297a014c6fb009618e438688b5115e1f7c42f808b05b5006e01280030122011c1a58309066223f44fa8925007e1bec3838037012600bc025851d0a5a01f4060819102262cd40108c21141a00741b580290212029426684d3091e12240a585ef148638ac42d886510be2ad43ef889105b6)) (q (ReplayFast.packedGroup 5 0x1c50683351d06290c005836f0089002e00580048027044c1ba8012800b02cc002401394be044c531833714c60054014400b8036013c010400580061bb423c8131004a01c411680270456001408384cb0032144405f4009802a00dc03080b300f9001e17c82f7000e0b14004400785da008c003802d14862494089800b146d001e01184af0dda08340898331146e0a5c105802d003e297c00980030a4a061c26e89f511fa023c221878f104e2134003811b188a1fdc6b787850205004e00180c701f6004c3d8402d801200b4017c715007600ac01c402d809a0022011c009003e00fc52f8a43022614ec01183330099008e0018331009a1c54148863100762aa40158e74803f0fac004c2f914c60bb405882f90011003e5f1800d869600ba004c2f705da00241bd8a6280130ddc0048487069600ac1568045176a00dc0244009946e0bb4531811300120cd40064009866a02cc0078008801b006c007804f0082007c0068be280331b5400c8052801312ac36884ab112a1b4c23d832b00be018c01680528007002400182f90011002e0c380d48013016c176800b00120b1402d400b80b60bdc49281130662008c00483eb14be0a440e48035141a2efc0054035804600e4165804280470134004c11314c60cd402d82f70226298c004834b17c500260898a63066e298c004811300462f8c017c093003b00ac1568045176a01bc0aa801d006a01f2011c05b05ee044c02d8a63064a27041a582ad05960cc40238a0d124a01540048297146e136c291809b00960cdc0158045176a00dc037803d0f221ee409080fb039e0bac0fc8023005e019410b40238046007c2ef8ac280930b2c15181f700ba04dc044805901ed011e531811300ce016c19289c100870d2c025809b0db20124004812f0106076402380430065019e1658be2806b091401a813701ed019609b8154801b04ec040819f032a080c04a400981520022005c5f31e110026243800b00b60bb408980090099002e0328a63066a298c032809b0096002c022800d17c5002e02d809b0096017c326800b009e0cac36c400b97c6012c00f80270042017c326809b001a002c5da402980522f8a002c2cf08f200140ba4025804a03ac03840058426038414480708007000c0024065869e0a4c04c400184d2000202cc059000100f601e800080c70a1c0004017802e0002030c20500010116022800080bf0c0c000405185820002027c163000101360fd8000806700cc000404b828a0002024c1830001011e0d780008083042c000403f8256000201dce450001001e0038d4e805f0e84000402d84ba0002013c39d000100961d180008047) (q (ReplayFast.packedGroup 3 0x2c07080b301d600041b78050801701f45f1400982260cdc089800500120cd452f8005014a0054043800b001a0d441a9820703ba01a40d282590c560902004c3350126297c052800b001200c2005c087014500160898005009a0ccc017400585ee000c5318007141a00140058113066a3a0c5218691090e04c413e8337064a270417a834b00561bb402b80330021002e5318113066a0bdc52f8015000a298c0898487066e0c944e0803706960072002ca3705ee000c0058007141a18a4741804d14863a3c1b180170009002e51b8003000e04c4009800b020a0d02005c003000e0cbc009869100ae044c53183370006) (ReplayFast.packedGroup 1 0x9905da0be417b80050192044c0028009066a000419b800e80030cdc0018093000e0cc4105869100ae)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  intro h27 h30 h58 h60 h63 h64 h91 h92 h110 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z944,Z4105,Z944,Z944⟩,(R u101 Z1895 101),Z2681⟩,⟨⟨(R u71 Z327 71),Z3818,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u63 Z2824 63)⟩,⟨⟨Z500,Z3935,Z500,Z500⟩,(R u92 Z1431 92),Z2273,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z768,Z4009,Z768,Z768⟩,Z1724,(R u57 Z2497 57),Z3410⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z992 u28 28),Z4124,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u101 Z1934 101),Z2722⟩,⟨⟨(R u71 Z367 71),Z3854,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2152,Z2882⟩,⟨⟨(R Z570 u28 28),Z3955,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u30 Z1505 30),Z2340,(R u63 Z3231 63)⟩,⟨⟨Z799,Z4027,Z799,Z799⟩,Z1757,Z2560,Z3460⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u69 69),Z4143,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2023,Z2768⟩,⟨⟨Z440,Z3885,Z440,Z440⟩,(R Z1256 u27 27),Z2217,(R u57 Z2923 57)⟩,⟨⟨(R Z651 u69 69),Z3973,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u63 Z1562 63),(R u63 Z2394 63),(R Z3311 u127 127)⟩,⟨⟨Z864,(R Z4062 u60 60),Z864,Z864⟩,Z1818,Z2594,Z3515⟩⟩,⟨⟨⟨Z247,Z3780,Z247,Z247⟩,⟨(R u7 Z1135 7),Z4163,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2055,Z2795⟩,⟨⟨Z473,Z3914,Z473,Z473⟩,(R u92 (R u91 Z1369 91) 92),Z2241,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z714 7),Z3991,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u92 Z1638 92),(R Z2461 u64 64),Z3335⟩,⟨⟨Z897,Z4082,Z897,Z897⟩,Z1866,Z2648,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,Z4109,Z966,Z966⟩,(R u101 Z1901 101),Z2687⟩,⟨⟨(R u7 Z339 7),Z3824,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,Z2118,(R Z2853 u127 127)⟩,⟨⟨(R u91 Z538 91),Z3941,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1447,(R u37 Z2278 37),(R u30 Z3168 30)⟩,⟨⟨Z774,Z4013,Z774,Z774⟩,Z1729,(R u121 Z2519 121),Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1001 92),Z4128,(R u92 Z1001 92),(R u92 Z1001 92)⟩,(R Z1957 u110 110),(R u101 Z2738 101)⟩,⟨⟨Z386,Z3873,Z386,Z386⟩,Z1220,(R Z2167 u122 122),Z2887⟩,⟨⟨(R u92 Z586 92),Z3960,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u30 Z1512 30),Z2344,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z811,(R Z4031 u60 60),Z811,Z811⟩,Z1761,(R Z2566 u58 58),Z3486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z4148,Z1105,Z1105⟩,Z2029,Z2778⟩,⟨⟨Z451,Z3897,Z451,Z451⟩,(R u121 Z1271 121),Z2221,(R u57 Z2927 57)⟩,⟨⟨Z674,(R Z3977 u60 60),Z674,Z674⟩,(R Z1574 u27 27),Z2409,Z3317⟩,⟨⟨Z875,Z4067,Z875,Z875⟩,Z1839,Z2619,Z3528⟩⟩,⟨⟨⟨Z287,Z3786,Z287,Z287⟩,(R u7 Z1146 7),Z2061,Z2799⟩,⟨⟨Z483,Z3921,Z483,Z483⟩,(R u92 (R u91 Z1375 91) 92),Z2253,(R u121 Z3039 121)⟩,⟨⟨Z728,Z3995,Z728,Z728⟩,Z1652,Z2478,Z3351⟩,⟨⟨Z907,Z4088,Z907,Z907⟩,Z1870,Z2654,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z974,Z4114,Z974,Z974⟩,(R u37 Z1907 37),Z2691⟩,⟨⟨(R u7 Z344 7),Z3828,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1195,Z2130,Z2859⟩,⟨⟨Z548,Z3946,Z548,Z548⟩,(R (R Z1496 u94 94) u125 125),(R u101 Z2317 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z778,Z4019,Z778,Z778⟩,Z1749,(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1047 u5 5),Z4134,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨Z410,Z3877,Z410,Z410⟩,Z1224,Z2188,Z2908⟩,⟨⟨(R Z623 u5 5),Z3965,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1516 30),Z2353,Z3303⟩,⟨⟨(R u65 Z843 65),Z4053,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1773,Z2579,Z3501⟩⟩,⟨⟨⟨Z158,Z3760,Z158,Z158⟩,⟨Z1114,Z4153,Z1114,Z1114⟩,Z2034,Z2784⟩,⟨⟨Z455,Z3901,Z455,Z455⟩,(R u121 Z1279 121),Z2225,(R u121 Z2937 121)⟩,⟨⟨(R Z699 u94 94),Z3983,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u91 Z1584 91),(R Z2434 u127 127),Z3322⟩,⟨⟨Z879,Z4071,Z879,Z879⟩,Z1845,Z2636,Z3551⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3792,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1158 71),(R u57 Z2074 57),(R u63 Z2808 63)⟩,⟨⟨Z487,Z3925,Z487,Z487⟩,(R u92 (R u91 Z1423 91) 92),Z2259,(R u92 Z3088 92)⟩,⟨⟨(R u71 Z742 71),Z4001,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2482 u110 110),Z3380⟩,⟨⟨Z911,Z4095,Z911,Z911⟩,(R u37 Z1876 37),Z2663,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z982,Z4119,Z982,Z982⟩,(R u37 Z1912 37),Z2699⟩,⟨⟨(R u71 Z363 71),Z3832,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1200,(R Z2141 u58 58),Z2869⟩,⟨⟨Z561,Z3951,Z561,Z561⟩,(R u30 Z1501 30),Z2332,(R u63 Z3225 63)⟩,⟨⟨Z794,Z4023,Z794,Z794⟩,Z1753,Z2548,Z3439⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1058,Z4138,Z1058,Z1058⟩,(R u101 (R u71 Z1999 71) 101),Z2764⟩,⟨⟨(R u65 Z422 65),Z3881,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 Z1242 57),Z2195,(R u57 Z2919 57)⟩,⟨⟨Z632,Z3969,Z632,Z632⟩,(R u30 Z1524 30),(R u63 Z2385 63),Z3307⟩,⟨⟨(R u65 Z851 65),Z4058,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1799,(R Z2589 u122 122),Z3509⟩⟩,⟨⟨⟨Z180,Z3764,Z180,Z180⟩,⟨(R Z1126 u94 94),Z4158,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2051,Z2791⟩,⟨⟨Z465,Z3907,Z465,Z465⟩,(R u30 Z1305 30),Z2232,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z3987,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1606,Z2444,Z3327⟩,⟨⟨Z887,Z4075,Z887,Z887⟩,Z1852,Z2644,Z3566⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3803,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u63 Z2815 63)⟩,⟨⟨Z492,Z3931,Z492,Z492⟩,(R u92 (R u91 Z1427 91) 92),Z2265,(R Z3099 u122 122)⟩,⟨⟨(R u71 Z751 71),Z4005,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2487 u110 110),Z3386⟩,⟨⟨Z917,Z4099,Z917,Z917⟩,(R u101 Z1889 101),Z2675,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3652,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z947,Z4106,Z947,Z947⟩,(R u101 Z1896 101),Z2682⟩,⟨⟨(R u71 Z331 71),Z3820,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,(R u121 Z2109 121),Z2829⟩,⟨⟨(R Z519 u27 27),Z3936,(R Z519 u27 27),(R Z519 u27 27)⟩,(R u92 Z1432 92),Z2274,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z769,Z4010,Z769,Z769⟩,Z1726,(R u57 Z2499 57),Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z994 u28 28),Z4125,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u101 Z1937 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,Z2158,(R Z2883 u64 64)⟩,⟨⟨(R Z571 u28 28),Z3956,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u30 Z1506 30),Z2341,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z800,Z4028,Z800,Z800⟩,Z1758,(R Z2562 u58 58),Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3743,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z4144 u60 60),Z1076,Z1076⟩,Z2025,Z2770⟩,⟨⟨Z441,Z3886,Z441,Z441⟩,(R u121 (R u91 Z1265 91) 121),Z2218,(R u57 Z2924 57)⟩,⟨⟨Z652,Z3974,Z652,Z652⟩,(R u63 Z1563 63),Z2395,(R Z3313 u127 127)⟩,⟨⟨Z866,Z4063,Z866,Z866⟩,Z1819,Z2615,Z3519⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3782,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u7 Z1137 7),(R Z4165 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2056,Z2796⟩,⟨⟨Z476,Z3915,Z476,Z476⟩,(R u92 (R u91 Z1370 91) 92),Z2250,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z722 7),Z3992,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u92 Z1639 92),Z2467,Z3337⟩,⟨⟨Z899,Z4085,Z899,Z899⟩,Z1867,Z2650,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z4110,Z970,Z970⟩,(R u101 (R Z1904 u69 69) 101),Z2688⟩,⟨⟨(R u7 Z340 7),Z3825,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,Z2122,(R Z2856 u127 127)⟩,⟨⟨Z541,Z3942,Z541,Z541⟩,(R u30 Z1449 30),(R u37 Z2281 37),(R u30 Z3178 30)⟩,⟨⟨Z775,(R Z4014 u60 60),Z775,Z775⟩,Z1732,(R u121 Z2523 121),Z3427⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,Z1958,(R u101 Z2742 101)⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,Z1221,(R (R Z2168 u110 110) u122 122),Z2899⟩,⟨⟨Z594,Z3961,Z594,Z594⟩,(R u30 Z1513 30),Z2345,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u1 Z814 1),Z4032,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1762,(R Z2567 u58 58),Z3488⟩⟩,⟨⟨⟨Z141,Z3757,Z141,Z141⟩,⟨Z1106,Z4149,Z1106,Z1106⟩,Z2030,Z2780⟩,⟨⟨Z452,Z3898,Z452,Z452⟩,(R u121 (R u91 Z1274 91) 121),Z2222,(R u57 Z2928 57)⟩,⟨⟨Z679,Z3978,Z679,Z679⟩,(R u91 Z1580 91),Z2415,Z3318⟩,⟨⟨Z876,Z4068,Z876,Z876⟩,Z1842,Z2623,Z3531⟩⟩,⟨⟨⟨Z288,Z3787,Z288,Z288⟩,(R u7 Z1148 7),Z2064,Z2802⟩,⟨⟨Z484,Z3922,Z484,Z484⟩,(R u91 Z1393 91),Z2254,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u71 Z733 71),(R Z3996 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1656 u94 94),Z2479,Z3352⟩,⟨⟨Z908,Z4089,Z908,Z908⟩,(R u37 Z1873 37),Z2657,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z4115,Z976,Z976⟩,(R u37 Z1908 37),Z2695⟩,⟨⟨Z360,Z3829,Z360,Z360⟩,Z1197,Z2135,Z2862⟩,⟨⟨Z551,Z3947,Z551,Z551⟩,(R (R Z1497 u94 94) u125 125),(R u101 Z2320 101),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z782,Z4020,Z782,Z782⟩,Z1750,Z2537,Z3434⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,Z4135,Z1050,Z1050⟩,(R u37 (R u7 Z1974 7) 37),Z2754⟩,⟨⟨(R u65 Z415 65),Z3878,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1226,Z2191,Z2909⟩,⟨⟨(R Z624 u5 5),Z3966,(R Z624 u5 5),(R Z624 u5 5)⟩,(R u30 Z1517 30),Z2354,Z3304⟩,⟨⟨(R u65 Z845 65),Z4054,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1787,Z2580,Z3505⟩⟩,⟨⟨⟨Z160,Z3761,Z160,Z160⟩,⟨Z1115,Z4154,Z1115,Z1115⟩,Z2048,Z2786⟩,⟨⟨Z456,Z3902,Z456,Z456⟩,(R u121 Z1280 121),Z2227,(R u121 Z2942 121)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z3984,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u91 Z1585 91),Z2435,Z3323⟩,⟨⟨Z880,Z4072,Z880,Z880⟩,Z1846,Z2641,Z3559⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3794,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1163 71),(R u57 Z2076 57),Z2810⟩,⟨⟨Z488,Z3926,Z488,Z488⟩,(R u92 (R u91 Z1424 91) 92),Z2260,(R u92 Z3096 92)⟩,⟨⟨(R u71 Z745 71),Z4002,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2483 u110 110),Z3382⟩,⟨⟨Z912,Z4096,Z912,Z912⟩,(R u37 Z1882 37),Z2666,Z3619⟩⟩⟩,⟨⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z986,Z4120,Z986,Z986⟩,(R u37 Z1913 37),Z2700⟩,⟨⟨(R u71 Z364 71),Z3833,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1201,(R Z2142 u58 58),Z2875⟩,⟨⟨Z564,Z3952,Z564,Z564⟩,(R u30 Z1502 30),Z2333,(R u63 Z3228 63)⟩,⟨⟨Z795,Z4024,Z795,Z795⟩,Z1754,Z2551,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1064,Z4140,Z1064,Z1064⟩,(R u101 (R u71 Z2000 71) 101),Z2765⟩,⟨⟨(R u65 Z424 65),Z3882,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1244 57),Z2203,(R u57 Z2920 57)⟩,⟨⟨Z635,Z3970,Z635,Z635⟩,(R u30 Z1525 30),(R u63 Z2388 63),Z3308⟩,⟨⟨(R u65 Z854 65),Z4059,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1813,(R Z2591 u122 122),Z3510⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,⟨(R Z1127 u94 94),(R Z4159 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2052,Z2792⟩,⟨⟨Z467,Z3908,Z467,Z467⟩,(R (R Z1312 u28 28) u58 58),Z2234,Z2999⟩,⟨⟨Z705,Z3988,Z705,Z705⟩,(R u30 Z1608 30),(R Z2456 u64 64),Z3328⟩,⟨⟨Z889,(R Z4076 u60 60),Z889,Z889⟩,Z1856,Z2645,Z3568⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3810,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u63 Z2817 63)⟩,⟨⟨Z493,Z3932,Z493,Z493⟩,(R u92 (R u91 Z1428 91) 92),Z2266,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z758,Z4006,Z758,Z758⟩,(R u101 (R u65 Z1704 65) 101),Z2488,Z3388⟩,⟨⟨Z921,Z4100,Z921,Z921⟩,(R u101 Z1890 101),Z2676,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z958 91),Z4107,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u101 Z1898 101),Z2684⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3821,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1182,Z2112,Z2833⟩,⟨⟨(R u91 Z529 91),Z3939,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u92 Z1439 92),Z2275,(R u57 Z3123 57)⟩,⟨⟨Z770,Z4011,Z770,Z770⟩,Z1727,(R u57 Z2503 57),Z3422⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3701,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u28 28),(R Z4126 u60 60),(R Z995 u28 28),(R Z995 u28 28)⟩,(R u101 Z1938 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z369 71),Z3866,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1212,(R (R Z2164 u110 110) u122 122),(R Z2884 u64 64)⟩,⟨⟨(R Z572 u28 28),(R Z3957 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u30 Z1507 30),Z2342,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z804,Z4029,Z804,Z804⟩,Z1759,(R Z2563 u58 58),Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3745,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1099,Z4145,Z1099,Z1099⟩,Z2026,Z2771⟩,⟨⟨Z443,Z3895,Z443,Z443⟩,(R u121 Z1268 121),Z2219,(R u57 Z2925 57)⟩,⟨⟨(R u30 Z664 30),Z3975,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u63 Z1568 63),(R u63 Z2401 63),(R Z3314 u127 127)⟩,⟨⟨Z868,Z4065,Z868,Z868⟩,Z1822,Z2616,Z3521⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3783,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z2057,Z2797⟩,⟨⟨Z477,Z3918,Z477,Z477⟩,(R u92 (R u91 Z1372 91) 92),Z2251,(R u121 Z3028 121)⟩,⟨⟨(R u7 Z723 7),Z3993,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1642,Z2469,Z3338⟩,⟨⟨Z902,Z4086,Z902,Z902⟩,Z1868,Z2651,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z4111 u60 60),Z971,Z971⟩,Z1905,Z2689⟩,⟨⟨(R u7 Z341 7),Z3826,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1191,Z2124,(R Z2857 u127 127)⟩,⟨⟨Z546,Z3944,Z546,Z546⟩,Z1487,Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z776,Z4015,Z776,Z776⟩,Z1734,(R u121 Z2525 121),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4132,Z1023,Z1023⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2745 101)⟩,⟨⟨(R u1 Z389 1),Z3875,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,(R (R Z2169 u110 110) u122 122),Z2906⟩,⟨⟨Z599,Z3962,Z599,Z599⟩,(R u30 Z1514 30),Z2346,Z3301⟩,⟨⟨Z833,Z4050,Z833,Z833⟩,Z1763,Z2568,Z3489⟩⟩,⟨⟨⟨Z155,Z3758,Z155,Z155⟩,⟨Z1109,(R Z4150 u60 60),Z1109,Z1109⟩,Z2031,Z2781⟩,⟨⟨Z453,Z3899,Z453,Z453⟩,(R u121 (R u91 Z1276 91) 121),Z2223,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z680,Z3980,Z680,Z680⟩,Z1581,(R Z2432 u127 127),Z3319⟩,⟨⟨Z877,Z4069,Z877,Z877⟩,Z1843,Z2624,Z3540⟩⟩,⟨⟨⟨Z290,Z3789,Z290,Z290⟩,(R u7 Z1149 7),(R u57 Z2067 57),Z2806⟩,⟨⟨Z485,Z3923,Z485,Z485⟩,(R u92 (R u91 Z1421 91) 92),Z2255,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u71 Z736 71),Z3997,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2480,Z3359⟩,⟨⟨Z909,Z4090,Z909,Z909⟩,(R u37 Z1874 37),Z2659,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z4117,Z977,Z977⟩,(R u37 Z1910 37),Z2696⟩,⟨⟨(R u71 Z361 71),Z3830,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1198,(R Z2138 u58 58),Z2863⟩,⟨⟨Z553,Z3948,Z553,Z553⟩,(R (R Z1498 u94 94) u125 125),(R (R Z2325 u110 110) u125 125),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125)⟩,⟨⟨Z787,Z4021,Z787,Z787⟩,Z1751,Z2541,Z3436⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1051,Z4136,Z1051,Z1051⟩,(R u101 (R u71 Z1988 71) 101),Z2755⟩,⟨⟨(R u65 Z418 65),Z3879,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1233,Z2193,Z2910⟩,⟨⟨Z628,Z3967,Z628,Z628⟩,(R u30 Z1518 30),Z2382,Z3305⟩,⟨⟨(R u65 Z847 65),Z4056,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1788,Z2586,Z3506⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨(R Z1123 u94 94),(R Z4155 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2049,Z2788⟩,⟨⟨Z459,Z3903,Z459,Z459⟩,Z1288,Z2228,(R u121 Z2943 121)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z3985,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u91 Z1590 91),Z2437,Z3324⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1847,Z2642,Z3563⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3795,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1165 71),(R u57 Z2080 57),(R u63 Z2811 63)⟩,⟨⟨Z489,Z3927,Z489,Z489⟩,(R u92 (R u91 Z1425 91) 92),Z2261,(R u92 Z3097 92)⟩,⟨⟨(R u71 Z746 71),Z4003,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2484 u110 110),Z3384⟩,⟨⟨Z914,(R Z4097 u60 60),Z914,Z914⟩,(R u37 Z1885 37),(R Z2668 u60 60),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z4121,Z989,Z989⟩,(R u37 Z1915 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z365 71),Z3835,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1202,(R Z2143 u58 58),(R Z2880 u64 64)⟩,⟨⟨(R Z567 u28 28),Z3953,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u30 Z1503 30),Z2335,(R u63 Z3229 63)⟩,⟨⟨Z796,Z4025,Z796,Z796⟩,Z1755,Z2553,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,Z4141,Z1067,Z1067⟩,Z2011,Z2766⟩,⟨⟨(R u65 Z431 65),Z3883,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1245 57),Z2205,(R u57 Z2921 57)⟩,⟨⟨Z644,Z3971,Z644,Z644⟩,Z1553,Z2389,Z3309⟩,⟨⟨(R u65 Z856 65),Z4060,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1814,(R Z2592 u122 122),Z3512⟩⟩,⟨⟨⟨Z189,Z3776,Z189,Z189⟩,⟨(R Z1128 u94 94),Z4160,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2053,Z2793⟩,⟨⟨Z470,Z3909,Z470,Z470⟩,(R u92 Z1328 92),Z2236,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z710 7),Z3989,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1609 30),(R Z2458 u64 64),Z3331⟩,⟨⟨Z891,Z4077,Z891,Z891⟩,Z1858,Z2646,Z3569⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3811,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),(R u121 Z2100 121),Z2819⟩,⟨⟨Z494,(R Z3933 u60 60),Z494,Z494⟩,(R u92 (R u91 Z1429 91) 92),Z2268,(R u57 Z3111 57)⟩,⟨⟨Z764,Z4007,Z764,Z764⟩,Z1712,(R u57 Z2490 57),Z3390⟩,⟨⟨Z924,Z4103,Z924,Z924⟩,(R u101 Z1891 101),Z2678,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z961 91),Z4108,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u101 Z1899 101),Z2685⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,Z1186,Z2117,Z2839⟩,⟨⟨(R u91 Z535 91),Z3940,(R u91 Z535 91),(R u91 Z535 91)⟩,(R u92 Z1446 92),Z2276,Z3158⟩,⟨⟨Z771,Z4012,Z771,Z771⟩,Z1728,(R u121 Z2516 121),Z3424⟩⟩,⟨⟨⟨Z61,Z3707,Z61,Z61⟩,⟨(R Z996 u28 28),(R Z4127 u60 60),(R Z996 u28 28),(R Z996 u28 28)⟩,(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z370 71),Z3868,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R (R Z2166 u110 110) u122 122),(R Z2885 u64 64)⟩,⟨⟨(R u92 Z575 92),Z3958,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u30 Z1511 30),Z2343,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z809,Z4030,Z809,Z809⟩,Z1760,(R Z2565 u58 58),Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z4147,Z1103,Z1103⟩,Z2028,Z2776⟩,⟨⟨Z444,Z3896,Z444,Z444⟩,(R u121 Z1270 121),Z2220,(R u57 Z2926 57)⟩,⟨⟨(R u30 Z671 30),Z3976,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u63 Z1569 63),Z2404,(R Z3315 u127 127)⟩,⟨⟨Z873,Z4066,Z873,Z873⟩,Z1831,Z2618,Z3524⟩⟩,⟨⟨⟨Z285,Z3784,Z285,Z285⟩,(R u7 Z1143 7),Z2058,Z2798⟩,⟨⟨Z479,Z3920,Z479,Z479⟩,(R u92 (R u91 Z1373 91) 92),Z2252,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u7 Z725 7),Z3994,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u92 Z1649 92),Z2471,Z3339⟩,⟨⟨Z903,Z4087,Z903,Z903⟩,Z1869,Z2653,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,Z4112,Z973,Z973⟩,(R u37 Z1906 37),Z2690⟩,⟨⟨(R u7 Z343 7),Z3827,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,Z2128,(R Z2858 u127 127)⟩,⟨⟨Z547,Z3945,Z547,Z547⟩,(R (R Z1495 u94 94) u125 125),(R u101 Z2313 101),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z777,Z4018,Z777,Z777⟩,Z1735,(R u121 Z2529 121),Z3432⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u5 5),Z4133,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u37 (R u7 Z1971 7) 37),(R Z2748 u125 125)⟩,⟨⟨(R u1 Z401 1),Z3876,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1223,Z2170,Z2907⟩,⟨⟨(R Z620 u5 5),Z3964,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1515 30),Z2347,Z3302⟩,⟨⟨(R u65 Z840 65),Z4051,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1765,Z2570,Z3500⟩⟩,⟨⟨⟨Z156,Z3759,Z156,Z156⟩,⟨Z1112,Z4151,Z1112,Z1112⟩,Z2033,Z2783⟩,⟨⟨Z454,Z3900,Z454,Z454⟩,(R u121 (R u91 Z1277 91) 121),Z2224,(R u121 Z2936 121)⟩,⟨⟨Z683,Z3981,Z683,Z683⟩,Z1582,(R Z2433 u127 127),Z3321⟩,⟨⟨Z878,Z4070,Z878,Z878⟩,Z1844,Z2625,Z3550⟩⟩,⟨⟨⟨Z293,Z3791,Z293,Z293⟩,Z1151,(R u57 Z2070 57),Z2807⟩,⟨⟨Z486,Z3924,Z486,Z486⟩,(R u92 (R u91 Z1422 91) 92),Z2257,(R u92 Z3085 92)⟩,⟨⟨(R u71 Z739 71),Z3999,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2481,Z3373⟩,⟨⟨Z910,Z4091,Z910,Z910⟩,(R u37 Z1875 37),Z2660,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3668,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z4118,Z980,Z980⟩,(R u37 Z1911 37),Z2698⟩,⟨⟨(R u71 Z362 71),Z3831,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1199,(R Z2140 u58 58),Z2865⟩,⟨⟨Z557,Z3950,Z557,Z557⟩,(R Z1499 u125 125),Z2330,(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨⟨Z788,Z4022,Z788,Z788⟩,Z1752,Z2547,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R Z4137 u60 60),Z1054,Z1054⟩,(R u101 (R u71 Z1997 71) 101),Z2758⟩,⟨⟨(R u65 Z421 65),Z3880,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1235,Z2194,Z2911⟩,⟨⟨Z631,Z3968,Z631,Z631⟩,(R u30 Z1519 30),Z2383,Z3306⟩,⟨⟨(R u65 Z849 65),Z4057,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1791,(R Z2588 u122 122),Z3508⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨(R Z1124 u94 94),Z4156,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2050,Z2790⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,(R u30 Z1293 30),Z2230,(R u121 Z2944 121)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z3986,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u91 Z1591 91),Z2439,Z3325⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,Z1850,Z2643,Z3564⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3801,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1167 71),Z2086,Z2813⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,(R u92 (R u91 Z1426 91) 92),Z2263,(R u92 Z3098 92)⟩,⟨⟨(R u71 Z749 71),Z4004,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2485 u110 110),Z3385⟩,⟨⟨Z916,(R Z4098 u60 60),Z916,Z916⟩,(R u37 (R Z1888 u5 5) 37),Z2674,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z991 u28 28),Z4123,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1932 101),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z366 71),Z3840,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1206,Z2145,(R Z2881 u64 64)⟩,⟨⟨(R Z569 u28 28),Z3954,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u30 Z1504 30),Z2336,(R u63 Z3230 63)⟩,⟨⟨Z798,Z4026,Z798,Z798⟩,Z1756,Z2554,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u69 69),Z4142,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2022,Z2767⟩,⟨⟨Z436,Z3884,Z436,Z436⟩,(R u57 Z1253 57),Z2214,(R u57 Z2922 57)⟩,⟨⟨(R Z647 u69 69),Z3972,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u63 Z1557 63),(R u63 Z2392 63),Z3310⟩,⟨⟨Z859,Z4061,Z859,Z859⟩,Z1817,(R Z2593 u122 122),Z3514⟩⟩,⟨⟨⟨Z191,Z3778,Z191,Z191⟩,⟨Z1129,(R Z4162 u60 60),Z1129,Z1129⟩,Z2054,Z2794⟩,⟨⟨Z472,Z3910,Z472,Z472⟩,(R (R Z1339 u94 94) u122 122),Z2238,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u7 Z713 7),Z3990,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1631 u28 28) u64 64),(R Z2460 u64 64),Z3333⟩,⟨⟨Z895,Z4079,Z895,Z895⟩,Z1865,Z2647,Z3570⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3816,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u63 Z2821 63)⟩,⟨⟨Z497,(R Z3934 u60 60),Z497,Z497⟩,(R u92 (R u91 Z1430 91) 92),Z2272,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z765,Z4008,Z765,Z765⟩,Z1723,(R u57 Z2493 57),Z3397⟩,⟨⟨(R Z943 u27 27),Z4104,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u101 Z1892 101),Z2679,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
