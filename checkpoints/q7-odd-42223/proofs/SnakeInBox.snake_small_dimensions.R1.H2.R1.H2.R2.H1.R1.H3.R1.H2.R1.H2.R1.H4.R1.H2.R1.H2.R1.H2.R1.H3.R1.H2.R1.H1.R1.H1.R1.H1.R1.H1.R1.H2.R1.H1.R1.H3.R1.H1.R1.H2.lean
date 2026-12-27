import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 983080) (lf 57349) (lf 57349)) (lf 106113677893785) (lf 1153027620231119024) (lf 1144045712696787118)) (node (node (lf 112710479093893) (lf 1597552) (lf 112710479093893) (lf 112710479093893)) (lf 129204361732267) (lf 14027432077) (lf 1148553160883421374)) (node (lf 29139004465157) (lf 91882494582086001678942224) (lf 531472590289027094) (lf 3211583)) (node (lf 33537051025429) (lf 12013887643) (lf 122610245099679) (lf 1597575))) (node (node (node (lf 1089541) (lf 100067638165556) (lf 1089541) (lf 1089541)) (lf 3615787041520735256611) (lf 46734143692805) (lf 1007667)) (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 3984766962290204639244) (lf 62127843418185) (lf 3178761)) (node (lf 84022336846697872777953286) (lf 12148170915) (lf 123709622509721) (lf 3260747)) (node (lf 10738704524) (lf 4094009373) (lf 141302345441441) (lf 17046683655))) (node (node (node (lf 1105927) (lf 12214403126) (lf 1105927) (lf 1105927)) (lf 10773132750418740527108) (lf 43985364631620) (lf 13798732086666477617206)) (node (node (lf 9731940489) (lf 14362280022) (lf 9731940489) (lf 9731940489)) (lf 4228259887) (lf 6107619411) (lf 3277077)) (node (lf 18143619768341) (lf 101167217918116) (lf 53332555817045) (lf 3195235)) (node (lf 12819095707) (lf 17114341567) (lf 135255903748262) (lf 10201464856))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 12282355879) (lf 1794253) (lf 8188166204)) (node (lf 12013723795) (lf 1450033) (lf 50583239802900) (lf 3309861)) (node (lf 972878685320454280) (lf 7010591510958326464662) (lf 53332690034775) (lf 10201653272)) (node (lf 53328528777233) (lf 35738356260897) (lf 7315497005) (lf 10469900316)))) (node (node (node (node (lf 548899) (lf 105564659515436) (lf 548899) (lf 548899)) (lf 123708011454621) (lf 1153027619828400288) (lf 62129722499121)) (node (node (lf 385041) (lf 17047249022) (lf 385041) (lf 385041)) (lf 11745452195) (lf 1062963875027648652) (lf 17248813248)) (node (lf 83417800140907063963435012) (lf 105564995961004) (lf 122610110881943) (lf 3350935)) (node (lf 51129505521677) (lf 12752076954) (lf 9371954918370892693662) (lf 1105999))) (node (node (node (lf 2483134469) (lf 12080185396) (lf 2483134469) (lf 2483134469)) (lf 11476983971) (lf 117111747289221) (lf 549504032302579762)) (node (node (lf 927837191354318982) (lf 1695856) (lf 927837191354318982) (lf 927837191354318982)) (lf 95119232770189) (lf 53331750363153) (lf 3178765)) (node (lf 100615582834835) (lf 12282388627) (lf 123159866687640) (lf 3211601)) (node (lf 6375612447) (lf 35738356211743) (lf 9445746397715736690848) (lf 94568200896536))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 99517413499013) (lf 43985364615176) (lf 2023639)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 7449468967) (lf 14698586323) (lf 3277079)) (node (lf 17593863946260) (lf 12349513892) (lf 6241869853) (lf 3244397)) (node (lf 8191210140627843104918) (lf 140200686117039) (lf 7315742763) (lf 94568469331996))) (node (node (node (lf 79791760605864921497911300) (lf 589891) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 26940786663433) (lf 1794243) (lf 69827243663423)) (node (lf 15944596496403) (lf 62125695688745) (lf 119311307530437) (lf 3309863)) (node (lf 87421711769747) (lf 9076653869361651826838) (lf 69825498701855) (lf 1105960)) (node (lf 53330676293657) (lf 35738289143840) (lf 130307833036972) (lf 12080021544)))) (node (node (node (node (lf 1335429) (lf 11543371820) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 680003) (lf 62129789599792)) (node (node (lf 647199) (lf 14362001480) (lf 647199) (lf 647199)) (lf 1417261) (lf 778319) (lf 3219847)) (node (lf 17044108140563) (lf 1466419) (lf 9076798002144061571270) (lf 3342661)) (node (lf 3394345040695296950284) (lf 35738221977629) (lf 53332689952801) (lf 14362001415))) (node (node (node (lf 2508919334607006007301) (lf 117659824472116) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 24741763391523) (lf 1630279) (lf 16510501042)) (node (node (lf 5435957261) (lf 17047347326) (lf 5435957261) (lf 5435957261)) (lf 130303739076749) (lf 101553901283135817486237712) (lf 3211535)) (node (lf 118209782161559) (lf 33538661834789) (lf 6241869907) (lf 3195229)) (node (lf 6375596055) (lf 69823216672815) (lf 1941701) (lf 10201096216))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 810742502000967812) (lf 745551) (lf 1007723)) (node (lf 14027202705) (lf 12819243183) (lf 14698569875) (lf 3178785)) (node (lf 119307817394327) (lf 34638307581975) (lf 6510321741) (lf 3285391)) (node (lf 53328528793629) (lf 17114325175) (lf 15906726059) (lf 10469531676))) (node (node (node (lf 1155085) (lf 1695939) (lf 1155085) (lf 1155085)) (lf 22542538801160) (lf 1679437) (lf 572024230805094462)) (node (lf 46731190509587) (lf 62125695672361) (lf 14295908548) (lf 3178801)) (node (lf 120407060603027) (lf 106115288719513) (lf 105784551419033653416149022) (lf 12080701492)) (node (lf 87046201075363972919820312) (lf 106115691389089) (lf 69826572574767) (lf 1597480)))) (node (node (node (node (lf 1335443) (lf 123156845821996) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 1728707) (lf 974931)) (node (node (lf 1302673) (lf 17046683720) (lf 1302673) (lf 1302673)) (lf 59927477723173) (lf 1827023) (lf 3285391)) (node (lf 47830836387863) (lf 3691405347) (lf 9076798002144061472918) (lf 3342663)) (node (lf 87971467575436) (lf 4362575901) (lf 53332622835744) (lf 917511))) (node (node (node (lf 11074117765) (lf 139650057355316) (lf 11074117765) (lf 11074117765)) (lf 24741763391493) (lf 44535120453701) (lf 8121147447)) (node (node (lf 3288604689) (lf 14228062292) (lf 3288604689) (lf 3288604689)) (lf 1062944631225090188) (lf 1728595) (lf 3326223)) (node (lf 7895918115861830975622) (lf 32988906012692) (lf 4501428942933745877018) (lf 3244383)) (node (lf 10805829783) (lf 11732696719070564040734) (lf 1958087) (lf 13892780056))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 10846892702916925472774) (lf 876635) (lf 8255283261)) (node (lf 5570207763) (lf 16040452267) (lf 51132995624981) (lf 3326241)) (node (lf 828750302635278472) (lf 531454995955236886) (lf 6241820701) (lf 3252619)) (node (lf 18143888220177) (lf 140200551833759) (lf 7584194667) (lf 13892812828))) (node (node (node (lf 95117487743109) (lf 14362894422) (lf 95117487743109) (lf 95117487743109)) (lf 1342130966160048171) (lf 6241755205) (lf 141304358887647)) (node (lf 46731190542357) (lf 35737416572945) (lf 52232641470487) (lf 3244349)) (node (lf 14698111123) (lf 105565532897432) (lf 140202833862871) (lf 12886007872)) (node (lf 123705863954589) (lf 141300197695665) (lf 17114718443) (lf 14227767336))))) (node (node (node (node (node (lf 286725) (lf 17046683688) (lf 286725) (lf 286725)) (lf 123705863938201) (lf 1153027620231119008) (lf 62129856946257)) (node (node (lf 112711552966797) (lf 983107) (lf 112711552966797) (lf 112711552966797)) (lf 11611234467) (lf 15906480325) (lf 141304358772929)) (node (lf 46731190509573) (lf 91882494649641645491191824) (lf 531476438915268630) (lf 3244351)) (node (lf 18143888187405) (lf 104465551409306) (lf 140202699579551) (lf 589831))) (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 11953832472922519257092) (lf 811091)) (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 97318390292645) (lf 62128917192781) (lf 3211529)) (node (lf 84023517438318590189256710) (lf 12148170899) (lf 123709622493337) (lf 3293515)) (node (lf 1302559) (lf 11658630518499183001628) (lf 1013431976446263456) (lf 17046757502))) (node (node (node (lf 73735) (lf 12214460470) (lf 73735) (lf 73735)) (lf 99517413499043) (lf 360328107062231048) (lf 2089207)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 7449485359) (lf 5839151123) (lf 3326229)) (node (lf 13745439023113) (lf 12349513906) (lf 6510321755) (lf 3228003)) (node (lf 14966579355) (lf 106115691372719) (lf 1925227) (lf 10201530392))) (node (node (node (lf 40134926082057) (lf 12885819456) (lf 40134926082057) (lf 40134926082057)) (lf 819750800901554310) (lf 1925325) (lf 8188035132)) (node (lf 12013756563) (lf 26941189365801) (lf 46734747664404) (lf 3162407)) (node (lf 1269787) (lf 9076653869361651925158) (lf 69825498701915) (lf 10469212167)) (node (lf 53330676293661) (lf 35738356162593) (lf 13429734148749316948012) (lf 10469965852)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543273516) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677861009) (lf 1597507) (lf 62129789829200)) (node (node (lf 647185) (lf 647240) (lf 647185) (lf 647185)) (lf 15772016811) (lf 1695823) (lf 3162371)) (node (lf 83418980732527781374738436) (lf 97318457409680) (lf 122609976631495) (lf 3178821)) (node (lf 51131384602653) (lf 11946770586) (lf 9371950412022486253726) (lf 1695879))) (node (node (node (lf 2483200005) (lf 12080242740) (lf 2483200005) (lf 2483200005)) (lf 12013887651) (lf 13758931077) (lf 2023635)) (node (node (lf 1187857) (lf 983119) (lf 1187857) (lf 1187857)) (lf 130303739125925) (lf 62127843385361) (lf 3244301)) (node (lf 118207768879251) (lf 1466531) (lf 123159866671256) (lf 3244369)) (node (lf 2080595991) (lf 69823350956087) (lf 1153045214162190496) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 12148121765) (lf 647245) (lf 2023607)) (node (node (lf 14026940553) (lf 983152) (lf 14026940553) (lf 14026940553)) (lf 7449600047) (lf 14295916691) (lf 3244315)) (node (lf 13745371906056) (lf 1499191) (lf 53332555767885) (lf 3309933)) (node (lf 1318945) (lf 140200686117023) (lf 7449960547) (lf 98966515908636))) (node (node (node (lf 84122371432581) (lf 1597512) (lf 84122371432581) (lf 84122371432581)) (lf 26940786647049) (lf 1925315) (lf 69826975096895)) (node (lf 29138736029715) (lf 62126769446959) (lf 118761551708356) (lf 3244331)) (node (lf 10671595675) (lf 9076653868811560468630) (lf 69825364451415) (lf 11543085063)) (node (lf 53330676293649) (lf 35738289045536) (lf 1957999) (lf 12214255656)))) (node (node (node (node (lf 1597573) (lf 13892943916) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 811075) (lf 62129655382064)) (node (node (lf 647215) (lf 15033172040) (lf 647215) (lf 647215)) (lf 33538393350181) (lf 909391) (lf 3227907)) (node (lf 30238247673875) (lf 3691421747) (lf 8191327264458147414166) (lf 3211591)) (node (lf 3394471143134332141588) (lf 4362575925) (lf 53332555735073) (lf 14362402902))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 29139809902627) (lf 12027628456416746422278) (lf 2023543)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 792728653582860428) (lf 101553901350691461298487312) (lf 3244303)) (node (lf 118209782145171) (lf 33538661834773) (lf 6376087635) (lf 3277149)) (node (lf 6375858207) (lf 69823216672799) (lf 1613989) (lf 13087473688))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 876623) (lf 1007707)) (node (lf 7674638256168252833928) (lf 16040468655) (lf 8043744303020015894674) (lf 3211553)) (node (lf 119309428007063) (lf 279253416822489110) (lf 53332555702301) (lf 3309935)) (node (lf 35736342749209) (lf 17114325167) (lf 16040943787) (lf 13087506460))) (node (node (node (lf 9887797112474236461060) (lf 14227767363) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26391030841352) (lf 5436448837) (lf 572024230804963390)) (node (lf 46732801122323) (lf 35737416605713) (lf 14497259716) (lf 3309873)) (node (lf 14698127515) (lf 106115288703129) (lf 105785658228184424664121374) (lf 12214255623)) (node (lf 87046201075363972919820304) (lf 141300197744825) (lf 69826438324271) (lf 589864)))) (node (node (node (node (lf 1597587) (lf 11543642156) (lf 1597587) (lf 1597587)) (lf 3422855203) (lf 1613893) (lf 974899)) (node (node (lf 1433745) (lf 14227767375) (lf 1433745) (lf 1433745)) (lf 2213825486369090469900) (lf 1958095) (lf 3293443)) (node (lf 47832447000599) (lf 3691405331) (lf 9076798001593970114710) (lf 3162443)) (node (lf 10738704538) (lf 33538661785629) (lf 53332488618016) (lf 1106032))) (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 40136939708425) (lf 8523800663)) (node (node (lf 5436088337) (lf 139652204838996) (lf 5436088337) (lf 5436088337)) (lf 1062946280693858444) (lf 5839167571) (lf 3178773)) (node (lf 7896026205551489900678) (lf 29140413874196) (lf 14967070875) (lf 3277151)) (node (lf 12819112095) (lf 12953575607) (lf 1958055) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 13893107776) (lf 40134925950981) (lf 40134925950981)) (lf 10846928735012479320070) (lf 12175328519692063703106) (lf 8255152189)) (node (lf 3422740499) (lf 12819226791) (lf 46734814781461) (lf 3178789)) (node (lf 972865490711134344) (lf 531458844581478422) (lf 6241755165) (lf 3187075)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 7315742765) (lf 116558702215196))) (node (node (node (lf 95118293082253) (lf 15033172035) (lf 95118293082253) (lf 95118293082253)) (lf 1342130966160039970) (lf 7315497029) (lf 1153061708850118878)) (node (lf 29138736029701) (lf 62126769446953) (lf 52232641372183) (lf 3277117)) (node (lf 981871590655615122) (lf 105565532881048) (lf 123710025162911) (lf 548871)) (node (lf 106113677910169) (lf 141300197695649) (lf 16040943791) (lf 14362001448))))) (node (node (node (node (node (lf 548869) (lf 98967589650476) (lf 548869) (lf 548869)) (lf 106113677893777) (lf 1153027620231053472) (lf 62129856946225)) (node (node (lf 918820095555379332) (lf 1597560) (lf 918820095555379332) (lf 918820095555379332)) (lf 129204227498147) (lf 13758931085) (lf 17249059040)) (node (lf 46732801187861) (lf 106114751783085) (lf 119311441748167) (lf 3277119)) (node (lf 33537319477269) (lf 12752142506) (lf 8265145767599913156766) (lf 1105992))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 11953868503918561476612) (lf 811059)) (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 97318390292621) (lf 53331750395921) (lf 3227913)) (node (lf 84023517546408279781031942) (lf 1499315) (lf 123159866687700) (lf 3342667)) (node (lf 2214846487) (lf 1564735) (lf 1153045214564909216) (lf 85772107743256))) (node (node (node (lf 188423) (lf 13893025846) (lf 188423) (lf 188423)) (lf 11611185315) (lf 40136872591368) (lf 17114783959)) (node (node (lf 11879456909) (lf 15033303136) (lf 11879456909) (lf 11879456909)) (lf 4228243499) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 18143619768329) (lf 101167217918116) (lf 53332555816989) (lf 3309923)) (node (lf 12819095703) (lf 106115691372703) (lf 7449976939) (lf 139648178307096))) (node (node (node (lf 79790579942186610048679940) (lf 12885884992) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 26940786663461) (lf 1794255) (lf 7248511036)) (node (lf 14161240211) (lf 35737416622125) (lf 414377900465750036) (lf 3211559)) (node (lf 1270064574955225115) (lf 9076653869361651925142) (lf 69825498701911) (lf 10470088732)) (node (lf 35736342700049) (lf 35738221944865) (lf 15906726061) (lf 139648446742556)))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 565315) (lf 62129789829168)) (node (node (lf 253959) (lf 1695816) (lf 253959) (lf 253959)) (lf 15771984035) (lf 663631) (lf 3187075)) (node (lf 83418980840616371454885892) (lf 105564995960976) (lf 122609976631447) (lf 3195205)) (node (lf 33537050976269) (lf 104465551409306) (lf 1843297) (lf 14227767303))) (node (node (node (lf 4630683653) (lf 13893009460) (lf 4630683653) (lf 4630683653)) (lf 801734203301724323) (lf 14295801989) (lf 2023603)) (node (node (lf 1140957193) (lf 1695864) (lf 1140957193) (lf 1140957193)) (lf 130303739125901) (lf 62128917192721) (lf 3326221)) (node (lf 100615985504407) (lf 1466515) (lf 1794139) (lf 3342673)) (node (lf 6375596059) (lf 69823350956079) (lf 7181459491) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 12214730806) (lf 1237127) (lf 1237127)) (lf 11611185285) (lf 745549) (lf 16577650871)) (node (node (lf 11879587985) (lf 17046683760) (lf 11879587985) (lf 11879587985)) (lf 11879702699) (lf 14698602707) (lf 3277083)) (node (lf 17593863946248) (lf 34638307680279) (lf 6510321749) (lf 3211631)) (node (lf 18144022470681) (lf 12819292335) (lf 7449960491) (lf 100066027552796))) (node (node (node (lf 79174032212100) (lf 1695811) (lf 79174032212100) (lf 79174032212100)) (lf 216195324652584968) (lf 1925339) (lf 69826438225983)) (node (lf 46730922074131) (lf 35737416605737) (lf 14497259730) (lf 3309867)) (node (lf 120407194837147) (lf 106115288719541) (lf 69825364451359) (lf 11543830572)) (node (lf 87045020344130017658339344) (lf 35738154827808) (lf 69826572574827) (lf 12885426216)))) (node (node (node (node (lf 1204359) (lf 116559775957036) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 1614019) (lf 1007735)) (node (node (lf 9961593105864873607174) (lf 917576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416805) (lf 1712335) (lf 3252619)) (node (lf 47830433718291) (lf 3557187619) (lf 9076798002144061571222) (lf 3227975)) (node (lf 3394471143134332141580) (lf 35738221912093) (lf 53332622934096) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 12080513076) (lf 11074084997) (lf 11074084997)) (lf 29140078338083) (lf 12027664488512300269574) (lf 8523817079)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907620) (lf 123709085556881) (lf 3260687)) (node (lf 118209782210711) (lf 33538661720085) (lf 8255168603) (lf 3162463)) (node (lf 3468267126628559306774) (lf 11732417495893667069982) (lf 15839297700) (lf 10201137176))) (node (node (node (lf 22541129293829) (lf 13087801408) (lf 22541129293829) (lf 22541129293829)) (lf 30239321546787) (lf 745539) (lf 8523833451)) (node (lf 1204243) (lf 11745452199) (lf 1744981) (lf 3244321)) (node (lf 119309428072601) (lf 531458844581576742) (lf 6510321693) (lf 3342703)) (node (lf 53328528793625) (lf 17114325151) (lf 130857723322538) (lf 10469572636))) (node (node (node (lf 9887797121271134789636) (lf 14228676692) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26391030824968) (lf 6241787981) (lf 572024230268092478)) (node (lf 15944596496389) (lf 62126769446957) (lf 1761367) (lf 3178813)) (node (lf 10671579283) (lf 105565532897460) (lf 105785658223678075989245982) (lf 12214919222)) (node (lf 88521357631641) (lf 141300197744817) (lf 13503521126143666798638) (lf 647208)))) (node (node (node (node (lf 1597603) (lf 11543707692) (lf 1597603) (lf 1597603)) (lf 6644080675) (lf 46734412161093) (lf 1007715)) (node (node (lf 1695889) (lf 14228774996) (lf 1695889) (lf 1695889)) (lf 3984766962290204688420) (lf 1712209) (lf 3326211)) (node (lf 47832446984211) (lf 12282405043) (lf 123709622509781) (lf 3195211)) (node (lf 87971467575436) (lf 4094074925) (lf 123710025179297) (lf 983047))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 44535120453641) (lf 8523800631)) (node (node (lf 5436219409) (lf 123159664394326) (lf 5436219409) (lf 5436219409)) (lf 1433647) (lf 6107603027) (lf 3195157)) (node (lf 7896026205551422750854) (lf 32988905898004) (lf 14698569883) (lf 3318163)) (node (lf 14966595743) (lf 12953575599) (lf 1630375) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 1695949) (lf 7315628093)) (node (lf 3025491222364862709779) (lf 16040583343) (lf 51132995510293) (lf 3195173)) (node (lf 972878685320454294) (lf 105015777091735) (lf 105180088500219139439820828) (lf 3219847)) (node (lf 53328528777241) (lf 1581121) (lf 7584194637) (lf 117658213859356))) (node (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 7315628109) (lf 1153061708850118846)) (node (lf 46730922074117) (lf 62125695639569) (lf 531476438915366982) (lf 3309885)) (node (lf 1286173) (lf 12819259547) (lf 140202833862815) (lf 1597447)) (node (lf 123708011454623) (lf 141300197630113) (lf 140203773485231) (lf 15033172008))))) (node (node (node (node (node (lf 286739) (lf 100067101294636) (lf 286739) (lf 286739)) (lf 123705863938193) (lf 9445602264933327044768) (lf 62129856716849)) (node (node (lf 918828891648401540) (lf 17046683715) (lf 918828891648401540) (lf 918828891648401540)) (lf 15772000427) (lf 15906480269) (lf 17249059008)) (node (lf 46732801122309) (lf 106114751766673) (lf 122610110881991) (lf 3326271)) (node (lf 51129505521685) (lf 12752142490) (lf 9371954918371161129118) (lf 1695751))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 12013838499) (lf 14295867589) (lf 679987)) (node (node (lf 1695919) (lf 917583) (lf 1695919) (lf 1695919)) (lf 130304007577771) (lf 62128917192777) (lf 3326217)) (node (lf 87421443301523) (lf 12282388643) (lf 119311374647448) (lf 3178833)) (node (lf 4228128799) (lf 35738356211759) (lf 1153045214564843680) (lf 10200875032))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 12148056227) (lf 43985364631560) (lf 17114783927)) (node (node (lf 10805715081) (lf 15033368672) (lf 10805715081) (lf 10805715081)) (lf 4228243495) (lf 14430150867) (lf 3227927)) (node (lf 18143619751945) (lf 12148162724) (lf 6241869909) (lf 3342691)) (node (lf 14966579351) (lf 140200686117047) (lf 7315742819) (lf 10469310492))) (node (node (node (lf 79791760533807327459983364) (lf 139650862661696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 1925327) (lf 2089087)) (node (lf 945853788618670227) (lf 35737416622121) (lf 50583239688212) (lf 3227943)) (node (lf 1270064574955216914) (lf 9076626847213796245654) (lf 53332690001951) (lf 327687)) (node (lf 53328528744465) (lf 35738289143856) (lf 15906480301) (lf 11543085096)))) (node (node (node (node (lf 1204357) (lf 11543314476) (lf 1204357) (lf 1204357)) (lf 123708011454609) (lf 581699) (lf 508967238280806448)) (node (node (lf 385031) (lf 14227767368) (lf 385031) (lf 385031)) (lf 1053937981860438178) (lf 647239) (lf 3195139)) (node (lf 1237015) (lf 105564995944592) (lf 122609976533143) (lf 3227973)) (node (lf 51131384569877) (lf 35738221977645) (lf 53332690051105) (lf 14228185172))) (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 954875284410613892) (lf 1728691)) (node (node (lf 2214731789) (lf 17046683727) (lf 2214731789) (lf 2214731789)) (lf 97318390243469) (lf 101553310987325458780586000) (lf 3162383)) (node (lf 118208171548823) (lf 1482805) (lf 6376104027) (lf 3342675)) (node (lf 4228112407) (lf 69823350956063) (lf 1594332548849745954) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 12214796342) (lf 1368199) (lf 1368199)) (lf 12148056197) (lf 876621) (lf 1040507)) (node (node (lf 14027071633) (lf 17046683768) (lf 14027071633) (lf 14027071633)) (lf 11879702695) (lf 14430134419) (lf 3326235)) (node (lf 17593863929864) (lf 30239992635415) (lf 53332555767837) (lf 3244399)) (node (lf 35736342749213) (lf 12819292319) (lf 16040960235) (lf 105563585773596))) (node (node (node (lf 83572078723204) (lf 1597519) (lf 83572078723204) (lf 83572078723204)) (lf 26391030841380) (lf 1053962173398220994) (lf 572024230805094494)) (node (lf 29139004465171) (lf 26941055115281) (lf 118761551708356) (lf 3326251)) (node (lf 10537361555) (lf 101717107974297) (lf 69825364418591) (lf 12080021511)) (node (lf 87046200935750735069642768) (lf 106115691389105) (lf 62129856929839) (lf 548904)))) (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 1630403) (lf 974947)) (node (node (lf 1187975) (lf 983112) (lf 1187975) (lf 1187975)) (lf 59927477755949) (lf 1695943) (lf 3260675)) (node (lf 30238650343447) (lf 3557187603) (lf 9076770979996205891734) (lf 3293511)) (node (lf 88521223397517) (lf 4362575917) (lf 53332622934048) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 12080578612) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 963883583311200390) (lf 8121147479)) (node (node (lf 5435957257) (lf 14227996756) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907596) (lf 114912791199888) (lf 3293455)) (node (lf 6715326495144419672198) (lf 32988906012708) (lf 6107586587) (lf 3211615)) (node (lf 10805829787) (lf 11732696719620923834398) (lf 2023663) (lf 10201194520))) (node (node (node (lf 22541666164741) (lf 12885491776) (lf 22541666164741) (lf 22541666164741)) (lf 30239724216359) (lf 876611) (lf 8523833435)) (node (lf 1543675923) (lf 12819226795) (lf 51132995625029) (lf 3277089)) (node (lf 119309428007049) (lf 531458844581576726) (lf 6241820749) (lf 3211639)) (node (lf 53330676293663) (lf 140200551833775) (lf 1941613) (lf 10469629980))) (node (node (node (lf 86321394720901) (lf 14362001475) (lf 86321394720901) (lf 86321394720901)) (lf 1400875) (lf 7315529805) (lf 572022031244836926)) (node (lf 29139004497941) (lf 62125695672337) (lf 52232641470535) (lf 3195197)) (node (lf 14698143899) (lf 101717040857240) (lf 140202833862875) (lf 12885426183)) (node (lf 106113677910173) (lf 106115288670369) (lf 13503584176538449985582) (lf 1695784)))) (node (node (node (node (lf 873787397950718084) (lf 139649520484396) (lf 873787397950718084) (lf 873787397950718084)) (lf 6644097059) (lf 42336097181701) (lf 1007699)) (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 3984766962290204688396) (lf 53331750395977) (lf 3350935)) (node (lf 47832447049751) (lf 1482931) (lf 119311441764505) (lf 3244363)) (node (lf 10537353356) (lf 4094074909) (lf 123709622460577) (lf 1106040))) (node (node (node (lf 882795696314450053) (lf 13087719478) (lf 882795696314450053) (lf 882795696314450053)) (lf 10773096719422698307588) (lf 44535120437257) (lf 7986667575)) (node (node (lf 2951695242168969035784) (lf 14362214486) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3288719399) (lf 5704933395) (lf 3227925)) (node (lf 1253401) (lf 101716973740197) (lf 122060489244826) (lf 3342687)) (node (lf 10671579287) (lf 12953575583) (lf 16040648871) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 117660629778496) (lf 40133852274697) (lf 40133852274697)) (lf 12282290339) (lf 1679555) (lf 8188166236)) (node (lf 10403111059) (lf 8781505959783715651750) (lf 50583239802948) (lf 3227941)) (node (lf 972878684850667656) (lf 100617327796375) (lf 1826911) (lf 10200743943)) (node (lf 35736342732817) (lf 35738356260913) (lf 7584194605) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 917571) (lf 95118293049477) (lf 95118293049477)) (lf 11745468587) (lf 14027432133) (lf 1153061708849987774)) (node (lf 46732801155093) (lf 62126769446929) (lf 531476438915366934) (lf 3326269)) (node (lf 33537319477275) (lf 12819194011) (lf 140202699612375) (lf 1105987)) (node (lf 88521223381137) (lf 869299194036617376) (lf 17114718383) (lf 917544))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a468c2f507cd 0xd5a469c5450ac2 0xea446ac4ff0c4e 0x140246bc11f0ace) (w 0x48246cc63f0236 0x1a3c363800b04aa 0x1ac435986910d2a 0x11ae235801e8d23)) (q (w 0x236e10381f90151 0x2376357875b0de1 0x1a4c46fc7590e3d 0x238e005845b11c3) (w 0x146a472c3130671 0x1a5434948e7899a 0x1d7435846958016 0x23a600580950d1e))) (q (q (w 0xfa2475c4d10c61 0x83c05448ed83d2 0x8dc19b48ef83fa 0x23ce2aa859691e3) (w 0x23d604a869f0d71 0x1ec15d48f78e32 0x1abc3ad86a091f3 0x198a47dc09500d2)) (q (w 0x132c27648fd8ab2 0x24062eb866091ff 0xfb2481c4c70a21 0x1924318490583b6) (w 0x24262658630920f 0x13c2485c0710575 0xc8c1a1490d885a 0x24462638516921f)))) (q (q (q (w 0xd8c1b381c50271 0x1ac43ae871c838b 0x5ea489c09508b6 0xdcc3f649158386) (w 0x246626580e6922f 0x246e3c7889d0151 0x139a43ac875003d 0x191428a491d8a9e)) (q (w 0x248625d84e2923f 0x13b2491c20d02b5 0xc841a049258992 0x24a61e08386924f) (w 0x2a2495c3c306c1 0x24be168892d8376 0xf0c1b4c62d06d1 0xefc054492b9256))) (q (q (w 0xf1c323867c9263 0x24d6189833a9267 0x198a2dfc5bf0d01 0x14fc23749378c3e) (w 0x24ee12183409273 0x2a249ec243068d 0xcac00f493f85ae 0xeec1b24941865a)) (q (w 0x25162a6859a9287 0xa6c15085c904f5 0x17261e8836484f7 0xe1c1c581bb127d) (w 0x19ca4a3c1b7127f 0xef449849498aca 0x116c34f87249263 0x252e101815a8d3f))))) (q (q (q (q (w 0xe1a4a6c4c709d9 0xa0c1c5494f874a 0x254e0b580a892a3 0x25562bc86450cfd) (w 0x255e1e983d50151 0x20620e4c16b0391 0xf341c24959872e 0x257638e845a92b7)) (q (w 0x254a4afc16f1231 0x9fc4ad495384fe 0x5ac1e7838692b7 0x258e4ad80a912c3) (w 0x14524b2c6210cc5 0x80c43049678972 0x188433949698402 0x185433a496b8c36))) (q (q (w 0x189c27146758cee 0x25b607f86778672 0x25be22280b70881 0x161a4b8c4bb09fd) (w 0xfaa4b9c1c30a76 0x16d24bac0b50166 0x193c3304977882a 0x25ee3ae868e92f3)) (q (w 0x1a36346871b08b5 0x108c38d875b0e15 0x138426f845b020e 0x197c30f86530ca2) (w 0x33416980a88e37 0x25fe1d583e692fb 0x13c24c0c12d0151 0x109c27549838992)))) (q (q (q (w 0x934122801e930b 0x1a2c3ad86ba930f 0x2a235dc00b0216 0x1d443824989819a) (w 0x2541dc898b8d6a 0xc4c10d8240931b 0x263e18f83408437 0xe7419b499186e6)) (q (w 0xc941dd83869327 0x265e07f833c932b 0x2666022804706b1 0x52a4cdc4a7088d) (w 0x20c15d499d80c6 0x116c34c8720933f 0x9d2390c7330d33 0x109c2da47338472))) (q (q (w 0x268e24381a09343 0x16d24d2c1cb07d9 0xb841ff49a7890a 0x26ae07f833a9353) (w 0x26b6117841b0b69 0x138a4d7c1050671 0x20c0d049b181fe 0x26d6031814e9367)) (q (w 0x26d24dbc41b09cd 0x7a40a449b983ba 0x26f62c781489377 0x21424dfc71f08b5) (w 0x129c2cd49c18c72 0x271607c89b89387 0x9d24e3c2ed07d9 0x92c1a349c985da)))))) (q (q (q (q (q (w 0x273625d84e09397 0x39a4e7c1e307d9 0x1d6c35749d18256 0xae24e9c0950e4e) (w 0x1ac404a49d58106 0x276617a83ec93af 0x2524edc1dd0b35 0x13ec22348dd91ba)) (q (w 0xc1c18280a893bb 0x46c31f835693bf 0x278e129827293c3 0xcec4f2c62709c1) (w 0x27a62eb85b493cf 0x18c4f5c4a70891 0x45c08988e893db 0x27c6189899293df))) (q (q (w 0x13824f9c61f09c1 0x3fc0a749f58a9a 0x27e631784ee93ef 0xb6c49649fb868a) (w 0x111a496c36706ca 0xc4c1ac49fd8952 0x2806129836a93ff 0x116a501c31f068d)) (q (w 0x3dc0a74a058e4a 0x28261c98866940f 0x14a2505c5550cc5 0x283627884f3098e) (w 0x4144f2c9e50671 0x28463218630941f 0x52a352c7590d49 0x11cc38d4a138226)))) (q (q (q (w 0x28562a68613094e 0x7b250bc11b0295 0x20ea50cc0ff020a 0x1d643874a1b8236) (w 0x1d6c345800a943b 0x194c328845a943f 0x1ec0ff81a09443 0x289632786729447)) (q (w 0x289e260856109f9 0xa3a514c16f0335 0x157c28a4a2b8ba6 0x259419c4a2d821e) (w 0x28c60878514945f 0xce2519c64f0cc5 0x25944784a358c36 0x259419b4a37873a))) (q (q (w 0x28ee25386129473 0x137a51ec4bb0a01 0x29063318a3f8c3e 0x290e33285df0ffd) (w 0x2a2522c5df0cc9 0x23c21ebc3d707b2 0xf0c05443d98626 0x43c4b843c3878a)) (q (w 0x29260958514948f 0xe2a525c61f0cbd 0x1c243884a4d9282 0x2c23d869d0846) (w 0x41c19a82331482 0xbf40334a4f81e6 0x178c12a826f04e2 0x1a8c34587490016))))) (q (q (q (q (w 0x1c3c3ae875b0eb2 0x108c2e3870d0e16 0x1c3e26d847b0c52 0x10123a4c4bb09bd) (w 0xe7c5074a518782 0x28943d1893094a7 0x1ec0cc4a55874a 0x18dc31c884894af)) (q (w 0x296e4a982b694b3 0x197a4e0c6351381 0x297e15d8a5d8bae 0x298625682fd0c21) (w 0x293e19a8a4f0cc9 0x25235ac7510d69 0x298e1db898b9316 0x56a532c2e905fa))) (q (q (w 0x1d7436e4a6780a6 0x144c31585188dbb 0x14661cf89ae8a27 0x19f24d7c68314a1) (w 0x5bc4c34a698bf2 0x1abc3ad86d094d7 0x29be04a81ed14db 0x1702538c25713dd)) (q (w 0x9541104a738bd6 0x29de1bb83fe94eb 0x144a53cc6490b81 0x13f253dc7930abe) (w 0x9c253ec5950872 0x2c50c825500c2 0x1d643ae86930da6 0xcd422d871f0e3a)))) (q (q (q (w 0x3cc32f86630bb2 0x194420e869e9433 0x198c520869d0ca6 0x41c11983350016) (w 0x29b404a469f81e6 0x29fe2f5860a94db 0x252540c5e50571 0x95c280811f0d22)) (q (w 0x9d413780610876 0x273421080f3066a 0xc4c4cc84bb0e92 0x94c53c46918c72) (w 0x15bc2b589129507 0xbf4302866f150b 0xc4c4cc869105d2 0x12f44714a878c72))) (q (q (w 0x138411d8233097e 0x192428a4a8993ce 0x2a36321867e9517 0x174433e862d0709) (w 0x12f43144a8f8b9e 0x1c943a3845b0b5e 0x954005869d0e12 0x2a4e08288e49523)) (q (w 0xa0c00f4a95873e 0x2a6607f89e6952f 0x2a6e2ee85d91511 0x2a764fa861f0cbe) (w 0x273254fc0ff0671 0x193c32f4aa181fe 0x2a9614383849547 0x17e43404aa7864a))))))) (q (q (q (q (q (q (w 0x175c4c382b89553 0x2ab655188889557 0x2a8a557c5dd1511 0x1fdc07f8a9b9536) (w 0x21b445488b10f72 0x572558c48b0f0e 0x13c1b04ab3825a 0x144a55ac325009a)) (q (w 0xeec1ff4ab78262 0x191c1b54ab986e2 0x2aee026804f0f46 0xd9255ec39f0cc5) (w 0xd9255fc3250c96 0x206a09ac64d026a 0x118c1474ac18bb2 0x12744ee885e9587))) (q (q (w 0x157c2d285a70a42 0x6741bf82b293bb 0x99c26e8934958b 0x217c27d89dd0882) (w 0x169c290849d10ae 0x219c512855f0b4a 0xd541ab8a2312ae 0xc4c31c877910b6)) (q (w 0x25a443087ed074a 0x286442b4ac78a9a 0x180c544859b020e 0x197c2e288630bba) (w 0x289433885630ad2 0x288c4ab88670c9e 0x2164429877710c2 0xe9431c877910b6)))) (q (q (q (w 0x1a42564cac70fda 0x215c42f89dd04d2 0x28942af85a50a42 0x288c4ab88671466) (w 0x214c564835506ae 0x18e43bc885b10b2 0x1fb41d2813f0626 0x180c4314691958e)) (q (w 0x193c32f86710b36 0x25a40ff895710ce 0x1de442d86910396 0x1a4656383a50c72) (w 0x17d438e875d0e99 0x255c343471d88b6 0x1a443bc885b1446 0x474083800a8d23))) (q (q (w 0x1a4441d49dd939a 0xa9403f8a4c8d23 0x29360dd81c1033a 0x2b1e2f385e508dd) (w 0x8b2564ca230151 0x13440734acb850a 0x7c237816b024e 0xa0c14389410152)) (q (w 0xad44cf807f04fe 0x49e15d807b0576 0xaca535ca6b0335 0xe124a9c19d12a6) (w 0x1fc1568acd9282 0x29ac0938953159f 0x216c42a8a6b9446 0x296c0ce4ad18ef2))))) (q (q (q (q (w 0x1fc1548acc94b7 0x49e0938a2314b6 0xaca52dc2830709 0x2b4e0cb816f130e) (w 0x7d4054827f0712 0x216c42a8ad103fe 0x1c243a34ad18ef2 0x2b5600585af0d3a)) (q (w 0x2b3256bc25306b1 0x1c6a566c2a500fe 0x25144e184a31556 0xb34431838902de) (w 0x3340fa854d0152 0x214c0d081cb12d2 0x1de45688acd10b2 0x1a46348885510b6))) (q (q (w 0x1b9c005823b04b1 0x15c439c87590d26 0x96616482190a8e 0xad41bf82871271) (w 0x197c27085d70972 0x1c6c2a682588e37 0x193c3388a250abe 0x20c03d895710ce)) (q (w 0x45c089822f158a 0x27841aa8357126a 0x216442988550eee 0xc4c31c877910b6) (w 0x1c6e3d783a501fe 0x27dc49a82670fd9 0x3fc189863906aa 0xe943d7871b0396)))) (q (q (q (w 0x1ec06681a08e37 0x1c6c1688a4d0152 0x1c6e3bc885b10aa 0x250449cc16f070d) (w 0xaec141807f003e 0x292c4fa4a4d856a 0x9fc46d88610a9a 0x175c56782b30342)) (q (w 0x215449a822f149a 0x1ebc07f877910b6 0x216c42a8ac69497 0xe240b98ac69557) (w 0x2b1642d8855054e 0xae4563c27f0619 0x3fc49a822f158a 0x33442a8779159a))) (q (q (w 0x1c6c5258acd0342 0x1a443d7877910aa 0xe7c19c46919076 0x1f3a525c3130e37) (w 0x1a4641d8691152a 0x216c1e683cf1591 0x682562c6910ef2 0x2b145354ac9959e)) (q (w 0x29ae3bc885b10aa 0x1f3c529c55914a5 0x258a535ca6b158b 0xc943bc885b03fe) (w 0x29ae5358691158a 0x1b6a2dfc5bf06d5 0x2c11f868b0eb6 0x2b4603d81a08d17)))))) (q (q (q (q (q (w 0x216c1e683cf0152 0x28ba1e7c6910ef2 0x3fc56cc39f0ab2 0x2b765648a4c95b7) (w 0xaa423781730705 0x2a9c56e81a10106 0x2b6c3e783cf064a 0x1a443bc885b10aa)) (q (w 0x297a56eca6b0f5e 0x21842a68a99045e 0x2a446d864f0186 0x216c1e883cd10ce) (w 0x2b6c3e786910ef2 0x2b740dd8a6b0f5e 0xfc063896294bf 0x5bc237801f0906))) (q (q (w 0xacc141838702e6 0x2a641178a4d159e 0x2b743bc885b10aa 0x1f3c52f8aa7064a) (w 0x1a4453587af15b6 0x9fc5698382949b 0x29342a6886111b6 0x1de442d8855064a)) (q (w 0x2b6c3e78add0d22 0xe0e52f8a6b0f5e 0x2b12526c0c50341 0x2b340d043cf879e) (w 0x21543bc83cf0706 0x297e1928962879f 0x2b12535c2a70709 0x216c52f43cf879e)))) (q (q (q (w 0xf3c06686910ef2 0x33449743838706 0xe0e1c18ac4819b 0x24c21e7c54d13cd) (w 0xc4c1aa46919446 0x28660838a18925f 0x25da348c6910705 0x17ac16f4977845e)) (q (w 0xd543388ac584a6 0x1a443428404959b 0x153432f4acf8706 0x2b6e2af868095a7) (w 0x21ac25385ff0b2a 0x2a456ec62d1102 0x66c156816b070a 0x2b2443e854d0342))) (q (q (w 0x2b741c24adf9446 0x66c0b580a904fe 0x49c43e854d1446 0x2b3e3488acf15be) (w 0x1404359811d0d29 0x2b762558439012a 0x184c2f682fd1225 0x2b744904adf8c16)) (q (w 0x148443588790976 0x145a56ec86f0816 0x94c3248359021e 0x162c33785eb05be) (w 0x127456e85a30abe 0xaf456683b315be 0xab41c4816b0152 0x8bc11d823312a6))))) (q (q (q (q (w 0xc4c4cc85d7126a 0x11a420b840b0832 0x254e564888910de 0x1a4c22d85ad0015) (w 0x1acc38487590e4a 0x2dc13a45ad8d72 0x1ae62d6809505fa 0xaf456683b315be)) (q (w 0x18a4156816b0152 0xcd426c81a10336 0x25e44a9810701e6 0x220444487f10c9e) (w 0x2664564840b10de 0x155c2a385d70626 0x2b7641f8ac892a7 0x2b7456489531559))) (q (q (w 0x254e2eb89c11446 0x136456f86b90c51 0x193c2a385570cba 0x19bc56283588d73) (w 0x168c0ad855f021e 0x12dc03688790a42 0x4c22f813f150e 0x1fc4440886f0816)) (q (w 0x9e453a4aad8626 0x1c2434986ef0016 0x116c38f87250eb2 0x1c3c26f8623097a) (w 0x197c2ee85d9155a 0x102c09f83370d72 0x3cc083886f0efa 0x2b341d982bd126a)))) (q (q (q (w 0xc4c32788810fe2 0x66c0b580a904fe 0x20fc4448a2312ee 0x27041488953024e) (w 0xd5c0d88a24824f 0x104c31449538766 0x2b3c341812692ef 0x49e1c18691080a)) (q (w 0x49a348c64b0c61 0x2282093c3831572 0x94c5128a790aca 0xe941e083551162) (w 0x2a5a53ac4970936 0x66c1c2807f02de 0x1a14340862d0342 0x126c4528a75080a))) (q (q (w 0xc4c31c88710932 0x2a5e2ab845a94eb 0x1d6434e871f13ba 0x16bc3a387430e12) (w 0x19c412a856b0bda 0x122c1aa8357144a 0x18a4454886d0f0e 0x12ec18986390c9e)) (q (w 0x108401849dd8fee 0xc6083823b00b6 0x12ac08e85ad0129 0x155c1298adf06b2) (w 0xac4551822d0a8e 0xad22d6c6390bae 0xa0c01885ad130e 0x1fc0b78941003e)))))))) (q (q (q (q (q (q (q (w 0xec40d0819b00e2 0x254c31487f713ba 0x2234450864f0976 0x1a0c29088b11152) (w 0x126453a85a70b46 0x1e1c2458871092a 0xc6189863910da 0x49c0188ab91089)) (q (w 0x2b4449840318706 0xc41c1832f14ee 0x16b6347800a824f 0x106c4a0c9e915a5) (w 0x15344fa84e70c3e 0x9624eec22f130f 0xd5c51286710226 0xffc1d289e106aa))) (q (q (w 0x193c4a983771562 0x22942d386831162 0xc4c07f893513ba 0x21b442287b90c72) (w 0x126424a848b0f0e 0xc41c1832f024e 0x68403d8962824f 0xed212cc127064a)) (q (w 0x6cc17e83b59316 0x18a24b1c66f0c1a 0x2c2d7898b897e 0x1a4c19d823b0466) (w 0xbc13849dd8e86 0x26c4005825b00ae 0x27743138317062a 0x27a607f86930dce)))) (q (q (q (w 0x2a2253ac547152d 0x29d4273865f08f6 0x17c44f487590e3e 0x27a607f864f0bda) (w 0x19c430682e912c5 0xc5411d869492c7 0xcf438f8a77862e 0x2a2632e8a750672)) (q (w 0x27a44b185d9155e 0x2ab63238680952f 0x27a44b185d91511 0x193c31a88a91562) (w 0xeec3fb8aad1162 0x126c093834b0706 0x21b43c3848b0932 0xc412c87b901fe))) (q (q (w 0x49e2a68a9c8063 0x9e212cca9106a9 0x2c12a8221058a 0x1d6438486930dde) (w 0x12f422d871f0e4a 0x17ac34042798c46 0x299432286110d27 0x28642af85610fba)) (q (w 0x129c4e18595034e 0x96413c84df0e1e 0x197c19a85dd0bb2 0x153418987e50cc6) (w 0x1f5c09380f3020e 0x1bbe52987630fa2 0x28842fb84a30c15 0x1a7438487250eaa))))) (q (q (q (q (w 0x19441aa82550016 0x6cc0d385968e3f 0x2854174871f14ca 0x153430f84df0626) (w 0xcdc34f8a4e8e3f 0x3cc377871f0cb2 0x15343e38127020e 0x29441e086830fbe)) (q (w 0x1f5c3f087e50626 0x294c3e687630fa2 0xc41c1813f0522 0x18e428c87cc8d3f) (w 0x25ec36246ef8c36 0x1ad404a471f8016 0x48c05a86c90d6b 0x25ee1ac826f04e2))) (q (q (w 0x17b44ee88df14e9 0xc4c327867111bf 0x17b417e860c93bb 0x1c943588a75012a) (w 0x1a7434787090eba 0x148408e87dc8d1f 0x157c13285a306b2 0x2c46f866f0c1a)) (q (w 0xec456f849d0d1e 0x151c2ab865d13ba 0x1f5c3e887630c9e 0x2a6c119823b0626) (w 0x49c19c89350fbe 0x294c3eb87d10ec6 0x9ba347c31312a6 0xcd435c82e904ae)))) (q (q (q (w 0x1ac607981070626 0x176400588e114e9 0x1ac419b89790466 0xc4c3eb87d10ec6) (w 0x2b52358c0f3020e 0x1c3c543897b04aa 0x9e41d8862909be 0xcd42ee85d904b2)) (q (w 0x3cc3588a331546 0x1f843e3868f020e 0x1f443eb831312a6 0xa4452987cd0ec6) (w 0x1a7c32786ef027e 0xe0c55c80310dde 0x12ec08d84fe84b3 0xd5c0558a7084f3))) (q (q (w 0x8cc1d2893106aa 0xddc3e383ff0476 0x1e9418980ff126a 0x1f343b187d10fae) (w 0x9641c1832f14a6 0x1f82347c0310dde 0x1d8c34187df024e 0x1f8234fc7d70fa2)) (q (w 0x1f443b1834b152e 0x193c3d280ff0fae 0x3fc34f87e50c6a 0x96401887a50f8e) (w 0x1a3c1c183bb080a 0x294c3ec425994a6 0x1692018c03104b2 0x198a12cc6830af2)))))) (q (q (q (q (q (w 0x12644b9438393e6 0x1a7e16c8a2a8d1f 0x10da037c04b00dd 0x12642c44437882e) (w 0x161624c85848b13 0x18022c5c4990b15 0x106426946018936 0x161e24c858689a7)) (q (w 0x4ea131c04f04c5 0x13409b413b809a 0x4f6026813c826f 0x12da09cc04d0271) (w 0x12c03644b7892a 0x10be20a842e80db 0x25f2358c3211275 0xf4455646b98936))) (q (q (w 0x48e02281228ddf 0x12ca092c0450249 0x123425744b3891a 0x10ce0248432895f) (w 0x19221ac0490869 0x10c03340658086 0x1a6021806880cf 0x15ca212c40d0849)) (q (w 0x12442b845738922 0x15d624885748ae3 0x17d22fbc4930bed 0x103421145f58926) (w 0x12c624684b08847 0x1312209c4130b5d 0x11409044c58822 0x96e023825a8243)))) (q (q (q (w 0x256a2d7c3211279 0x10c47d470f864a 0x237e05289468e4b 0x235a38ec4930e39) (w 0x1144f748d78c7e 0x23ee17d8a6491c3 0x2a34ec69d0015 0x1a6c00546978d2e)) (q (w 0x1a6e35980948017 0x252357c6af0129 0x1c8c22d40958d6e 0x131639784c488b7) (w 0x104a359c7410825 0x1d0c20946b78e8e 0x104e3a284128e47 0x1cd2320c7570c81))) (q (q (w 0x1d6c371472f8eb6 0x1abe3ad86ae8dc7 0x1bda35ec75d0d79 0x1d7438646f78eba) (w 0x1cc63ae87308e1b 0x25722d6c75d0b59 0x1d7435947358eba 0x1c563ac87148d67)) (q (w 0x1b1a35fc7590d7d 0x1d6436f46c78eb2 0x1b9e3ac86e68dbf 0x1a5a391c7590e45) (w 0x1cf438b46978ea2 0x2e39e800a8e2f 0x116a04ac73d0129 0x1c24353445b8e7a))))) (q (q (q (q (w 0x1ab638486ac8d4f 0x1b3a361c7090d85 0x1c2436c46cf8e12 0x1bfe38486fe8db3) (w 0x1a72383c7090e0d 0x105400f469d8e12 0x117e22f801e882b 0x7a20cc419003d)) (q (w 0x105c00f440b8816 0x11a6234801e882f 0x7a384c77d003d 0x21c400f473d90de) (w 0x1d0e435801e8e83 0x7a3a2c80d003d 0x222400f47478fe2 0x1d5e3e9801e8ea3))) (q (q (w 0x7a3acc879003d 0x215400f475b904e 0x1df641f801e8ebb 0x7a3e9c885003d) (w 0x21f400f47b38f66 0x7e440801e8fe3 0x11ba00dc01b08dd 0x7423740138026)) (q (w 0x11be3c0846e803b 0x10d2219c40f0865 0x123c2194435881e 0x10d624784348867) (w 0x10da3a0c78b0e81 0x1dfc2054437892e 0x105e02884168817 0x1cf2384c0410e11)))) (q (q (q (w 0x1e2c237473d8f12 0x1d0e3c2874288df 0x1d1a3a2c76d0e89 0x1e8c3a847478ed2) (w 0x1d5e3b287568ea3 0x21d23acc7930eb1 0x1dc43ad47658f1e 0x1d763bc875c8eb7)) (q (w 0x1f4a3bec7750ef9 0x1d843d947818f3e 0x1ece3cb87f08f1f 0x9e200fc79b003d) (w 0x27c46f42798c7e 0xa1c00d875c8fa7 0xa1c009885b0506 0xec04247f190b6))) (q (q (w 0xa0c3a080a8810b 0x1054278480d84fe 0x20fe317832b104f 0xf0445885651449) (w 0x6c3b24855874a 0x5e60bc846890d7 0x13c2437c31306ad 0xcac1c548718c5e)) (q (w 0x156c32889be90eb 0x21e633286610a92 0x24c4054816b0711 0x2206196891890fb) (w 0x21f2442c62d070d 0xe12444c305060e 0x13c246fc32507a2 0x1214278493b8906))))))) (q (q (q (q (q (q (w 0xc5418b8694927b 0x254e0b98994928f 0x256e15682ab007d 0x2576196832b08d1) (w 0x6a49cc32d1271 0x2afa4b9c32d154a 0xdc41ff89df025a 0x1cf4474497b8776)) (q (w 0x17e42ea497d8816 0x27a647a873e93bb 0x27be17585d91225 0x21ec451879511d1) (w 0x6fc06f813c942b 0x123c47b84349433 0x954118827091ef 0x28ae17886129443))) (q (q (w 0x2382527c42109cd 0x6c3c04a6584aa 0x157c33f4a71803a 0x29d64f08279074a) (w 0x165a543c73b0ae1 0x95c5324a898abe 0x21ae00e886a94cb 0x259a548c0631335)) (q (w 0x6c3ab49678abe 0x8bc1a34a97803a 0x6c00e87449537 0x2a962518912953b) (w 0x17d2556c4a10891 0x1d72557c0950ea6 0x2ac600e801b0026 0x7400d80130eb5)))) (q (q (q (w 0x2afe25f84e09573 0x37254ec0131539 0x2382562c4bf0226 0x2b260a7814900ba) (w 0x53a566c06304e9 0x244a567c05d03ce 0x29c256ec5630ad2 0x94c1384a718026)) (q (w 0x1a6c38a843295c3 0x252631d894895c7 0x2b9620d84310881 0x2b72573c5ed0e69) (w 0x169a574c4a9093e 0x17ac3064aeb893a 0x3e42a784e095db 0x2bc60f483ea95df))) (q (q (w 0x6c3be4af385f6 0x2bd6422801d0026 0x1a6a55cc82d1571 0x2b3257bc3ad075e) (w 0x10c0a54af9846e 0x4c54b4afb808a 0x2ac642d8ab0952f 0x2bf6129810f06d5)) (q (w 0x102420183c513bd 0x2c0611b899695ff 0x2c0e1d285eb0cf9 0x2302435c01310d5) (w 0x92c1a04b058c76 0xfb2584c36d160f 0x15042704b0b85f6 0x181c33a4b0d897a))))) (q (q (q (q (w 0x7a41f64b0f8b32 0x29fa589c2fb1623 0x6c3a34a7f8bae 0xd2258ac013003a) (w 0x1fdc58a4b178492 0x2c662c6852a962b 0x2b9a58dc5f10ce1 0x2b9e309860d0946)) (q (w 0x19ba4bbc41112ed 0x9ca58ec4930922 0x29b40f94b1f84b6 0x69c0d486729643) (w 0x1c7e38f81249647 0x12f42a085630a71 0x2c9e2b28124964b 0x2ca625e852f09c1))) (q (q (w 0x2cae17c81e507d5 0x2cb61f582fb1069 0x2cbe208840d09c5 0x2cc602b825b04e1) (w 0x1382599cb290ae1 0x11e42714b358316 0x152c2ca4b3789c2 0x129c2114b398946)) (q (w 0xbc13a4b3b8c22 0xb243084b3d80ae 0xba403184a704e6 0x2d063858422967f) (w 0x16625a1c47b09cd 0x18c25a2c48d0922 0x7a45a24b478832 0x2d2e17d83ea9693)))) (q (q (q (w 0x53a5a6ca1d0845 0x1c442114b4f80ae 0x1234249861096a3 0x2d560f2814e96a7) (w 0xd1c1a4831d06f1 0x2d661b6834296af 0x10c0a64b5b863a 0x15042cb4b5d808a)) (q (w 0x2d86031827096bf 0x1a544eb85ef137d 0x941394b638b5a 0x12b44eb4b6584de) (w 0x166a573c61315ce 0x1745aa4b6783c2 0x2da634a8af696ab 0x2da2500c3a51401))) (q (q (w 0x2da618a83170476 0xd025b5c1af0291 0x26fa5b6c31d06da 0x50c1394b6f928e) (w 0x2dc612a831906b2 0x2dce1d983b113ad 0x2dd617882fb1011 0x10125bbc6391041)) (q (w 0x17413a4b7985c2 0x2df631b897096f7 0x74009801b003d 0x22744354b7f9152) (w 0x2e0607b833890d7 0x17da4e9c9d3095d 0x2bf41394b838e9a 0x17be2f7860c95fb)))))) (q (q (q (q (q (w 0x2e1613a821904e5 0x5325c3c07f007d 0x79434d4afd95fa 0x2e2e36d82409713) (w 0x2e361aa8a6506ad 0x8c45c7c25504dd 0x1cce02b87329723 0x1d1a5c9cb910d2a)) (q (w 0x202c4894b95848e 0x244a5cbc8110ed6 0x16d2597cafb165e 0x26de2eb865d136e) (w 0x2e6624684930c15 0x53c27380570845 0x26643b94b9b936a 0x2e7e59e8422973b))) (q (q (w 0x2e86208840d09bd 0x9c25d1c3230ef9 0x12442ca4ba58286 0x2ec3094ba7891a) (w 0x197a5d5c2fd1753 0x2ebe2ab8bad8bba 0x19c2390c7210ab9 0x8743144bb18bda)) (q (w 0xba412b8272843b 0x2ed603184449767 0x2ede0ea81170299 0xbe45dcc1e507d9) (w 0x1e5443d89129777 0x1e6443f8912977b 0x1e844438912977f 0x2f0e2f986709783)))) (q (q (q (w 0x178a5e2c4bd09bd 0xc0a2f1c45b0e96 0x8cc2d6474b8de6 0x2f2612f8362978f) (w 0x1ea25e5c24f0691 0xb2c4894bcd960e 0x2f4603f81a0979f 0x2f4e17383ad07cd)) (q (w 0x2f5625f831b0c51 0x244a5ebc54d1545 0x2c6e39a8b731636 0x28ca5ecc35104e5) (w 0x1f444894bdb8a9a 0x1ba412d4bdd8ec6 0x2f860238bdf812a 0x2f8e137825306c5))) (q (q (w 0x2e2a2f7c2e90bdd 0x26d25c5c275143e 0x96a5f2c99d034a 0x1b8e12086db0dc6) (w 0x18425f3c2c30e39 0xec2174be98bee 0xb24161826e97d7 0x1745d5814e97db)) (q (w 0x6940d8859697df 0x2fce1bc834897e3 0xe0a5fac55f1449 0x228c5de4bf78ab2) (w 0x2fe62a68662977b 0x165a5fdc5591465 0x15944fa84ff0282 0x2ff62a684bb0c76))))) (q (q (q (q (w 0x25125ffc5cb0c51 0x2412600c4ad03ce 0x93c3a24c0385f6 0xc8c190824b180b) (w 0x1982603c3430692 0x151c3314c098bbe 0x2c3420e89129817 0x15943374c0d89ce)) (q (w 0x17f433e4c0f8c76 0xc6418d85ac9823 0x46408a88e89827 0xc9c1948414822b) (w 0x3056146822c8233 0x305e26084c311c5 0x306618e836f06cd 0xd8c1b282611301))) (q (q (w 0x19c24c0c3710786 0xc944a14c1b8c42 0xc4c1d583569287 0x307e114828e983b) (w 0x307a52dc32b14b5 0x75c1f44c1f85aa 0x1052611c3a91843 0x148c2764c25885a)) (q (w 0x30a631784ec984f 0x27ec19183211849 0x9342354c25868a 0xbec5664c2b848a) (w 0x30be0ee8148985b 0x1842618c2f11599 0x1a743884c33894e 0x189c30c8b8c986b)))) (q (q (q (w 0x30e607b89b8986f 0x278461dc62709fd 0x12b45524c3d8236 0x13bc01b815e954b) (w 0x310632b8912987f 0xfaa621c4c709d5 0x13f2622c3ad05d6 0x19546204c478976)) (q (w 0x2a9423e85949883 0x17b432b891315ce 0x25240eb81eb0be2 0x19c2624c3eb0cea) (w 0x312e3038aa50caa 0xdaa626c4a70b31 0xc9c3258c4f84be 0x314e1cb83e698a3))) (q (q (w 0x28d262ac0d70241 0x7744794a3581fe 0xcf453b833898af 0x17c42f6891298b3) (w 0x3176328866098b7 0x317e17589ef1226 0x244a62ec5d918b9 0x2632630c3ad075e)) (q (w 0xfb41f382c703a6 0x2a7a631c2731776 0x3ac19c4c6592ca 0x275c34d85ad128e) (w 0x31a609c836a98cf 0xcf419b80fb128d 0x159c2b0891298d7 0x31be0e3813c98db))))))))) (q (q (q (q (q (q (q (q (w 0x31c617c81eb07d9 0xe9c639c1eb1225 0x31d61f383ed1846 0x31de1aa8265066d) (w 0x198423e8543137d 0x194c3314c798cc6 0xf9a63ec54318f7 0x244a63bc31318ee)) (q (w 0x304c1ac4c7f88e6 0x2f665ec814c9903 0x320e07680fd0b59 0x275a642c6270a01) (w 0x15342cb4c879826 0x4da645c1e91913 0x99c0a54c8d838e 0x95c12a88e884cf))) (q (q (w 0x5340d389e0991f 0x1cdc2b94c918236 0xbfc2ee89ee9927 0x325618989e093df) (w 0x24de2a6893713e9 0x325e32885db0cc1 0x326605b80b30b31 0x326e05a80b70c25)) (q (w 0x13fa64ec1f70151 0x81464e4c9f8c3e 0x32860778338993b 0xe44507c54f141d) (w 0x17fc1e4867c9947 0x26063258980994b 0x165253ec56114f9 0x166a653c5450ac6)))) (q (q (q (w 0x1982654c185031e 0x152463d4cab8c42 0x32963218ca498f7 0x15541cf80f7145d) (w 0x193428f8910995b 0x129c2ca4caf8262 0x15142b185969963 0x32ce4f9865e8a8b)) (q (w 0xcda133c26706b1 0x148409b4cb58626 0x15e4322851b0a22 0x7420c84170eb2) (w 0x239a65bc46f0036 0x1d6420b804d0c8a 0xdcc1a148e788d2 0x249a65dc3231973))) (q (q (w 0x121c4d34927848e 0xb5c16d822c934f 0x26260db898885b7 0x32f631a83ab0ce5) (w 0xf9a1b0c36906c1 0x32fe1c9836985f6 0xe1a3ecc7d9152d 0x193c5054a97863e)) (q (w 0x41407b87ba9983 0x331619384169987 0xd9a663c5591399 0x19fa664c32704be) (w 0x14742764ccb8aee 0x3ec02c814e999b 0x33460df8138999f 0x1392669c1e91369))))) (q (q (q (q (w 0x19ca272c411081a 0x18f45b989d70ad2 0x217417a881499ab 0x336634f868099af) (w 0x197c2ca8603181d 0x336e2a685650c9e 0x25e206fc0df19a1 0x15542cd4cd18bbe)) (q (w 0x13c1b34cdd83ba 0x1dc0cc4cdf809a 0x338e269863099c3 0x19ba672c3d10cf9) (w 0x1a3c28d4ce78c9e 0x33ae1c987ae99d3 0x5bc0cf4ced8f56 0x33c6254859899df))) (q (q (w 0x33ce25481eb0b35 0x33d626781330a35 0xd8a67bc62f0a21 0x14421b4cf9879a) (w 0x71666f81c4886f 0xd8a67dc64d01bd 0x1e0267ec3bb064a 0x2e43074cff8652)) (q (w 0x8941474d018176 0x2302681c3bd0716 0x12da682c8b9098e 0xe4c6324d0788fe) (w 0x18ac2764d098a9a 0x7400d87509a17 0x31c0364d0d9162 0x2f1a687c15d02be)))) (q (q (q (w 0x344619c83370202 0x1aea617c11b185d 0xa1c1c54d138046 0x17402b8c869a2b) (w 0x22c40098d0c9a2f 0x34660b787509a1b 0x346e0d0819b00fe 0x347601d80390b69)) (q (w 0x29c2042c4850109 0x204c54e4a71915a 0x33d63268cf4953b 0x1f4a685c5231a15) (w 0x133c4e847d38132 0x23de02488f693a3 0xd1a592c6571649 0xcac60a4d1f8646))) (q (q (w 0x20fe196883e982b 0x302a562c31b1589 0x337c4964c0b8ca6 0x2f763eb8bdc925b) (w 0x2f025dfc8a7177d 0x104460b4bc1915e 0x2b762488adc982f 0x2a124bec70912f9)) (q (w 0x11408a4a858922 0x30f631f8c3c822b 0x323a61bc411186d 0x18fc46a4c8f808e) (w 0x31b62488c6c91ab 0x316a552c48d1549 0x12445744c5b8926 0x345e0218d1695d3)))))) (q (q (q (q (q (w 0x29f2690c391139d 0x124c5b14a7d8982 0x13962728c0c96c7 0x2c6a56fcb9915bd) (w 0xbfc62f4b1b963a 0x258e58e8962981b 0xc3a624c5651891 0x3332184c3090136)) (q (w 0x3b4562430f898e 0x317e02f89fc958b 0x312a58dc63d1635 0x5cc29f4c4b891a) (w 0x34960b9819e9a47 0x7ba60ec63d1839 0xdc41b24a6d94da 0x8ec11986949a4f))) (q (q (w 0x34ae031814c9a53 0x31aa696c5510cc9 0x1b240924d2f8726 0x133c5244d318d6a) (w 0x34ce03b81a09493 0x17441c24d35840a 0x34e60b983869a6f 0x210269dc27f0565)) (q (w 0xa2c1c24d3d80c6 0x1740a64d3f877a 0x19ba6a1c1e71a83 0x2e8a6a2c6730596) (w 0x91c1a34ba38642 0x352614688749a8f 0xe226a5c42d10e1 0xf041c243bd877a)))) (q (q (q (w 0x353e06a869c9a9b 0x16b46a8c6e504b5 0x19bc30185949aa7 0x2b726aac6570ac6) (w 0x17c42cd859503ce 0x3b455f4d578c06 0x356e07f84e09ab3 0x25460b9895d12a1)) (q (w 0xd0a6aec101128d 0x30c0434d5f863e 0x27f26b0c19b033e 0x179c00e49fd80c2) (w 0xb7415885d49ac7 0x70452f83db05b6 0x74498895710ea 0x2544195808300f6))) (q (q (w 0xac614180170022 0x7a41f383930f55 0xb762f28d6285b7 0x252216dc2db07d5) (w 0xbec46243db8c9e 0x179c4d048758ffa 0xd7450c49a1848a 0x2a4064815b02c2)) (q (w 0x3260e080cd05a2 0x358e41a82fb0fd1 0x359612282dd0571 0x296a6b3c39312f1) (w 0xe4c41d42b18562 0xa0c1588d649ad3 0xac600b801112a2 0x19ca4a8c0ff0f85))))) (q (q (q (q (w 0xc44634a2d945a 0x151c5b14d659066 0xd6c30d835296c7 0x1f0468488c486a7) (w 0x66a1adc8b7106a 0x35ae00b80a902d6 0x80445285550fb1 0x1194233845d041a)) (q (w 0x35be37788449adb 0xf6a6b8c3a50d01 0xbcc4894d73874a 0x35de06b83589aeb) (w 0x35e612182490e81 0x125c24d8a8306a9 0x35ee031888c9507 0x33026bec2530b81))) (q (q (w 0xaa41c54d7f873e 0x360e2d984f09b03 0x2c426c2c1eb11e9 0xd740734d8785da) (w 0x280a1aec16f1272 0x33d44504d898496 0x362e112834699eb 0xad415d807f1019)) (q (w 0x93412287409b1b 0x364607b833c9b1f 0xd0a406c80d0715 0x365618e8d9386de) (w 0x35c26cbc2370679 0xd126b8c4990936 0x265a6ccc31d06de 0xe845194a7794ee)))) (q (q (q (w 0x7745034d9b8aaa 0x2a0c4f088a0940f 0x367e11482629b3b 0x126c19582630b81) (w 0x26fa6d0c497014e 0x7a46264da39a52 0x35c63218d709b4b 0xce26d3cbd10e81)) (q (w 0x61459a4da981e6 0x35766ae833c966b 0xffa6d5cd79068d 0xd826d6c3710402) (w 0x19a67dc36319f6 0x287c25384ad0d42 0x1a865c8861304ea 0x29e26d7c31f1971))) (q (q (w 0xe1a6d8c4970936 0x88c1a34db39a06 0x36d60538db104c6 0x22841ed85a71149) (w 0x12641f983f11b6a 0xc7c1a183a5092a 0x36d61dd83c11162 0x36de4098d790569)) (q (w 0x76c3ec816f1b55 0x117462983eb1026 0xbec18f846508ce 0xe946da885b1152) (w 0xe646014dab8f72 0x8946bc828e9807 0xd1c6dac0a708ce 0x36e618f83851272))))))) (q (q (q (q (q (q (w 0x5ec00c8d89051d 0x29423383851b72 0x36ac18f8465014e 0x36e61ce8c089b57) (w 0x22c437789f11089 0x126c11b839d12f2 0x190c3404dbb8932 0x18e41898d9d074a)) (q (w 0x126424d86ef108a 0x72c0a64dbd915a 0x9a6170826907fe 0x19b423a8c1709fd) (w 0x9a430686130bda 0x228408d835904aa 0x98c3a080211b62 0xc4c6ce83a514b6))) (q (q (w 0x122c053884506ee 0x36ec40986350f0e 0x5bc6b3885b1546 0x22c44bc839f0fb2) (w 0x22b445487b91b7a 0x11942338dab105a 0x35ec138426988ba 0x36fe25c86309b63)) (q (w 0x94c6d883310c52 0x36c624b849b0b82 0x1a7447a811101b9 0x8cc19a86b717de) (w 0x22a443687870916 0xfa06ec6230c4a 0xb8402982bb0b62 0x36c406e826f04e2)))) (q (q (q (w 0x1fc32585c104a6 0x17c42f687410042 0xeec192896314b6 0x1f640b782690696) (w 0x359c4bc885b073e 0x117424d8dbb1026 0x1e1c24b846508ce 0x22c4327863502c6)) (q (w 0x22a46d5882d1b7a 0x23da06ec8ad0f72 0x19bc22381b3150a 0xba430286090ce2) (w 0x2234031827305fa 0x125c24d85c104a6 0x193c31a886d0f0e 0x17642ee88ad1162))) (q (q (w 0x323c1ac41119152 0x2ec1898d9d0766 0x53422480fb01d6 0x223408d80630296) (w 0x1924422841b1142 0x122c088864b0b6a 0x1ee4458863510da 0x36ac41685d7115a)) (q (w 0xe7c6c841118cce 0x8bc6c7816f0fb2 0x204c232846708ba 0x22c2134c8a90bbe) (w 0x1ee413481111b7a 0x363a088cdab105a 0x25e41cf87d902de 0x3744098dbd1162))))) (q (q (q (q (w 0x36ac41681111b76 0x1ee4232846708ba 0xd1c6da838481bb 0x36da088c31f02de) (w 0x216c18682fb18a6 0x17a445480a7013a 0xdfc1a38daf1af2 0x119c22e831f02de)) (q (w 0x442134c11101ba 0x22c2088c269074a 0x126c31a86391ade 0x97c6d342698932) (w 0xffc185864b06c6 0x29c04e820106e2 0xdfe192816f01ba 0x177c4098d8f1b19))) (q (q (w 0x216c1868d670bae 0x1e2c05380a5013a 0xeec1bf46259152 0x126c37788b10c4a) (w 0x444416816f0932 0x18961008bd086ff 0x3743128a5b0e81 0x296c6d3462582de)) (q (w 0x22a42ef8dba8e83 0x2fbc312881297df 0x1d02312c111105a 0xbec1c983ed0396) (w 0x22a40b7862510b6 0x4444168bef1026 0xc41fa85a68c4b 0x22942e08d0b113a)))) (q (q (q (w 0x216c450820110aa 0x24bc65f8a8304a6 0x2fbc4098625074a 0x20b41bf88450626) (w 0x125424c849b0222 0x374454878b092e 0x2272088c8ad04d2 0x15542ac88a5184e)) (q (w 0x17744df42699466 0xc4c19b8d2910f2 0x9a445886ef108a 0x126c1cf8c5d18f6) (w 0x21b43c3848b0932 0x119c3ec80dd1152 0x5ec07280d508ba 0x1992134c0a508ca))) (q (q (w 0xe8415083ed0312 0x2dd4117885b0bbe 0x272c1a38cbb1026 0x5ec1968269105a) (w 0x22a405281110fb2 0x119c232845d01ba 0x211431b8cf481bb 0x44624b84990c72)) (q (w 0x6262ee855b0cc9 0x24a41d2836910b5 0x25e4458832d070e 0xe1a134c8a901ba) (w 0xf9c1d280dd065a 0x251a150c8a905f6 0xcdc19e82750046 0x14bc30289bf1a52)))))) (q (q (q (q (q (w 0x1e1c24586730ce2 0x177462e80d510da 0x22c4519864f04d2 0x216c06e832d1252) (w 0x22b445481110542 0x44606e832d129e 0xcb408889cb1059 0x22a413485df1026)) (q (w 0x6641f8885a8223 0xa3c04383970712 0x11744e583431026 0x374053809d08ce) (w 0x4441918019001e 0x362440940a7905a 0x29c3ec83a104d3 0x444232846708ba))) (q (q (w 0x35ec0a640a7905a 0x153444e8919021e 0x35b410487b9114a 0x1f6406e819b0396) (w 0xcb41c9885b073e 0x119422e8111014e 0x270c44642a188ce 0x22a40e58209114a)) (q (w 0xa841cf87d90336 0x29c06e839310b6 0x119c232845d0222 0x44606e8994814f) (w 0x1a04150c3a5197d 0xc944a78cbe86ff 0x22a4088885b01ba 0xf9c1d28a9688bb)))) (q (q (q (w 0x44442d82fb01ba 0x117622e882d1152 0x204c232cd891059 0x216c22e83970726) (w 0x22146d041118222 0x117608880dd070e 0x954436878715a9 0x203224ac111108a)) (q (w 0x94c2e080210c5a 0x13e42f68629092a 0x193c3398671023a 0x2a0c43788b11142) (w 0x11741d283c106aa 0x27424d8bef1026 0x3743c58497014a 0x22b44548639014e))) (q (q (w 0x27608888450626 0x67a052c4130c51 0x274232445d80fe 0x274501882c88cb) (w 0x36d46818388892b 0x20b418f8465092a 0x29c06e8467013a 0x2ec3298912813b)) (q (w 0x19841d383a908ea 0x199430983ed18ba 0x122c2ef839718a6 0x444422886d0f0e) (w 0x22a404e885b05f6 0x35c445840a784d2 0x20b41c98cbf12fe 0x27442d82fb014e))))) (q (q (q (q (w 0x2764548111108a 0x34b2053c5dd0cc9 0x86447440dd8bba 0x9a605984488223) (w 0x319204ec09d0fed 0x3ec34e44658a9a 0x1a7438c446781d6 0x12562568b668917)) (q (w 0x7ac24bc2ff07d9 0x126e05b86108933 0xd9a0cac90b0329 0x18d44654625864a) (w 0x11d42cc474185f6 0x19ac1f547878b2e 0x18d446588971b4a 0x18c2335c74103d2))) (q (q (w 0xe4c51a4741864e 0x19ac18788c68f17 0x19ae31d86351182 0x18d4335878b1171) (w 0x20c10481a08cd7 0xeec553895314e2 0x1ee44fa88c68f73 0x18f442780ff0c32)) (q (w 0x18644fa47b98c6a 0x277a406c0ff0fef 0x2072409c781001a 0xe7c1ce87e30f72) (w 0x18d43358865146a 0x27415888128cd7 0x18d433588b88f73 0xec4d3842e8cd7)))) (q (q (q (w 0x20b62da82bb1027 0x264a422c4cd1a45 0xe7c5c04855846e 0xc94318485b8fc6) (w 0x213c446c63310db 0x19ac26a8d050c7a 0x1122335c6350c76 0x97c565489d8836)) (q (w 0x229616c86009143 0x2002454c41b09e5 0x1f3a335c6350cd6 0x13ca456c39f0726) (w 0xe7440448b18852 0x1a3c28a48e98726 0x24661ce881e9217 0x10d24a7c32b1421))) (q (q (w 0x464484448b8916 0x236e04e88da946b 0x24c2054c09d0151 0x27452f4931813a) (w 0x24fe04e893e94bf 0x24b2477c09d11dd 0x27452a492d813a 0x255e04e895694ab)) (q (w 0x3321ebc09d07ad 0x2741e140cd813a 0x25ee04e897a8787 0x21f200ec09d0039) (w 0x274444487d813a 0x277e04e89de9113 0x6a4b9c09d12e5 0x274009401b813a)))))))) (q (q (q (q (q (q (q (w 0x2a0e04e8afe8027 0x32724c0c09d1301 0x27465b4aff813a 0x262604e898896cf) (w 0x322158c09d0561 0x27416e40c9813a 0x27604e8d6a85bb 0xd6a5f7c6151415)) (q (w 0x309e09f832f1626 0x309e6138d090ff1 0x32762cd852f0ae9 0x144265bc8d90ae9) (w 0xcb43d94c8d991a 0x340e216875699eb 0x2c424e4c2371391 0xb046334d0b85ea))) (q (q (w 0x35b60d7814c9ad7 0xb9c11981af18cd 0xfb419b8bbb07d2 0x18c0a68ccf1412) (w 0x186c46481e91132 0x219c45788870f42 0xe4c19c4d6f8cd6 0x18dc18788c29ae3)) (q (w 0x35be3358d6f119e 0x200c6b7878b1175 0x29c26b7c66b10ce 0xcd46694d798992) (w 0x22fc17d8acd07da 0x21b2669c1e91122 0x217c41d8d7b898e 0x18e444687ea9b1b)))) (q (q (q (w 0x223631b87fb098e 0x8bc2da4d8f9002 0xe4c5894d918bae 0x33fa6d0c8cb1b3b) (w 0x36844324cff864e 0x21b46b44da1918e 0xca448687429b4b 0x11126d3c841064e)) (q (w 0x106c0d78dab91ee 0xb9c27883e9029a 0x18dc03183ed05f2 0x36c46d386309b63) (w 0x131c0f486390c66 0x18cc66984c71b4a 0x18cc6c686390c6e 0x22f2669c6390c6e))) (q (q (w 0x334c6c6c84b1af6 0x368431c86370c66 0xe4c6134cd39b1e 0x3fc4fa4c2799a6) (w 0x1864613885d1b43 0x3fc6b84c2799a6 0x309c45a88611b4b 0x2402613c61b19a6)) (q (w 0x3332669c3930c2a 0x333645c88c11a0a 0x10640e2c25f0389 0x33fc3188cdf0996) (w 0x333427a863f109e 0x4fc31985b5085a 0xbec0318275045e 0x232c66988b9112e))))) (q (q (q (q (w 0x309c09f832f06f6 0x21943c588651002 0x11c1638bde8f17 0x69c0a3823304e6) (w 0xfb419c8bbb066e 0xbec5a98393197e 0x2f7e3c586390c36 0x18dc45f830f116d)) (q (w 0x36943c58c2717be 0x22a42224bdf8c36 0x240c218885700c6 0x217c2bc86330a3a) (w 0xc942e449038c6e 0x18cc4ce810f0b93 0x3fc42b86391076 0xdec5ef890310ba))) (q (q (w 0x309c6b7813f065e 0x1e2c44689038f16 0x1e2c6d287f88f17 0x1e2e30d89030fda) (w 0x283427684271af1 0x6f40e1819a911b 0x11b42fc86810b0a 0x18cc50387e3111a)) (q (w 0x230431f884f078e 0x4fc294866b119e 0x1e2c44b88c700c6 0x129c44e8870911b) (w 0x18cc263863100c6 0x231c45c888d112e 0x18644638da11196 0x18dc6bd88c2911b)))) (q (q (q (w 0x23da44ec6331382 0x240e56789b503aa 0x129c224841b09e1 0x240c5484a0780c6) (w 0x22a42244903967e 0x22442948063094e 0x18dc3198d7b027e 0x21042638a069153)) (q (w 0x223431c88a914b2 0x18c4192884c9153 0x18dc31988bf098e 0x1052503c88d0c72) (w 0x109c237801b003a 0x22a45034a0d885a 0x18e431b86331b1a 0x18dc45f48a9911a))) (q (q (w 0x11ec2a8865e940f 0x10d4389870d084a 0x240c548844901f6 0x18544478063094e) (w 0x22a445a88b70c6e 0x27d446448a9911a 0x240e07f866b0c32 0x2aec0b589df1ac9)) (q (w 0x26d419289950396 0xf1c19c839d1032 0x186c3fb884b1126 0x18e41ee866b065e) (w 0x2234454890301fe 0x1c6c3ef47f78f16 0x22a407f87f71b42 0x1d6230cc6190c36)))))) (q (q (q (q (q (w 0x1fde009801b003a 0xf1c4998ccb0bf2 0x1a0c31b863314b2 0x19ac44e88ce911b) (w 0xc41838a5e913b 0xce43f289190412 0x227445d80ff0a32 0x27043d183dd0c36)) (q (w 0x18643c5866b119e 0x1c6e30d871a913b 0x10141b582e113c5 0x18c319899d021e) (w 0x18bc55d80a89153 0x240e2d584eb096a 0x2466054807d0341 0x13c459fc62f1576))) (q (q (w 0x29c4506885b0412 0x329433f85f90afa 0x22e4335861b1266 0x18fc42783c71996) (w 0x18c242dc6830c66 0xf1c1e5813701c2 0x15e448f868312aa 0x23046828bdf8a3a)) (q (w 0x4fc31988b910b6 0x12d429385aa90b7 0x17e447780a914e2 0x19fc33e857d194a) (w 0x4fc31989551996 0x1e7c42d84d50d06 0x1e2c30c889d0782 0x18bc55d88ee90b7)))) (q (q (q (w 0x22a2481c4eb1206 0x1f72454ca59064a 0x22a407b84f1167e 0x109c481859d1122) (w 0x2234459857d0bfe 0x255433f867d14b2 0x18dc341866b0c66 0x211c2638bde911b)) (q (w 0x18cc44683c714b2 0x205a446c639027e 0xe742028abb13be 0x15f41048339064a) (w 0x255433f8a590fba 0x1a0c335861b0c66 0x223407f871b0c6e 0x1e2c30c889d10b6))) (q (q (w 0x18663c5889d0782 0x363a38dc6331af5 0x20343fe485b8c32 0x216c3fc480d8c32) (w 0x2552406c619101a 0xf1c406885b8d06 0x18dc31c87fb0fd6 0x1e2c30c88011006)) (q (w 0xca466246198cd6 0x1e2e26786308cd7 0x67c0dc80c30429 0x33fc31842158336) (w 0xf44192836a901b 0x22761c9885c911b 0x962454c5f90b81 0x297a481c51d0412))))) (q (q (q (q (w 0x1f9440f8b3f9446 0x1e8c4338391071e 0x22e468284ec97bf 0x18ec519854d184f) (w 0x331646788c70726 0x331428f8bdb1171 0x18ec46086190f86 0x21941c988cf118e)) (q (w 0x333630d8336998b 0x25344604cd38726 0x11fc2da4d658c76 0x32c33084b70bae) (w 0x56c2d5847f8c2a 0x22e428c87e30406 0x1484098861b1aca 0x18643e1863b1182))) (q (q (w 0x1a1c669822f0726 0x33164328cc5119e 0x9b26b2c5c517cd 0x20ea500c3e71402) (w 0x213a6b7c8670c7a 0x331666288cf0c7a 0x2a26bcc2fb1865 0xd8c1b28261025a)) (q (w 0x5821ebccdf07ae 0x3cc5e34d8d80d6 0x186c19c83370056 0x363e349860e978f) (w 0x1e7c1c78b3f1039 0x2d1c12f88a89b43 0x18c426484cb14e2 0x1e7c216842719fe)))) (q (q (q (w 0x31745d789be9b4b 0x34a46058da78c2a 0x1a226d8c33901e6 0x36c46694db58b1a) (w 0x33346c886609b63 0x18cc1c984371b4a 0x186c6d84ccd8c2a 0xe4c3ce88831156)) (q (w 0x200466688b91196 0xe446d087e2999b 0x21946668cc49b23 0x3414216880c999b) (w 0x147c276480d9172 0x13d42a688b91a0a 0x203428f84ee9b43 0x2f1c27a88b91a0a))) (q (q (w 0x19043ce88830c66 0x36441a5866709ea 0x198a320c6190f86 0x18643e186151b42) (w 0x21943208cc4901b 0x1752320cccd1002 0x17ac6bc42298452 0x364630a8bf8999b)) (q (w 0x2a25b3c01316cd 0xbac1f34da583fe 0x6c3c74db1874e 0x36ee28f894c9b6f) (w 0x18fc46085211299 0x18643e18641109e 0x179c2f28a709b7b 0x58423f85a29b83))))))) (q (q (q (q (q (q (w 0x22e428c87e30406 0x15e41c9861b1b7a 0x18fc4608521198a 0x18643e18641109e) (w 0x11fe4328cd3045e 0x331633185471b4d 0x21921bfc5b906fd 0x20344604dbd8726)) (q (w 0x36f4320884f0c7e 0xcbc1ba847e901b 0x11fe320880d118e 0x2a2320c1311285) (w 0x574406c20b03f6 0xdc43cf836104c2 0x370e1b886409b7b 0x18f431d884f1182))) (q (q (w 0x1f0c23f8633119e 0x18546dc4dc58c32 0x16cc06082ba9b73 0x1b60ad84ef00da) (w 0x306216824d0b69 0x14542bf8dc100da 0x253c20a406d8a3e 0x253e09584ef085a)) (q (w 0xfe43cf863300da 0x22e428f8d0507f6 0xdc4427863f1182 0x18643e18db9103a) (w 0x1b623f8dc51196 0x1f8a217c9b3085d 0x341630d85191272 0x34141588bd10f01)))) (q (q (q (w 0xfcc4658db9103a 0x1b428c87e307f6 0xffa036c61b08fe 0x1e7c6dc881d13be) (w 0x11fc1e38dbd025a 0x18643e1863f109e 0x341621684ee87e7 0x82c1eb862f19fe)) (q (w 0x18643e1863307e6 0x18fc427806d1196 0x1e021f9cdc508fe 0x11fa5e4ccff1792) (w 0x18643e1879f12f6 0x36e440e863f109e 0x2a4130836099ff 0x33fc10581fb02a2))) (q (q (w 0x18fc42783c707e6 0x18643e1879f1182 0x1b423f8dc51196 0x253c0ae41519172) (w 0x1f0c263851f0f3e 0xfce6e2806d0c32 0x253e1008abd0fc5 0x18540a88da107e6)) (q (w 0x1a0c46386190f86 0x54645c847f1b8a 0x2a41af85ff0b81 0x4b4035843707ae) (w 0x36f40948bc902c2 0x18643e1879f0c66 0x230431f884f078e 0x1ee43f1435f88fe))))) (q (q (q (q (w 0xe741cf83ff103a 0x1354292835e87af 0xfce1e083d686bf 0x24e41eb85830391) (w 0x198c1cf87e30782 0x7262a6847f0c2a 0x4bc09583f30cc5 0x1f0c30a835f0392)) (q (w 0x5442a6806d0c32 0x11fc6e28683118e 0x18643e18615129e 0x1a0c46381510a9a) (w 0x213a036c47f1b8a 0x18cc23f863d1b86 0x18643e1863b1182 0x232c1ce8a4482a3))) (q (q (w 0xd7e3cf89df103a 0xdc4427863f184d 0xf5e23f86190f86 0x20744ef85830cfd) (w 0xd7a1f9c79f073a 0x25542c188c70a9a 0x233c03686330cfe 0x213c31f88c102a2)) (q (w 0x11fc30c87c306e2 0x1b41eb847f080a 0xfce1f9840487af 0x54446783c107ad) (w 0xfcc33143d788fe 0x233c03686150c66 0x1484463854d02a2 0x23041eb851f1172)))) (q (q (q (w 0x11fc1b8884f0c7e 0x233c1e086190f86 0x100a1ebc47f02a2 0x18fc427806d078e) (w 0x54446783d71182 0x23c4400463b88fe 0x57409789df103a 0x18643e1879f0c36)) (q (w 0x11fc1f983d7080e 0x1b40a888cf0c76 0x4bc1af43f38c66 0x22e4463854d0392) (w 0x1f0c1f9851f0a42 0x18ec0a888cf0c32 0xf5c23f806d080e 0x544467847f0782))) (q (q (w 0x724652880c8393 0x1e7c23f8151119e 0x1b603686190f86 0x16f41b58d050cd5) (w 0x54609884c7195e 0xce40798d291989 0x282466981511176 0x1e8430a861b0c66)) (q (w 0x230c43388af110e 0x18d430c87c50c6e 0x36420a8c06d1382 0x232403686351412) (w 0x54428f85211176 0x1f1431b88c31006 0x54603686350c32 0x18d44338a0906d1)))))) (q (q (q (q (q (w 0x1b431a880300da 0x18d44668151074a 0xdc44a1415180da 0x2704098863302a2) (w 0x18643e286371186 0x24aa0a8c06d0c6a 0x7261b8880d04c2 0x5cc009842b007d)) (q (w 0x1dc3d48aa7070e 0x1e3c117823700a6 0x97c13782730152 0x4d4099825304c2) (w 0xc942e48abb06c6 0xbec69087a507a2 0x1ef40a886350c66 0x186431c87ad0c6e))) (q (q (w 0x18643df87c100da 0x18dc4a687bc826b 0x18643dd806d0c32 0x2ec030844686bf) (w 0x1c4c369843503de 0x2f1c66183d7834e 0x1ed419c8b0b06d2 0x18dc3af87b10c36)) (q (w 0x4d42c6861900da 0xd7c67587c109aa 0x1864197837b0f5e 0x32fc5818c32826b) (w 0x22f417d86891122 0x18cc036863702a2 0x1b431b835f917e 0x32bc335863087e7)))) (q (q (q (w 0x266a23fc4c71a0a 0x56c165805311ee 0x75c0f583691866 0x22dc17d83ed0396) (w 0x211c0988637111e 0x22d444e806d0c72 0xfce09a83f3129a 0x217c41d847f10b9)) (q (w 0x18e431b863307e6 0x217a1f9c13500da 0xd7e036863706be 0x18ee03581ff02b5) (w 0xb1c6a8466b94be 0xda45e38b8504e6 0x2c2c0e5815b00a6 0x2314036863905f6))) (q (q (w 0xe4c6c8887b0f2a 0xfcc1af81350262 0x212c6b48d908f73 0xfcc03686390f72) (w 0xc9455d8b3e8f73 0x22b4474892b87a2 0x4d431c883b0c6a 0x21845fc806d02a2)) (q (w 0xfce30a83f30f72 0x16d42168a350eb1 0x22a42f2804f04be 0x1fdc2f385b48f73) (w 0xca4473494f941a 0x13246828631064e 0x205c3dc894f0aee 0x10dc669822f046e))))) (q (q (q (q (w 0x18dc52c81510c66 0x1a5466248e780da 0x8cc45f833901e6 0x227c3c88cd30476) (w 0x239c459839310ee 0x1b431b86150c36 0x18bc1e885be91cf 0x4c42dfc91f0a26)) (q (w 0x544473891f8af2 0x10d422249c18c66 0x198c029871909ba 0x80c07981610d3a) (w 0x211c28c87cd0672 0x8ec1198841129a 0x1dcc41e837519a6 0xcbc30a861b1382))) (q (q (w 0xfcc47383930c6e 0x239e0368639026a 0x239c42f891f1075 0x18dc319813507e6) (w 0x4d603681510c72 0x4141b48bc707ad 0xe4c45f8b0b0672 0x163429188b31122)) (q (w 0x1ef43c8887706be 0x18dc30c861b10be 0x244a1afc13500da 0x1c6c1af43d78932) (w 0x2f3a1f9c1350a56 0x12646bc8c5d03ae 0x22dc38dcb0b06d2 0x223c33185430aa2)))) (w 0x22d444d88730f1a 0x147c6c888e78c2a 0x4d41c983f306be 0x123f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(24,435807185773713841939580190773),(50,9740061028098951421956),(51,9740205143287027277828),(52,9740205152083120300036),(54,8054038581),(55,10201669764),(66,108312365498509),(74,14942214005766452543494),(78,783715956098834576),(82,122106009318114567425245218),(83,62128581615676),(84,95668115996806),(96,129756667682949),(100,65289890325938369132175494),(102,105015240040582),(110,62128917159996),(111,117658147291287),(136,12961311711839042777250506621497425924),(138,1764762774112797123438590556241924),(140,887309743919513732),(144,10256632915856673923090),(145,10256777031044749778962),(146,10256777044239291965458),(147,2292152471272811777832453694193670),(154,972883080614682665),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(168,17046626357),(188,986377389238960260),(196,62127574843421),(202,4787084473647715318661357548838938),(226,609131183648982553635614556306),(228,7121267459704650645638),(266,8265006122472333050007),(269,10773146265066383122436),(270,4501537023824492797987),(276,1071986469458206883),(300,9408852906269715472544),(301,1324087980348203042),(305,100067236438178),(307,292170473846228521325665894420),(308,360328106927726609),(316,423386199433338905),(317,737830399072475484677902450700),(336,860249655597244457),(344,11611168925),(365,6641512467009475428400),(366,130306759041187),(388,12886352044),(391,15101255893),(425,34088551759894),(429,8265096207109129633857),(430,7748465777506335826067),(431,963875881359941673),(432,855785096552431766),(436,508942496182009897),(447,631423777164700887072454909993),(449,50583239622676),(474,193137991266166129909121024006),(478,106114617524378),(481,869299743725060230),(487,436895896656183316),(491,1260136399559269744303328316889984885783248902),(492,270246217769132073),(493,69825498636350),(505,67706930272385840930267177),(517,89070240825411),(521,222108463161378),(522,887298196832829572),(523,109412279795844),(524,950348591616016516),(529,1459208065542299652),(530,1459212463857246212),(535,7822306791497936380036),(537,21878079559),(538,21878194247),(539,1753287),(557,14942340130748496445506),(558,95118293155973),(559,923326993851793540),(562,436895897126084633),(563,123615100264523036400721926),(564,986377388634980484),(565,1058434982672908420),(567,128657491853447),(575,9076770979996407095449),(581,25994524856629262324645892),(586,508960090381066257),(587,508942496047562769),(588,508960088569380881),(589,508967234253758473),(599,12396644407632368042000),(600,12396716465226405969936),(601,12396716473473078755344),(603,14027423888),(610,15052948535398095282194),(617,981902380739747986),(626,144295842330118957532808900163662967341062),(649,999917878962077846),(652,46732801359901),(674,572010485097168925),(696,12913153249393756520478),(697,12913288357932669026334),(698,12913288357382577635358),(706,1008928926708973726),(707,1144037465621479582),(708,1144037465621446814),(709,1144036915530088606),(726,14499438098204019703812),(727,12148121763),(735,77078097798434753948868758),(740,1148553157259223190),(753,277331515939624790701357154348),(759,508966138701799465),(762,1648379043718709294),(763,1648386740300103726),(768,139654017663150),(780,7986389017),(786,1107986675685179542),(797,7969700589106730508421),(800,9076766464300205662361),(821,534845411710812246808873451653),(826,69826371108926),(827,382843355748802580),(837,163421384845592134983488684036),(838,14352044320389790793794),(839,139653010940059),(840,14094360754),(841,1148553159809417327),(842,14647012050793696116740),(843,14794586003383372529668),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(847,131403183644834),(848,10323059685930748125403900486127811574508193628164),(850,3252489),(851,3350793),(854,3350797),(855,14351918195407746891782),(856,101167217877155),(857,216061149208610),(858,14794640053176776130566),(859,224307486416930),(860,1076457628526428294),(861,1703885825068828578298268649308164),(862,3219733),(863,3252501),(865,3350805),(867,3252503),(871,3350811),(876,3350817),(878,3219749),(879,3252517),(881,133713241975774694476219695108),(883,3252519),(887,140203706269879),(891,3219773),(895,3350845),(899,3350847),(900,89070240825351),(902,3219781),(903,12282355885),(906,3252551),(907,3318087),(909,153823748563323083537467233283931485052934),(910,33854018603825024037568558),(911,1744450650320982405170890815881220),(912,2150173130585465956269840052797468),(913,218260172464162),(914,193140408490553001469529890820),(919,3187039),(920,3219805),(921,216197523877076997),(922,14499618272979467206722),(926,89070240825423),(928,135254024577187),(929,89070240825416),(930,774708206148550700),(931,89070240825384),(932,50583374045252),(933,122105640140007374858846224),(936,1144003375592931454),(939,729668911339962396),(940,963859390498111574),(941,810737003167514676),(942,864780198695960640),(946,954852191243370580),(958,819744202422255670),(960,89070240825464),(963,53332622811168),(965,135254360080531),(967,729666712316706840),(985,1008895386771816544),(988,42374132420303195614416041677100974166),(1001,11946696863),(1004,1053962173263609884),(1016,8043699256026075586624),(1019,1053962173935091798),(1030,869290396399902854),(1033,116561454334093),(1043,7859258820392257634436),(1046,1062966072104558756),(1055,117110001942660),(1058,122060489285789),(1066,29140413947945),(1069,1148541614467588286),(1077,1053962173800874068),(1078,16510501047),(1079,531458844581601302),(1080,14295793843),(1082,123151745294385),(1084,14610307738023104053277),(1086,7121226932256075022470),(1088,117108324352147),(1090,16577446042),(1092,7121240444705097097350),(1094,1148553157191975062),(1102,954868679756455989),(1104,8670793971243444109475),(1106,139654017663147),(1108,1148553160681898150),(1110,105563585749045),(1112,118761551667333),(1128,508942496182009901),(1129,436899197472735261),(1130,423386197889835030),(1131,436896996973273119),(1132,391858252256043033),(1133,1013405584475791494),(1134,11252865191024542220294),(1135,17114259626),(1136,1582191373794443236556237485244420),(1137,2150158270771006118228631549427716),(1138,32989040254996),(1139,67707667853881026141454377),(1140,105564659490869),(1141,135254628515987),(1142,436884902144081945),(1143,1013416030708703366),(1144,270245118056177705),(1145,53332622442525),(1146,15089787958356128956422),(1147,387348603703902224),(1148,8707655931444088512657),(1149,311995044932295771764765736966),(1150,67075914039325),(1151,14497259667),(1152,15905800252),(1153,9408852905719825440925),(1154,292766964349378585),(1155,14430126258),(1156,135254225862803),(1157,628947897159993720095984803990),(1158,14295908485),(1159,12349513875),(1160,9076770979996407218326),(1161,2150158270771006118235229424582662),(1162,1004422574141300882),(1163,833265447134036008),(1164,7563948784527613337734),(1165,954858789118541908),(1166,436895897662758932),(1167,554655172791236178019222986793),(1168,47834460618772),(1169,8302007716801951219848),(1170,14698610901),(1171,12349513891),(1172,140200686010522),(1173,9408663731441973272702),(1174,74355727132375418508853392),(1175,531458844581601318),(1176,106115691053190),(1177,1153061708312879287),(1178,30240126828564),(1179,53332018692116),(1180,12751970451),(1181,130306423800013),(1182,117112082899085),(1183,801729254693929094),(1184,882795695106170965),(1185,1107991623554752662),(1186,53332018855968),(1187,14647012061241271173124),(1188,572024229395619902),(1189,8302007697010741919880),(1190,14497276117),(1191,70730204191759373941637206),(1192,684613119762669589),(1193,120409476751517),(1194,1153061707440644286),(1195,140200551514246),(1196,1008900880973963325),(1197,8744639491584524615813),(1198,120408536825988),(1199,959364587702108307),(1200,100617260621981),(1201,21103969179245190470663636960839802886),(1202,6174507059),(1203,9076770979992178516051),(1204,725165861937872960),(1205,69825297104947),(1206,382843355748802585),(1207,40136872591377),(1208,531476438915391510),(1209,981896881704902803),(1210,35738288791561),(1211,67078128689202),(1212,8523710524),(1213,7121267466302190198918),(1214,3286111874179291240596150509764612),(1215,571992890830938160),(1216,7121267469050499432582),(1217,14698586308),(1218,118761551708365),(1219,90166463733780),(1220,797232802361991302),(1221,4501537032622934736915),(1222,311984466277931287501548421126),(1223,12349513892),(1224,106115020128409),(1225,29140413947940),(1226,12953510042),(1227,382838957232390169),(1228,64874877435911),(1229,508960089106333704),(1230,328785314464317460),(1231,8707786537483153735837),(1232,117111747092643),(1233,130305886519453),(1234,88515048603696),(1235,13758660749),(1236,869299194036486193),(1237,382835108740366361),(1238,15838257189),(1239,1148541612991053984),(1240,382851052867067929),(1241,112711552991389),(1242,328785314934104084),(1243,738650267977228308),(1244,3578997135614385790996),(1245,436884899660742676),(1246,3579096243393221804052),(1247,14610298737421724516418),(1249,508960090381426720),(1250,3579051196402905620505),(1251,292766964148150304),(1252,292763115857453064),(1253,12148162733),(1254,50583374045204),(1255,436884902009765917),(1256,968371786755547283),(1257,1947311891813782304172406491709446),(1258,8707786535833684967581),(1259,14462598659850004201478),(1260,508942496047669280),(1261,436899746758762521),(1262,140203572158634),(1263,869292046472691846),(1264,391847256133091353),(1265,91812442480648),(1266,414377898989232148),(1267,414377898519330836),(1268,12949965645805820968966),(1269,508960089106317320),(1270,4169401049958951755801),(1271,2292182183344911901483935348277254),(1272,30240126902308),(1273,67626139820052),(1274,53332018872340),(1275,382835107532316680),(1276,118761551593651),(1277,7969952814327645249700),(1278,436889300727308305),(1279,531454996156563478),(1280,40877472992095622449657547859660406792),(1281,1482916),(1282,15053020595190753755202),(1283,117655865319536),(1284,1144019866924589109),(1285,67076719345693),(1286,128657491927237),(1287,436895897126084637),(1288,17114480818),(1289,247711724743057416),(1290,554626153516774707917492453380),(1291,391843405828882440),(1292,117659959255191),(1293,7084369427269700231191),(1294,3252549),(1295,14351864145614343290884),(1296,247722721268752392),(1297,95118293147793),(1298,69826907979838),(1299,531478088451285062),(1300,10738704531),(1301,508966136889843753),(1302,4990007617582793217391287194861591),(1303,50581561843732),(1304,9076798002144061571095),(1305,8523579452),(1307,50581092016169),(1308,50581561843748),(1309,508966138030923824),(1310,531472590490353686),(1311,67626139820100),(1312,50583239688252),(1313,50581561778216),(1314,62128581476397),(1315,680108421227929685),(1316,9076798002144061104275),(1317,30240126771220),(1318,97317517762705),(1319,414377899861377029),(1320,1153061705292841120),(1321,5704687645),(1322,9371815289185559822430),(1323,779210707002671249),(1324,117659958976631),(1325,12752101539),(1326,15905800284),(1327,824253850101874822),(1328,508967237542289425),(1329,311984466314865308045613858822),(1330,1582191373794258791633498526580740),(1331,972865490711134217),(1332,1153061708850094270),(1333,1067457577238274221),(1334,1947304454500553425822304321011718),(1335,1582186419313723367543556622385158),(1336,128657491853432),(1337,135253219131503),(1338,633902378211305077523855327257),(1339,8052327082405881544602838689325062),(1340,130856313733286),(1341,7969885235041178214486),(1342,35666890761363059643064389),(1343,131407545245776),(1344,1058441031597719692),(1345,77378373727311667429376134),(1346,2576128491667288936085706539925510),(1347,14757827656764711682078),(1348,122602056810528),(1349,999917878962176150),(1350,140754602934462),(1351,1153061708246114494),(1352,4169401049959085973529),(1353,382838957366747165),(1354,46732935602205),(1355,12752167066),(1356,414377898519330841),(1357,12148162597),(1358,1053962173263740972),(1359,382838957232504857),(1360,414379000178581529),(1361,8523710556),(1362,2292174757820739162940200003551238),(1363,129205368447149),(1364,1148553160682094782),(1365,1067472971340554304),(1366,508949093990039560),(1367,277332120402480537225142599686),(1368,1053962173263904832),(1369,7969822202790015131801),(1370,104465954168967),(1371,8191327264457341984921),(1372,1053962173263806516),(1373,855784546460819582),(1375,50583239294995),(1376,94565315731500),(1377,923333592666693794),(1378,382836206641291283),(1379,864788446845427856),(1380,12961311734124079252163651856108781572),(1381,8670771450496058425507),(1382,328789163828871193),(1383,436871705521192977),(1384,95118494507153),(1385,67077457846357),(1386,32040186972370535933067268),(1387,752166012648308758),(1388,46732801187860),(1389,1148553160883159135),(1390,2576128492272046993798200480104454),(1391,172882219932000291958871435740503964106758),(1392,91811972677640),(1393,23576710133412747406344198),(1394,109414628065353),(1395,172882219932017626141809767078320173989894),(1396,2576128492272047016320048250077190),(1397,1153045214564450385),(1398,131399223705648),(1399,436895898602283033),(1400,436884902143983641),(1401,4169401045560502591513),(1402,1053962173263822902),(1403,119688341966159519812812806),(1404,2693463351933144473625),(1405,1677885447),(1406,4989943235028162873250335076589576),(1407,869290396399935622),(1408,3136216737648344375321),(1410,117656267980919),(1411,101167217918125),(1412,869295345544609965),(1413,508942496047636512),(1414,53332421550100),(1415,38387564173825979718180896),(1416,436884902009765913),(1417,4169401045560368373785),(1418,128657491853352),(1419,101167217877125),(1420,119311239938145),(1421,172883715414947215111058485853499808677894),(1422,69827176611919),(1423,88858040206233278605443080),(1424,1947304459941199242945950717706246),(1425,572024230804463647),(1426,572010485097603098),(1427,688333048816540419273290604562),(1428,52232909922324),(1429,292768063391211537),(1430,6641120634599568121888),(1431,17614096571487847502423012084151386128),(1432,727925065295653521294035722245),(1433,105784551419031454325391380),(1434,382851052397142045),(1435,46734747738132),(1436,508960090515742797),(1437,802219301670051118574847000580),(1438,310774765319299077),(1439,824253850101948550),(1440,1747438441694011396),(1441,490942942623146004),(1442,6510207008),(1443,9076599814069012185220),(1444,53331616079897),(1445,508942496181854240),(1446,1787970838340345860),(1447,184665178586120197),(1448,1837510434241421316),(1449,7583948848),(1450,292756517445337105),(1451,105565264314520),(1452,106115154485426),(1453,12953510069),(1454,2147688455),(1455,436900847009046560),(1456,328785315336847385),(1457,1260143204541892748177337737138282786090696708),(1458,26391030841349),(1459,631420150498008126055739801686),(1460,172876403707595627457809703618777637322758),(1461,283744370790965268),(1462,106115154485412),(1463,2150158270771006118239079124484100),(1464,35665341036674993155678229),(1465,118479416146543790589607942),(1466,864785694038827049),(1467,819754096349077556),(1468,1153027620230922289),(1469,216195324518277137),(1470,544987237797502998),(1471,128657491853424),(1472,270245118056046617),(1473,1765480330611736622),(1474,26391030816776),(1475,7231902889800170012805),(1476,980472087565787576298069237766),(1477,10967185769380489306516867143272808452),(1478,19607695129203419520865495694713159684),(1479,247724370536202275),(1480,247724370804678691),(1481,8052280037359399938320097612021766),(1482,815242252062326824),(1483,425883413369146834369548369936),(1484,7584186447),(1485,802212953887066343250090729492),(1486,100063477383175),(1487,97925795618181276546441241),(1488,6174711875),(1489,819754649997312054),(1490,1512804170622910521365),(1491,6510313551),(1492,508966134742261777),(1493,508966134272499729),(1494,67077793349709),(1495,67077793292365),(1496,4686022498755535527998),(1497,508936997617082376),(1498,328801260268757017),(1499,436879402505281544),(1500,292766964349345809),(1501,292766963879583761),(1502,554629177676250378731163729936),(1503,33853834064318994309169168),(1504,628911625031406149845175746576),(1505,4686022498755132506159),(1506,50583642480708),(1507,973056839557686194383595315206),(1509,12349513861),(1510,6789217068524404834328),(1512,95118494507141),(1513,571992890830872617),(1514,4501537032622934777875),(1515,69826236915797),(1516,19042611016973841802141704),(1517,69825498619964),(1518,386269332112014665571836854288),(1519,76773873919496109966204981),(1520,23576045938032255156076560),(1521,609123930094064865852847890468),(1522,328785314866995220),(1523,33854018603825024037568561),(1524,110621361583210181670862894),(1525,116561924366477),(1526,61026049794084),(1527,65427451904029),(1528,53332488216599),(1529,864791196161310872),(1530,122604070289470),(1531,46733270949908),(1532,67076719550524),(1533,69824693108765),(1534,572010484829167641),(1535,4501537039771236974642),(1536,508960089911271441),(1537,508942494772469785),(1538,6678496064539347533868),(1539,12349513772),(1540,67077793087533),(1541,6107603004),(1542,18777171050467883509459415511735713798),(1543,572024230268117079),(1544,9445881518899972260015),(1545,14499438109751106387972),(1546,129203757678755),(1547,262469585527588075253608267780),(1548,9076622342513851834518),(1549,572022031244574771),(1550,571992890495377430),(1551,128654404575399),(1552,436884902144081951),(1553,436884902009823263),(1554,7969952807730374017158),(1556,14497259699),(1557,1058441031262027910),(1558,4169292959168036372505),(1559,3579060193705750372372),(1560,4169292948172920094745),(1561,508967237542551600),(1562,11990680904179520684036),(1563,205521622862499596563317391364),(1564,3578997142212260896793),(1565,531476438915112982),(1566,423386197889835033),(1567,65289853518022462789566597),(1568,2576170576490284032236265043787782),(1569,118761685950660),(1570,572019279445483552),(1571,531476438915391558),(1572,21103786585557416757035583448711299078),(1573,1416257952161194309489453994390389930370252806),(1574,508960090515644448),(1575,9076653868811560444054),(1576,104465886896278),(1577,35738289045549),(1578,10256632915856673923093),(1579,53332622417945),(1580,119988322837214792702394374),(1581,2576145827663652890332513010057222),(1582,7584178236),(1583,436889300727177233),(1584,21103644591356310488466182758950109190),(1585,20936923122511850815386239543933992966),(1586,414377898989232153),(1587,106179065827373837923690248959914928029700),(1588,4990002658265853808806547877462162),(1589,119988322837214792366891014),(1590,2150175607069896720337866078683142),(1591,1004420376862843026),(1592,436884902009708561),(1593,144295842289536806560234485344763241545734),(1594,144295842289536806560234485352461299482630),(1595,35665710034617308832768041),(1596,119688157624837165476757564),(1597,6107398173),(1598,6510305340),(1599,17614096561584326929975633642000613382),(1600,973056536625205464232729034756),(1601,118780098020886115820675078),(1602,531472589483565078),(1603,1582191373794627758042918418432004),(1604,53332622876704),(1605,436900846606229529),(1606,4990007617582793537179848369430674),(1607,1582191373794258791636246970105860),(1608,3209981194294838632456),(1609,14462814860124271362078),(1610,391847256133115929),(1611,7181140013),(1612,53332622319625),(1613,62129654865929),(1614,866596112242180292797012377630),(1615,554007631661555734),(1616,270245118056046611),(1617,436895897461628957),(1618,140754602696879),(1619,572010485097562141),(1620,436893148413927445),(1621,7248248883),(1622,53329870954521),(1623,968391031162069145),(1624,508960090515800137),(1625,59379802611732),(1626,32989040255012),(1627,7099155350883293563325179190558745),(1628,106115020243097),(1629,106115020038291),(1630,4686022500403527557175),(1631,508942496181952553),(1632,69825498415133),(1635,47834460299284),(1636,1107986675685154966),(1637,9445881518899301408958),(1638,8818052627322271965225),(1639,328791912003870725),(1640,69826572156973),(1642,7951019038277249810684646955024390),(1643,7822284272946888998961),(1644,77078097798420457411928226),(1645,572019281593294933),(1646,53331682893849),(1647,1107986675685277831),(1648,720662262378012805),(1649,9076779986645838872722),(1650,1153061708850118839),(1651,69826908110942),(1652,628947897159989213746773057686),(1653,864774695432921112),(1654,864790094702682136),(1655,10537296012),(1656,436900845800652817),(1657,436899746289295377),(1658,1008904733694394464),(1659,9076798002144061472947),(1660,9076626847213796319398),(1661,57430765657770610398552216),(1662,1107991623554752678),(1664,508967238280421393),(1665,7859200273597773004828),(1666,118761551708293),(1667,14027366544),(1668,436895897461628953),(1669,4169401045560368406553),(1670,1144042962843959422),(1671,972878684850667652),(1672,7971150400456135021101330576064518),(1673,1703885825068828578298268649332742),(1674,129204563058842),(1675,1582191373794627758048966672064521),(1676,9371675658906151977086),(1677,9371725201251167871102),(1678,15838847109),(1679,12148048019),(1680,436884901540003869),(1681,122060489244829),(1682,14698127500),(1683,74356059205296692592320662),(1684,119988322805682997972582406),(1685,328785314934104086),(1686,59380138090556),(1687,119988322859732790503743494),(1688,1744480360882367976155257424183302),(1689,87971467501701),(1690,106113409360005),(1691,130307900031154),(1692,120409275383965),(1693,792729753295814796),(1694,819684821747048457),(1695,129205569732783),(1696,184665178586136593),(1697,436871705521209361),(1698,572024230804963375),(1699,12148162723),(1700,15771918490),(1701,14295654533),(1702,140200686010538),(1703,15090098717725802151940),(1705,163424407381511107640194809860),(1706,38387748713332559537995867),(1707,172882219992894570350111999319061985173510),(1708,50583239335955),(1709,414377900465627161),(1710,982944340682463587316646780934),(1711,1507509),(1712,918828892520923268),(1713,98960409002033),(1714,33854018617335822919680049),(1715,69826236653621),(1716,864791188107345973),(1717,869818907756448972893133702926872613063016452),(1718,283744370790965256),(1719,1144019870683160640),(1720,35737685082132),(1721,105011884073047),(1722,144294678971646624732516993322805295824902),(1723,4353679326865300561939),(1724,4169459609948582846505),(1725,135254360367287),(1726,135255903748135),(1727,69825498357789),(1728,801735852501975181),(1729,14295908517),(1730,1012664271464551554390421651462),(1731,3578961117263801163801),(1732,1482925),(1733,99517749092515),(1734,7969822190145161535621),(1735,631423777164660354678694477872),(1736,65427452108860),(1737,100617462104217),(1738,12282405017),(1739,270245117720600596),(1740,100617461989529),(1741,69825498292253),(1742,4169401045559898611737),(1743,100067236470951),(1745,17614096554156082120614530692296097798),(1746,6420192104062886551686),(1747,980484480826524244297355116604),(1748,382838957232504851),(1749,25994598652619354292748296),(1750,7121298996998213705881),(1751,12953493657),(1752,508942496047751215),(1753,8633945519092231610522),(1754,17248551009),(1755,70730204146695338711875608),(1757,14430150809),(1759,16510238803),(1760,130306759041144),(1761,1108003718786637977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d4220896f0965 0x11f42a384dd1b4e 0x198c69487130e52 0x3cc19b8bc70cc2) (w 0x1e5444989c18672 0x239c48f88a310f6 0x185430d83f30a3e 0xd7c09a806d0c6e)) (q (w 0x364442343f38726 0xfcc3d6884b0a3e 0x4d403686390c32 0x20221f9c39306be) (w 0x146451b87cf1256 0x218428f885d0a9a 0x186c1f987af1076 0x54431c86350c32))) (q (q (w 0xfce1af813500da 0x1eec3da8ceb1381 0x14743db87b10ebe 0xd7c1f9858d0a42) (w 0x186430a861b026a 0x36da09ac06d0c6e 0x297a1afc013003a 0x24e455d878f1a6a)) (q (w 0x1e943d483250562 0xfce1e3839f073a 0xca4193890d0f1d 0x1ef431984c70c62) (w 0x1b431c87ad0c6e 0x2fe43dd48e78c32 0xfcc3df861511ce 0x54409a86390f5a)))) (q (q (q (w 0xfce30c806d0c6a 0x1f7440b820112f5 0x11fa473c39f073a 0x18cc320447f8a3e) (w 0xf1c1b88ab511ce 0x54403683f30c6e 0x5b44ef4641826a 0x253c1008dad0336)) (q (w 0x8bc2aa87b90fba 0x302440b83370cc6 0xdc455a8633086e 0x281c45e83c707e6) (w 0x190430d813502a2 0x186e03686370c2a 0x185430d8bf91165 0x1b431b88bd0c82))) (q (q (w 0x14c4d482728c2b 0xd840e4825302b2 0xdc455a86150262 0xfcc09a8151078e) (w 0x24e45e8877c8393 0x201c1e082b10402 0x18e41cf839d0f9a 0x1856036813502a2)) (q (w 0x211c0368dbb14b1 0x72442586151b22 0x726036863907e6 0x1a0c1e389550f79) (w 0xdc4106840287e7 0x18dc0e4868307e6 0x5441e3861900da 0x83412c43f3826a))))) (q (q (q (q (w 0x186452c87ad0a42 0x5440e4806d0c72 0x1fea09ac3f3026a 0x72609a806d0c6e) (w 0x147c6578c3f082d 0x36443fc42598262 0x1e9c1c9863308fe 0x1fb21f9c1350c32)) (q (w 0x1e9c3fe83f31b86 0x72409a86190c66 0xfce0b780e68393 0x1b431c81c90fd5) (w 0x14842df41c9826a 0x1e9c3fd81310af2 0x1b431b86190c66 0x1fac0e4813502a2))) (q (q (w 0x1b60368639026a 0x71209acb05119d 0x242c07341518032 0x71619484cf0266) (w 0x7261c782ed07cd 0x7fc496447f903a 0xf341b545bf82aa 0x2a230ac64b04c2)) (q (w 0xcda30cc61512c2 0xe4c519461b845e 0x4a44af46418a9a 0x132469147b9864a) (w 0x5bc2df819a919f 0x297a473c3250252 0x242e325832519be 0x247e6a2871d0cdd)))) (q (q (q (w 0x2012495c1d70b2d 0x341cb86191446 0x186619283930eb6 0x18624a7c3930fd1) (w 0x135447385250262 0x201230ccbdb0c96 0x2f6c4afc393072e 0x332230cc6190562)) (q (w 0x1c6c2f149a98c96 0x19443298a37083a 0x2fe42a68a410cca 0x22bc40188991412) (w 0x186441c87a1110e 0x270666688b68c33 0x684503c07f0ec9 0x247a473c2b111ce))) (q (q (w 0x205464b89c70b1e 0x150c2a8871b11ce 0x4c43278a330b7e 0x226c439878d111e) (w 0x247a2dfc3250a4a 0x150c2a885c50e36 0x28cc6b38565181e 0x202c40888170c9e)) (q (w 0xdaa473c80f0ed6 0x3402787591ae6 0xac45118a5f009a 0x42a51ac7b9064a) (w 0x1bb435f80950002 0x684038827b0dd6 0x72c0eb81eb163a 0xcf43108315062e)))))) (q (q (q (q (q (w 0xbb411b88f107da 0x16fc28f8a3511ce 0x192c09f839317a6 0x554485407182fa) (w 0x9ee1588a231a36 0x75c0f582c71319 0x8dc4e383e704de 0x9ec40f82ed0b7f)) (q (w 0x1c43d088af1412 0x177c48f40718696 0x15943f385c504f7 0x28d460785430aa2) (w 0x193c5198d670ff6 0x1fbc3fc894f0a3e 0x186432580711006 0x1bae51a895e80e3))) (q (q (w 0x17144898499123d 0x28cc4bc85430aa2 0x303c6a283af0dd6 0x147c418856507b6) (w 0x20ac41c882f0c9e 0x192c038876f104a 0x2c2c46640718c32 0xfaa30cc39103c6)) (q (w 0x1bae34d8af705ce 0x1c72376cd5d066d 0x150c2a885c50e36 0x28cc6b387dd181e) (w 0x1d8c3eb851f0c9e 0x35fc3ed87d50fa2 0x33043e3471b97a6 0x263238dcbdb0e36)))) (q (q (q (w 0xfa40d98cf305ce 0x78c4798555139e 0x22bc40188990fca 0x1c6e456871b0f42) (w 0x239e2aa83991465 0x1c438d88390f96 0x28f43c840718696 0x2b8a38dc0450092)) (q (w 0x36c19c490b891e 0x308206dcc550242 0xf5c38e49cf875e 0xf5e2a185510b8a) (w 0x2f4c5198d6719ce 0x21cc3c687f90aca 0x273c5ed88b31136 0x10d438b86e8956b))) (q (q (w 0x1e5c59f471784b6 0x2af65e887b28f2f 0x2ec13a89ad0891 0x175c53682f900c2) (w 0x228c3278d671646 0x23245e988930f2a 0x21d41f649ad82fa 0x26b63fe813f135a)) (q (w 0x1bb2571c3171941 0x77c34d46ed9a52 0xbe457b4b03839e 0x2c1658183ed07d2) (w 0x26b43ef8ae30dda 0x1e543fe839317a6 0x20cc46488a310f6 0x34a4137407180e2))))) (q (q (q (q (w 0x18a416082c7097e 0x28142f985c70ce2 0x110402d841d128e 0x35142b18591088e) (w 0x1ad421a864f15a6 0x1b5436b86d90e2a 0x1ddc42c84f503da 0x69c512459190a6)) (q (w 0x135429285910ad2 0x1646430885710ce 0x27f45c2871704e5 0x164404480b900c2) (w 0xd2c292885709ea 0x164609f84d510c2 0x16442a689c310c5 0x208c430885702fa))) (q (q (w 0x23a22c8c0710fda 0x2184433864b146a 0x1846be82728e2f 0x147c38b49ad8172) (w 0x1c4411859110ba 0x16460388823115a 0x21842c88bdb10cd 0x35c694471780e2)) (q (w 0x1b5419c833709fe 0x35140f686210c3e 0x17ac6734bc78112 0x2f1c53749ad935a) (w 0x69464f8b22978f 0x214c42c89ad178e 0x219a4d6c5650eee 0x8cc35d4bc78c9e)))) (q (q (q (w 0x130c19c83370476 0x193c6a24bc98c4e 0x2f3e06d86c90d6a 0x2f3c0d78bc71291) (w 0x16642548bc909fe 0x217c42b8565135a 0x1c5c42e851f086e 0x192c1a5813f02fa)) (q (w 0x208c3bb885310b2 0x1c443088670fda 0x1b1462a47178b22 0x187c19c8d1109fe) (w 0x33c24d6cae30c42 0x351434d4bc783c2 0x26b657186ed135a 0x25240d78dbf09fd))) (q (q (w 0x1e1c4df83250caa 0x2f1c4d681d10a8a 0x147c42f88570aca 0x2b8c3768a0f10ba) (w 0x21842c887170f9e 0x214c3bb88670fda 0x4fc038882310b2 0x1aea038c64b0696)) (q (w 0x93c3ae454581ae 0x78c5ed87da8b23 0xe645fd471787d2 0x1c5e1cc8716935b) (w 0x2df2038cd9500e1 0xe645054c218aca 0x73c0ef88f4984f 0x31ec64b89c7140a))))))) (q (q (q (q (q (q (w 0x91c2c84c3f8732 0x5bc52b80a88b23 0xbec6244a57802a 0x1e1c173871c9893) (w 0x1242814c5587d6 0x2cc5364c9f808a 0x2f4c1d782751943 0xbb40e48237138e)) (q (w 0x308440b4caf871e 0x330e0fa81989843 0x31ce64b8c73138d 0x104443b856509f9) (w 0x326413a4cc5881e 0x31e436380da9993 0x33361f0859681b7 0x35fc3ed4cd3944a))) (q (q (w 0xfa417c8a6c99bf 0x2ec5374cf187ce 0x165c2ca8b2319ff 0x15346694d119a8a) (w 0x163c1f44cd397b6 0x165c59a8d109aa3 0x35760fa8da4966b 0x20c26b9c6410f95)) (q (w 0x10644134d7d8c82 0x273c6a283d6904f 0x334e2b28cd287af 0x368626180d70a01) (w 0xfa26d2c38f138d 0x158c5af4da78722 0x36de17c869a96bf 0x2804533c1cb14cd)))) (q (q (q (w 0x280617682371b4a 0x8dc6d28a6704e9 0x10c6894a6785da 0x9d419e8315062e) (w 0x344e176823711e2 0x16626dcca35102d 0xe544e34dbd817a 0x37162b284fe9b7f)) (q (w 0x31e0ae80c71259 0x24b6326813102be 0x1f726cbc38f1b2d 0x2f4c5824dc79982) (w 0x1bb657186ec960b 0x31ca582c391160a 0x330a6e4c54308fa 0x18ec0548cc382d6))) (q (q (w 0x1fc6614dcb80fe 0xac451187651236 0x2804320894d102a 0x4c40e286150726) (w 0x373619280710c9a 0x150c23e8c731b71 0x359c51989cf17a6 0x35f432588b30726)) (q (w 0x373444f879110ee 0x1d6c0068dca9b73 0xc9430a895f0562 0x2fe44a6882e9b97) (w 0x4c40e2864f1b96 0x1c46dc88310c96 0x372e26386309b73 0x1f6a500c38f1401))))) (q (q (q (q (w 0x36e43ee8d73129a 0x36c27f4db980e2 0x273c06dcbc90b8a 0x2f263278d6719ce) (w 0x19046b380db19cd 0x159464f88110c9e 0x30ea06dc4f5198a 0x36c50088f1021e)) (q (w 0xd2c09f895f139e 0xe4c55a40db8aca 0x192c27a8a3509ea 0x36e325832501b6) (w 0x20144bc8dc91465 0xebc51a882b12be 0x334c1ed8d45105e 0x1c432580db0c9e))) (q (q (w 0x13d46628565193e 0x22b45e440db9b72 0x36c3e587d71ae6 0x13d42b28c9f198a) (w 0x36e1a5813f1b72 0x36a500c64b1af5 0xe646e340db91ce 0x365406d48e782fa)) (q (w 0x19044a687f881b7 0x2ad606d87e900e2 0x359c51983d719cd 0x1fec2b2894f0c9e) (w 0x1fbc3fa87e9156a 0x36e6ca80db0ece 0x24b21ebc53d09a5 0x1062269c36f063a)))) (q (q (q (w 0x4c428a84cf0cd6 0x157c2b282b110be 0x153468888ad11d2 0x4fc3278bdb1afe) (w 0x1de43bb885900e2 0x19ae06d88230c96 0x2172496cc9904e5 0x2a2335c0db0cd6)) (q (w 0x31440d184170c76 0x35144fe83a5076a 0x145442b855f0ce6 0x244426386150862) (w 0x1ddc42c834b0262 0x1ee4192864b0ef2 0x325c13d89788c77 0x193c429880911d2))) (q (q (w 0x34442a18551146a 0x193c31d885f0aca 0x2164038813f02fa 0x1f3a13dc64b0eee) (w 0x208c335827b1afe 0x36e6ca80db0fda 0x1ff43ca88a3195d 0x1e5c40c427b90c2)) (q (w 0x4fc58287df04f6 0x1ff43ca887b1146 0x365406d883310c2 0x9ee25c84ec81b7) (w 0x22ca31dc04b02bd 0x259c2cb466b9afa 0x57e094815e8f2f 0x137a4b3c24d170d)))))) (q (q (q (q (q (w 0x56c20d81cb0f2e 0xac43a8479792ce 0x207c2a68797146b 0x297a3cbc1310c96) (w 0x1e5c51a87a300d6 0x219c4018a67103e 0x192c46481c50262 0x9f41428600838b)) (q (w 0x97c122822d0b82 0x23323cbc64b064e 0x4a40ad81cb1386 0x106c4b387970ea2) (w 0x28d640f854d0e92 0x28d4176838f0b7d 0x1e841a58899086e 0x230c65187e5115e))) (q (q (w 0x230e3d18a5e8b7f 0x7fc0358a570ea1 0x1e5c461809b0132 0x219c65187e5103e) (w 0x14c43384371392 0x328c3f281c50b7e 0x219c464880300e2 0x365441c407181b6)) (q (w 0x36c45d80db00e2 0x207c51188c280e3 0x221c09f8bdf1a26 0x1c40be886709aa) (w 0x1864464407181b6 0x26c03887e48137 0x20e406d880310ce 0x1df2038cd9501b6)))) (q (q (q (w 0x26e12782471272 0xeac18f80db868e 0x133c1f941c5874a 0x133c67480e68b7f) (w 0xfce1f9877c8c33 0x1df22c8c591068d 0x93c5ca4797849e 0x27265ed88469187)) (q (w 0x91c1f984cf0ef9 0x54c4248347049e 0x94c2828a7887e7 0x19d41aa85eb0c62) (w 0x106251ac64912d6 0x186428d8a79009e 0x16fc20b46198c92 0x193c33885eb0c32))) (q (q (w 0x18660a98a350abe 0x186451ac397102d 0x272c1a3824f048e 0xbb45ed88148c33) (w 0xfcc30c89cb07ce 0x124c55743f380e2 0x25ac33a8655173a 0xfcc1ba4a67997a)) (q (w 0x1c41ba831f00e2 0x93c1238b4687e7 0xc7c1d58775068e 0x212418f85bf0c92) (w 0xdd40a983f30756 0x47464743f380e2 0x662557c35506ae 0x149255ac16f1b02))))) (q (q (q (q (w 0xfce1f98b8789ea 0xeac1ba861917b5 0xfcc3fc80710fd6 0x2e1c0388375063e) (w 0xc7c2df859087e7 0x2e46de461982a6 0xfcc30c8524972b 0x18c21f9c07106ea)) (q (w 0x16c50a4619863e 0xc6418d81b105f2 0xd4c137827117da 0xd1c129822f06aa) (w 0x17ac28d862f0b82 0x193c51286710abe 0x19243fe88930756 0x28542828618942b))) (q (q (w 0x141629288610c92 0x314a50ac0bb14d9 0x2ad43d94bdf85da 0x54c2828374956b) (w 0xfce1f980711096 0x2082282c47309bd 0x1b040844c3b8c82 0x2ebc62d4ca38d2e)) (q (w 0x15a441a8cd38c9e 0x28943388cf30ac6 0x2094414864f0a9a 0x31da674c6410ede) (w 0x227463b4d138726 0x1c46748847105e 0x10c44fe8a6e98ef 0x17ac5748a790b36)))) (q (q (q (w 0x28943388bf10b8a 0x215c327854d15a6 0x214c42c817d0a4a 0x94c437885d0eee) (w 0x20ec411892f04ae 0x31de038813f18ee 0x32f26b9c397180d 0x4ac2df4d7b8c9e)) (q (w 0xfcc6af8c768b7f 0xeac320884698ef 0x357c4104d7d80e2 0x31dc1d58d7d1b03) (w 0x16fa63bc3f300e2 0x9fc4c445bf865a 0xae415d81a1033e 0x16fc3ae824d00fe))) (q (q (w 0x23a42eb82b10ef2 0x26263278bdb15a6 0x16526bec85d0a4a 0x208a67fc59719fe) (w 0xfcc63b8d7d1abe 0xac4124874698ef 0xe5c3f383490b7e 0x14943208bdb0fd2)) (q (w 0xfcc63b87ed0ff2 0x344c603883298ef 0x1ff41d583f317be 0x31dc43080711096) (w 0xc8412787b287e7 0x31de48783490686 0x2f3e27f89cf179d 0x20842b28d691791)))))))) (q (q (q (q (q (q (q (w 0x1dcc41e88431092 0x344c4184bc9827e 0x31526bec3ab0a3e 0x315612b8a6703d6) (w 0xf6a6bdc5651af5 0x2f246be8db98756 0x1e5a5e4c51f09aa 0xe9406d4797848e)) (q (w 0x147c42483db063e 0x2f7c6c4881681b7 0xeac1ed83ab0a3e 0x36e0be8bc901b6) (w 0x1fac4008d7b0ff5 0x147c03880db1793 0x129c56f40db87e6 0xce4016842495bf))) (q (q (w 0x1a3432e84490e16 0x316c2f68adf00c2 0x216426a8863094e 0x154442b877710a6) (w 0x351467383130a86 0x1ddc3278d110766 0x4fc42c856502fa 0x24e42c84adf87b6)) (q (w 0xe9456f8823063e 0x1fb456fc85f07b6 0x147c03880db1076 0x92455a40db87e6) (w 0x55450182b1063e 0x344c40c883318ee 0x1ff443083ab17be 0x36e03880db1096)))) (q (q (q (w 0xfce022804706a5 0x1f546798cd30fc1 0x289433885630ad2 0xeac55ac64f0a9a) (w 0x1f343b187d10fb6 0xeac1cc89c898ef 0x36c0388c770e2e 0x33ce0eb8d8498ef)) (q (w 0x34a2688cd890fcd 0x4144f384e1097e 0x36166c488229afb 0x1f3c6cd8d7f1012) (w 0x31de06d8c771b7b 0x371e176839507cd 0x372617c81df07d5 0x36c3ef89ad1169))) (q (q (w 0xd5263bcc7710c2 0x19d432a865718aa 0x312446b894912d6 0x1f443ee83ab0aca) (w 0x1f8c3e387630fae 0x15944794c558f9a 0x239a6e6c1e31092 0x31546e683ab07b6)) (q (w 0x1c406d8c770a3e 0x2ab2473c0db1b7a 0x299c5de805b083e 0x195c1aa8aaf0592) (w 0x25ac33a811f0caa 0x21ec45188d50ce6 0x2f9a20fc84b0756 0xf9c23e85c505f6))))) (q (q (q (q (w 0xe644bc86711466 0x372420f856b0c9e 0x231c45e88930756 0x212c3fe88610fbe) (w 0x31dc28f88e710f6 0x211a06dc07101b6 0x33da20fc0711876 0x1e5c1a348bd8c5a)) (q (w 0x1c4424831f0b7e 0x1e5e03887cd083e 0x20f43b98c491099 0xe9404d48e79086) (w 0x107c18f834711ce 0x1c43f587cd0f2e 0x107e1d58ce88137 0xeac20f8d13105d))) (q (q (w 0x19043f4441f8136 0xd1a20fc41f0ff2 0x2f7c3a247978492 0x36241a38247049e) (w 0x239e1d585bf063e 0xc443178a3106ad 0x107c473809a9463 0x91c127878091cf)) (q (w 0xac4124878094cf 0x2ab61cb881d1406 0x3442518c62d1461 0x239c3fc8bdb072e) (w 0xeac51248e7883e 0x15945ef881697cf 0x26c1d58d8917ce 0x239c5e488e7083e)))) (q (q (q (w 0x2ad43ed441f80e2 0xeac20f87630fa2 0x26b4423409b8136 0x5f438b441f80e2) (w 0x26e04d841f0756 0x25462586f30601 0x306c1aa441f817a 0x1c5e15f82c30de7)) (q (w 0x4ae267812b1515 0x2624473c5911045 0x159442f8a310256 0x1c441d8a250abe) (w 0x164255ac7cf10ba 0x26244118be7863e 0x157c2b2885f0256 0x216409f854d19fe))) (q (q (w 0xecc3e7885d0eee 0x20ec06d8ab50762 0x31fa095c09b00e2 0x7840e884df04ae) (w 0x187c32a865706aa 0x19cc4b585970b2a 0x35fc47349898a9e 0x217c51886491492)) (q (w 0x21644c4855f0aca 0x1c441d877710a6 0x12f42f148e790ba 0x2cd430184770b8a) (w 0x2f6c5698d9b19ce 0x153c42c85950c9e 0x4fc42e877710a6 0x166c05881909313)))))) (q (q (q (q (q (w 0x1a6c25f81e102ce 0x4146be84e10d96 0x29245f340b18a9e 0x217c05888230c92) (w 0x26242af85630aca 0x4ac47383b30762 0x1ddc41d87ed10ba 0x1c404d885910a6)) (q (w 0x345400d409b81b6 0x1512058c32d02de 0xeac689412b84aa 0x239e19688ea8a8b) (w 0x2afa0e0c1c102f5 0x12fc091498981e6 0x31043384a318976 0x253404d4a4998b6))) (q (q (w 0x354465e4ab581b6 0x2afe32783ab1466 0x31c425c8565179d 0x210c6b484ed1092) (w 0x2f242a2813f0ee6 0x26c06d8071156a 0x192418f8dca966b 0xe5c6c487c89793)) (q (w 0x1d5425288f4979f 0x129655285f50e3a 0x309c3e681c507b5 0x71642488210c9e) (w 0x2afa3aacd7b1061 0x36e46c48817072e 0xfa20e2c1c50eaa 0x2f9e0f187558732)))) (q (q (q (w 0x7144278db91181 0x7160388b35156a 0xe2a55ac32b0c61 0x25da0e0c3850382) (w 0xa1c00949778c9e 0x132c20c83851162 0x2cd6158862f0992 0x324159803d09e5)) (q (w 0x1fc00982870716 0x132c59a84191162 0x326158862f0992 0x26c06d894d15bd) (w 0x1c40e287ed1076 0x309e3248ab495bf 0x14e261dc5b309dd 0x11dc4898c498982))) (q (q (w 0xecc2e281e102fe 0x303c6a285970b2a 0x15945198aa307b6 0x193c2aa894d10be) (w 0x26c06d8adf0f9e 0x20ec3bb885310b2 0x21ba04dc1c500e2 0x159465840db945a)) (q (w 0x7866c48818838b 0x151441983ab17be 0x2184038884b0ffa 0xe3c478409b8136) (w 0x28b62ef88c48a8b 0xfac56fc0bd0b35 0xb0c20f4c4b83d6 0x24aa20fc3eb0b36))))) (q (q (q (q (w 0xe5c5ed492b8ad2 0x31de134859898ab 0x31fe1f686ed1b6d 0x24bc05c82bf0221) (w 0x323a088c3e707d2 0x2f2c3a84cbd80c2 0x275a67bc92719d3 0x31d41d383e315be)) (q (w 0x194c23d81110e6a 0x308c33281070ca2 0x279465a8bf91482 0x1e8450483131b52) (w 0x219c2a688af110e 0x194c23d8c7293cb 0x29046118665074e 0x15341cb8bdf17f2))) (q (q (w 0x207c6c4883898e7 0x221c3d0880318e6 0x232445d89e5115e 0x26c433807110a2) (w 0x1cd42ee88cc93cb 0x19944eb86510ca6 0x344c61183a70cc6 0x22bc44387a118e2)) (q (w 0x171c3304c739192 0x1aec32880d90c52 0xe9c119823b1782 0x31c46898c23196a) (w 0xc4c44387a10672 0x4fc2a185510aaa 0x31ce63984d51192 0xac43780d70221)))) (q (q (q (w 0x325c6ba8c748223 0x31cc4014cff9846 0x219c03888511412 0x13b2639c9e50136) (w 0x132c0b7888102a6 0x280c15882490ea2 0xe5c6b987e5103e 0xb9467f41538732)) (q (w 0x207c2f0888198ea 0x199432886531b12 0x22bc44387a10cc6 0x54c03888511192) (w 0x219c4f28c731072 0xbb463a4cff8136 0x10b43a84d15992e 0x272c68f832110e2))) (q (q (w 0x200c68a881f0496 0x54c45788870f42 0x20e467f85510a86 0x1c442889e518e6) (w 0x1c604d88c910ce 0x54e1d283df17c5 0x195c2b18ccd0ce5 0x21cc4d887b093cb)) (q (w 0x2a625f1c411081a 0xcda639cd591a52 0x2c9c0a64ccd928e 0x16b405a8b950d8a) (w 0xc5418b80fb15ee 0x7a419b833d18d6 0x946334b278756 0x107c3384c6b816a))))))) (q (q (q (q (q (q (w 0x33fe18b8da8883f 0x8fc3388bbb15ed 0x26fc36d8c970b8a 0x359c0178947143e) (w 0x151c2ab833d1362 0x31943138315062e 0x1e5407f83390c9e 0x19043df88a310f6)) (q (w 0x246a320c0710726 0xad447c827f12c2 0x175c14a822f102a 0x273c4768d67164e) (w 0x337c4e482e1064a 0x22e40f48abf07da 0x1e34439889b113a 0x1c432087bb116a))) (q (q (w 0x29242b48b0e8c83 0x166a44ecc4507d6 0xc022a5c54b0946 0x151c5b7430191ba) (w 0x2ef245aca2f0672 0x325c45a48dd8a8e 0x272611b85e291f3 0x35d2524cc990299)) (q (w 0x139442b4abf992e 0x17b4252859b03ce 0x19cc33885690be2 0x214c42c84e10c3e) (w 0x2c3e07f8b0d0eee 0x2c9e2b481a71911 0x1ebc1e7c0ff079d 0x2c3a5b7c07110c2)))) (q (q (q (w 0x2cea587c8630a9a 0xbc4898a1d0582 0x139c6008b27137e 0x17642ee8d571aaa) (w 0x1ddc429885915a6 0x2c3c07f854d0c9e 0x1ebc430885d16de 0x1904431864100e2)) (q (w 0x2c3e2e2871c8c83 0xbfe1f582ff1139 0x1d1244ec31f0709 0x93c1a34b278646) (w 0x2dbe1bc8d5e9677 0xb6a600c2571a2d 0x11dc5a586711aca 0x19340a94c458b36))) (q (q (w 0x31141d58821064a 0x193c41287e906f6 0x54e3d581e913ca 0x19aa20fc92b083d) (w 0x2f6c5698bfd02a6 0x54e3d5864f0a9a 0xc7c335c9cb0f51 0x2f6c64cc397188b)) (q (w 0x17742b182fe99bf 0x1fd43278ad30ce6 0x7a45ae8af30fde 0x2b7423b859a85ff) (w 0x7a45ae8ad30b8a 0x19c457882e705f2 0x193c43f854d0ce6 0x158c20f42ff85fe))))) (q (q (q (q (w 0x1fd4327854d0ce6 0x7a45ae82ff0fde 0xbfc1cb88ec85ff 0x1c4320815319be) (w 0xc741cb866a85ff 0x2bce1d587ad17b6 0x12c266fc5d91549 0x1b1c39681251a56)) (q (w 0xebc1d58af711ea 0x192c1b5472d875a 0x337c5bd872c9a2b 0x2e845af859b08ee) (w 0xf7c58e8bfd1ab2 0xeb41d78bdb15a6 0x2d742a6864f03d2 0xc744e5472d83d2))) (q (q (w 0xeac39687e70fd6 0x54c17f8af318aa 0x107a0a9c0710c82 0x19cc2b184911742) (w 0x107e07e8b4e85ff 0x54a396c0451a61 0x54e33383dd09aa 0x54c579c22f1405)) (q (w 0xb9c23b8adc82a7 0x312c5d0859b0b8a 0x19cc551867115e2 0x2b762a6864f03d2) (w 0x1dbc1d68cdf06b5 0x2b7417f4af1904a 0x24ac4f2859b15e2 0x193c5198aa3072e)))) (q (q (q (w 0x1eac0f4876f0a9a 0x1c426a864102a6 0x1c720a9c3dd0cce 0x155c46e42ff8b96) (w 0x20645198bbb192e 0x36241d783ad12b2 0x1c43df86411066 0x54c33383dd09aa)) (q (w 0x20c26880b091bb 0x5bc10a8cef01ce 0x19040f08832842b 0xf74333815309aa) (w 0x275a0f0c8dd17be 0x7843fe48dd83ca 0x90c3a3415382a6 0x59a0f0c7e70492))) (q (q (w 0x1f8229bc537097e 0x93c00f49e58bbe 0x155c39a4add848e 0x2d3e1cc88fc95e3) (w 0x1e025bdc39719a1 0x1402121c2490486 0x22d262ac5c10862 0x6a467848b598ba)) (q (w 0x44266fcbd307d2 0x1ec49f4cf1834a 0x5bc68bccef0336 0x17403189d29a57) (w 0x34ae00a8d2a93a7 0x34c65018249003e 0x2eec54f8b69132d 0x3546017894696d3)))))) (q (q (q (q (q (w 0x9ca53bca77153d 0x11c1394d5780c6 0x5bc3ad4d758086 0xac40d0819b00fe) (w 0x35f646d819c9af7 0x7a6d4c11b102d 0x66c0d0816f00fe 0xc7c1588d309b6f)) (q (w 0x2c7e5c28b1e9a63 0x29b25c4c1d31711 0x20c0584db98352 0x9243be8dbd99de) (w 0x1f3440382b11406 0x37361248a029b93 0x5cc0cd8207127d 0x373e3ba831f1b92))) (q (q (w 0x374611c82310d29 0x1f9c5018dbd03c1 0x13446914dd38f8e 0x1f1c5018dd303c2) (w 0x134603580d283c3 0xfa45e98a771711 0x374e1898a9e94ef 0x2ae246ec1d311b9)) (q (w 0x23aa6eac5e70bca 0x23ae3b8875b12ba 0xc746b9836f0cd5 0x373e6e787cc8cd7) (w 0x20dc6ebcd891039 0x34c6698881a9bb3 0x1fc3c04ddb872e 0x2bae57586129bbb)))) (q (q (q (w 0x902650c0431941 0x1b9436e8735000a 0x9cc13a8b8504b6 0x28cc62e85471942) (w 0x2dec5a782fb07da 0xeb41d5864f175e 0x19ac6e74241875e 0x1f2c1018d7a84b7)) (q (w 0x90412d87ab100a 0x193c5a7858d0756 0x35ec3e5424196f6 0x8bc501825b900a) (w 0x72c5918ca104ea 0x90433883eb0be2 0xbec58e8b4f16f6 0x90632781530b1a))) (q (q (w 0xeac335cd950fd5 0x2dec2af81e09b9f 0x1e9c6e789ad0ce6 0x90632782410fd2) (w 0x37626e7cb7b1bb1 0x36246bd4ddf97be 0x72c2a38bdd172e 0x2c2c5198c5d1776)) (q (w 0x193c5d78b7b1806 0x334a6f0c3af075a 0x2e7c5d084df097a 0x184c3088a1d0cba) (w 0x17403189d30dd6 0x1bae3278baf05f6 0x9cc13a8b850dc5 0xf845ae841f0dd6))))) (q (q (q (q (w 0xeac1d683af1bc2 0x320a20fcb7b05f6 0x334c5948147170a 0x7940e982fb11ba) (w 0x19745d08d750be2 0xf9c0e5855f15d6 0x107c5a586710ce6 0x54c2c682fb163a)) (q (w 0x193c33383dd0d0e 0x2dec68842418482 0x2132120c2410fd2 0x1b8e1d5841f9b2a) (w 0x16345a78cdf0ce5 0x229c3cc864f02a6 0x1b8e3e087ff0dc6 0x1b8c1cc8ddb0fc1))) (q (q (w 0x1bae1588db68dc7 0x1e6463085db1a61 0x19c2575c87f114e 0x155c2a38aeb161e) (w 0x2eec5198bd312f2 0x1b8c4d687e11bb6 0x9043ff887f106a 0x112443442418c9e)) (q (w 0x2c7c3728735081a 0x151c1398047142a 0xfb45a78a331942 0x25e458e85d90bba) (w 0xe4c32781530b1a 0xbec1d783ad0756 0x2eec2a38b2e8dc7 0x2c742ec85dd18ca)))) (q (q (q (w 0x193c37180ff12f2 0x1b8e1d783ad0726 0x2a9c69c89b31629 0xfb45a781cb0f8e) (w 0x193c33085df0fce 0x1fac1d28393064a 0x28ca4d6c6e30756 0x193c33089ef0a8e)) (q (w 0x1d9c1d78393135a 0x1b8e37187f50fde 0xf9c1f48b231819 0x193c5198baf0a8e) (w 0x1d9c3f787f50726 0x206a371c6e3197e 0x229c3cc8caf0dd6 0x16343e082030fc2))) (q (q (w 0x1e6458287e102a6 0x1b8c453887f0ffe 0xe4c5b481538482 0x21fc45387990ffe) (w 0x54a4d6c2410dc6 0x229c43f89ad14ee 0xe4c37187ff0f32 0x192c1b141538482)) (q (w 0x2e5c6068bb88483 0x1b8e62e876b1016 0x32d24d6ca3d0ae1 0x30741f488e519e2) (w 0x2bae609835694ef 0xfb2587c1db1b4d 0x11dc2574b1583be 0x9ca594c60d0c22))))))))) (q (q (q (q (q (q (q (q (w 0x10c023876705f6 0x2d2e18b8338965f 0x20125b4ca67131d 0xc745d14b9f9b2a) (w 0x319616a8d9e9747 0x29a2454c6431151 0x191c2e44a698c86 0x2236323888c8b93)) (q (w 0x24ba30ac3250c29 0x1b4437492f80da 0x32be323886c90df 0x57a5f7c39917dd) (w 0xc944b0415f86de 0x242e024890a92c3 0x54266fc36f121d 0xac468d4151864e))) (q (q (w 0x966263825899e3 0x2fea627c327189d 0x123450a4d11873e 0xd76194835c942b) (w 0x274a68dc06d1a25 0x124c25240438086 0x274e31f8aae894b 0x315206dc06d01b5)) (q (w 0xe4463f4aaf8c6e 0x2afe1cb8abe98ab 0x2c1a326c64d1b85 0x192c0a84c7f863e) (w 0x10e246804282a3 0x2afa47cc39d11f1 0xcd40884abf85ca 0xf9c05c8db88223)))) (q (q (q (w 0x28543084d7587d2 0x369e25e85389b3f 0x6b40d5896b06ad 0x17c412b86f28357) (w 0x4141c888e4835b 0x2c8c31083568de7 0x28543094db7834a 0x54c31a87c29b73)) (q (w 0x18f44278d951b87 0x18d441b81530c6a 0x373a6edc15300da 0x373e0a9863500da) (w 0x3786009801d168d 0x17021ebc0e507ad 0x19c42f58de3886e 0x2da64878b689bcb))) (q (q (w 0x306e31e8c1b13c1 0x9d26f3cdcf1195 0x93c1a24de99942 0x4a4063815e9bd7) (w 0x22e4291834514ce 0x31e3e1831d1bce 0x22e409a851f09a5 0x199c1ee80c70136)) (q (w 0x31e32587c31bce 0x309453384cb1875 0x18f403885230f3e 0x199c1ee80c7109e) (w 0x31e3e18de71172 0xeac09ac32f1bbd 0xdbc0afc801109e 0xd7a063c0c70f86))))) (q (q (q (q (w 0x134e1928aa71a72 0x13ca61dc05b1979 0x22e265ec4c9141a 0x37a41f64ddf9bce) (w 0xbec1d683af160a 0x1634455879d1106 0x1b433383dd00e2 0x200441b83930f86)) (q (w 0xf420a4de7818e 0x379e6f388ca9bd3 0x13b426380c908fd 0x20046f38b050fc6) (w 0x1e7c455879d1106 0xf740388ddf0a46 0x20dc3e1806d0cce 0xbe458a40c9818e))) (q (q (w 0x379e21684f288ff 0x220c1588b050fc5 0x8dc40e88ab0f3a 0x23fc6f387810192) (w 0xf7403885231002 0x31c41b806d0cce 0x56a063c7c31bbe 0x130427f40c9827a)) (q (w 0x321664289e09bbf 0x34bc69480eb18b1 0xe4c5dd8af71bdb 0x37c61cb88069bdf) (w 0x3212320c06d0c81 0xe4c6f64c858236 0x20c67782429bdb 0x90e69c8a711406)))) (q (q (q (w 0x12ce35787270965 0x20743f18aa70485 0x29c619283970732 0x90e40e82430fc5) (w 0x31a677c0831af9 0x299a482c2ed120a 0x1f8a6f9c3471272 0xc945388df3120a)) (q (w 0x24161d28d89103a 0x220c4828def106d 0x31c40088ab0f3a 0x17842ed8a04818f) (w 0x29c61cb8dd8920b 0xac40d08a291bb9 0x37740e583e89bbb 0x1f8c1c98bdf103a))) (q (q (w 0x31c09a8837160a 0x2004455879d1106 0x25b421088f8818f 0xe4c538413581fe) (w 0x25b62a1890491f3 0x57a538c37918fd 0x14bc6b2415f818e 0x35964bc8a3308fa)) (q (w 0x20040af8d1b106d 0x31e063884f0756 0xe2a0afc32d082d 0xec0d04ddd8ba2) (w 0x37ce19286909bdf 0x1d526fac5651879 0x343c74df783b6 0x151c5e24df9802a)))))) (q (q (q (q (q (w 0x37ee0948764978b 0x1a544a382351325 0x37fe11e833c9bfb 0x33b2700cdfd020e) (w 0xd1a64cc3dd1932 0x10ac3ec4ced9186 0x31c31a81529c07 0x38166c4881a82a7)) (q (w 0x35f25f5c48517d5 0x34e41c5807f05ae 0x1dc4317862b11d6 0x345a6bec1730562) (w 0xae268bc31f002a 0x193c58e4e0780fe 0x38266bd8804963b 0x265a705c0ff04b5))) (q (q (w 0x155c0534d519aa2 0xbec4e587e6814f 0x38361f6831f1c0a 0x369a707c0a71819) (w 0x1ffa6d3c6530a8e 0x3834708c2f505da 0x87c1ac4e0d87da 0x178433246178c2e)) (q (w 0x1cdc20787349c27 0x9e408d8573147a 0x307a70ac1530752 0x2bc43324e178ba6) (w 0x177c4418c0b192e 0xe9c3ce88dd1196 0xa40394af19c1a 0x1aa4014c29f053a)))) (q (q (q (w 0x220c16280738d1a 0x26346058c97014e 0x2bc446585df0f3a 0x7940e981db02a6) (w 0x338a14fce0d07c6 0x90a354cd391272 0x2074121c287063e 0x3432578c31f070a)) (q (w 0x1f941438d391366 0xa7c5784ce3903e 0xa7e1d28e0d03b6 0x1a7c5b380171231) (w 0x15e434082d90ba6 0x155c7094af18c8a 0x21dc3c889129c33 0xe140b58af09c37))) (q (q (w 0x2f0470d8d39070e 0x325c70c8bbd17ba 0x54c1a583a71816 0x76c0e5831f074a) (w 0x38340f481e503a6 0x246400e4af18522 0xb642e9869f002e 0xe1414885790d02)) (q (w 0xc7c1c3816b1a72 0x28b40144bbd8c8a 0x325c70c8a050d5a 0x9dc5de887b1816) (w 0x28b618f83a5070a 0xaf43ac8d330151 0x2aec323898d189e 0x28b4424879101be))))) (q (q (q (q (w 0xe1c09f893902d6 0x1ca516c31f074a 0x302c64b8e190bbe 0x54c51687d10fc2) (w 0x7940e981db0396 0x2bc470683e303d2 0xc7c1d2838504ee 0xa42ef88cc80e7)) (q (w 0x3864516ca050d5a 0x1cc4438c0b192e 0xe940a9838504ee 0xf8c0f281db063e) (w 0x177c42640739c1a 0x20f450286ad0052 0x2bc670c8c971816 0x2a41478d3308d5))) (q (q (w 0x2bc455d8647189e 0x37c1c282910396 0x5ac49c813f09ea 0xa2578c31f070e) (w 0x1f4450286ad13ca 0x7940ed815315e2 0xa670c8c971816 0x54c01488871459)) (q (w 0x325c60581e503b6 0x263415e82c51c32 0x302c64b8e191c2a 0x1cc27a86370e36) (w 0x7940e983a502a6 0xa7c70683e303d2 0x206c05386e28053 0x26cc5b340739816)))) (q (q (q (w 0xc7c4e58072853f 0xa470683a703a6 0x1dcc5688a5e80e7 0x1ab6020876b0ec6) (w 0x1f4184806f01a5 0x1a7c54e8011096a 0x2aec34080a90ba6 0x205c40386450af2)) (q (w 0x1be0b5831f1032 0xe141c38d391b12 0x18c594407d863e 0x1f1c39480d398c6) (w 0x302c62e80a70e6a 0x4fc03e87d10fc2 0x54c35681e507ba 0x1f60e581db03d2))) (q (q (w 0x313c0548d330e89 0x24e44038abb0c8e 0xc2618f838702d6 0x1f3225ac31f1396) (w 0x37c1eb84b5195e 0xaf4165807d09ea 0x4fc03986ad131a 0xf8c0f281d309aa)) (q (w 0x72c0ed8029070e 0xc7c1d281531c1a 0x76c014838519c6 0xe940a98e0d0396) (w 0x1644074029863e 0x275c34a8c83029e 0x85c05480ab0d36 0x1a0416c869f002e))))))) (q (q (q (q (q (q (w 0x202c40b86450af2 0x2fca039cb5d12b2 0xa1c14f87b30492 0xf74562807314b6) (w 0xd2c0b18385072e 0x5ac49c8d39027e 0x1d12039c31f070e 0x1a6a03ec3971676)) (q (w 0xa2404e86950156 0x52407e807d042e 0xe5c3b5880b158a 0xc7c1c38163070a) (w 0xe1204ec11b1272 0x90e18f83a50486 0x15cc30b86530c51 0x275c39d86951826))) (q (q (w 0x11ba14fc6b50d36 0xa7c05580a91366 0x14040a4840f01fa 0x90c5be8ac50e36) (w 0x58c1cb839902a6 0x13d41c3816b1a72 0xa1c31f811b0976 0xea4039809d04fe)) (q (w 0xa41c283e1074e 0x236a039c31f074a 0x1a0416c869f002e 0x256440b86450af2) (w 0x25542d08512813b 0x3402887590af2 0xa24054424391b6 0x2564103807d002e)))) (q (q (q (w 0xe1c0b58939070a 0xe9403989cb063e 0xe645e78029063e 0xb6437740738052) (w 0x27440b806f0af2 0x34e41c2838707ba 0xc22037c807063e 0x37c44682d511b6)) (q (w 0x201c55d806f09ea 0x272c18f8385070e 0xc7c1cb8153027e 0x1bc4e5881880df) (w 0x1f52037c31f072e 0xc7c3e38afd00c6 0x1cc03787cd0c8e 0xa41cc83e107be))) (q (q (w 0x236c4d9406f874a 0xa1c13f8d391a1a 0x1e8c464881f0fca 0xe940a9838500de) (w 0xa41cb8399063e 0x1a7c344867c80df 0x1f6344867e80e7 0xf74644809d8abe)) (q (w 0x1bc1d2858d07c2 0x2262184c6430052 0x54c18488cd1386 0x1bc2a6802907c2) (w 0x7446d89188053 0xd0a037c289051a 0x14ec48a430986f2 0x168631b8c46896b))))) (q (q (q (q (w 0x183e17a85df0c1d 0xb6405488db15a1 0xc7c1c3838502d6 0x15640c946178f12) (w 0x58c0ed839901f2 0x2e5c30b8a970fae 0x15e434088a70c1e 0x2440458493091a)) (q (w 0x114c228844b0126 0x12442d0889f0c8a 0x22e0a988af091e 0x22c048cb491145) (w 0xa44558029074a 0x22e60488ca8053 0x31746068bb91225 0x322a0c9c0a71816))) (q (q (w 0x311c44f409d813a 0x370440e444b891e 0x1fd43f7819288a3 0xe4c41b4453965e) (w 0xa46e988368927 0x183e0148493109e 0x1dbc41281931069 0xe9c1d48dd31056)) (q (w 0x22d442641938052 0x155c4cb8677005e 0x20f43b980ff145e 0xa40c988211086) (w 0x9fc18682ba8327 0xc3603f824d0572 0x1c442d68b711735 0x2ac47a89d7129e)))) (q (q (q (w 0x175c32e8d59061a 0x15e434085eb0c1a 0x20943b7882b07ba 0x1d6c41a86390042) (w 0x1f2c4af82b11272 0x126a186c3930732 0x3b4340829f0bd6 0x2df40a4814d0abe)) (q (w 0xc3441884bb0236 0x1dbc4158153175e 0x163431c8021104a 0xac449c875b106a) (w 0xe4c1cc87cb12be 0x15e4349860c853f 0x157c2398d8e861b 0x20c408d8b7d1c2a))) (q (q (w 0x196432d84df061a 0xa7c30f86510ca6 0xe9c41583e107be 0x20d42c686390752) (w 0xa41d2860f1042 0x52214fc1930726 0x9fc08d88db1c16 0x18b432283851062)) (q (w 0x1dc41cb83e1053e 0xe643e5895f074a 0xa40c983931042 0x157c321807c853f) (w 0xe4c14f88331912 0xe941ee819307c2 0x302c471407d8052 0xa7e01488368327)))))) (q (q (q (q (q (w 0x1fa2186c0291ac5 0xd2c0a9808901a6 0x317439a87290ede 0x302c4158825014e) (w 0x29c39a88dd0052 0xc341f68c0b18ba 0x20c42bc86810bd6 0x163403e8647074a)) (q (w 0x20d4412876f1056 0x6cc5be40d38052 0xdec2e4430d835e 0xc342b98b7d021e) (w 0x317405387350e6e 0x4fc41a80d31816 0x163403e815307ba 0xa7c01488251056))) (q (q (w 0xa7e46d8d7a81a7 0xe644af87cb0e1e 0xa406983df8ee2 0x69c5b540d380fa) (w 0x112e248844a8937 0xb0409a8d57047d 0xee42118093058e 0x287c38086e10e16)) (q (w 0x19dc01785ad0016 0x265c24d8afb17c6 0x28bc18a83170aae 0x54c26a813f0672) (w 0xe4c07f807d0696 0xdec1b2409381a6 0xe941ee809c81a7 0x24c419807d0c8e)))) (q (q (q (w 0x22d41ad407d8052 0x155c4cb8677005e 0x3fc26a813f145e 0x1e5443d88a30726) (w 0xa4049807d1a12 0x70c29d858480fb 0xbc45a88cc8127 0x28bc2ab89970cee)) (q (w 0x282444388af0f42 0x20e40a980ff07ba 0xa60a9807d0052 0x2dba03ec24d0ea1) (w 0x6c6f0409d827e 0xd6e25e84e0826b 0x4d224bc1e5092d 0x46c5be413588de))) (q (q (w 0xe1c1eb8cae8c1f 0x18c4074617863a 0x184c25388288cb3 0x1a4e2f58ada8d13) (w 0x284230cc6430c31 0x1b861c386ad87ae 0x1b8e1c28d37183d 0x22ae0538c0b1819)) (q (w 0x386464b82e5177d 0x114a45acc0b05ea 0x22d46988db105f6 0xf9c1f481e503a6) (w 0x383c3f048dd8052 0x1f443eb89159816 0xfa41f381d311ba 0x372246ec02907e6))))) (q (q (q (q (w 0x15e4422884d11a2 0x212a422c8490f9a 0xa446e884511da 0x237601488ec908b) (w 0x213248cc02907d1 0x175c2ea49559156 0x28b62ef8dd89367 0xfa41f381d31155)) (q (w 0x198431089e09157 0xcbc01488cb145a 0x27a2516c845109e 0xd4c2478573057e) (w 0x1c6c08d8c8504f2 0x210c4aa49e989ea 0x7940f489e9107a 0xfa41f38c0b03a6))) (q (q (w 0x54c51686370e36 0x1c6e42284f50052 0x210e18e86470d51 0x211645f83690ff5) (w 0x1ffc01488d103c1 0xb6446d8bbc83c3 0x7841b488df1a62 0xc740a98abb0052)) (q (w 0xf4432385790d02 0x24520f0c029108a 0x1f5c1f483e703a6 0xa40f087d10ec6) (w 0x1ff41b488c483c3 0x78646e802903c2 0xf9c3ff82eb08a5 0x114e01483e903a6)))) (q (q (q (w 0xda41e888430fc1 0xa427a84d508a6 0x1f5e49c8b4688a7 0x78638d845303c1) (w 0x345a229c3d106c5 0xa4455471b82de 0x20ac3b78825106a 0xb9c4538b889087)) (q (w 0x287c36d823f05f6 0x2f8c45a802f1aa2 0x7944cb8afb0cee 0xc5418b83e903a6) (w 0x210c07f8a9f07ce 0x78401484d5027e 0x79631f8c8483c3 0x7860f081db1231))) (q (q (w 0x233231fc0f9198d 0x784401802906d2 0xf441bc41e182a6 0x2ab46b988439272) (w 0x4fc1cc83dd0fc6 0x35f4691484583c2 0xf4c67748ab8aee 0x22d60b789390162)) (q (w 0x124e0f088450925 0x3400b83970e89 0xb643404845802a 0x185a468c3d3070a) (w 0x1bc34f86810af2 0xf4446f89611a72 0xc7c1ee834306f2 0x78426a813f108a)))))))) (q (q (q (q (q (q (w 0x2234538406f8c86 0xf7409f804d009e 0x185c3218b468c2f 0x1bc15887970e36) (w 0x30c0cd406f863e 0x8940394617833e 0xd0c1bc83d111be 0xc7c1ee813f16ae)) (q (w 0x25d415f8c8680e7 0xd4c1ab83eb01fa 0x26ec0a6840f11ae 0x37c408d81e50122) (w 0x19143238b5d146a 0x25640f480730c66 0x1f5a039c1e10052 0xd0c1bc83d11576))) (q (q (w 0xac40a983dd027e 0x1ce18f80730f2e 0x1bc03986470611 0x1be1ee813f063e) (w 0x1ce3b8827f053d 0x1cc1c283d3053d 0x2cac5c683110ee2 0x253c1ef88210c72)) (q (w 0x22ac45a875b0042 0x209441587710052 0x1bc0f0895f0562 0x2cb44a740738926) (w 0x1bc039883303d2 0x24d2014c1e10052 0xe4c0f0406f8476 0xb742da40298052)))) (q (q (q (w 0x7841cc8bce80e7 0x22b40f083990f96 0xa60f083dd0052 0x2461ca838f0f95) (w 0x7841cb8d89103d 0x20e20f2c1530052 0xa40f081e50726 0xa3c1c5402982a6)) (q (w 0x3ac6fe41e187a6 0x11d439041e58672 0x7964a381e4853f 0xe564df865318f1) (w 0x23921efca0d0b69 0x15544e1449381ee 0x18bc26481348e37 0x1fc216803e826b))) (q (q (w 0x85619682148f2f 0x1f5e1d382e518a5 0x104620784110a01 0x18a2455c617127d) (w 0x69c6b648b581b2 0xc741b6836291af 0x24560d8886e91bb 0x88e111822706c5)) (q (w 0x14fa113c52302c1 0x91c20c49198992 0x32bc59d8abb12ab 0x199c1e88a031272) (w 0x93c4aa4975863a 0x16cc438834292ab 0x13431d49bb8692 0x24e40b781e08c77))))) (q (q (q (q (w 0x103c39d8cb683c3 0x2f448986b5131a 0x11dc30f86510366 0x198c62b859b168a) (w 0xb045ae8c7b0cca 0xe642aa8a331622 0x46c20840bd83d2 0x11dc32889130772)) (q (w 0x1ad438286650cc6 0x236421e84328823 0x534011810d0986 0xe4c1dc811b0292) (w 0xa42ba86370822 0x1afc38a859b017a 0x1ad4382873b0d36 0x165c0d98b4516ba))) (q (q (w 0x325c63c441183d2 0x19d41608c408867 0x179400d47058cde 0xa341c248d98bce) (w 0x28b607c8c2e93d3 0x28be4048b7515f1 0xef657f827f0779 0xf9c1f481cf1819)) (q (w 0x15444df4a3598f6 0x3282538cc970cca 0x191c2294aad834e 0x906192824088a7) (w 0x359255dcdc30f75 0x19c41f389790c0a 0x193c0638635144a 0x2b6e1d0866495a3)))) (q (q (q (w 0xba44894af18bbe 0x35bc0384af985fa 0x2cb6132835895fb 0x1d725a4c6f70745) (w 0x219a5b3c90f124e 0x2cc59046418c82 0x293e07e8a4e96d7 0x9ba5b8cb3b16cd)) (q (w 0xbf41394b9b846e 0x1e5a5dec0611773 0x132c3ae8de9006e 0x22b427982b109da) (w 0x13aa3cbc77911d2 0x4c00d84150832 0x20c25dfc46f003a 0x1dc25e0c06d0c6e))) (q (q (w 0x2f763bc8bcf8726 0x6244898c0d1629 0x28d258acc5d18f6 0x36c40c48b150752) (w 0xd540d7812297e7 0x82c4984c0986b2 0x349a105c4090802 0x2bc2617c3c70252)) (q (w 0xbf435a4c478aaa 0x8e44714c4f85d2 0x18c4fb4c578462 0x386460589be93ef) (w 0x381c3ae4c63992e 0x2c615880b10fe2 0x66c03f816f0eb9 0x23a43f8c2b10342)))))) (q (q (q (q (q (w 0x177c65589929907 0x1fc440488e91327 0x32162c6896910c6 0x20220c9ccff0325) (w 0x321411b8c878fe2 0x25a62c687af12d2 0x264a5a5c0eb1695 0x16d2642c39d046e)) (q (w 0x322627884c91556 0x20fc3ae816f127d 0xcdc1178c89085a 0xac4387883b0626) (w 0x322e404885d0ef2 0x18c3878a1b0299 0x1e5c28e885710be 0x72c10388db1916))) (q (q (w 0x1de46428809190e 0x1e5e431885d12d2 0x1fc440488e91601 0x3fc42b89b50396) (w 0x218a3cbc9690f2e 0x22aa46dc809190a 0x20fc3ae88ab82de 0x1de43f88c89085a)) (q (w 0xe9443749698562 0x39c41d810f1272 0x5bc26582150f72 0x25a4126875d065a) (w 0x288c4ab47b98562 0x2a643ae87af1272 0xac43bc822f049a 0x22ae19688aa92d3)))) (q (q (q (w 0x2aac058842b0911 0x1d7403f819f02e6 0x72c2cd849d1156 0x25a415887790fe2) (w 0x1ee442e86410a9a 0x2c646d879710c2 0xc8c190842d0eb9 0x192427786310857)) (q (w 0x190605888230a3e 0x208c508842b09dd 0x37bc3ae442b8162 0x26ec191832102aa) (w 0x1c42158a1109e2 0x1634320885f0c6e 0x1642215c0b11046 0x13ca320c4cb0c5e))) (q (q (w 0x19044114797884e 0x10ae21586418162 0x1d745b3835d06f1 0x19045ab8247049e) (w 0xd7605888230856 0x2b32215c0b11b09 0x358214bc2970532 0x2cec0f0816f08c6)) (q (w 0x365418f8afd0b22 0xa66016842283c3 0x10ac40485df10c5 0x16444218b708857) (w 0x208c5518867063e 0xd7442e854d0162 0x91c0f0435d8856 0xd7418f8d89068e))))) (q (q (q (w 0x2c605888230b1a 0x53a0f0c3ab14ed 0xeb418a833d18d6 0x2c3c19c83ed075e) (w 0x32821aec1db01ee 0x9bc13a81a7058e 0x25b4330442b87ce 0x12a42ca45918cc6)) (q (w 0x194c2c9829e8c83 0x317433086650c26 0xef40ce429f8bbe 0x1fc661181108f73) (w 0x276a05ec0bd17cd 0xec45e148438a9e 0x1cbc357868d0aea 0x9c23984230e16))) (q (q (w 0x210c21f80b7022e 0x247458689f30b2e 0x18e407c814f0292 0xafc47b40b78a9e) (w 0x15d61e0885a88e7 0x210e08b81cd0291 0x235242dc1d91a81 0x45c0a4849b0352)) (w 0x247605c8b2091b7 0x23424b4c31f1a99 0x96d8b0a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,89070240825456),(20,5704785945),(24,435807185773713841939580190773),(33,237708971094752496350132379657),(50,9740061028098951421956),(51,9740205143287027277828),(52,9740205152083120300036),(54,974901),(55,247727119315140613),(56,1144037463540572278),(57,981892482517467299),(62,9371725202900569440382),(66,108312365498509),(69,67078262849581),(72,810733699196231725),(73,123160269340827),(74,14942214005766452543494),(77,9371954901324368175222),(78,105565331562521),(82,122106009318114567425245218),(83,62128111853628),(84,95668115996806),(88,7084256855972928553001),(91,164712784223680807718443140182350380605446),(94,53330676260889),(96,129756667682949),(99,8523808833),(100,534854781217969167059611959432),(102,105015240040582),(105,609124534778335603160186552470),(109,4990007617582793217391283436707893),(110,62128917159996),(111,117658147291287),(136,160626238498441842470970558828871288004614),(138,1764762774112797123438590556241924),(140,887309743919513732),(144,10256632915856673923090),(145,10256777031044749778962),(146,10256777044239291965458),(147,2292152471272811777832453694193670),(149,114345842532034600351768466014761019031556),(154,1108014165489508556),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(168,963871487609299096),(169,8523522113),(175,109413420777604),(188,986377389238960260),(196,62127574843421),(201,17613995142108063862293942750299602948),(202,4787084473647715318661357548838938),(213,4686004453566807531547),(214,38387748713306718195802153),(224,981882586711425170),(226,4685981954812607651913),(228,292768064196681769),(240,2576158197089522239056140493561862),(242,982944340682463584017373511684),(261,9445602261634255102086),(266,8265006131268627398803),(269,10773146265066383122436),(270,4501537023824492797987),(273,9076653869361651818659),(275,8301994201055736569992),(276,1071986469458206883),(288,104465954168998),(289,42373706378274824253722224752373940310),(300,64987621946024666032447634),(301,810735897346932764),(305,100067236438178),(307,292170473846228521325665894420),(308,360328106927726609),(316,423386199433338905),(317,14497259603),(331,4021719004379605180441),(332,1459208065542299669),(335,2292120282715727424737589957238812),(336,860249655597244457),(344,11611168925),(365,6641512467009475428400),(366,130306759041187),(383,33854018572299826645975086),(384,2271823009066154195719340926566406),(388,864791196161425560),(390,544983389372407839),(391,15101255893),(425,34088551759894),(429,50583642480660),(430,2576059158259565033780265447792646),(431,1053962173263577112),(432,855785096552431766),(436,508942496182009897),(447,631423777164700887072454909993),(449,50583239622676),(458,119687567288483964630089788),(474,193137991266166129909121024006),(478,7121222423708645408902),(481,869299743725060230),(487,436895896656183321),(491,117661972979867),(492,270246217769132073),(493,69825498636350),(495,1062978169551364260),(505,4161200135),(517,89070240825411),(520,20937795345362643086277870499471237136),(521,222108463161378),(522,887298196832829572),(523,109412279795844),(524,950348591616016516),(527,99516070887478),(529,1459208065542299652),(530,1459212463857246212),(533,15952318138318416070604506237734453272),(535,7822306791497936380036),(537,119688157584294322664603693),(538,21878194247),(539,1753287),(549,117655663714383),(552,130306758606892),(553,1148519072331612326),(557,14942340130748496445506),(558,95118293155973),(559,923326993851793540),(562,436895897126084633),(563,123615100264523036400721926),(564,986377388634980484),(565,1058434982672908420),(567,128657491853447),(569,3173159763192238555152),(575,292766963879616529),(581,25994524856629262324645892),(585,270246217769000985),(586,508960090381066257),(587,508942496047505425),(588,508960088569380881),(589,34636696854548),(594,2251609938613435822092305500979206),(599,12396644407632368042000),(600,12396716465226405969936),(601,2271867584580155762065474714730502),(602,122606016749714),(603,14027423888),(610,15052948535398095282194),(616,62870636594534725597626501),(617,61662227387347947641569304),(626,144295842330118957532808900163662967341062),(642,414377900465856589),(649,999917878962077846),(652,46732801359901),(667,1270061829732941851),(674,292763116193030185),(677,508960089911697440),(696,12913153249393756520478),(697,12913288357932669026334),(698,140202833797313),(706,1008928926708973726),(707,1144037465621479582),(708,1144037465621446814),(709,1144036915530088606),(712,123314935043138210188722221),(720,544987237797503046),(726,14499438098204019703812),(727,12148121763),(735,118208037331091),(740,140200082071702),(753,277331515939624790701357154348),(759,508966138701799465),(762,1648379043718709294),(763,1648386740300103726),(768,139654017663150),(775,4464535452037144829977),(778,12282355862),(779,10537353361),(780,17114480821),(781,90713736257586),(786,1107986675685179542),(797,118759605084295),(799,47834460299289),(800,436900847076057105),(806,118210453495961),(812,774643327915204617),(821,99516070412328),(826,69826371108926),(827,382843355748802580),(836,6641336832673469333552),(837,163421384845592134983488684036),(838,14352044320389790793794),(839,139653010940059),(840,14094360754),(841,1148553157661286495),(842,14647012050793696116740),(843,14794586003383372529668),(844,14794766178158820032578),(845,14610172612439680614406),(846,15089733908562725355524),(847,131403183644834),(848,10323059685930748125403900486127811574508193628164),(850,3252489),(851,3350793),(852,9076761971146341367965),(854,1148535566952186011),(855,14351918195407746891782),(856,101167217877155),(857,216061149208610),(858,14794640053176776130566),(859,224307486416930),(860,1076457628526428294),(861,1703885825068828578298268649308164),(862,3219733),(863,3252501),(865,3350805),(867,3252503),(871,3350811),(876,3350817),(878,3219749),(879,3252517),(880,1148535566952284338),(881,1067457577238233255),(883,3252519),(885,95118494507120),(886,119988322837214792702468102),(887,140203706269879),(889,382841706145816605),(891,3219773),(895,3350845),(898,172883050740072379654446714704344276664326),(899,3350847),(900,89070240825351),(902,3219781),(903,12282355885),(906,3252551),(907,4686004453566807679023),(909,508960089106022429),(910,33854018603825024037568558),(911,1744450650320982405170890815881220),(912,2150173130585465956269840052797468),(913,218260172464162),(914,193140408490553001469529890820),(918,212949262803023434589264822288),(919,3187039),(920,3219805),(921,216197523877076997),(922,14499618272979467206722),(926,89070240825423),(928,135254024577187),(929,89070240825416),(930,774708206148550700),(931,89070240825384),(932,50583374045252),(933,122105640140007374858846224),(936,1144003375592931454),(938,35738288914461),(939,729668911339962396),(940,963859390498111574),(941,810737003167514676),(942,864780198695960640),(946,954852191243370580),(958,819744202422255670),(960,89070240825464),(963,53332622811168),(965,135254360080531),(967,729666712316706840),(971,14497259725),(985,1008895386771816544),(988,7121222421509420712070),(1001,11946696863),(1003,35737819275309),(1004,1053962173263609884),(1016,1315876009232983848362147609654514664524128262),(1019,1053962173935091798),(1030,869290396399902854),(1033,116561454334093),(1043,959355790870757508),(1046,1062966072104558756),(1055,117110001942660),(1057,247715023881969684),(1058,94567060217917),(1066,29140413947945),(1069,184663529318694929),(1077,1053962173800874068),(1078,16510501047),(1079,34088551882774),(1080,14295793843),(1082,123151745294385),(1084,14610307738023104053277),(1086,7121226932256075022470),(1088,144295842289536806560234485352461299458054),(1090,16577446042),(1092,7121240444705097097350),(1094,140200014823574),(1102,12752167082),(1104,8670793971243444109475),(1106,139654017663147),(1108,140203504746662),(1109,88521223331974),(1110,105563585749045),(1112,118761551667333),(1114,4501537032620585689107),(1118,999917878962077875),(1121,99516876472360),(1127,122060489269405),(1128,1148553159809319087),(1129,436899197472735261),(1130,423386197889835030),(1131,34636696854536),(1132,130306759041171),(1133,391843406231576596),(1134,9076667383459068944550),(1135,17114259626),(1136,1582191373794443236556237485244420),(1137,2150158270771006118228631549427716),(1138,32989040254996),(1139,16510574739),(1140,105564659490869),(1141,9076784471550412750900),(1142,436884902144081945),(1143,1013416030708703366),(1144,270245118056177705),(1145,53332622442525),(1146,15089787958356128956422),(1147,387348603703902224),(1148,8053596221),(1149,311995044932295771764765736966),(1150,67075914039325),(1151,14497259667),(1152,15905800252),(1153,9408852905719825440925),(1154,15053034105989635784749),(1155,14430126258),(1156,135254225862803),(1157,324298208920715280),(1158,14295908485),(1159,12349513875),(1160,9076770979996407218326),(1161,2150158270771006118235229424582662),(1162,427876053152079903),(1163,833265447134036008),(1164,122060489269402),(1165,954858789118541908),(1166,1947304459941309981958837532590086),(1167,2576168112700792003365691481227330),(1168,47834460618772),(1169,8302007716801951219848),(1170,14698610901),(1171,12349513891),(1172,140200686010522),(1173,572010485164548127),(1174,3579091715055656681489),(1175,34088551882790),(1176,106115691053190),(1177,1153061708312879287),(1178,30240126828564),(1179,53332018692116),(1180,12751970451),(1181,130306423800013),(1182,117112082899085),(1183,801729254693929094),(1184,882795695106170965),(1185,1107991623554752662),(1186,53332018855968),(1187,14647012061241271173124),(1188,572024229395619902),(1189,8302007697010741919880),(1190,14497276117),(1191,98960409075752),(1192,684613119762669589),(1193,120409476751517),(1194,950359038251647110),(1195,140200551514246),(1196,1008900880973963325),(1197,8744639491584524615813),(1198,120408536825988),(1199,98967589756989),(1200,12282224797),(1201,21103969179245190470663636960839802886),(1202,6174507059),(1203,882800645257625733),(1204,140200686035114),(1205,69825297104947),(1206,631423777238573487293134659742),(1207,40136872591377),(1208,531476438915391510),(1209,981896881704902803),(1210,140200014946461),(1211,69826907758642),(1212,8523710524),(1213,7121267466302190198918),(1214,3286111874179291240596150509764612),(1215,571992890830938160),(1216,7121267469050499432582),(1217,14698586308),(1218,118761551708365),(1219,90166463733780),(1220,50583239565331),(1221,4501537032622934736915),(1222,311984466277931287501548421126),(1223,12349513892),(1224,106115020128409),(1225,508939746798837796),(1226,12953510042),(1227,382838957232390169),(1228,64874877435911),(1229,508960089106333704),(1230,328785314464317460),(1231,8707786537483153735837),(1232,117111747092643),(1233,130305886519453),(1234,88515048603696),(1235,13758660749),(1236,101167352012950),(1237,382835108740366361),(1238,7099135544145080955622219556569110),(1239,1148541612991053984),(1240,382851052867067929),(1241,130857655681133),(1242,328785314934104084),(1243,738650267977228308),(1244,3578997135614385790996),(1246,3579096243393221804052),(1247,14610298737421724516418),(1248,72241139578356694281363497),(1249,508960090381426720),(1250,3579051196402905620505),(1251,292766964148150304),(1252,18611402986106112290205841887171256357),(1253,12148162733),(1254,50583374045204),(1255,572010483352567839),(1256,968371786755547283),(1257,14456936645536870513363243336462368772),(1258,8707786535833684967581),(1259,14462598659850004201478),(1260,508942496047669280),(1262,140203572158634),(1263,869292046472691846),(1264,391847256133091353),(1265,91812442480648),(1266,85769222201372),(1267,414377898519330836),(1268,129205368406179),(1269,508960089106317320),(1270,4169401049958951755801),(1271,2292182183344911901483935348277254),(1272,30240126902308),(1274,53332018872340),(1275,3136275284443231682585),(1276,118761551593651),(1277,7969952814327645249700),(1278,436889300727308305),(1279,531454996156563478),(1280,14430150839),(1281,1482916),(1282,15053020595190753755202),(1283,64079451742694310860136532),(1284,1144019866924589109),(1285,67076719345693),(1286,128657491927237),(1287,436895897126084637),(1288,17114480818),(1289,247711724743057416),(1290,237708969987889299084955287558),(1291,391843405828882440),(1292,117659959255191),(1294,3252549),(1295,14351864145614343290884),(1296,247722721268752392),(1298,69826907979838),(1299,531478088451285062),(1300,10738704531),(1301,508966136889843753),(1302,3579060210200169652249),(1303,475420963065122413234861973529),(1304,10256772556582583205911),(1305,8523579452),(1306,2292105426830793112892672305242118),(1307,50581092016169),(1308,50581561843748),(1309,508966138030923824),(1310,531472590490353686),(1311,67626139820100),(1312,50583239688252),(1313,50581561778216),(1314,62128581476397),(1315,680108421227929685),(1316,3579091706258489786385),(1317,30240126771220),(1318,97317517762705),(1319,414377899861417989),(1320,1153061705292841120),(1321,5704687645),(1322,9371815289185559822430),(1323,6420246148357993767059),(1324,117659958976631),(1325,12752101539),(1326,15905800284),(1327,824253850101874822),(1328,508967237542289425),(1329,311984466314865308045613858822),(1330,1582191373794258791633498526580740),(1331,99516876472440),(1332,140754603040958),(1333,1067457577238274221),(1334,1947304454500553425822304321011718),(1335,1582186419313723367543556622385158),(1336,980481155690224489859322970157),(1337,135253219131503),(1338,633902378211305077523855327257),(1340,130856313733286),(1341,7969885235041178214486),(1342,35666890761363059643064389),(1343,131407545245776),(1344,1058441031597719692),(1345,77378373727311667429376134),(1346,2576128491667288936085706539925510),(1347,14757827656764711682078),(1348,122602056810528),(1349,999917878962176150),(1350,140754602934462),(1351,1153061708246114494),(1352,4169401049959085973529),(1353,382838957366747165),(1354,46732935602205),(1355,12752167066),(1356,414377898519330841),(1357,12148162597),(1358,1053962173263740972),(1359,382838957232504857),(1360,414379000178581529),(1361,8523710556),(1362,2292174757820739162940200003551238),(1363,129205368447149),(1364,1148553160682094782),(1365,1067472971340554304),(1366,237708063920772435063622270985),(1367,74357719304142844427124758),(1368,1053962173263904832),(1369,7969822202790015131801),(1370,16510501027),(1371,8191327264457341984921),(1372,1053962173263806516),(1373,954846692409614360),(1374,67706229201539848389935200),(1375,1825610005946804693134737693458438),(1376,94565315731500),(1377,923333592666693794),(1378,382836206641291283),(1379,864788446845427856),(1380,12961311734124079252163651856108781572),(1381,8670771450496058425507),(1382,328789163828871193),(1383,436871705521192977),(1384,571993440922353724),(1385,67077457846357),(1386,32040186972370535933067268),(1387,752166012648308758),(1388,46732801187860),(1389,59379802284061),(1390,99516876472432),(1391,436899744678412305),(1392,91811972677640),(1393,32988905840659),(1394,109414628065353),(1395,172882219932017626141809767078320173989894),(1396,2576128492272047016320048250077190),(1397,973056536625236998775969464324),(1398,131399223705648),(1399,436895898602283033),(1400,62128581353501),(1401,1482789),(1402,1053962173263822902),(1403,119688341966159519812812806),(1404,18777495598732707710884511605890203654),(1405,1677885447),(1407,869290396399935622),(1409,119686534126683053747314694),(1410,314460346467232055938534055942),(1411,101167217918125),(1412,869295345544609965),(1413,508942496047636512),(1414,53332421550100),(1415,292768064196550681),(1416,436884902009765913),(1417,4169401045560368373785),(1418,2292105423808441647841155706232838),(1419,101167217877125),(1420,119311239938145),(1421,172883715414947215111058485853499808677894),(1422,8523792463),(1423,10846928736112460767240),(1424,1947304459941199242945950717706246),(1425,572024230804463647),(1426,572010485097603098),(1427,6678527593585029709868),(1428,101553938307238249435103248),(1429,292768063391211537),(1430,35665341045686590859681814),(1431,7583834119),(1432,727925065295653521294035722245),(1433,105784551419031454325391380),(1434,65289853522529362294055046),(1435,46734747738132),(1436,508960090515742797),(1437,12148162693),(1438,310774765319299077),(1439,824253850101948550),(1440,1747438441694011396),(1441,490942942623146004),(1442,6510207008),(1443,9076599814069012185220),(1444,14499429105850453950492),(1445,32988905807891),(1446,1787970838340345860),(1447,67075914080285),(1448,1837510434241421316),(1449,7583948848),(1450,292756517445337105),(1451,105565264314520),(1452,106115154485426),(1453,12953510069),(1454,2147688455),(1455,572010485097603104),(1456,328785315336847385),(1457,1260143204541892748177337737138282786090696708),(1458,26391030841349),(1460,12349513848),(1461,1947304459941199242945950717648902),(1462,106115154485412),(1463,105565331562648),(1465,118479416146543790589607942),(1466,864785694038827049),(1467,819754096349077556),(1468,1153027620230922289),(1469,69826572197933),(1470,544987237797502998),(1471,128657491853424),(1472,270245118056046617),(1473,1765480330611736622),(1474,26391030816776),(1475,123159866671191),(1476,119686534126683053747281926),(1477,10967185769380489306516867143272808452),(1478,19607695129203419520865495694713159684),(1479,247724370536202275),(1480,247724370804678691),(1481,8052280037359399938320097612021766),(1482,53332622581777),(1483,425883413369146834369548369936),(1484,7584186447),(1485,238717171549937702),(1486,100063477383175),(1487,824253300076871724),(1488,6174711875),(1489,99517815881782),(1490,1512804170622910521365),(1491,6510313551),(1492,508966134742261777),(1493,508966134272499729),(1494,67077793349709),(1495,67077793292365),(1496,4686022498755535527998),(1497,508936997617082376),(1498,328801260268757017),(1499,436879402505281544),(1500,508929300431511560),(1501,292766963879583761),(1502,508946892819054609),(1503,1053962174069383372),(1504,117659824758903),(1506,6107603012),(1507,436900845800628241),(1508,14430150837),(1509,12349513861),(1510,6789217068524404834328),(1511,98965106729021),(1512,95118494507141),(1513,571992890830872617),(1514,4501537032622934777875),(1515,69826236915797),(1516,19042611016973841802141704),(1517,69825498619964),(1518,105565196967997),(1519,35738289020969),(1520,23576045938032255156076560),(1521,116558433640501),(1522,328785314866995220),(1524,110621361583210181670862894),(1525,14228693133),(1526,61026049794084),(1527,65427451944989),(1528,53332488216599),(1529,279798025367241412090588798982),(1530,122604070289470),(1531,46733270949908),(1532,67076719550524),(1533,69824693108765),(1534,572010484829167641),(1535,4501537039771236974642),(1536,1582191373794627735529869023584265),(1537,508942494772469785),(1538,6678496064539347533868),(1539,12349513772),(1540,688330328327437770552456183826),(1541,6107603004),(1542,18777171050467883509459415511735713798),(1543,572024230268117079),(1544,9445881518899972260015),(1545,14499438109751106387972),(1546,129203757678755),(1547,262469585527588075253608267780),(1548,9076622342513851834518),(1549,4685968438514153873433),(1550,571992890495377430),(1551,128654404575399),(1552,529890325310404170320494034966),(1553,436884902009823263),(1554,7969952807730374017158),(1555,14430126243),(1556,14497259699),(1557,1058441031262027910),(1558,4169292959168036372505),(1559,77078097667812220329992339),(1560,4169292948172920094745),(1561,508967237542551600),(1562,11990680904179520684036),(1563,205521622862499596563317391364),(1564,3578997142212260896793),(1565,1582208708279871308746537518120969),(1566,423386197889835033),(1567,1582216135920475978430958513922054),(1568,2576170576490284032236265043787782),(1569,118761685950660),(1570,99516003221528),(1571,62128916897821),(1572,4501428942933745917978),(1573,436899745752399889),(1574,508960090515644448),(1575,121198982731834944844447750),(1576,104465886896278),(1577,35738289045549),(1578,12961311758884995842554548889969729542),(1579,17614096554156082120578501895277133830),(1580,119988322837214792702394374),(1581,2576145827663652890332513010057222),(1582,7584178236),(1583,436889300727177233),(1584,21103644591356310488466182758950109190),(1585,14610204155231674531885),(1586,12215214247),(1587,106179065827373837923690248959914928029700),(1588,4990002658265853808806547877462162),(1590,2150175607069896720337866078683142),(1591,1004420376862843026),(1592,436884902009708561),(1593,982952199622686833986762907654),(1594,144295842289536806560234485352461299482630),(1595,3579091732649990455313),(1596,119688157624837165476757564),(1597,6107398173),(1598,6510305340),(1599,12349513901),(1600,973056536625205464232729034756),(1601,7084270386560805347381),(1602,62125964107817),(1606,4990007617582793537179848369430674),(1607,1582191373794258791636246970105860),(1608,3209981194294838632456),(1609,14462814860124271362078),(1610,391847256133115929),(1611,7181140013),(1612,83567246286872),(1613,62129654865929),(1614,866596112242180292797012377630),(1615,64877494984711),(1617,1338767789881998520019520950681604),(1618,140754602696879),(1619,572010485097562141),(1620,436893148413927445),(1621,7248248883),(1622,53329870954521),(1623,17114480823),(1624,508960090515800137),(1625,59379802611732),(1626,32989040255012),(1628,106115020243097),(1629,106115020038291),(1630,128657357709523),(1631,508942496181952553),(1632,69825498415133),(1633,87421711753356),(1634,963840147165290563),(1636,3579091715055656665105),(1637,9445881518899301408958),(1638,119988322837214792366735364),(1639,328791912003870725),(1640,69826572156973),(1641,2576145827663652930864909656391686),(1642,7951019038277249810684646955024390),(1643,7822284272946888998961),(1644,77078097798420457411928226),(1645,572019281593294933),(1646,53331682893849),(1647,100617461899411),(1648,720662262378012805),(1650,1153061708850118839),(1651,69826908110942),(1652,9371774751292563538046),(1653,864774695432921112),(1654,99517748887592),(1656,1144009423846613118),(1657,123616244075262640916799494),(1658,1008904733694394464),(1659,1144015472569761918),(1660,9076626847213796319398),(1661,57430765657770610398552216),(1662,1107991623554752678),(1663,46733271146515),(1664,508967238280421393),(1665,7859200273597773004828),(1666,118761551708293),(1667,14027366544),(1669,4169401045560368406553),(1671,972878684850667652),(1672,69824693051421),(1673,4353724369459785146409),(1674,855784546461073558),(1676,9371675658906151977086),(1677,292768064330965033),(1678,15838847109),(1679,12148048019),(1680,436884901540003869),(1681,122060489244829),(1682,14698127500),(1683,74356059205296692592320662),(1684,119988322805682997972582406),(1685,97868145991827),(1686,59380138090556),(1687,119988322859732790503743494),(1690,106113409360005),(1691,130307900031154),(1692,120409275383965),(1693,792729753295814796),(1694,819684821747048457),(1695,129205569732783),(1697,436871705521209361),(1698,572024230804963375),(1699,12148162723),(1700,15771918490),(1701,14295654533),(1702,140200686010538),(1703,15090098717725802151940),(1705,163424407381511107640194809860),(1706,38387748713332559537995867),(1707,328789163828887577),(1708,50583239335955),(1709,414377900465627161),(1710,783714856385847430),(1711,1507509),(1712,918828892520923268),(1713,98960409002033),(1715,69826236653621),(1716,864791188107345973),(1717,869818907756448972893133702926872613063016452),(1720,35737685082132),(1722,15952662971469630844290526728861974534),(1723,4353679326865300561939),(1724,4169459609948582846505),(1727,69825498357789),(1728,101167284011060),(1729,14295908517),(1731,3578961117263801163801),(1732,1482925),(1733,99517749092515),(1734,7969822190145161535621),(1736,65427452108860),(1737,100617462104217),(1738,12282405017),(1739,292763115857453076),(1740,100617461989529),(1741,69825498292253),(1742,4169401045559898611737),(1743,18777576743217334738390387318365290502),(1744,531472589483319315),(1745,17614096554156082120614530692296097798),(1746,292763115857453088),(1747,51683154108442),(1748,7895981112923118575639),(1749,25994598652619354292748296),(1750,7121298996998213705881),(1751,12953493657),(1752,508942496047751215),(1753,8633945519092231610522),(1754,17248551009),(1755,4686004453566807547935),(1756,18777536178398127435049539423862718470),(1757,14430150809),(1758,119858378547347),(1759,292758717542432797),(1762,4686004472810408919062),(1763,292768063659778077),(1765,135254360367282),(1766,12148121733),(1767,69826572361793),(1768,119988322769654200953618438),(1769,382838957366747161),(1770,1067472970535247924),(1771,12147687468),(1773,69824693149720),(1774,130307899932826),(1775,531476439183843350),(1777,135255903879334),(1778,74356833860430607252635710),(1779,14497259653),(1780,887299847174111366),(1781,101167217918085),(1782,119988322859732790839287814),(1783,108312634040453),(1785,1720503),(1786,4685909891718998056985),(1787,35738288889881),(1788,89070643503128),(1789,64079820677573586363383892),(1790,119988322805685195720671236),(1791,270245117720428549),(1792,982950083301499211987248365574),(1793,8634058119527202332700),(1794,12147621932),(1796,810735904393429036),(1800,4362477613),(1801,50582702751789),(1803,131403183644839),(1804,46734412054573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c2cc85430949 0x6b2336c66d0bda 0xbc439941ad8762 0x276e2ef8a2a9377) (w 0x27ce32985430cbd 0x9dc32989050539 0xe9447a83850b22 0x2f7c61187d718e2)) (q (w 0xe645f94a1b85da 0x28ae3eb8c3e9447 0x6bc05a80251ad5 0x5240a783e907da) (w 0xce418a833d03d2 0x2bf607d8dfe94ef 0xada0f2c43303ca 0x2bfc1de827f032e))) (q (q (w 0x100c18389308867 0xb2c3084b018812 0x316c382860c96cf 0x2f0e6fe8c6296e3) (w 0x41c33b802f0679 0x2fce17d8d2097cf 0x31342a181b31225 0x31ae17583e31386)) (q (w 0x2e0a38dc1e30e35 0x25e433285510e6a 0x18425c1c9f318ba 0x2f1c0e88c5b0e0a) (w 0x7142b285530b32 0x238a0e8c4a7194e 0xbf43094c718bb2 0xc941c24c87895a)))) (q (q (q (w 0xdec1bb8c898776 0x3286406897a9917 0x329e4bd870f1019 0xe1a65bc6ed137d) (w 0x331e00c832b096a 0xe141c4832d0969 0x19f433f8cc70d3e 0x31740c48cb6998f)) (q (w 0xb2c50a4cb798f6 0x338e3068613034e 0x2f0a677c42b07d9 0x2f0e19c810701e6) (w 0x240c2898bf50f45 0x1344f087930a3a 0x792481c63900a2 0xaa40d041e5873a))) (q (q (w 0xd761c8835c97eb 0x543b28dcf0f35 0x1dd2684c017001a 0x29cc3384d0d8c96) (w 0x193c31a83a500a2 0xdac1dd875d018e 0x5c00a800d064a 0x134027888d0f46)) (q (w 0x1e6a3bac7751a1a 0x22a42374d0d989a 0x13432489109a2f 0x35c27f4d2180a2) (w 0x34ce10083749a63 0x1340ad863b0696 0x6526a0c7750096 0x21e42b381670bae))))) (q (q (q (q (w 0x1d1436588f30aaa 0xfdc3b488f10dda 0x1d5c1098ae311a6 0x10419b822f1a82) (w 0x27c04b877f0f12 0x5c00680150f66 0x1dc41898d210f26 0x56c0e5863b0eea)) (q (w 0x2f720b3c04b009a 0x59c1cf87570402 0x34026801502b6 0x59e3b8804b002e) (w 0x6563b68845138d 0x1da4276862f1396 0x56c1b981cb0eba 0x13400a81670c76))) (q (q (w 0x59e0258017001a 0x72c3b48d890329 0x5c00680150eba 0x656025804d02b6) (w 0x1344e68a7b0b2d 0xdcc31d421380a2 0x34cc3ab4195832a 0x1ecc1a5854f07ef)) (q (w 0x5400681670eca 0x18ec3ba8195002e 0x84c08283f68a9f 0xd2c0e5863b0a9e) (w 0x1d940ca87710f66 0x5c00a800d02ce 0x12c026815b0eea 0x9e408d89bc82cf)))) (q (q (q (w 0x163c13d84fe832b 0x46c0ca81491236 0x18e4050809f012e 0x15343b241958eea) (w 0x543d98d210427 0x28321fbc017001a 0x15943a886810ba6 0x18bc25c838509fe)) (q (w 0x153448d84f309da 0x25c00b800d002a 0x543d980a1013e 0xe943c98017001a) (w 0x1e4c08d809f0b0a 0x5c0b38df907ee 0x84a2a7c7750c72 0x543d9854f124a))) (q (q (w 0x1eca2a7c017001a 0x5c00680150a9a 0x2a5c1e087788d97 0x5f40c7817b07d2) (w 0x1b2c48d810d124a 0x53401186970d82 0xc6c2c787510ee2 0x30f46fa8c950632)) (q (w 0x25c3bf804113c2 0x1dd408d80a1013e 0x3400a87b30f26 0x13b4109410d802e) (w 0x654086854f0c56 0x543d983f70f26 0x5c0b38df9001a 0x543218750821b)))))) (q (q (q (q (q (w 0x2fd20cac017001a 0xd0c1a3869f07f6 0x1a0400b831f1a9a 0x3fc3b883a5032a) (w 0x5c00680150ea2 0x31c20cac0290ef2 0x188418c865f175e 0x1043cd819513c2)) (q (w 0x3b407e877f0f12 0x15842af8a2d0eae 0x3400a82790aca 0x6563ba89cd002e) (w 0x2414109c6f90745 0x259432f86950d3a 0x1e2402086210632 0x29d21fbc7750efe))) (q (q (w 0x3f40ca83f70c86 0x3fc014856101da 0x15943a88a2d139a 0x3400a877504f2) (w 0x3400a87b3002e 0x5c0b38df9021a 0x18bc2d98346832b 0x65448d84f309da)) (q (w 0xfde04b80a1013e 0x303c25285ed0f35 0x165427f861f0982 0x1dfc02085650766) (w 0x46c1898359058e 0xfee3ba8639192a 0x22a4492879708dd 0x65448d8051009e)))) (q (q (q (w 0x1d4404b80a1013e 0x4341fb877107f6 0x543d981671bf2 0x66a0cac017001a) (w 0x323c13843f78d1e 0x8bc01681470ed2 0x35641a384df09c2 0x145c3b2862f0972)) (q (w 0x1e241fb86451222 0x7540f381cb0efe 0x157c2cb81dd0eae 0x434028804d0a26) (w 0x1ecc0b38df90eea 0xfee0068015002e 0x145c3b284b91ab5 0x3402680151222))) (q (q (w 0xfda2a7c051002e 0xfec3b8854f0c8a 0x165c0e581dd0eae 0x6543c985130abe) (w 0x543d98051009a 0x5c0b38df9001a 0x79c524410d821a 0x1dfc3c48c0082cf)) (q (w 0x13d429441958eea 0x2a443cd43fb821a 0x7540f3876911ee 0x3400a80170f66) (w 0x199c531454f8f0a 0x153a2b0c7890082 0x18e41ab8359058e 0x5c6fc83fb0eea))))) (q (q (q (q (w 0xfde2b083f68b1f 0xfdc16082730ed1 0x29921fbc77506a2 0x1dd43bf87890476) (w 0x72c1fb892f0ed2 0x1d5c0f481d503ce 0x3400a87b303ba 0x163c0a08935028a)) (q (w 0xfde3ba80171bf2 0xfdc2b0c6490a35 0x1e4c028804d098e 0xfde086852b07f6) (w 0x2b3413882bf0a9d 0x1da43c28a03045e 0x1dc400b8df907f6 0x37e42c7814507ee))) (q (q (w 0x11cc1384145802e 0x34321fbc063159a 0x134324851b0abe 0x3400a87b300a2) (w 0x1e140a284c7002e 0x43429583fb0f26 0x43426a852a828b 0x246c263856088e7)) (q (w 0x144026855f08e6 0x25c05083fb0f26 0x1643c24473813e 0x36ac3c240598296) (w 0x25f402c8023005a 0x19cc1d9834d02ce 0x543d984731a8a 0x18e400b8df9001a)))) (q (q (q (w 0xc6c18c862107f6 0x14aa02cc775028a 0x1914188810d1b96 0x1643a883fb0f26) (w 0x51400b800d002a 0x286a0a2cdaf00b3 0x11bc041876d108a 0x1040d0819b02e6)) (q (w 0x1da43ba877f0f12 0x1d121fdc347045e 0x14ae6df84739b12 0x5541fd875703c6) (w 0x1da4454831f0686 0x1c40868051009e 0x543d9875d00b2 0x18e40a28017001a))) (q (q (w 0x2c2c3cd41458eea 0x12c02681590396 0xd2c3b4837517ba 0x54006875d028a) (w 0x55602c8775002e 0x10447181890f35 0x198c328877f0f12 0xac63d8ae30aaa)) (q (w 0x1dd418983370672 0xfec119876887f7 0x5c00680150f66 0x5143b88313066e) (w 0x17ac61943fb8eea 0x1d443218aaf0f36 0xd6427f82650aca 0x8cc35d80d901ae))))))) (q (q (q (q (q (q (w 0xcdc01583fb0ed2 0x13c3bf80410672 0x5c00680150f66 0x1e4c3c284d5027e) (w 0xc4c08680590a3e 0x1dd431c81450ee2 0x233c041846e84cb 0x15943a888a90342)) (q (w 0x5c00680150abe 0x11ba1fdc051009e 0x6840cd808302e6 0x19bc3168a728a9f) (w 0x1e8c52a83850c9e 0xfec2a788a9050e 0xe743ab87450402 0x1440278265073e))) (q (q (w 0x3400a87b3012e 0x16428f8793002e 0x18e40a28771021a 0x9c20aac1550eea) (w 0x562132c26f016a 0x1343b883fb86e6 0xcda2b0c2010096 0xc4c1c983390fe2)) (q (w 0x1d743bf87890082 0x18e400b8015001a 0x1884569458f8eea 0x137c0168ca28d1f) (w 0x189c18c831b09c2 0x1b2e3ba877f0082 0x35c3cbcc8f0ed1 0x35e3ba877f0f12)))) (q (q (q (w 0x35c4fa84bf0f2d 0x35e3ba877f0f12 0xe0c3cbcd891089 0x15343cb8a408fe3) (w 0x1dc40aa87650eba 0x3400a87b30b1e 0xb43f84845802e 0xd544228bf101ae)) (q (w 0x163c3b886cb06ae 0x153402c813f1896 0x1ecc3ae81550eca 0x18e400b800d002a) (w 0x2a2428d40d78eea 0x1e4c25c83e10c8a 0x1343a484df1482 0x5543b2854d00a2))) (q (q (w 0x5c00680150f66 0x1d743cb8bdc8b1f 0x1b2e00b8015001a 0x31d448983e315bd) (w 0x302c332865108f6 0xea42c786cb17f2 0x1d7403880d7074e 0x18e43bf87890082)) (q (w 0x1d942a680590eea 0x3400a87b302aa 0x34a43b440d7802e 0xcdc328847b137e) (w 0x2fe45208c0b0cca 0xc4c3bf87890082 0x1ecc2a687751312 0x1643ab80d70ac2))))) (q (q (q (q (w 0x5400681550eca 0x2e1c604458f802e 0x24d408388e304aa 0x1a644df86c91a52) (w 0x4343bf87890082 0x18e44c48313027e 0x15843d9854d0eea 0x1d9402c875701ae)) (q (w 0x5c00a800d02aa 0x197c2ec879a821b 0x5543b2854d0ca2 0x5400b800d0f66) (w 0x66c0b98d168d97 0x11c423d8aa30ea2 0x15341008051009e 0x1d5c3d981550eca))) (q (q (w 0x1640068015002e 0x22a43a8479781ae 0x58c0418b2508de 0x434296819b0342) (w 0x14402786cb0f2e 0xe743a287690402 0x1ecc0aa87650b1e 0x5400b87570ac2)) (q (w 0x43606b8059001a 0xabc2c386790809 0xe1431685b50a36 0x20c23782870baa) (w 0x68421785d702e6 0x12e430f865f0336 0x4343a484df0f26 0x15341008051009a)))) (q (q (q (w 0x27c3d981550eca 0x15842c7839d0e8a 0x3402c875701ae 0x166a086c015002e) (w 0x1ad4574841d04d2 0xb242e287850e6a 0x48c33886c50d92 0xf6c3278aa30ac6)) (q (w 0x24bc3d18a5517e2 0x4341d283c110de 0x153406b85611312 0x1dfc3c480410eae) (w 0x1ecc3ba8639012e 0x5543b28059027e 0x16600b8015001a 0x1640a28a530ee1))) (q (q (w 0x5400681550eca 0x1341fd4059802e 0x1d8402c820d0096 0x1a5410940d78c7e) (w 0x12dc24081a0821b 0x135404b85270b46 0x9e42af820909ea 0x1dd419785611bf2)) (q (w 0x5400b80d70eae 0x1da206bc059001a 0x194420e85e31456 0x15645208c0b0cca) (w 0x1045118399169e 0x1dd43c2877f0f12 0x51624084b68247 0x5400686190ea1)))))) (q (q (q (q (q (w 0xf5c0cd4155802e 0x1d5c101815302aa 0x13d426a80590246 0x35c3ae80290ec2) (w 0x35e00b8015001a 0x12c02685211245 0x1440278a788247 0x84e255860a82ab)) (q (w 0x3400a85750ea1 0xe12134c793002e 0x17ac34f8671074a 0xc7c32781551b12) (w 0x16406b879304d2 0x1de400b87750c72 0x15e468487a282ab 0xa43b085210a26))) (q (q (w 0x135406b879302aa 0x35e02c8051009a 0x27c06b830f1235 0x55602c80970142) (w 0x14402788850b81 0xaa4561808684d3 0x341048a030342 0xaa60508097002e)) (q (w 0x5ec2648d83068d 0x17ac13483850552 0x193c18f8a550cde 0x1dd431c80150f46) (w 0x27c06b891b00b2 0x89a134c0970142 0x2832113c20d06e6 0x13c43218ccb1152)))) (q (q (q (w 0x9a43418051009e 0x13fc46a83a50972 0x89c6fc811b0c72 0x28404f80d71236) (w 0x5c0258059012e 0x9a60aa87930eea 0x1e6a0c3c1870299 0x5433084730bbe)) (q (w 0x11ca157c017001a 0x5c3ab82af0742 0x1cfa157c00d002a 0xb1c2b983b70e0e) (w 0x14d44f083590366 0x18e415786210c9e 0x89c6fc811b0b1a 0x28404f80d71236))) (q (q (w 0x5c0258059012e 0x9a40aa87930eea 0x247413a42af8ef2 0xd4c5f68195029a) (w 0xe942b789e11836 0x25a41c287690f46 0xc7c50182a9045e 0x9a40be87890082)) (q (w 0x37e40aa87930236 0x163400b804b044e 0x246c15787790eea 0x25c050809f01ae) (w 0xd2c184415580b2 0x1dd418f813f07ba 0x14ac3ab419582aa 0x1340ad81cb0406))))) (q (q (q (q (w 0x148c3b481550096 0x5400b800d00b2 0x35c48d81950ec2 0x35e04b80a1013e) (w 0x556025804d1295 0x248a0cac1a507d1 0x3dc48d87610a46 0x25c025804d020a)) (q (w 0x552025c0a1013e 0x30a41c241558a46 0x21c64a8287074a 0x2534242879308de) (w 0x6843ba809709e6 0x37e4104819b02e6 0x54025875702aa 0x2c820d2c017001a))) (q (q (w 0x53446b84490176 0x21c420d823f00c6 0xa442a78287070a 0x1e14104858d0f12) (w 0x1b6c64a82c7074a 0x46c1ac8219143e 0x1040d2851d0f26 0x2d2c19b802b0efe)) (q (w 0x12c3ab81551bf2 0xce400680150ef2 0x18e400b80590626 0x89e3ba80d70ee2) (w 0x121414788710709 0xe94113808708c6 0x69428e8793192a 0x25c0d081551bf2)))) (q (q (q (w 0x12c3ab82090142 0x1dc43ba83130672 0x5400b805901ae 0x26fa025c779001a) (w 0x1e6c6058c5d014e 0x343b2877f0f12 0x1da46948017002a 0xcdc025876519fe)) (q (w 0x10400b800d002a 0x35c3b883130efe 0x22a42c5404b8eea 0x20c0a2846f0b4e) (w 0x13c0cd81a102e6 0x82404f809700a2 0x1643bc87610246 0x5162558610810f))) (q (q (w 0xc342b58a8515f2 0x17542f586710cde 0x11bc2e182870bca 0x193c0b98083175e) (w 0x1e8c0cd81a1035a 0x1043cd80870d06 0x1dd431c877f0f12 0x1da409187930f0a)) (q (w 0x1643bc82090ec2 0x21c1ce876c810f 0x21e02580d70ee2 0x1ce41e08b3314a9) (w 0x34a4201811b022e 0x2b143b4837704ce 0x1dfc020819b02c6 0xc4c2c6834b012e)))))))) (q (q (q (q (q (q (q (w 0x4fc02c87790412 0x1dc404380ff126a 0x48e3ba863901ae 0x26fc0d2c54706b5) (w 0x11bc2e187691a52 0x58c0b98083158a 0x66c0d08745175e 0x1e8c3cd839d0c9e)) (q (w 0x3fc49a81230d06 0x5c0068015010e 0x1dc43bf87890082 0x824025877501ae) (w 0x100a043c0590ef2 0x2dac0a5412386ee 0x89e3c480410292 0x246c0aa834b06ed))) (q (q (w 0x25c050809f010e 0x9a63ba80d700b2 0x1e1411383351599 0x163418787930236) (w 0x1e8c1d883b302fa 0xb841a581230d06 0xe9413483ff0ed2 0xc4c0aa8df91206)) (q (w 0x21c48d82090eea 0x1de404b80a1013e 0x35c3b8804b00b2 0xe7c3ab4087802e) (w 0x3400a804b010e 0x12e06b8771002e 0xd2c1ee83750c75 0x246c07b87610a46)))) (q (q (q (w 0x25c050809f1526 0x5c3ab83910672 0xc4c025800d002a 0x1643ba80d70ee2) (w 0x14402788a8810f 0x1e8c5ee81e0809f 0x1dfc3c48041009e 0x1dd431c80d70ee2)) (q (w 0x1da2027c04b07ba 0xe94121811b165a 0x80c1f483ed1bf2 0xcdc050804d0396) (w 0x2f3c0f087510626 0x1dfc0258059010e 0x1dc431c87890082 0x3400a877501ae))) (q (q (w 0x15143b4400d802e 0x153c3ba83130eda 0x12c043804f001a 0x24a2006c0d70ee2) (w 0x18d40634015863e 0x36006879e802f 0x145a020c64f03c9 0x3dc525404b991a)) (q (w 0x13e0068826809b 0x1d92028c2f10c19 0x2efa02cc029104e 0x3402c40878a46) (w 0x1d946e7801e80b3 0x199c00b8071010e 0xf7422f846908d6 0x21e00680590f1e))))) (q (q (q (q (w 0x25e2b48b230b2d 0x122204fc0450e3d 0xb5465040a18852 0x114c69b88df183e) (w 0x35e006832506e2 0x8dc1ce8cab066d 0x307c46e88350ffe 0x34dc32385d71036)) (q (w 0x7a091c8df064a 0x1f8449c8aff17a2 0x1c3c06b87c1195a 0x34431812314b6) (w 0x3447789ae81af 0x35c584883482ab 0x1c3c0aa88c5064a 0x218c46f8123054e))) (q (q (w 0x48e2aa866481af 0x21e411e80ef1bf9 0x21320f0c9f111ca 0x218c1e080d7152a) (w 0x89e2a6866483cb 0x82454789a30bd1 0xe7411388c50d06 0x90e1e085d71036)) (q (w 0x1f02134c209135d 0xc430f82011ab6 0x9a4462854d15a6 0x1fc3dc816b13be) (w 0x24e41218a5b003e 0xf042eb81e50fc2 0x79600688b710c6 0x24e4121cadd068d)))) (q (q (q (w 0x89a134c3c1063e 0xaa62eb881b0742 0x187c57789910f81 0x1f8415482ab15a6) (w 0x22dc2eb88c504d2 0x9fc0aa426992d2 0x15d43564155854e 0x20d418f801504d2)) (q (w 0x796465886303ca 0x1f84134ccad0f81 0x231420287b9101a 0x1a7c0aa82a7055a) (w 0x19f4195883505b2 0xf044428387002a 0x131c50842a9801a 0x79415483810126))) (q (q (w 0x362c1bb409390c6 0x100c20282cd051e 0x24c0aa85230b3a 0x7941548381151e) (w 0x13cc43183c101ae 0x2a3c29d8b7f0906 0x218c1e081e50552 0x24e43183c1151a)) (q (w 0x14ec06bc93b16fd 0xe24316862f0cfe 0xf0454780931a9a 0x98a049c1e510c6) (w 0x352c00f4155859e 0xaa66a6832d0656 0xd1c0ab82691069 0xa9c279895b07fe)))))) (q (q (q (q (q (w 0xa3c24187d30556 0x13244688b7f02f6 0x17441e0890d0c56 0x4425a87e10702) (w 0xa0c56d881a82af 0x48a134c5550bae 0x24ec00d4123873e 0x3400f817901ca)) (q (w 0xa3c0078156851f 0x55e2e887e104d2 0x13c431584c712d9 0xf0469c8d350152) (w 0x2bfc0d04269801a 0x120c134801f0512 0x34e40b58b7f090e 0xf041c081571272))) (q (q (w 0x55e00685d1118a 0x24c2054c00d0151 0x3452f4269801a 0xa3e006893e8513) (w 0x255a157c00d0d71 0x3406642cf801a 0xb6600683c2819b 0x25ea018c00d0061)) (q (w 0x3443e4309801a 0xc3e0068888861b 0x11a21adc00d0831 0x3420a43c3801a) (w 0x1056006883e87f7 0x257220cc00d13bd 0x340bc4429801a 0x10be0068a8282f3)))) (q (q (q (w 0x3092229c00d168d 0x344c0445f801a 0x11ae0068c2a88d3 0x2bfa08cc00d0231) (w 0x34406446f801a 0x12060068b3e88e7 0x82a241c00d1669 0x346f4420b801a)) (q (w 0x12260068d5c890b 0x25521dec00d0779 0x3445544b5801a 0x146e00687b88a27) (w 0x2c02219c00d0865 0x346534527801a 0x17a41568d24801b 0x14ae2e8893b16fe))) (q (q (w 0x20d429581230fc1 0x55c1c380150c5e 0x24c34188c50552 0x175c43183c103ca) (w 0x175c1cf89788127 0x55e18f82428247 0x3c4668123106a 0x25e446641e58fc2)) (q (w 0xe744bc42a98bae 0x206c59d88350a57 0x121c0d0846f04fe 0x21c41348d3916fe) (w 0x174421685d71a6a 0x79643181e5119a 0x2332243cd4b0709 0x3c0ab41238246))))) (q (q (q (q (w 0x48c69a87e082af 0x48e0ab883504d2 0x121a0abc64f1201 0x48e0f288630246) (w 0x796195832d003d 0x14ac243cd471069 0x7c0e082b11036 0x198229ac1e50bae)) (q (w 0x1f842eb881b0742 0x14d40b7864f0bca 0x7946ee85d108da 0x131c4834535919a) (w 0x35e0bc80d68a9f 0x5e61a0890f15b9 0x158628d804d0fc1 0x274447f85230b11))) (q (q (w 0xab429f85610f82 0x132c5bf85e90716 0x24ec1dd884d077e 0x132c06b83870996) (w 0x5e441a85350032 0xe74330456183ca 0x1f84158881a8ae7 0xaa6154839f073a)) (q (w 0x20d44318561003e 0x5e609181e502f2 0x6414182b10381 0x1626265893a8ac3) (w 0x25e41cf8a570fc1 0xefc1f88a03106a 0xe2c1c3827f0556 0x132c06b85890bd2)))) (q (q (q (w 0x79446685d7003e 0x121c15480d78a6a 0x48c0bc80d703ca 0x9ca06bc09310c6) (w 0x1062091c2710526 0x5e6293820b03f6 0xe4462a86ed1605 0x7ee68d83a9074e)) (q (w 0x10aa088c1950221 0x6561c783ed046e 0xd82105c32b19e9 0xbc45cd4293825a) (w 0xaae3948b288553 0xa6a1b0c269070d 0x191c67243bf858a 0x121e11783de87e3))) (q (q (w 0x224a29ac64b0e81 0xc746f54589959a 0x3654419458f86de 0x186625a83468b3b) (w 0x5ac28d463b899e 0xc3e1878419054a 0x20643fe8c851189 0x142e28584368a37)) (q (w 0x9b233cc39d1785 0x146c2ce426d858e 0x18e46d780708b3b 0x20cc463859d1096) (w 0x36bc43040718a36 0x146c41989590d5b 0xc7c13b8d4c8d73 0x23142ef82f1053a))))))) (q (q (q (q (q (q (w 0x1c440c8991045e 0x1c628d88330d72 0x2bc13b8a9b0535 0xe941d48a6d070a) (w 0xc7c5ef89c70fae 0x5f4038886105da 0x4fc40c88a30f2a 0x167442587fd0d72)) (q (w 0x384a038c51b1066 0x21ec3ca8a2b0ab6 0x1ff435c88191146 0x1f7c356859d1096) (w 0x1c628d883300e2 0x2b32057c3a51271 0x20ca13bc2f11536 0x20cc18f851b068e))) (q (q (w 0x8bc2c4429d8a36 0x206446282f1053a 0x1c63fe80710f7e 0x1eca14ec2871501) (w 0x85603882b1042a 0x32d419c811106ad 0x66a088c31300da 0x5bc28dc617051e)) (q (w 0xac410587b30b13 0x3624038420b80e2 0x11bc20c8d3a8b3b 0x41c66646ad83ee) (w 0x368a35ccc591a52 0x32d460580a718ba 0x2af2365c39319fe 0xe940e582b11272)))) (q (q (q (w 0x21d4038836907da 0x1ff40fd87df0726 0x7ee451887b0f2a 0x1b6e0388bd10415) (w 0x1f7c50182490415 0x1e540fd88331446 0x7ee03888a310f6 0x1ec1c989a50341)) (q (w 0x1c44ba82891066 0x280c65b88328e0f 0x2634163826f045e 0x11fc1f383ed034e) (w 0x199c38387df0732 0x21d4451887b0f2a 0x7ee3fe81fb1096 0x11fe1f681cb17a1))) (q (q (w 0x11fc1c98dcd1065 0x1efc60187df042a 0x1c446480170136 0x7ec43a83dd0ffa) (w 0x7ee17e81448137 0x1fc12686ad0db5 0x1f7a038c0710416 0x21ec3ca8071196e)) (q (w 0x26c43087fd1146 0xe7c03887de8417 0x1c604d88610416 0x1c6038859d1065) (w 0x19c433783b11509 0x1c603888c48137 0x150c2a889cf157d 0x15442cd420b9466))))) (q (q (q (q (w 0x120c2764215893e 0x120e66b88b688ff 0x3ec352806911ad 0x29dc1ca8c6b181a) (w 0x2d145ae83ed11da 0x12642a1855103d2 0x30d421240698726 0x1b6e03184468b3b)) (q (w 0x13c2383c51f1885 0x1c1c44f84fd0972 0x106c0368491091e 0x229c17d8b528923) (w 0x2c74457857510b2 0x15345d3457580da 0x226c225857500e2 0x1b6c3db84410922))) (q (q (w 0x1fd4247848d00da 0x28c04c830c8897 0x82610480708923 0x1c22bac68300e1) (w 0x81c03845238a46 0x80e1018070840f 0x1c22bcc57900e1 0x15f403845778aee)) (q (w 0x15ee2bd80708afb 0x1c22cfc59f00e1 0x147403845218a42 0x83610680708a3b) (w 0x1c20fec1fd00e1 0x83c03841f983f2 0x16ae2d58070841f 0x1c22d2c5a500e1)))) (q (q (q (w 0x168c03845a78b4e 0x1c62d480708b47 0x161a2c2c58d0b09 0x163429445878b1a) (w 0x8462c682108a53 0x1a12292c58d0a49 0xe5c6c3458d8b1a 0x6ae31e81aa8b53)) (q (w 0x6b2341c3971a15 0x69c6db41ad8c7a 0x1aa63548cc68d0b 0x26a05bc1dd016d) (w 0xe6451a409b8c7a 0x1c3e5cc8b708e0f 0x1fd238fc579156d 0x1ca64538b5305f6))) (q (q (w 0x1cf465d8acd0f6d 0x2044117824f05e2 0x229c4938c7f131e 0x222c225882b0fea) (w 0xdcc36d87b68e7b 0x1fd4247848d0e7a 0x2164445844b1056 0x8340ae444b8e52)) (q (w 0x123e3338686891b 0x1ca63d480291011 0x18c239ec5810a7d 0x278c1b3453d8a7a) (w 0x52c0a7810f0172 0x31c432474180ba 0x3c00c82508ec3 0x1db64a888b88ed3)))))) (q (q (q (q (q (w 0x2632392c44b0e49 0x112c47047718896 0x1de622588fa8eeb 0x27ba3bfc44b10f1) (w 0x112c56447858896 0x1a6e225869a8f13 0x29923c9c44b137d 0x112c35747958896)) (q (w 0x25622580948d5f 0x1ad23cbc44b13ad 0x112c47a46b58896 0x1e7e2258a048f37) (w 0x1a6239ac44b0e69 0x112c34646998896 0x116e225845a8d1b 0x178a390c44b0e41))) (q (q (w 0x112c48945e38896 0x1ece2258b728f47 0x2e323dbc44b15ed 0x112c59047b98896) (w 0x1f4e2258ae68f7f 0x139208ac44b0229 0x112c53144e58896 0x1fc62258c168fbf)) (q (w 0x319a3fac44b18e9 0x112c61b47fd8896 0x20462258c8e901b 0x303240cc44b18f1) (w 0x112c66a48278896 0x20ce2258b029057 0xed241fc44b14dd 0x112c67943b58896)))) (q (q (q (w 0x212e22589d2908b 0x310242cc44b1609 0x112c61f48618896 0x21e62258c5490eb) (w 0x2722396c44b0e59 0x112c440487b8896 0xc06225830090fb 0x2e22440c44b1ae9)) (q (w 0x112c61d48898896 0x224e2258c609117 0x238a259c44b0965 0x112c482489b8896) (w 0x228e2258c56913f 0x2c52383c44b0e0d 0x112c55648a78896 0x1c1622587049157))) (q (q (w 0x318a457c44b15f1 0x112c62748c58896 0x23262258a70918f 0x2f820c9c44b0325) (w 0x112c67748cf8896 0x78622581e091a3 0x10214fc44b053d 0x112c05b40418896)) (q (w 0x49e2258126816f 0x10aa469c44b1705 0x112c511442b8896 0x74622581d091af) (w 0x16421aec44b06b9 0x112c0ca45918896 0x19e62258678832b 0x1b2a088c44b0221))))) (q (q (q (q (w 0x112c10546cb8896 0xe5622583948417 0x1efa225c1291831 0x362440a48e18166) (w 0x23be2ef8aa291c7 0x183414f82cb114d 0xe5c1f681a70bbe 0x23ee50e879291eb)) (q (w 0x24064038c310fd5 0x240e4048c310fd9 0x1f1c0b7861706c1 0x93c1238747188e) (w 0x185e1178c31067e 0x204408d802d0295 0x9c422482fd07ee 0x18c5668a91176e))) (q (q (w 0x1d1440587e701aa 0x8bc1b689010c2e 0x93c123833f1396 0x1a0c3f343f7894e) (w 0x8bc1fb8903185a 0x67a19fc33f1396 0x1a421fbcd61127a 0x14ec2c34617863a)) (q (w 0x146e0b9851a8d07 0x240623e85c50bc5 0x66c0d0816f140d 0x104c45a49038562) (w 0x251c45ac45b1136 0x2416036879318b2 0x241e32285790cfd 0x1012488c2d70151)))) (q (q (q (w 0x249c3b249138412 0xc7c1b9890f1676 0x112e325844a9237 0x7f60fe820f0151) (w 0xf4442e88d7108d 0x83e3c688730782 0x1fe20ddc1bb1221 0x30c0dd491185f6)) (q (w 0x16d20ddc2bb056a 0x9a41c248139026 0x248e44f8d2c923b 0x249c4878bcb0ec9) (w 0xa7e14f83ec9263 0x24ee2ef82f11475 0x362440a87f9111e 0xe844bc493d916e))) (q (q (w 0x362440a893f8bbe 0x331a4a5c8b70fb6 0x1f6c6c488b7041e 0x83e4a588bb0c86) (w 0xc7c1e089070d51 0x24f6321893d1b12 0x21742418397053d 0x20540be8873127a)) (q (w 0x83e45b820f1b12 0x1832241c2070151 0x9dc3dd493d8bbe 0x25e213bc31f1236) (w 0x177c13b885d072e 0x1fe46c488b7102a 0x83e10788bb111e 0x9d213bc8f518a5))))))))) (q (q (q (q (q (q (q (q (w 0x1e8a02ac2fd00aa 0xe5c471494b8a86 0x11ec33c85e291c7 0x290433289650ca2) (w 0x38024a6cc0b0cc6 0xb419e495199fe 0x36b467d4955805e 0x12a4abc3bb132a)) (q (w 0x2ee24acc62f0646 0x1b44ff495b80ba 0x25a61ce846492bb 0x1ab24b6c9390ea1) (w 0xef40cb816f00fa 0x21203ec2b119e2 0xa7415a85b5060e 0xaea042c2870bca))) (q (q (w 0x28e203cc30700f2 0x5d405442bb873e 0x33a20bac32d06c2 0x24d21dec927121e) (w 0x1e2a356c23b01f6 0x2c5c3ab478b8646 0x1a64543497b921e 0x19c41ab85ed0362)) (q (w 0x52a4bec64f144a 0x25ea470c14911c2 0xeac56846b18d62 0x26062b28b9492f7) (w 0xc0a496c565125a 0x10f413982711ba2 0x1abc34d85990de2 0xd443e3892d107e)))) (q (q (q (w 0xf7427e84ff023a 0x35143b187d1027e 0x25241d986350aca 0x9cc0918302931b) (w 0x8c469483a2931f 0x263c02d86950442 0x188c2e285cd0cc2 0x2184607898d0bea)) (q (w 0x1e1c37d86f10ea6 0x1abc04a869b189a 0x1e94496883f0d6a 0x46c08e834d06a2) (w 0xecc3b187d10aca 0x8861d587cf0762 0x32c462d84790891 0x222c3b187e1094e))) (q (q (w 0xbc2ce45cd8fa2 0x1904224827508f2 0x222c2e684a91302 0x13041ac8c0f04aa) (w 0x2df4313861f0986 0x18e41d9822109fe 0x8863b187d10aca 0x226c38e802f00a9)) (q (w 0x1654224847910c2 0xb2412a888b094a 0x195408f811d06aa 0x235433a896b0cae) (w 0x1d8c3e882211292 0x1652110c5650c72 0xd3427f44798176 0x2604664434d8c4e))))) (q (q (q (q (w 0x28842d644c18aca 0x8e613583030472 0x33140e8883f1899 0x7462b28c9f09ea) (w 0x1e1c2ca8553107d 0x9ae2f68c5b154a 0x1e9a181c4790b2d 0xc0c4854479922e)) (q (w 0xecc2b2854d0b42 0x1e8a2a9c3db0762 0x5fc2e2849f1892 0x33045e38aa30b2a) (w 0x193c2b2855511e6 0x46c6ef87a282ff 0x16542e2883f093e 0x18e455185970606))) (q (q (w 0xec41d983ab0aca 0x177c402449f87b6 0x260420287d3061e 0x303c3368c5b0396) (w 0x15542a185510f96 0x20a42c68835038a 0x20943b788230c9e 0xecc1d583a50cce)) (q (w 0x230a2cec3db0762 0x280c1178a290982 0xecc2a185511636 0x13d466281cb07b6) (w 0x15946268639193e 0x130411087c68983 0xf6c33481c50bda 0x9ee294827a8443)))) (q (q (q (w 0x357c2e583730c52 0x150c2a8820f123e 0x18e41a6849f0a9a 0x218c334856509ea) (w 0x21fc3cc83db0756 0x886333858d0442 0x1594110863919cd 0x12e417f86288443)) (q (w 0x127c2a1855109da 0x13d466286690762 0x15941ed834d193e 0xb440842ff8c72) (w 0xd642c984c30892 0x52c0a6816709fe 0x1eec24f80630236 0x13d466283b30ff2))) (q (q (w 0x15941ed834d193e 0x5fc673434d8c72 0x159464f84f5198a 0xf6c1d883b30c72) (w 0x10e42ca417f8442 0x242a110c5a10e92 0x129221cc3b10766 0x289c13584b1089e)) (q (w 0x33140bf83ab0872 0x165c0ee859509ea 0xec418186af0e4e 0x159431c859d193e) (w 0x159467383db0766 0x140a252c5550c72 0x159408d81670872 0x10e638a879282cf)))))) (q (q (q (q (q (w 0x1e3a058c0b10f9d 0x280c49c8b3b048e 0x2c41b987a5063e 0xe9431c816708f2) (w 0xeac2ce817f094a 0x5fe2ce8d5f07b6 0x13d408d827b09fd 0x1ed413dc6390aca)) (q (w 0x129c63b81d088f3 0x13cc20d82ff0aca 0x13d413d84790a52 0xf6c1d883b30756) (w 0x35fc31c856519ce 0x8842a941d182fe 0x59a110c5650a9a 0x74411087bb069a))) (q (q (w 0xf6c2b28ce71afe 0x22d20b3c17f0c72 0x8f411a8339192e 0x240c40a89f1073a) (w 0x153442e87db0402 0xeac24f85510a86 0xc4c5ce897707b6 0x339c32781670696)) (q (w 0x5fc6bf86390aca 0x27c411b87f883a3 0x80448188150443 0x7442a9885d0fb6) (w 0x5fc1ed83ab1afe 0x20fc2cb41d182ce 0x2184607427b8606 0x9ae2b284ad04d6)))) (q (q (q (w 0x1b0c08580d91a61 0x25e401585c50f3e 0x13fa17fc3370672 0x206a1a6c4c3023a) (w 0x1f4c23cc7e1061e 0x199c2c6840505c2 0x12960118274893f 0x19741ce83a5093d)) (q (w 0x339c2a8854305fe 0x9ec4bb81d109aa 0x2e740b3813f1afe 0x18e40bf834b0626) (w 0xf6c1d583b30762 0x320c3e7449f8aca 0x15442a182ff093e 0xec41a58b9d04f6))) (q (q (w 0x35fc1ed83ab0766 0x4fc0e884d519ce 0x5fc189897702ce 0x218a17fc6390aca) (w 0xbfc0e5859904d6 0x35fc13d85510a86 0x2e740b3813f0aca 0x5fc18989770696)) (q (w 0xeac1d983b10c72 0x8043f0449f87b6 0x72c2cc826b093e 0x9ec2a8854305fe) (w 0x2e740b3813f1afe 0xec40bf831312ee 0x15941ed83ab0766 0x13a135c6390696))))) (q (q (q (q (w 0x23fc49284150ac2 0x1f2413585231bce 0x16d213dc7e1190a 0xa8c14387571c06) (w 0x296c1c2817502ee 0x1064182862d110a 0x34a434d4175860e 0x25745de826f023a)) (q (w 0x10dc3ea85c104a6 0xa8e3b187d109ea 0x29ac0ba42ff835a 0x10640d182ff0c5a) (w 0x5e401883ef05c2 0x1f840a987cf041a 0x1f4418986790f92 0x5e613587db0ec6))) (q (q (w 0x106415381770711 0x1f64106803107ea 0x17942f38d670d0e 0xa8a0bbc6670bae) (w 0x10640d681a302ea 0xc43f082e107ea 0x5e40bb83dd041a 0x1f4418986790f92)) (q (w 0x9ec3ed85eb0ec6 0x22b44bd417584d6 0x5d63e881750f9e 0x42a0bbc65517fd) (w 0x34a449a827100b6 0x2ef43d9869b0d7a 0xecc1d8811d0fc2 0x1f4431c835512ba)))) (q (q (q (w 0x1f54189813f0ec6 0x17642ae8aa282f3 0x9ee39886b3089e 0x1f8413d81fb0f65) (w 0x18e4338866f0ad6 0x9ac0ba87d50ec6 0x5e60bc82550c3a 0x222c222841b09dd)) (q (w 0x130c27b84f912ba 0x19bc1d986290972 0x1f54327867102f2 0x9ac31c87db0a46) (w 0x5e60ba83130fa2 0x171c04d84ab0fa9 0xb845d786110c1a 0x1f3c10680310fc2))) (q (q (w 0x19e431483ab0f92 0x9ac31c864f0ce2 0x5d418987630fa2 0x26e3e381790976) (w 0x26c0bacdaf0f95 0x7ee6ed87da82f3 0x21c0fd852311fd 0x280c1278247027e)) (q (w 0x1f3c04d87cb04d6 0x1efc0a6408782f2 0x2b3403182e305de 0x534342809b9536) (w 0x1f243e387d500c6 0x1d8c13586391b12 0x21c3d2811b063e 0x1f241bc86b082f3))))))) (q (q (q (q (q (q (w 0xf741d58ad1072e 0x21c3e8834b02f2 0x10ec059872482f3 0x52c0a4802f04ce) (w 0x26c407f8a3d126a 0xc4c08d86390976 0x198423d842483f7 0x2ec3ea84490c9e)) (q (w 0x1ff43e3805d029a 0x86423383350e22 0x3ec0fd895d0fa2 0x21bc1d983b111c2) (w 0x9ac3b1811b183a 0x5e43e580870f4a 0x53405c827483f7 0x25743e8881100ba))) (q (q (w 0x7ec3e387cb0f4a 0xec447080eb01f6 0x1f2c60e886f0766 0x21c3d2811b02f2) (w 0xd1a02ec26b0ec6 0x21e01c803b10e2 0x7a0bcc3910925 0x7fc52b41fb8b12)) (q (w 0x24e416783d307aa 0xea441988788433 0x1ffc3768111074e 0xcd443f87990fc2) (w 0x267c0658ac684f7 0x4c2f380a113aa 0x1fc01f8d25053a 0x7940fd403f885a)))) (q (q (q (w 0x9ec0f2c2b1007e 0x7ee117881b07ba 0x9ee1898393066d 0xc4c13d81fb1ae1) (w 0x153410186ea83f7 0x21fc3cc8393129a 0x1f8401487c11036 0x7ee0fd88b70de6)) (q (w 0xa7617982e50d35 0x25342ac84810fc1 0xa43e0887f0f32 0x7ec426881b0726) (w 0xa9e2a6894c8547 0xa8c172c9511189 0xa8e43f87990726 0x1bb40c183bf1065))) (q (q (w 0x371c6d282371b2e 0x21fc3cc87ff1c22 0xbce265835a85df 0x65217fc3d903f5) (w 0xe463ff8e1105de 0x283408c82451141 0x23fc2798925003e 0x110208cc5231bce)) (q (w 0x206a1dfc47b08ee 0xbfc42683910232 0xa8c45b813f0ffe 0xb9c3b841198726) (w 0x1d540d7835d05f2 0x1e6444a899d07da 0x36940fd839310fe 0x4643e080f703b6))))) (q (q (q (q (w 0x9b444442f98ffe 0x7246cb8ded028e 0x384411b839307da 0x4643e0887f0f32) (w 0x98467c41c98ffe 0x81c32583250152 0x7ec375884d03f2 0xbe43f081c91036)) (q (w 0xf7408c832f06f6 0x16a425286ba8233 0xa8c43f879905de 0xc5419e8e110232) (w 0x8dc1c98337062e 0x2dfc050801e8393 0x146c28980cf0186 0x178c15882890b86))) (q (q (w 0x15442eb87e10dd6 0x25943308a0b0a86 0x21fc19b83110c42 0xbfc42682a3116e) (w 0x4640e4881b0726 0x282c0f287e08187 0x206c15188b707ba 0x30c11781190392)) (q (w 0x24e400f40cf8726 0x23ca0f2c2b1007e 0x157c0f287e103c6 0x233432383d10cfe) (w 0x30c11780cf0c9e 0xbfc0e4884d1036 0x36d41c982a3116e 0x30e3ff83dd0232)))) (q (q (q (w 0x4f2067c49b0ee1 0x56c47f8dbb06e2 0x341c04c80cb02c2 0x13242c2411989e6) (w 0x5820e4c6310d02 0xa4a0f1c20d0a46 0x148438f41e5878a 0x9b629184f283f7)) (q (w 0x112a144c7351925 0xbb4149c26f04a6 0x92c123881f0ea2 0x200c6cc858f045e) (w 0x92c12387448547 0x14f429f42ef8b1e 0x6fe0df853e85f3 0x165217fc5230919))) (q (q (w 0xe462538c330d26 0x33621e2c0eb1021 0xe140b582250b0a 0x5bc1fb4225870e) (w 0x91c12787450996 0xc0c04b883e87df 0x158c32b8b5f1a8a 0xd0448782ee87eb)) (q (w 0x1ca4177c36f063a 0x91c6024341900a 0xdac1178ae087ef 0x5341d2810f16ae) (w 0xc743f380631bee 0x1f240ed8647101e 0x1ea4404880512ea 0x280a225c81f173e)))))) (q (q (q (q (q (w 0x37dc3e4847787de 0x280c49c83f6891b 0x1b6a249c8050f92 0x12cc382872d09f6) (w 0x5342ad890101d2 0x25e45dd83ed136a 0x2f463d8c031466 0x202c3b5839903b6)) (q (w 0x124c031881d0c6a 0x201424683ad075e 0x12341d288150696 0x112c1a08815100a) (w 0x203c5cf87a91012 0xb0c1f343418fce 0x1474621444b8596 0x1a9c5a58066891b))) (q (q (w 0x108c3858711143e 0x1844119847b087e 0xb1c165826f0c1a 0xda40d3877112aa) (w 0x205a24fcb0b0166 0x33fc6d088151b76 0x202c3b58c591a52 0x140440b44a580da)) (q (w 0xc94657854f0972 0x20540828676895b 0x16b43628121095a 0x129436a81ef15c6) (w 0x127c40f8d79087a 0xb2c3088b651016 0x1dc4163826f0466 0x2cc0d3834b0ed6)))) (q (q (q (w 0x1b45ba83691616 0x1ea41a087e71012 0x16b41554121901e 0x4845a58b1300c6) (w 0xb2c1378b650466 0x202c3b58771058e 0xda40d38b750696 0xd044048b0b0166)) (q (w 0x19a405241218fce 0x3646bc8a3b0b8a 0x251c0858067000e 0x1b44011814703de) (w 0x25435286bf18b2 0x373c5e987b70d5e 0x1dac059812110b2 0x2c2c0d38b751016))) (q (q (w 0xd0403687e706d2 0x18ac2e040679012 0x36ec27685eb086e 0x7ac05d85230c22) (w 0x33fc40a8253119e 0x2e1458581a70696 0x2dd40338273058e 0x20241a087e706d2)) (q (w 0x202c3b58d530f52 0x9cc1638b850696 0x19c13a823b06d2 0xd043f3880916ea) (w 0x3645dd87fc81b3 0x9d45c282c70476 0xda40d3806704e6 0x2dd4405876b1616))))) (q (q (q (q (w 0x23a41a088090fce 0x1e4a033c81b0682 0xe7c63d86ed18ba 0x131c50684f081b3) (w 0xd8c1b5837101be 0xf1c4ca88df183e 0xc9423184610c8e 0x3532090c067102a)) (q (w 0x70c1b042ab864a 0x1a042ba85850132 0x131c15585d31266 0x11b41928647078e) (w 0xc9432380670c62 0x62406c42ab902a 0x1f2421ec39f0683 0x1f9c1558a9d12a6))) (q (q (w 0x206c033880b0ed6 0x15d448341218242 0x1ea224fc8170557 0x9c40f1880f00c6) (w 0x1b8c2da822f006a 0x1f9c3a2842d1b8a 0xd94129825f021e 0x12e4033806d06c6)) (q (w 0x153c40b86310996 0x8bc32c8270806b 0x1b8c3a2842d0b6a 0x78e265825304be) (w 0x28c30085d30719 0x43c06f8139155e 0x1f9c3d481e306d6 0x132c40b803506e2)))) (q (q (q (w 0x2074318854f0972 0x258a01ac81f00ce 0xd2051c64f00da 0x48440a83250c96) (w 0xd41dd8066806b 0x2db448783f6806b 0xd4402806706da 0x4865b68066806b)) (q (w 0x207408781311841 0xb3423741e3806a 0x255a1b5c4010806 0xc941fe846f05aa) (w 0x293418542d59912 0xdac16a83ff059a 0x1f2216ac0671912 0x201416a803514a6))) (q (q (w 0x19c1dd812105ab 0xdae69487e68243 0xe36325894300cd 0x203c1178b610fcd) (w 0x192c67e82530242 0x78c3d443fd80ce 0xfda0f1c38d07fa 0x191c033831d185e)) (q (w 0xe40d087c8871b 0xe3440282510576 0xd42a689450396 0x19c1e38223045e) (w 0x78c40f86470242 0x78e407881b094e 0x48411783cf0069 0x20120f1c1e30f52)))))))) (q (q (q (q (q (q (w 0x1f9a0f1c1e3180e 0x1f9a111c2e1159a 0x8243e480f9136a 0x203c0f180670396) (w 0x88c1ff41e3806a 0x484117806703c6 0x337c1fb41e3901e 0x78c3d482d50242)) (q (w 0x1c3a090c0670776 0x157c40f8a250936 0x3442f585a707e2 0x206c054860d0156) (w 0x82448982e1059a 0x1dac659854d0aae 0x322c1dd81a51016 0x3fc56c87c912c2))) (q (q (w 0x201403683710f52 0xd4090806706da 0xc54560889a83c7 0x197419c8cff17ce) (w 0x694405876b0aae 0x20141b887a901fe 0xd4090806706da 0x2b043c9422383c6)) (q (w 0x139c694847b04a3 0x78c1118a991ab2 0x6943f3880b0ed6 0x20141b887a901fe) (w 0x19c090803506da 0x88e11789b683c7 0x8cc69487231315 0x251a15dc06d0676)))) (q (q (q (w 0xb5618a83311662 0x17c43c986e70576 0x28c4bc864f0bda 0x15342ba881b103e) (w 0x202c3b58cb30aae 0x1f9c0f183dd0696 0xdc43d480ff034a 0x19c090836d100a)) (q (w 0x197463941e3806a 0x2d0a198c0ff18b2 0x78c19882510aae 0x20143d480ff034a) (w 0x4841b683710fce 0x202c3b58067006a 0x19c41d98570806b 0x177440d40678cde))) (q (q (w 0x241c32186a88243 0x13541d189370aea 0xf04402831f0052 0x127a0f1c13f0e52) (w 0xf040f1863f016e 0x201c40e876b0662 0x1e4c09f8729006a 0x202c090845b0dfa)) (q (w 0x1ee205bc7e7103e 0x94618c81e38f66 0x18fc08d88db11c1 0xe36014813f02ce) (w 0x180c21a86db101d 0x19c56787b2879f 0x6b41c683cf0ce2 0x1cd431c876b1036))))) (q (q (q (q (w 0x1a6439d87930e2a 0x2dc327880b0242 0x1f9c40e8035100e 0x34a205bcac1034a) (w 0x239449a865d1312 0x203c210889a8243 0x189c25f8c0904aa 0x1dac4e684e109ce)) (q (w 0x207401a88070c72 0xe3640587930d8e 0xf3e51483f71405 0x15342ac87c90406) (w 0x1e4c0908805071a 0x17642ee87e7034a 0x1dac05b87a91036 0x2de01a88071016))) (q (q (w 0x1e4a090c3cf0f91 0xe3618982bb8576 0x66c0b989a71539 0xe342e183cf8342) (w 0x8bc101880b0ed6 0x1f9c01a8807126a 0x202c3b582ba871b 0xfc601a88070626)) (q (w 0x2014472865b0719 0x80c2ab81a50242 0x32cc2a685590f92 0xe3605b8035100e) (w 0x241c2af8279102d 0x207c1e08575151a 0xd440383a312f2 0x196c1f843fd8052)))) (q (q (q (w 0x116c37e83fd11ca 0x15342ab81a51016 0xd44038cb30ab2 0x2e45d443f1816e) (w 0x99c3c4877507fb 0xc4c35689ab0466 0x2ec0a7449f8c72 0x231c35a86131936)) (q (w 0xc6418d8a1e894b 0x126c0a5835700ae 0x1bec37a84a5022e 0x31742f7849f0746) (w 0x1ea4394802907e2 0x1dac6598559071a 0x1f9c05b86391016 0x15e40e8035100e))) (q (q (w 0x201205bc22f16c1 0x15c40d41218242 0x18e464a897c80af 0xc64086438d8626) (w 0xd4403880b0ed6 0x194423d85e2821b 0x2d3c63d86651482 0x1dac46b83990ab2)) (q (w 0xfc601a88071016 0xc6412a80af06a9 0xb408486c10d2e 0x3542df88170e92) (w 0x1dac18f834707ee 0x201c19786391016 0x1ca43e4881d006a 0x20243f383f10052)))))) (w 0x80c090449f80ae 0xfc43e4849f0a9a 0xfc619788090e52 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,14942159955973048942596),(6,106115154419865),(9,128657491853445),(10,140200686035098),(11,8523800641),(13,128657491853459),(14,128657491853475),(15,89070240825456),(20,5704785945),(24,53199119357135653729468469),(26,12282331180),(31,7859177761647487066245),(32,38386973738381491434627078),(33,237708971094752496350132379657),(37,609131789255712101706524459154),(38,30240126771225),(39,117108861190276),(40,508967238280519721),(42,508929300297293829),(43,94563704602644),(44,729663412841750553),(46,5755956174676348559388),(50,9740061028098951421956),(51,7099157834924654560267689219768375),(52,2292174757820849775850098564333593),(54,974901),(55,247727119315140613),(56,9445732883617782431840),(57,981892482517467299),(60,8707732492637753712773),(62,1144020419835306110),(66,1058452026915324060),(67,117110136217733),(69,67078262849581),(72,810733699196231725),(73,140203638259776),(74,1823983139865886726),(75,4686022498754461663263),(77,2018459737464485826284952429949278201114181638),(78,105565331562521),(79,212945636025510547506212257796),(80,8707822583874506031237),(81,2576145827362085464165718205734918),(82,122106009318114567425245218),(83,62128111853628),(84,11678236816),(87,10537295935),(88,7084094713189988900892),(91,743134073442320409),(94,53330676260889),(96,129756667682949),(97,7516725301),(99,8523808833),(100,534854781217969167059611959432),(102,12819243169),(103,311979932474030298972809199622),(105,609124534778335603160186552470),(107,130306422997056),(108,34154958606479193253584902),(109,4990007617582793217391283436707893),(110,62128917159996),(111,117658147291287),(134,3488732926591153281808647147634692),(136,19949674379627129561587718),(138,215421515808933400127878594564),(140,7969952821475074637977),(144,774707100327968796),(145,274744319032999944),(146,10256777044239291965458),(147,279803768465865356130528690182),(149,114345842532034600351768466014761019031556),(154,1108014165489508556),(155,819742003801809042),(156,963857191877664914),(157,963870386419859607),(158,963870386419851410),(162,508967235931734033),(168,963871487609299096),(169,8523522113),(170,100067437764770),(171,15905841212),(175,109413420777604),(179,5608382222087343497271),(186,869280500257554460),(187,4686004480508332490802),(188,292764215905853465),(191,4686017983609290809396),(195,3431225015844542259208),(196,62127574843421),(201,2150145890765781392725942449782788),(202,237704134542932819841810399256),(210,6107602964),(213,571991241227755547),(214,572019278774394921),(221,8707723487088370548897),(223,999919527893655703),(224,981882586711425170),(226,4685981954812607651913),(228,5172623587369486798106969211388001),(232,7821991510932489691191),(240,267414997975522796724323328006),(241,533583855219952354190711391382008640880644),(242,7121271975399778410649),(252,88521357631584),(253,9408807860375689306208),(254,106114550341728),(257,88521223381088),(259,88521223315552),(260,106113677893728),(261,314466088864875229275941609478),(262,106113677860960),(263,140751716917332),(264,5940563246247708852321),(265,508967238280749073),(266,53331481927712),(268,1148513023272624275),(269,10773146265066383122436),(270,4501537023824492797987),(272,954809304182333485),(273,490939092721508372),(274,42374132378213233430072806899493085281),(275,59380138156092),(276,1071986469458206883),(284,35901523832667947392851582169381299123705773948934),(288,104465954168998),(289,99517748887664),(296,533583855219952354190379322967084104728580),(300,64987621946024666032447634),(301,810735897346932764),(305,100067236438178),(306,22542538801169),(307,292170473846228521325665894420),(308,12953575568),(309,572023679639806007),(310,117111142948960),(315,34155253754390970146070534),(316,423386199433338905),(317,35737819324452),(324,311992929976338370547667189790),(327,97867340660880),(329,55315034657855527914381348),(331,4021719004379605180441),(332,1459208065542299669),(334,14610114067294798987270),(335,279799838755970834033881227292),(336,860249655597244457),(337,9371770247692332023873),(339,33853502000402172781961222),(340,508935897971236902),(341,1148536115433029728),(343,131403519107230),(344,11611168925),(349,166075409153989457412797418286191841804294),(359,17114325136),(362,540417249138085454486425305263349086494726),(364,106115691372688),(365,6641512467009475428400),(366,130306759041187),(370,3136243763094936199174),(375,100617461899308),(377,117112149655684),(380,1108007568822386866),(383,7859182271293690134624),(384,277313379838514095941922979846),(385,53332622934033),(388,869295345007591577),(390,869290397003915408),(391,106114751766685),(408,982957337557420196160755408902),(415,55919497621687349621104665),(416,34154589644576121298329606),(422,531476438915145747),(425,34088551759894),(429,116009349562500),(430,38385830035745320741314566),(431,1053962173263577112),(432,106114818719888),(436,508942496182009897),(437,982976377438044300026067435526),(447,631423777164700887072454909993),(449,50583239622676),(454,172883549261422983195788665275969259872281),(456,631423775983721947992808824880),(458,14610298741269880913980),(474,19345137646807024857645062),(478,139650326241406),(479,59928551694406),(481,120407396073604),(482,10967246628987793886212243917952385028),(487,8633850935802670063660),(491,117661972979867),(492,270246217769132073),(493,69825498636350),(495,1062978169551364260),(503,7859128221501897285676),(504,864790645800869932),(505,4161200135),(506,21103887997606946652363135228766781446),(507,815246101628207148),(509,108312768168068),(510,62129654997009),(517,89070240825411),(520,20937795345362643086277870499471237136),(521,222108463161378),(522,14295654532),(523,109412279795844),(524,106114751766686),(527,99516070887478),(529,1459208065542299652),(530,1459212463857246212),(532,14698307716),(533,1947272272291325826452564893466648),(535,9445602261634725028000),(537,8707732494287625265309),(538,21878194247),(539,1753287),(540,1472735358306844738),(542,4169261427373574955014),(549,61027257909295),(552,130306758606892),(553,1107983375740846212),(557,1824016129241743426),(558,95118293155973),(559,972894629849899172),(562,436895897126084633),(563,123615100264523036400721926),(564,869295345343078544),(565,129204227448978),(567,106114550341789),(569,106114550341785),(571,959366237976240172),(572,869292042378117148),(575,972894630252486813),(576,100616925061273),(577,783714856452989024),(578,108312969625746),(579,1062978169551364133),(580,95668317429913),(581,25994524856629262324645892),(582,118211795779680),(583,17248551039),(584,106114281889949),(585,855778490690404380),(586,508960090381066257),(587,508942496047505425),(588,508960088569380881),(589,34636696854548),(599,12396644407632368042000),(602,116010624786578),(603,14027423888),(610,15052948535398095282194),(616,62870636594534725597626501),(617,61662227387347947641569304),(626,17614238565688349123615164721960976390),(642,414377900465856589),(645,14967005383),(652,46732801359901),(653,14698299549),(654,119311441764448),(656,119311441272928),(657,119311307055200),(658,119311374647393),(659,1153027619828375712),(660,119311374155873),(661,69826236555309),(666,14094360739),(667,1270061829732941851),(670,135254628515995),(674,292763116193030185),(677,508960089911697440),(679,14430150834),(688,119858714222755),(696,12913153249393756520478),(697,67077457485869),(698,141304358510688),(699,140202699612256),(700,140202699579488),(701,122609976205408),(702,140202699120736),(706,1004422578033639521),(707,1144036915529629793),(709,1144036915530088606),(710,17249058913),(711,100617461899397),(712,15053092656632276942893),(719,119311038685280),(721,999917878492004448),(722,1153043564894355552),(724,436884901003075609),(725,1153040265822601312),(726,14499438098204019703812),(727,12148121763),(735,118208037331091),(740,140200082071702),(753,33853944816848729199362092),(762,1648379043718709294),(763,1648386740300103726),(768,139654017663150),(775,4464535452037144829977),(778,12282355862),(779,14094360757),(780,116010624893074),(781,90713736257586),(786,1107986675685179542),(797,118211661439154),(799,47834460299289),(806,118210453495961),(821,99516070412328),(828,3136243759246444175366),(833,1144036911503073377),(834,572022027553349663),(836,6641336832673469333552),(837,163421384845592134983488684036),(838,1751958535203815490),(839,59380138156083),(840,14094360754),(842,14647012050793696116740),(843,14794586003383372529668),(844,1806001730732261442),(845,1783450743219552262),(846,15089733908562725355524),(847,131403183644834),(848,10323059685930748125403900486127811574508193628164),(854,247727119315181573),(855,1751925545827958790),(857,216061149208610),(859,224307486416930),(860,982950083301499211986979930118),(861,1703885825068828578298268649308164),(862,3219733),(863,3252501),(865,3350805),(867,3252503),(869,279800140987425734942731345926),(871,3350811),(876,3350817),(877,360328107062009881),(878,3219749),(879,3252517),(880,1148535566952284338),(883,3252519),(885,95118494507120),(887,140203706269879),(889,382841706145816605),(891,3219773),(895,3350845),(899,34154958606485791732637702),(900,89070240825351),(902,3219781),(906,3252551),(907,4686004453566807679023),(909,508960089106292765),(912,262472305979671137239836409884),(913,218260172464162),(916,864785696656367660),(918,25993897577256564964868112),(919,3187039),(920,3219805),(921,216197523877076997),(922,1769972933713297474),(926,986406529988288666),(928,609122116668419362445439696913),(929,89070240825416),(930,774708206148550700),(931,89070240825384),(932,50583374045252),(933,122105640140007374858846224),(936,1144003375592931454),(939,729668911339962396),(940,963859390498111574),(941,810737003167514676),(942,864780198695960640),(944,12885942392),(946,954852191243370580),(948,98967590576275),(950,954846691939754005),(952,38083487850833777065590790),(954,163424709612943488351884935172),(956,38085332565775194672840710),(958,819744202422255670),(959,1783484830496292893),(960,89070240825464),(962,279807395427791647352755044358),(965,135254360105107),(967,729666712316706840),(969,1783483732595408962),(970,163424709428498565612926271492),(971,1765436344710070278),(973,1841997538375368710),(975,1837526928123854914),(977,262470491963644309505084358662),(985,14462819345579271913478),(988,2393487760056462351299445629517828),(991,237703832053155936910962720774),(1001,21103786612795120378584834491535310854),(1003,35737819275309),(1004,1053962173263609884),(1007,38083524784854321131028486),(1016,32039744327097051387052036),(1018,17614238560733868625210678562731196422),(1019,1053962173935091798),(1022,10967348041037323117371441203246055428),(1030,25087498400989216531152900),(1032,163424709428498568361369796612),(1033,129756600500365),(1036,14610370803813130453052),(1043,2292135137391735962018169634406406),(1045,970583378695953333385852747782),(1046,1062966072104558756),(1055,158470228893074475671022075910),(1057,247715023881969684),(1058,15089873537195483340806),(1061,1764733062343260568157081175195652),(1066,29140413947945),(1068,38385830035745321546653702),(1069,184663529318694929),(1072,314473947251642101741538902022),(1077,1053962173800874068),(1078,16510501047),(1079,34088551882774),(1080,14295793843),(1082,188186835645685363072913612806),(1085,2271899778577406276412820123099173),(1086,17614238560733868625210678562731171846),(1088,1947346550205356818195299319349254),(1092,14610114065644726198278),(1094,140200014823574),(1097,2576128490155725788161253572739078),(1101,262470491963644302907209203716),(1102,12752167082),(1103,1837528577391214637),(1105,2150158270166174178968100162125830),(1106,139654017663147),(1107,279794398552866554359249608710),(1108,140203504746662),(1109,29016544167688114276597769),(1110,105563585749045),(1111,2292174755704602402217194485432326),(1112,118761551667333),(1114,166077403320514067845426341063090956713988),(1118,999917878962077875),(1121,99516876472360),(1122,1783472186112573485),(1123,14794797680813739851782),(1124,119687641075466855866925101),(1128,237704134801187234674385322008),(1129,34156250067739728205545518),(1131,4169261433971584245766),(1132,130306759041171),(1134,9076667383459068944550),(1136,1947269792179342745701316231856134),(1137,954862632442535997),(1138,32989040254996),(1139,16510574739),(1140,105564659490869),(1141,9076784471550412750900),(1142,436884902144081945),(1143,69826572419117),(1144,270245118056177705),(1146,279799838755970835683148668934),(1147,387348603703902224),(1148,8053596221),(1149,1463728159052103746),(1150,67075914039325),(1151,14497259667),(1152,33854018617337473126645804),(1153,954858239497052244),(1154,166075409153967171469554371470837933981700),(1156,135254225862803),(1157,324298208920715280),(1158,14295908485),(1159,12349513875),(1160,954825249047191601),(1161,9445602264932790018144),(1162,427876053152079903),(1163,833265447134036008),(1164,122060489269402),(1165,954869236022583380),(1166,106114818850960),(1167,2576168112700792003365691481227330),(1168,47834460618772),(1169,123314012674408777563734061),(1170,14698610901),(1171,12349513891),(1172,140200686010522),(1173,572010485164548127),(1175,34088551882790),(1176,116560582058068),(1178,30240126828564),(1179,53332018692116),(1180,12751970451),(1181,508960089106128937),(1182,62129789337645),(1183,69826572034077),(1184,882795695106170965),(1185,1107991623554752662),(1186,53332018855968),(1187,14647012061241271173124),(1189,2150175606465027937113937417469958),(1191,98960409075752),(1196,609131789255658049714836103320),(1197,508929300431577105),(1198,30240126844950),(1199,98967589756989),(1201,21103969179245190470663636960839802886),(1202,6174507059),(1203,882800645257625733),(1204,436895896656257049),(1206,9371801762444631638142),(1207,40136872591377),(1208,531476438915391510),(1209,981896881704902803),(1210,140200014946461),(1211,69826907758642),(1212,8523710524),(1213,571993440922337335),(1215,571992890830938160),(1217,14698586308),(1218,118761551708365),(1219,90166463733780),(1220,50583239565331),(1225,508939746798837796),(1226,12953510042),(1227,382838957232390169),(1228,64874877435911),(1229,508960089106333704),(1230,328785314464317460),(1232,117111747092643),(1236,101167352012950),(1238,7099135544145080955622219556569110),(1241,130857655681133),(1242,328785314934104084),(1243,738650267977228308),(1244,3578997135614385790996),(1245,508931499656159237),(1248,72241139578356694281363497),(1249,508960090381426720),(1250,3579051196402905620505),(1251,292766964148150304),(1253,12148162733),(1254,50583374045204),(1260,508942496047669280),(1261,62127776047145),(1262,140203572158634),(1264,391847256133091353),(1265,91812442480648),(1266,85769222201372),(1267,414377898519330836),(1268,129205368406179),(1269,508960089106317320),(1270,4169401049958951755801),(1272,30240126902308),(1273,7248552027),(1274,53332018872340),(1275,3136275284443231682585),(1276,118761551593651),(1277,7969952814327645249700),(1278,436889300727308305),(1280,14430150839),(1281,1482916),(1284,1144019866924589109),(1286,128657491927237),(1287,436895897126084637),(1288,17114480818),(1289,247711724743057416),(1290,237708969987889299084955287558),(1291,391843405828882440),(1292,117659959255191),(1296,247722721268752392),(1298,69826907979838),(1300,10738704531),(1303,475420963065122413234861973529),(1304,10256772556582583205911),(1305,8523579452),(1307,50581092016169),(1309,508966138030923824),(1311,67626139820100),(1312,50583239688252),(1313,50581561778216),(1314,62128581476397),(1315,680108421227929685),(1319,414377899861417989),(1320,1153061705292841120),(1321,5704687645),(1324,117659958976631),(1325,12752101539),(1326,15905800284),(1328,508967237542289425),(1331,99516876472440),(1332,140754603040958),(1340,130856313733286),(1342,35666890761363059643064389),(1343,131407545245776),(1346,2576128491667288936085706539925510),(1349,999917878962176150),(1350,140754602934462),(1352,4169401049959085973529),(1354,46732935602205),(1358,1053962173263740972),(1359,382838957232504857),(1360,414379000178581529),(1361,8523710556),(1362,2292174757820739162940200003551238),(1363,129205368447149),(1364,1148553160682094782),(1365,1067472971340554304),(1367,74357719304142844427124758),(1368,1053962173263904832),(1369,7969822202790015131801),(1370,16510501027),(1372,1053962173263806516),(1373,954846692409614360),(1378,382836206641291283),(1381,8670771450496058425507),(1382,328789163828871193),(1383,436871705521192977),(1384,571993440922353724),(1385,67077457846357),(1386,32040186972370535933067268),(1387,752166012648308758),(1390,99516876472432),(1391,436899744678412305),(1394,109414628065353),(1397,973056536625236998775969464324),(1398,131399223705648),(1400,62128581353501),(1401,1482789),(1402,1053962173263822902),(1405,1677885447),(1406,270245117720469509),(1411,101167217918125),(1413,508942496047636512),(1414,53332421550100),(1415,292768064196550681),(1416,436884902009765913),(1417,4169401045560368373785),(1419,101167217877125),(1420,119311239938145),(1421,172883715414947215111058485853499808677894),(1423,10846928736112460767240),(1425,572024230804463647),(1427,6678527593585029709868),(1428,101553938307238249435103248),(1429,292768063391211537),(1431,7583834119),(1435,46734747738132),(1436,508960090515742797),(1437,12148162693),(1438,310774765319299077),(1440,1747438441694011396),(1444,14499429105850453950492),(1445,32988905807891),(1446,1787970838340345860),(1448,1837510434241421316),(1450,292756517445337105),(1451,105565264314520),(1452,106115154485426),(1453,12953510069),(1454,2147688455),(1456,328785315336847385),(1457,1260143204541892748177337737138282786090696708),(1459,508950742586228783),(1460,12349513848),(1462,106115154485412),(1463,105565331562648),(1466,864785694038827049),(1467,819754096349077556),(1468,1153027620230922289),(1469,69826572197933),(1470,544987237797502998),(1471,128657491853424),(1472,270245118056046617),(1474,26391030816776),(1477,10967185769380489306516867143272808452),(1479,247724370536202275),(1480,247724370804678691),(1481,8052280037359399938320097612021766),(1483,425883413369146834369548369936),(1486,100063477383175),(1488,6174711875),(1489,99517815881782),(1490,1512804170622910521365),(1493,508966134272499729),(1494,67077793349709),(1495,67077793292365),(1496,4686022498755535527998),(1497,508936997617082376),(1498,328801260268757017),(1499,436879402505281544),(1502,508946892819054609),(1503,1053962174069383372),(1504,117659824758903),(1506,6107603012),(1508,14430150837),(1510,6789217068524404834328),(1512,95118494507141),(1513,571992890830872617),(1514,4501537032622934777875),(1515,69826236915797),(1516,19042611016973841802141704),(1517,69825498619964),(1519,35738289020969),(1521,116558433640501),(1522,328785314866995220),(1524,110621361583210181670862894),(1525,14228693133),(1526,61026049794084),(1527,65427451944989),(1528,53332488216599),(1529,4169401045559898611741),(1531,46733270949908),(1532,67076719550524),(1533,69824693108765),(1534,572010484829167641),(1537,508942494772469785),(1539,12349513772),(1540,688330328327437770552456183826),(1541,6107603004),(1543,572024230268117079),(1544,9445881518899972260015),(1545,14499438109751106387972),(1546,129203757678755),(1553,436884902009823263),(1555,14430126243),(1556,14497259699),(1558,4169292959168036372505),(1560,4169292948172920094745),(1561,508967237542551600),(1564,3578997142212260896793),(1570,99516003221528),(1571,62128916897821),(1573,436899745752399889),(1574,508960090515644448),(1576,104465886896278),(1577,35738289045549),(1580,119988322837214792702394374),(1581,2576145827663652890332513010057222),(1582,7584178236),(1583,436889300727177233),(1586,12215214247),(1588,4990002658265853808806547877462162),(1590,2150175607069896720337866078683142),(1591,1004420376862843026),(1597,6107398173),(1598,6510305340),(1600,973056536625205464232729034756),(1601,7084270386560805347381),(1602,62125964107817),(1603,508966138030661649),(1604,12953510058),(1608,3209981194294838632456),(1610,391847256133115929),(1611,7181140013),(1612,83567246286872),(1613,62129654865929),(1614,866596112242180292797012377630),(1615,64877494984711),(1618,140754602696879),(1620,436893148413927445),(1621,7248248883),(1622,53329870954521),(1624,508960090515800137),(1625,59379802611732),(1626,32989040255012),(1628,106115020243097),(1629,106115020038291),(1630,128657357709523),(1631,508942496181952553),(1633,87421711753356),(1634,963840147165290563),(1635,9445881518896952213660),(1639,328791912003870725),(1640,69826572156973),(1641,2576145827663652930864909656391686),(1645,572019281593294933),(1646,53331682893849),(1648,720662262378012805),(1649,2292179709277668576740731137490950),(1653,864774695432921112),(1654,99517748887592),(1659,1144015472569761918),(1662,1107991623554752678),(1663,46733271146515),(1664,508967238280421393),(1665,7859200273597773004828),(1666,118761551708293),(1667,14027366544),(1671,972878684850667652),(1672,69824693051421),(1673,4353724369459785146409),(1674,855784546461073558),(1676,9371675658906151977086),(1678,15838847109),(1679,12148048019),(1681,122060489244829),(1683,74356059205296692592320662),(1684,119988322805682997972582406),(1685,97868145991827),(1687,119988322859732790503743494),(1690,106113409360005),(1692,120409275383965),(1694,819684821747048457),(1695,129205569732783),(1697,436871705521209361),(1698,572024230804963375),(1699,12148162723),(1700,15771918490),(1701,14295654533),(1702,140200686010538),(1703,15090098717725802151940),(1705,163424407381511107640194809860),(1706,38387748713332559537995867),(1707,328789163828887577),(1708,50583239335955),(1711,1507509),(1712,918828892520923268),(1713,98960409002033),(1715,69826236653621),(1716,864791188107345973),(1720,35737685082132),(1723,4353679326865300561939),(1724,4169459609948582846505),(1727,69825498357789),(1728,101167284011060),(1729,14295908517),(1732,1482925),(1734,7969822190145161535621),(1736,65427452108860),(1737,100617462104217),(1738,12282405017),(1739,292763115857453076),(1740,100617461989529),(1741,69825498292253),(1742,4169401045559898611737),(1743,18777576743217334738390387318365290502),(1746,292763115857453088),(1747,51683154108442),(1748,7895981112923118575639),(1751,12953493657),(1752,508942496047751215),(1753,8633945519092231610522),(1754,17248551009),(1756,18777536178398127435049539423862718470),(1757,14430150809),(1758,119858378547347),(1766,12148121733),(1767,69826572361793),(1769,382838957366747161),(1770,1067472970535247924),(1771,12147687468),(1777,135255903879334),(1778,74356833860430607252635710),(1779,14497259653),(1782,119988322859732790839287814),(1783,108312634040453),(1785,1720503),(1789,64079820677573586363383892),(1790,119988322805685195720671236),(1794,12147621932),(1796,810735904393429036),(1800,4362477613),(1803,131403183644839),(1804,46734412054573)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c224fc31b1aed 0x1e4a138c0230056 0x16d2252c6510ca6 0x3e43d444ad94ba) (w 0x104c3148cbb021a 0x197c40d85d90cc6 0x1dac00584ad07ee 0x201c19786391016)) (q (w 0xfc41ee881d006a 0x136c01684dd0836 0x32ec3d4410d80ae 0xfdc117880f16c2) (w 0x201c3f3825507e2 0x1374256810d006a 0xfdc06a841b00ae 0x15c26e841b095a))) (q (q (w 0xd1c07284b4821b 0x190c18f80150c62 0x48200ac64f103e 0x3963e4854d0412) (w 0x18c12a848b0889 0x3943a4880f16c2 0x32ec3d480fd01f2 0x1dac11783f701aa)) (q (w 0x201c3f3832f1016 0xfc400a810d006a 0x108a00aca0300ae 0x6bc3bc40e591f6) (w 0x436497895d04de 0x9d420985c71935 0x1a6c51882fd0c52 0x176456982aa8243)))) (q (q (q (w 0x6be6d388171136 0x18e409081b1023e 0x2c40e8035100e 0x1a5425285ad0d8a) (w 0x6ba090c80b0ed6 0x21bc1db81b316fa 0x199c18984a50242 0x201c36588090782)) (q (w 0x1a54381881d006a 0x182a090c80b0ed6 0x17742fb861f0a0a 0x4842278557175e) (w 0x2024100819b02c6 0x1ea408287c90d96 0x1a543a7825701fe 0x1f9c333810d04aa))) (q (q (w 0x41c3b58035100e 0x5440280f31016 0x31740c9410d80ae 0x43419a8233014e) (w 0x41c405876b0fce 0x43600a880500ae 0x28cc44d84d90439 0x41c19a8c0b18ba)) (q (w 0x4863278baf01e6 0x24bc3d982650fcd 0x151c3148735043e 0x18e4405876b09b2) (w 0x2a742e1864f0626 0x5bc10b87450102 0x8040cd81730342 0x3fc3d48dcf1012))))) (q (q (q (q (w 0x207402b81050f92 0x544028035100e 0x1d1401c803b095a 0x6843278baf042e) (w 0x202c189812102de 0xd440386390ed6 0x2024100881d0336 0x1ea4086881f1b9e)) (q (w 0x201408287c901fe 0x2920b1c057002a 0x197c2ec889b097a 0x18e43278baf0626) (w 0x207c40e8035100e 0x202c0b1800b021a 0x2014079876b020e 0x203a005c057002a))) (q (q (w 0x172c33887b30426 0x151c32e86290f26 0x1a542d6800b09b2 0x2ebc090833702c6) (w 0x1dac086881f0c9e 0x3cc08383131016 0x54402863900ae 0x206c40e8035100e)) (q (w 0x1d142638c268017 0x131c28f8d0511fe 0xfdc65a8804802b 0x15e01a8807045e) (w 0x28ec30582c311a5 0x129c02b85b50bae 0x13cc27885230996 0x162a02bc81b1016)))) (q (q (q (w 0x168c6a680a58922 0x1f241068119051a 0x30a4402839f11d2 0x168c05281c0821b) (w 0x25ec4048119051a 0x1d14614880b103e 0x1aea052c035100e 0x15d41a6880911ae)) (q (w 0x1dac2d185ab0abe 0xd440386391016 0x32c0644121903a 0x29409084b70132) (w 0x206c40b813f09aa 0xac01a8745042e 0x202446b87c8814b 0x2394052820d0406))) (q (q (w 0x202c3b5810d196a 0x201c40287451036 0x16c411440a5806a 0x9ac40f85f91152) (w 0x1d145068619014a 0x23fc2768925084e 0x205c6f384f31852 0xd44038015086e)) (q (w 0xa346a640a5903a 0x2772064c80511d2 0x32e45485b118ca 0x1a7c34081c30391) (w 0x23a46a683c11252 0x132c30c88050192 0x21c402b84f10c56 0x9ac40f84370196)))))) (q (q (q (q (q (w 0xd440380a50a46 0x32640e8015102e 0xf041008225079d 0x20141cf88e90f92) (w 0x18ac26584c90c32 0x207c438805709e2 0x201c052852304d6 0x207400a8817006a)) (q (w 0x105431840578192 0x15c21684e90c86 0x294291826b103e 0xd44038015102e) (w 0x10a43184015903a 0x1324216864300af 0x3261908b26814b 0x32e21684c900ad))) (q (q (w 0x26740c7851b0f91 0x193c3308aa30fce 0x43601a88070236 0x112434284ab172d) (w 0x18e403181ad029a 0x48640e8035100e 0x4342ec85dd0fce 0x14b432488170236)) (q (w 0x106c01a88070c5a 0x2834052881f0196 0x29640d80150f52 0x36a2065c5e90b69) (w 0x1f9c4dc899d091a 0xd440380150f52 0x20142658618821b 0x43407b887109e2)))) (q (q (q (w 0x13c2086c0150f52 0x9ac40b8163898e 0xd4403881d014a 0xe144528aae8327) (w 0x32544ae83a504a6 0x199c40e8619100a 0xd440388170236 0x13c4265862b0972)) (q (w 0x1ea40c9848d10e2 0x22220c9c0a5002a 0x20244748b0b1bda 0xb1c33f85750fce) (w 0x1dac64a895d074a 0xd4403811b1016 0x186440241af9036 0x30ca0e0c4cb0c5e))) (q (q (w 0x17ac3f3881b0ef2 0x157c0d98aaf035e 0x32544ae84ff04a6 0x46c40f86390ed6) (w 0x207401a8807102e 0x12e431581c1035f 0x29400a87a909e2 0x29605281630326)) (q (w 0x5260c7818b0291 0xc4c40283ef068d 0x1f2401a88070622 0x63e0e1868282c7) (w 0x12d20c9c015101d 0x84e27681c98996 0x2052112c815100a 0x15a40da42298016))))) (q (q (q (q (w 0x257a132c1170356 0x1f9a146c7c908ee 0xe541d284931bda 0x7a410a828d11da) (w 0x542e187a9017a 0x202c3b5880f014a 0x206a155c00b102a 0x8a2161c7c911ae)) (q (w 0x25ec0d743b78326 0x202c25c862b0382 0xa3401a88070f52 0x1ca440a817d101e) (w 0x207a0e0c3dd076e 0xa34405897b1422 0x105401a880702fa 0x20540e084f1085a))) (q (q (w 0x7061ee83b70e52 0x13b2146c4771009 0x7041e7c4c70a3a 0xedc39488150556) (w 0x202c3b582c307ba 0x78a0e0c035100e 0x2ac10b868b0b5a 0x5ac0b780a90e8a)) (q (w 0x3ac3e48d611a7e 0x29400a87a901ee 0x109c2168415101e 0xcdc117802b0b6a) (w 0x1dac4bc88e50bae 0x70440486391016 0xd4403881d0626 0x1dac1b5881883c7)))) (q (q (q (w 0x317418983371016 0x1052155c035100e 0x153c161c871085a 0x1ea440f8643035e) (w 0x78c155861f002a 0x239400a87a901d6 0x6be01a8807101e 0x19ec64a8579102d)) (q (w 0x29453485f9074a 0x543d481af0aea 0x7044048035100e 0x78c40f8643101e) (w 0x70c2c241af9036 0xf0440441e38a76 0x180c03342ab8382 0x1cdc09084490236))) (q (q (w 0x43403187350836 0xa343e487e70a92 0x193c51989790bba 0x201c31c85c31016) (w 0x29400a87a9006a 0x203c40d881d035e 0x20242ba8a68802b 0x207c155810d8382)) (q (w 0x5640780a5002a 0x4860e08daf1011 0x1ea466e828d0f91 0x129c0d788050242) (w 0x5640d880f002a 0x992090c1dd1385 0x8a20d7c1d50766 0x204405b4015802a))))))) (q (q (q (q (q (q (w 0x3a407a84a9068e 0x18c4dc8bb719ba 0x8bc3ca8b60816f 0x3d40c28347029a) (w 0x181411c40e980c6 0x1abc5b082730de2 0x351433783510f66 0x207c3278aa30ce6)) (q (w 0x1474545855f0af2 0x46c0898817098e 0x210c0a5818b021e 0x18c3b580e9136a) (w 0x32e43d480b70c72 0x201418f81c11012 0x201c00a880f073e 0x2de405881d006a))) (q (q (w 0x216c08d854f102d 0x1ea401a8807016e 0xe7c402831f1972 0x1f9c0e08809002a) (w 0x2d8200ac2290f92 0xd4403825715e6 0x1f9c0c987a9101e 0x301c19f8a02816f)) (q (w 0x2c40a81930f52 0x3a6402881b101e 0x32440a680b90f7d 0x2b3428e88170236) (w 0x3241a3822f044a 0x3a410481a1010e 0x1f9c0318163016e 0xd4403876b100a)))) (q (q (q (w 0x20540c987a902fa 0x704404880f0016 0xb4c4d94087802a 0xc2c2558613059a) (w 0x9a41ff881b05c2 0x64c1bb82090156 0x205401a80a5065e 0x70440480870016)) (q (w 0x1efa05bc015101e 0xb840d68bd90766 0x4341ff881b103e 0x1ab405b87b9074a) (w 0x1dac0318377014a 0x20740be86391016 0xc4c19781930f52 0x8240438035100e))) (q (q (w 0x2c40a81c11012 0x27a205bc015101e 0x5449c87450656 0x2de05b87e6802b) (w 0x13c405cc4c70a51 0x54064c42d1bce 0x2c40a8193014a 0x1ada00ac0b7101e)) (q (w 0x13143148177043e 0x19c42b182c90f36 0x44c08b864f144a 0x24bc1ab881f0156) (w 0xe941e0826913c2 0x21c18980b7002a 0x2c40a81930f52 0xd440386390ed6))))) (q (q (q (q (w 0x2e0e08809103a 0x13aa00ac4ab0c25 0x153c21b40358b62 0x2e427940878b82) (w 0x8bc61840a589e2 0x50c3f88500816f 0x2e622084450942 0x3a6410817f1061)) (q (w 0x43645981d1108d 0x120a089c1670f79 0x8f419b411783f2 0x23243308dfd0c42) (w 0x12fc25e889a82c7 0x150426f416789be 0x75c0f587968317 0x103447d84248327))) (q (q (w 0x1e7c10b869c8383 0x7561e9838483a3 0x1eaa0eec1cb1289 0x17743d141f98052) (w 0x8a61e0867c844b 0xecc3d988111901 0x10bc00542398c7a 0x35141818796847b)) (q (w 0x18d42b7867284cb 0xaae1678680851b 0x9c05989450381 0x1c4c21a896f088e) (w 0x9e25387350f46 0x27ca166c5511759 0x42219fc5431aaa 0x4264e68749005a)))) (q (q (q (w 0x17842ed8c7d10f9 0x1fa21b5c397044e 0x28ec6dc43b797be 0x177c17a88d707da) (w 0xea441a87d7072e 0x208c3b78829076e 0x20d21dbc13f104a 0x1fa45ef82ed11ea)) (q (w 0x1dbc1db87ab0052 0x1faa1dbc823104a 0x98405443ef9a7a 0x194c49187f484c3) (w 0xfc61cb8c970b22 0x105a1fbc37316d1 0x108e00e80130036 0xd22122c2450015))) (q (q (w 0x10961b98cbb15ba 0x5dc2fa86b30e99 0xd441a786710c52 0x25ea0bbc64f0c72) (w 0x10cc018434f8726 0x10be569830f0bae 0x194423d802d01c9 0x198c3328a410706)) (q (w 0x252c51940e59816 0x17640f581d717a6 0x32644bc83ed0bba 0x1e9c17d875f0f62) (w 0x31743d141eb8f82 0x113e5bd87c08867 0x1ec442c8d890f55 0x1e9c227800b0ebe)))))) (q (q (q (q (q (w 0xeb61d68ad088ef 0x5e00b88810ce5 0x684458859f0141 0x146c6de80830f1e) (w 0x1eb426983250562 0x1e9400b83a50756 0x25e42eb83ad08ee 0x193c55d875f0f62)) (q (w 0x13a00bc44f0016 0xac46e6831f1a56 0xe6467587a50f56 0x113c0058abb07ba) (w 0x21141f64017802e 0xeb4327820b0b22 0x5e0f580168143 0x1f120f5cd890015))) (q (q (w 0x2a105c635111a 0xbec49e844f9396 0x18cc33f85750f5e 0x1b43d5831d0f4e) (w 0x11de31a87c50bd6 0x1ebc1b689db1799 0x17ac23b84a71af2 0x1eac18e87a70f6a)) (q (w 0x18d43e286ef00da 0x11de31a87c507a2 0x82c12f8b3b0f1d 0x18cc3c586170a1a) (w 0x11dc03687ab063a 0x2a105c6370f7a 0x120e2da84778496 0x1f02245c5d70bbe)))) (q (q (q (w 0xbdc00a420b8416 0x124616c840085ef 0x1e3a249c0170f5d 0xc846a344a9849e) (w 0x9c424f86ba895b 0x25604a874a84e3 0x13ba24fcc9d0b31 0x12c61b989fb096a)) (q (w 0x20ba039c0730015 0x179c5bf44b3841e 0x132c56e44b98bca 0x130e21683fa8983) (w 0x24c465d89270962 0x11fc00544b186e6 0x4f404c836088ff 0x19545d8413d9432))) (q (q (w 0x32c4386829886c3 0x25c1328b0d0316 0x158c32b844d0c6a 0xacc005418b897a) (w 0xace0d989148533 0xb2616482cb125d 0x218a13fc27f0015 0x58a226c8350186)) (q (w 0x8d40758467113e 0xc4c19b8c7d0672 0xe741724235873a 0x17846fe84a485cb) (w 0x7861cf81e088cf 0xe842eb841b0905 0x3e45fb8cb309ce 0xf0454644838ab2))))) (q (q (q (q (w 0x120e24188b6898b 0x4fc4ac863b0c61 0x8c404a44d38696 0x1ee41ac82c10eea) (w 0x8bc2da85d70d1e 0x106c4088b6104e6 0x134c218844518be 0x2c645db8d59149e)) (q (w 0x4fc43f87990a9a 0x18c32180290c72 0x8c63ff88b7112a 0x218c2ba85790989) (w 0x3b450944d38052 0x22dc11884d289b3 0x218c2ba84c48463 0x131613c855f0052))) (q (q (w 0x9cc1a982c10fbd 0x6a42628d431022 0x9e450b814d01fa 0x136411888bf0236) (w 0x1e64333889500c6 0x22dc01487ff10fe 0x92c40981a08463 0x23345ed82970016)) (q (w 0x9e62eb87ff116e 0x20b211cc23906a5 0x2c237824b060a 0x175c44a829704f2) (w 0x120c3f08bdb15a6 0x193c45b802910c6 0x92e3ff8231119a 0x2a8c519829703d5)))) (q (q (q (w 0x22543ff8231119a 0xecc1a8809a84f3 0x13740bb899c852f 0x1704218844509ae) (w 0x95c14b86710bd6 0x193c31c802904a6 0x19820bbc0631442 0x2d841398123052a)) (q (w 0xa3404d412380c6 0x5dc32488bf0236 0x2c44a8123052e 0x82413c831f0dd6) (w 0x8c4466864f0496 0x1ffc3cc84830fc2 0x26e45b802910c6 0xc740148b5910c5))) (q (q (w 0x8c6583800a82ef 0x22dc04d81771099 0x5de21288628137 0x107a125ce1107d9) (w 0x21fc3cc8e0506d6 0x5de3e081770f82 0xa6a13cc4250f81 0x3c40c182c51146)) (q (w 0x38645ef887517ee 0xe5c6058c97138e 0x10d422388948307 0x36644268639069a) (w 0x2ec13a822f1146 0x1b440c181ef0166 0x1c540d3868d0512 0x38644e38c971816)))))))) (q (q (q (q (q (q (q (w 0xe5c7088bdf118a 0x218c0a98d890016 0x1ffc43f879904f2 0x22dc04d81770f82) (w 0x2a059c8cb0137 0x93400540bb860e 0x60e124800a82ef 0x2a124c2b50015)) (q (w 0x20c005424d8bce 0x9e615b800a8107 0xc2a14ac2b90015 0xa0c00542978522) (w 0x1fe03f800a8507 0x17a214dc5e50015 0xa1400542b58522 0xa1e143800a850b))) (q (q (w 0x2a152c2a50015 0xab4005427d84fa 0xa06140800a855b 0x2a03dc07b0015) (w 0x2a9c00542b78b5e 0xb16148869e8573 0x2a018c0310015 0x106400543058612)) (q (w 0xc264b9800a860f 0x2a185c29116e9 0x2684005436b88d6 0x107e1488db28833) (w 0x2a212ca5b0015 0xac400542dd85ba 0x11ae240800a8563 0x2a237c29111d1)))) (q (q (q (w 0x1174005448192ce 0x120e148895e88bb 0x2a262c2911c2d 0x236400544d39596) (w 0x136e1488a2e89af 0x331a26ecaab0015 0x149c00544e98522 0x13de5e8800a89d7)) (q (w 0x1da2006c00d0015 0x158400544f98522 0x14066e6800a89f7 0x2a281cb170015) (w 0x6ec005430f861e 0xfe01f800a8377 0x2a282cdbd0015 0x304005407980f2))) (q (q (w 0x216042800a8183 0x2a10cc2190015 0x1f4005450d9206 0x32e14880ca80fb) (w 0x2a148cdd50015 0x12e4005442f885e 0xb5c16882988017 0x60e0c182f285a3)) (q (w 0x4c02cc0590f1d 0x60c1a342d78036 0x3c42704183856e 0xa142ea40f1897e) (w 0xb5e00e82d6850b 0x12e63da8029111d 0x864158845d0785 0x21141f844bf82e6))))) (q (q (q (q (w 0x144e189884c87e3 0x53c24d805f0601 0x206202fc2c1136a 0x58c64b8dfd08ce) (w 0xc061cb89c682c7 0x2cec1238d19083d 0x107e2e1831f068e 0x1ca233c323089d)) (q (w 0x2d243d94073848a 0x9c613888e48a4f 0x150e2ec85dd1135 0x154e17d8d2911a1) (w 0x15861198315066d 0x15a647b8a91107d 0x19243f2805d0fb9 0x20422c4c7e30c86))) (q (q (w 0x834182459197e2 0x9bc16388448b33 0xbec5858d290aa6 0x1e4c3cf87c7197e) (w 0x33fc60580a718ba 0x1f843e887630726 0x1ae43c94553827e 0x33fc60580a718ba)) (q (w 0x1f3409385988b3b 0x167464283130666 0x167e3b187d10fc2 0x19fc2d0c57d060d) (w 0x169e10685750062 0x7b401881a3060d 0x15342cb83030396 0x1f341708b8e8347)))) (q (q (q (w 0x17fc23983050062 0x1a740d1855f0d02 0x4fc34c879f0dae 0x1f443b183c10b4e) (w 0x41c3f08643190a 0x154c3e7859f0676 0x176456941a38fc6 0x3cc0d143058ca2)) (q (w 0x169c182859f0676 0x154c3e78c850782 0x34a43f187e10c86 0x15344c483050f26) (w 0x1f443b183c10b4e 0x1f3c3f08643190a 0xc2079c7e30aa6 0x128c0e5861305c2))) (q (q (w 0xc20d1c5dd0a96 0x9bc170860903ba 0x27cc3148ad5043e 0x68c07984bd0ca6) (w 0x49c4c48335020e 0x167c2d3854d060a 0x1d8c64283c10b3a 0x190c03687e10fa2)) (q (w 0x1f1c3f185530f9e 0x3214183803081e7 0x32942be81fd0f8e 0x190c3f085750cfe) (w 0x1e9401487cf0782 0x1f1a0d1c7e301e6 0x1e9407f81a3024e 0x1f843e8876301e6)))))) (q (q (q (q (q (w 0x193412a87cc81e7 0xccc45a87a504de 0x22bc1988d29020e 0x1f743c987c7024e) (w 0x336c4c480970bb2 0x153419f8bf915a6 0x2ebc03687d10ec6 0x1f9432781530f9e)) (q (w 0x5720d1c7e101e6 0x4bc29085a507f2 0x17418387dd0af6 0x166410687cd0062) (w 0x3cc3f281530f9e 0x1f843e38c850346 0xd444ad412f8fc6 0x24d411982670eea))) (q (q (w 0xc4c0d6838d0d5a 0x17b405141dd80da 0x17c416a421f8bb2 0x1b9c19880a30576) (w 0x6940ee821f0f26 0x167409787a501fe 0x2ebc3e887630f8e 0x3cc3f2864f02a6)) (q (w 0x28e0d187e30fc2 0x1f2c0a98daf0f9d 0x28c0ba40f38146 0x2242fb8d00825f) (w 0x69c36b875303de 0xfb4113869908b6 0x302c0538c5d18a6 0x5d62ef839705ea)))) (q (q (q (w 0x3cc0ba812f0f9d 0x3ce3f087d10f4a 0x4be05183430f95 0x276c5c884a31135) (w 0xdb43e387cd05e2 0x356432880fd025e 0x153456989f31966 0xc7c2ef87d10ec6)) (q (w 0x1f2c07980290f9e 0x13a2097c7e10146 0x2f520bac3c10aea 0x226c3c981a38e46) (w 0x2a8c2f68baf0a8e 0x1ccc0ba87e50c9e 0x18e42c48b91127a 0xdb43e387cd05e2))) (q (q (w 0x1f3c2ef87d10ec6 0x28c3e580f30052 0x77609787e30fc2 0x1e4c5c881a31725) (w 0x1f1c2a3864f175e 0x1f443b1893d0bda 0x1f842ef8aa30c6a 0x1f1a0d1c7e301e6)) (q (w 0x68e3f081a305e2 0x12bc2f6868d0e4d 0x276c4b1895b0246 0x192c67e87c704a6) (w 0x2ebc2a381a30f9a 0x1d8c32786351546 0x77409785df0fa2 0x1f8407980290f9e))))) (q (q (q (q (w 0x190c0ba41a38fc6 0x1f3c09781a30fca 0x2942079c0f30052 0x15d40fe867f0b42) (w 0x7ac3e5412f8782 0x23d2051c0f30146 0x1f32079cbdf05da 0x18c430b81a38b12)) (q (w 0x28c3ed824f05e6 0x776256831f068e 0x8c18b81470d75 0x365c2a28da5043f) (w 0x1d8c1178275048a 0x7743e580a30fa2 0x1f1c3f082fb042e 0x87c13a42678f9e))) (q (q (w 0x8dc6cb85451b4a 0x22b40318270843f 0x97c13987cd0faa 0x87c141822d04a6) (w 0xcac3f082fb04ce 0x1f443b182170f8e 0x7743e5806d0146 0x28ec671421f8f9e)) (q (w 0x1f8417d83691616 0x3543ab80c10bae 0x1f443b183350d76 0x8ec11980a30fb6) (w 0x2240308b1e84cf 0x16b40f786e504e3 0xc5c36a8819034e 0xce462c83ed0c42)))) (q (q (q (w 0x22b41b48c5d11ca 0x7743e587d10ec6 0x8cc10f82670f9e 0x1f8417d87d50476) (w 0x99e3e781dd0f96 0x1e543e6864b0c49 0x1f444ce8b55021e 0xb1c44442bb84a6)) (q (w 0x3ac1b48b0b1a52 0xdec13982bb066a 0x1d8c133813f00c6 0xbec3ea823b0fa2) (w 0x1f3c0ee87cb0fc2 0x68e32581a281d7 0xbca075c0eb0f8d 0x19842eb86310182))) (q (q (w 0x22b419b83110c42 0x68c10f80a30fb6 0x3ae0ee87cb01d6 0xcdc31089e50cc1) (w 0x1f1a048c7cb0122 0x1f2c0758091046e 0x9da048c7cf03ba 0x1e6c39f40eb85ea)) (q (w 0x2d2c57e816283bb 0xbc451d87d4843f 0x99e3e387e10bbe 0x304126829b0fb1) (w 0x132426580730eae 0x18c213bc0a30fb6 0x1f6c17982bb8346 0x5dc3ab832d0146))))))) (q (q (q (q (q (q (w 0x8b216ac267048a 0x2ec12443178506 0xcc6141832b123a 0xcce05180c10fb5) (w 0x1d5c179832d0575 0xcc405187db0666 0xaee16a82670122 0x10a4051890d0fb5)) (q (w 0x1f6426481a30c62 0x1f6c0488085049a 0xaec13382d50146 0x5d4652812e810b) (w 0x68c04280910aea 0x10b424687dc82eb 0xcb43e6875700ba 0x1f6c55a8631064a))) (q (q (w 0x68c04287e30146 0x340a042c1750fca 0x1324265827709f6 0x28c3ed80850c5e) (w 0xe744f28978810b 0x5d43f287cb010a 0xc8c6a58756810b 0x99e05187db0642)) (q (w 0x12d402e8b6d0f99 0x153c31887dd0996 0x2443f1808504ce 0x1f940d180a30fb6) (w 0xb04497405d82ea 0x216164860d057e 0x2461ee89170fd1 0x33da051c20900b9)))) (q (q (q (w 0xfc20bac3731976 0x7ac18087d705da 0x221c3d082a310a2 0x11dc5ab41a39006) (w 0x68c3e285a90413 0x353a0d1c80307ba 0x21443cf87511722 0x2d6c20f8247049e)) (q (w 0x27cc02e84a31406 0x311c17889db0e66 0x221c3d088cd0bbe 0x7ac0d188671006) (w 0x9de0ba886684cf 0x99c3e241a38346 0x30c423b41a38346 0x200c44c8a03045e))) (q (q (w 0x10aa133c7c5119a 0xc041cb82ed045e 0x4fc0d181eb1406 0x99c13b880304ce) (w 0x99e1b683bc8347 0x1d443bf80d51725 0x93c1d085df05e2 0x221c3d08477048e)) (q (w 0x5d43e288cd0346 0x280c13388511006 0x1e8446b88cc82eb 0x68c0ba8867110e) (w 0x1f1460188cc84cf 0x219c13388510546 0x5d640181a302ea 0x1e841cf83411199))))) (q (q (q (q (w 0x68e0ba8839110e 0x28ea133c2f30d21 0x321403e42778bbe 0x1740ba8839119a) (w 0x8b203ec1a310ce 0x25b2116c25d04fa 0x1741b483a50562 0x282441c425d919a)) (q (w 0x22ea13ec3dd02ea 0x221c3d0803f0b3a 0x9740bb81751072 0x17413e88cd07ba) (w 0x8dc1c7899284bb 0x68c03e88cd04ba 0x1f640181751072 0x3946d881931385))) (q (q (w 0x17742ec8c7d0e6a 0x29820bac54d044e 0x68e3a7869b0bee 0x95449a8ba512b9) (w 0xf4168425d8466 0x1fc27b84f3022e 0xac423f84ed05e6 0x229c1d48706807b)) (q (w 0x22b20c4cdb10312 0x80c02e427d807a 0xacc3428c4c8547 0x172403e42b380da) (w 0xafe0948d0e8577 0x172168c64300f9 0xf7405e837912ea 0x24e446140bd8f4e)))) (q (q (q (w 0x1ffa16ac3c11406 0xb5402e4301988e 0x2f43f681eb0602 0x2be05783da817b) (w 0x17405786490ff5 0xd1c23b88c31b36 0xe5c05040af8c5a 0x5fc3c587fa8143)) (q (w 0xdb43f58801065e 0x11dc46180a10fda 0x1d9c3f780af1406 0x2132057c0bd00fa) (w 0x2f641d88471b9e 0x1fb20bfc5fb0911 0xb3c60842d58162 0x92e241824a8603))) (q (q (w 0xc0403e876105aa 0x18b40be8db50536 0x17540ff82030396 0x804244828b02fe) (w 0x1b45bb417f863e 0xc0616a88648517 0x4a190c3b71041 0x12fc14a8323849a)) (q (w 0x92c03f827f02ee 0xc7c0bf84890396 0x5cc126886a8667 0x5dc22e803f052a) (w 0x54c125807f04fe 0x12240e5833300fa 0xc0418f820102fe 0xfe100820302fa)))))) (q (q (q (q (q (w 0x20820bfc07f0342 0x3382125c06d0c7a 0xb3e167829586fa 0xc2e176830b10c5) (w 0x1fb4188846f11e1 0x5642848c6e8667 0x208c199817e866b 0xcd40b04333863e)) (q (w 0xcee29184ec866b 0x34141a6851f0ff5 0xf643f787f902c6 0x1b40108c7d173a) (w 0x157c3178311073a 0x213464287ea82c7 0x5fc19281630683 0x20a449d883482c7))) (q (q (w 0xc7c0b1834d8fd2 0x2d040b3416382fe 0xc145c889f30d1a 0xbc449d85df1672) (w 0x1dbc412854d106a 0x1fa42af817f0042 0x58c18f83251042 0xd4611b89f082cf)) (q (w 0x94c15487ef0cf1 0xfe42ea82df0126 0x4c19a8c110bfa 0x68405480810066) (w 0x5cc1c0818f1a6a 0x2e740cd837d02d6 0xc440b1816700da 0xfc199817f0c5a)))) (q (q (q (w 0x2a2049c325065a 0x244c11482d31a6a 0x18b4167857d0aea 0x58e0498333007e) (w 0x17020b3c29504d1 0x22da0c7c5fb15ae 0x20d443f87990cf2 0x32140c78820852b)) (q (w 0x15cc3f4418f8496 0xa5432785df031e 0x56c087850f00fa 0x162c05480130a42) (w 0x5ac0b980810066 0x58c69a819b0342 0xc4419980930676 0xc7c192862f0c5a))) (q (q (w 0x682049c17f007e 0xcd2019c03f0066 0xc7c192803306ea 0x24c1ee803f065a) (w 0xf744bf80bc8067 0xbd44bf409385ea 0x1dcc41e80a0817b 0x30c049833b017a)) (q (w 0x24e03e83dd08de 0x2f631682cf1551 0x24a0b1cdef10e1 0x4c2da85cf0556) (w 0x20401c803b00ee 0xfc3168d230342 0x5fc190862f0066 0x1de192831f07ba))))) (q (q (q (q (w 0x1a1c69a85fb0619 0xb1401f8033017a 0xa5a049c32b02fe 0x59c20282d31a6a) (w 0x24e049817f007e 0x1ddc411867910b9 0xc44049818f90a6 0x24e0bf8077063e)) (q (w 0xa5631685211bc5 0xa5403880d1096d 0x10140aa809308c6 0xcc03b818f02ce) (w 0xfc188831f02fe 0x20ba038c3250656 0x193c4bc8941073a 0xec1c085d50bae))) (q (q (w 0x1c40d0819b0072 0x5fc01980bd00fa 0xee049831f007e 0xfc01980bd0b19) (w 0x34740cc40718076 0x24c01f85d50702 0xecc64d8cd281a3 0x94c1aa82730c1a)) (q (w 0xc3447782df0a8e 0xfe441a8d3505e2 0x2084417809102ce 0xc44412876f1046) (w 0x1dc05e807d0496 0xc7c01f817f0066 0x175c01d8093064a 0x193c2b980d10ba2)))) (q (q (q (w 0x5fc01980bd00fa 0xee06885d7007e 0x246327857302fd 0x170421b85210b45) (w 0xffc69a8155096e 0xec048882302ce 0x24c03880d10bae 0xc7c19583250c5a)) (q (w 0x1dc05e807d08c6 0x200201dc03f0066 0x1d9c33c407190aa 0x321445b40778fde) (w 0x20400940918ff2 0xec3178d230342 0xfc0b18033007e 0xe4c0ba82a68067))) (q (q (w 0xfe02787648077 0x2061958033065a 0xf7433c830f0061 0x2f65bc8aec8127) (w 0x1c2410080930101 0xc4418f875b0816 0xcac019832d0103 0x102c01d803e8127)) (q (w 0x1d74192877d0e12 0xcb418f875b0126 0xcc3c0832b0066 0x4ba01dc32d0656) (w 0x101411482d3190a 0x1d7201fc5750782 0x1c24205803f0d96 0x1df4101862d003e))))))))) (q (q (q (q (q (q (q (q (w 0x1d9418f875b064a 0xcc01d862f0676 0xcb43a3832b065a 0x1e0201fc32b0066) (w 0xcb419580330102 0x2040a9875c8103 0xcec3b2803f00fa 0xcac19680330076)) (q (w 0x9b43b240338c5e 0x12e442b403b87f6 0x1fb401487f8807f 0x24e2b585388103) (w 0x3460dc83cf0275 0x20ba069c64b01a5 0x211a097c0f901ee 0x314209dc8b30236))) (q (q (w 0x100a00cc0190272 0xdc4fc413986e6 0xdc46c6816108d2 0x5863278c0e82ab) (w 0x359a0b1c09b0899 0x31942ea41679202 0x131c29e80e682eb 0xa6c06040e78266)) (q (w 0x5fe0d0805c8267 0xcea0c7cd3900b9 0x10bc02e41998992 0x6e62f6893c8343) (w 0x80e2ab85e10cbd 0x6820c5c5410315 0x6861ee864f1afe 0xe54114c02d1699)))) (q (q (q (w 0x15345208c5d01ba 0xe4c2a486628497 0x15e403e426d8ca6 0xb1c6ab8b28852b) (w 0x37b439588890896 0xbec1b48b0b165e 0x11fa154c393092e 0xaae1ee80810a3a)) (q (w 0x4fc197832501a5 0x13fc08d87eb021e 0xaac3fd852f0a62 0x19842ef83a507ba) (w 0xaa4136805d0cc6 0xe4c63e865300da 0xf3c3c840d388aa 0x9b6036878d193e))) (q (q (w 0x1cb4224890b09f9 0x34c1f382eb0c12 0xbc0a7814b03a6 0x2bec18a868b004a) (w 0x125c19c833d11ca 0x2d2c331852f0a62 0x1b415486610bbe 0x11541c98c7d0ca6)) (q (w 0x34bc4a3821c804b 0xbac0e988890ffa 0x125c22a83e707d2 0x9413680fb0a62) (w 0x194c03686630a5e 0x34c014839318fa 0x30c58587ee804b 0x102a017c39303d2))))) (q (q (q (q (w 0x34e51482b109ee 0xfb419c86091955 0x21dc0e584410172 0xf428e80d310d2) (w 0x143bd840f0726 0x1b422b840d0012 0xbe0148873005e 0xbe0178c850fdd)) (q (w 0xb0411f86dd0f2d 0xfb44ec833d0936 0x76c07b8c03161e 0xe4c24b802f00ba) (w 0x21fc00480050ef6 0x261ee8162800b 0x1752017c4cd10d9 0x143402e403d850e))) (q (q (w 0xebc0e588a70173 0x177c48883e707da 0x12cc1c98661075a 0x21cc3c683dd0d0e) (w 0x31c0b1864f0cce 0x238c41740c787ba 0x9fc0ea40d38726 0xd9412f8dfa83ab)) (q (w 0x8761b7858f06c6 0x190c25982a10cf9 0x20ba11fc0c700fa 0x36d411f426d83d6) (w 0x270445c83dd02c6 0x3ca11fc7f9111e 0x367a143c8730f1a 0x1a046d881890bd6)))) (q (q (q (w 0x1e340fd8579108e 0x31c03e864310e6 0xea0fdc7bb01a6 0xcc68f82b11676) (w 0x21cc3c6818900ba 0x1fe4143847701a6 0x8fc1ee88b902c6 0x211c18e821c8077)) (q (w 0xda41d286430076 0x1f40b187f901a6 0xee1ee88b9018e 0x62631883d7070d) (w 0xe940d381fb0dc1 0xbec0698b0b06d2 0x31c03e823f02c6 0xcc3fc88b907ba))) (q (q (w 0xec417843d00ba 0x1fe4439878d0f76 0xee45c83dd02c6 0xa1c43982a904d9) (w 0xf740b187f90076 0xdfa01dc23f1172 0xec21b85790c86 0x31c03e81630ff2)) (q (w 0x9b411f83dd1172 0x1fe4439878d01e6 0xee45c83dd02c6 0x1fa2063c2ed0329) (w 0x64c3c282e7054e 0x2cbc43d40d383ae 0x34c3b783370ece 0x11ec1f483e70e6a)))))) (q (q (q (q (q (w 0x29043108651081a 0x15343318c7d044e 0xbec17685e281a7 0x1534520847b1742) (w 0x241c8824a832b 0x2e8432387e9032a 0x19441c1822718fa 0x34c1d2854d0cc6)) (q (w 0x2601d815300fa 0x1fd44228adf0f35 0x244108c23074e 0x11ec3cf80d30ede) (w 0x2e8463e82271482 0xec2a686630ca2 0xf8c5b381928013 0x2e8415389c3094e))) (q (q (w 0x26641dc41958a9a 0x3940ca808d011e 0x34c39a87010012 0x29044b2865108f6) (w 0x54c3318c7d044e 0x2601d854d1742 0x3822047caa502c5 0x23c15e80d38912)) (q (w 0xf842cd85970366 0xa43d5876f07ba 0xe5c069408f8076 0xec01483930f56) (w 0x34e004839900ba 0x3542df81091061 0x34a072c7ab00ba 0x134405440d3857a)))) (q (q (q (w 0xb8403e81d50912 0x166c1f5892b093a 0x312c01988450f36 0x1fc66180d300fe) (w 0x1b0c04780e50eb6 0x1dbc2a68ba10f3e 0xe4c3d583970562 0xe6402e803b0052)) (q (w 0x177451d408f8012 0x20a410a816307ca 0x34e004839307ba 0x193c04b856504c9) (w 0x394418807d0d7a 0x1742a685bf0432 0x58a072c7ab0ede 0x4263288ad30bb2))) (q (q (w 0x12040ea806b0151 0x2f1420d815300fa 0x34c6618109011e 0xcc072875b00fe) (w 0xe4c02e87ab0562 0xf740048399072e 0x172004c03b0052 0x36445f7839708d6)) (q (w 0xa4004828b0416 0x25743b940098076 0xb5a019c045008e 0x33a035c24d0536) (w 0x125c1ae8b0f05d6 0x5e40ed80f707da 0x15dc03e408f8726 0x34e20a851a819f))))) (q (q (q (q (w 0x1406182a90fe5 0x13c40b884c281cb 0x42603e85771232 0x4220bcc4c912f2) (w 0x5e42ee87211466 0x5f4264852d18ba 0xec1c980050186 0x1a5414e41098052)) (q (w 0x126c047831500be 0x2bec6b883ed199e 0x1407b81db161e 0x1c8202fc3931696) (w 0x18844b286610bba 0xbd414f408f98ba 0x42400880d282f3 0x17c02e80290076))) (q (q (w 0xe4c0bc401181ca 0x10d2069c0050052 0x198c38a861f09fe 0x1c843c988930512) (w 0x111422480490942 0xf9c0e981470282 0xce462e849707da 0x34c03585b50836)) (q (w 0xcdc117813f0022 0x39402f8025011e 0xe4c0368029000a 0x12425088268213) (w 0x74c0a384450892 0x85c28283fa8283 0x4240a08b5d0d16 0x1ac2da841b085a)))) (q (q (q (w 0xcdc07d822f01a6 0x94154808f0672 0xec5a58005027e 0x17c02e83930052) (w 0x46061801101ca 0x37444980690821 0x30c24b8c5d1626 0x31f45888b5d0582)) (q (w 0x1400881e911da 0x367440040058726 0x1ac0604025800a 0x17e014803b027e) (w 0x42034c11700b9 0x144654011804a 0xec42e40058022 0x960a9803a8023))) (q (q (w 0x60a047c37103c9 0x3340dd40c3863e 0x34e48d8010819b 0x8b2072c32b09f5) (w 0xecc0d54109848a 0x5063278670822f 0x22b20a3c2450661 0x1426d41799906)) (q (w 0x656237827c8307 0x2baa007c00f057d 0xec438b41ab87e6 0x39e19480e68367) (w 0x19a063c005018d 0x2bec47040678c7a 0x74e2b487be8377 0x1f20eac64700f9))))))) (q (q (q (q (q (q (w 0xf4403e41d78c8a 0x7961e3807c83b7 0x1f20f4c3c100f9 0x160c03e41fb8bfe) (w 0x8562bf807c8417 0x1f210bc3c900f9 0xf5403e42198796 0x8b61e9807c843b)) (q (w 0x1f211fc5f900f9 0x15f403e424b8aea 0x9b633e807c84cb 0x1f213ec67f00f9) (w 0x1a0403e42878cf6 0xa26333858a80fb 0x161a14ec6670c01 0x199c2c6429f8cce))) (q (q (w 0x5be0b7805c8543 0x1720b8c17100b9 0x5a402e4197832e 0x5ae0b5805c82d3) (w 0x1720b6c16d00b9 0x20c02e417382e6 0x806100805c8107 0x1720ffc1ff00b9)) (q (w 0x1fc02e4205840a 0x1ee03d805c80ff 0x1720fbc1f700b9 0x81c02e41f583ea) (w 0x66e0cd805c840f 0x1720cfc19f00b9 0x5f40bd405d833a 0x5f60be821082f7)))) (q (q (q (w 0x6ea0cec207051d 0x6ee3ba886f0936 0x81e2e08295086d 0x66a108c23f050e) (w 0x88c4f3428f82e6 0x5bc3ae42239966 0x145c0e3829e854f 0xaa60ed807c853f)) (q (w 0xa0c07281730715 0xaae0ed826c8507 0x98a158c32b0505 0x5fa131c22d03b6) (w 0x16ec26942bd80f6 0x1d741b582bf850a 0x30a46f38a0d09ba 0x3214279892511fe))) (q (q (w 0x10f405842c18a46 0xb3e43288530eee 0x8e016802313d5 0x42160c2cf0581) (w 0x214c3bb82c10b3a 0x17415283888583 0xb061608862854b 0x219442b8c390161)) (q (w 0x2d42058c2c10f5e 0x189c34e84e3166e 0x3fc4cb8a9f0476 0x60c43142d39696) (w 0x60e42b82c10f5e 0x33c21e81730a7d 0x137443184c912f2 0x2c442987770306))))) (q (q (q (q (w 0x25e413142df8bae 0x192c4d4836706ca 0x52c188883b021e 0x4407f8a9f1ba6) (w 0x1ebc42b806305be 0xb042eb832f06f6 0x1d0452981f285bf 0x1b544da8be50c96)) (q (w 0x316416983111076 0x3fc2b08a9f1ba6 0x1ebc42987770022 0xb04058832f06f6) (w 0xb4e179863083e7 0x20ec18889a904cd 0x52c4728339021e 0x5bc0ce819a8297))) (q (q (w 0x3dc20a82830eba 0x18c0c180c10296 0xdec3d781f310ae 0xb7c058832f0582) (w 0x52e03d805c8163 0x131c28e82951515 0x6760e381be8307 0x6fe0ea81e504f9)) (q (w 0x2a20e3c2d71561 0x117a0f9c219042e 0xb4413642178a46 0x99e0ea82aa8433) (w 0x5e00b80290075 0x66a01dc0b10fd9 0x9fc1c240b182de 0xaae03f817e8507)))) (q (q (q (w 0xb060f2824b080d 0xb5e0bb824d00f1 0xb4411f81750b81 0x217c002883082eb) (w 0xa46a5801085bf 0xcb4195875a85cf 0x141ee82e705d7 0xa5413e42e7863e)) (q (w 0x7940ea826c85eb 0x10d42b1843883ab 0x2a2186c6db0b2a 0x5ac1c3430f80f6) (w 0x8b61168282862b 0x2a2141c21d0629 0xc1c2484315840a 0x8f611e81f7040a))) (q (q (w 0xcae31c811b06b1 0x53c29b80ad0321 0x2c6c3cf81d90d9e 0x177442181a509c2) (w 0x156407c8aa30bb2 0x9545c540ad8c9e 0x226a0c8c95b05fa 0xd4c1b0856d04aa)) (q (w 0xecc5918117036a 0x20e041817e836b 0x9f20ecc31f0459 0x6cc04a433185a2) (w 0x27d4293880c812b 0x25413941b3959e 0x50c11c40959022 0x2560d980951022)))))) (q (q (q (q (q (w 0x16540f38c6d03a5 0x27b425389c3083a 0x6ce06781be8287 0x9b211cc2f10d41) (w 0xab41c4433383d2 0x5cc0a5805d04d2 0x52e132830680bb 0xa92156c27d080a)) (q (w 0xffc152c30702d6 0x21c42428298866b 0x8b41c4832d032e 0xae214cc42504fe) (w 0x31f40b3433983b6 0x193c1c981610cc6 0x92c0f4840282cf 0x76c12043598146))) (q (q (w 0x8b4187817e8483 0x5bc3ad430f8506 0xb44108435d8562 0xa6614c80a88423) (w 0x20a21b2c43702e9 0xd9e002844d185a 0x2a20edc1db0849 0x442116c283045a)) (q (w 0xdc411e41118726 0x4e60f48138847b 0x7f4202814b0661 0x52e12581e903b2) (w 0xa540c180d10b49 0x46c0c38a1681a3 0x34628e80d08307 0x8341b881e50805)))) (q (q (q (w 0x132c0bd41878496 0x18c41c38265019e 0x5ee125831f04fa 0x766168823f04d9) (w 0x1012141c265037d 0x75c17a42958146 0x20dc55088b883af 0x7ec10c42f59182)) (q (w 0x86616787ec83f7 0x208c180839f141d 0x7fe0ff822c859f 0xdae192830f861e) (w 0xc3a1b6c23f0079 0x159c4b843759852 0x1fc214437d97e2 0xdfe0b9830f033e))) (q (q (w 0x7d60fa816d0335 0xdfc18780130829 0x1eb400288208027 0x10040de82ae861f) (w 0x7a4199827d0806 0x1f7c0d58796837b 0x102410281f28357 0x7dc201427d8802)) (q (w 0x131415442af83e6 0x7dc18a437f8b0a 0x17ac49e82e1080a 0x7a4168833303f6) (w 0x1f40f1819a862b 0x21bc05585908703 0x7ce1d281f3125e 0x4ae497812b10dd))))) (q (q (q (q (w 0x7a40fb82050531 0x2f214cc1e907fe 0x7a40fd833308e6 0xabc18340bd85a2) (w 0xe2213ec27d0176 0x14ec0cd4197832e 0x10041028268855f 0x59456243338812)) (q (w 0x59634c889b0d9a 0x1e9a1c1c0af1abd 0x1ecc512438b8cd6 0x9fc1c4438d8c7a) (w 0xa7c288438f8152 0xe462f58140853f 0x5e21cac2bd04d1 0x37c1c443a78546))) (q (q (w 0xe2613f8615079a 0x5fc0cd807f054d 0x5bc03f8058854f 0xfea02cc19b02fe) (w 0x13cc0cd807f02de 0xbfa1d6c2b102fe 0xbf400a42ff8252 0x34540b48260802b)) (q (w 0xf41d2839084c3 0xc1c1ff43918612 0x1ec0b5837704d2 0x5ae051817f0336) (w 0x258c30682e910c1 0xec63bb885318b6 0x53a1dbc09b1069 0x2140dd8c9b07fa)))) (q (q (q (w 0x5cc0728780810b 0x5fc0cd807f02de 0x59408b8ac4829f 0xc6460441179136) (w 0x596363869504aa 0xd7a0ddc39507fd 0xe56041819b02e6 0x2a413f819704f1)) (q (w 0x7dc102830704d2 0xddc15b804e832f 0x66c0dd807f02de 0x35c0cb41bb82fe) (w 0x6ee1ee84790376 0x1fa213cc5f30281 0x16c22242b796de 0x3c4d482588773))) (q (q (w 0x3e1b8851f0262 0x96609f83830fd1 0x66c18f816f19d9 0x96405187e90707) (w 0x2a8c0a4897884b3 0x14043a381470bae 0x119c5e487fb0236 0x5263f4893f0fd6)) (q (w 0x1fa40578c47180d 0x7a40bd43bd827e 0xb441de87e902f7 0x5263ff82590292) (w 0x9c47b85d90029 0x6bc16688291522 0x193c19f81ad04d6 0x1ce424f42598ede)))))))) (q (q (q (q (q (q (w 0x10d447b871503ce 0x132c060875a83cf 0x13bc03983bd8522 0x79c27a8529124a) (w 0x129c5db841b1766 0x24ec03189ed1522 0x208409f82591052 0xbac2a742598516)) (q (w 0x1efc2ef8baa8783 0x46c0a68b2302d6 0x20a403183cf1062 0x4fc1ee864f035a) (w 0xd6414588210ede 0x4fc1bb883504b2 0x1554090882882d7 0x5340c28a328243))) (q (q (w 0x60e08d8183142e 0x18c0c183cf1061 0x7340d542599052 0x285c42d814d01ea) (w 0x20c207ac0630236 0x18c5d980f501a2 0x48412c824b1052 0x2084145816b106a)) (q (w 0x34609f83dd0ede 0x3d61358bc9117d 0xc7c1a384c10c61 0x3d642680f505a2) (w 0x23bc3e9859316b9 0x7ac2ef82f113b6 0x18d419f81ad035e 0x113c6a5877c8243)))) (q (q (q (w 0x21020b5c4ad08ce 0x486090816b1276 0xc7c1a381c90c61 0x3d4090816b85a2) (w 0xc7c0b7824281eb 0x1efa090c0a30336 0x9cc5ec80471756 0x13fa021c3b30086)) (q (w 0x212400a8b85022a 0x19cc021884107de 0x11d4390852f0a62 0x193c47781b90be2) (w 0x24f44ed89bb0bbe 0x7ac0b58a5905e2 0x135407a83cf0242 0x51c1fd404387ba))) (q (q (w 0x119c2eb85b50182 0x15546cd8aa308ee 0x18c0c140f582d6 0x3d41e78895117e) (w 0xb440bd4115909a 0x45607a81150243 0x48408a893f03d5 0x524068804301ea)) (q (w 0x113c6a587808087 0x225a068c4ad08ce 0x232c2ef82f11476 0xbc45798acc81eb) (w 0x20dc44b80d11196 0xb6a021c1490086 0x2042068c3ab1ac6 0xd4c18d83670056))))) (q (q (q (q (w 0x46c4f08a17051a 0xf3c41482df00c6 0x193c1d58b2b01a2 0x4fc4118821056e) (w 0xdb420c81c681a3 0x132402f806b0eb6 0x34416886310996 0x4fc411832105ce)) (q (w 0x3461cb897a80d7 0x1ae021809d00d5 0xde41a2890914cd 0x20dc43282d105ce) (w 0x4fc021806b0ec2 0x33c26482f88087 0x147c68283c080d7 0x20dc1358831098e))) (q (q (w 0x83429183ac813b 0xbcc2db8630819f 0x4560608147007a 0x249414885b5141a) (w 0xe4400d41218a46 0x1d6c49289850522 0x148c122817705e6 0x18bc68282ea8037)) (q (w 0x148c00d81210293 0x20dc1458821013a 0x109426483bc8037 0x48616881e90c62) (w 0x5c4124822b0eb5 0x21c40cd83070b62 0x5ee10081f51a96 0x2ae42da8ae502e9)))) (q (q (q (w 0x804041817b0522 0x29fc03e417b9052 0xbac0f4855f0182 0x66a0c1c5550b2a) (w 0x9140bb875b01c6 0x4840c1820102f6 0x20a41688835094e 0x5d42de82108243)) (q (w 0xb4a0bdc5b5141a 0xa44060817b048a 0x92c0a482d100d6 0x6e00d81210a46) (w 0x168c14481c31a91 0x148c492820d0232 0x379c17984271572 0xcec27989251b76))) (q (q (w 0x1ae410809d0a46 0x92c41a85df0179 0x6e00d806b069a 0x23fc1cc82b10eb5) (w 0x2742918ad11bce 0x1612035c8230756 0xb4415888eb0a9e 0x30410e82eb0e36)) (q (w 0x17ac2eb826d050e 0x36d46b18d791476 0xb4441187e9089a 0xdd204ec3211052) (w 0x274291844d11ae 0x6c411832100d6 0x10c3b787ab1042 0x6b42ec80268037)))))) (q (q (q (q (q (w 0xc7c061863080d7 0x1ed449d87c0813b 0x5bc25440bd8f4e 0x28c256819b1406) (w 0x30c49f87c08187 0x93c3ac40bd817a 0x12c425683490a3e 0x9ac1b984d5121e)) (q (w 0xdcc5b483731b02 0x6c02181eb017a 0x85c29182128187 0x7ac05e83730186) (w 0x27205ec01b0086 0x2f40b540c385a2 0x124c06140bd8036 0x1e9c07987c08187))) (q (q (w 0x13543d7875f0186 0x4660f5801a8187 0x344431893f05a9 0x1dcc05040d18ec2) (w 0xa22068c0d11076 0x16ac2d28d070132 0x148c15184f31b76 0x25ec43140998332)) (q (w 0x3aa090c3a1127e 0x484426883b0ee6 0x464068848f0132 0x10c05e80c309aa) (w 0x16c40ba40438036 0x13cc6dd8a0d086e 0x5aa04cc1990a46 0x283200dc01b0086)))) (q (q (q (w 0x292021c5b502ea 0x1fa441489ed0836 0x176430540bd8f56 0x2f441a40c38bda) (w 0x14744c28ab8817b 0x21b2017c4c7005e 0xa441ef40d18992 0x94c5b0822f01a2)) (q (w 0x10dc1c4829d0b82 0x192c1dd82b9005e 0xbe41487ab0fd2 0x3144027832904c1) (w 0x37c03f807b05b2 0xf3c051819b02fe 0xbe05e802e80ff 0x20a40918253010d))) (q (q (w 0xbc449e85eb064a 0x1fa4325864f005e 0x18c2017c7ab106a 0xc9406881db077a) (w 0x2f612581b2810f 0xbc043c64b010d 0x92c0f1899481bf 0xc9413382a90a9e)) (q (w 0x37c178893d0bd6 0x1fa43258835005e 0x134c14e85c0805f 0x379206fc25f0212) (w 0xc9c12f8363074a 0x83417f81550eb6 0x192c327834d0a46 0x20dc0078bc106e2))))) (w 0x1fa417886888213 0x42441a81870bbe 0xbe00d802f001a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,4362510361),(4,954862085170012225),(5,130306758541356),(6,106115154255916),(7,968391030826524825),(8,14228652116),(9,70730019679249652068483100),(10,508966136420048913),(11,116558434132033),(12,7896062248093142466712),(13,117110202712116),(14,128657491853475),(15,89070240825456),(17,508960089105932293),(18,14228119617),(19,153825244086824922376754053187864040292358),(20,5704785945),(23,959372835582132276),(24,53198639566129559195000876),(25,12214247431),(26,130306625151186),(29,105557411725365),(30,130857723322412),(31,116561118691400),(32,38386973738381491434627078),(33,71334667097054843168391294),(37,609131789255712101706524459154),(38,30240126771225),(39,117108861190276),(40,508967238280519721),(42,508929300297293829),(43,135254628778116),(44,5977465739389520150556),(46,8744743085370331463708),(47,981857840652451865),(50,9740061028098951421956),(51,866596415396039959632423862327),(52,95668316930076),(53,11601929386796989586057120290449706744866798813190),(54,974901),(55,247727119315140613),(56,65974254845997),(57,119859922100268),(59,382835108740440104),(60,8707732487688676220972),(61,79724055724060),(62,1108016365116571774),(63,64382421161933756575350812),(64,116561117773849),(65,112710679625756),(66,1260139121651564799838765459385094124528107524),(67,7859137233096580431916),(69,67078262849581),(71,869295344537821337),(72,116553870123053),(73,38387896192699660763807770),(74,3506484849461946032992133365538830789774204870533356835616762148585259012),(75,4686022498754461663263),(76,959366786456731744),(77,116560380239984),(78,135254225887276),(79,212945636025510547506212257796),(80,4685909880174327209990),(81,106113677393948),(82,117111142940769),(83,62128111853628),(84,11678236816),(86,314470925269134463443109355526),(87,833265447067197480),(88,10738622492),(89,14228562032),(91,6087934491217239547929),(92,954851087570272284),(93,106114751537196),(94,986394433548173408),(96,129756667355180),(97,69826572542032),(99,3542067625268091363356),(100,117108189995105),(101,1053954476145410093),(102,1062954526427062316),(103,7859182254247433830428),(104,135254628802743),(105,116560380502100),(107,130306422997056),(108,34154958606479193253584902),(109,4990007617582793217391283436707893),(110,62128917159996),(111,609126347908788081276778176556),(114,14631067692),(115,9076784490795289206931),(116,64684246774943251159588916),(117,4169342499315303948294),(120,50583239368723),(121,34155253754390969944711174),(122,65977207595049),(134,64685353588594872987426900),(136,2435262985793991778310),(137,64683139731604748190015512),(138,8707921665814282256428),(139,1416241614785808192979475819997016026135969796),(145,4501334341499692040217),(146,10256777044239291965458),(147,279803768465865356130528690182),(149,114345842674046134130150151642155778621444),(151,954862078995406869),(153,129206911541292),(154,1108014165489508556),(155,819742003801809042),(156,9445602259983913918590),(157,7896161326729886113815),(158,7896075758343275339922),(160,69826908110910),(161,84566322259475416631715851355914291452246656358227974),(162,508967235931734033),(163,129755325423660),(165,869294242341322796),(167,87968983646236),(168,963871487609299096),(169,8523522113),(170,65289853441460719838240901),(171,15905841212),(175,109413420777604),(176,69826371133527),(177,116561118437488),(178,65965332828105317152397008694216278020),(179,314470623480495999196749799468),(180,87421577486364),(182,120407194820636),(183,10403078172),(184,120406926319644),(185,14698111004),(186,1062978717964746878),(187,11074052140),(188,864779093680824373),(190,5940563244048148340765),(191,10738565148),(195,869295343665135712),(196,1108003170305949874),(197,38387859393790404322828294),(199,120409275383836),(200,1260081947401344600522924795559505173709635588),(201,14462684238689358585862),(202,7969952812122715430965),(203,1062955625736405020),(204,120410818682976),(205,10738679836),(206,120410617405591),(207,10335911964),(208,58335356814389466836148268),(209,8032146198092026954443742073044998),(210,6107602964),(213,171521920379888319885132165231472940204036),(214,572019278774394921),(215,572010482681241625),(218,11602029752403206355003353316873123756249287016452),(220,572019282264064045),(221,64382421157430158021722140),(222,1153056757490581630),(223,1153043563351040126),(224,3911115113777477492740),(226,4685981954812607651913),(228,117112149811365),(232,403600492662010000414735384580),(233,153821920529993244626839215325955626237958),(234,1153052359444062334),(235,1153039714858549344),(236,140753260494974),(238,1580788759987879942),(240,32643432347539836961529862),(242,106115691372670),(243,311990209524241791716048486425),(244,12953575550),(245,1482796),(249,262729725137187656895651681602893338787844),(251,106113677910044),(252,810731501515186228),(253,140750240473214),(254,106114550341728),(255,6567766053901702627356),(256,106113677860892),(257,67075914178605),(258,106113677795356),(259,9076870063583101173856),(260,105565264216108),(261,122609976205438),(262,106113677860960),(263,140751716917332),(266,122610245099646),(268,864753257372188725),(269,10773146265066383122436),(271,240187570887545565334242271238),(272,954809304182333485),(273,414377899056341012),(274,2292182188181057901789774440693766),(275,59380138156092),(276,1787970838340345877),(278,801719906965225500),(280,101167217917996),(282,29318886343599606731055110),(284,1260139121817718277025936479099335716674519044),(286,9445602261082954891292),(287,16040943742),(288,101167352037502),(290,11074297900),(292,1062946280492531756),(293,141300197212256),(294,15906480172),(296,533583855219952354190379322967084104728580),(301,810735897346932764),(302,247727119315263513),(305,105014568960126),(306,122606217838688),(307,140753461764222),(308,12953575568),(309,572023679639806007),(312,10847014307804049907729),(315,508960089106153517),(316,572022031043248175),(317,35737819324452),(318,9445602261630898765852),(319,11745452076),(320,129204361715756),(321,9445602261083358216288),(322,1071986469458173996),(323,1153056760510791806),(325,100067638714487),(327,14698151964),(328,1067472970534256684),(329,55315034657855527914381348),(330,9445602264932789518364),(331,97318457180205),(332,64382421166450552355520540),(333,15906725932),(335,609132393755537921764811071585),(336,17248018529),(337,88520954478620),(338,7121298993698604154908),(339,7084279395409327390748),(340,1108016365116514430),(341,87969856061468),(342,633899656173319984793070075948),(343,122610244648988),(344,10939105308),(345,38387564173814434376359967),(346,130307833036845),(348,129205368447020),(349,101167351906430),(350,87970661367836),(351,8707921646570882490412),(352,58337460022480482365063264),(353,1745075),(354,131403116462125),(356,61026586763311),(358,67077793390669),(359,864790091011891264),(360,2023550),(363,923344036214906924),(366,130306758959148),(370,382842255767347206),(371,12013019161),(375,100617461899308),(377,117112149655684),(378,7896161325632790954009),(379,508966136420081681),(383,64382421166454402459000928),(384,105559626350620),(385,53332622934033),(386,62129588412501),(387,106114751643692),(388,981896881704689708),(389,105556404969513),(390,172881056634402428091007760192380848119833),(391,819754098429009974),(394,9445602229744189153308),(395,801732004144242732),(400,864791196093284397),(401,1067481769178079276),(405,4464503909245218242585),(408,140752388079742),(409,1153027619828400156),(410,7121298997546894852124),(412,129204898218028),(413,117112082473056),(415,572022031446188123),(416,100059182440493),(423,571993440922296373),(424,30240126902313),(428,869295891608764444),(429,116009349562500),(430,6641525997048938463260),(431,1053962173263577112),(432,572022031446270014),(434,1062978719038488702),(435,7084360407974274170905),(436,508942496182009897),(437,824242852904402972),(438,129758143692844),(446,4353868501142683164703),(447,40878182965573410635873275762281553965),(448,609138438310736401132539355164),(449,99516540059676),(452,963870937316524076),(453,99509426520088),(454,14462819362621702144006),(455,855770800954933292),(458,8633796886002286166040),(467,58034084477569508202422300),(472,2141044422109740775861842233340706025566879760),(474,19345137646807024857645062),(475,116556353634356),(476,328801260268756997),(479,59928551694406),(481,120407396073604),(482,10967246628987793886212243917952385028),(487,14430150752),(493,69825498636350),(506,21103887997606946652363135228766781446),(507,106115020038264),(509,108312768168068),(517,89070240825411),(521,222108463161378),(523,109412279795844),(524,117111747010604),(529,128657491853511),(530,12752019500),(532,14698307716),(537,2292135137391735939492473640976390),(538,21878194247),(539,1753287),(542,4169261427373574955014),(550,12886376560),(552,130306758606892),(553,1107983375740846212),(557,1824016129241743426),(562,436895897126084633),(567,105557210341421),(571,12148056108),(572,869292042378117148),(577,98960409075757),(579,1062978169551364133),(581,107764287152237),(582,118211795779680),(585,105563317854232),(586,508960090381066257),(588,508960088569380881),(594,217711557312578),(598,1482915),(601,140751716122676),(602,116010624786578),(617,8670771446647633502252),(619,130306758828076),(620,382836206574133256),(626,17614238565688349123615164721960976390),(629,1153027619828269100),(636,98967120666669),(641,101167217549356),(645,14967005383),(649,100063074754611),(652,46732801359901),(654,119311441764448),(656,119311441272928),(657,119311307055200),(658,119311374647393),(660,119311374155873),(661,69826236555309),(666,14094360739),(673,279807395427791630308244242436),(679,14430150834),(688,32988905938979),(696,12913153249393756520478),(711,100617461899397),(718,34155290647876369121615878),(763,1648386740300103726),(775,4464535452037144829977),(779,14094360757),(781,90713736257586),(786,1107986675685179542),(799,47834460299289),(806,118210453495961),(828,3136243759246444175366),(838,1751958535203815490),(842,14647012050793696116740),(843,14794586003383372529668),(844,1806001730732261442),(845,1783450743219552262),(846,15089733908562725355524),(854,247727119315181573),(857,216061149208610),(863,3252501),(869,279800140987425734942731345926),(876,3350817),(877,360328107062009881),(879,3252517),(889,382841706145816605),(891,3219773),(895,3350845),(906,3252551),(913,218260172464162),(919,3187039),(920,3219805),(922,1769972933713297474),(926,986406529988288666),(929,89070240825416),(931,89070240825384),(932,50583374045252),(941,810737003167514676),(942,864780198695960640),(944,12885942392),(946,954852191243370580),(950,954846691939754005),(952,38083487850833777065590790),(954,163424709612943488351884935172),(958,819744202422255670),(960,89070240825464),(967,729666712316706840),(969,1783483732595408962),(973,1841997538375368710),(975,1837526928123854914),(977,262470491963644309505084358662),(985,14462819345579271913478),(991,237703832053155936910962720774),(1019,1053962173935091798),(1036,14610370803813130453052),(1043,2292135137391735962018169634406406),(1045,970583378695953333385852747782),(1061,1764733062343260568157081175195652),(1066,29140413947945),(1077,1053962173800874068),(1079,34088551882774),(1097,2576128490155725788161253572739078),(1101,262470491963644302907209203716),(1102,12752167082),(1109,29016544167688114276597769),(1111,2292174755704602402217194485432326),(1118,999917878962077875),(1123,14794797680813739851782),(1131,4169261433971584245766),(1134,9076667383459068944550),(1138,32989040254996),(1139,16510574739),(1143,69826572419117),(1144,270245118056177705),(1147,387348603703902224),(1148,8053596221),(1150,67075914039325),(1151,14497259667),(1154,166075409153967171469554371470837933981700),(1156,135254225862803),(1159,12349513875),(1167,2576168112700792003365691481227330),(1168,47834460618772),(1170,14698610901),(1175,34088551882790),(1178,30240126828564),(1179,53332018692116),(1181,508960089106128937),(1182,62129789337645),(1185,1107991623554752662),(1191,98960409075752),(1201,21103969179245190470663636960839802886),(1204,436895896656257049),(1211,69826907758642),(1212,8523710524),(1213,571993440922337335),(1217,14698586308),(1218,118761551708365),(1219,90166463733780),(1220,50583239565331),(1226,12953510042),(1229,508960089106333704),(1230,328785314464317460),(1238,7099135544145080955622219556569110),(1243,738650267977228308),(1245,508931499656159237),(1249,508960090381426720),(1250,3579051196402905620505),(1254,50583374045204),(1261,62127776047145),(1265,91812442480648),(1269,508960089106317320),(1270,4169401049958951755801),(1273,7248552027),(1275,3136275284443231682585),(1278,436889300727308305),(1280,14430150839),(1281,1482916),(1286,128657491927237),(1287,436895897126084637),(1290,237708969987889299084955287558),(1291,391843405828882440),(1296,247722721268752392),(1305,8523579452),(1307,50581092016169),(1309,508966138030923824),(1311,67626139820100),(1312,50583239688252),(1313,50581561778216),(1314,62128581476397),(1315,680108421227929685),(1319,414377899861417989),(1321,5704687645),(1340,130856313733286),(1342,35666890761363059643064389),(1346,2576128491667288936085706539925510),(1352,4169401049959085973529),(1354,46732935602205),(1361,8523710556),(1369,7969822202790015131801),(1370,16510501027),(1372,1053962173263806516),(1382,328789163828871193),(1384,571993440922353724),(1385,67077457846357),(1400,62128581353501),(1402,1053962173263822902),(1413,508942496047636512),(1420,119311239938145),(1421,172883715414947215111058485853499808677894),(1425,572024230804463647),(1431,7583834119),(1437,12148162693),(1438,310774765319299077),(1445,32988905807891),(1451,105565264314520),(1453,12953510069),(1456,328785315336847385),(1457,1260143204541892748177337737138282786090696708),(1463,105565331562648),(1468,1153027620230922289),(1472,270245118056046617),(1474,26391030816776),(1480,247724370804678691),(1481,8052280037359399938320097612021766),(1486,100063477383175),(1488,6174711875),(1489,99517815881782),(1495,67077793292365),(1497,508936997617082376),(1498,328801260268757017),(1499,436879402505281544),(1502,508946892819054609),(1503,1053962174069383372),(1506,6107603012),(1514,4501537032622934777875),(1515,69826236915797),(1517,69825498619964),(1519,35738289020969),(1521,116558433640501),(1522,328785314866995220),(1524,110621361583210181670862894),(1525,14228693133),(1526,61026049794084),(1529,4169401045559898611741),(1531,46733270949908),(1532,67076719550524),(1533,69824693108765),(1534,572010484829167641),(1541,6107603004),(1545,14499438109751106387972),(1546,129203757678755),(1553,436884902009823263),(1560,4169292948172920094745),(1561,508967237542551600),(1570,99516003221528),(1574,508960090515644448),(1580,119988322837214792702394374),(1581,2576145827663652890332513010057222),(1582,7584178236),(1586,12215214247),(1588,4990002658265853808806547877462162),(1597,6107398173),(1598,6510305340),(1602,62125964107817),(1603,508966138030661649),(1604,12953510058),(1608,3209981194294838632456),(1610,391847256133115929),(1612,83567246286872),(1620,436893148413927445),(1622,53329870954521),(1625,59379802611732),(1626,32989040255012),(1628,106115020243097),(1630,128657357709523),(1631,508942496181952553),(1634,963840147165290563),(1640,69826572156973),(1653,864774695432921112),(1662,1107991623554752678),(1666,118761551708293),(1672,69824693051421),(1673,4353724369459785146409),(1674,855784546461073558),(1683,74356059205296692592320662),(1697,436871705521209361),(1701,14295654533),(1705,163424407381511107640194809860),(1708,50583239335955),(1713,98960409002033),(1715,69826236653621),(1716,864791188107345973),(1724,4169459609948582846505),(1727,69825498357789),(1729,14295908517),(1737,100617462104217),(1738,12282405017),(1740,100617461989529),(1741,69825498292253),(1751,12953493657),(1752,508942496047751215),(1754,17248551009),(1757,14430150809),(1771,12147687468),(1785,1720503),(1800,4362477613)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2373421 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x94c318831705e5 0xd9c031822f04e6 0x1fa402f8d631052 0x1eac173864b01a2) (w 0x3cc3f4405f9046 0x1dbc26a805f089a 0x1974585405f9046 0x17c439a81931386)) (q (w 0x28ec6bc85d9067e 0x42631a864f059a 0x97c20c8c150039 0x148c47f875b048a) (w 0xa4406088290212 0x192c2268d6301a2 0x17c3f488370ede 0x6c01780871046))) (q (q (w 0x17c079844c80bf 0x1dbc01788230fd2 0x6c5ad802f89aa 0x21e094845280bf) (w 0x364c30b81c916ad 0x6c017831d00be 0x28c155804e8037 0x132c278402f814a)) (q (w 0x65c275402f805e 0xcbc1bb82a100bf 0x2a4140824881e7 0x5a403d8a0d060e) (w 0x28c0cd817f02e2 0x10b42d883fb01e6 0x16d2017c01b005e 0x1343e0407b82ae)))) (q (q (q (w 0x1343f540a9909a 0x156c05480d90f4e 0x3661cf80331466 0x51c2d8898305b9) (w 0xbe00d80d9005e 0x9140bb82f31b05 0x144c478402f805e 0x14ac2ef80d98ffe)) (q (w 0xbe00d802f073a 0x13240b982af0a7d 0x16c401e40f38402 0xa7c27785b90846) (w 0xf6263851f0c92 0x170c19f82b3004d 0x1fec3fb82cd035a 0xcc01e88bf1122))) (q (q (w 0x193c036808301e6 0x6c6bf820104d6 0x177c6dd88be81e7 0x9ac00d80f30a56) (w 0x170c0e840f3805e 0x13b4506855b05e6 0x6640198a3318f6 0x10b4472810101de)) (q (w 0x148c067839f00f6 0x177c1a887fe81df 0x3bc080c39d12f2 0x5dc179833a81df) (w 0x3bc0808109848a 0x3be017801b01e6 0x2064482802318b1 0x3ce1668c5d0ac2))))) (q (q (q (q (w 0xf628f89250079 0x31340d38c870769 0x15941ed865d0be2 0xf442481c502c2) (w 0xf7404187eb01e6 0x1b419f87730c9e 0x21344208d7f0402 0x1b62ef852a807b)) (q (w 0x2134017801b007a 0x10f43f5403d81de 0x21343b980cf01e7 0x3bc01e884d00da) (w 0x53a01ec02f0036 0x1c46bf80ef8402 0x213c017801b0626 0xcb43c04101807a))) (q (q (w 0x16d450680e5022a 0x186c0cc84510182 0x1c418980cf073e 0x213c080801b0626) (w 0xc02017c02f007a 0x6c002803d995a 0x9fc161838480e3 0x325415383a500d2)) (q (w 0x141e7885f0562 0x1441d804d019f 0x11bc01d404d8926 0x14038804d01cb) (w 0x13600d802f0926 0x35fc00d834f0601 0x316a038c02f0036 0x21240b381610932)))) (q (q (q (w 0x2b442a883af1b76 0x20ec050866318fa 0x6c03887731ad2 0x1c6017864f009a) (w 0xbcc65e82dd057d 0x148c19d81990c5e 0x4064bd803a8143 0x42403d842d0141)) (q (w 0x1354075844c80f7 0x40441d8773065e 0x1c4291819500f6 0xbe026801b005e) (w 0x922026c0a90375 0x5b41fd83070456 0x14fc6a585b101c6 0x131c10a854f09e2))) (q (q (w 0x38c066819a80e3 0xa14283804f00fa 0x16c411f81750c62 0xb44278842d141a) (w 0x1c62948071098e 0x28342d884c706c9 0x1c449284f309da 0x1ee21e87a680e3)) (q (w 0x1340198071195a 0xd4411a87a6809b 0x6c0178033009a 0x1342d980a4809b) (w 0x31f406e8432809b 0xe4c6d88c230932 0x6c197844d0432 0x13600d804d0066)))))) (q (q (q (q (q (w 0x175c51d82e10531 0x1fac4f6841b0b6a 0x1eb4656884d06ee 0x2104197830f1076) (w 0xe7463e821e80e3 0xcb40f483868143 0x9140bb877d02de 0x32b441d80a100e2)) (q (w 0x1343b987ad061e 0x13600d802f065e 0x1c6125837704f9 0x239407b875f00f5) (w 0xcbc038839f0152 0x72c158805880f7 0x1ebc67587a71616 0x13403d844d019e))) (q (q (w 0x16600d832f005e 0xec002875f11ad 0x1ec2268059073e 0x13400d802f065e) (w 0x32143b381e080b3 0xddc1ac80a90bbe 0x13400d802f065e 0x8dc13d407b80b2)) (q (w 0xec00287a7014b 0x6c02c839d00f6 0x1c4079884c80b3 0xcbc187883b0ee6) (w 0xbc00d80590682 0x18d43b0404d809a 0x111403187ee80b3 0x1ec4206840f10d2)))) (q (q (q (w 0x20d2026c04d00e3 0x1fa43d5882913da 0x2a608987ac80f7 0xf0a066c39f0075) (w 0x65c5bc40cf81ce 0x1d1c3a18acd0776 0xc32071c245045e 0x129c55185dd0bb2)) (q (w 0x3ce500804c81cf 0x192c2da80df07f5 0xa84484832501c6 0x30419280f3086e) (w 0x6c656804d0c96 0x13c06784d681bf 0x13432584c70a6a 0x132401a404f8192))) (q (q (w 0xa6c0278529177e 0x2ed201ac0df049a 0x176c2f08c7d0382 0x12400087670f06) (w 0xd4020852b073a 0x1401e801b09aa 0xae41ca40018036 0x35fc24983bb032e)) (q (w 0xa6c068835e806b 0x192c01a803d849a 0xd403687c0806b 0x600d804d0002) (w 0xeec0a3830908a5 0x8bc2da842701a2 0x1fc1cf80f7067a 0xd632580c1064a))))) (q (q (q (q (w 0x175c4bc839f00fd 0x1a41534035806a 0x65428e838902a2 0x13401d837b073e) (w 0x40268035065e 0x354a01ac01b000a 0x2b3419e82e301f6 0x1e6409182370ac2)) (q (w 0x1b45a588950ffe 0xd41ce864f0696 0x1fa01ac01b009a 0x1e9c3af87c1087a) (w 0x32143e040418926 0xd43d38041009f 0x1c400d804d0002 0x914269801c8003))) (q (q (w 0x1324179841904be 0xd61928631003b 0x132020c0c10c96 0x13432581351be6) (w 0x134020824d0536 0x8dc5b0878280d3 0x6c05080470ece 0x16ec634404780d2)) (q (w 0x12340df81d504ca 0x8bc27c83370622 0x2834197864b0b6a 0x2f40f2824b03b2) (w 0xc5203fc04d0002 0x1ffc33086211702 0x35a05ec5d7073a 0xe7403f80bd190a)))) (q (q (q (w 0x11c000824b000a 0x1a407280690036 0xd2000c01b000a 0x10402640058182) (w 0x4026864b007a 0xd402787a6806b 0x6038801b0002 0xc441898cb91049)) (q (w 0x18d4000883d12ee 0xeac5ef81ea806b 0x344c412403d907a 0x214c1d587ef007a) (w 0x220c41e8635006a 0x2d6c412402f805e 0x3400040358036 0x1ffa020c02f007b))) (q (q (w 0x31f448f404780da 0x25e42b285db0bc2 0x11c642887f117e 0x193c31a8001001e) (w 0x97c67e4047873a 0x192c4bc85df003e 0x5541b882ff073a 0x11c0008523041a)) (q (w 0x7e01780350082 0x1041ce864f0115 0x7e00f88830036 0x2b4201ac8250035) (w 0x31f46dd8cc51126 0x17742ec8499165e 0x113410c8d670726 0xbc177803500b2))))))) (q (q (q (q (q (q (w 0x12020c01f0002 0x65401d8d670bae 0x7c32580410a46 0x401782ef006a) (w 0x91c149840a800b 0x163c1768d99045e 0x6c01a88530716 0x1061a58001027e)) (q (w 0xcbc22685df1acd 0x14020846f0076 0xd2002c02f003e 0x7e00282d1013a) (w 0x19404480b517d1 0x704351874d13d6 0x317406e802b0e6a 0x135465a88e518fa))) (q (q (w 0xbe2538001027e 0x20c009829b06d9 0x239c1e140418402 0x10e16880c10086) (w 0xa6c33285550025 0xcda009c5d7049a 0xbcc11786310622 0x109400980c10086)) (q (w 0x10e168800103d2 0x10dc060815f0a9d 0x7a421280430026 0x10400040438002) (w 0xab2020c043073e 0x834021c24b03d2 0xb440008041008f 0x10a424383368083)))) (q (q (q (w 0xdb417986310622 0x415880130182 0xbc3f9401385a2 0x2fcc017c7eb0fde) (w 0x113410c83930026 0x7c0028041065e 0x2ad468283c28027 0x2bd2026c4c911ce)) (q (w 0x8bc179827b130a 0xdb450685b500e6 0xb44291804d0182 0xa6c5df404f8002) (w 0xb44026804f049a 0x65401d80010a46 0x402080130a46 0xd2009c01f000a))) (q (q (w 0xba00fc0011b5e 0x7c1ce80d9190a 0x21fa00fc013000a 0x214c708886904ee) (w 0x1fbc075401b8036 0x321410c8767005f 0x6c19784d5089a 0x2009c013003e)) (q (w 0x4e00980050132 0xd200dc0a51001 0x7e00980011b2a 0xe1201ac03d0025) (w 0x9044a1812d06fe 0xdc4168832501a2 0xd40f28001001e 0x40c380050026))))) (q (q (q (q (w 0x302000c013000a 0x18c400e81330646 0x14168832501a2 0x321401740058026) (w 0xcbc26a844d165e 0x1400f846f0076 0x6dc39e40018002 0x10a40bb807902fa)) (q (w 0x1626684eb00be 0x3e28b80e10095 0x133431882a10009 0x17a002c3770c92) (w 0xddc009c2a11afe 0x1fa2002c00501d2 0x20bc3d58829138a 0x16040ce8514803b))) (q (q (w 0x1fa45488834803f 0x67a017c7ab1052 0x67a01acbeb1afe 0x8bc01c83370736) (w 0x11b423080350196 0x4dc28a853b0002 0x133432488e70852 0x3c218802f0622)) (q (w 0x43188b19003e 0xd62668649000a 0x3a466280330141 0x1eea01cc6350152) (w 0xe201ec2e50142 0xba002c005006a 0xc1c21883331afe 0xddc58c801f001e)))) (q (q (q (w 0x192415080010c62 0x9a41c7400f899a 0x5cc02e820503ee 0x3c0748d7f003f) (w 0x2f5c417400f800a 0x1415a800e806b 0xeda002c46d08c2 0x3e00080350bbe)) (q (w 0x25c41a82cd00d5 0x20a42a6864f1546 0x2084412876f0fd2 0x14b431a8001105e) (w 0xaac02b403989ea 0x1401c8d7f0402 0x1e7a01cc4cd0c92 0xefc3d9882b04f2))) (q (q (w 0x1bfc38a843513fa 0xd41d186f90dee 0x20a43f48bdb0c9e 0x20bc41088250ede) (w 0x43201ac6350002 0xe4020c0e90342 0x80414740398002 0x1401c800f1afe)) (q (w 0x2542b18302800b 0x293c0d780e7006a 0x742a68bdb1ab2 0x20943b788290fd2) (w 0x441787ab1042 0xddc1ee80130c6a 0x1534435401389ea 0x175c126829b1546)))))) (q (q (q (q (q (w 0x1600280010026 0x1dbc31a83f50069 0x892009c001105e 0x62c2ec81ad092a) (w 0x2b4c04b8013106a 0x20943b787e90a9a 0x18d4000882f1042 0x9a009c64f07ba)) (q (w 0xacc25381ad0186 0x1fe445b833f059a 0x21cc3c68847111e 0x432780130342) (w 0x1427a813f0c6a 0x20ba002c0010082 0x4e439878d007a 0x3c1ce8bdb0121))) (q (q (w 0x12ca002c0050002 0x4002832f0542 0xd62ef80b2801f 0x40078ad303d6) (w 0xb3a002c64f000a 0x3e00080110012 0xc0442b84a71951 0x11dc0a980b3130e)) (q (w 0x3c000801117b6 0x366c1cb83008073 0x40088bdb0072 0x2ecc0a14005800a) (w 0x7401787ab0876 0x2094000882f00f6 0x20a441a87e90ede 0x304c1658354805f)))) (q (q (q (w 0x95c17486d31866 0x27f402d81d303da 0x2240f640399336 0x1c6438a86d90346) (w 0x31f201cc039086a 0x177401384e5030a 0x17ac619860b05d2 0xe424a81e900fa)) (q (w 0x157c0d4802f027e 0x270c25383050b2a 0xf7416884f51052 0x15343b788250516) (w 0x20d4000882f0fd2 0xb2c10d884a804f 0x30cc2fb808917da 0x1e4c457874d0dbe))) (q (q (w 0x20a453e841d0e6a 0x27343a4837d005a 0x20d401383051062 0x15343b788250516) (w 0x9e000882f0fd2 0x187c3c9822909bd 0x2b4c65989f30946 0x177c49d830513b6)) (q (w 0x1fa42a68027106a 0x9e000882f104a 0x2a445db8bb303cd 0x2e2017c4a700c6) (w 0x1e34439843d190a 0xe63dd82010002 0x1e34439843d005e 0xf12020c001116e))))) (q (q (q (q (w 0xcac6488a171a86 0xc4c35680630276 0x10401c84f510e6 0x1fe445b843d111e) (w 0x401388730f1a 0x7c0054039800a 0xf7423c8031032e 0x10615280308017)) (q (w 0x72c020404b8402 0x1fcc0f480419386 0x1ed2026c3dd0a9a 0x7cc02083dd0096) (w 0x134093810701fe 0x26245d086790016 0xe42a68a530066 0x14013831307ba))) (q (q (w 0x7a402587ac8017 0x294c426812701fe 0x20843f5854d146e 0x2c4238773107a) (w 0x2e1ee80050002 0x9e2a68a3f15a5 0x8e45c984a30949 0x2bc06a82f113b6)) (q (w 0xd0c25a822f06e6 0xb45ce8631068e 0x2e84013831f0c42 0x15342ef865f1966) (w 0x8c0d540278c72 0x122c50b811b190e 0x2edc5d9841b005e 0x1eec04d806313da)))) (q (q (q (w 0x1e343fc888f01a6 0x18e41ee800110e6 0x9c00080b28047 0x8e168802303d6) (w 0x2134420893b03d5 0x2c00280230fd6 0xe8401a82268017 0x140c5d140238002)) (q (w 0x2c00740278462 0x98a01ac1eb005f 0xe6632889d095a 0x1704143850b0c61) (w 0x384449e85eb063e 0xb4401c81631b6a 0xc040178001000a 0xd2002c0350016))) (q (q (w 0x400580110046 0xd82002c005005e 0x72c275400b8f66 0x225c46582a11386) (w 0x15343e1837712d2 0x1441b80011172 0x22e454a80ee8047 0x14427802f8002)) (q (w 0x20dc189802310aa 0x8e0028801109e 0x82c45e85b900f9 0xffc05d8307045a) (w 0x225c58c89c30396 0x232c232839f03d2 0x22e43e182d10a9a 0xbd41a880050002)))))))) (q (q (q (q (q (q (q (w 0x22e42a687c306ee 0x200442788370002 0xbc41b4035800a 0x140118035109e) (w 0x2004427883706a2 0x3d40f54023800a 0x8e00288010046 0x1e7440086cb1195)) (q (w 0x8c432884f1106 0x400288b9106e 0x153452288ca805f 0xbc0f580011172) (w 0x14011886511f2 0x8e2f68066800b 0x19c405582c90ee9 0xbe1d2826910de))) (q (q (w 0x51201ac1f91045 0x1d3441387a30bee 0x317408887350752 0xa6c00f886a8073) (w 0x9a4152401f849a 0x1b6a020c0310176 0x1cec21a80670c06 0x302c3c986990e2a)) (q (w 0x193c5d7866118ba 0x12ac12886948097 0x10d45da86db0842 0xe8c37c86f70e2a) (w 0x12e03184d90096 0x15bc07e81910f7d 0x46c3078a17029a 0xa2c41a81ad0096)))) (q (q (q (w 0x13643b7882507ba 0x1eac000882f00c6 0x45a025c8210fd2 0x23bc4dd81b90a8e) (w 0x80c510883505e2 0x143d580630096 0x193c3b788251042 0x1fa44148001105e)) (q (w 0x13621083b88097 0x13e18c831b0d2d 0x6c41ab831b0369 0x1843d9838d0f36) (w 0x19c0268603088e 0x1e7c38a8737086a 0x317460587930e6a 0x193c5d781ad0cc2))) (q (q (w 0x1c8c22c802280af 0x1340b2800717aa 0x1bd438a872f086a 0x193c02b83a30df2) (w 0xac30482748047 0x108402d89210892 0x2ef43d983548057 0x2f5202bc31904aa)) (q (w 0xac02b869d0826 0x302c39a845b0f3e 0x193c5d7866118ba 0x54005869880b3) (w 0x2ebc210802b178a 0x543d9400b8c9e 0x47439183570bb2 0x2c02786970c52))))) (q (q (q (q (w 0x1be437d86f700ae 0x8c25d80590746 0x20941ee88350c9e 0x2e000882f0ede) (w 0x15bc0b284350099 0x104c38a838d17aa 0x2c6c22d87930e6a 0x540dc8b910a8e)) (q (w 0x20d42ef82f111de 0x12c09f800b0406 0x1dbc41487e90c9e 0x144178821104a) (w 0xcd2005c0010516 0x1eec356825d005e 0x21cc051828b06ee 0x1d92011c7f9108e))) (q (q (w 0x772015c2b10556 0xd8400a80670766 0x193c22c85d90bda 0x133c158835a805f) (w 0x19bc29985708097 0x110c39f86290c0e 0x1ecc47b879b0d66 0xb402580db0766)) (q (w 0x8ec13a893500aa 0xc4c010800300b6 0x16d2001c649035a 0x43c117815b006e) (w 0x36c43789350096 0x1d2010c13f0256 0xbf400a80bf0bba 0x1a6c0f880610956)))) (q (q (q (w 0xaa00ac6ab0daa 0x1e34439869501aa 0x1c0b2402b8002 0x841d980150056) (w 0x1484324802f0006 0x43c688731166 0xe09f81ad0c9e 0x1ecc2b587310ab9)) (q (w 0x18240a0866f1546 0xb422484a10c0e 0x8ec13a893500aa 0x52010c64f00b6) (w 0x21bc12a811f0056 0x8409f81ad125e 0x24d2016c0010f1a 0xac00382330216))) (q (q (w 0xb41d980150d7e 0x1e34010813f035a 0x7c01180030002 0x1fe4447864f116e) (w 0xf74000828b108e 0xe00580050146 0xc05183dd0081 0x211a001c0050016)) (q (w 0x23c403b40078442 0xb9200ac39d0626 0x1c00a8773107a 0xe000800b0006) (w 0x1e00881531045 0x41c037400b8002 0xa8c4fb8492802b 0x1fb40bc801f8396)))))) (q (q (q (q (q (w 0x2c012803b10ae 0x400280030022 0x28c16880428007 0xeda011c0050043) (w 0x41258023062a 0xa8c12d402b800a 0xac1908035005b 0xc0028001105e)) (q (w 0x5fc06282968057 0x8c0f4829503f6 0xc002824b0146 0xbe0bc803a8047) (w 0xde41e8d690b39 0x36c40538c0b0071 0x1fbc3f587f3129e 0xe600080110fda))) (q (q (w 0x2140d284d90a85 0x5407f806304ba 0x541d387ae802b 0x44429803b10ae) (w 0x285422140158002 0x103c20688691156 0x1b2c5858db10752 0x540148393197e)) (q (w 0xe401b80010022 0x40b180110066 0x14001802b0046 0x1e4c21081648007) (w 0x2fa00ac1a509ce 0x1a6c03082fd0956 0x1e4c25e85390ada 0x6140c6818102ca)))) (q (q (q (w 0x193c2ac80150206 0x1cd402b889a802b 0x273421081810126 0x2b400a84bb0e92) (w 0x20d40d685d90bba 0x20a45198aa301e2 0x2084145864f0fd2 0x20bc2ac876f104a)) (q (w 0x10a00ac0030002 0x7a457881fb03fa 0xb44000882f0ab2 0x8e00083b70496) (w 0x8c41188d702c5 0x2084412876f002a 0x560018001000a 0x1e343fc843d116d))) (q (q (w 0x4529802390e6 0xe00a80030057 0x1e3a00ac0a30705 0x562019c7431862) (w 0xcc53c8373027a 0x14c12980b1082e 0x93c13a826f063e 0x17ac501822f048e)) (q (w 0x7ac2ef82f10c1a 0x28c000809b002a 0xce01287ec802b 0xa01bc1eb0005) (w 0x243c3ae40399406 0x1d7201dc01706f2 0xa8c00080250162 0xe4123824f0076))))) (q (q (q (q (w 0xc0028001002a 0xe607c8c44802b 0x7ac1d08cd10135 0x560008003002a) (w 0x92c04d83150295 0x2bc40a5403b8002 0x92c107803b0ab2 0x545b780010136)) (q (w 0x4e201dc0050006 0x114a025c24b041a 0xb4418f8b3b0162 0xec026c4ad0546) (w 0x13e0028003002a 0x13c2ac8af1006d 0x26c01d804b0022 0x40018005002a))) (q (q (w 0x7a40eb81888007 0x92c1688001063e 0xde051814e802b 0x22e400288550a32) (w 0x200418987610002 0xee0018837109e 0x232c1a380b71bad 0x1f0c44b803b063e)) (q (w 0xec1fb80031002 0x6f201dc0030ec2 0x14168824b06ee 0xb44023404b8076) (w 0x20041a880050076 0xc025884f106e 0x1401d8014808f 0x1bcc41b4015808e)))) (q (q (q (w 0x11c57881ea808f 0x20dc00d814e808f 0xa43e182a3109e 0x445c801510ca) (w 0x1f0a00dc0050006 0x22e4014801b009a 0xec00a88650002 0x213a002c003000a)) (q (w 0x142ac88cb008e 0x5443280011172 0xeec0c740038006 0xe740d04005864a) (w 0x2ff407383b6802b 0x2e843d587e91052 0xa00dc0010a9a 0x70201dc00f000a))) (q (q (w 0x27b451d8b3d0bb2 0xa8445b8b79067e 0x21ac238824d032e 0x1eec3fc803d0572) (w 0x21cc3c6882f111e 0xeec01d86350002 0x6a01dc00f0006 0xec3278bf9002a)) (q (w 0x35fc00e400f801e 0x26b2007c001001e 0x114024808d0e6e 0x2f8c1728735123e) (w 0x28cc23e85db0a8e 0x193c31a80010a56 0x20c4354015873a 0x141dd80a30572))))))) (q (q (q (q (q (q (w 0x2ae200dc82f0122 0xeec05182b90106 0x2e145b1403b800a 0xbc4477896305ee) (w 0x3f459188350bbe 0x43c4ce814d01da 0x48c10182531a2a 0x20a432780630076)) (q (w 0x20943b787ab0fd2 0xc9400b86350696 0xee000801b0776 0x5c020806d0029) (w 0x6c01d80a30002 0x5600780030002 0x43c17089e30c49 0x18c00f899d0062))) (q (q (w 0xb9442b87ed06f6 0x124c429877701fe 0x192c00a80111046 0x3c00080170006) (w 0x4011882e801f 0x1b244638834802b 0x3c404f8125170a 0x18c4ce8be50c7e)) (q (w 0x20a43f4812f149e 0x3444412876f0f56 0xd2c00a80010ab2 0x10a007c00f0006) (w 0x28c1258835062a 0x99400c82c4802b 0x99c1988c8903ae 0xd7200cc24b03ca)))) (q (q (q (w 0x8b44ca8ab905ae 0x1619280050672 0x4002893b076d 0x192c41487e9002a) (w 0x8b410282bc800b 0x25a43af4015864a 0x2f8c00a803d0026 0x82002c0050002)) (q (w 0xc00780050032 0x4e000801c800b 0x92c4e681d71061 0x1eac2ac812f0026) (w 0xc0f28001105e 0x1600780050056 0xc02009c0810f4d 0x43c15d40158012))) (q (q (w 0x4401a80ff133a 0x33ac3af859c8033 0x2f8c1bd80130032 0x3c001803f02c6) (w 0x40028011006a 0x17ac3268380800b 0x1fa40f2820100a2 0x8f2007c8350bbe)) (q (w 0x1fa441a82a11276 0x6641480050006 0x6e098852102b9 0x17c45428a471285) (w 0x24f42ef82f70372 0x6c418800d05e2 0x193c00c8835175e 0x20943b787e91052))))) (q (q (q (q (w 0xdc4000864b105e 0x18d400282010006 0x6e66887fe8033 0x32143cc887f05c9) (w 0x341ce80910036 0x1400180190002 0x82c2dd807c8033 0xc1c0478ab30a4a)) (q (w 0xdc4325800107fe 0x6e00181e50402 0x1400c864b001e 0x28dc521400f8006) (w 0x761ce80910a9a 0x64000800f0036 0x92c201400f800a 0x80400c81e5001e))) (q (q (w 0x3e001800506e2 0x156451983a10019 0x8a00cc001105e 0x193c1cf800111fa) (w 0x3c00280030032 0xe8452288348033 0x44178559001a 0xb0414183068037)) (q (w 0x41449b824b041a 0xe7c1b880010046 0x7c00e8186803f 0x3c00c801b0002) (w 0xa8a007c0050006 0x2c012802f0602 0x2e002800f0002 0x2c00380250199)))) (q (q (q (w 0x7ba003c00f0002 0x116c36886e904e2 0x302c05381a70d1a 0x2e1f38b0b18ba) (w 0x6600080090059 0x64241800b1051 0x1fa400481631ac6 0x4fc1a588251046)) (q (w 0xb92004c0010022 0x2cbc1b580c70fde 0x541518163005e 0x400780110012) (w 0x160038003000a 0xb1c308843f04e5 0x77c0e787710596 0x20a41f683691482))) (q (q (w 0x15641cc81631ac6 0xd2c3b788230fd2 0x1452980010022 0x40078011000e) (w 0x3b45f240058006 0x2e142a3889b0762 0x177c4dd82f70372 0x2ebc104830b11de)) (q (w 0xcc01f80630166 0x124c42987770c9e 0x400b8b5b0022 0x18d400280030696) (w 0x1e00180051b2a 0x290420d848b0165 0x15340148c99044e 0x2d6c00080110602)))))) (q (q (q (q (w 0xaa2004c003000a 0x9cc2f58253040e 0x824031830b127a 0x2cc01f864b0f5e) (w 0x3e00180010026 0x326417d87b10015 0x2cc01f800f0052 0x2d6c00880130012)) (q (w 0x14001834b0002 0xc0028d95000e 0x32cc4db8bf6800f 0x2bc423b80390ab2) (w 0x2d6c00885590166 0xc00280070002 0x2e00080d28013 0xd2c01383a117f5))) (q (q (w 0x21a005c00b06de 0x79446e8d2704be 0x163c18e864b0016 0xbbc578809a8017) (w 0x400580110ab2 0xc00280070012 0x15341118464800b 0x1f0c000876d1172)) (q (w 0xa003c005106e 0x53a004c007001a 0x23e4507832503fe 0x1c004876110ca) (w 0x441b80031172 0x1401b8007800a 0x445c88371a22 0x294c0104009800a)))) (q (q (w 0x441b88b90012 0x232a003c007000a 0x1c43288f90b3a 0x445c88830f3a) (w 0xb9400288371002 0x445c88830f3a 0xa003c005106e 0x1f0a004c00716b6)) (q (w 0x2443280291b26 0xc7400080051172 0x3000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h62 h64 h74 h84 h93 h94 h100 h110 h116 h120 h122 h124 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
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
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3996 u84 84) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,Z796,(R Z1654 u94 94),(R Z2856 u120 120)⟩,⟨⟨Z291,(R Z4096 u120 120),Z291,Z291⟩,Z1053,(R u101 Z1935 101),(R Z3263 u125 125)⟩,⟨Z457,Z1205,(R (R Z2194 u44 44) u171 171),Z3608⟩,⟨Z658,(R u93 Z1490 93),Z2421,Z3914⟩⟩,⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R Z833 u145 145),Z1727,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1102 u150 150),Z2023,Z3351⟩,⟨Z514,(R u121 Z1270 121),Z2256,Z3666⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R u62 Z1520 62),Z2480,Z3937⟩⟩,⟨⟨⟨Z88,(R Z4038 u100 100),Z88,Z88⟩,(R Z889 u50 50),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z3024 u51 51)⟩,⟨⟨(R u71 Z361 71),(R Z4144 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1137 7),(R u57 Z2076 57),Z3417⟩,⟨Z547,(R (R Z1336 u94 94) u122 122),Z2330,Z3767⟩,⟨(R u71 Z745 71),(R u93 Z1583 93),(R u115 (R Z2646 u113 113) 115),(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,(R u115 Z961 115),(R u101 Z1891 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z427 65),Z1182,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3495⟩,⟨(R Z598 u74 74),Z1388,Z2383,Z3896⟩,⟨Z773,Z1609,(R u62 Z2773 62),(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4002,(R u1 Z17 1),(R u1 Z17 1)⟩,Z800,(R Z1658 u94 94),Z2875⟩,⟨⟨(R u7 Z305 7),Z4102,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u93 Z1060 93),(R Z1957 u110 110),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨Z461,(R (R Z1230 u84 84) u120 120),Z2203,Z3613⟩,⟨Z667,(R (R (R u93 Z1497 93) u94 94) u125 125),Z2433,Z3919⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4022 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z849 65),Z1756,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4125 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1108,Z2029,Z3372⟩,⟨Z522,(R u121 Z1277 121),(R (R Z2274 u100 100) u124 124),Z3690⟩,⟨(R u7 Z714 7),Z1559,Z2486,Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z907,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1148 7),(R u121 Z2096 121),Z3427⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1340 u74 74) u94 94) u122 122),(R u62 Z2339 62),Z3813⟩,⟨Z754,Z1588,(R u37 Z2710 37),Z3961⟩⟩,⟨⟨⟨Z164,(R Z4079 u100 100),Z164,Z164⟩,Z976,(R u101 Z1898 101),Z3226⟩,⟨Z441,Z1189,Z2145,Z3505⟩,⟨Z626,Z1392,Z2392,(R Z3900 u84 84)⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2803 u120 120) u126 126),(R Z3981 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z315 7),(R Z4106 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z3320⟩,⟨Z494,Z1235,Z2217,Z3641⟩,⟨(R Z674 u142 142),Z1512,Z2444,Z3923⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4026,(R Z61 u130 130),(R Z61 u130 130)⟩,Z865,Z1765,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4131,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1121,Z2034,Z3384⟩,⟨Z529,Z1293,(R u37 Z2281 37),Z3743⟩,⟨(R u7 Z723 7),Z1571,(R u116 (R u114 Z2579 114) 116),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z911 u84 84),(R u37 Z1879 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z370 71),(R u71 Z1163 71),(R u121 Z2109 121),Z3469⟩,⟨Z579,Z1358,(R u62 Z2343 62),Z3823⟩,⟨Z762,(R u93 Z1592 93),(R u101 Z2736 101),Z3966⟩⟩,⟨⟨⟨Z247,Z4084,Z247,Z247⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z1905,(R (R Z3233 u64 64) u191 191)⟩,⟨Z447,Z1195,(R (R (R Z2168 u74 74) u110 110) u122 122),Z3545⟩,⟨Z632,Z1426,Z2404,Z3904⟩,⟨Z781,Z1638,Z2815,(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4010,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z320 71),(R Z4113 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1094,(R u101 (R u71 Z1999 71) 101),Z3324⟩,⟨Z500,(R u57 Z1250 57),Z2221,Z3651⟩,⟨(R (R Z699 u74 74) u94 94),(R u62 Z1516 62),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4033,(R u65 Z67 65),(R u65 Z67 65)⟩,Z876,Z1819,(R u57 Z3003 57)⟩,⟨⟨(R u7 Z342 7),(R Z4137 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1127 u94 94),Z2064,Z3390⟩,⟨Z541,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3753⟩,⟨(R u71 Z736 71),(R Z1579 u29 29),(R u116 (R u115 Z2626 115) 116),Z3950⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,(R Z940 u51 51),(R u37 Z1885 37),(R u62 Z3167 62)⟩,⟨(R u1 Z396 1),(R u71 Z1171 71),Z2124,Z3475⟩,⟨(R Z593 u74 74),(R (R Z1365 u28 28) u155 155),(R u62 Z2348 62),Z3854⟩,⟨Z769,Z1598,(R u62 Z2755 62),Z3970⟩⟩,⟨⟨⟨Z285,Z4088,Z285,Z285⟩,(R (R Z1047 u5 5) u29 29),(R u37 Z1910 37),Z3245⟩,⟨Z453,Z1199,Z2183,Z3601⟩,⟨(R u93 Z644 93),(R (R Z1445 u84 84) u124 124),Z2414,Z3910⟩,⟨Z788,Z1650,(R u115 Z2843 115),(R Z3990 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3998 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,Z797,(R Z1655 u94 94),Z2862⟩,⟨⟨Z293,(R Z4097 u124 124),Z293,Z293⟩,(R u93 Z1054 93),(R u101 Z1937 101),Z3300⟩,⟨Z458,Z1206,(R (R Z2195 u44 44) u171 171),Z3609⟩,⟨Z663,(R (R u93 Z1494 93) u94 94),Z2427,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),(R Z1735 u50 50),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1103,Z2025,Z3352⟩,⟨Z515,(R u121 Z1271 121),Z2262,Z3668⟩,⟨Z705,(R Z1521 u29 29),(R Z2483 u110 110),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z895,(R (R Z1841 u52 52) u164 164),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1139 7),(R u57 Z2080 57),Z3420⟩,⟨Z548,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u62 Z2332 62),Z3769⟩,⟨(R u71 Z746 71),Z1584,Z2700,(R Z3957 u124 124)⟩⟩,⟨⟨⟨Z161,(R Z4075 u120 120),Z161,Z161⟩,(R Z964 u84 84),(R u101 Z1892 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z430 65),Z1183,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3498⟩,⟨Z599,Z1389,Z2385,Z3897⟩,⟨Z774,Z1614,(R Z2776 u50 50),(R Z3977 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4003,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z801,Z1659,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z306 7),(R Z4103 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1064 93),Z1958,Z3317⟩,⟨Z462,(R (R Z1231 u84 84) u120 120),Z2207,Z3632⟩,⟨Z668,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2434,Z3920⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z854 65),(R u114 Z1757 114),(R u121 Z2937 121)⟩,⟨⟨Z334,(R Z4126 u124 124),Z334,Z334⟩,Z1109,Z2030,Z3375⟩,⟨Z523,(R u121 (R u93 Z1279 93) 121),(R (R Z2275 u100 100) u124 124),Z3691⟩,⟨(R u7 Z716 7),Z1560,(R Z2487 u110 110),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u114 Z908 114),(R u37 Z1873 37),(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4162 u120 120) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1149 7),(R u121 Z2100 121),Z3445⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1341,Z2340,Z3816⟩,⟨Z758,Z1589,(R u37 Z2712 37),Z3962⟩⟩,⟨⟨⟨Z178,(R Z4080 u100 100),Z178,Z178⟩,Z982,(R u101 Z1899 101),Z3230⟩,⟨Z443,Z1191,(R (R Z2164 u110 110) u122 122),Z3521⟩,⟨(R u93 Z628 93),Z1393,Z2394,Z3901⟩,⟨Z778,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2806,(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),(R Z4107 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1087,(R u37 (R u7 Z1974 7) 37),Z3321⟩,⟨Z496,(R u57 Z1239 57),Z2218,Z3644⟩,⟨(R Z675 u142 142),(R u62 Z1513 62),Z2450,Z3924⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4027,(R u65 Z62 65),(R u65 Z62 65)⟩,Z866,(R Z1788 u51 51),Z2999⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1123 u94 94),Z2035,Z3385⟩,⟨Z535,Z1294,(R u37 Z2287 37),Z3746⟩,⟨(R u7 Z725 7),Z1572,(R u116 (R u114 Z2583 114) 116),Z3947⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,Z917,(R u37 Z1880 37),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z386,(R u71 Z1165 71),Z2112,Z3470⟩,⟨Z582,(R (R Z1362 u28 28) u155 155),Z2344,Z3824⟩,⟨Z764,(R u93 Z1594 93),(R u101 Z2742 101),Z3967⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4085,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z450,Z1196,(R (R (R Z2169 u74 74) u110 110) u122 122),Z3550⟩,⟨(R u93 Z635 93),Z1432,Z2406,Z3905⟩,⟨Z782,Z1639,Z2821,(R (R Z3987 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4013 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z819 1),Z1712,(R u57 Z2922 57)⟩,⟨⟨(R u71 Z321 71),Z4114,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1097 u150 150),(R u101 (R u71 Z2000 71) 101),Z3325⟩,⟨Z503,(R u57 Z1251 57),Z2222,Z3661⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1517,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,Z1822,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z343 7),Z4139,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1128 u94 94),(R u57 Z2067 57),Z3412⟩,⟨Z544,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3754⟩,⟨(R u71 Z739 71),(R u93 Z1580 93),(R u116 (R u115 Z2627 115) 116),Z3951⟩⟩,⟨⟨⟨Z157,Z4069,Z157,Z157⟩,(R Z943 u51 51),(R u37 (R Z1888 u5 5) 37),(R u62 Z3168 62)⟩,⟨(R u1 Z401 1),(R u71 Z1172 71),Z2126,Z3488⟩,⟨(R Z594 u74 74),(R (R Z1366 u28 28) u155 155),(R u62 Z2349 62),Z3866⟩,⟨Z770,Z1604,(R u62 Z2762 62),Z3971⟩⟩,⟨⟨⟨Z287,Z4089,Z287,Z287⟩,(R (R Z1049 u5 5) u29 29),(R u37 Z1911 37),(R Z3258 u125 125)⟩,⟨Z454,Z1200,Z2188,Z3602⟩,⟨(R Z647 u69 69),(R (R Z1446 u84 84) u124 124),Z2415,Z3911⟩,⟨Z790,Z1651,(R u115 Z2845 115),(R Z3991 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3999,(R u1 Z7 1),(R u1 Z7 1)⟩,Z798,(R Z1656 u94 94),Z2863⟩,⟨⟨(R Z295 u69 69),(R Z4098 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1056,(R u101 Z1938 101),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z459,Z1210,Z2198,Z3610⟩,⟨Z664,(R (R (R u93 Z1495 93) u94 94) u125 125),Z2430,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),(R Z1737 u50 50),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1105,Z2026,Z3353⟩,⟨Z519,(R u121 (R u93 Z1274 93) 121),(R (R Z2270 u100 100) u124 124),Z3670⟩,⟨(R u7 Z710 7),Z1553,(R Z2484 u110 110),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u114 Z897 114),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z3037 121)⟩,⟨⟨(R u71 Z363 71),(R Z4149 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1143 7),Z2086,Z3424⟩,⟨Z551,(R (R Z1338 u74 74) u122 122),Z2333,Z3773⟩,⟨(R u71 Z748 71),Z1585,(R u37 Z2703 37),Z3959⟩⟩,⟨⟨⟨Z162,(R Z4076 u124 124),Z162,Z162⟩,Z971,(R u101 Z1895 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z431 65),Z1184,(R (R Z2142 u58 58) u170 170),Z3500⟩,⟨(R (R Z623 u5 5) u29 29),Z1390,Z2388,Z3898⟩,⟨Z775,Z1620,(R u114 Z2786 114),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4004,(R u65 Z19 65),(R u65 Z19 65)⟩,Z803,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z311 7),(R Z4104 u100 100),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u93 Z1067 93),(R u37 (R u7 Z1962 7) 37),Z3318⟩,⟨Z465,(R (R Z1233 u84 84) u120 120),Z2209,Z3633⟩,⟨Z669,(R (R u93 Z1499 93) u125 125),Z2435,Z3921⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z859 u113 113),(R u114 Z1758 114),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z335 7),(R Z4127 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1112,Z2031,Z3380⟩,⟨Z525,(R u121 (R u93 Z1280 93) 121),Z2276,Z3696⟩,⟨(R u7 Z720 7),Z1562,(R u57 Z2506 57),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4046 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u114 Z909 114),(R u37 Z1875 37),(R u121 Z3041 121)⟩,⟨⟨(R u71 Z368 71),(R Z4164 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1158 71),(R u121 Z2102 121),Z3446⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1353,(R u62 Z2341 62),Z3820⟩,⟨Z759,(R u93 Z1590 93),(R u37 Z2716 37),Z3963⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4082,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1901 101),Z3231⟩,⟨Z444,Z1193,(R (R (R Z2166 u74 74) u110 110) u122 122),Z3524⟩,⟨Z629,Z1421,Z2398,Z3902⟩,⟨Z779,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2808,(R Z3984 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,(R u101 (R u65 Z1692 65) 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4110 u100 100) u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1089,(R u101 (R u71 Z1988 71) 101),Z3322⟩,⟨Z497,(R u57 Z1244 57),Z2219,Z3645⟩,⟨(R Z676 u142 142),Z1514,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4030 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,Z869,(R Z1791 u51 51),(R u57 Z3000 57)⟩,⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1124 u94 94),Z2052,Z3386⟩,⟨Z538,Z1305,(R u37 Z2290 37),Z3750⟩,⟨(R Z728 u143 143),(R Z1574 u29 29),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z153,Z4066,Z153,Z153⟩,Z919,(R u37 Z1882 37),(R u57 Z3116 57)⟩,⟨Z387,(R u71 Z1167 71),Z2117,Z3471⟩,⟨Z591,(R (R Z1363 u28 28) u155 155),(R u62 Z2345 62),Z3825⟩,⟨Z765,(R u93 Z1595 93),(R (R Z2748 u113 113) u125 125),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4086,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z451,Z1197,Z2170,Z3598⟩,⟨(R u93 Z637 93),(R (R Z1442 u84 84) u124 124),Z2408,Z3906⟩,⟨Z785,Z1641,(R Z2829 u51 51),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4014 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z821 1),Z1723,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z322 71),Z4115,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1098 u150 150),Z2011,Z3327⟩,⟨Z509,(R u121 Z1265 121),Z2250,Z3663⟩,⟨(R (R Z702 u94 94) u110 110),(R u62 Z1518 62),Z2468,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,Z1825,(R u57 Z3012 57)⟩,⟨⟨(R u7 Z344 7),Z4140,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1129,(R u57 Z2070 57),Z3413⟩,⟨Z545,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3756⟩,⟨(R u71 Z740 71),(R u93 Z1581 93),(R u116 (R u115 Z2630 115) 116),Z3952⟩⟩,⟨⟨⟨Z158,Z4070,Z158,Z158⟩,Z954,(R u101 Z1889 101),(R u62 Z3178 62)⟩,⟨(R Z410 u137 137),(R u71 Z1175 71),Z2135,Z3489⟩,⟨(R Z595 u74 74),Z1373,Z2351,Z3868⟩,⟨Z771,Z1606,(R u62 Z2767 62),Z3972⟩⟩,⟨⟨⟨Z288,Z4090,Z288,Z288⟩,Z1050,(R u37 Z1913 37),(R Z3259 u125 125)⟩,⟨Z455,Z1201,(R (R Z2191 u44 44) u171 171),Z3603⟩,⟨Z652,(R u93 Z1485 93),Z2418,Z3912⟩,⟨Z794,Z1652,Z2847,(R Z3992 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R u1 Z15 1),(R u1 Z15 1)⟩,Z799,Z1657,Z2869⟩,⟨⟨(R Z296 u69 69),Z4101,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1058 93),(R u101 Z1941 101),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z460,Z1222,Z2201,Z3612⟩,⟨Z665,(R (R (R u93 Z1496 93) u94 94) u125 125),Z2432,Z3918⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z845 65),(R u114 Z1755 114),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z332 71),(R Z4124 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1106,Z2028,Z3359⟩,⟨Z520,(R u121 Z1276 121),(R (R Z2273 u100 100) u124 124),Z3689⟩,⟨(R u7 Z713 7),Z1558,(R Z2485 u110 110),(R Z3940 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u114 Z899 114),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z3038 121)⟩,⟨⟨(R u71 Z365 71),(R Z4150 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1146 7),(R u121 Z2093 121),Z3425⟩,⟨Z557,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u62 Z2335 62),Z3774⟩,⟨(R u71 Z749 71),Z1586,(R u37 Z2706 37),(R Z3960 u84 84)⟩⟩,⟨⟨⟨Z163,Z4078,Z163,Z163⟩,Z973,(R u101 Z1896 101),Z3211⟩,⟨(R Z436 u74 74),Z1187,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3501⟩,⟨(R (R Z625 u5 5) u29 29),Z1391,Z2389,(R Z3899 u84 84)⟩,⟨Z776,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2798 114),(R Z3980 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4005 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z804,(R u37 (R u1 Z1672 1) 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z312 7),(R Z4105 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),Z3319⟩,⟨Z493,(R (R Z1234 u84 84) u120 120),Z2214,Z3635⟩,⟨Z671,Z1511,Z2439,Z3922⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4025,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,(R Z1760 u100 100),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z336 7),Z4130,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1114,Z2033,Z3382⟩,⟨Z526,Z1288,(R u37 Z2278 37),Z3706⟩,⟨(R u7 Z722 7),Z1563,(R (R Z2511 u50 50) u51 51),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4047 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u114 Z910 114),(R u37 Z1876 37),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4166 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1161 71),(R u121 Z2106 121),Z3449⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1355,Z2342,Z3821⟩,⟨Z761,(R u93 Z1591 93),(R u101 Z2729 101),Z3965⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4083,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R Z1904 u69 69) 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z446,Z1194,(R (R Z2167 u74 74) u122 122),Z3525⟩,⟨(R u93 Z631 93),Z1423,Z2401,Z3903⟩,⟨Z780,Z1637,Z2810,(R Z3985 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,(R u101 (R u65 Z1698 65) 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4111 u100 100) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1091,(R u101 (R u71 Z1997 71) 101),Z3323⟩,⟨Z499,(R u57 Z1245 57),Z2220,Z3649⟩,⟨Z680,(R u62 Z1515 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4031 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R Z1813 u100 100),(R u57 Z3002 57)⟩,⟨⟨(R u7 Z341 7),(R Z4136 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1126 u94 94),(R (R Z2060 u100 100) u120 120),Z3388⟩,⟨Z540,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2294 37),Z3752⟩,⟨(R u71 Z733 71),(R Z1577 u29 29),(R u116 (R u115 Z2625 115) 116),Z3949⟩⟩,⟨⟨⟨Z155,(R Z4067 u100 100),Z155,Z155⟩,Z922,(R u37 Z1883 37),(R u57 Z3117 57)⟩,⟨(R u1 Z389 1),(R u71 Z1169 71),Z2122,Z3472⟩,⟨Z592,(R (R Z1364 u28 28) u155 155),(R u62 Z2346 62),Z3852⟩,⟨Z768,Z1597,Z2753,Z3969⟩⟩,⟨⟨⟨Z284,Z4087,Z284,Z284⟩,Z1023,(R u37 Z1908 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z452,Z1198,Z2181,Z3599⟩,⟨(R u93 Z641 93),(R (R Z1444 u84 84) u124 124),Z2411,Z3909⟩,⟨Z787,Z1649,(R Z2832 u51 51),(R Z3989 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z827 1),Z1725,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1100 u150 150),Z2022,Z3328⟩,⟨Z512,(R u121 (R u93 Z1268 93) 121),Z2253,Z3665⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R u62 Z1519 62),Z2479,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4037,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z887 u50 50),Z1831,(R u57 Z3015 57)⟩,⟨⟨(R Z360 u136 136),(R Z4143 u120 120),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1135 7),(R u57 Z2074 57),Z3415⟩,⟨Z546,Z1316,(R (R Z2325 u110 110) u125 125),Z3757⟩,⟨(R u71 Z742 71),(R u93 Z1582 93),(R u115 Z2639 115),Z3953⟩⟩,⟨⟨⟨Z159,Z4071,Z159,Z159⟩,(R u115 Z958 115),(R u101 Z1890 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u65 Z424 65),Z1177,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3491⟩,⟨(R Z596 u74 74),Z1381,Z2382,Z3895⟩,⟨Z772,Z1608,(R u62 Z2768 62),Z3973⟩⟩,⟨⟨⟨Z290,(R Z4095 u120 120),Z290,Z290⟩,(R u93 Z1051 93),(R u101 Z1932 101),(R Z3260 u125 125)⟩,⟨Z456,Z1202,(R (R Z2193 u44 44) u171 171),Z3604⟩,⟨Z655,(R u93 Z1487 93),Z2420,Z3913⟩,⟨Z795,(R Z1653 u94 94),(R u115 Z2850 115),(R (R Z3995 u84 84) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
