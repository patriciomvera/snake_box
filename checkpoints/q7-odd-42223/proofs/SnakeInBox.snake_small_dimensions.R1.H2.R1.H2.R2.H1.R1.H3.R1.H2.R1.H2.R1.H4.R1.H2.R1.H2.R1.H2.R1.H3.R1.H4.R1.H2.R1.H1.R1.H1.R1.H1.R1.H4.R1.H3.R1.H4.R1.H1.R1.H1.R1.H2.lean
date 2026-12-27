import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 125906229436549) (lf 1695823) (lf 69826371108926)) (node (lf 918820095555379332) (lf 8707655931444491223180) (lf 6510256205) (lf 3178833)) (node (lf 118207768879251) (lf 101167352037526) (lf 8707908163813707907236) (lf 105563585773596)) (node (lf 1318945) (lf 55530236715013) (lf 17114718439) (lf 139650191573046))) (node (node (lf 4630683653) (lf 127005875314855) (lf 123709085556881) (lf 3195139)) (node (lf 927837191354318982) (lf 16040452263) (lf 105785658228184424664121374) (lf 10470088732)) (node (lf 17593863929864) (lf 864792845495992472) (lf 9076870068535266394310) (lf 13087604776)) (node (lf 106113677910169) (lf 98530627489893313900199942) (lf 1153052362061512880) (lf 688195))) (node (node (lf 1368199) (lf 92919941079177) (lf 5704818709) (lf 3211543)) (node (lf 1204243) (lf 106114751766673) (lf 6510223393) (lf 1695879)) (node (lf 10537361555) (lf 69823350956079) (lf 7047028777) (lf 1409103)) (node (lf 3422871587) (lf 128107668906183) (lf 2056403) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 15772000427) (lf 9076798001593970114710) (lf 3244349)) (node (lf 46730922074117) (lf 134702591025317) (lf 6913024035) (lf 105563317338136)) (node (lf 2214846487) (lf 140750441873568) (lf 9224444023324234498218) (lf 117659824472116)) (node (lf 10773348927598900822020) (lf 1925327) (lf 17114783975) (lf 15301640276)))) (node (node (node (lf 1597573) (lf 30239321546787) (lf 909391) (lf 1153061709118619886)) (node (lf 647199) (lf 1433647) (lf 794653) (lf 3211615)) (node (lf 118208171532435) (lf 135252212498582) (lf 1892455) (lf 10469629980)) (node (lf 18143888220177) (lf 97926681079912863791333380) (lf 140203773452463) (lf 12885549120))) (node (node (lf 13221568645) (lf 8486285992611741450374) (lf 15101206673) (lf 3285391)) (node (lf 5435957257) (lf 35737416572945) (lf 140202833862871) (lf 12080021511)) (node (lf 119309428007063) (lf 16845725851) (lf 9076870068535266164902) (lf 11274977320)) (node (lf 106113677893785) (lf 7896134315035445444742) (lf 811091) (lf 15033172035))) (node (node (lf 40133852209157) (lf 101716705222821) (lf 52232641372183) (lf 3178785)) (node (lf 5570224147) (lf 12953460905) (lf 141302345441441) (lf 14362402902)) (node (lf 14698111123) (lf 11732696719620923834398) (lf 15638257865) (lf 15033794656)) (node (lf 15235063971) (lf 8560226109437932765320) (lf 16443539636) (lf 14362001487))) (node (node (lf 6198790635083801870468) (lf 1053937981860438178) (lf 123709622395033) (lf 3350935)) (node (lf 1237015) (lf 134152768102564) (lf 15369789603) (lf 10201194520)) (node (lf 6375596059) (lf 1597507) (lf 15906676941) (lf 139650057355316)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 16577781943) (lf 125358687682646)))) (node (node (node (lf 1597587) (lf 56628540153895) (lf 1958095) (lf 1148555360443678942)) (node (lf 1302673) (lf 4228243495) (lf 53332690034775) (lf 3228003)) (node (lf 7895918115861830975622) (lf 106115288719529) (lf 4353927054535982596166) (lf 123155772080156)) (node (lf 53330676293657) (lf 125907571875973) (lf 17248919785) (lf 123158187999296))) (node (node (lf 882795696314450053) (lf 22542605918217) (lf 6107619411) (lf 3178761)) (node (lf 9731940489) (lf 106114751783085) (lf 140202699612319) (lf 12885426183)) (node (lf 828750302635278472) (lf 16778608794) (lf 57731273498697) (lf 126455112319016)) (node (lf 123708011454621) (lf 40136939708425) (lf 2023669) (lf 15435874371))) (node (node (lf 40134926016521) (lf 6789194545579406164104) (lf 531476438915268630) (lf 3211559)) (node (lf 115459056910483) (lf 3691421747) (lf 1153045214564843680) (lf 15301927012)) (node (lf 237589) (lf 35738356162593) (lf 15638241449) (lf 100067638165556)) (node (lf 29139809902627) (lf 647245) (lf 974935) (lf 15301640271))) (node (node (lf 95117487743109) (lf 95119232770189) (lf 778331) (lf 3227975)) (node (lf 47830836387863) (lf 30239992635415) (lf 55531981545509) (lf 123155503644696)) (node (lf 3468267126628559306774) (lf 811075) (lf 1067481769849749676) (lf 109963377180726)) (node (lf 95119098552453) (lf 630853) (lf 2089211) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 100616656707747) (lf 12396576851988690042896) (lf 17248821441)) (node (lf 1433735) (lf 11879702695) (lf 69825498701855) (lf 3187075)) (node (lf 18143619768329) (lf 106115288703129) (lf 4353927053985891008550) (lf 11544100904)) (node (lf 87046201075363972919820304) (lf 1026930679425286276) (lf 1153052362330144976) (lf 13423370312))) (node (node (lf 319495) (lf 468396903785332744) (lf 14430134419) (lf 3244303)) (node (lf 11879456905) (lf 12953460911) (lf 1843297) (lf 1597575)) (node (lf 7969822190145161576584) (lf 173727132581916) (lf 57731273269289) (lf 12886310976)) (node (lf 123708011454609) (lf 468414498119122952) (lf 2056439) (lf 13893173320))) (node (node (lf 92918464454789) (lf 8560118009301034123400) (lf 8191327264458147414166) (lf 3211569)) (node (lf 15944596496389) (lf 1482805) (lf 6913040483) (lf 92369177608216)) (node (lf 10738704538) (lf 141300197695665) (lf 1925227) (lf 109963242962996)) (node (lf 55528894308389) (lf 1695949) (lf 8523800631) (lf 17046683727))) (node (node (lf 95118293049477) (lf 130304007577741) (lf 1126021967331868826) (lf 3195211)) (node (lf 84022336846697872777953286) (lf 531458844581576726) (lf 55531914428452) (lf 92369446043676)) (node (lf 10671579287) (lf 1859779) (lf 69826438291503) (lf 117659958689846)) (node (lf 125905424130181) (lf 15906480325) (lf 69826438225983) (lf 139653412798566))))) (node (node (node (node (lf 1106053) (lf 8412490009117514285188) (lf 663631) (lf 141304358887647)) (node (lf 385041) (lf 1062946280693907596) (lf 794709) (lf 3277139)) (node (lf 100615985504407) (lf 135252279746726) (lf 9003056068993060733092) (lf 10469531676)) (node (lf 35736342749209) (lf 55531042086981) (lf 16040911023) (lf 12885450816))) (node (node (lf 4630814725) (lf 127005875298467) (lf 14027432081) (lf 3227907)) (node (lf 1187857) (lf 1071953480082866342) (lf 105785658223678075989245982) (lf 11275395112)) (node (lf 88520954929289) (lf 833265998702641304) (lf 9076870068535266394278) (lf 109962437656616)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 1153051262549885104) (lf 1597524))) (node (node (lf 1630343) (lf 101716705222823) (lf 46734747664404) (lf 3227927)) (node (lf 1543675923) (lf 12953460909) (lf 53332622835744) (lf 688135)) (node (lf 14698127515) (lf 69823350956063) (lf 15638257893) (lf 1695916)) (node (lf 6644097059) (lf 128107668971721) (lf 1859795) (lf 139651399532616))) (node (node (lf 92919001391241) (lf 11745452195) (lf 123709622509769) (lf 3277117)) (node (lf 46732801155093) (lf 12349513892) (lf 106993846205060452603936802) (lf 10201096216)) (node (lf 4228128799) (lf 140750441808032) (lf 15906726117) (lf 123157382692916)) (node (lf 95119098552483) (lf 1794243) (lf 17114783959) (lf 15435874388)))) (node (node (node (lf 1204359) (lf 56627600613411) (lf 1712335) (lf 1153061709118619870)) (node (lf 647215) (lf 3288719399) (lf 696397) (lf 3244383)) (node (lf 118209782145171) (lf 106115288719541) (lf 61029942616135) (lf 13892812828)) (node (lf 53328528777241) (lf 97926681115943859833552900) (lf 16040960177) (lf 13893107776))) (node (node (lf 11074117765) (lf 8486322021408760414342) (lf 8265082710607389065360) (lf 3293443)) (node (lf 3288604689) (lf 1369121227842846736) (lf 123710025162911) (lf 12080701492)) (node (lf 101715631349897) (lf 1392794) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 123705863938201) (lf 8486430125394151096454) (lf 811059) (lf 15033983072))) (node (node (lf 40134925950981) (lf 97318121808009) (lf 531476438915366982) (lf 3277089)) (node (lf 3025491222364862709779) (lf 11879653521) (lf 1153045214564909264) (lf 15033171975)) (node (lf 981871590655615122) (lf 1581121) (lf 15638257833) (lf 15302230116)) (node (lf 11476983971) (lf 8560262138234951729288) (lf 2023543) (lf 14362992726))) (node (node (lf 7379382255801213173892) (lf 97318390292645) (lf 123159866687688) (lf 3178821)) (node (lf 30238247673875) (lf 16376045732) (lf 15772475619) (lf 13892780056)) (node (lf 4228112407) (lf 565315) (lf 15906676909) (lf 105565330604086)) (node (lf 125905692565667) (lf 1679437) (lf 16577650871) (lf 126458199326806)))) (node (node (node (lf 1597603) (lf 56628540203047) (lf 1712209) (lf 17249067233)) (node (lf 1433745) (lf 7449468967) (lf 69825498701915) (lf 3211631)) (node (lf 1253401) (lf 106115288719513) (lf 4353927054535982596134) (lf 125354795368476)) (node (lf 53330676293649) (lf 125907840311429) (lf 17248919729) (lf 125357211287616))) (node (node (lf 1105927) (lf 26940786663433) (lf 5839151123) (lf 3227913)) (node (lf 10805715085) (lf 11879702701) (lf 8265145767599913156766) (lf 12886007872)) (node (lf 972865490711134344) (lf 532533) (lf 57731273498665) (lf 139649252048936)) (node (lf 106113677861009) (lf 44535120453641) (lf 2056437) (lf 15436636262))) (node (node (lf 40134926082057) (lf 8560118009301034123428) (lf 118211661586583) (lf 3227943)) (node (lf 29138736029715) (lf 3691405347) (lf 9445746397715736690848) (lf 15436144742)) (node (lf 88521223397517) (lf 4362477601) (lf 128108474212521) (lf 105565196386356)) (node (lf 55528088969251) (lf 745551) (lf 974903) (lf 15302516836))) (node (node (lf 95118293082253) (lf 130303739125925) (lf 745555) (lf 3260743)) (node (lf 47832447000599) (lf 34638307581975) (lf 57181383442500) (lf 125354526933016)) (node (lf 10805829787) (lf 1614019) (lf 1957999) (lf 12214460470)) (node (lf 125905692598437) (lf 14027432133) (lf 2056427) (lf 139653010145376)))) (node (node (node (lf 2483101701) (lf 127004935774371) (lf 123709085556937) (lf 141304291655872)) (node (lf 1433759) (lf 16040468655) (lf 69825364451415) (lf 3219847)) (node (lf 17593863946260) (lf 101716973658265) (lf 128108608413863) (lf 98967321215016)) (node (lf 88521357631641) (lf 1026932878448541828) (lf 1153052362330144944) (lf 1695811))) (node (node (lf 581639) (lf 468400752277372936) (lf 14698569875) (lf 3260687)) (node (lf 11879587985) (lf 106114751766697) (lf 6510338129) (lf 13422878792)) (node (lf 972878685320454280) (lf 35738356211759) (lf 7047258185) (lf 1409091)) (node (lf 8265006124671624741008) (lf 468418346611163144) (lf 2023651) (lf 13422461000))) (node (node (lf 110510650499205) (lf 8560118009301034107016) (lf 9076798002144061571222) (lf 3309873)) (node (lf 29139004497941) (lf 3557187621) (lf 7181475939) (lf 11543969816)) (node (lf 87971467575436) (lf 141300197695649) (lf 7449960547) (lf 12080242740)) (node (lf 55528088969221) (lf 1679555) (lf 7986798679) (lf 17047347326))) (node (node (lf 112710479093893) (lf 130303739076749) (lf 6510305365) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 531454995955236886) (lf 57181383196708) (lf 11544002588)) (node (lf 14966579355) (lf 1613893) (lf 13503516619794991923246) (lf 123157516910646)) (node (lf 99517413499013) (lf 13758931085) (lf 69826908110942) (lf 99517413499013))))) (node (node (node (node (lf 1204357) (lf 8412526037914533249156) (lf 647239) (lf 140204310388959)) (node (lf 647185) (lf 1062944631225090188) (lf 6510256157) (lf 3342675)) (node (lf 118208171548823) (lf 135252279746710) (lf 9003074083391570215076) (lf 13087506460)) (node (lf 53328528793625) (lf 55531042021381) (lf 17114718383) (lf 13087801408))) (node (node (lf 9463472261) (lf 127005875364007) (lf 15101206729) (lf 3252619)) (node (lf 2214731785) (lf 1450033) (lf 123710025195735) (lf 1409031)) (node (lf 101715631349911) (lf 864792845495894168) (lf 8781695141208057757862) (lf 11274936360)) (node (lf 123708011454623) (lf 98531217821735768159698950) (lf 974947) (lf 14362001475))) (node (node (lf 1122313) (lf 97318121824393) (lf 1761367) (lf 3277079)) (node (lf 3422724115) (lf 11879686289) (lf 123710025179297) (lf 1106004)) (node (lf 10671579283) (lf 69823216672815) (lf 128108608659657) (lf 1409108)) (node (lf 11208532131) (lf 8560262142083443769540) (lf 1126035163149254866) (lf 688207))) (node (node (lf 110511187435657) (lf 15772016811) (lf 123709622509721) (lf 3326269)) (node (lf 46732801187861) (lf 134152768102564) (lf 15504023779) (lf 13087473688)) (node (lf 6375612447) (lf 1153027619828400288) (lf 15906726061) (lf 125356405981236)) (node (lf 99517145063587) (lf 1925315) (lf 17114783927) (lf 17046683732)))) (node (node (node (lf 1335431) (lf 30239724216359) (lf 1695943) (lf 1153061709118554334)) (node (lf 9961593105864873607174) (lf 4228259887) (lf 696349) (lf 3277151)) (node (lf 118209782210711) (lf 101717107974313) (lf 61029808365639) (lf 10469670940)) (node (lf 35736342700049) (lf 125907840344261) (lf 17248936169) (lf 12885590080))) (node (node (lf 13221601413) (lf 8486322024707295297670) (lf 5839167571) (lf 3326211)) (node (lf 5436088337) (lf 1369129474381430800) (lf 140202833862815) (lf 12214255623)) (node (lf 119307817394313) (lf 2048170) (lf 1908841) (lf 123156577386536)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 679987) (lf 15301640259))) (node (node (lf 22541666230281) (lf 128104984289445) (lf 531476438915366934) (lf 3178789)) (node (lf 10403111059) (lf 12953460881) (lf 1013431976446263456) (lf 15033491552)) (node (lf 1286173) (lf 4362592305) (lf 128108608430249) (lf 15436447846)) (node (lf 1017906985415508131) (lf 8560262142083443769480) (lf 1040503) (lf 15033172047))) (node (node (lf 7379454317793767399558) (lf 97318390292621) (lf 119311374549144) (lf 3227973)) (node (lf 47830433718291) (lf 1499191) (lf 15504007331) (lf 10201235480)) (node (lf 6375596055) (lf 581699) (lf 15906480301) (lf 12214362166)) (node (lf 125906229436579) (lf 5436448837) (lf 17114816747) (lf 139652339056726)))) (node (node (node (lf 873787397950718084) (lf 88859811084653856798556166) (lf 53331750395977) (lf 17249067201)) (node (lf 1695889) (lf 7449600047) (lf 69825498701911) (lf 3285391)) (node (lf 18143619768341) (lf 101717107875993) (lf 4353900032388126785574) (lf 126454307012636)) (node (lf 87045020344130017658339344) (lf 1026932878649893058) (lf 17248886961) (lf 126456722931776))) (node (node (lf 73735) (lf 26940786647049) (lf 102157552558725185994768402) (lf 3162383)) (node (lf 14026940557) (lf 106114751783081) (lf 9371954918371161129118) (lf 1597447)) (node (lf 972878685320454294) (lf 532509) (lf 7047274569) (lf 12081004596)) (node (lf 123705863905425) (lf 57729259986953) (lf 2007267) (lf 17047249022))) (node (node (lf 79791760533807327459983364) (lf 8560081976655523119240) (lf 122609976533143) (lf 3309863)) (node (lf 46730922074131) (lf 3691405331) (lf 1153045214162190496) (lf 17046757502)) (node (lf 87971467575436) (lf 35738289045536) (lf 15638012073) (lf 12080144436)) (node (lf 55528894275619) (lf 876623) (lf 8523800679) (lf 15435874383))) (node (node (lf 112710479126669) (lf 130303739125901) (lf 14967070875) (lf 3342663)) (node (lf 47832446984211) (lf 279253416822489110) (lf 57181383442468) (lf 126454038577176)) (node (lf 10805829783) (lf 1630403) (lf 69826438324327) (lf 13893025846)) (node (lf 99517145063557) (lf 15906513101) (lf 2056411) (lf 126459138850916)))) (node (node (node (lf 4630585349) (lf 100617059377319) (lf 14027432137) (lf 3162371)) (node (lf 1695903) (lf 11745452199) (lf 69825364418591) (lf 10201653272)) (node (lf 13745371906056) (lf 106115288604825) (lf 131407143526567) (lf 100066832859176)) (node (lf 106113677910173) (lf 1630279) (lf 1071986469257216176) (lf 1597519))) (node (node (lf 1122439) (lf 468400752277356552) (lf 5704933397) (lf 3293455)) (node (lf 14027202705) (lf 97318390276241) (lf 6510338081) (lf 1695751)) (node (lf 1269787) (lf 35738356211743) (lf 7047258153) (lf 1597612)) (node (lf 1335331) (lf 468418346611146760) (lf 2023635) (lf 123158724870216))) (node (node (lf 92919001325701) (lf 11745468587) (lf 9076770979996205891734) (lf 3277107)) (node (lf 46731190542357) (lf 3557072917) (lf 6778806307) (lf 98966247473176)) (node (lf 10537353356) (lf 106115221553312) (lf 15906726059) (lf 13893009460)) (node (lf 55528894275589) (lf 1925325) (lf 7986798647) (lf 14362001492))) (node (node (lf 112711552835717) (lf 792728653582860428) (lf 794715) (lf 3260747)) (node (lf 87421443301523) (lf 531458844581478422) (lf 9003074085041039229124) (lf 98966515908636)) (node (lf 14966579351) (lf 55531042054213) (lf 16040943847) (lf 125356540198966)) (node (lf 125906229502117) (lf 15906480269) (lf 69826908110910) (lf 125906229502117))))) (node (node (node (node (lf 1335429) (lf 1368103) (lf 778319) (lf 9445881521099734106334)) (node (lf 385055) (lf 1062946280693858444) (lf 794701) (lf 3162463)) (node (lf 118209782161559) (lf 1107986675685179542) (lf 9003074085041038983332) (lf 109961632350236)) (node (lf 53330676293663) (lf 97926090784102505085681668) (lf 140203773485287) (lf 109964048269376))) (node (node (lf 11074084997) (lf 6715398561535624495238) (lf 123709085524113) (lf 3260675)) (node (lf 3288473609) (lf 35737416622121) (lf 140202833862875) (lf 1409159)) (node (lf 119307817394327) (lf 864792845361676440) (lf 9076843046387410583718) (lf 13892911144)) (node (lf 88521223381137) (lf 127008023060679) (lf 974899) (lf 14362894422))) (node (node (lf 22541666164741) (lf 101716168335497) (lf 47834326425623) (lf 3326231)) (node (lf 3422740499) (lf 106114751733905) (lf 123710025113761) (lf 14362001415)) (node (lf 14698143899) (lf 69823216672799) (lf 128108608659625) (lf 14362706006)) (node (lf 11476967587) (lf 7969930299079227113608) (lf 16443547829) (lf 1695828))) (node (node (lf 110512261243017) (lf 15771984035) (lf 119311441666201) (lf 3277119)) (node (lf 46732801122309) (lf 16376070325) (lf 15772459235) (lf 109961363914776)) (node (lf 2080595991) (lf 1153027619828400288) (lf 130307900350637) (lf 126455917625396)) (node (lf 125905424130211) (lf 1925339) (lf 16577781975) (lf 123159664394326)))) (node (node (node (lf 1335443) (lf 56628003282983) (lf 1827023) (lf 1153061708850118878)) (node (lf 1187975) (lf 7449485359) (lf 1826911) (lf 3318163)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 61029808136231) (lf 117658213859356)) (node (lf 53328528744465) (lf 112713432342661) (lf 17248936145) (lf 117660629778496))) (node (node (lf 13221798021) (lf 1384489) (lf 5704933395) (lf 3350935)) (node (lf 5436219409) (lf 97318524526761) (lf 140202699612375) (lf 12214919222)) (node (lf 119309428072601) (lf 2048154) (lf 7047274597) (lf 125355600674856)) (node (lf 123705863938193) (lf 1646665) (lf 64877763379250) (lf 15302418532))) (node (node (lf 40133852274697) (lf 128105521160357) (lf 531472590289027094) (lf 3309861)) (node (lf 14161240211) (lf 7084346957107568115856) (lf 1153045214564909216) (lf 15301640199)) (node (lf 270365) (lf 4362592289) (lf 15638241481) (lf 17047060606)) (node (lf 1351717) (lf 8560262142083443753096) (lf 974951) (lf 15034081376))) (node (node (lf 86321394720901) (lf 130304007577771) (lf 123159866572952) (lf 3211591)) (node (lf 30238650343447) (lf 34638307680279) (lf 1876069) (lf 117657945423896)) (node (lf 6375858207) (lf 680003) (lf 130307497500845) (lf 13087719478)) (node (lf 99517413531813) (lf 663629) (lf 17114816731) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 88859811120685952352403462) (lf 53331750363153) (lf 141304358772929)) (node (lf 1302663) (lf 11879702699) (lf 53332690001951) (lf 3252619)) (node (lf 13745439023113) (lf 106115288703145) (lf 4353927054535982366758) (lf 139648446742556)) (node (lf 87046200935750735069642768) (lf 918844288368394372) (lf 15638077617) (lf 139650862661696))) (node (node (lf 188423) (lf 468400752277372964) (lf 14698602707) (lf 3211535)) (node (lf 10805715081) (lf 11879702697) (lf 9371950412022486253726) (lf 1105987)) (node (lf 972878684850667656) (lf 434205) (lf 7047274537) (lf 12215222326)) (node (lf 123708011454617) (lf 468418346611163204) (lf 2007251) (lf 13422420040))) (node (node (lf 84122371432581) (lf 8560118005452542083208) (lf 9076798002144061571270) (lf 3178801)) (node (lf 46732801122323) (lf 11289650596080848748562) (lf 1859683) (lf 85772107743256)) (node (lf 87971467575436) (lf 106115288670369) (lf 1049465172316979368) (lf 13087703092)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 8523800663) (lf 15436734566))) (node (node (lf 112711552868493) (lf 130304007577765) (lf 14698569883) (lf 3162443)) (node (lf 47832447049751) (lf 531458844581576742) (lf 468429893160960036) (lf 139648178307096)) (node (lf 14966595743) (lf 1728707) (lf 69826438324271) (lf 12214501430)) (node (lf 125906229469349) (lf 14027432077) (lf 2089087) (lf 139653278580836)))) (node (node (node (lf 2483200005) (lf 127005338443943) (lf 15101206733) (lf 3187075)) (node (lf 1695919) (lf 16040452267) (lf 105784551419033653416149022) (lf 10469212167)) (node (lf 17593863946248) (lf 864792845495992488) (lf 131407143297191) (lf 105564391079976)) (node (lf 123705863954589) (lf 56630687899719) (lf 1153052362329948336) (lf 1695939))) (node (node (lf 1237127) (lf 97318121824421) (lf 46734814781461) (lf 3326223)) (node (lf 7674638256168252833928) (lf 11879686313) (lf 53332689952801) (lf 1105999)) (node (lf 10671595675) (lf 69823350956087) (lf 57731139051561) (lf 13423181896)) (node (lf 2617548835) (lf 114912455614661) (lf 2056419) (lf 125357748158536))) (node (node (lf 110511187370117) (lf 11611234467) (lf 9076798002144061472918) (lf 3178813)) (node (lf 29138736029701) (lf 29140413874196) (lf 7181492323) (lf 100065759117336)) (node (lf 10738704524) (lf 140750441873584) (lf 16040943787) (lf 12080283700)) (node (lf 10773132748219717271556) (lf 1794255) (lf 7986667575) (lf 15033172052))) (node (node (lf 112711552966797) (lf 1062946280693907620) (lf 745557) (lf 3342667)) (node (lf 100615582834835) (lf 101717107859607) (lf 9003074085041039229092) (lf 100066027552796)) (node (lf 999887088878043286) (lf 46734143692805) (lf 16040943791) (lf 126456051843126)) (node (lf 125905692565637) (lf 1062963875027648652) (lf 69826907979838) (lf 125905692565637))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84428985ab05ed 0xf961f280148ff7 0x2823fec1b106c5 0x195a3ffc1af033e) (w 0x23415586350d32 0x4317862c9003 0x188c34b867a8c5b 0x188a401c00107ae)) (q (w 0x18da311c0010c4a 0x404686210d36 0x1400782028c4b 0x201e18b835e900b) (w 0x20260908045017d 0x1fea405c56b09fd 0x7f427f47fb8bba 0xdec221480d8ad6))) (q (q (w 0x204610882f6901f 0x204e0d281b90141 0x8b240ac2c306c5 0x18bc31f48178396) (w 0x18fe33a862f811a 0xbea40cc073050d 0x206e2ee85130b56 0x1f0240ec13f065d)) (q (w 0x6d4050481f8a6e 0xa1c05a85a29043 0x144a411c56b058a 0x123c2fd48258422) (w 0x5e4066810e904f 0x13942a385229053 0x18dc34d86789057 0x52a416c08d07ae)))) (q (q (q (w 0x7dc12b482f82f6 0x1c7a418c5530636 0x282419c3190636 0x13da41ac6c50f8e) (w 0xf3241bc4d90a5e 0x1e8c00a4839884a 0xafc16487388f47 0x20f61d385269077)) (q (w 0xe6a41fc42d0885 0x21061e683cb07e6 0x282421c1e505c9 0x10341e64845856a) (w 0x87412c48478816 0x8741804849856a 0x9fc1fe80809097 0xb4417b484d84fa))) (q (q (w 0xdcc1ba83ca909f 0x1822429c01510a3 0xb4416f48558bca 0x216641d825a90af) (w 0xcba42dc219060d 0x217e182885d8b72 0x21861d385e708b9 0xc12339c6950ce5)) (q (w 0xafc12d48638bca 0x7a4175486583de 0x21a627284fc90cf 0x96a435c1e704ad) (w 0x282436c2bf03e6 0x106c26a486f843a 0x21ce12e832c90e3 0x17fa43ac173065d))))) (q (q (q (q (w 0x6ac0994877892a 0x21ee12f833090f3 0x182a43ec13f0141 0x5fa43fc4a90bc6) (w 0x7dc1744881827e 0x221613a815a9107 0x13fa443c67907ad 0x16d4175488989d2)) (q (w 0xe9c230488b839a 0x21f612e887c911b 0x223e439881d0141 0x1e4243cc46910f1) (w 0x223a448c1a90356 0x17fa449c5b300e6 0x2c403548958b4e 0x94c12a8315004a))) (q (q (w 0x69c0cd80a0912f 0x2266138825d02be 0x12d244dc42d0899 0x13ca44ec17b08ea) (w 0x2941aa489f8ab6 0x11d430848a1814e 0x136427a48a3865e 0x187c33b83d6914b)) (q (w 0x2ec14d80a08c3f 0xb3415c80a08537 0x115622a83c6859b 0x13f233bc5bf0c11) (w 0x282453c56309ce 0x40c05042b7856e 0x22ae05d80a09153 0x1a5433348ad82ee)))) (q (q (q (w 0xc6417248af8c76 0xc741b248b18b8e 0x22d60d982c71167 0x22de10885390471) (w 0x22e62998211046d 0x22ee01b803905f5 0x149a408c5dd1021 0x13942f383a70a8a)) (q (w 0x20860d18820917b 0x47245fc3910a05 0x1fc14348c180a6 0xf5c314867c9187) (w 0x19f610c83028c53 0x110a128c12304a1 0x1fc0af48c581c6 0x23262a384fe918f))) (q (q (w 0x232e08383150609 0x482466c5cf0ff1 0x62e0c588cf80a6 0x110a468c1070609) (w 0x46a469c4f70b52 0x136427948d5897a 0x19ee33d83d691af 0xc1a3c0c5d30f01)) (q (w 0xe7429348d98216 0x3740c548db840e 0x23762a184fe8317 0xbaa46fc3fb0a09) (w 0x88418148e183fa 0x239626c851091c7 0x46a31bc6370119 0xac405048e781e6)))))) (q (q (q (q (q (w 0xe7c28a48e98582 0x3cc2ef82f891d7 0x23be103823a91db 0xc1a46bc37d11ad) (w 0x76442b48f1840e 0x3bc075862491e7 0x23de2d882e491eb 0x1da247cc0e30241)) (q (w 0x171c17548fb8666 0x23fe2e1852a91fb 0xeea480c3330f2d 0xb4417d4903882e) (w 0x241e1038308920b 0xb8a33fc67f07ad 0x10dc25a4909862e 0x212a485c45d08be))) (q (q (w 0x1604290490d8622 0x1a5c319490f8bc2 0x2446074844e8c67 0x19b2489c06704b1) (w 0x1874000466d8d2e 0x69c0af461d8d32 0x16cc4478893122b 0x24560398914922f)) (q (w 0x246621884910895 0x16d410f85830a45 0x5040ac491b8b62 0x73612f81cc923b) (w 0x243a48fc55f04d1 0x153c27e492189ca 0x2496216844e9247 0x141e28385b50a01)))) (q (q (q (w 0x249e208840b0b41 0x183630785b90c19 0x2112307c063017d 0x150435d4845858e) (w 0x207c39149298d46 0x150429a8730903f 0x103c306481f903e 0x1734466492b8822)) (q (w 0x24b610e8302919b 0xc14181810310dd 0x7cc272850090df 0x24be080845a8a03) (w 0xcb2498c5f307d1 0x24d613089338be6 0xd8a49bc5850c19 0x21e434e49398302))) (q (q (w 0x21e601f803d0d42 0x167a1cdc3730735 0xc8c1af493b8ada 0x24fe0398154927b) (w 0xb244a0c31d06b9 0x17442e987789287 0x251e1688810928b 0x5524a4c1d90e95)) (q (w 0x17343c0494b827e 0x253612e832a8f03 0x19de2c08677121d 0x18ea4a7c4490a29) (w 0x22bc046463b8d2a 0x9b40aa48af8692 0x117a4a8c13f0656 0x117a4a9c5e7074e))))) (q (q (q (q (w 0x21e222cc4590b7a 0x7cc283445f829a 0x1a6432449558ad6 0x2340ca86498c6a) (w 0x13942f3852a832b 0x17c42f1861092af 0x1926324808c92b3 0x256e30a85810b35)) (q (w 0xb324aec61506c5 0xd8a4afc5f1103a 0x258e16189618c32 0x259624e849b1059) (w 0xd8a4b3c1b112c5 0x1574196495f92be 0x15ac28349698be6 0xfc020830092d7))) (q (q (w 0x25be083845892db 0x1e4a4b8c3370e01 0x179418449738a7a 0xfc02086d512eb) (w 0x17ac086830492ef 0x25ee189836092f3 0x25f623484250999 0x15ec33c869b0d25)) (q (w 0x10ec06843d787ae 0x541f4813f01fa 0x97412f82610142 0xa1c13f88c300f2) (w 0xcaa07ec28700e6 0x15941f48143110a 0x21f413e457b8ada 0x50c498467982b6)))) (q (q (q (w 0x9d4349c32b065a 0x1fc07e867910fb 0x15fc2b040fd8cf2 0x541f481c90be6) (w 0x50403f80790142 0x57c44c813f0286 0x1e2c3c2857b02b2 0x1e1448a80fd0d66)) (q (w 0xcb207ec6b30f16 0x120c44841c984be 0xacc05040fd81fa 0x3f44a8857f858a) (w 0x1a4a33cc78b0d66 0x15fa349c07f04da 0x1acc07e86790336 0x17d419740fd8f16))) (q (q (w 0x541f481410cf3 0xa1c12f826100f2 0x21f2442c27f1186 0x120c3c8487d80fe) (w 0x97444cc7ff1123 0x221443e827d02be 0x1e2c3c28857039e 0x21f637080e30d66)) (q (w 0x24c60ad813f0afd 0x22624a8c6b30f16 0x2544359878b0566 0x1e2c3c2887d0d26) (w 0x109423184ca90fb 0x1dac07e887c9133 0x1cc0af487d92e2 0x15ee2bd888492a3))))))) (q (q (q (q (q (q (w 0x9c41f481430655 0x24d42bd815f00fe 0x221608583048af7 0x1e1419b857b0e01) (w 0x13d24bfc6b30f16 0x15b414149818b56 0xcac1f481531307 0x1ffc447825d0bea)) (q (w 0x24d42418791035e 0x25fc359878b0f0a 0x24c24bfc3370e02 0x1e2c359897f0d26) (w 0xc9c18146938f0a 0x223c15782990b72 0x1a4c4b849318142 0xc2412183268d27))) (q (q (w 0x24c42dc8175060a 0xb6407e80bb111e 0x25fc43e86b30f16 0x13ea07ec9710d26) (w 0xdf41db424386fa 0x21f62d9832c8d27 0x1842498c4830f55 0x84411c4971891e)) (q (w 0x26161be83b892ff 0x24c3c61909a1 0x87c15146218c42 0x16ec2d88504843f) (w 0x26262d885208a0b 0x15ec1b186191261 0x17c4308457b81fa 0x1f3a4c5c5e51263)))) (q (q (q (w 0x3f41b184830c32 0x120c388457b8af6 0x258619b8961131b 0x3f231dc63b0119) (w 0x113207ec57b12c2 0x2586216857b81e6 0x263e2f383a70a41 0xd924c8c4d90a25)) (q (w 0xfc41449938c2a 0x2276207889c9053 0xeaa48fc29f123d 0x10411543ab86ea) (w 0xea61ba83a88457 0x12ca1d6c3750759 0x103c25b44b3881e 0xe661b98398896f))) (q (q (w 0x12d21cac3730729 0x10411644b5881e 0x89e0208226845b 0x205a114c0410451) (w 0xfc0874817853a 0x44601f8110821f 0x1b2215c40b0855 0xf4035406d807a)) (q (w 0x1a601e806880d7 0x22b21cbc373072d 0x104414d48ad881e 0x246e2a5891a8537) (w 0x3ea406c5c71019 0xec1d040fb806e 0xe8e01d83a28743 0x1521d2c03b0749))))) (q (q (q (q (w 0xdac1c34055806a 0xe2e1b5838a870f 0x127a250c4070941 0x101c251449f880e) (w 0xe261b583888947 0x138a20cc4030831 0xdbc21a44e386e2 0x85601c8214886b)) (q (w 0x85a07cc03701f1 0x19c41842178072 0x212618888489063 0x2292436c55110d9) (w 0x151c28048a58a5e 0x210642888408a03 0xf5a428c5f51145 0xdc47a43d78812))) (q (q (w 0x21be18a886e9147 0x2313c6270001 0x18e404640018c56 0x18d631a808c8c57) (w 0xb5a046c63d0119 0x1a0c21a42d78cba 0x10d634284348c73 0x1a1a271c69109c5)) (q (w 0x1a6431a463d8d32 0x188634d86208c6b 0x19c232ec69b110d 0x1a5c32146718d2e) (w 0x194e34b86528c87 0x189a271c69709c5 0x1a3c00046278d2a 0x236347808c8003)))) (q (q (q (w 0x1992323c6690c8d 0xde400a46658cd2 0xdce1b9801486f3 0x521edc3db0029) (w 0xda400a437786ee 0xdd61ba801486d3 0x521f1c3e30029 0x1e7400a46698d6a)) (q (w 0x1a163cf80148d07 0x52343c7990029 0x1c8400a468f8e7a 0x1a563da80148d23) (w 0x5234bc7af0029 0x1ecc00a46998e0a 0x1ad63d380148d37 0x52382c7570029))) (q (q (w 0x1dbc00a47218f0a 0x1b9637280148e7b 0xfa200ac7ab0029 0x241f440118022) (w 0x4e00983e88013 0xe821f4c6b907d1 0xdb41d143a186da 0xe961b683a48747)) (q (w 0xe8a1d0c4050741 0x10141d243a3880a 0x1a163608684874b 0xea21d5c40d0755) (w 0x10341d643a9881a 0x1ae60208816875b 0xdd21b4c6b706d1 0xcc33443758086)))))) (q (q (q (q (q (w 0x1a0e35f86828cd3 0x1a1a1f4c6c107d1 0x1a9c34746878d76 0x1a4635186908d1f) (w 0x1a5a34ac6d50d29 0x1a8434c46978da2 0x1a6e369869a8d33 0x1e8a350c6c90d69)) (q (w 0x1aac38246b58d8a 0x1b1635987208d7f 0x1b92382c6af0e79 0x1b3400a46e58d3a) (w 0x1c862ef8960802b 0x81239ec61512bd 0x15942b580130012 0x2023abc28304fa))) (q (q (w 0x1a14050476f805a 0x1a5a3c2c25d04be 0x1e662b585650026 0x243cec0110d69) (w 0x1e7e3e3825f04c2 0x14a23d1c14907c5 0xbe2292c5250b76 0x4fc195452985a2)) (q (w 0x16ba3d5c0a10f4f 0x18a431c862d09ba 0x1ebe24984950cfe 0x1eae15882c10f55) (w 0xcb23d9c059017d 0x1e8c19747b58be2 0x50c33c48178bea 0x9d41398030910f)))) (q (q (q (w 0x115622a84cc91eb 0x116422d85e70755 0x11e62fa847892bf 0x424b0c5b3065d) (w 0x24cc0094995926a 0x97c114493384be 0xc142dc85e9065a 0xaec4a049978602)) (q (w 0x23a408189969283 0xc4c4a0835d0562 0x1f3436586248563 0x14f439649978f52) (w 0x161c29049998fde 0xfe41cb45878bc2 0xe924cdc50309fe 0x228a1d2c4050c7e))) (q (q (w 0x1e7231fc20d0412 0x4434c479d8026 0x170c22b499d8026 0x44009868e933f) (w 0x268e1ce84589343 0x4c00880090d89 0x4400486be934b 0x244d049a78026)) (q (w 0x10bc07580ca9343 0x46c02688a29353 0x23fc23049ab8242 0x1340c7812091ff) (w 0x14fc1be88d2935b 0x26be26c85148a7f 0x26c62ee82110a66 0x26ce31586710745))))) (q (q (q (q (w 0x19fa43bc5d710ed 0x13da4dac47b0902 0x4438249b786fa 0x26e63ba80130012) (w 0x13d24d3c75d134d 0x18aa4ddc4d90a66 0x14824dec3410686 0x4724dfc39d0ae6)) (q (w 0x26724e0c037006a 0x1e2c4d2499d8012 0x81c0748308934b 0x271624287f09387) (w 0x115a3cec0090f39 0xe3449149c788c6 0x85e32982169247 0x2400980110d21))) (q (q (w 0x27260fd82e28ca7 0xc2329c7270ca5 0xdc42d749cb86f6 0x101c2fd49cd86de) (w 0x19240cc49cf8812 0x58c0b285fe8333 0x110c1f8838882cb 0x18dc3358621085e)) (q (w 0x5b408d46498c6a 0x6341aa49d18306 0x1a2424f49d38552 0xdbc1b5844293ab) (w 0x11c011823c93af 0x100c20384c293b3 0xddc1bc85c493b7 0x277e18582e693bb)))) (q (q (q (w 0x278601b8035023d 0x8e24f1c4e10a29 0x6c11d49e580a6 0x63409049e7846e) (w 0x5ac08d49e9809a 0x27b618582e493d7 0x18da4f7c1d309e9 0x1d424f8c347068a)) (q (w 0x109426849f38ba6 0x27de2e8889a93eb 0x62602681890241 0x1e724fcc41f09a1) (w 0xc2c181479d8f8e 0x8ea4fec5e513f7 0x1fc1ff49ff9386 0x8f40df823a9403))) (q (q (w 0x281603c80309407 0x281e02381db0479 0x47a504c4a90c19 0x19340f049ff93fe) (w 0xbdc31f82f89417 0x22362f3888c941b 0x1f443d686cf1059 0x27044eb882c941f)) (q (w 0x13942a284fe9423 0x27be26e89ee9427 0x8e250ac8bb0d59 0x14c1dd4a17822e) (w 0x614077811e9433 0x23862e388e09437 0xab250ec0ab0241 0x76c469465b8cb6)))))))) (q (q (q (q (q (q (q (w 0x7f41724a1f870a 0x1e40af4a218b8e 0x2896179823a9447 0x188a513c2c301f9) (w 0x282a514c67b09ba 0x16a428a4a0b8c3a 0x23040b088ce9457 0x28b626d84f282c3)) (q (w 0x8da517c28f07ad 0x16ba518c293051e 0xc941714a33885e 0x28de2178442946b) (w 0x282251cc2c11031 0x13944064a098c26 0x13441e184ce901b 0x28ee100868e8787))) (q (q (w 0x89a51ec1fd12d5 0xb0c1b34a3f8542 0x112c4df85fa86cf 0x12542fd49bf8bae) (w 0x17642ff4a418bae 0x84411d4a43867e 0xb14211893a948b 0xb4c16a86209277)) (q (w 0x3c40768624948f 0xc1411288a89493 0x482454c3130606 0xf3a06cc04701b2) (w 0xb2c15b43cf884a 0xb2e0e58268856f 0xb7a525c141065d 0xa741654a4d83ba)))) (q (q (q (w 0x107620e83fe8597 0x293e310866f0741 0x2946074848f12bd 0xe5a529c4e50a4d) (w 0x8d40904a55805e 0x26ee0ec89ba94af 0x116252cc5a90a21 0x31c07c4a5b81d2)) (q (w 0x2976216844a81f3 0x242a52aca5509f9 0x23a41af490b92f2 0x2986103851694bf) (w 0x298e1a083431059 0x20b252fc19d14bd 0x19ea248c4970922 0x291c17d4a6588fa))) (q (q (w 0x2896512811e94cf 0x29a606a80e10c41 0x18da535c5ad089d 0x8243124a6d948e) (w 0xe7c2284625841a 0x28ae515844a94df 0x29c605480a50985 0x29ce2c085e10c11)) (q (w 0x29d625486130c0d 0xe5a490c5431241 0xa1c016c02d07f6 0xe5e2b581f30a02) (w 0x139445e8a3f131d 0x29e60f782e294ef 0x230a53dc19d0141 0xc5c1294a7d857e))))) (q (q (q (q (w 0x6b453d4a7f8592 0x20362a1880c94f7 0x1822540c33f0bfd 0x19ac1c345898b12) (w 0x17a4454466b8c3a 0x16262f085889153 0x16ba514c4db1451 0x16a42794a838c72)) (q (w 0xd7a543c443150b 0x11940874a898c2a 0x12a42f1846108ae 0x4c1bb83750d42) (w 0xb9a545c3e90022 0xff446f4a8d8632 0x22ae0b988aa91bf 0x149a385c70b1339))) (q (q (w 0x13940fc81e706ea 0x94c05c825683cf 0x1400782048173 0xa6014839a933b) (w 0x14aa28dc51b0755 0x442547c5230782 0xa41e24a9182f2 0x2a4e1ec840b081a)) (q (w 0x2a56208840f0c0d 0xf2a54bc5850c11 0xfe41cd4a99874e 0x2a762ce83c91537) (w 0x184220cc6810831 0x15e42fe4681923e 0x2a4254fc5d50682 0x1041834a91819a)))) (q (q (q (w 0x7d41bb4aa1807e 0x17c43044aa383ca 0x227644e8460954b 0x1b74553c3330dc1) (w 0x14c426c88ea9553 0x2aae0a0815c91d7 0x118220bc4170985 0x26ba556c4390216)) (q (w 0x25e405049af8a62 0x24c035884892f3 0x24e02183a880d7 0xad4035802704a5) (w 0x140a035c849043a 0xad626b85a9101e 0x238a1d4c54714a5 0x8842a6883d0b76))) (q (q (w 0x11841e0845a907b 0x20f62f4883c8783 0xea2471c5eb1521 0x13fa1d4c2210bd2) (w 0x113a2ddc5bb0b62 0x1440b4a5394b2 0x9cc1ff4817801e 0x1a5252cc071005e)) (q (w 0x2abe3ed80130022 0xe061c081dd09ed 0xcc2558c5b90659 0x7d41744ab384c2) (w 0x136429889b6956b 0x1340238a6c936f 0x2ade0e5822894db 0x2aba1e7c469079d)))))) (q (q (q (q (q (w 0x1a52557c7db0012 0x57c0ac80790282 0xeae02183aa9573 0x1dba1d6c0430759) (w 0x10428d476f87f6 0x26863a189a08a37 0x2ab22c3c4eb0b0d 0x17ac46c4aad8bd6)) (q (w 0xe9601d83a491b3 0xb9a491c5691245 0x139446e4abb8b8e 0x29d62f18a7491bb) (w 0x2a5a55ec5e51259 0x2a4c4234abf8c2a 0x235e29888d6908f 0x29da4d4c2d51351))) (q (q (w 0x178433b4a778a8a 0x29f62b68a7c8cef 0x79a035c31100d5 0x15b43cc41e78a8e) (w 0x19ae1b5866a8f33 0x294a41ec3111079 0x118c22a4a538bb6 0x2a4e2eb85fa88ab)) (q (w 0x29224b2c40712c9 0xe43124a49806e 0x124620384908c4b 0x1922536c03514d9) (w 0x101c3d7464993ae 0x103420885248f5f 0x104021852493af 0x205e00588169583)))) (q (q (q (w 0xe5a4d4c0d51351 0x13c4814397857e 0x1ebe4e687ae9587 0x273618e80630261) (w 0x158223cc14308f1 0x158613085650afa 0xb442ee821105f5 0x13b40f181cc8afb)) (q (w 0x78e44a8810839b 0x89a562c3130609 0x16fc27688550b12 0x16262f085250a42) (w 0x2b1e0eb81d10c45 0x1df63fb833f0ef9 0x24ba564c1ab1239 0x1bc0af492f8872))) (q (q (w 0x9f2566c1ad1597 0x158c27f4acf84ba 0x2b4e2f9833095a3 0x292c19682670e09) (w 0x2b5e132832c95ab 0x8041754ad98be6 0x2b760fd873695b7 0x2b7e0c7804d023d)) (q (w 0x2b862ff82950bf5 0x562571c079050d 0xdf45434ae5827e 0x17cc56a4ae78a76) (w 0x26e256ac1431372 0x562574c56d0aca 0x57c03f807915aa 0x2ba41414ad58e6e))))) (q (q (q (q (w 0x974195814302a6 0x16841fa859a95d3 0x2bae2f88abe87eb 0xb3453d8ae90e6d) (w 0x2b543ba86af033a 0x2ba60e782e295ab 0x287a065c0ed0195 0x260416f40ed81c2)) (q (w 0x50c2fa887a95db 0x240e028890290f7 0x4a577ca490235 0x15b43ab4af18ade) (w 0xccc3c847578506 0x2bc257ac76315e7 0x159e0f582850ace 0x2bc613e81cf09e9))) (q (q (w 0x1e5247dc8fb0f2d 0x73257bc7670666 0x1fc49941cd8436 0x85c4de493390f6) (w 0x16ac2d282f6842f 0x1ca429e87e0937b 0x1d5c3d3857e95f3 0x24cc12f800d10f6)) (q (w 0xa1257dc1cd05b2 0x3c3b281e90f32 0x21ec12f89330ace 0xbd22b3cafb000e) (w 0x8ea17ac2fd0b4e 0x4a17ec2f50232 0xa0a2d3c87b0aca 0x2b4c09f85a70afe)))) (q (q (q (w 0x21ec12f89330026 0x15fc4c145a7801a 0x24cc195813f0f33 0x169e2d3800d04be) (w 0x28243dc3330e35 0x1c2a499c00d15ca 0x6dc0d487cf0912 0x260e1ef83e107b2)) (q (w 0x23fa569c5c308c1 0x3a407987cb0bce 0x260c3758053023e 0x103c20883630302) (w 0xa4c4de48ff881a 0x28b427983d70527 0x11c43e3837d0916 0x1e2c19f85fd0bfe))) (q (q (w 0x14f42e9879b11fe 0x1f5c4eb85490f72 0x17c42f08a9491ff 0x275c2c888ff0fb6) (w 0x1f5c04f822f044e 0x15c4137825f0eea 0x23fe1f083d909de 0x184257dc4830f8d)) (q (w 0x103c20885f10bc2 0x1f2c07986ea95fb 0x103c26684590356 0xbd4074840d0816) (w 0xcd4385815f0992 0x2bec3e786190f16 0x2bfe1ef83e107b2 0x1864580cafb0f9d))))))) (q (q (q (q (q (q (w 0x2bfc19f878b1607 0x2bf43ed89d7040e 0x152c208840b0b42 0x9bc13a88ff0e4e) (w 0xf841ec84ef0ae2 0x275a47fc7750fae 0xf842b585430596 0x764175875c95fb)) (q (w 0x16d4393853d09ea 0x275c290822109ae 0x2bfe20885e9081a 0x1b455688f50d09) (w 0x57c26581ab08da 0x2bec38587cf072a 0xf8420583d9066a 0x97c20683df012a))) (q (q (w 0x8e2036c40f04ea 0x1d740ec80e9120e 0x1bac1858053023e 0xd8c0c0898306be) (w 0x1ee4393806d0f16 0x14b42a485910a96 0x1f4c47f85e915fe 0x2bf42b8826f04e6)) (q (w 0x1b61f083d90fae 0x15543dc88d70f8d 0x1bac4f48aee91ff 0x118c0c081ab0f96) (w 0x11043e783c30996 0x13cc4f78afb03b6 0x1c2c3e38a9f114a 0x103c1ec8557066a)))) (q (q (q (w 0x10041ef83e10816 0x1f4c26c85090f36 0x23fc1e1c7270a5a 0x26ec39349078fa6) (w 0xd7c18583110eba 0x262c3ed89070f16 0x241e3e9840f0822 0x1e6c20084411355)) (q (w 0xb5407582fa95df 0x1bac577866b15fb 0xfc41b181811306 0x8442ee86bd0af2) (w 0x229427989ef03b6 0x14242ab83af0a26 0x177429687d309b2 0x1c9c108892b0fb6))) (q (q (w 0x3cc3138a829257 0x260c375811b01d6 0xb741b184730302 0x229446b838103aa) (w 0x1ee43ae82d10b5e 0x1af449585551212 0x14b43e984d90f36 0x164448387750bba)) (q (w 0xe06139826f0ad6 0x11ce54a85b105d5 0x1d741e187db0be2 0x1e2c47f87271376) (w 0x9cc03685910702 0x1c2a139c56b0fa6 0x2c04264815f091a 0x1f1c1ef83e107b2))))) (q (q (q (q (w 0x241e199875c8703 0x235c3dc8381108d 0x9d42b587c70fa6 0x1b4139826f124e) (w 0x1c2c0d884d080db 0x1b6036874284df 0x29fa139c54b13ad 0x1dd21c0c55103ee)) (q (w 0x1e2a493c7d70442 0x1baa495c6150666 0x54c07589839282 0x7540ee827d0c5a) (w 0x7763cd86bd039e 0x17ec34280170f5d 0x1f5c1eb80c3039a 0x19fc0ee88a505be))) (q (q (w 0xafc3cd86bd0802 0x11f4199878b0e4e 0x50416884870906 0xcdc385806d0656) (w 0xf843a1856b0fa6 0x1a12316c3d907be 0x7343dc83c900c2 0x13e43eb853b06f6)) (q (w 0x103420588a509ea 0x54c079898289f3 0x73c0ee827d086a 0x136c2d780c909f2) (w 0xd1419581410c5a 0x1b4168884f05f6 0x1c2c2c88727057e 0x11f41ec83e1066e)))) (q (q (q (w 0x1e2c30c87cf0906 0x1f4c49587db0666 0x3261ef87430ad6 0x1364297815315e1) (w 0xc443eb835d0656 0x3243ba41dd8442 0xcdc3c5870b03ba 0x1b41f083d90666)) (q (w 0x1f4c1ef8727057e 0x77610387430ad6 0xf2421ac8d70f71 0xb8c10d82470fae) (w 0x2a6c19581410d0a 0x103420580790f8e 0xcaa123c1ef0fa6 0x91c42680050296))) (q (q (w 0xf7c04e809504fa 0x16442b582bf03de 0x173c2e98926800b 0x1d720eec72703ba) (w 0x1d0c03681dd000a 0x23fc3eb40058e4e 0x104420585a10a96 0x1f4c3938005057e)) (q (w 0xd7a002c7430ad6 0x776199878b0622 0x7bc123c30d05c5 0xafc0ee875d09f3) (w 0xc34483878a83bb 0x22940e782530622 0x1f4c15f81dd0b22 0x77613987d70ad6)))))) (q (q (q (q (q (w 0x474090818f1145 0x186418e87cf0dd6 0xb74064878b0426 0x1e6c200833303aa) (w 0x8c0ee87750b9e 0x1f5c29784d909e6 0x94c2b587d304e6 0x142c88255008a)) (q (w 0x1c9c0e78743057e 0x50444586848047 0x2134011875d0656 0x2542c88255004a) (w 0xafc0e7827d000a 0x8e03687270e86 0x1682012c1410d09 0x1044452802311fe))) (q (q (w 0x9cc3eb82bf0816 0x1d0c002856b0fa6 0x76411c40058e4e 0x3262b587428047) (w 0x7761f083d90ae1 0x13cc26b898905d5 0x1f1c54e87b906fa 0x1140e7827d00f2)) (q (w 0x102c208823b046e 0x275c10387d3081a 0x211c23486ea84e7 0xdf422087b90242) (w 0x1f1c24583d7145a 0x1f4c29e879b046a 0x28ba316c0050192 0x13d427d84db07e2)))) (q (q (q (w 0x17fc2fe84710c5a 0x9cc153834d06a6 0x1b43cd85930c36 0xf6419a870b0bee) (w 0x1734199875d07c2 0x7743e9853d0f16 0x1f5c1ef80050192 0xcfc57f877480db)) (q (w 0x1f3c268818106aa 0x1684152827715f6 0x103c20887d700da 0x7743e9878b0816) (w 0x27a4524406d8192 0x1f2c02286eb023a 0x211c23183c908d2 0x1f1c46b84410f72))) (q (q (w 0x76c1bd8afb0f9e 0x13644528a9f09e6 0x100420589ef00da 0x1f4c29e879b081a) (w 0x1b600280c90f16 0x1f3c2f8861308e5 0x73c0ec875d15f6 0x262c11341dd914a)) (q (w 0x1f5c48789d709da 0x104403687db03ba 0x8bc206809f081e 0x1b600280c90fa6) (w 0x10442d082c30ae1 0x2c0c1f0840b07b2 0x1f3a036c0c900da 0xf64241848d04de))))) (q (q (q (q (w 0xf7c1f0840b081e 0x9be03685910f8e 0x15243dc82430f8d 0x9ce29688a50fae) (w 0x10442e6860d0fb5 0x3543754277881e 0x19ec26886230356 0x11fc3e78a2d150e)) (q (w 0x1f1c57d837d0916 0x15243dc83350e16 0xf84205840f07b2 0x1e6c35e840107be) (w 0xf0c3ed43f18a5a 0x76c1f887d703ba 0x1644117827303a6 0x9bc3c587d300da))) (q (q (w 0x2342002c0c9000a 0x1d0a036c3130bd6 0x104430c859f0586 0x1a12064c40b000a) (w 0x2c020eec1e903f6 0x1452064c78b0192 0x1182137c5af088e 0x103420785b10b6e)) (q (w 0xfc632b82ac8787 0x8ec2a480530f71 0x11ce0f78908888f 0xcaa2c8c1f115c5) (w 0x9ac0f481fb004a 0xf0e1e182ea804b 0x1d0a2c9c21105e9 0x494192462d857e)))) (q (q (q (w 0xb8c2db80d102b2 0x1e43c282eb0282 0x27404a828704fe 0x9c419846578d82) (w 0x1a140a08aab0eeb 0x195c0f481fb0f5f 0x9dc30987da8caf 0x9c40ae42778b9a)) (q (w 0x7a42d987ae909b 0x1ebe17182e703f6 0x1a140a0884d0655 0x2a42342c1fb03d2) (w 0x14ac1848557138e 0x2136206840f0822 0x213410384470451 0x1e1403c8287054a))) (q (q (w 0x292c197832d0392 0x16c42d985b70b8e 0x25434282eb0b6a 0x14360809f013a) (w 0x1bac18687270a5a 0x1d0c38587af061e 0xf7c1f083d9066a 0x27657d87cf0192)) (q (w 0x1342223c99f0a55 0xc9432b81ab0b2a 0x1ebc002840b081e 0x155421a87d68b2b) (w 0x1f1c2d985950a96 0x23843e9834b05d6 0x23843e98273039e 0x1f3c04e83350e16))))))))) (q (q (q (q (q (q (q (q (w 0xf7c1ec80c915f6 0x184c306409d87c2 0x241c04e874284e7 0x18cc315409d8192) (w 0xc3c17340c980aa 0x13340d5870a886b 0x102c20783d9091a 0x16563e383df07c2)) (q (w 0x102c002862d0b39 0x9b4196462d8822 0xbac0af85b30caf 0xccc385875d004a) (w 0x132431682cf066a 0x2c0430c878b0b2a 0x27c04a83e107b2 0x2742cc859d07be))) (q (q (w 0x256208840b000a 0xdec1be8a3d0fa5 0x275c3eb839f0772 0x14c2a0823b040e) (w 0x1af431382d6813f 0x8c445242cf8f36 0xb3c06280c7023a 0x31440740c78416)) (q (w 0x74c02282cf0792 0x16bc06382370476 0x102c29b8a0709b2 0x16fc32b40c5881a) (w 0x1f5c2f4852102be 0x1f4c42384c9018a 0x10b404f87b911c2 0x1c9c152840d0822)))) (q (q (q (w 0xcd43858277057e 0x1d741f083df07b2 0xbb430c878b0666 0x148417f8ad2813f) (w 0x1034207841113ae 0x7741e140c58bd6 0x31e207840d155a 0x7760ee85b705d5)) (q (w 0x207c5018a690c6d 0x230408f8165031a 0x115c23187b900a6 0x2a7c06380e903ba) (w 0x17ac55680c50fae 0x1004207809f0f96 0xa943cd86bd081a 0xafc39386130fb6))) (q (q (w 0x1d743d782770b3a 0x1e2c19a870b0666 0x102c00285990c32 0xf641ef83e10822) (w 0x1c2c3d783250f8e 0xf6419983350eba 0x25437583df07c2 0xafc2cc86190f16)) (q (w 0x102c208809d0b3a 0x23da04fc743000a 0x262c0128611064a 0xcd43ae85f10e16) (w 0xafc3c5861b0666 0x103c1ec84110586 0x27c3a183df07c2 0x1404e85990b3a))))) (q (q (q (q (w 0x1604a84110816 0x89a012c0e908a1 0x76457640958396 0xc0c4718300813b) (w 0x31603c815c813f 0x77a063c39f0895 0x3f2000c0010c9e 0x6a44a041658576)) (q (w 0x82e2f588ca83bb 0x47a13bc3ef0985 0x2dc03442cf8466 0xf0e07182de85af) (w 0xf6627585f30ac1 0xf7e19b83330e01 0x15bc0ff83930a0d 0xf8619987388727))) (q (q (w 0xfbe37f85df0e1d 0x1006030838f1531 0x282205c0050ffd 0x1444740a1800a) (w 0x103e0028812881b 0x224a208c0051041 0x1416644eb800a 0x15860028916859b)) (q (w 0x21ba2b7c0050afd 0x1439e457f800a 0xac600282b08b2b 0x1eaa009c0050025) (w 0x144744627800a 0x193e00289948c5b 0x22008c0050021 0x1415b4009800a)))) (q (q (q (w 0x195e00288a8856f 0x242a342c00514f5 0x1452f46bd800a 0x1bae00289788d83) (w 0x22aa393c0051515 0x143ab473d800a 0x1d5e00288448e87 0x1e622b3c0050acd)) (q (w 0x142d3475d800a 0x1600289328b4f 0x1e2e0f984e51015 0x1c62251c4710945) (w 0x160429147999292 0x1eae0e282268f37 0xc023d7ca91065d 0x173448047b9840e))) (q (q (w 0x1f2e241878c8f8f 0xc0a3e7caf30666 0x160450447d38446 0x1f1c19987950f1e) (w 0x1f5e2e885cf0f9e 0x16223edc58114e9 0x18541d385810a92 0x1ffe2e687e48b13)) (q (w 0x4400980090d35 0x18542c088549017 0x60440a874c901f 0x1fc4407877a9027) (w 0x211640789449043 0x2b54423c80f0fad 0x21363ff85d30fae 0x2afc40a89770d09)))))) (q (q (q (q (q (w 0x21343bf874d0c2a 0x173c3eb85cd0b96 0x1bfa426c7ff0ba6 0x1ffc2e98337108e) (w 0xcdc38a4847909a 0x211e2e7884d108e 0x21362a0853d0f7d 0x1ffe3ff85f1108d)) (q (w 0x1734423c4830fe5 0x173c2418820909f 0x213c2f8884f0ba6 0x523ffc7d70ffe) (w 0x208600880090026 0x2400880130d41 0x2abc49a874e909f 0x17443f684cf094a))) (q (q (w 0x1fb423188710b9a 0x23ba42ac5cd0ba2 0x3a41b18309054a 0x14c2a085cb1182) (w 0x1c5c0d888550f86 0x18643f280e3066e 0x1ffc3eb85cd0f02 0x21be30b887e90ab)) (q (w 0x185c43f88450fd5 0x1ffc42a85d10b9e 0x211642a85f10fae 0x173c39885f1101d) (w 0x1ccc3eb85d30e3a 0xc0a407c5cd108a 0x8842e588458622 0x1e043e3880f119a)))) (q (q (q (w 0x5d405981ba90ab 0x2082059c15902ba 0x88442248718286 0x222e56a86fe908b) (w 0x223e2e785d10fd5 0x1a6a449c3330f19 0x1e3a454c00b0006 0xb1c4c948ab8666)) (q (w 0xb1e55e86eb081e 0x1cdc37f82bb0ff9 0x172c30b8845066e 0x1ffc42a85d3101e) (w 0x22a416347fd8fae 0x223c3bf83110cfa 0x173c2e988550ffa 0x172c40787ff0fae))) (q (q (w 0x19603280a0858f 0x1ff62b9848f0c19 0x15fa3ffc21910d5 0x88c293457f9542) (w 0x166405e859a8447 0x1c9e0048726817b 0x2400880130d2d 0x211600886e4901f)) (q (w 0x12be2f784af0c0d 0x21560d981a10141 0x218a435c5f11495 0xe941dd488f8206) (w 0x172c56287c6874b 0x17443f68781020e 0x1e062e682c70dee 0x1f1e00480131089))))) (q (q (q (q (w 0x1bb23f6c07502bd 0x4fc342862d01fa 0x17c4197887312ee 0xd2c19b86d70db6) (w 0x174c2e682c70dbe 0xac2163c7d70f02 0xcdc38787470352 0x1e042e588d08f03)) (q (w 0x17443eb831312da 0xcdc44542c7858e 0xb1e16387d70ba6 0x88a2e5c14101a1) (w 0x4bc182422389da 0x17a4112830889db 0x50427681588f03 0x89418144ed81fe))) (q (q (w 0x4fc2f48aa10142 0x2b841eb85fa8faf 0x8842f48302908b 0x1cd2465c3151153) (w 0xdd423048cd8666 0x23a6517835491c7 0x120c47bc3330ebd 0x241e0e9862291ff)) (q (w 0x242e1ef83350df9 0xdc01d89250d8d 0x245e20289b2921f 0x16ba493c49514b9) (w 0x21dc2ad834301f2 0x11ec32e40f99482 0xccc3b1447b84ee 0x1e34448892b91fe)))) (q (q (q (w 0x7ec3a4492b9256 0xc3c17184ed002a 0x24ce241870c89db 0xcd43884941866a) (w 0x25e619a8716928b 0x27da4c1c3350d31 0x12243804989892a 0x7b410086c49317)) (q (w 0xcb414e82289327 0x72c19642298612 0x24fc05041cb8612 0x19249fc00b0282) (w 0xec2284065807a 0x72c1144995806e 0x26ce0cd8154933f 0xdbc3d284950895))) (q (q (w 0x120c3af436f86da 0x271e14e8ab69377 0xa1a4ebc32d0606 0x281e2b58a038ade) (w 0x23462f5830f11a1 0x158421a4a099256 0x1c343a2856192da 0x297e1878335147b)) (q (w 0x13b253ac92b0906 0x1c4417385a70b62 0x24ac1878749066a 0x1e3444884ed94ea) (w 0xccc3b044ed89da 0x24ae1cf83b89123 0x1d7a53ac4951121 0x29bc3b04a7b9126))))))) (q (q (q (q (q (q (w 0x29d419987670eb2 0x16a43dc851494df 0x7d435047b98896 0x1ad253ac2e303ca) (w 0x262417181e503ea 0xba253fc31514ea 0xc12541c1f70b8e 0xaf40504a8b8b62)) (q (w 0x2a5605784c2857b 0xccc2418a5f0ebd 0x2a6619a870c94bf 0x275a52fca5f0f95) (w 0x2a6e17385b10b66 0xccc3b1830f0a12 0x26ca54eca5f0f22 0x120c3ee49b3827e))) (q (q (w 0x3e607c847a956f 0xc1223dca5f15e9 0x7a400a8abd81fe 0xc3c3a482e303f6) (w 0x297c3f8847b0bd2 0x41c35e447b953a 0x9601287b88d7b 0x214a3dcc0ff026d)) (q (w 0x1ffc1e58391157a 0x214e03383150aa6 0x92465c8cb08f5 0x4da012c535073e) (w 0x297e23d831509da 0x224e24a89f71125 0x3a444989f70ebd 0x2824448849514be)))) (q (q (q (w 0x2840cd81349123 0x19c53780e91096 0x13b4448803d00c6 0x242c504847b062a) (w 0x66e57a87cb1196 0x4dc425c0e914fd 0x4da448c3150f72 0x40c182489381d2)) (q (w 0x2a0a465c315056e 0x22440cd490b862a 0x11ec18a83ab0d7a 0x224c492489189da) (w 0x1f7c3de87e7073e 0xc5435e88910fe2 0x22461d584ed08f6 0x224e2d8831505cd))) (q (q (w 0x224623d819b1122 0x232c42081f504b5 0xeb442983150aaa 0xc540cd8aa10416) (w 0x82e44884ed08f6 0x1ffc1c8804106e5 0xf2c42083151062 0x2ad42aa83150f72)) (q (w 0x82c2d885eb075a 0x11ec18a819b1122 0x11ec18a88a909da 0xf2e18a8a748417) (w 0x94343884b10b5 0x1a6a3dcc495062a 0xf2c18a87b90cfa 0x261202ec06700ba))))) (q (q (q (q (w 0x1f9c3f7852f073e 0x1743f887df0f7a 0x1af4022819b1216 0xc5410580670756) (w 0xc5455e84ed08f6 0x11ec0cd889308f6 0x17623d83151152 0x66e1c881ff1409)) (q (w 0x1fda105c05d108d 0x82c3f243cb936e 0x10e42e5405d80ba 0x10e444e80d08417) (w 0x13b6241877688f7 0x1af631d82a913cd 0x3ec3208645148e 0x10242bc836d0932))) (q (q (w 0x145416a8895006e 0x20442c987fb137a 0x14e427687b98422 0x13b23ffc05d0226) (w 0x1743ff8841867e 0x212e24187288fff 0x264c17547ff8ffe 0x19944da48538b8e)) (q (w 0x136428985750672 0x14e410588530f26 0x1dac38f878d0422 0x1743ff87890f06) (w 0xebc23582d9029a 0x1ffe02e831f0252 0x1c8c19f881f0f71 0xcfc3dc47718ee2)))) (q (q (q (w 0x1de439587b98a6e 0x1dc6089877108ce 0x1dc43c384670f1d 0x1f8a3b8c05d0ffe) (w 0x1dc63b887ff8906 0x1dc402e884110ed 0x292c2e080d09083 0x13642d7485b8282)) (q (w 0xbbc42d88530f26 0x1e3421681e31136 0x4a4420876b0e3e 0x1dc424a805d063e) (w 0x1e54521877e9083 0x1743b884951082 0x28c415486368ee3 0x12f42fe865d06aa))) (q (q (w 0xdf427b84db0902 0xdda240c4990926 0x11ec23089570082 0x82c1ba447b8bce) (w 0x123c2fe857308f6 0x7b43a381291486 0x171c47082eb0402 0x1cfa23dc05d09da)) (q (w 0x57a420c74b06fa 0x120452148918056 0x1a943a0873b0e7e 0x1a5a240c84d0e96) (w 0x7ec3a248938416 0x82c35a489d85d6 0x120c44e874503d2 0x8d41aa489d85d6)))))) (q (q (q (q (q (w 0x12041db83b9097e 0xe74426873f1082 0x12062ff848f08c2 0xeda25fc5671125) (w 0x1a1a2b3c37d0976 0x12fc2b3820b0b4e 0x17fc2478461073a 0x21342f384811446)) (q (w 0x169c51188e28903 0x17fc3a2848f0416 0x179c44e85b70902 0x13b4094812f08ce) (w 0x15400c8a1e8903 0x64c106862b0c66 0xd5411b823d030e 0xe1427b41878a7a))) (q (q (w 0xbe42d58a47070b 0x18dc060864301f6 0x7a424c86a10c56 0xa9c3a385ff03f6) (w 0x1f240e781870552 0x61e29e87a50d8e 0xc7c23d8481156d 0x1c1223dc77100ba)) (q (w 0x12fe2d384819446 0xcfc3bc820b0e6e 0x174094812f08f6 0x159e24a8a4288f7) (w 0x18ce2b982070a49 0x3440aa85c10ee9 0x21dc23d46438282 0x64c32380f88eeb)))) (q (q (q (w 0xe8c48b866f0cea 0x1ddc216889b124e 0xd04356876d0ee6 0xebc3ba833f0686) (w 0x11ec222849508d6 0x1dc4284805d0226 0x288c39c40f99096 0x1b142d387388327)) (q (w 0x4a4097820b0326 0x11ee0558a948327 0x216c11d885312e5 0xbcc48b8a7108f6) (w 0x249c07b8877068a 0x1e3c1d784951136 0x1c7c3c6819308d6 0x142407c86b10ed6))) (q (q (w 0x4a402e831f0ee2 0x191435e862081ef 0x5b42bc80fb0c82 0x164c3fd82d305aa) (w 0xcfc108881103c6 0x64e0e784f681f3 0x78c2c989bd129d 0x28fa0f1c2110a6e)) (q (w 0x149e2938521038a 0x191619f898105ed 0x52323c38309f5 0xbac51185a70c86) (w 0xc7c09781290e92 0x1d2218fc0f700ba 0x172c00a4643901a 0x16dc3a48a230b4e))))) (q (q (q (q (w 0x3dc094812f063e 0x4a62418a7a81ef 0x4be3bb85670fb9 0x1ad418fc1010415) (w 0x1d1417181fb03d2 0xb8a2b3c46b0906 0x1de455d87e9030e 0x119c1d7811310ee)) (q (w 0x159c233812f0ace 0x4a607b805d0252 0xcb40e38add0e09 0xb8c17385b31496) (w 0x4a419f83330ea2 0x4a63e580f700ba 0xcfc23388770e55 0x7ec348412f8e3a))) (q (q (w 0x1c64171831f0b4e 0x4bc23583330e36 0x3dc02e81290e3e 0x1ef42a082428253) (w 0x81c547412f8fbe 0x1f9c0f186450fe2 0x26642da85b108ce 0x1fbc0e782e7025e)) (q (w 0xccc3b18abb05c6 0xcfc07b85fd0ae6 0x1e4402e877b0e5a 0xe417a40f78252) (w 0x3dc4a04129806e 0x2512097c0f71316 0x3de097879101ee 0x13b2097c21111d5)))) (q (q (q (w 0x17c0cd418780ba 0x123c2b984468337 0xbe410388950bfa 0x3ea223c5e705ea) (w 0x21dc3ee40fb8c82 0x604154835489db 0xaa411983a48acf 0x8ce25e84bb06aa)) (q (w 0xbaa1d2c1fb0d2d 0x3a422344bb83f6 0x28ea25ec3a712a6 0x8ca2e5c2eb03da) (w 0x1ee43f1420d841a 0x260410682f68467 0x83624c8445067e 0x288a320c8e10e89))) (q (q (w 0xbac2db845b024a 0x169c0e786b505c6 0x12f43dd820d063e 0x1f842ff848f0e8a) (w 0x14242f3864115f2 0x3dc08984830466 0x111447f8187067e 0x76e0ed8384841b)) (q (w 0x13b2106c20d1095 0x8340c3833f0906 0x61e3e583351266 0x8362208a2909ed) (w 0x296a119c2111321 0x14dc28b881b073a 0x2acc008431f8422 0xe4428343858282)))))))) (q (q (q (q (q (q (q (w 0xbe452885fe89db 0x191647087188c83 0x1af629c839f1455 0xcfc29b81e301f1) (w 0x3a4229844681f3 0x3e432187f0888f 0xccc3b181130d96 0x114e3e687a90e5a)) (q (w 0x11640fd81e906e9 0x111e2db844705d6 0x13dc1dc823105e9 0x116c2d5839d01d2) (w 0xdf4223864108ae 0x179c49784bd0f7a 0x1b2c07c87f10d9a 0x123c08987cd0f52))) (q (q (w 0x8c619f87490bfe 0x7a400a80cf065d 0x16dc2e082eb03f6 0x111e19987630e92) (w 0x504068812502b1 0x169c17581fb002a 0xcd4388874905ce 0x111e22383330ec6)) (q (w 0x89c245828907ad 0x24c1be852b113e 0x1fbc3f887a90f7a 0x28ba113c5731332) (w 0x60444f83550916 0x17c0188a2306f6 0x5202fc1fb00f2 0x169c113805f1496)))) (q (q (q (w 0x26643f787df0f52 0x16c42d987910e92 0xcd438884470b6a 0x17f411887e70936) (w 0x114c3f789990bfe 0x44c07c83330ec6 0x1b2c3d487cd01ee 0x1cb402e877b067e)) (q (w 0x1760c387df0f22 0x257a02fc2af159d 0x10e4080813700ce 0x101c30040f78636) (w 0x35c51b41878812 0x8c618d8882844f 0x29e2157c52f11c9 0x16cc0e444478636))) (q (q (w 0x1d7c223874488a7 0x174241878d0666 0x3de00580f68c03 0x1d8c18d8a790e91) (w 0x18043c8805d0666 0x249433783a280bb 0x1fcc24187e48c03 0x744324405d80ba)) (q (w 0x38c0ec804d00a6 0x11c090401b8036 0x190e538811e8c83 0x192602985410479) (w 0x1c7621c810b08b5 0x281a395c56b0b45 0x9743a1476d83fe 0x190607086408e87))))) (q (q (q (q (w 0x8323b8c887134d 0x1f3406a848b08fe 0x266407687a90d96 0x120c37887ef045e) (w 0x8361a585f700ba 0x11fc41684db09e9 0x8344f488d30706 0x1b2c3e689990fde)) (q (w 0xd0c1a0822f0f52 0x17dc02e84830de2 0x23843a4420d8696 0xd2c3e78763041a) (w 0x2dc018420d8906 0x10bc221837b02be 0x28c31b899714d2 0x74c525840d002a))) (q (q (w 0x1fbc2d984eb01da 0x169c47082eb1332 0x1b2c36687cd0e22 0x73c11786f10f52) (w 0x8341a18341066a 0x17424187cf0ec6 0x120c3a4834b0bee 0xb3e16782f4841b)) (q (w 0x1fc2e0843b0709 0x5040598aab01a2 0xe0e0f688888167 0xa1c49d85651041) (w 0x4fc0a181bb0176 0x7ec03c80c502be 0x169c1a580b3002a 0x15cc2fb834b0c36)))) (q (q (q (w 0x1f3c3b189450bfa 0x17dc02e8483041a 0x83624187490696 0x1dea0c6c18d0c6d) (w 0x91e0f7833f048e 0x57c05980790029 0x1744a285a70302 0x120c2fb834b0e92)) (q (w 0x186e1fc8030885f 0x25a40dd882100b2 0x3140af8287027e 0x11e4059801500f2) (w 0x16dc2178355054a 0x25140f785a705d6 0x17412385ff091e 0x1d8c106872d0e92))) (q (q (w 0x120c2fb834b0f9e 0x3fc54582e68167 0x7ec0f48690841b 0x7d434742478e32) (w 0x91c217c1ef03ca 0x1b2e21680c6848f 0x1dd61b683710a21 0x20da3bcc8d70e25)) (q (w 0x1ea63f4837d15d2 0x1cfa3dcc5551071 0x29e43a647cf94f2 0x4ec08180648fcf) (w 0x10462348411026a 0x562041c083032d 0x26ba0cbc9150fae 0x18c09d47d791e2)))))) (q (q (q (q (q (w 0x1fbe0d5813a80c7 0x1ee409b81070759 0x4209bc46900ce 0x17d41c2c3850be6) (w 0x20e6555807f065e 0x7ec34d884d8282 0x8ea429c5a705d6 0x50435f488980a6)) (q (w 0x169c0af815900f2 0x974205815a9127 0xdac1b884f29137 0xbac4268246913b) (w 0x234e0d588929197 0x214e38a88530e99 0x238e555807f0709 0x239620484071525))) (q (q (w 0x1f2202bc057017d 0x15bc46148e591ca 0xe640cf8003005e 0x6360c1818c91d7) (w 0x26f432e86510429 0x19462798a2d09ba 0x3cc17a88db089d 0x236e2d885b5085a)) (q (w 0x1f5e1cf89110fad 0x1b6a114c7af0451 0x1e434847af91c2 0x270c08f48f182be) (w 0x13d42208a5691ff 0x11fc51784db145a 0x13e436d490b8916 0x83412349118dba)))) (q (q (q (w 0x234c39a491585c6 0x19c3f748d38dfa 0x27442388a108fdf 0x19744e889d488e3) (w 0x122c279847f0882 0x9841f4840a924f 0x250613f88c304ba 0x13cc493844111cd)) (q (w 0x239e2ba852f09b2 0x1fba493c1c30b5d 0x291c17c47ef88d2 0x253e49a870a928b) (w 0xb8a04ac29d0129 0x17a411149578632 0x12be2f184ae8447 0x1c721c1c5c70705))) (q (q (w 0xb1c294471d8bd6 0x257e0d989cc8a53 0x2ad23c5c5430f15 0xec48b49738636) (w 0x8c62e38230922f 0x832365c5db0d95 0x18541b0420d861e 0x24161638904930b)) (q (w 0x15fa200c54d0801 0x177c097454d862a 0x8ce2998232825f 0xb8a299c0030ed9) (w 0x169c55c457f861e 0x262e1b88a288edb 0x78a35ec5db0d79 0x176425e41e38bae))))) (q (q (q (q (w 0x6e01a801a897b 0x8ca2a6c5e50a99 0x14ec12142338bba 0xc7e2ee831e8487) (w 0x5a40b3889505f1 0x42e085820a82cf 0xeaa0b4c40b12a1 0x17642fe420b88c6)) (q (w 0x22560f782ea8baf 0x2a6a4a8c1410d35 0x1b624c8c509045e 0xe92488c9911222) (w 0x1d2c17185a7123a 0xb8c48e8246874b 0x1a5a4c9c6f90356 0x7d40f287d71592))) (q (q (w 0x1ea417185b1085a 0x4dc3e7877905ce 0x2cc284899311a2 0x264419a8abb0b9a) (w 0x6bc49f41379222 0x207420688730dca 0xb9c17185b303f6 0xcd436b86db0b4e)) (q (w 0x17a455085cd0166 0x247434d47798dea 0xb8c2d381ab03f6 0x1c1a3d4c74d0e2a) (w 0x73c43984110486 0x1bec17382e30b66 0x2242121c5cd0166 0x80a208c2e30356)))) (q (q (q (w 0xb8c2f484110fa6 0x2cc12181ab032e 0x17342f48aa1045e 0xcd42e680b30f52) (w 0x1c4c0d583a4832f 0xcd42e680b3032e 0xba20cbcabb0ef2 0x1f9c39842438402)) (q (w 0x10464548992874b 0x1de649a88870f8d 0xdca10bc341042d 0x139c5684341805e) (w 0x175c31982f489cf 0x15b450045d781e6 0x29ac4764633883e 0x157419847a981e6))) (q (q (w 0x9dc20c84c28abb 0x10660f7832484ef 0x1bfc0d58ac9097d 0x15b4475815e897f) (w 0x1b5c3bc807f0c66 0x65c48a47d38db6 0x1f4c3ebc30f026e 0xc3c2b047e785b2)) (q (w 0x1f9c37687450e1a 0x12fc39b4561866a 0xcd42b086df097f 0x27544224561867e) (w 0x234a3f3c9cf0cba 0x22461998845866a 0x15861a585611552 0x18cc555838f0dc9))))))) (q (q (q (q (q (q (w 0x1b5c3bc85a700fe 0x2192469c3350db6 0xb643eb48eb80ce 0x23b619f84be8faf) (w 0x23b418787d71479 0x22442b088d3066a 0x65a2b0c56111a6 0x65e16c830f026e)) (q (w 0xd2c02e80b30dd9 0x15843ebc5cd0bee 0xe9620883a48ac3 0x1f4c1c7887907b5) (w 0x1de403f86331556 0x104636b86db0b4e 0x1de600580030dc9 0x104619a84110fad))) (q (q (w 0x4dc0cb830f0749 0xcd420887d7061e 0xccc20887d7108a 0x65e2aa85a0826f) (w 0xb8c0fd8a4b0dc9 0x1b5c17385b30b4e 0xccc19a86dd0db6 0xe961a5822f064a)) (q (w 0x104636d81ef14f9 0x235c27982930ca1 0xa4e1be853b0936 0x21e3f3808707ad) (w 0x227c14988d708fe 0x1ba4371853b06fa 0x122c2e685fd0bfe 0x159423c87c68527)))) (q (q (q (w 0x1b9c21285550b3a 0x7bc17585b70526 0x1b6c2478573057e 0x1b7420885ff0bfa) (w 0xcd436b86d90972 0x1b7c1d283330b9a 0xcd425f42938fae 0x3e41b689b0874b)) (q (w 0x20c1aa40f98b9a 0x18a451783d70c96 0x20e0c3849b093a 0x22742e685fd010e) (w 0x17fc1be889f08fe 0x21e2e685fd0916 0x169c48e8a230d0d 0xf5e383873f0356))) (q (q (w 0x1c54208c1ab12f9 0x25f42b38636897f 0x15dc0ed85af148e 0x10b424e808309b6) (w 0x17fc24785fd0916 0x4a407c808707ae 0x12e42e6853d030e 0x20c208870e8107)) (q (w 0x17fc24784bf097a 0x3e404383d708d2 0x173429e81870252 0xe9429e889d0972) (w 0x20e14987d7066a 0x3e639184110df1 0x4a63ac831b0f9d 0x95418d82bf0e69))))) (q (q (q (q (w 0x20dc10381cf04ae 0xf3c1ce837b0a2a 0x11a42aa80670f72 0x136446b80f90252) (w 0x1bea094c5cd0666 0x155418d87ef10ca 0x3e40c3c84500ce 0x123c094808707ae)) (q (w 0xccc2e684b90bfe 0x3e61998186810f 0x6ac2d3891d11e1 0xf5c07c87190df2) (w 0x1f5c19a80870a76 0x158409b80830526 0x1d9c1d387608107 0x24745118696810f))) (q (q (w 0x1c4c0d5874b0b4e 0x20c3eb86f3066a 0xc6c2aa88ea8107 0x247451186b481f3) (w 0x4de3a281298b4e 0x1bb419a870d0356 0x2aa2041c0830fae 0x20c0c3c34b0f5e)) (q (w 0xa4e52a84fe84af 0x249a1d2c2310c89 0x1d1c2168a490382 0xd4c0858641023e) (w 0x28c434783250552 0x7b455d86490472 0x17f447e81cf0402 0x8bc2e6834b0226)))) (q (q (q (w 0x23843a0873b0df6 0x23f2085c0530a82 0x42c1a68649039e 0x2682085c8e10e7e) (w 0x153c2738507071a 0x17cc49189a08383 0x8043478a4b0b7e 0x171c1c188870382)) (q (w 0x42c2a788e10df6 0x158c44389a08217 0x238437d810b0ad2 0x7dc175410b866a) (w 0x42c47085c70e32 0x27a424584708217 0x5520e0c5cd139e 0x1e4299813f033e))) (q (q (w 0x1bf42d3884d0d7e 0x42c46680b30666 0x702085c3350b9a 0x17f42ff8a9f0aea) (w 0x102c4a541c18b9a 0x1e414382b30ade 0x1aac059884d0d7e 0x1dc21c1c5cd0b4e)) (q (w 0xe0c1e7c5650ada 0x50c2b787428707 0x224c0ae819f0816 0xe0c10280790d56) (w 0x2cc19986fd0b4e 0x233408585cd045e 0x164442686be840b 0x1bf41e785a7057e)))))) (q (q (q (q (q (w 0x81443d8333119a 0x7ec5014205866a 0x213a1c1c00300f2 0x1184154857512ca) (w 0x89417f823710a6 0x28c405082a3040e 0xa0c0e7832500e6 0x16e419482eb05ce)) (q (w 0x123c117834b0b66 0x17342fe85730bfe 0x5a43c24329827e 0xca419683cf84ba) (w 0x15bc1bb83db07ca 0x4fc1c1836906ea 0x13da194c5a70282 0x227c4c5867b120e))) (q (q (w 0x273c22083d788fe 0xda407080d50bfa 0xe0c34b848b0a7a 0x5042d38205027e) (w 0xe0c33485cd0216 0x169c102813f0282 0xf1c264859e8823 0xf5c1be8687084a)) (q (w 0xda4152853d0916 0x27841aa83750d2e 0x6041c2839b00d2 0x3140ac807f00e6) (w 0x2cc089841102ba 0x273c11785a70216 0x3542e685fd0ae6 0x9c4175439b81c2)))) (q (q (q (w 0x57419885b70823 0xe6c0a185f508f2 0x17342ff848f040a 0xca60a183288737) (w 0x2b0431985490731 0xf64194847187d2 0x1a5c34d853d0916 0x50c09f81410706)) (q (w 0x17f42b985a70166 0x15bc14143298b9a 0x56c0d7819f0f0a 0x14fc2a48686897b) (w 0x9fc2dc81cf0a42 0xc9225fc3750662 0xb94295817f05fe 0x102c20685b30b72))) (q (q (w 0xdd412e878504e2 0x5fe03985a706f2 0x5fc25f87a70add 0x8bc2d38379097a) (w 0x1a6c1ec8471018a 0x238c06285a70d2e 0xdd4020852a82ff 0x16f421d837710a6)) (q (w 0x5fc23c85c30b6e 0x27040e08329018a 0x17f424785730736 0x2cc1a581130bfe) (w 0x169c102810b0b9a 0x9c4136894082ff 0x706195815d02b2 0xf1c18484631521))))) (q (q (q (q (w 0x8dc3438207084a 0x73c2dc80690c92 0xa0c13f832d00e6 0x44c1b9856f079e) (w 0x5041ba813f045e 0x9c62d388870382 0xbac34d81cf106d 0x18cc2d885e906f6)) (q (w 0xfc02083e90612 0x1c1429e893504e2 0x4fc0a083830d2e 0xcfc1a688870382) (w 0x42c2e680b302fe 0x7020bfc5a7040a 0x7062e680b3110e 0x206413083e90f09))) (q (q (w 0x1a4453e82bf04fe 0x4fc0a08383048e 0x8140bf81c10286 0x9d444d417f8b4e) (w 0x2cc443832b07d2 0x13ac17541c18b9a 0x354065427184f6 0x136c26c898b0fce)) (q (w 0x32e4e785ab0b52 0x110420584291011 0x2bc4279825d0f0a 0xd0c1a782710196) (w 0x8142e680b30972 0xda4085880f027a 0x5042d380090cd2 0x15b40a183e90ade)))) (w 0x65c13f0aca 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163423802697231364241838096388),(2,783715956098834576),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,1724197950976484900374946167070729),(17,3837377660033761067016),(18,55617339742085306919870537),(20,125358017388681),(22,13423386765),(42,9740205143287027277828),(43,62870636594534725597626501),(46,1144037463540572278),(47,788225053888381068),(49,7969822195093433688209),(50,905319193217540233),(52,756688309946753156),(53,70125077104573321095487640),(54,118210453495961),(65,125352848924696),(67,7416487432919978786868),(70,14942214005766452543494),(73,14362935495),(74,100067035119783),(78,468429890140839956),(79,828762947891454104),(80,95668115996806),(89,1008876143438897217),(92,8560118005452542083217),(94,1153052362330144913),(98,95118293155973),(99,4353895523839958990921),(100,1582206226354241226135316910358532),(101,21650422231146755169685050620178024110344158519300),(108,184665178854596613),(118,3837377677625947004933),(123,67103352950425198752112787),(124,905323042515001497),(125,14462634679850527547410),(126,53199119357142800555049013),(133,1031394139360993305),(135,819742003801809042),(136,963857191877664914),(148,95118494507092),(151,3800484190580187258921),(155,10738704468),(176,328785314866995220),(178,477897147441575265350059556917),(179,4686004453566807531547),(180,8301818554622753775750),(191,584359990377247465495274422297),(195,125904282460184),(196,184663529318678545),(197,3579051196402905620505),(198,118477608307068424572575750),(201,743151119899574340),(202,1582186419313723367543556622385158),(203,9445804936813304217769),(204,1947304459941199242945950717706246),(205,8449514104402369257605),(224,4807510493665431529389555175825473),(228,16778633379),(229,1126035159055098006),(230,127005204226211),(237,3837377684775725506565),(238,869289847180992665),(241,4685936913316762279977),(243,74357461333478982599090322),(258,810717757619839001),(261,1035951623917723847),(262,100617461899411),(266,10847144907794660253730),(267,21103563432003405450352209419974082566),(271,8781690607368437842089),(273,1044962120432017571),(275,46733808017427),(276,619044377067062581987047129240),(277,1035927981128999074),(278,1035927981531652258),(280,125906229469337),(281,495452590638030889),(289,1099004215509295237),(291,99516876472360),(296,455615133428830169469295992983),(299,83571407069208),(311,292185285143130405014497181719),(312,8744571937589174575238),(313,140203706294494),(315,14315110302044345597968),(329,73753182904656193365049544),(333,1076457628526428294),(343,531485236082286662),(344,7121267466302190198918),(346,73753035317157062154821652),(347,97318121750662),(350,6530931123547442233478),(355,974901),(357,128654404575399),(358,106114751643782),(359,18740379566573784135835670),(363,756693258285949060),(378,34088551759894),(382,257510268550921167363929022489),(399,67103352950386161659338793),(416,887299847174111366),(435,1153027619828375712),(436,89070240825411),(439,963840147165290563),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(448,1031430429688012966),(449,8707678449441822711941),(450,981896880563921043),(451,11953868503918762827780),(452,11953940561512800755716),(453,11953940565911115702276),(457,1044961021390069893),(458,125358017413317),(459,1040457421427155113),(460,125357748953220),(464,179226167279687),(465,179227241021511),(466,125906229338152),(468,1040457421293019305),(469,15436677319),(470,15436792007),(480,74357535088955371766227094),(481,382835108740366361),(485,76775201828336747751743524),(487,557125310029617584687664906372),(491,1237832932766316339498524643511730311241187332),(492,15772475565),(493,923326993851793540),(495,12886179893),(496,12886310965),(497,986377388634980484),(498,1058434982672908420),(500,128657491853447),(503,963870386285371420),(504,1747431843080552464),(506,1153052362061488304),(512,69823436044571310682349701),(517,1013405584475791494),(518,1125995025135698054),(519,1013416030708703366),(520,1098977826491949197),(523,436900845800652817),(524,58035265456564122514923672),(526,1062962225491771532),(533,1008921229187940496),(535,99517145063570),(538,134152700993689),(547,99517413531801),(553,16443089059),(554,557138005115976275973899477128),(556,999917878962077846),(559,1013420427614150680),(569,106115020202153),(573,53332622581777),(576,55012508095586242055520310),(584,2150175607069896720337866078683142),(591,12913153249393756520478),(592,12913288357932669026334),(593,1576329145188270110),(599,1153061708313092311),(601,1008928926708973726),(602,1144037465621479582),(603,1144036915530088606),(605,134152566710405),(625,14647192232167689969698),(629,1103477026998820998),(630,8707908163812029923461),(636,100617462063273),(640,8707903660212067082409),(642,1112518865702125732),(643,1062977070777794724),(653,128106528039079),(658,1071984270166769830),(659,609136625549358428175966994597),(660,34088551882774),(665,1031419433027993733),(678,1148518521636069520),(686,137454860198042),(695,97318390186118),(701,4353854987594686193689),(702,463901001746030614),(703,100617461989529),(707,1148547113166889158),(708,9408879927316784357544),(712,8707655931444424056965),(713,463904850170945558),(714,1148524018590261382),(723,11611168925),(733,1112518865903722660),(741,1099004215307894930),(747,574474000999981850562608422937),(768,118479084213250051027828758),(774,140754603065566),(775,62870636635070971071570060),(781,8744680019031288250501),(782,14351864145614343290884),(783,14352044320389790793794),(784,14499438098204019703812),(785,14647012050793696116740),(786,1582191373794258791636246970105860),(787,7121240444705097097350),(788,14794766178158820032578),(789,14610172612439680614406),(790,869292046472691846),(791,15089787958356128956422),(794,14351918195407746891782),(795,14462598659850004201478),(796,14757800630218742456338),(797,14794640053176776130566),(798,3187039),(799,1582191373794258791633498526580740),(800,382828510462550021),(801,3579091706258489786385),(803,468429892288618532),(804,328789163828871193),(807,119860459053203),(809,1053962173263708200),(811,8523265057397478129798),(813,1819489437118480400),(814,14499618272979467206722),(818,3350845),(821,207996898847158477818741964804),(822,3252549),(824,3252551),(825,3285319),(827,1153061707910537414),(828,1794202),(829,14610298737421724516418),(830,1107986675685204131),(831,15053020595190753755202),(832,77078245480477030331277474),(833,89070240825423),(834,869290396399935622),(835,900808995714924616),(839,94568872820868),(841,3837377677628564643910),(842,1144003375592931454),(843,1026909785281298532),(844,729668911339962396),(845,1035916984536039526),(848,963859390498111574),(858,89070240825428),(860,126456052408487),(862,3800452665382795550758),(863,810737003167514676),(864,77378373727306169065906310),(866,864780198695960640),(869,463922444504834121),(882,729666712316706840),(885,7932928714643535429766),(901,1053962173263609884),(910,999917878961954963),(912,423386199433338905),(915,631420150498008126055739801686),(917,9445777926760881848493),(926,797232802361991302),(939,869292046204256390),(942,7563944286425543966854),(950,1144009423846613118),(951,108312365498509),(954,531485236149411907),(956,89070643503128),(958,9371972910221762240575),(960,127005875363990),(965,1099005318040756393),(972,1026915284315185189),(973,9408947490659057287334),(974,128657491853396),(975,981896880564035668),(977,986377389238960260),(980,4353823453050103586841),(981,819750800968704165),(985,62870636635070970534658181),(986,2089130),(995,1053962173263577112),(997,12885696576),(1003,123153825669144),(1005,1148555359436939479),(1014,112710680551569),(1021,4058752127206357917737),(1022,140754602025055),(1023,15435874401),(1024,23575861470592067547824134),(1025,2150158270771006118228631549427716),(1026,1026915284316102803),(1027,1153027619627073705),(1029,1053968771273293926),(1030,127008962420909),(1031,1053967671761666148),(1032,463904850171019305),(1033,1153047961396887585),(1034,140750441783456),(1035,1794195),(1036,8707655931444088512657),(1037,4058752127205888016406),(1038,16778518685),(1039,126457260343401),(1040,1053965472738410592),(1041,9445777926758532939921),(1042,35667370430758769427669033),(1043,122604070289518),(1044,100065961246871),(1045,9076870067985375895718),(1046,2150158270771006118235229424582662),(1047,1004422574141300882),(1048,8449514108801221181593),(1049,833265447134036008),(1050,95668115996756),(1051,56631627382820),(1052,95118293155987),(1053,11879653440),(1054,8523364146487569604777),(1055,47834460618772),(1056,1026930677746671685),(1057,1098979476296245411),(1059,139653010145365),(1060,8560158545546373832840),(1061,11275083816),(1062,11611119763),(1063,1053962173935091798),(1064,140204243271899),(1065,1099004765063135260),(1066,869290396399902854),(1067,30240126828564),(1068,8560118005452407636032),(1069,10537320595),(1070,2023578),(1071,101167351939222),(1072,8523368657784919367830),(1073,140200082071702),(1075,134152566710435),(1076,9003074085041173471428),(1077,17114046611),(1078,1031425481348817032),(1079,1148555359034204353),(1080,8634085144973324542048),(1081,16778649773),(1082,16778535071),(1083,69825498636350),(1086,2007210),(1087,1153061709118447831),(1088,999887088878067862),(1089,1099004215509295273),(1090,1108003718182658195),(1091,1794205),(1092,3837251556495415623705),(1093,106115086336028),(1094,8523395679382683590806),(1095,1148519072331456665),(1097,810743051421196340),(1098,134152566710441),(1099,4706014259377751952948559950749830),(1100,1153045214564901065),(1104,35738288791561),(1105,1582191373794443236556237485244420),(1106,6913040420),(1107,1099007517265797316),(1108,127005942538409),(1109,117660629778485),(1110,1004400035360940166),(1111,311984466314865308045613858822),(1112,1031430429687971993),(1113,9445602257235738886297),(1114,1153027618821578897),(1115,3800358072196287201288),(1116,3800484172986323378212),(1117,64874877435911),(1118,1040457422434017446),(1119,73753035317191153861034117),(1120,328785314464317460),(1121,8707786537483153735837),(1122,382851052867067929),(1123,112711552991389),(1124,73753182900152593737392292),(1125,1098977826491834408),(1126,12081004609),(1127,328785314934104084),(1128,118209782390937),(1130,436901392335159316),(1131,56631627522121),(1132,968375087236694163),(1133,4969764826892707576520761038790681),(1134,1099008066954502308),(1135,9003042556543501631629),(1136,15369412781),(1137,119858378547347),(1138,14362337359),(1139,11601907077885678985046091352431616389455924166681),(1140,2251609940124593074092595107840032),(1143,752158315597078536),(1145,454893802491289620),(1146,8744639491584524615813),(1147,12080283713),(1148,382835107532316680),(1149,139650863104126),(1151,9076622264439532625928),(1152,139650862661685),(1153,3837359656632314044433),(1154,30240126844950),(1156,106115020169380),(1157,18445148064684784037671015988423032857),(1158,869295345141883030),(1159,117655663714311),(1161,70125113957525223174881433),(1163,3763460089245669244944),(1164,531478088451285062),(1165,134705677983913),(1166,10738704531),(1167,131403183644834),(1168,140203236565190),(1169,1099004218328064201),(1170,531472590490353686),(1172,109962438172777),(1173,3837386685926861209608),(1174,1107986675685253289),(1175,9076798002144061104275),(1176,140204243271902),(1177,10469777436),(1178,1925293),(1179,140754602934447),(1180,140750441807905),(1181,1153052360249286801),(1182,77378373718302819108585624),(1185,106114214789273),(1186,973056536625236998775969464324),(1187,463904850171043881),(1188,1026915276597567525),(1190,11745468570),(1191,981896880563912732),(1192,8486231943368093499494),(1193,8523395679932774949014),(1194,1044961020786090153),(1195,106115020128409),(1196,140203706269911),(1197,9408902454662783312048),(1198,140200685994144),(1199,869287647083937937),(1200,2007194),(1201,123708011552928),(1203,123708011552925),(1204,1941739),(1205,1044961020786090148),(1206,12349530247),(1207,8191327264457341984921),(1208,1148555360443678815),(1209,1098977826223366277),(1210,140200014823574),(1211,12282028158),(1212,139648446742593),(1213,1153027619761160345),(1215,3837386668332527419400),(1216,57181383057444),(1217,729668911339962433),(1218,140200686059680),(1219,1013431975909269664),(1220,572010484829167638),(1221,250093812170447533423001124868),(1222,123155771990044),(1223,8781695141208057897161),(1226,64877494984711),(1228,1026943871617933408),(1229,73753035317191153793925252),(1230,1026919682362613907),(1231,9224480048819228442774),(1232,128657491853484),(1233,999917878961684551),(1234,1053962173263904832),(1235,1053962173263806516),(1236,382836206641291283),(1237,12961311734124079252163651856108781572),(1238,436871705521192977),(1240,463926291654434857),(1241,87421711753356),(1243,463926292661215268),(1244,1053962173263822902),(1245,12080390196),(1246,54429986775078),(1247,609136625549358389137397964882),(1248,1677885447),(1250,1035951066443325469),(1251,126455314186407),(1252,101167217877125),(1253,738667313830600773),(1255,8523792463),(1257,292768063391211537),(1259,9224480048819295674536),(1260,3837233542096906035205),(1261,6510207008),(1262,75566940622965967837773956),(1263,134153372098741),(1264,2147688455),(1265,4353900032386247475235),(1266,3837251552646923583513),(1267,468400752277372933),(1269,283744370790965268),(1270,1098984424232886436),(1271,57181382975523),(1272,118479416146543790589607942),(1273,100067638698036),(1274,1153045214564786336),(1275,51682885672982),(1276,1153045214564819104),(1277,1107991623487627430),(1278,1148524020133961894),(1279,609121811521793427190948503560),(1285,247607957051727731906119254020),(1286,19607695129203419520865495694713159684),(1287,564532698138107373520033136656),(1289,9003074084491283210404),(1290,100063477383175),(1291,31433584114150981452881941),(1292,3837283095438648746009),(1293,436879402505281544),(1294,220690126978818056),(1296,125906430894253),(1297,95118494507141),(1298,257510570782376071020819980296),(1299,58337054090504974547550261),(1302,58830852235332),(1304,499956736397221924),(1305,531478637804142611),(1306,7084369478953727197336),(1308,8707732492637753811089),(1312,69826371133527),(1313,69825297129527),(1314,3837386668332997222408),(1315,14499438109751106387972),(1317,16778502291),(1318,454892702778163205),(1319,212947450041573385342862540804),(1321,4058752127208035762198),(1324,62871706564247692854304901),(1326,531476438915391558),(1328,6161744005855139651654),(1329,21103644591356310488466182758950109190),(1330,14610298741270015213634),(1331,973056536625205464232729034756),(1332,118780098020886115820675078),(1334,1582191373794627758048966672064521),(1336,53332622319625),(1337,140754603163879),(1339,69823915659915026832359586),(1342,923333042709495965),(1344,572022030170857527),(1346,57181383319620),(1347,468429892288544788),(1348,140200686059696),(1350,134153372082329),(1352,117658147291287),(1355,1153061709118619823),(1356,10469670977),(1361,7785341243557791547526),(1362,140754603131118),(1363,105563317248024),(1366,999917328065290387),(1367,1144042962843959422),(1368,2023594),(1369,137454725472410),(1373,15369437365),(1374,1107986675685073043),(1377,3837359656632313913361),(1378,1107991623487398038),(1379,119988322805682997972582406),(1381,87971467501701),(1382,106113409360005),(1387,16779141295),(1388,1925295),(1389,134155788001413),(1391,436871705521209361),(1394,10738720925),(1395,55531042054164),(1396,12349513765),(1397,140204242903215),(1398,468429890140798996),(1400,53199119402182096639008866),(1403,126456723570790),(1404,125355600715860),(1406,531454995149824019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60426d84d911d1 0xda41e7815f15e2 0x32c2fe82710b4e 0xfa429e80ed0ade) (w 0x4fc0a08009101e 0x11fc24581c10286 0x81408585cd0166 0xbaa065c56d0aca)) (q (w 0x9d40e0c3310b66 0x5741028839048e 0x9d443e82ea84e3 0x9ec1e7827c84f7) (w 0x241f4856f048e 0x9c40a1813f0282 0x5fc2b2856d0196 0x32e2e682050166))) (q (q (w 0x1a6412f81e90381 0x7062f98ab282ff 0x704138c6790e15 0x9ee4b082ea8383) (w 0x104217fc20503f6 0xca6197832b0b66 0x262c2794331840a 0xdec1ff434388fe)) (q (w 0x5fc06083310686 0x2cc0e0841f05fe 0x122c34f8709040a 0x42c389853d01da) (w 0x114c175417f8b9a 0x253a0e0c69903d2 0x16cc43980a1028e 0xc038807d05d6)))) (q (q (q (w 0xe3c38342ff83f6 0x8ec02280530062 0x16c41928309040e 0x8bc08982eb05c6) (w 0x5e40a3870b03f6 0xa1c13082a50ade 0xc0fd82ff050a 0x1c4c29e82050696)) (q (w 0x1c520bcc17f0216 0xb9c1928781114a 0x8bc1a5832d0b66 0x28412e827f039e) (w 0x2c2b7864f00ee 0x9841ff870a8663 0x1c1c21283310506 0xd0c2b7837b06fa))) (q (q (w 0x30406681450292 0x5fc0bc81c10016 0x2cc089853d01da 0x122c34f8709040a) (w 0x1734065810b0e26 0x7bc19482868183 0x5e637c82bf040a 0x1f405081470e15)) (q (w 0x1c2a038c00300e2 0x5140a480a100ee 0x5e403881c10016 0xa1c13f825d04c2) (w 0x30437c81ef057e 0x9c203ec0cb040a 0x1a62060c5650ada 0xdec47a41798392))))) (q (q (q (q (w 0x298c4ff8a2d008a 0x5fe29e834d069e 0x7061eb80d5150d 0xdf4018805b0e0d) (w 0x5fc2fe81c106f6 0xbac17185b1064a 0x1c0c384834b0226 0x7ec23f848b0d3e)) (q (w 0x14f4076822f040a 0x28c2e6810b0e26 0xbfc13e825d0142 0x5e4001856f03f6) (w 0x51c10285f50292 0x15942b6870b0182 0x17d413a832c80b7 0x5fe2b2856d0e16))) (q (q (w 0x1c5446d888d0e1d 0x6041ca88e70aaa 0x10a402c87b311ea 0x5fc13e825d0142) (w 0x20a419f8a430bfa 0xbac171830d0dfe 0x1c242e680b30972 0x11d4381810b0e26)) (q (w 0xc2b781fb08ee 0x8142fa814902f2 0x1c2c06081470226 0x16c37c85650ada) (w 0xcaa02dc0cb00fa 0x81413d8203038e 0x9ea03ec10b045e 0x81403e815d0056)))) (q (q (q (w 0x92420f859c8057 0x17cc17389a1049e 0xcac197891f0b66 0x9ec123881703ca) (w 0x2b9c39f407d8e32 0x1f405940c18e96 0x16c2e6802b040a 0x1f62f9855c8057)) (q (w 0x1f42b883fd02b9 0xae02d810b0056 0x1a3c03ec2670659 0x2b5c05040cb8be6) (w 0x17cc065800300de 0x3541a1406f9342 0x2a4422a88410182 0xc9429e80ed0612))) (q (q (w 0x79412381c500d2 0x16cc2dc82eb05ce 0x2cc1a58113065a 0x122c35289cf040a) (w 0x1a3c2e6810b0e96 0x1ec347800504c6 0x1bc20f83fb00ea 0x50c2e680b302a6)) (q (w 0x1f2037c141027e 0x102c0af407d8be6 0x1734059832d04ca 0x1f434780030be6) (w 0xd0a060c06f0282 0x3a408d80d50882 0xc9429e80ed0612 0xb9c0f28247038a)))))) (q (q (q (q (q (w 0xcb42d985b905d6 0x273c102834b0226 0x102c13185cd0916 0x5042e680b3001a) (w 0x604085874b0d4a 0xc41c7873e8197 0x16c44ff804500a6 0x229410b414985d6)) (q (w 0x8dc11e804d13de 0xd3439b8149039e 0x52629e86a5067e 0x35402289cb0685) (w 0xc24074811b023e 0x57600b82eb0b62 0x14f40e788a51215 0xc94165815c82f3))) (q (q (w 0xbac17185b3065a 0x5242fe835502f2 0xd2c08987190a7a 0x1cec35289cf040a) (w 0x1734085874b0916 0x290c47385fc8293 0xc343a68737067e 0x7d417582e31236)) (q (w 0x273c10284b90292 0x2cc085874b0e76 0xc20581810b9a 0x26840af80cb0d1e) (w 0x50c059806f0182 0x16c01585cd0282 0xae19a805b0df6 0x1c3a02dc98b09ed)))) (q (q (q (w 0x1c5c38887150fb6 0x1a8c2f8840c80df 0x30637c87330e32 0x17c4065c61310fd) (w 0x1d3c3a487470217 0x57624787208293 0x5e62d281c305f5 0x17c43a7876d0e2d)) (q (w 0x1e94363882c82ff 0x70e2e38ada8383 0x1a3a102c8c70e4d 0x17940e580a11596) (w 0x4fc525873712ee 0x184c30441cb865e 0x25d418689c70b02 0x12439f421790c6))) (q (q (w 0x188c53484630242 0x10843158637099a 0x340de80a10146 0xa7c2af891f1342) (w 0x1d1c2f184a90c22 0x1264f087490e76 0x9841028a230029 0xcb44d480490392)) (q (w 0x292c44382ed027a 0x9ca024c32f027e 0x28c3154205923e 0x6f413180050c46) (w 0x26a408d80e1040a 0x1a9439d89f7091e 0xcbc09e832d0e92 0x5e42d7423d81e6))))) (q (q (q (q (w 0x18dc3118179948e 0x231c1f442498c56 0x38412480a30142 0x243c227811b06da) (w 0x4fc443813d1352 0x3cc2168445065e 0x8f412e82610bbe 0xd3c19d833d0092)) (q (w 0x342054049865a 0x12a4308829f123e 0x8f63a487470bc6 0x12a443f84c908b1) (w 0x102c00180430d42 0x2dc30d8818849f 0x20840dd873d03f6 0x93c0ddc6cd002a))) (q (q (w 0x8f40e4826104ba 0x292c443832d0696 0x8f61978153027e 0x81400682630141) (w 0x1d240d789f7091e 0x20a411e813f065a 0x91c53e424f865e 0x384124804d0182)) (q (w 0xfa44d4811b023e 0x6bc20580330d6e 0xcec09e8335069e 0x10b45258887067a) (w 0x93c196825d04c2 0x20a411e80f30bbe 0x124089802b05da 0x98412e81bb065e)))) (q (q (q (w 0x8f4079824f0392 0x292c09f804902a6 0x20a4196834b110e 0xce089832f05da) (w 0x1c1c0a3838f0e15 0x11402780a10062 0x26a4124811f0146 0xc00b81fb00e2)) (q (w 0xcec09e834f0d32 0x72434f8703067a 0x1c3c079842d07de 0xcb4130825d0196) (w 0xcbc17686fb0e22 0x128200bc3350066 0x18ec34689f708fe 0x2c0a280a10146))) (q (q (w 0x32c38780f3002e 0x1a7c37d871104ba 0xac19d833d0066 0x5e196832f066a) (w 0x25d414e840b0395 0x25dc0a484451522 0xce196832f0e6e 0x126357840b0901)) (q (w 0x1244bb81690819 0x44c01981c904ba 0x1c6525832d0056 0x14c018838f0f79) (w 0x1cb44cc89ff008a 0x23840fd82e3061a 0x179400a882100e6 0x724130825d0142))))))) (q (q (q (q (q (q (w 0x1c43a486cd0ef6 0xcbc4438a4b027e 0x2a4410b4071865a 0x1bfc38885e50196) (w 0xd34089801700e2 0xcb41978335069e 0x2abc20588c6802f 0x1c5c130825d110e)) (q (w 0x5c36a87f30e9e 0x5e19a802b065a 0x50417581fb07b5 0x102c2d3825d0656) (w 0x1fcc3a78717155e 0x17cc2fa817f0daa 0xac00b85b30be2 0xbaa00bc483066a))) (q (q (w 0xe0a038c2e70832 0x1fb405040c18ada 0x98c13380130816 0x4f623a882e8197) (w 0x1f220a3c5d114b9 0x101420381470216 0x276a085c02b0fb2 0x5c08587cd0322)) (q (w 0x42e52e87c8802f 0x1f240e04149880a 0x144c1da83a082ff 0x102c44941918a32) (w 0x58e0b189ea8377 0x20620e0c4070291 0x1afc211856d14b2 0x50c0a089a7058a)))) (q (q (q (w 0x1bf449a840d0b4e 0xcd446687b5065e 0x520e5c0170d56 0x15b452588c314b2) (w 0x1b342d382c50eba 0x72a03ac0750846 0x11d425941cb8666 0x17c40e5421782f6)) (q (w 0xac1a5801711f6 0x27d423684ce802f 0x8f652589dc8397 0x1ea2124c4b10c15) (w 0x82c22d424f8bbe 0x11841e083aa8417 0x16c4105846084c7 0x2a5c050420b8b6e))) (q (q (w 0x1fd42e3876684cb 0x64e0c982ea84cf 0xc602c81f10061 0x16637c88cb0e31) (w 0x97409f82bd0b21 0x292c196832f07b6 0x3434742718b4e 0xafc139c00b0006)) (q (w 0xa7c3084275856e 0x292c217427b865a 0xbb4019429d85d6 0xd2c17383250067) (w 0xa7e01581130972 0x1044ba832505cd 0xade1a58113007e 0x26e442980f30b25))))) (q (q (q (q (w 0x178c2f285e1109e 0xf8c4ee83db07ca 0x12ec4268059056e 0x5c14e829f0b4e) (w 0x120c3a44059829a 0xc944bb823c853b 0xd2c089889505ce 0xa7425d85a70056)) (q (w 0x8f42f28070847b 0xd2c0898059053a 0x1aac12e81ba80b3 0x1c602c88cd065a) (w 0x1d8a0ddc6590555 0x16602c80710906 0x123c25487210e8d 0x816102832c80e3))) (q (q (w 0x8f62d886810659 0x24419688870195 0x9ec2058205000a 0x1642d8873700e2) (w 0x12a411e400584e6 0x2074525867d0222 0x44c002830d10c6 0x282038c0590b62)) (q (w 0x29f41f4409182d2 0x4fc12e82610122 0x7bc197832d110e 0x12a4105407180e2) (w 0x44c01980048123 0x2832002c4b90056 0x14f407689d31302 0x91c34b868306d2)))) (q (q (q (w 0x174c51a81cf03f6 0x44c196825d0092 0x169c2e380170696 0x16043044033909a) (w 0x13ac0af40498452 0xcc43989770816 0x1640158071000a 0x9c2019c29d000b)) (q (w 0x28403c803107f2 0x169c36680151042 0xcbc09f88871496 0x120c196826104ba) (w 0x28d2018c033000a 0x292c241801503f6 0xc42d3834b0226 0x2082018c0050066))) (q (q (w 0x24d440e848300ea 0x25dc443829d081a 0x1600280310056 0x13ac52585330d7d) (w 0x1aac2e485a7103a 0x1602c8005119a 0xc600b89d31419 0x2602002c3330009)) (q (w 0x291a000c2d30002 0x16b43378443003a 0xa2c4de82f70322 0x1c0c0378801051e) (w 0x3bc07987090d3e 0xac090811b1142 0xd5411784b90ba6 0x242019c335002e)))))) (q (q (q (q (q (w 0x3a4079870f0fb6 0xa2c45081ba80b3 0x16417a811f128a 0xbac1aa869f0e06) (w 0x174c00b803301c2 0x1bf437d81ef045e 0x21fc3874033866a 0x16630986ff01e6)) (q (w 0x14b42a880010e25 0x1142218255003a 0x47410385ad05aa 0xafc02c82f505f2) (w 0x1bfc2e9869f0e06 0x1bf437d81ef045e 0x236a000c335002e 0x84c38a806f0a96))) (q (q (w 0xbac4a282f5031a 0xcc00080e1022a 0x1c0c00b802b03de 0x1bec37e87090d3e) (w 0x12e419a86ff0ba6 0xa9c45182ce8003 0xbf200ec9d306aa 0x740c183530c4a)) (q (w 0x3b401882d505a6 0x28844e987130a7a 0xd2c08983250df2 0x174c3848703002e) (w 0x44c640178dfe 0xcd437d86fd002e 0x184c43f80488003 0x13e408981c90bca)))) (q (q (q (w 0x44c683350df6 0x141ef83350dfa 0x1db2000c5f10696 0x12ec2d9840d035e) (w 0x169c36a884d0d2a 0xac000874f108e 0x23ec000802b12f2 0x601580010696)) (q (w 0x1452002c5690b45 0x5e2e8839f0a6a 0x14aa00ec1c50605 0x1caa015c5e10b02) (w 0x17843cd40318aa2 0x12618688828067 0xa0a02cc94d0d09 0x193a037c2610c4e))) (q (q (w 0x16cc4394071910e 0xbec14a8a6c80eb 0x24610885930466 0x994305817b065d) (w 0x44629c88888197 0x2a920b4c1cf10b1 0xccc35541838b02 0x12c1dd418d8d66)) (q (w 0x20b431b84150c42 0x154c27641919206 0x71602988f88377 0x1b12102c4e51191) (w 0x57c0ac80790282 0x642105c3e10b4e 0x26f417d829501ea 0x125c2d584e109be))))) (q (q (q (q (w 0x1af400b89190a2e 0x15042e88211073e 0x122c1be83428323 0x158c2b480088427) (w 0x17d42f9880a8453 0x99602c815a847b 0x9c60fd81e90d35 0x7964b981e50d35)) (q (w 0x2af213dc1f50d35 0xcd43ca428b861e 0xb8c138874c853b 0x43f142718516) (w 0x2aea14fc6f50517 0x1e5404186f5061e 0xa2e3ca828b0ff2 0xc3c14585e504e1))) (q (q (w 0x1e543f180010dea 0xb8a145c9df04e3 0x275a155c2710616 0xaac00e869b03ea) (w 0x17ac14585b3110a 0x277a0fac2710616 0x9c418589d70b62 0x3fc0f2857e8517)) (q (w 0xc0c180809f0b62 0xa2c138832f0616 0x3fc13d857e83cb 0x277c2d883051522) (w 0xcbc14581e50432 0x79613881f50616 0x9c40f285b313bd 0x9ac14b826883cb)))) (q (q (q (w 0x86630c87f083eb 0x9a61ae82c30e99 0x99e16c826705cd 0x1822135c2b906bd) (w 0x103c4e242718bc6 0x1b4c0e989ab0512 0x3b40c087d50f62 0x37429e81e50efe)) (q (w 0xd7c242821883a7 0x18fc0e98237054a 0x1ec406e81890236 0x3b413481810faa) (w 0x1cc40f2877f0a7a 0x1d434241898fc6 0x1b4c0c4871505ce 0x2a320c4c74d04d2))) (q (q (w 0x62437a885500ea 0x62613486d30e9a 0x99c0c484730e99 0x74e2f8886e8313) (w 0x1f040298813023d 0xc6437a83170e62 0x37438a42198312 0xd8c0c081b10242)) (q (w 0x864179823b054a 0x1bd43e0881f00a6 0x186418b87310632 0x8660c481e50efe) (w 0x604133c9630e99 0xb32134c0dd0242 0x18641b184d30956 0x1c5213dc463084a)))))))) (q (q (q (q (q (q (q (w 0x86413d81b1091a 0x1f8a10cc7e30da6 0x22643e0805304d2 0x1bd413381b10e2a) (w 0x186418b87310632 0x174c10c85ff091e 0x74c3fc81e50efe 0x27dc3f141d38312)) (q (w 0xcbc11e89f9091e 0x6c41b182cd027e 0x1fac07986190da6 0x1dfc18c86f503a6) (w 0x1f8a0c4c18903ca 0x6260c48715091a 0x6260c487ff0fe1 0x104c2cb89390985))) (q (q (w 0x166c2cf860d091e 0x74e1b186850b0a 0x98409f80c11015 0xcb419788870d36) (w 0x2cc3fc85f110d6 0x12e40f2877f0ba6 0xcd438a874d0b4e 0x2ce3f181890f2a)) (q (w 0x1e520f2c1890539 0x15a10cc189053e 0x184c0658429058a 0x20c34d87f900f2) (w 0x169c42685b10b66 0x6ac3a6885311c2 0x79438a82190226 0x1e5436980b30fe2)))) (q (q (q (w 0xd2c57b80578312 0x185416181d28167 0x9740a982828197 0x15320c4c68500b2) (w 0x1a120e9c615116a 0x25420f2c36104d6 0x8662d381591446 0x49e42a81271219)) (q (w 0x2b9a11ec0a50775 0x6c410c426781c6 0x15c3b383370e2a 0x43ca87ff0fe2) (w 0x9a63f1874d0dea 0xcba135c2c906c5 0xcb2007c00f027a 0x1824305800f123e))) (q (q (w 0x6dc10c400f8be2 0x1fc413480b30f2a 0xcdc3a687150ffe 0x20d202bc0570ece) (w 0xc00580150906 0x25c0478099001a 0xc4c187818c8167 0x20d209ec96d0d3a)) (q (w 0xc00586c50002 0x26404b808f001a 0x104c4c34219827a 0x6c41cf80530776) (w 0x1aec30c89f484d3 0x14dc364813d04d2 0x15c4b683110d46 0x221c25b81b10bd2))))) (q (q (q (q (w 0x17ac01f804112ea 0x25c05986af0432 0x9a619b8698827b 0x86418586ab027a) (w 0x34001800b12da 0x10401f83090d5e 0x198419c413d8d5e 0x293210cc2d30c46)) (q (w 0x63c321427b81be 0x182c2c786108517 0xd841648322852f 0x14c4bf429d86c6) (w 0x8dc0538238853f 0x1aac18c81308557 0xade0d4803d007e 0x123c22281cb0165))) (q (q (w 0x4f400687790e42 0xb6415b81b10c32 0x2c006848d0d32 0x260a0e5c0b30006) (w 0x34001800b08be 0x1ff428b42b78002 0x15c1cf86cb0422 0x4f402186131242)) (q (w 0x4f42e982b70d76 0x6ac098831b0d46 0x1a6401e803f0166 0x1a5436280010d3a) (w 0xae600680030016 0xac26b85b50325 0x1b441be812f0da6 0x1aec02180410572)))) (q (q (q (w 0x4c418d86a3056e 0xf401f80b30356 0x1a7409e83350d32 0x1a540e586c50002) (w 0xae00680030016 0x404188e104e5 0x4c418d89290056 0xadc19a86990356)) (q (w 0x1a74059803d007e 0xc0e586c50002 0x1a9a015c00d0016 0x3434c81b112c6) (w 0x123405980030016 0x2a0436a403d8d66 0x119422c848f0952 0x1b2401e80010d3a))) (q (q (w 0x174c021803f0056 0x25c41a80b3027a 0x1aca015c08f0132 0x9a435380b312ce) (w 0x1aac00680030016 0xac0c640038056 0x9c2001c0030696 0x150c02b400b8be2)) (q (w 0xae28483aa801b 0xeb201ec5090455 0x139402b403f8a12 0x10e28e80568083) (w 0x15a047c58100ad 0x148c02b40978a42 0x2ce29280568133 0x1ae2097c5090459)))))) (q (q (q (q (q (w 0x152402b413d8a12 0x64e2a28056831b 0x155a0e5c5e900ad 0x151c02b422b8a12) (w 0x9a62a58056845b 0x15a138c5e700ad 0x88402b42738bc2 0xade2c180568443)) (q (w 0x15a15cc3a700ad 0x147c02b421b8436 0x8961128056857b 0x15a165c86100ad) (w 0x140402b42cf917a 0xbf6284881e85e7 0x15a10fc21f00ad 0x161c02b42ff9236))) (q (q (w 0xc964ad8056861b 0x15a194ca1300ad 0x26fc02b43318cae 0xd56490805686a7) (w 0x15a1b4ca7300ad 0x29dc02b437991ba 0xe3e33b80568707 0x15a1cdc98f00ad)) (q (w 0x203402b4397872e 0x79e0f38056874f 0x15a0e6c1cd00ad 0x20f402b43ab87b2) (w 0xed64a98056875b 0x15a1ddc509138d 0x88c02b43c18802 0xf3e2c480568447)))) (q (q (q (w 0x15a1ebc86900ad 0x20ac02b43d98f16 0xf96293805687c7 0x275a1f4c509133d) (w 0xea402b43ef8a12 0xfee45480568753 0x98a200c5d700ad 0xcc02b42638a12)) (q (w 0x81610280568067 0x1ad202bc18300ad 0x222c3b541838002 0x10361d089e28817) (w 0x22b2050c0030141 0xc44b440f8006 0xb3600182cc8823 0x15ba14dc0030535))) (q (q (w 0xc2ca44158006 0x3f600180fc8833 0xf6a158c0030561 0xc31343db8006) (w 0xdde00183768843 0x18b21b9c00306e5 0xc3d1442f8006 0xcc6001833088a7)) (q (w 0x1b0222ac0030d09 0xc375445f8006 0x11de0018aa288e3 0x1d5a23cc0030e79) (w 0xc3ae44818006 0x12f600188548963 0xd020b2c00302c9 0xc02c43418006))))) (q (q (q (q (w 0x1be001806e80b3 0x32a132c00304c9 0xc0c440cb8006 0x79600181e48313) (w 0x289a093c003024d 0x21d41ae40038006 0x68421744bf8142 0x322264c36706be)) (q (w 0x22e4011828d014e 0xb1c17d894702d6 0x282011c21105a2 0xd8414c81750176) (w 0x89c073898a814f 0x32608180a08177 0xcb426bc25d0141 0x139e081830089cb))) (q (q (w 0x4e2275c31d0902 0x92405044ed897a 0x90e18782428493 0xd7c27bc1a10599) (w 0x9b409f826489f3 0xca132c421085e 0x244a019c00d0082 0xc441fd4501863a)) (q (w 0x142622a841887f7 0x24a198c1b30661 0x6cc03144af895e 0x6ce2a988be80c7) (w 0x18545758509001d 0x142657488a4801f 0x1642b6856510e1 0x217a0c4c7490312)))) (q (q (q (w 0x922289c17502e6 0x94448642498bde 0x2a22128c4bd043a 0x1f7a28cc2c30632) (w 0x50400a451d891a 0x1fc461815503f6 0x5563a485a70ada 0x169c03c80710029)) (q (w 0x1d8c0aa815f0e92 0x1c443ef81890006 0x1d2428e87910586 0x1c63ef86f10002) (w 0x190446780d50425 0x1f5c0d4800282ab 0x1f7c3a487f300ba 0x1c4089851d0e22))) (q (q (w 0x4fc060882080bb 0xcbc4438935002a 0x17c43a485a710d6 0xb0c18c835c802b) (w 0x30638881a90e92 0x1d8c163895d00b9 0x1d2416181a90182 0x176038851d0e22)) (q (w 0x1fcc19980150ec5 0x1743c881130fae 0x56038851d0e22 0x9f202ec45f06cd) (w 0xec44d840718842 0xb740f040c1916e 0x20da0c4c61d0c9a 0x9cc02b40c18182))))))) (q (q (q (q (q (q (w 0x276c2438a6480af 0x101420485108427 0x108624187c48763 0x273a22fc2c90a01) (w 0x6c420c4501858e 0x1c2228ec3330f12 0x14043ec851d066e 0x140421080148a03)) (q (w 0x100c29886928a03 0x150450c451d880a 0x14864e787d88a3f 0xdec2028403076d) (w 0x4400486828a47 0x2c10b45258026 0x24dc2f8832f0b0a 0x10640d8861508aa))) (q (q (w 0x6c60d880148017 0x5210bc6170029 0x6bc00a44198c32 0x6ae0d58014835f) (w 0x52293c6130029 0x107c00a441b8836 0x12a62548014883f 0x52253c4a70029)) (q (w 0x12ac00a44ad895a 0x109621280148957 0x52213c4270029 0x10a400a44c7898e) (w 0x11a623480148853 0x52231c4630029 0x131400a446588ca 0x6de0db8014898b)))) (q (q (q (w 0x52252c4a50029 0x68c00a41a5834a 0x67e0cf80148347 0x520dcc1b90029) (w 0x135400a41b5836a 0x132e265801489ab 0x52267c4cf0029 0x133400a44d189a2)) (q (w 0x562698014899b 0x12d2259c4b90965 0x12e421544b58972 0x11be25c846e8857) (w 0x2552235c4b908d5 0x185449b44b98aa2 0x14ae188836089a7 0x117a031c31d00c5))) (q (q (w 0x176c063445f8aaa 0x13e618984f8818f 0x59a128c31d04a1 0x14e414f41678bb2) (w 0x5961a58164853f 0x92001c34b0005 0x177404840258baa 0x11a40db84d48123)) (q (w 0xb3415b85a08a63 0x10140a345338142 0x14ec3494539880e 0x150e20284030a7f) (w 0x15163c480010dd1 0x151e17289ed061e 0x14bc26c85cf0761 0x152e2e689ce8a93))))) (q (q (q (q (w 0x1f622a6c1ed0d05 0x100c28f454b8a96 0x13641d84557880a 0x157625485208763) (w 0x14822afc52f0761 0x1ba22b0c4210a4e 0x85c3c4800111a2 0x174c3ec817f0ee6)) (q (w 0x10842b085cd0ba2 0x22404285010eb6 0xf541e983d10116 0x120c21345618f8a) (w 0x4140508065079a 0x119c15c87c5076a 0x19421383cc876b 0x158e23384ab0142))) (q (q (w 0xe6c15083b50842 0x64c15c82cf0082 0x51e0a387c8876b 0x1f142038405076a) (w 0x14e629c87c4876b 0x1f1400083cf0f11 0x1ba429c817f045e 0x2241e883d3076a)) (q (w 0x152c1ea80850116 0x159e2e989ce879f 0x10e41bb83c10a49 0xc342548457086e) (w 0x108423185670fb2 0xb3c1d6821b0ee6 0x14e40bf82710572 0xf440458089010a)))) (q (q (q (w 0x1e240c983d507a6 0x1f141da86e90002 0x8a210dc3cf0e4a 0x1f640478355095e) (w 0x13fc02487730ace 0x158411681f71336 0x14043ad85c70082 0x8042a640498436)) (q (w 0x80400685028403 0x1194254837b125e 0x1ba413981c1076e 0x159c2ab84210fb2) (w 0x10420284030ba6 0x14043ad85c70f8a 0x1edc02487250a82 0x27b42a241c18436))) (q (q (w 0x171c3e2899b0486 0x148a114c5010eb6 0x1edc02487250a82 0x17bc2a540498436) (w 0x15a4292843b0b8a 0x80402488a709fa 0x1dcc0e5800d0452 0x14043ad85c70382)) (q (w 0x1f12024c0410436 0x118c1e241c18a86 0x1f1420381490572 0x5262108425031a) (w 0x1f640bf82b9071d 0x22404285cd0ba2 0xf541e983d10116 0x132a0bfc18d0ac2)))))) (q (q (q (q (q (w 0x1edc23184d5081e 0xadc3ec88e50a86 0xfe42cc85a3011e 0x1243e885610f8a) (w 0x8a623184568437 0x10141e682b9028d 0x51a116c7c5080e 0xe54014822d08c6)) (q (w 0x1f1420384050436 0x7043db40298092 0x1f442108029031a 0xdf427940298092) (w 0x16940bf87b70a76 0x51e02487d10f8a 0x5fe02481c10fa1 0x51c0bf81490f6d))) (q (q (w 0x120c21240298052 0x1eda014c0290f8a 0x101420180290a7e 0xa602487d10f8a) (w 0x151a024c12505d1 0x1f142f584570b6e 0x49623185010eb6 0x1260ba8049021d)) (q (w 0x10e402484250029 0x14043ad85610b6e 0x126092846308b2 0x12422b85e30a41) (w 0x12623180290b9e 0x1c943e8853d0761 0x115c21c84770402 0x173c4e787d90bc6)))) (q (q (q (w 0x49601485010eb6 0x51e100855f0fa1 0x12623181250091 0x14043ad85cf028d) (w 0x152401441258052 0x283c2e38546828f 0x2240428125028e 0xf541e983d10116)) (q (w 0x1c74280875b0f8a 0x6e400a412588c6 0x69400a4149884e 0x116c292810f0836) (w 0x182c2e085ed0bde 0x118c2b085670fb2 0x1202087c1250ee6 0x6dc09c8365020a))) (q (q (w 0x282082c46300ce 0x170422d81090b0a 0x178c305860d021e 0xc5c08285670fb2) (w 0x4943b985010eb6 0x4162b084630292 0x42629b82110a2d 0xa42e78409080a)) (q (w 0x43c0828724821f 0x132a082c1250ee6 0x4bc2748503077e 0x154c418825b0532) (w 0x118c2b085c703ee 0xc6c03381250092 0x1f1400086e90e4a 0x1e2401485010eb6))))) (q (q (q (q (w 0x51c5078109020a 0x102420281250ee6 0xf440458089010a 0xa42e783d507a6) (w 0xc7c11887248093 0x1ba4232896f0ee6 0x283c01584090002 0x1f1402487b70a3a)) (q (w 0x22c1e883d30112 0x14043ad83d5010a 0x29841c041058052 0x14043ad8409080a) (w 0x173c28e8a0f0a6a 0xf4c04487c50052 0xf54042808b07a2 0x1dcc232896e810b))) (q (q (w 0x1c942ab810f0dd2 0xac0828789010a 0x157401480490f6e 0x1f1408580290b9e) (w 0xa42e78405080e 0x439c40298842 0x105414340498db6 0x2264778306810b)) (q (w 0x47409080e90156 0x14f4543408b809a 0x16ac1788514820b 0x42e27c897a8213) (w 0x24a087c22107c5 0x4961d4822111b2 0x26aa09cc0291145 0xa431541478052)))) (q (q (q (w 0x5d6014867a8293 0x2320bfc0290c69 0xa431d408d8052 0x7de014862e8383) (w 0x1972100c0290cfd 0xa4314421b8052 0x8c6014861e845b 0x27c212dc0291059)) (q (w 0xa40cc42e98052 0xbc601488ae8333 0x652183c0290c49 0xa44c541958052) (w 0x6e014801a861b 0x200a02dc02900b5 0xa41a143558052 0x24601480908687))) (q (q (w 0x8a0c8c0290321 0xa405d40238052 0xa601481548177 0x5d20aac0a50331) (w 0xe1e1c383818cda 0x14ca1c7c6730d19 0xe5620c81b9034a 0x158a1d6c4750969)) (q (w 0xb3c15c8459044a 0x1e72112c469020e 0x1e72167c5f30bea 0x21cc23c43b1926a) (w 0x23d405b80a0876b 0xa1c13e83f904ba 0x16cc09f83b1076a 0x7ec25d80c500f2))))))))) (q (q (q (q (q (q (q (q (w 0x221c09488e30d6a 0x72c08740b78b4e 0x178c254860a818b 0x15b42b2879c821f) (w 0xec60d883628253 0x1e7a1dac4250799 0x11d42f8832d1276 0xb8402185c4876f)) (q (w 0x17c41f4830512ea 0x1ddc11983688087 0x17c40f787290086 0x212021c5730fc2) (w 0x97405080770252 0x5ec19682610f3a 0x2162f8832f08ea 0x1ad406780cd0085))) (q (q (w 0x180c302808503f6 0x17c419788e10392 0x1ad40a08a988087 0x1e32094c1e903f6) (w 0x1392094c1290c2a 0x17c40948043076e 0x14c3dd404382f6 0x81c01e82cb0472)) (q (w 0x2a3415184c50dda 0x1e34217836313be 0x1c343948af9066a 0x7bc35a8141019a) (w 0x23840e781fb03d2 0x5ec23a84b5096e 0x97419685c10b66 0x1ddc2ec85fa807b)))) (q (q (q (w 0x15cc15080cd0612 0xbac0fd803d0d6a 0xcb42d985b910ce 0xf63f2848f04ba) (w 0x4a621781b906c5 0x7be19a80b70e19 0x28409481fb8f1a 0x5ec23a84b5007a)) (q (w 0xf40218084807b 0x6940dc80a0807b 0xcac12e88150087 0x2dc3868489007a) (w 0x21620a859e807b 0x206a01ec03d03f5 0x4a6108853701e6 0xd9c1af8513085d))) (q (q (w 0xc6426441b98616 0x1f7423184ca83f7 0x46c3dd80f3084a 0x12240a78151119e) (w 0x53c4038728829f 0x1bb416180b70e1a 0x1e340dc877703f6 0x7d201ec03d03de)) (q (w 0x17cc19582e51086 0x120443a81730b66 0x53e18b835f06c2 0x1d12012c4950049) (w 0x178c007403d807a 0x13f41f98598801f 0x6e618c8aba82a3 0x1ba0f7c1af0141))))) (q (q (q (q (w 0xaf42ce406f8aca 0x6ac23484d483eb 0x12c455742bd884a 0x11540a9814304ba) (w 0x1663b6805902e6 0xe1434a807900dd 0x169c02c83dd07ce 0x2d405883c880b3)) (q (w 0x4e4338840c80df 0x2c607980ef0292 0xb2e0eb80df10ad 0xcdc3a780590e2d) (w 0x46c0aa811c85c3 0xb2420c835e82ab 0xaa452242eb8622 0x10640db836486cf))) (q (q (w 0xede1d288cc870b 0x16a4225850d1481 0x9bc17d43bf892a 0x16b4177844c84df) (w 0x34134872e85df 0x6ca1e0c52d09ea 0xc5c36c41b383f2 0xc1a1e2c8330dc2)) (q (w 0x130421983bd0042 0x47c145844d05f6 0x150402980f3023a 0xdbc1a387290dda) (w 0x125443b82ef088a 0x2dc3a240218ba6 0x12244998483016f 0x142c287826e823b)))) (q (q (q (w 0xd141a38917077e 0xa2c228849505de 0x26ea08fc49501e6 0x4fc166411d823a) (w 0x8540df83c084df 0x143c32a822f0166 0x8410385a9073a 0x24142268451011a)) (q (w 0x1bb4079828b023e 0x12542fd85730906 0x285443b8345068e 0x47417682d10ba6) (w 0x1c340d481368043 0x21dc19f84830f1a 0x8608e83370042 0x166204ac0951561))) (q (q (w 0x1eac2dd411f884a 0x4de02080b3012e 0x1bec0dfc4191029 0x85601083df036e) (w 0xd2c20c83610e01 0x1bf40108319036e 0x2884041428b842a 0xe9c04142ef8226)) (q (w 0xbbc18d86f903c6 0xa2c380833f0df6 0x78e10a86fd0226 0xec210ac41904d5) (w 0x2b94166426b8832 0x9ae01081b104d6 0x11b2145c31906c1 0xc1e26884cf084a)))))) (q (q (q (q (q (w 0x68e0da81a30141 0x1a8434380250d29 0x40c1228130836b 0x49c18a848109d6) (w 0x49e093831506ba 0xc54275825106b9 0x18c0648134848b 0x91410e84bd062a)) (q (w 0x9041804063824e 0x4c2064c063062a 0x49e18a890d097a 0xe12098c90d09d9) (w 0x41c3f287dd004a 0xc543dd812703a6 0x4d6031824d07f6 0x4d2098c3150261))) (q (q (w 0x12041ae41358aaa 0x12f418a81270206 0xd72081c1351092 0x8fc10e84bd062a) (w 0x11ac175413580c6 0x4ea11fc13508be 0x90611f8315036e 0xf2a122c9890f85)) (q (w 0x12f2122c245004a 0x163409d824d8546 0x139c24082590216 0x71c11f8135062a) (w 0x9143a341c780c6 0x117c0e981b503e2 0x4d41fd8063039e 0x90409880ff01d2)))) (q (q (q (w 0x8fc18a81c70206 0x7e42428698826b 0x18c09d81a9026a 0x8fc09880ff062a) (w 0x3fe0e381030482 0x3fe07f8107024d 0xc54064812306b9 0x18e03180ff0496)) (q (w 0xed2064c8ab0ec1 0x20a07fc06708d2 0x76c02a41038b8e 0x12440bf84db0c62) (w 0x7b43474055892e 0x3fa083c24303fa 0x27c42e40ff8aaa 0x10640218364813f))) (q (q (w 0x10b424a83528247 0x26dc2938368824f 0x40c2e3874f0e96 0x73c39f80010b66) (w 0x120c18782e3086a 0x4c639a80490e72 0x91a09ac57f0091 0x4ee0248135041a)) (q (w 0x41a0dacabb1009 0x11a41e341078b8e 0x123c02a839d052e 0x9c4fb844f054e) (w 0x191c15582370472 0xd0407485d1085a 0xc143a382070406 0x16cc4688303003a))))) (q (q (q (q (w 0x14f43a785e5086a 0x6d4083874b0106 0x4d40e7813b045e 0x1ce4000873b0d4a) (w 0x4c41d78049061e 0x761f087450e6a 0xd7a013c1a50599 0x9c1af4055814e)) (q (w 0x29e20c802786c2 0x120c3a24107803a 0x185402a4107820e 0x4d62a089e48263) (w 0x207424182cd0761 0xc2c39a83370df6 0x4ee3a28107003a 0x56a0d2c2cd06c5))) (q (q (w 0x1bec0e788df04de 0x741858735066e 0x248c39f415b820e 0xec4152815b0c92) (w 0x17cc4d084830362 0x221c09d85bf0b66 0xc4438c83370df6 0xc2c39a83130db6)) (q (w 0x4ee3a28107003a 0x1d2c4a4853d15d9 0x38c18887190276 0xc2c39a83130db6) (w 0x41e3a28107003a 0x74456384e31465 0x106209dc2c705be 0x1d1400e81070906)))) (q (q (q (w 0x107c12489a0803b 0x17f41a3849e820f 0x118c26a415b8bf6 0x6c40828841084a) (w 0x12420c848d0df6 0x4163a384ef0226 0x43c25089f70e8d 0x1cdc2e982f9067a)) (q (w 0x20920dac74f003a 0x41a0e3c5d30a6e 0x166c05e85990532 0x23c019800d04e6) (w 0x73c09a40338a4e 0xe6c103873f1336 0x3413880410132 0x18f40ad85730aea))) (q (q (w 0x197c2e381c3045a 0x41419c874b0cc6 0xc8c13582d90e8e 0x106400581e50e9e) (w 0x1cec36d80490002 0x1bec241848b08fe 0x1cdc38c85d3091a 0x106414540bd803a)) (q (w 0x31c01941058356 0x1d1c25b874b085a 0x1cfc232848f15ce 0x6ac15e84d509a2) (w 0x20a019c9a1083e 0x1d3c081c1030b96 0x26841fe80330a4e 0x1ce448e813f0286))))))) (q (q (q (q (q (q (w 0x44c0af8159020a 0x123437d80bd0356 0x2682019c5590906 0x1354267841f094a) (w 0x1d3c135874708ca 0x1cd41f084190016 0x2f40d585590066 0x1cdc241848d0df6)) (q (w 0xa9411d4033803a 0xba41c483b100a2 0x84429b8947044e 0x4ec0eb8ac70832) (w 0xb44479885707c2 0x123437d84830d4a 0xcc0ba866d0436 0x1c64245873b08fe))) (q (q (w 0x40a019c01d0e6e 0x4140ac87390282 0x6ac08980330e6a 0x120c24686fb017a) (w 0x1bec48e85ca8067 0xf82081c7350b8e 0x1d2c08181078016 0x149c15e873f15ce)) (q (w 0x2f40d580330e9e 0xce241848d0df6 0x123426781ab0df5 0x12a4007804908ca) (w 0xedc420400f8a4e 0x123441f86fb057a 0xcc11787390092 0x2f600787470a4e)))) (q (q (q (w 0x2f416485271165 0x574183413b8066 0x7439b813b0db6 0x4ee00787470a4e) (w 0x134c36d848f0af5 0x2f409d8043036e 0x174c0078747085a 0x1bea007c01d0e6e)) (q (w 0xcc10a81b1091a 0x41db8082817b 0x1d3c05e87390092 0x120c019822f001e) (w 0x20ec18b8a88801f 0x4b412c40338696 0x12d409e826301ee 0x5144a1832d05fe))) (q (q (w 0x4044af80d1097e 0x91c01088170e8e 0x10642d885b30b6e 0x1d3c1af82e71212) (w 0x1cdc06e86db0066 0xc5c117800f003a 0x862019c34b1076 0x7439b873b0d4a)) (q (w 0x16cc52586fa817b 0xcc171824705ce 0x1d3a019c317045e 0xb8c041824710d6) (w 0x411786fb1576 0xcd4024831b0e72 0x6d2019c0330e72 0x3c16a80c30a4e))))) (q (q (q (q (w 0x7439b874f0be2 0x7c10d83550d12 0x1a9427d8a2d13de 0x122c00784410e76) (w 0x20c29e847f0906 0x120c0d581030e96 0x12400083350df6 0xcc38c82d90e72)) (q (w 0x6400f82388093 0x30e220800e8033 0x1b6c07080d500b5 0x120c24686fb020a) (w 0x1a94061847f0916 0x1c6429e8049001e 0x255c36d405b8066 0x122c1a180c381aa))) (q (q (w 0x1c6429e80490d4a 0x16c00f81cf0066 0x2f42d74033801e 0xb8c18c86db01ba) (w 0xcc21f84f10186 0x174c02d81cf003e 0x7439b82d9001e 0x40a019c0490696)) (q (w 0x37437d84830362 0x171c16c8a8d0db6 0x3c02480330e96 0x56c13583e08067) (w 0x11fc2d781750ab6 0xb442e9843d0906 0x1cdc07286fb0d16 0x39c3528623003a)))) (q (q (q (w 0x3c019873501ae 0x41c37d401d8e76 0xcc39a800f01ca 0x76245801d0e9e) (w 0x1ec0508ad91341 0x50409f868f159a 0x6a40af81590286 0x1bec07186db07c2)) (q (w 0xcc39a800f01ca 0x31a007c01d037a 0x5ec1d6401d891e 0x3e00787448067) (w 0x5c2024c0010105 0x16e07781670932 0x1ee2f88527021d 0x20e23a817b0965))) (q (q (w 0x16e0c2834700b5 0x34c27a84870619 0xfc411d40bd85ba 0xc8c05340c382fe) (w 0x1f74010877681a3 0x35e0cf81ee81a7 0x96a072c4930bf5 0x31c228843101e2)) (q (w 0xe041c540c7873e 0x21ac35f40e786d6 0x233437e819b0b4e 0xb0c00740f1866a) (w 0x40600086dc81ef 0x25ac00741038ebe 0x560d18014820b 0x8f2081c4690205)))))) (q (q (q (q (q (w 0x220405040ad815a 0x43e0f9800e820f 0x4b637780010fb9 0xdd209dc0010de5) (w 0x51600980090022 0x14c20adc1eb001d 0x29a4300415d884a 0x2384007416781e6)) (q (w 0x1f8413280fc82e3 0x1c4c00787930362 0x109400a4175866e 0x6162e782ae802b) (w 0x3a0cdc823001d 0x7f400741b58ad6 0x15602a8304837b 0xe520a8c56902a1))) (q (q (w 0x1b820e1c425031a 0x209c18f41d384ae 0x8cc0b886f283af 0x7ae20c836283b7) (w 0x1720f6c4830dd9 0xcdc00786d70832 0xbb41178323154e 0x1760f681db0dba)) (q (w 0x1f820edc2a50221 0x8cc0ba81ed8906 0xa3409c41758666 0x45c08a8019144a) (w 0x4444f38a4e822b 0x7be229814a822f 0x36401e80dd028d 0xd8c0c081b10e26)))) (q (q (q (w 0x45c14682a50832 0x1b3c40d80f30a2e 0x2bf43d681c709c2 0x174c29b87fb0422) (w 0x6446740d98f26 0x84c33886230742 0x63c08c80c281bb 0xd3414680d901ba)) (q (w 0x137c07980ef022e 0x1fec40d851709c2 0x1eb43678afd038e 0x14dc2e982330eca) (w 0x30e02e81750422 0x18840fb80191359 0x196a06cc66f0cea 0x640c4408d811a))) (q (q (w 0x233a06ec0ab119e 0x37408a808d06a2 0xdc1088537053e 0x287206ec28d01de) (w 0x18840fb80470032 0x3741d0866f0cea 0xdc08b828d01de 0x1fec27085370422)) (q (w 0x206c3ba81c70a2e 0x84429b85d315fa 0x4a402e80c309de 0x28c0bf405d80ba) (w 0x4fc0f080a10c9a 0x3c11b89e704ba 0xd34197832d0e26 0x1df42f88333066a))))) (q (q (q (q (w 0x5ac01b82ed0676 0x71c27082111036 0x30e11985370ff6 0xd24072848704b5) (w 0x174c3ba81c10cce 0x84440d816b006e 0x71c26f85370ff6 0x2c38940dd8186)) (q (w 0x1d92005c793066e 0x8dc0e7800b12ae 0x1e4c1a2828d0fee 0x26cc26b80708017) (w 0x169c42d869700f2 0x1d9419b87990e26 0x28c15581cf12ae 0x174117800b01ba))) (q (q (w 0x1fec108881b01d2 0x8cc06187930a6e 0x123c12e81068017 0x32c17080718bf6) (w 0x1742e981a91472 0x14dc108881b01d2 0x2c2b582c304fe 0x12f4001870c8187)) (q (w 0xb0c13f80c304ba 0x15ac02e83370f96 0x122437e40c38016 0x376005805d1162) (w 0x28e406580710ed1 0x9fc0dc80dd0352 0x3a402e85d30586 0x15ac29b82111036)))) (q (q (q (w 0x30c3e5800b001e 0xa34046400b801e 0x2a038c2370556 0x5ac01b8071039e) (w 0x14dc3fd82111036 0x1c625184c28017 0x144038838f0741 0x8ea028c3670152)) (q (w 0x1c41d083b3069a 0x7040fb868d0cea 0x84429b834f00a2 0xcec19f816b006e) (w 0x84440d85d30a2e 0x14629b87fb0016 0x8ec3118a710291 0x5fc13b407193ce))) (q (q (w 0x112403882a906a2 0xcec028819101ea 0xdc0b584e10016 0x1dd40e385170ff6) (w 0x84429b85d31036 0x14629b87fa8017 0x660ec80190045 0x145a011c03d0ebd)) (q (w 0x1d843ac8071873e 0x1c0415e87868153 0x30c0db88148187 0x2c02e83370666) (w 0x174c29b821100e2 0x17ec48040c3801e 0x149c2be85170892 0x84429b85d30832)))))))) (q (q (q (q (q (q (w 0x168a061c0c30016 0x6fa065c4250a9e 0x174199878f036e 0x30e061800f0016) (w 0x2c06ec319014d 0x8cc3f440e580ba 0x3be061876102e2 0x1064072815d0151)) (q (w 0x17410885370ba6 0x1da2072c0c30016 0x2a4028833f01e2 0x84429b85d30ea6) (w 0x5c407280c300ba 0x12b403281328153 0xcb412e81a3002a 0x206c2f8800f01d2))) (q (q (w 0x1e4c234877d0a4e 0x2a402882330f7e 0xbb4077807101ca 0x17410885370ba6) (w 0x10640d240658016 0x17ec1998797036e 0xc7c24784a90956 0x2c03284650ba6)) (q (w 0x1ec3b4407180ba 0x2c0328051067e 0x2c20c405180e2 0x11942e981d680f7) (w 0x2a602e800b00ca 0x2a43b484a9099d 0x6dc038806508ca 0x1d4c03d805d0016)))) (q (q (q (w 0x1460b8807100a2 0x75c02882330fed 0x2c03284650ba6 0x119418f405180ba) (w 0x19402884a900ba 0x1db400740518016 0x1b5c079870e80bb 0x12a4256842f0762)) (q (w 0x2892032c2170c1a 0x1452026c04d08f6 0x8ea038c36d06e2 0x654052807b8156) (w 0x106425581a4814b 0x2ae17089008153 0x23ca061c27d001d 0xb1c45d82110032))) (q (q (w 0x974007401985a2 0x3be223800e81cb 0x3a078c165001d 0x11cc00740f5912a) (w 0x93c1ce8400820f 0x466158800e822b 0x164c07489a30211 0xb0400741099022)) (q (w 0x4ce15f800e8253 0x3a0a4c1ff001d 0x7c4007415d83d2 0x5d62b6800e82cb) (w 0x3a0bfc287001d 0x1dc007418984fe 0x1fe03f800e80ef 0x3a0c7c283001d))))) (q (q (q (q (w 0xa1400741918502 0x68e15d800e832b 0x3a0dcc25f001d 0x984007407980f2) (w 0x71e159800e837f 0x3a0ebc2c5001d 0x9e400741e184da 0x1ce039800e83d3)) (q (w 0x3a0f8c86d001d 0x24d400741f390e6 0x7f620a800e83ef 0x3a07ec0fd001d) (w 0x205400741ff8c9e 0x7260e4800e8407 0x3a109c393001d 0xf6400742198962))) (q (q (w 0x3e607c800e8437 0x3a113c4b9001d 0xc4007405f80be 0x7760ee800e8063) (w 0x3a03ac075001d 0xe9c007422d872e 0xe001800e8467 0x3a11ec3ab001d)) (q (w 0xbcc00741cd839a 0x90628c800e847f 0x3a121c9c9001d 0x7ec00742458992) (w 0x91e177800e83f7 0x3a042c085001d 0x194007405980b2 0x19609d8792801f)))) (q (q (q (w 0x4400481830dc9 0x19603287e08013 0x1dac3bb80010dbd 0x2600980088277) (w 0xfa20c1c0ab0ed1 0x1eea124c32f1522 0x194a125c6e70002 0x3940c4424f82ea)) (q (w 0xc44035812284a3 0x12091c2c90aa2 0x1643cb4005883e 0x1f9424687170002) (w 0x2d42a7842a80b3 0x167c2cd817f07ee 0x6f40da861501ee 0x6f40058573146a))) (q (q (w 0xbb411781130466 0x6f619b8752816b 0x2d43e5800111ed 0x34192425980b2) (w 0x7960f2870684bb 0x73c1bd85051549 0x7940298135077a 0x166c209854f0912)) (q (w 0x14dc10885730b3e 0x185407b825d0016 0x6d405a832304b2 0xbb411780590226) (w 0x8bc089893c816b 0x299c32c41e585da 0xd402382ad0162 0x28c411c82ab046e)))))) (q (q (q (q (q (w 0x14dc10885d300e2 0x164c0b780908163 0x282c08b80f3089a 0x2bf40388047046a) (w 0x16ac28a82d30b5a 0x3cc56f40478422 0xa3c06c808d0742 0x14540238a1b0476)) (q (w 0x2bf403885ab05a6 0x123c02640478422 0xd8c30682f10302 0x204417d816b052a) (w 0x15cc108834b008e 0xec4d886ce808f 0x79416c80468077 0x2c07b80590c2a))) (q (q (w 0x11e2e9803b0a6e 0x16841fa80a30855 0x8ac50d828f011a 0x8bc1d780530222) (w 0x2c2026c5730422 0x2c01d804d008e 0x3dc02c86150696 0x2d402c861500ae)) (q (w 0xee19881188017 0x11e25e85f503e5 0xadc126851b0b39 0x24bc23084670056) (w 0x2b1420580210e1e 0x2ac01985b907ee 0x1ed4196821902ea 0x52c06681ff019e)))) (q (q (q (w 0x684072832b008e 0x3dc1a581b7097a 0xc3864021866e 0x860108033866e) (w 0x10a023c3371265 0x1c2c2fa804703e6 0xcdc019896902ea 0xcdc01087008067)) (q (w 0x13636b80478666 0xc8c02bc483014d 0x52a038c2d90042 0x248c0b98189133a) (w 0xeec385832b02ea 0xc242df85b30bea 0x10a046c1f707d2 0x16e40f980918906))) (q (q (w 0x233c0748707011a 0x3dc00181810236 0x38c03886f905b2 0x46424181b6811b) (w 0x1c6038808d0dae 0x215c0e780330311 0x68c072890d0dfe 0x38c0c0811b01d2)) (q (w 0x1c407880210dae 0x8603880f10122 0x12a400789f70e1d 0x1bfc2698585091e) (w 0x29c1b1830b0086 0x8437e824101ee 0x2c36b400f842e 0xc2c18c86f90dfe))))) (q (q (q (q (w 0x3c01086fd062e 0x2c00740338e2e 0x41c37e400f8e2e 0x3e00786f90042) (w 0x1bfc431813113f9 0x8437e800f0066 0x13dc544400f8e2e 0x1b5c0198717130a)) (q (w 0x1994100400f801e 0xce245847f0672 0xca038c1710e25 0xc5c37c80510aea) (w 0x15c37e830b0dfe 0x1c0c1a58021001e 0x90c44781ee801f 0xc3c197820d0392))) (q (q (w 0x1c5a010c5f10dfa 0x173c084833f12b2 0xce02885730a6e 0x123c2548a430e2d) (w 0xcc07c86f880af 0x1bf446886ff00ae 0x1c0400086d708ca 0xcc1d2408d801e)) (q (w 0x436b846500ae 0x1c0438388d70e26 0x10d437f4033801e 0x235c38985c70066) (w 0x436b808d0e0e 0xce37e800f0e02 0xc3c12380210e2d 0x3c38080010dae)))) (q (q (w 0x142438940218dfa 0xf1a02bc6fd1576 0x149c21284d50256 0x1c0400086d708d2) (w 0x13cc383837b001e 0x1c429b84d911ae 0xfc02b831b0df2 0x1bfc0f187170dfa)) (w 0x1b5c019870f0042 0x120c00787010002 0x3e00787010666 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,106113610194997),(2,9445777926760680521824),(4,1053962173263577153),(5,7121010719334940876825),(6,15638241382),(7,85768819875868),(8,128657491853459),(9,128657491853475),(10,77379443782593026330927200),(11,463924643527991334),(12,257522661737780766182893494296),(13,210465826642909663278395498505),(14,1004359347591594057),(17,17180557364),(18,55617339782617703767531593),(19,140750441873504),(20,257522056684579644411237048326),(21,13423403111),(22,13423386765),(24,1153047412648313001),(29,106115154255974),(30,17181352020),(31,14362927207),(32,15369789542),(33,106114550341728),(35,10470236213),(36,125352849088577),(38,85765463965720),(40,60480052191273),(42,9445840957362845180071),(44,17046683673),(45,572010482681241625),(46,139648715432062),(47,96218610172044),(49,106115154387097),(50,125357211713636),(52,756688309946753156),(53,70125077104573321095487640),(54,118210453495961),(55,8560194582591139094669),(57,10537279629),(58,2007215),(59,13758505101),(60,10537246853),(61,3837107435809244585992),(62,1925283),(63,13758603405),(65,122609909063777),(66,1153052362329948318),(67,7416487432919978786868),(68,609122116668293296292033273864),(69,609122116668086096073014280209),(71,17114718310),(73,14362935495),(74,135801901220007),(75,9076870068534930620518),(76,9076870068534930358374),(78,468429890140839956),(79,1112490275312550040),(80,11678236816),(82,17281262133321416560663844531669762054),(83,12953518176),(84,1004420927356928096),(86,468414498118836241),(89,1071984267951915110),(91,12147990612),(92,8560118005452542083217),(93,2048768509300564448245748093591558),(94,2109620691987481149198594518073348),(96,3800484182882397790244),(97,96768433094796),(98,1071982617677865062),(99,1315888263552598450917190089326914755518136326),(100,117660630548566),(101,9445795941158921568352),(104,7121262966551390388320),(105,963870384339034196),(107,95668317429856),(110,106115020038240),(114,1433771),(115,32040223973972566092587012),(118,3837377677625947004933),(119,12148088985),(120,869287647553167413),(122,16376045737),(123,1581233),(125,14462634679850527547410),(126,792721501052207157),(127,905332388095271008),(128,810731501515186228),(129,8006792250477536354356),(130,127558718357668),(131,12953493673),(133,140750441865369),(135,15369314469),(138,70122383470058209267867673),(140,106115154313369),(142,794676),(143,9445804952208547586144),(145,69218382739862348811665504),(146,69218382699329952165290086),(147,609136625364445078293498749013),(148,12953460881),(150,117657945423937),(151,819750800901554279),(153,1450153),(154,328785315336847385),(155,4827797863493787298636242756108390),(156,163424709612943488351884935172),(157,105565331324982),(158,100067035111527),(162,128657491853511),(163,1338775221149491351533018375421956),(164,15369281669),(167,140750441849001),(168,77380255538428507475165389),(170,1947269792179342745701316231856134),(173,15369281699),(174,12148056227),(176,328785314866995220),(177,34636696854548),(178,11342749829),(179,160630226608409319519566150775684569669638),(180,8560118005450527997989),(184,1876149),(186,1941709),(188,7971279152869792346390996126318596),(191,129754184581260),(193,17047126142),(194,60480052568134),(195,125904282460184),(196,129754184630436),(197,3579051196402905620505),(198,15638012006),(199,129754184630412),(200,1062946280492531852),(201,128108474212454),(202,129753781928076),(203,9445804936813304217769),(204,237703832053155936910962720774),(205,1153049063324942481),(207,88521357631584),(209,12953460905),(210,140750441676958),(213,88521223381088),(215,88521223315552),(216,106113677893728),(217,9003042556543233237125),(218,1941733),(219,106113677860960),(220,1400995),(221,8707894637617837539461),(222,105565196386333),(223,1925291),(224,1805968741356404742),(225,905329638778912864),(226,3136275284443231682585),(227,1450159),(228,2048163),(229,16577388646),(230,11342733414),(233,105563317854232),(235,1450129),(237,6530611312989726621721),(238,106114214764697),(240,11879669901),(243,74357387276285060783947878),(244,15906250893),(245,106114684551264),(246,15301640289),(248,125906430795912),(249,2048175),(250,71335183583371458252169318),(251,235),(253,140750441848985),(254,1450142),(257,17181450400),(258,9003074083387744747622),(261,864779099921973301),(265,127558718431365),(266,106114214789216),(267,141304358510688),(269,134155787903078),(271,8781442908838841098342),(272,100616656707686),(273,1044943977483362406),(274,574473397164594660909236666464),(275,15369535657),(276,74357129229057803381424224),(278,125907504537702),(280,1751958535203815490),(281,15369412710),(286,1925222),(287,1062975419295539302),(290,140750441873561),(292,75566940487869525365293159),(293,109961363914817),(295,1067481769178365992),(296,129754184671396),(299,83571407069208),(301,262470491963644309505084358662),(307,454910296507981849),(308,15637749862),(312,16577650790),(313,17114783846),(314,11879653534),(317,454892702778204165),(325,1153027619626942617),(329,73753182904656193365049544),(333,131403519107230),(334,9445602260535011967128),(346,73753035317157062154821652),(347,16040452198),(348,118210990497894),(355,974901),(357,247727119315181573),(358,12953460894),(359,16845996116),(363,756693258285949060),(378,34088551759894),(382,109962437927015),(387,9445732882515049513056),(404,9003074083389892231270),(417,257522056684593170052586455044),(425,609136625364445078293297422418),(441,108312768168068),(443,116009349562500),(444,1099008066819752038),(449,69218936178212807294337126),(450,869295894964674656),(451,262470492258837264976979705860),(460,125357748953220),(461,8781695138458540515430),(465,179227241021511),(468,1031433178601300070),(481,382835108740366361),(482,833265441161150488),(491,9003074085041038983270),(493,112710814679172),(495,12886179893),(498,609136625364764877852272533606),(503,9224480023530461003879),(506,1153052362061488304),(517,100059853537308),(520,574464631271698236443916009613),(523,436900845800652817),(524,17248559200),(526,1062962225491771532),(530,14027399264),(531,114912455172192),(532,14026940512),(561,119311441666144),(562,119311441272928),(564,119310501748832),(567,119310434631777),(568,968375087236759696),(576,106114751733918),(595,140202699612256),(596,140202699579488),(597,122609976205408),(598,140202699120736),(602,1144036915529629793),(606,106114550341785),(611,122609573568608),(614,999917878492004448),(615,1153043564894355552),(616,1153043564357484640),(643,1062977070777794724),(655,360328107062009881),(659,17249067104),(660,34088551882774),(661,1153027619761234080),(774,140754603065566),(775,62870636635070971071570060),(796,14757800630218742456338),(821,207996898847158477818741964804),(858,89070240825428),(863,810737003167514676),(866,864780198695960640),(869,463922444504834121),(901,1053962173263609884),(912,423386199433338905),(951,108312365498509),(974,128657491853396),(995,1053962173263577112),(997,12885696576),(1049,833265447134036008),(1053,11879653440),(1055,47834460618772),(1061,11275083816),(1064,140204243271899),(1067,30240126828564),(1070,2023578),(1090,1108003718182658195),(1091,1794205),(1106,6913040420),(1120,328785314464317460),(1122,382851052867067929),(1127,328785314934104084),(1130,436901392335159316),(1148,382835107532316680),(1151,9076622264439532625928),(1154,30240126844950),(1169,1099004218328064201),(1170,531472590490353686),(1173,3837386685926861209608),(1174,1107986675685253289),(1176,140204243271902),(1182,77378373718302819108585624),(1187,463904850171043881),(1200,2007194),(1204,1941739),(1208,1148555360443678815),(1213,1153027619761160345),(1226,64877494984711),(1229,73753035317191153793925252),(1234,1053962173263904832),(1235,1053962173263806516),(1244,1053962173263822902),(1245,12080390196),(1248,1677885447),(1260,3837233542096906035205),(1273,100067638698036),(1277,1107991623487627430),(1291,31433584114150981452881941),(1302,58830852235332),(1312,69826371133527),(1313,69825297129527),(1315,14499438109751106387972),(1321,4058752127208035762198),(1326,531476438915391558),(1346,57181383319620),(1366,999917328065290387),(1377,3837359656632313913361),(1395,55531042054164),(1398,468429890140798996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c4c02680e30139 0xf5c03a80428043 0x120c1bd8003036a 0x1b5c00088c50e02) (w 0x3c00685ad008e 0xc1e1804c8007 0x66c3b7817e8007 0x1c0424180f70832)) (q (w 0x6d402386d70002 0x3400181cf020a 0x80a001c00f0042 0x120c010c4190386) (w 0x1c1c00780010e02 0xe0018541009a 0x2142019c00f0465 0x12438b808f04e6))) (q (q (w 0x1bf43808033001e 0xbc1cc404d8006 0x16741ff817f031a 0x5d40eb842300ee) (w 0x5ec07280a0805f 0xbc498832f065a 0x8f42f8804d0e16 0x12438b8273011e)) (q (w 0x1bf400787010066 0xa436b402f8006 0x29c1b183190302 0xa620c853d0d3e) (w 0xa438381c306c5 0x120c07b8419001e 0xa601780030dfa 0x1bf401480330e25)))) (q (q (q (w 0x39410f40038006 0x3c40218029856e 0x3c05383170dfa 0x120c00186f90592) (w 0x407786d6801f 0xc37c800f0e02 0xc02386fc8007 0x3c38080010dae)) (q (w 0x3e0da83788007 0xd8a001c0030e19 0x10c101402f8086 0xc74419871a8067) (w 0x6ac02e40478696 0xa026c0010dee 0x1360268057866a 0x37202ec1b10005))) (q (q (w 0x1f9402c86f70906 0x164026879680b3 0x1360c187e50906 0x82442b8a171209) (w 0x6ac001405983a2 0x1c7c000872880e3 0x2360b2805e80ef 0x1e3a048c2c713e5)) (q (w 0x92c3c340a3825a 0x2ae0238384814f 0x2c63c980490fc1 0x2d607280430539) (w 0x33619b81dd0005 0xa067c07f0839 0xe3406740d9910e 0x33c06c89a4819f))))) (q (q (q (q (w 0x1d4c19b81b50006 0x57c00140cf847a 0x3c6254804c81bb 0xd601a80390471) (w 0x15a07cc5270099 0x15e199875f016e 0x15a05bc3370ebd 0x241435641098906)) (q (w 0x27ea01bc0370072 0x116a01cc30b00aa 0x1562f5810d0956 0x132086c4a70099) (w 0x35c001411192e2 0x45e02b878c81af 0x6ea024c04900ad 0x18c035412b83f2))) (q (q (w 0xc6099803080d7 0x52096c1930449 0xdac1c3401588d2 0x52e10583de8263) (w 0x17ea091c0630245 0x27040aa415f8b9a 0x5962ef816682ab 0x132063c995018d)) (q (w 0x179402641678be2 0x5be2f1804c82d7 0x1320b9c5ed0099 0x9cc026417b8bde) (w 0x64e30a804c8307 0x132047c08f0099 0x85c026419b8b0a 0x6ae256804c8343)))) (q (q (q (w 0x1320d8c60d0099 0x182c02641bb8c12 0x136303804c8387 0xa0e8c5f70969) (w 0x54c00141418282 0x4fe09f800282a7 0xa0a1c1430005 0x6a4001407f80fe)) (q (w 0x69e0d380028353 0xa0d6c1ad0005 0x1cc001407980f2 0x6760ce800280e7) (w 0xa0d7c1af0005 0x564001419f833e 0xe0ab800282b3 0x6ea040c14d0101))) (q (q (w 0x25a4042414d8336 0x65e13a819682af 0x123c07886cb0f1d 0x6bc21380be83af) (w 0x18403c808d0142 0x50413a81c90d8a 0x1862d98961027e 0x4e4294816302a9)) (q (w 0x2fe2b981b0811b 0x74209cc1410d89 0x47a0b1c45d02fa 0x67c0fe411f831a) (w 0xc8a0bec5a309a2 0x7461af8363097a 0x23c0c981830375 0x51404b41dd82ce)))))) (q (q (q (q (q (w 0x60c2df817b02e6 0x2560e58094828b 0x42a0f1c16b0385 0x244d2410b8832) (w 0xf1402886de8013 0xbe0cd802e83cb 0x1320f7c16b0375 0x6c2026c0f102de)) (q (w 0x402b41f981e2 0x5620ffc25700af 0x27c49642018282 0x6cc1bb409f843a) (w 0x3720d9c5b70872 0x6841b2420980f2 0x23c0c981ba8417 0x25c0268092841b))) (q (q (w 0x85e04781ba809b 0x120210cc0f10385 0x514106421f8356 0x1142112c183011e) (w 0x8ae3a886dd01e6 0x8d64b48175134d 0x39c12d80af13b1 0x14c28f892b07da)) (q (w 0xa443a881230e36 0x17f4079876509be 0x294c0c285110a2e 0xe7c0af849d0936) (w 0x173435487550a6a 0x1cc05040af8eb2 0x48e09f832e81cf 0x48a0afc16703e5)))) (q (q (q (w 0x69c06e412382ce 0xcd409180a100e6 0xd2c058806502be 0x2c60d680a080cb) (w 0x2fa01cc16b0071 0x4fc05040bf891e 0x5040014185865e 0x8de03f80dc834f)) (q (w 0x6c40dd816f0105 0x1740d2408382ce 0x14404741a5827e 0x131c2cf41bb8ae6) (w 0x12343f0423986c6 0x3dc20c836300ba 0x1960f680650f26 0xcba0f6c19303f5))) (q (q (w 0x6ac16641fb8286 0xc441ae423b86c6 0x78400142418346 0xd74166813f0656) (w 0x1cc06e41e18352 0x91e0af80a08487 0x52125c1ad033a 0x24b402140158356)) (q (w 0x14ac126c31102d6 0xfd411242598342 0x532112c193031a 0x1c40a5414d82ce) (w 0x57c07380dc84bb 0x48c05040e78246 0x59c0e4425f82be 0x7be0b381ee84c3))))) (q (q (q (q (w 0x2ec118864d03bd 0x13cc516801f09ba 0xdf429d8ae709f6 0x91a00fc48b08fe) (w 0x2ee073819f035e 0x5203bc0770db1 0x123408b40158136 0xffa073c0bb0137)) (q (w 0xb6c2d741af82ea 0x18407a41df858e 0x35606a844281eb 0x3c40b781670385) (w 0x23c00a81968463 0x109c3074015884a 0x57c13a80a100e6 0x52091c0710246))) (q (q (w 0x6dc4bd401581f2 0x68410141978342 0x1b72131c05d048f 0x91c0db8265866e) (w 0xa2a05dc0bb01ce 0x1f1a123c1a1036e 0x8e4086896902ea 0x6840dd80f70362)) (q (w 0x39c05d82470db2 0x9c189840a8177 0x9e07381a10696 0x9c19b810b0ea1) (w 0xd8a013c0e7048e 0x3dc19b810b80ba 0x39c0d080390dba 0x9e05d80270dbe)))) (q (q (q (w 0x42c0ec80db10ad 0x68424680228177 0x6ac166810b0176 0x5d44dc40bb8342) (w 0x2ec0cd808502ae 0xb341b18043098e 0x2ee0d081ab021a 0x2ec0d8819b0065)) (q (w 0xce03280e70342 0x10a05dc1a10475 0xcc0b580bb029a 0x2ee07381a1004e) (w 0xcc05d816703c5 0x9e01380e70342 0x66c0428157049d 0x6ac0d08043098e))) (q (q (w 0x3dc0d08363021a 0xbc0d8403381ce 0x68401380f70066 0x2d4196402781ce) (w 0xd7a017c1670342 0xc7401740338346 0x68401981a1029e 0x39c12c802701ce)) (q (w 0x5bc10c4027804e 0x78c10f820a8067 0x4243e540858342 0x45c2418026816b) (w 0x14c47f81348177 0x39e0c1821681b7 0x2c2086c0bd15d9 0x5341b181c302ee))))))) (q (q (q (q (q (q (w 0x91209ac19302ce 0x674058414d8326 0xd2c01c840a8163 0x23c07b8224829f) (w 0x5be0d4836082af 0x5bc1af81a30db1 0x5de07b80fc82df 0x80a0b7c19302dd)) (q (w 0x78e0d481c38326 0x92c14e420b8176 0x1b6418882178326 0x2ec0b780bb0416) (w 0x99419b804682df 0x2ea105c16f0176 0x5bc1058265029a 0x14f40608018829b))) (q (q (w 0x57c0e8401983b2 0x306117819301ee 0x5360a680bb0626 0x97c03981ad01b9) (w 0x2ec0a686dd066e 0x64c07b835e80e7 0x1ce05d8073029b 0x66c0f78113042d)) (q (w 0x70c0ce81ad0142 0x4a412f415f8326 0x4a40b581348253 0x37e06f810c8253) (w 0x2ea09ac1530655 0x18e2039c07302be 0x13c07980eb0382 0x1ca027c1210236)))) (q (q (q (w 0x1ca2039c0270912 0x41c36c40ef81de 0x15cc0f240ef81de 0x39c01c808306be) (w 0xcbc1a5819301ee 0x1cc01381ed02ce 0xc5c42540398176 0x2ec0398027029a)) (q (w 0x20c00580ba8107 0x53a005c039004e 0x2ec039800b0326 0x2c2005c0270912) (w 0x58c22b4027813e 0x1ce06681168073 0x44c03980ef0ebd 0x1ce24181170e52))) (q (q (w 0x15d407588d50bf5 0x13cc0ea81310cd6 0x11f424388a5017a 0x9ec2e684d90a5e) (w 0x20e005806505a2 0x3740ac80790271 0x2c620c810a813f 0x3dc0f540bb81ee)) (q (w 0x1f603e8012819b 0xc22073c3350379 0x106401e40eb8b72 0x123405b848d0136) (w 0x1e1a05dc0bb007b 0x1ac43c1801f01ea 0x2c024871f00ca 0x215a00fc0bb007a))))) (q (q (q (q (w 0x1d4c09d832102d2 0x87407581f281df 0x46c02280e901de 0x99c3c3855511f2) (w 0x1c406b81d301c6 0x19441d80fd0302 0x2ec3a9871f007a 0x7e005801f0092)) (q (w 0x3ae0728135031d 0x3be01e80d7038e 0x5d44b480d90011 0x3be05d803d01de) (w 0x3b454280d50685 0x1fc0d740d58a7a 0x7242fa85f30012 0xdf43c38425013e))) (q (q (w 0x122c07780d506f6 0x19400f803d03a6 0x2c02480bb0d62 0x27c0a1807c8013) (w 0x12406e815900fe 0xf400480710176 0x50435a40098016 0x3740ac8079003f)) (q (w 0x1fc1ac80c2807b 0x7242d982cf05ca 0x1d7c08b815d0372 0x45a024c03d0046) (w 0x612004c0090176 0x2203ac5b300ea 0x1fc16740798906 0x1fc0a1801280fb)))) (q (q (q (w 0x8f406e8159007a 0x1bb40d480bb80f2 0x1cc00440c380f2 0x6b401480a080e7) (w 0xc640f04029833a 0x1ddc03980190ebe 0x30c03c80650dda 0x640d481188033)) (q (w 0x72200cc0790dda 0x1e401e80dd00fa 0xb3407580a0807b 0x432039c19d035a) (w 0x764168827b08fa 0x1e400c80090d86 0xb9a03ec0650a7a 0x1240d6835b00ea))) (q (q (w 0x8e03c80230ebe 0xa405d404980fa 0x1ddc02487290346 0x41c3af402980f2) (w 0x11f405e804e80fb 0x6740d680a10512 0x2403280790302 0x9ec04185af007a)) (q (w 0x2c02d85cd05a2 0x19429784d90012 0x1b0c00c87770052 0x124394807d00f2) (w 0x902005c0790eee 0x640898311004e 0x11f406f809c804f 0x14f400481d9006a)))))) (q (q (q (q (q (w 0x9c005402980ca 0x1ca401480228017 0x2e00c80790016 0x2e0058079022d) (w 0x2200cc04b0771 0x8cc004c00b0912 0x8e0b880088017 0x9e0bd8173134d)) (q (w 0x22014c38d0011 0x6d400440358aa2 0x1262748008807b 0x22027c5070011) (w 0x13f4004405b89fe 0x1e61c8800880cb 0x2203ec54f0011 0x414004408383e2))) (q (q (w 0x2864918008813b 0x2205dc1e70011 0x84c00440bd856a 0x3564cd80088187) (w 0x2206fc1870011 0x89c00440eb8526 0xc6018800881db 0x22077c12b0011)) (q (w 0x3400440f5845a 0x4161c18008801b 0x22083c3290011 0x81400440418082) (w 0x4661d48008821b 0x2208dc1250011 0x4b40044121826e 0x3160628008824b)))) (q (q (q (w 0x22095c1510011 0x56c004412d8436 0x32e06580088263 0x2209ac23f0011) (w 0x524004410f821e 0x160028008826f 0x22007c00f0011 0x6cc00440cf819e)) (q (w 0x436087810c8013 0x63415c83e5020d 0x1c6a083c2710082 0x1d7c36e87590316) (w 0xb40bf4139866e 0x7ea04ec09d0287 0x4762fa811d066e 0x34075824300e9))) (q (q (w 0x3ae07b835c80eb 0x34a03ac04100e9 0x43408340d38906 0xdcc0df8010820f) (w 0x4d407781890052 0x724082810f0346 0x4d2008c1070b66 0x3be08781a30286)) (q (w 0x26ec19b807301d5 0x47400880ef0646 0x25a4241879c81d7 0x47407580ef82ea) (w 0x4c40d383da81d7 0x1d4061809d00fe 0xcdc0d4800d01ee 0x3ac08e80111376))))) (q (q (q (q (w 0x8c08e80ef01a6 0x4605a81dd016a 0x4c40e485b3001d 0x16cc06a400f820a) (w 0x297203ac1310392 0x23c04b839d0222 0x34e16381830082 0x19bc070817902c9)) (q (w 0x12741a283a302aa 0x3cc3908115124a 0x17410a40d5885a 0x952075c01101c3) (w 0x109407f813303ea 0x95c087803d00ce 0x45c13487530002 0x7fc030812c80cf))) (q (q (w 0x1c40e6809e81df 0x3ac033833301de 0x3ae0ab80678022 0x1d4c00081230db9) (w 0x2411440ef822e 0x60c02080f10572 0x215c21681de8013 0x38c0648061017a)) (q (w 0x186087811700ae 0x9a403080d30ddd 0x24077813b02ce 0x3ac00a811704c2) (w 0x2607a801100ce 0xc01681e90269 0xe07e8275027e 0x13200ac1010ea5)))) (q (q (q (w 0x60c020808f01f2 0x3e40958144805b 0xb42d98041011e 0x3dc01e85a2805b) (w 0x82026c419084a 0x4406840218022 0x123c26640618012 0x5403884251486)) (q (w 0x45c3a987510206 0x35412e81d280cf 0x1e0c358800f0f1e 0x45c03383330ed6) (w 0x441d7818d0042 0x62007c0090122 0x10403a401986fe 0x119405484ce8043))) (q (q (w 0x2ca033c41900ba 0x340208097012a 0x162c1f2805a80eb 0x694085885d12c2) (w 0x1064033809300ea 0x440308041001a 0xdda030c00f0012 0x19e2e084390392)) (q (w 0x104c09081c70b39 0x12c00c83bd073a 0x6601e800d06fe 0xb54523816d01f5) (w 0x26410382f705ea 0x1d54020876104e2 0x16e40f9404b8d52 0x111404980970242)))))))) (q (q (q (q (q (q (w 0x17f42b980190096 0x1504006803d1486 0x1d6438d8001067e 0x24402087530ea2) (w 0x7140e94001822e 0x52c00cc18100e2 0x419987870e3e 0x440078061022e)) (q (w 0xf408f40018012 0xb2004c08f01f2 0x4004c009001a 0x12343af40018022) (w 0x2008c001001f 0x272000c011066e 0x2c0004011807a 0xb624180b68003))) (q (q (w 0x7c4b0404b81b2 0x30c02780650262 0x7dc3ce802902ea 0x13a00fc18d0082) (w 0x1afc014c079026e 0x15cc2fd848f155a 0x1d84043839b0446 0x7a027c18d0082)) (q (w 0x13a00fc04b0906 0x2dc19b8127046a 0x1040c6804b003e 0x7e2e680010396) (w 0x1ad2025c0bb0171 0x1fc0618021034e 0x1e740ba8073001a 0x2d406c801f03ee)))) (q (q (q (w 0x46c025404f8906 0x1ac188809308e2 0x4e411082690232 0x72c05a801f009e) (w 0x8dc3ce401f8002 0x12e06c805d03ee 0x1740fb8237134d 0x7fc0bb404f81b2)) (q (w 0x7c025804f00ba 0x13e0ff80ce8097 0x35c14d841100bd 0x9a4001810f033e) (w 0x222001c221018a 0x230407e80e9054a 0xc9c2a080530032 0x13c3c380030e3e))) (q (q (w 0x45c3a981d301c6 0x7fc00081cb0096 0xcdc0074003803e 0x59c10640038006) (w 0x2d400080030396 0x2001c0030012 0xd4a007c0030076 0x1d84266842d091e)) (q (w 0x1040818125084a 0x1afa00fc00d0396 0x82400f80210402 0x1d4c05a8071001a) (w 0x1f2c038400d822e 0x3c00683330296 0x1d4a000c0010006 0x39c0004003866a))))) (q (q (q (q (w 0x2d40044001801e 0x60058001001e 0x260f982430309 0x2e0b382490001) (w 0x242df85b30141 0x7dc3ce817500e6 0x132006c48301b2 0xb4006800f80fa)) (q (w 0x59c1f7400d8046 0x36006800e803f 0x3e021835704a1 0x8612683110109) (w 0x43c0c4813d04a5 0x42016c001007a 0x340d1810f006a 0xf4039835c8023))) (q (q (w 0x44244832301ee 0x29420b825a8077 0xd142ba847d090e 0x84402885f9068e) (w 0x1e843bb8729128e 0xbf43af80370f76 0x44c008800d0696 0xde05b80010076)) (q (w 0x106024813100b5 0x2b0c2bc8575018d 0x1f741cf8a41092a 0x242e085b90072) (w 0x1e741f5817500e6 0x11bc37680d903ee 0xbf43d085d50056 0x1d7c00687bb066e)))) (q (q (q (w 0x1f72004c0010022 0x24189802500da 0x401b800d0f76 0x4a401d40098906) (w 0x912008c4890012 0x960c980c1008e 0x44012833703c5 0x18c00f40258012)) (q (w 0x94000816b0626 0x2c4004c0090022 0x1c040401181ee 0x4f4150812f0322) (w 0x11404182550622 0xdec2098429077a 0xc4087859b000a 0xf420c803501da))) (q (q (w 0x42003c00101ee 0x6dc0664011866e 0x14d400380e0803f 0x400687590e36) (w 0x36a003c0090022 0x80c0c0800f039e 0x17ac1af803d0832 0x1c11780f7127a)) (q (w 0x106436e800d0eb2 0x3e00887610012 0x167c2468573015d 0x3401e80f70216) (w 0x147c20980010832 0x243ac86dd073e 0x4006800f000e 0x2400f40078022)))))) (q (q (q (q (q (w 0x6841184007800e 0x8ac05f8a52801f 0x3c3b0839f01e6 0x1401380210ea2) (w 0x1b7429a80350592 0x173c00687590e36 0x400480070342 0x5ac00540058022)) (q (w 0x24003802e8017 0x59c019800a801f 0x24002822f0342 0x2aa002c007001e) (w 0x6c2005c22f0592 0x400b85a9003a 0x3c0fc8760801f 0x2c38d82110376))) (q (q (w 0x1d4400687590342 0xcdc131400b8002 0x2400280070016 0x240038005032e) (w 0x1e05a80058046 0x2601a81330059 0x2340a3801b00f5 0xb2c02c8579068e)) (q (w 0x1441088537128e 0xb7c003800900ee 0x7fc3c18321066e 0x54071813b05a2) (w 0x14000811703a6 0x2e00287ca8013 0x3f40c480e501ad 0x3601e810f0266)))) (q (q (q (w 0xa402088850d89 0x142f5803d00fa 0x3f410781da801f 0x233c0b080190332) (w 0x4358833701c6 0x35c07e4011800a 0x1542d981fd03e6 0xa4231800f00ce)) (q (w 0x22c00880a700fa 0xc9c004803d0bd6 0x38c00680770a6e 0x540e9800b066e) (w 0x4002811703fe 0xb5c03780dc8013 0x1f401483c900d2 0x42007c03d084a))) (q (q (w 0x29c467839f015a 0xfc41f837b001e 0x1dc29b80090146 0x38c0058337001a) (w 0x74c08b81ff002a 0x2601180050002 0x8c3a984830019 0x7f2005c005022e)) (q (w 0x1094065817d0356 0x3607c803d00fa 0x75c0c08231060d 0x38c00680a7119e) (w 0x1f2c01180f90ea6 0x1b8408b800b0e3e 0x26c00280010012 0x15c06f4001800a))))) (q (q (q (w 0x1c404f40018002 0x140038753066e 0x1c410440098002 0x2419980030d7e) (w 0x260028001000e 0x4002833704b9 0x1e00280070ea6 0x17cc0ca807f0025)) (q (w 0xc0dc81c90bea 0xf400281310666 0x562004c0070012 0xccc001814100e2) (w 0x1c08480050002 0x230012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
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
  intro h22 h28 h30 h44 h46 h56 h58 h60 h62 h64 h74 h89 h93 h95 h106 h120 h126 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u46 (R u30 Z3168 30) 46) 62)
  have u54 := (R u62 (R u46 (R u30 Z3178 30) 46) 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z910,Z1958,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R Z295 u69 69),Z1125,(R u46 Z2340 46),Z3689⟩,⟨Z523,(R (R Z1388 u89 89) u95 95),Z2590,Z3965⟩,⟨Z758,Z1728,(R u120 Z2837 120),Z4049⟩⟩,⟨⟨(R u1 Z44 1),Z952,Z2052,Z3319⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),Z2406,Z3898⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1443 u124 124),Z2641,Z3986⟩,⟨Z790,Z1787,(R u120 Z2910 120),(R Z4085 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z999,(R u46 Z2135 46),Z3424⟩,⟨Z387,Z1222,(R u46 Z2450 46),Z3920⟩,⟨(R u93 Z631 93),Z1562,(R u60 Z2667 60),(R Z4006 u22 22)⟩,⟨(R u1 Z825 1),Z1852,(R u121 Z2940 121),Z4109⟩⟩,⟨⟨Z183,(R u93 Z1058 93),Z2222,Z3601⟩,⟨Z455,Z1329,(R u57 Z2503 57),Z3945⟩,⟨(R u7 Z710 7),(R (R Z1655 u94 94) u95 95),Z2748,Z4026⟩,⟨(R Z889 u22 22),(R u101 Z1896 101),(R u121 Z3036 121),(R Z4134 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z919,(R u37 (R u7 Z1974 7) 37),(R Z3259 u95 95)⟩,⟨(R u7 Z315 7),Z1129,(R u62 (R u46 Z2345 46) 62),Z3752⟩,⟨Z532,(R (R Z1393 u89 89) u95 95),Z2594,Z3969⟩,⟨Z769,Z1735,Z2850,Z4068⟩⟩,⟨⟨(R u65 Z65 65),Z966,(R u120 Z2057 120),Z3324⟩,⟨(R u7 Z341 7),Z1199,Z2414,Z3903⟩,⟨Z582,(R u93 Z1493 93),Z2645,(R Z3990 u106 106)⟩,⟨Z796,Z1813,(R u57 Z2926 57),Z4089⟩⟩,⟨⟨Z156,Z1007,Z2188,Z3469⟩,⟨(R u1 Z402 1),(R u120 Z1226 120),Z2480,Z3924⟩,⟨(R u93 Z644 93),(R Z1577 u29 29),(R u120 Z2679 120),(R Z4010 u22 22)⟩,⟨(R u65 Z847 65),Z1867,(R (R (R Z2998 u106 106) u124 124) u126 126),Z4116⟩⟩,⟨⟨Z188,(R Z1072 u69 69),Z2267,Z3613⟩,⟨Z493,(R (R Z1338 u74 74) u89 89),(R u121 Z2523 121),Z3949⟩,⟨(R u7 Z720 7),Z1659,(R u120 Z2791 120),Z4033⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),(R u121 Z3040 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z926,(R u101 (R u71 Z2000 71) 101),(R Z3263 u95 95)⟩,⟨(R u71 Z320 71),(R u7 Z1146 7),Z2383,Z3769⟩,⟨Z541,Z1425,(R Z2615 u179 179),Z3973⟩,⟨Z777,Z1754,(R u120 Z2896 120),Z4072⟩⟩,⟨⟨(R Z87 u74 74),Z973,(R u57 Z2076 57),Z3351⟩,⟨(R u71 Z361 71),Z1210,Z2424,Z3909⟩,⟨(R Z593 u74 74),(R (R u93 (R Z1498 u89 89) 93) u94 94),Z2650,Z3994⟩,⟨Z800,Z1822,(R u121 Z2930 121),Z4093⟩⟩,⟨⟨Z160,Z1017,(R (R Z2195 u44 44) u171 171),Z3500⟩,⟨(R (R Z436 u74 74) u89 89),(R u57 Z1239 57),(R Z2485 u110 110),Z3928⟩,⟨(R u46 (R u30 Z671 30) 46),Z1614,(R u120 Z2686 120),Z4017⟩,⟨Z866,(R u37 Z1873 37),(R u60 (R u57 Z3002 57) 60),Z4120⟩⟩,⟨⟨Z285,Z1108,(R u46 (R u37 Z2278 37) 46),Z3645⟩,⟨Z500,Z1355,Z2551,Z3953⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1678 1) 37),(R Z2804 u126 126),Z4038⟩,⟨Z902,(R u46 (R u37 Z1910 37) 46),(R u121 (R u93 Z3144 93) 121),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z945,(R Z2034 u56 56),(R u120 Z3310 120)⟩,⟨(R u71 Z328 71),(R u71 Z1161 71),Z2392,Z3866⟩,⟨Z551,Z1432,(R Z2620 u179 179),(R Z3980 u22 22)⟩,⟨Z782,(R Z1762 u106 106),(R u120 Z2906 120),Z4080⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z994 u28 28) u148 148),(R u121 Z2106 121),Z3385⟩,⟨(R u71 Z366 71),(R u120 Z1217 120),Z2435,Z3914⟩,⟨Z597,(R u30 (R (R Z1521 u22 22) u29 29) 30),Z2657,(R Z4002 u22 22)⟩,⟨Z804,(R (R Z1842 u44 44) u164 164),(R u121 Z2935 121),Z4104⟩⟩,⟨⟨Z179,Z1021,Z2218,Z3546⟩,⟨Z451,Z1288,(R u57 Z2490 57),Z3940⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1650,Z2700,Z4022⟩,⟨Z879,(R u101 Z1889 101),(R u57 Z3012 57),Z4130⟩⟩,⟨⟨Z290,Z1118,(R Z2325 u110 110),Z3663⟩,⟨Z514,(R (R Z1364 u28 28) u155 155),(R (R (R Z2566 u54 54) u58 58) u178 178),Z3960⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),Z2824,Z4042⟩,⟨Z906,(R u101 Z1937 101),Z3231,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z913,(R u37 (R u7 Z1962 7) 37),Z3245⟩,⟨(R u7 Z305 7),(R Z1126 u94 94),(R u62 (R u46 Z2341 46) 62),Z3703⟩,⟨Z525,(R (R Z1389 u89 89) u95 95),Z2591,Z3966⟩,⟨Z764,Z1729,(R u120 Z2839 120),Z4065⟩⟩,⟨⟨(R u1 Z45 1),Z958,(R u120 Z2053 120),Z3321⟩,⟨Z334,(R Z1177 u95 95),Z2408,Z3900⟩,⟨Z577,(R Z1444 u124 124),Z2642,Z3987⟩,⟨Z791,Z1788,(R u120 Z2911 120),(R Z4086 u106 106)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1001,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425⟩,⟨(R u1 Z389 1),(R u120 Z1223 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3921 u106 106)⟩,⟨(R u93 Z635 93),Z1563,(R u120 Z2674 120),(R Z4007 u22 22)⟩,⟨(R u1 Z827 1),Z1861,(R u121 Z2942 121),Z4113⟩⟩,⟨⟨Z184,(R u93 Z1060 93),Z2254,Z3602⟩,⟨Z456,(R (R (R Z1335 u74 74) u89 89) u94 94),Z2511,Z3946⟩,⟨(R u7 Z713 7),(R (R Z1656 u94 94) u95 95),(R u120 Z2780 120),Z4027⟩,⟨Z891,(R u101 Z1898 101),(R u121 Z3037 121),(R Z4135 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z921,(R u101 (R u71 Z1988 71) 101),(R Z3260 u95 95)⟩,⟨(R u7 Z316 7),(R u7 Z1135 7),(R u62 (R u46 Z2346 46) 62),Z3753⟩,⟨Z535,Z1421,Z2600,Z3970⟩,⟨Z771,Z1737,(R u120 Z2889 120),Z4069⟩⟩,⟨⟨(R u65 Z67 65),Z967,Z2059,Z3325⟩,⟨(R u7 Z342 7),(R (R Z1205 u22 22) u56 56),Z2415,Z3904⟩,⟨Z589,(R (R (R u93 (R Z1494 u89 89) 93) u94 94) u95 95),Z2646,Z3991⟩,⟨Z797,Z1814,(R u57 Z2927 57),Z4090⟩⟩,⟨⟨Z157,Z1008,(R (R Z2191 u44 44) u171 171),Z3472⟩,⟨(R Z410 u137 137),(R u120 Z1227 120),(R Z2482 u110 110),Z3925⟩,⟨(R Z647 u69 69),Z1606,(R u120 Z2680 120),(R Z4011 u22 22)⟩,⟨(R u65 Z849 65),Z1868,Z2999,Z4117⟩⟩,⟨⟨Z189,Z1103,(R (R Z2270 u106 106) u124 124),Z3632⟩,⟨Z496,(R (R (R Z1339 u74 74) u89 89) u94 94),(R u121 Z2525 121),Z3950⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z4035⟩,⟨Z897,Z1905,(R u121 Z3041 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z935,Z2011,(R u120 Z3298 120)⟩,⟨(R u71 Z321 71),(R u7 Z1148 7),Z2385,Z3820⟩,⟨Z546,Z1426,(R Z2616 u179 179),Z3974⟩,⟨Z778,Z1757,(R u120 Z2900 120),Z4073⟩⟩,⟨⟨Z88,Z976,(R u57 Z2080 57),Z3353⟩,⟨(R u71 Z362 71),(R u120 Z1212 120),Z2430,Z3910⟩,⟨(R Z594 u74 74),(R u62 (R u30 Z1513 30) 62),Z2651,Z3998⟩,⟨Z801,Z1825,(R u121 Z2931 121),Z4094⟩⟩,⟨⟨Z161,Z1018,Z2211,Z3501⟩,⟨Z443,(R u57 Z1250 57),Z2486,Z3930⟩,⟨Z680,(R u30 Z1620 30),Z2689,Z4019⟩,⟨Z868,(R u37 Z1879 37),(R u60 (R u57 Z3003 57) 60),Z4121⟩⟩,⟨⟨Z287,Z1109,(R u46 (R u37 Z2281 37) 46),Z3647⟩,⟨Z503,Z1358,(R (R (R Z2562 u54 54) u58 58) u178 178),Z3954⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2806,Z4039⟩,⟨Z903,(R u101 Z1932 101),(R u121 (R u93 Z3149 93) 121),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z947,Z2048,(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z330 71),(R u71 Z1165 71),Z2394,Z3868⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1434,Z2630,Z3981⟩,⟨Z785,(R Z1763 u106 106),(R u120 Z2907 120),Z4082⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z995 u28 28) u148 148),(R u121 Z2109 121),Z3386⟩,⟨(R u71 Z368 71),Z1219,(R u46 Z2437 46),Z3916⟩,⟨(R Z598 u74 74),Z1558,(R u60 Z2661 60),(R Z4003 u22 22)⟩,⟨Z809,(R (R Z1843 u44 44) u164 164),(R u121 Z2936 121),(R Z4105 u106 106)⟩⟩,⟨⟨Z180,Z1022,Z2219,Z3550⟩,⟨Z452,(R u30 Z1293 30),(R u57 Z2493 57),(R Z3941 u22 22)⟩,⟨(R (R Z702 u94 94) u110 110),Z1651,(R u37 Z2712 37),Z4023⟩,⟨Z880,(R u101 Z1890 101),(R u57 Z3013 57),Z4131⟩⟩,⟨⟨Z291,Z1121,(R u46 Z2330 46),Z3665⟩,⟨Z515,(R (R Z1365 u28 28) u155 155),(R (R (R Z2567 u54 54) u58 58) u178 178),(R Z3961 u22 22)⟩,⟨(R u71 Z746 71),Z1712,(R Z2829 u56 56),Z4043⟩,⟨Z907,(R u101 Z1938 101),(R (R (R Z3232 u61 61) u64 64) u191 191),Z907⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z914,(R u37 (R u7 Z1971 7) 37),Z3254⟩,⟨(R u7 Z306 7),(R Z1127 u94 94),(R u46 Z2342 46),Z3706⟩,⟨Z526,(R (R Z1390 u89 89) u95 95),Z2592,Z3967⟩,⟨Z765,Z1732,(R u120 Z2841 120),Z4066⟩⟩,⟨⟨(R u65 Z62 65),Z961,(R u120 Z2054 120),Z3322⟩,⟨(R u7 Z339 7),Z1182,Z2409,(R Z3901 u22 22)⟩,⟨Z578,(R Z1445 u124 124),Z2643,Z3988⟩,⟨Z794,Z1791,(R u57 Z2920 57),Z4087⟩⟩,⟨⟨Z141,Z1002,Z2170,Z3427⟩,⟨(R u1 Z395 1),(R u120 Z1224 120),Z2468,(R Z3922 u106 106)⟩,⟨(R u93 Z637 93),Z1571,Z2676,(R (R Z4008 u22 22) u106 106)⟩,⟨(R u65 Z840 65),Z1865,(R u121 (R Z2945 u89 89) 121),(R Z4114 u106 106)⟩⟩,⟨⟨Z185,(R u93 Z1064 93),Z2256,Z3604⟩,⟨Z459,(R (R Z1336 u89 89) u94 94),(R u121 Z2516 121),Z3947⟩,⟨(R u7 Z714 7),(R Z1657 u95 95),(R u120 Z2783 120),Z4028⟩,⟨Z892,(R u101 Z1899 101),(R u121 Z3038 121),(R Z4139 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z922,(R u101 (R u71 Z1997 71) 101),(R Z3261 u95 95)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1137 7),(R u62 (R u46 Z2348 46) 62),Z3754⟩,⟨Z538,Z1422,Z2606,(R Z3971 u106 106)⟩,⟨Z775,Z1750,(R u120 Z2890 120),(R Z4070 u106 106)⟩⟩,⟨⟨(R u65 Z68 65),Z969,(R u57 Z2067 57),Z3327⟩,⟨(R u7 Z343 7),(R (R Z1206 u22 22) u56 56),Z2418,Z3905⟩,⟨Z590,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95),Z2647,Z3992⟩,⟨Z798,Z1817,(R u57 Z2928 57),Z4091⟩⟩,⟨⟨Z158,Z1009,(R (R Z2193 u44 44) u171 171),Z3488⟩,⟨(R u65 Z424 65),(R u120 Z1228 120),(R Z2483 u110 110),Z3926⟩,⟨Z652,(R u30 Z1608 30),Z2683,(R Z4012 u22 22)⟩,⟨(R Z859 u89 89),Z1869,(R u60 (R u57 Z3000 57) 60),Z4118⟩⟩,⟨⟨Z192,Z1105,(R (R Z2273 u106 106) u124 124),Z3635⟩,⟨Z497,Z1341,(R u121 Z2529 121),(R Z3951 u106 106)⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),(R u120 Z2795 120),Z4036⟩,⟨Z899,(R u37 Z1906 37),(R u121 Z3142 121),Z4146⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z940,Z2022,(R u120 Z3299 120)⟩,⟨(R u71 Z322 71),(R u7 Z1149 7),Z2388,Z3823⟩,⟨Z547,Z1428,(R Z2618 u179 179),Z3975⟩,⟨Z779,(R Z1759 u106 106),(R u120 Z2903 120),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z982,Z2086,Z3382⟩,⟨(R u71 Z364 71),Z1213,Z2432,Z3912⟩,⟨(R Z595 u74 74),(R u62 (R u30 Z1516 30) 62),(R u60 Z2655 60),(R Z3999 u22 22)⟩,⟨Z802,Z1828,(R u121 Z2932 121),Z4102⟩⟩,⟨⟨Z163,Z1019,Z2214,Z3505⟩,⟨Z444,(R u57 Z1251 57),(R Z2487 u110 110),Z3938⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2692 120),Z4020⟩,⟨Z873,(R u37 Z1880 37),(R u57 Z3010 57),Z4122⟩⟩,⟨⟨Z288,Z1112,(R u101 Z2317 101),Z3651⟩,⟨Z509,(R (R Z1362 u28 28) u155 155),(R (R (R Z2563 u54 54) u58 58) u178 178),Z3955⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2817,Z4040⟩,⟨Z904,(R u101 Z1934 101),(R u121 (R u93 Z3150 93) 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z948,(R u120 Z2049 120),Z3317⟩,⟨(R u71 Z331 71),(R u71 Z1167 71),Z2401,Z3896⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1437,Z2633,Z3982⟩,⟨Z787,Z1765,(R u120 Z2908 120),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z996 u28 28) u148 148),(R u46 Z2124 46),Z3388⟩,⟨(R u71 Z370 71),Z1220,(R u46 Z2439 46),Z3918⟩,⟨Z599,Z1559,(R u60 Z2662 60),(R Z4004 u22 22)⟩,⟨Z811,(R (R Z1844 u44 44) u164 164),(R u121 Z2937 121),Z4107⟩⟩,⟨⟨Z181,(R u93 Z1051 93),Z2220,Z3559⟩,⟨Z453,(R u30 Z1305 30),(R u57 Z2497 57),Z3942⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z1653 u94 94) u95 95),(R u101 Z2736 101),Z4024⟩,⟨Z884,(R u101 Z1892 101),(R u57 Z3014 57),(R Z4132 u106 106)⟩⟩,⟨⟨Z292,(R Z1123 u94 94),(R u62 (R u46 Z2332 46) 62),Z3666⟩,⟨Z520,(R (R Z1366 u28 28) u155 155),Z2588,Z3962⟩,⟨(R u71 Z749 71),Z1726,(R u120 Z2833 120),Z4044⟩,⟨Z908,(R u101 Z1941 101),(R (R (R Z3233 u61 61) u64 64) u191 191),Z908⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z917,(R u37 (R u7 Z1973 7) 37),Z3258⟩,⟨(R u7 Z314 7),(R Z1128 u94 94),(R u62 (R u46 Z2343 46) 62),Z3750⟩,⟨Z529,(R Z1391 u89 89),Z2593,Z3968⟩,⟨Z768,Z1734,Z2843,Z4067⟩⟩,⟨⟨(R u65 Z64 65),Z964,Z2055,Z3323⟩,⟨(R u7 Z340 7),Z1187,Z2411,(R Z3902 u22 22)⟩,⟨Z579,(R Z1446 u124 124),Z2644,Z3989⟩,⟨Z795,Z1799,(R u57 Z2922 57),Z4088⟩⟩,⟨⟨Z155,Z1004,Z2185,Z3430⟩,⟨(R u1 Z401 1),Z1225,Z2470,Z3923⟩,⟨(R u93 Z641 93),Z1572,Z2677,(R Z4009 u22 22)⟩,⟨(R u65 Z843 65),Z1866,(R u121 Z2981 121),(R Z4115 u106 106)⟩⟩,⟨⟨Z187,(R u93 Z1067 93),Z2258,Z3610⟩,⟨Z460,(R (R (R Z1337 u74 74) u89 89) u94 94),(R u121 Z2519 121),Z3948⟩,⟨(R u7 Z716 7),(R Z1658 u94 94),Z2786,Z4029⟩,⟨Z894,(R u101 Z1901 101),(R u121 Z3039 121),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z924,(R u101 (R u71 Z1999 71) 101),(R Z3262 u95 95)⟩,⟨(R u71 Z319 71),(R u7 Z1139 7),Z2382,Z3756⟩,⟨Z540,Z1423,Z2613,Z3972⟩,⟨Z776,Z1751,(R u120 Z2893 120),Z4071⟩⟩,⟨⟨(R u65 Z71 65),Z970,(R u57 Z2074 57),Z3328⟩,⟨(R u7 Z344 7),Z1209,Z2420,Z3906⟩,⟨Z591,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95),(R u60 Z2649 60),Z3993⟩,⟨Z799,Z1818,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),Z4092⟩⟩,⟨⟨Z159,Z1011,(R (R Z2194 u44 44) u171 171),Z3495⟩,⟨(R u65 Z431 65),Z1229,(R Z2484 u110 110),Z3927⟩,⟨(R u46 (R u30 Z668 30) 46),(R u30 Z1609 30),(R u120 Z2685 120),(R Z4016 u22 22)⟩,⟨Z864,Z1870,(R u60 (R u57 Z3001 57) 60),Z4119⟩⟩,⟨⟨Z284,Z1106,(R (R Z2275 u106 106) u124 124),Z3644⟩,⟨Z499,Z1353,Z2541,Z3952⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1677 1) 37),Z2798,Z4037⟩,⟨Z901,(R u46 (R u37 Z1907 37) 46),(R u121 Z3143 121),Z4147⟩⟩⟩,⟨⟨⟨Z35,Z943,Z2029,Z3300⟩,⟨(R u71 Z327 71),(R u71 Z1158 71),Z2389,Z3854⟩,⟨Z548,Z1431,(R Z2619 u179 179),Z3979⟩,⟨Z780,(R Z1760 u106 106),(R u120 Z2904 120),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),Z3384⟩,⟨(R u71 Z365 71),(R u120 Z1215 120),Z2434,Z3913⟩,⟨(R Z596 u74 74),(R u62 (R u30 Z1519 30) 62),(R u60 Z2656 60),(R Z4000 u22 22)⟩,⟨Z803,(R (R Z1839 u44 44) u164 164),(R u121 Z2933 121),Z4103⟩⟩,⟨⟨Z178,Z1020,Z2217,Z3545⟩,⟨Z450,(R Z1256 u29 29),Z2488,Z3939⟩,⟨(R (R Z700 u74 74) u110 110),Z1649,(R Z2697 u124 124),Z4021⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u57 Z3011 57),Z4123⟩⟩,⟨⟨Z289,Z1115,(R u101 Z2320 101),Z3661⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3959⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),Z2821,(R Z4041 u106 106)⟩,⟨Z905,(R u101 Z1935 101),Z3211,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z950,(R u120 Z2051 120),Z3318⟩,⟨(R u71 Z332 71),(R u71 Z1171 71),Z2404,Z3897⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1442 u124 124),Z2639,Z3984⟩,⟨Z788,Z1773,(R u120 Z2909 120),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z997,Z2126,Z3390⟩,⟨Z386,(R u120 Z1221 120),Z2444,Z3919⟩,⟨(R u93 Z628 93),Z1560,Z2663,(R Z4005 u22 22)⟩,⟨(R u1 Z814 1),Z1845,(R u121 Z2939 121),Z4108⟩⟩,⟨⟨Z182,(R u93 Z1054 93),Z2221,Z3598⟩,⟨Z454,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2499 57),Z3943⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z1654 u94 94) u95 95),(R u101 Z2742 101),(R Z4025 u106 106)⟩,⟨(R Z885 u22 22),(R u101 Z1895 101),(R u57 Z3015 57),(R Z4133 u106 106)⟩⟩,⟨⟨Z293,(R Z1124 u94 94),(R u62 (R u46 Z2335 46) 62),Z3670⟩,⟨Z522,Z1375,Z2589,Z3963⟩,⟨(R Z754 u95 95),Z1727,(R u120 Z2836 120),Z4045⟩,⟨Z909,(R Z1957 u110 110),(R (R (R Z3234 u61 61) u64 64) u191 191),Z909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
