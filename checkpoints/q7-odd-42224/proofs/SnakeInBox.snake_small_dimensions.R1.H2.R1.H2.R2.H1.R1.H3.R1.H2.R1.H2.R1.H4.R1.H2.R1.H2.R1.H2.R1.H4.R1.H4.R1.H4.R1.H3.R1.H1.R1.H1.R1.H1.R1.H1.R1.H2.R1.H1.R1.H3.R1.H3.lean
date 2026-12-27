import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2446505 : Store4 := (node (node (node (node (node (lf 286739) (lf 104465887019174) (lf 16846266603) (lf 138548935098396)) (node (lf 99516071190661) (lf 15705260236) (lf 1728691) (lf 139654889193596)) (node (lf 10805813401) (lf 119311441764505) (lf 3490073) (lf 10805813401)) (node (lf 10994736874783114616866) (lf 123709890896033) (lf 3424615) (lf 10994736874783114616866))) (node (node (lf 13221666949) (lf 1482909) (lf 132507057823917) (lf 131953475846196)) (node (lf 963870386419851410) (lf 62128917192781) (lf 8255135803) (lf 963870386419851410)) (node (lf 8338730055520019054755) (lf 14967070931) (lf 3506485) (lf 8338730055520019054755)) (node (lf 11879702699) (lf 15772475619) (lf 3424627) (lf 11879702699))) (node (node (lf 11678236816) (lf 12819292335) (lf 132507192058031) (lf 131953878499386)) (node (lf 10404368998033204142098) (lf 12470404365078758055954) (lf 2089087) (lf 10404368998033204142098)) (node (lf 12148056197) (lf 123709890928797) (lf 3195211) (lf 12148056197)) (node (lf 11879686289) (lf 1062977070777794724) (lf 3506557) (lf 11879686289))) (node (node (lf 1220629) (lf 1459212463857246212) (lf 1085498367919587504) (lf 139652204838996)) (node (lf 6375858207) (lf 990910679573217476) (lf 3252619) (lf 6375858207)) (node (lf 11879637157) (lf 140202833862815) (lf 3490135) (lf 11879637157)) (node (lf 12282388643) (lf 66528037642343) (lf 123155503644696) (lf 12282388643)))) (node (node (node (lf 1335443) (lf 3691421721) (lf 62129722712165) (lf 1409068)) (node (lf 7822230220957683957892) (lf 7315529805) (lf 16712007896) (lf 7822230220957683957892)) (node (lf 123705863905425) (lf 136904298930389) (lf 3178785) (lf 123705863905425)) (node (lf 1417261) (lf 1013431976714698912) (lf 3211631) (lf 1417261))) (node (node (lf 9731907717) (lf 2072733) (lf 9298240007368015970476) (lf 102266795671606)) (node (lf 88520954929289) (lf 132506252353741) (lf 16980598971) (lf 88520954929289)) (node (lf 55528894275619) (lf 68725987057755) (lf 3359035) (lf 55528894275619)) (node (lf 16040452263) (lf 57731139264581) (lf 3424633) (lf 16040452263))) (node (node (lf 5436219409) (lf 17114325151) (lf 1144046262788374702) (lf 1753174)) (node (lf 10478164982626875818004) (lf 981902380739747986) (lf 1720444884026638398) (lf 10478164982626875818004)) (node (lf 8412526040113556504708) (lf 9298167940976811344076) (lf 3457357) (lf 8412526040113556504708)) (node (lf 1974449) (lf 61029942616135) (lf 3408255) (lf 1974449))) (node (node (lf 29139004497941) (lf 125908377182341) (lf 1007715) (lf 138552827412566)) (node (lf 14966579351) (lf 1761367) (lf 3416479) (lf 14966579351)) (node (lf 15637815463) (lf 1144036915530088606) (lf 3375457) (lf 15637815463)) (node (lf 3557072917) (lf 16712016103) (lf 94568469331996) (lf 3557072917)))) (node (node (node (lf 4630683653) (lf 171527438237720) (lf 62129722662957) (lf 136350985551916)) (node (lf 100615582834835) (lf 15906513101) (lf 16712007896) (lf 100615582834835)) (node (lf 2617548835) (lf 1117015867454570708) (lf 3195179) (lf 2617548835)) (node (lf 15906218125) (lf 6913040483) (lf 3342703) (lf 15906218125))) (node (node (lf 24740957921293) (lf 69823216705583) (lf 69826572574827) (lf 123157516910646)) (node (lf 720660063086346376) (lf 131956429430988) (lf 2072701) (lf 720660063086346376)) (node (lf 55528894275589) (lf 53332555702301) (lf 3178821) (lf 55528894275589)) (node (lf 62125695672337) (lf 13134550210374361710628) (lf 3539321) (lf 62125695672337))) (node (node (lf 14026940553) (lf 1564849) (lf 13577312605488510992464) (lf 1966192)) (node (lf 121506572181645) (lf 1531274456545771540) (lf 140204511707326) (lf 121506572181645)) (node (lf 11745419427) (lf 1826911) (lf 3227987) (lf 11745419427)) (node (lf 3557187603) (lf 1071984270166999238) (lf 3539327) (lf 3557187603))) (node (node (lf 46731190509573) (lf 21878194247) (lf 811059) (lf 138553766936676)) (node (lf 53328528793629) (lf 1540282755446259734) (lf 3547567) (lf 53328528793629)) (node (lf 96768164659336) (lf 1585320401457250336) (lf 3514795) (lf 96768164659336)) (node (lf 1499191) (lf 1117024664621465828) (lf 1277980) (lf 1499191)))) (node (node (node (lf 13221568645) (lf 1532077) (lf 132507057873069) (lf 1474612)) (node (lf 118209782161559) (lf 15906611405) (lf 8523833451) (lf 118209782161559)) (node (lf 12013838499) (lf 6107586587) (lf 3375413) (lf 12013838499)) (node (lf 7449485359) (lf 6913024035) (lf 3457393) (lf 7449485359))) (node (node (lf 148437157003280) (lf 12819325111) (lf 13503521126143666995246) (lf 138550679928886)) (node (lf 972865490711117960) (lf 5839167571) (lf 1711436586065690716) (lf 972865490711117960)) (node (lf 15369281699) (lf 123709890978005) (lf 3227975) (lf 15369281699)) (node (lf 1450159) (lf 1062977070778040516) (lf 3391869) (lf 1450159))) (node (node (lf 1204243) (lf 55531042086981) (lf 132507192107185) (lf 125358553464916)) (node (lf 6375612447) (lf 121510599237843) (lf 1148555359906676926) (lf 6375612447)) (node (lf 15503581351) (lf 69825498701855) (lf 3490133) (lf 15503581351)) (node (lf 12282405043) (lf 1071983720075411622) (lf 100065759117336) (lf 12282405043))) (node (node (lf 99516071190675) (lf 181426532859980) (lf 2056403) (lf 138554572243056)) (node (lf 10805829789) (lf 972895731106496662) (lf 3244303) (lf 10805829789)) (node (lf 127555161325704) (lf 123710025212065) (lf 3457381) (lf 127555161325704)) (node (lf 105015642841255) (lf 7449960491) (lf 125354795368476) (lf 105015642841255))))) (node (node (node (node (lf 141839281831940) (lf 104465887019158) (lf 15906726059) (lf 139648446742556)) (node (lf 117108257235077) (lf 1679437) (lf 137454121795762) (lf 117108257235077)) (node (lf 10805813393) (lf 136904298930391) (lf 3195163) (lf 10805813393)) (node (lf 129204361715875) (lf 123709622460577) (lf 3457383) (lf 129204361715875))) (node (node (lf 13221798021) (lf 2072757) (lf 132507057627309) (lf 136351522422836)) (node (lf 1253401) (lf 53331750395921) (lf 17114833147) (lf 1253401)) (node (lf 1351717) (lf 16846151899) (lf 3522869) (lf 1351717)) (node (lf 12819243183) (lf 15504007331) (lf 3252619) (lf 12819243183))) (node (node (lf 1187857) (lf 12819292319) (lf 140203907735727) (lf 138550948364346)) (node (lf 10404369013426501148690) (lf 14430150867) (lf 1720444884832075870) (lf 10404369013426501148690)) (node (lf 15369412773) (lf 139103322218701) (lf 3244363) (lf 15369412773)) (node (lf 16174686381) (lf 1892455) (lf 3539325) (lf 16174686381))) (node (node (lf 15944596496403) (lf 1459221259950268420) (lf 1085498367919390896) (lf 125358687682646)) (node (lf 10805829783) (lf 990910679573217428) (lf 3293443) (lf 10805829783)) (node (lf 11208532105) (lf 140202699579551) (lf 3359067) (lf 11208532105)) (node (lf 12282388627) (lf 66528037642341) (lf 125354526933016) (lf 12282388627)))) (node (node (node (lf 10872832132) (lf 8120623157) (lf 62129722712109) (lf 116559775957036)) (node (lf 1237015) (lf 100344827939109294114897932) (lf 2040040) (lf 1237015)) (node (lf 15100813465) (lf 123709622493337) (lf 3309861) (lf 15100813465)) (node (lf 11068532859376786243596) (lf 1013431976446263456) (lf 3244399) (lf 11068532859376786243596))) (node (node (lf 10268778629) (lf 1135009372759752860) (lf 9298226494919463764140) (lf 1490998)) (node (lf 119307817394327) (lf 123709085556881) (lf 17114816747) (lf 119307817394327)) (node (lf 29140078338053) (lf 68725718605909) (lf 3391803) (lf 29140078338053)) (node (lf 16040583343) (lf 57731139018789) (lf 3449251) (lf 16040583343))) (node (node (lf 9731940489) (lf 140200551866551) (lf 1144045712696983726) (lf 1835104)) (node (lf 10478164982626875768844) (lf 1744981) (lf 140204578824383) (lf 10478164982626875768844)) (node (lf 1368103) (lf 9298167940976811344028) (lf 3178833) (lf 1368103)) (node (lf 1466419) (lf 13208364209916567371846) (lf 3441023) (lf 1466419))) (node (node (lf 46731190542357) (lf 116561924366468) (lf 1007699) (lf 126459138850916)) (node (lf 14966841503) (lf 1540282755446358086) (lf 3449251) (lf 14966841503)) (node (lf 15637733513) (lf 1843297) (lf 3408225) (lf 15637733513)) (node (lf 1387137825643986964) (lf 16175145189) (lf 98966515908636) (lf 1387137825643986964)))) (node (node (node (lf 4630814725) (lf 11585104751532957909034) (lf 68727060930605) (lf 139649520484396)) (node (lf 118207768879251) (lf 14832738501) (lf 2056315) (lf 118207768879251)) (node (lf 6644080675) (lf 1008925627905638552) (lf 3309867) (lf 6644080675)) (node (lf 8707655931444491223180) (lf 7181475939) (lf 3375473) (lf 8707655931444491223180))) (node (node (lf 24740957888517) (lf 69823216705567) (lf 69826572574823) (lf 125356540198966)) (node (lf 972865490711134356) (lf 123159329734800) (lf 1711436586065690716) (lf 972865490711134356)) (node (lf 10773348923200854310916) (lf 68725987057693) (lf 3195205) (lf 10773348923200854310916)) (node (lf 1369121227842879504) (lf 13134568224772871192612) (lf 3187075) (lf 1369121227842879504))) (node (node (lf 11879587985) (lf 1564833) (lf 13577312605488510992432) (lf 2031736)) (node (lf 14832345237) (lf 1531270608053633044) (lf 140204511576254) (lf 14832345237)) (node (lf 12282290339) (lf 69825498701915) (lf 3375445) (lf 12282290339)) (node (lf 3959873587) (lf 1071984270166999206) (lf 85772107743256) (lf 3959873587))) (node (node (lf 46732801187861) (lf 21878325319) (lf 679987) (lf 139653278580836)) (node (lf 53328528777241) (lf 122610110881943) (lf 3178761) (lf 53328528777241)) (node (lf 127555161342116) (lf 1585320401323032608) (lf 3375461) (lf 127555161342116)) (node (lf 3691405335) (lf 7449976939) (lf 116558702215196) (lf 3691405335)))) (node (node (node (lf 10000375941) (lf 1532061) (lf 139104127639781) (lf 116560312827956)) (node (lf 118209782145171) (lf 14832738445) (lf 8523833435) (lf 118209782145171)) (node (lf 15235063971) (lf 104576584825608357357961242) (lf 3391797) (lf 15235063971)) (node (lf 7449468971) (lf 15504023779) (lf 3482023) (lf 7449468971))) (node (node (lf 1302673) (lf 12819325103) (lf 132507192090855) (lf 1523770)) (node (lf 32437673631771) (lf 6107603027) (lf 208915598770268) (lf 32437673631771)) (node (lf 12148121765) (lf 139103322218715) (lf 3293511) (lf 12148121765)) (node (lf 16174686383) (lf 1062977070778040484) (lf 3416479) (lf 16174686383))) (node (node (lf 1812127763) (lf 46734412128261) (lf 132507057856721) (lf 131955623329876)) (node (lf 2080595991) (lf 121510330785941) (lf 3162371) (lf 2080595991)) (node (lf 15503646887) (lf 12913153249393756520478) (lf 3359063) (lf 15503646887)) (node (lf 12148170915) (lf 1908841) (lf 102264782405656) (lf 12148170915))) (node (node (lf 117108257235091) (lf 1794253) (lf 2056371) (lf 139654083887216)) (node (lf 10805829785) (lf 999917328870719638) (lf 3260687) (lf 10805829785)) (node (lf 32438747504683) (lf 123710025179297) (lf 3506533) (lf 32438747504683)) (node (lf 105015642841239) (lf 109412288176133265261609002) (lf 126454307012636) (lf 105015642841239))))) (node (node (node (node (lf 1204357) (lf 100617260679318) (lf 16846282987) (lf 98967589650476)) (node (lf 117110136316053) (lf 5436448837) (lf 2039929) (lf 117110136316053)) (node (lf 15100813469) (lf 123709622509721) (lf 3277083) (lf 15100813469)) (node (lf 1053944579064430763) (lf 1013431976714764496) (lf 3506535) (lf 1053944579064430763))) (node (node (lf 145136608681988) (lf 1417373) (lf 139104127590605) (lf 138550545711156)) (node (lf 10330320810210796666888) (lf 62128917192721) (lf 16980599019) (lf 10330320810210796666888)) (node (lf 29140078338083) (lf 1810525) (lf 3359031) (lf 29140078338083)) (node (lf 16040468655) (lf 15772442787) (lf 3375481) (lf 16040468655))) (node (node (lf 3288473613) (lf 17114325175) (lf 140203773452463) (lf 139650460008506)) (node (lf 1286173) (lf 14295916691) (lf 1720444884832075838) (lf 1286173)) (node (lf 15369281669) (lf 123709890863261) (lf 3293515) (lf 15369281669)) (node (lf 132503030833297) (lf 61029942616163) (lf 3359103) (lf 132503030833297))) (node (node (lf 29139004465171) (lf 125908377247941) (lf 1085498367650955440) (lf 131955757547606)) (node (lf 12819112095) (lf 972894631594852500) (lf 3326211) (lf 12819112095)) (node (lf 15637733541) (lf 1008928926708973726) (lf 3293535) (lf 15637733541)) (node (lf 1482805) (lf 15638257893) (lf 136349643374616) (lf 1482805)))) (node (node (node (lf 1089541) (lf 8120623129) (lf 68727060930661) (lf 125355869110316)) (node (lf 10256777044239291965458) (lf 14027432133) (lf 2040024) (lf 10256777044239291965458)) (node (lf 15100813457) (lf 136903762026649) (lf 3211559) (lf 15100813457)) (node (lf 11611185293) (lf 1013430876934635680) (lf 3285391) (lf 11611185293))) (node (node (lf 10268844169) (lf 1564735) (lf 1957999) (lf 116560447045686)) (node (lf 119307280507017) (lf 132505178579089) (lf 17114816731) (lf 119307280507017)) (node (lf 55528894341157) (lf 68725987057749) (lf 3522875) (lf 55528894341157)) (node (lf 1450033) (lf 13134568226422340206660) (lf 3473785) (lf 1450033))) (node (node (lf 10805715081) (lf 140200551833775) (lf 1974385) (lf 1867876)) (node (lf 14832378013) (lf 46734814781461) (lf 140203773386943) (lf 14832378013)) (node (lf 56628540203047) (lf 9298154428528259072156) (lf 3211601) (lf 56628540203047)) (node (lf 3691421747) (lf 13208364209916567371814) (lf 3473791) (lf 3691421747))) (node (node (lf 46732801155093) (lf 125358017388676) (lf 1007667) (lf 131956697071716)) (node (lf 1318945) (lf 1540282755446358038) (lf 3482023) (lf 1318945)) (node (lf 15637815461) (lf 1585320401457348688) (lf 3440993) (lf 15637815461)) (node (lf 12148056213) (lf 16712016101) (lf 100066027552796) (lf 12148056213)))) (node (node (node (lf 10000343173) (lf 11585104751532957909018) (lf 68726792429613) (lf 100067638165556)) (node (lf 100615985504407) (lf 15906480325) (lf 8523849851) (lf 100615985504407)) (node (lf 2886000675) (lf 1117012018962530456) (lf 3522861) (lf 2886000675)) (node (lf 3288719399) (lf 6778806307) (lf 3408241) (lf 3288719399))) (node (node (lf 112711552868493) (lf 69823216672815) (lf 62129856897071) (lf 131953610063926)) (node (lf 972861642219094152) (lf 131955422757008) (lf 208915598884972) (lf 972861642219094152)) (node (lf 11611185315) (lf 68725718556749) (lf 3162439) (lf 11611185315)) (node (lf 11879702701) (lf 13134568226422339960868) (lf 3219847) (lf 11879702701))) (node (node (lf 14027071633) (lf 12752126112) (lf 13577312604388730732592) (lf 2064508)) (node (lf 14832345229) (lf 12544200348022960848916) (lf 1148555359906676926) (lf 14832345229)) (node (lf 15503515811) (lf 69825498701911) (lf 3391829) (lf 15503515811)) (node (lf 3959840803) (lf 1044962122311188646) (lf 94568200896536) (lf 3959840803))) (node (node (lf 46732801122309) (lf 1753287) (lf 1666398938913718322) (lf 131956831289446)) (node (lf 10625473221738958618640) (lf 999917878962176198) (lf 3162383) (lf 10625473221738958618640)) (node (lf 127554490237064) (lf 123710025212121) (lf 3391845) (lf 127554490237064)) (node (lf 4228309015) (lf 7315742819) (lf 117658213859356) (lf 4228309015)))) (node (node (node (lf 11074117765) (lf 2072763) (lf 139104396091621) (lf 117659824472116)) (node (lf 118209782210711) (lf 15906480269) (lf 8523833403) (lf 118209782210711)) (node (lf 12013854883) (lf 14967087323) (lf 3424565) (lf 12013854883)) (node (lf 4228243495) (lf 15772459235) (lf 3359091) (lf 4228243495))) (node (node (lf 1433745) (lf 12819325087) (lf 140203907735787) (lf 116560715481146)) (node (lf 32437539397651) (lf 5704933395) (lf 16980599021) (lf 32437539397651)) (node (lf 11611185285) (lf 123709890977949) (lf 3342663) (lf 11611185285)) (node (lf 16174686383) (lf 1044961022799544484) (lf 3441021) (lf 16174686383))) (node (node (lf 10134659219) (lf 55530505150469) (lf 132507057856689) (lf 136353669906516)) (node (lf 6375596059) (lf 121510599237781) (lf 3195139) (lf 6375596059)) (node (lf 127005875364007) (lf 140202833862875) (lf 3408215) (lf 127005875364007)) (node (lf 12148170899) (lf 62129454243941) (lf 1245208) (lf 12148170899))) (node (node (lf 117110136283283) (lf 1925325) (lf 1859795) (lf 138555109113976)) (node (lf 15100813471) (lf 123709622509781) (lf 3326223) (lf 15100813471)) (node (lf 32438613270563) (lf 123709890961617) (lf 3359079) (lf 32438613270563)) (node (lf 105015642742935) (lf 16040960235) (lf 131951865233436) (lf 105015642742935))))) (node (node (node (node (lf 1335429) (lf 104465886920854) (lf 1941613) (lf 102266124582956)) (node (lf 117110136283269) (lf 6241787981) (lf 25233924200) (lf 117110136283269)) (node (lf 10805780625) (lf 136903762043033) (lf 3522845) (lf 10805780625)) (node (lf 1053944579064422562) (lf 1013431976714764448) (lf 3391851) (lf 1053944579064422562))) (node (node (lf 84122371432581) (lf 2072749) (lf 8855504637150434525356) (lf 139650057355316)) (node (lf 88520954929301) (lf 1513271052884082704) (lf 16980599003) (lf 88520954929301)) (node (lf 55528357404707) (lf 53332555817045) (lf 3178809) (lf 55528357404707)) (node (lf 12819226791) (lf 1876069) (lf 3408249) (lf 12819226791))) (node (node (lf 5436088337) (lf 17114325167) (lf 1080995317913796782) (lf 1736788)) (node (lf 18143888187405) (lf 14430134419) (lf 1720444884831944766) (lf 18143888187405)) (node (lf 125906229436549) (lf 139103053717709) (lf 3342667) (lf 125906229436549)) (node (lf 1450129) (lf 57731273482311) (lf 3383707) (lf 1450129))) (node (node (lf 46732801122323) (lf 125907840311429) (lf 1085497268139327664) (lf 136353804124246)) (node (lf 12819095703) (lf 990909030104334484) (lf 3350935) (lf 12819095703)) (node (lf 11879637129) (lf 1144037465621479582) (lf 3318163) (lf 11879637129)) (node (lf 3557187605) (lf 16175145191) (lf 138548666662936) (lf 3557187605)))) (node (node (node (lf 4630618117) (lf 8120606745) (lf 62129722662989) (lf 131952938975276)) (node (lf 87421443301523) (lf 14832771277) (lf 16712007896) (lf 87421443301523)) (node (lf 1335331) (lf 136904298930329) (lf 3227943) (lf 1335331)) (node (lf 15906218149) (lf 1859683) (lf 3309935) (lf 15906218149))) (node (node (lf 83572548509828) (lf 69823216705591) (lf 62129856929895) (lf 117659958689846)) (node (lf 88520954912905) (lf 132506252353681) (lf 17114816699) (lf 88520954912905)) (node (lf 55528357404677) (lf 53332555767837) (lf 3547567) (lf 55528357404677)) (node (lf 62125695688749) (lf 13134568226422340206628) (lf 3506553) (lf 62125695688749))) (node (node (lf 11879456905) (lf 140200551833759) (lf 62129856946281) (lf 1884262)) (node (lf 10537312397) (lf 1531274456545771588) (lf 140204511707358) (lf 10537312397)) (node (lf 1324087980348203042) (lf 9298167940976408625308) (lf 3260753) (lf 1324087980348203042)) (node (lf 3959857203) (lf 131407277777063) (lf 3506559) (lf 3959857203))) (node (node (lf 29139004465157) (lf 1630279) (lf 811091) (lf 136354743648356)) (node (lf 18144022470681) (lf 1540278906820018198) (lf 3514795) (lf 18144022470681)) (node (lf 15637717129) (lf 1585320401457348640) (lf 3490145) (lf 15637717129)) (node (lf 99517749035156) (lf 16712081641) (lf 102265050841116) (lf 99517749035156)))) (node (node (node (lf 11074084997) (lf 1532085) (lf 132507057873125) (lf 102266661453876)) (node (lf 118208171548823) (lf 13758931085) (lf 8389615675) (lf 118208171548823)) (node (lf 11208532131) (lf 6376087579) (lf 3178801) (lf 11208532131)) (node (lf 4228259887) (lf 7181492323) (lf 3441009) (lf 4228259887))) (node (node (lf 918828892453707908) (lf 69823216672799) (lf 69826572574767) (lf 136351656640566)) (node (lf 972865490711134344) (lf 1728595) (lf 208915598884956) (lf 972865490711134344)) (node (lf 12148056227) (lf 68725718556701) (lf 3211591) (lf 12148056227)) (node (lf 132503030849709) (lf 130307497681061) (lf 3375485) (lf 132503030849709))) (node (node (lf 7674638256168252833928) (lf 1613893) (lf 132507192107241) (lf 2080894)) (node (lf 4228128799) (lf 1531274456545656852) (lf 140203706269886) (lf 4228128799)) (node (lf 12282355879) (lf 53332690001951) (lf 3424597) (lf 12282355879)) (node (lf 3959840787) (lf 1071984270166769830) (lf 98966247473176) (lf 3959840787))) (node (node (lf 86321931657363) (lf 1884359) (lf 2056419) (lf 136355548954736)) (node (lf 88521357631641) (lf 999917878962176150) (lf 3211535) (lf 88521357631641)) (node (lf 127555161342088) (lf 123710025212113) (lf 3424613) (lf 127555161342088)) (node (lf 11437260579116744491030) (lf 7449960547) (lf 123155772080156) (lf 11437260579116744491030)))) (node (node (node (lf 11074183301) (lf 1482925) (lf 132507057823949) (lf 125356405981236)) (node (lf 963857191877664914) (lf 1712209) (lf 8255266875) (lf 963857191877664914)) (node (lf 15235080355) (lf 14832853203) (lf 3473717) (lf 15235080355)) (node (lf 7449600047) (lf 15369789603) (lf 3391859) (lf 7449600047))) (node (node (lf 1433759) (lf 17114325179) (lf 140203907735783) (lf 125356808634426)) (node (lf 50031738724379) (lf 6107619411) (lf 139105000063196) (lf 50031738724379)) (node (lf 15369347237) (lf 123709890928845) (lf 3162443) (lf 15369347237)) (node (lf 1450157) (lf 1062975421309026468) (lf 3473789) (lf 1450157))) (node (node (lf 14161191059) (lf 55531042021381) (lf 132507057660081) (lf 138552693194836)) (node (lf 4228112407) (lf 119311307415701) (lf 3227907) (lf 4228112407)) (node (lf 1035927981531652258) (lf 140202833862871) (lf 3424599) (lf 1035927981531652258)) (node (lf 12550856883) (lf 66527500755045) (lf 116558433779736) (lf 12550856883))) (node (node (lf 86321931657349) (lf 1925339) (lf 1859763) (lf 139654620758136)) (node (lf 88521223381137) (lf 136903762043093) (lf 3277079) (lf 88521223381137)) (node (lf 58827831877675) (lf 123709890961569) (lf 3408231) (lf 58827831877675)) (node (lf 855784546461073558) (lf 15906726115) (lf 136349911810076) (lf 855784546461073558))))))
set_option maxRecDepth 524288 in
private def p2446505 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb3625882cb06960404192818903ca0b343c38706859b04b420a84bb041616dc2de85c70b5616742ab8577090e11b4166846f07520b3a166c2cd076511b60e48255047e091431442cd839e125c34d82cd08e90bbe10782ef0bb90d3e1f0848685df12c416581890f120c941a582ef02460d3c23682450ab20f04149834904fe12b418e84d90e62111c0d281a902e515661ed878d0e1e12ec209821b0c8111b62ac820b08d915661a781230782095c10581e90c6a0b5c20983cf8ab21bfc25d434f825a1932177c325069e0f3c1228575097616dc2dc85c70b76156c2d3848707b619ac177866587c61932177c15b0402081c23f808b01320f54332826f05720bba2bac415082619b21e7c20b0c6a1a0c31984130347068c2ba434f841618ac1a784b105960d2c08081890f121214122878b079e11fc1cf820304020264048800b00fe1e441e0816b020201fc3c9479180321e4a3c5c78b0406080404881170bc11e2e0a2823c879f12c416581890f120f3c14983be88db0f6c3c843cf864a082c25882cb069604040c48789090a0d2413f84ad063a0efc12b846d00c20eec1ed8791048a13643c583cf088e06940d4823d003205c21e7c3cf04d6081c00c80990f270c4405c47918c6a104c3c7c4bb0f1b068c2dc478b848a080426c81a9079e111a3c4c299085209fc1a44093838e00b405881790dca024c2f0c14500150d3e107834f0bc118c6020844308c60a3c159434f896206240f287870c610d2e1a7827b06951e1e12287430f0e055c020809501f6080c12a81df02ce08ac06980b08f0f0804103847b01320254269831d06c91cc61f2815b0736081c1ea809904e9153639884b68a7f0e6c1ce844a8a6705141dd43298a6614c42da85b30a9a14fc1538279008e0ca41b74785892a131a26dc5b309b6000a3c1c3e3090d1bde21f83d0815f1bdc2dc404d809a0054057802e8f031a9c2db477f892e1df619984b68a8f151c13c477b82ae08023bcc1ff02c607ba384c7090ee51dde0ec81ee8eeb07bc24082e4873315e41d74397872e0e642a14773865a0b423b8c46b05a11dbe16887098ab215c42e084b68dbf12e428e82d08a2f054c36f41c1838206d20d9c1b30a2e00e21b9c0f306e515e638485788a031bfc280476d881a12d2244c3e909111dae27b80388ed313b41d74767851a119a0d0c391079506160d081848ecb056c1004297852e0efa3b1c3e909151d8604d82048ebf01b4169475d8132080a28dc1a30a351d6e2518656815302a40b847598122002a3abc15304011d5639e81450ea705d43a8c3bb077a0a5400c826a8e9f005411e474d813208123a5c3e502e51d2624a8355065a1d1e2638723096d15d62ba85b9075e11a425a47458b8e156a3a1c107038e09523a0c3e3081a1cfe243869709691cf60a2826907791cee04a80408e7310cc1aa84c88e6f0e441d74735854a1152399c49509691a6e0e781eb0d3612d2398c5ab0b791cbe15c82ec8e1b0e441e644eb893a084a236c32d09d607ac2368473096e0b5428ec5bd09df16ac2ab44eb8a3a148427584ef0b7a1564386472d88661142395c54104f11ca60e781ea847b0784363423b847608f2393c355098d06d60da80408e4b129425382808e471b4c2db46e582ee045c0bc457d8dca15f2390c23904051c7e0ab80408e3b10741dd471b8b2e1c6627585a9090d1c5e0ad81748e2b01e40f74713892a105425a4711866e1c3e24b84b68e1b0b5423584b68e17082c2ec47098b3616fa1d8c3b109db13b42bc4707841618ca382c20b0c5918c61058630847b08f4020470382ae1c0612082068dff15c42e044e98aea068e27485a7090d03960d180e50081147e0a981e10409141e0dc815702ed13b60f584ed0a3d13c627885068dfb06e402045958b2a1bee2dd85748df305e40bb811702911bde274856b06e51bd619980ca8de70ae416946f1866e12e2377c32f05ad1bb62d585768dd713ac2ab82d68daf1b5c32646e983921192373c3ed09151b962e385928dc708bc2634435886a10bc370c03904f213dc2da85408dbf080410280e7013d15be2b8856e861b0c3424746dd86de16e42dd856a8db70b0c17c46d98d62165236bc3eb0ca116062d585808dab024410146d38b8e1712368c5ab0b951b3e2d585a88d9b0e6c1f283d28d970f3435385a48d930d541b746c783c6002a2afc2ed0b9616ac2af46c589e2148a361c2c305e91b06042808100f21afe005839f09fb0ef427e83ba8d7b048c0bc44fd852a09aa279c59d08e9009601c802509ea16cc27944e78072139c27e46bb81f6041c02046b9805a177235bc1c902e51a7612481c9008200b434e46b5860e192234dc69b0b791ace27785588d6316ec2dc46af861a1232356c14303dd1aae10586188d5315cc353c5c70af914962e385248d4b000c01c84dd0b6a13da270c3ef0915137e00184e109bd1a8e2cd8578868f0d1c14046a1841618aa34fc5bb0aa9150e001827909be168c2a1469d82ee05e408b815e8d3713ac28e44e58006139c2724699892e12d234bc5b90d2b16ec2d346938b4e1a462dd851a8a2f13d42d985168d1f0784101468d895612b4140468b87be1a260ad864e8d0f04dc0a0800a8d0b0f9c0ad8176829b053421a83cc8ceb0a8419883728cd719d433583e10cd919d61f183df0ce91a0e31983e30c69) (q (ReplayFast.packedGroup 6 0x10d622a8453054a0a8421a456583ba120a06cc0bf01b1158e37585bc85a70af416941d783ae0af41944555845e1312217c221043e17a21e5c42f07950e4e1c98555081e11d22b0c2450405155e1a884c68a1b1094140432782960f32160c3fb0a19036615d832706a60b0206bc0d701b2131a2aac393076a096423a44098866130a1c9c40907260eba2a8c2bb064e0b421b3c36705f1106e212841b0501153e2ca845286cf02741b382f48a9b01ac19782d08a9312743934545893a14ea0d2c1a5088d14ee21984c48a73079c26e82728a6b0d4c1ac86e08a5f076c005451385421b820c0c3f90007000c28981808a5705fc2a1452382f61a9228ac02900ad143e1c983f68a17125c34d40038ace000a27cc5670ac913d62b3853a89e716342a7428b8b460a2a271c5a30a1d13762d1853888eb16d439543fb8b6a137201cc5b300710fd62d98534876714bc28a432b8b560caa194c5bb06510c6e2dd831a875716ec29543978ae2158213cc59b04f10d262cd8598866b166c2c142c18b8e0b02195c5a108e90ca62cf84748637161c1fd42c18ac60c6a145c551058109e62a4828a807313d401c41e789f200e2001c4e3000504ce1ef87368027000411282190025044e219870c8027083c009833700e61774350858900ea121c1ed86a10cae125425b85c30b7a14bc2d585230aae079c16b81eb04ae048c089868303ce07ac091848707b605cc0ad83490ca1044e2de85ab0aae0b5c24385c30a5e148c0f381eb0756048c16882b907b615340b9802d0056055c16680410cc608f437b40758b52169c2d585bb0b7a15543b884b68027083c10585ef0ba617b40e7849700261c3c2db85b90b7a171c2dd85ab0b3a17142b585a70aae162430184870226018403a82790bfa1d04099813f0bf109e622683b30bee09e419485f50132080c058802b04790ca615c8475059e0ea41944279845a0b343a4802d09e617d2089c70f0b7216ec2d3848707b616f42d585570b8614bc291872905ae048c1d58257026617e41e084210bf9004e24b81cf03120cb419583350bee162430183b30bfa1d042fc813f0baa044c2fa82b9026616942e3859d08ea004c03a8067072e17ec0ad874a802716c42978523092e073c00987288267121c1a783db0bf6056c0b94013857216942d485a70b8e16ac2dd859d0b7a155423a873300260fd428582790ace1512089c305013202dc059874f0405004e15c86f308ea004c08981328bab08b4166802d02e205e40ad83db0bf614a629484868767162412a8243059a1a5c157827f0765162612282548a9b121c0f383db0d7a07aa27dc4fb007109e619582788a830e6c1dd44dd89ba000a296c02902e109e619a82788a5310cc2d486d109891446297852c81cb171c294405380a60392281c5b90d2a0d3a238c471075d13de04d820289e7026405843f78b8e13ca1d9c38d07120c141b441b7838a06dc020431784f210e42a085b50b11024e36985a48003024c1fb820f00021752060c02b016d000604986a107ee000425881e50456077c04986a107ee030418b81c7083d0d2e2d484950a990c5e0e382cc83ff00b407c80b90536006c01b40c180020b2c25881e501820d2c1d9825480030004060c20f0ba9000619280c500020b2c258834b04aa034c25882cb0696071c0dc8041012a02c40158167047a07fa000c22d048a08e416686130c0e010c24a81cf0e1e16dc2e385290b8a13ac10a84c50f0a0fe40cd80dd062e00e427b85b50a061444060800103010fde35081bf07ed1bde04e82028d3b11ec10043f787ee18c610785dc87ef12c4165834b04aa0b3411c824509620b2c1a5802d0c6216e42e185bb0a5e169c291863b039e0fdc2434697805a090412282af0d0a03e4225819108c51a363c684b28d0710841e0466d823e04742414509805a02c225cc6970971119e1f5846681eb00e407a84f50b661422335c697096d18c6192870f068a191227dc58d09f515de1aa87848847108c23144d98416083c2ec434d818a0d32047c08f01650d1624a84b68127083c049834509b2195a2adc2b905a1156600c83bc89b307241928495096e16f42d585570b8614bc29185b90b76169c16584b1090e082c0f385dd0c560d2c26a83f787b605dc37281790d16048c1fb864c83cf11cc0f382d087ef05140f5800b00c20fda26ac02d005608f4236c2cd083f080c10080950e3d0fde04880b0876708e41154329892a0d54261836d07ee0a14194826286970404085834a8113007c04443458ca2024c1078325082612ec2dc85bb0b4e0d14243834987c2193a1a2c413097616e42dd85a7090e0f6c20984bb0b7216ec2d385b70b8e1714243820b07c6193432b85dd0c560e6c24a815b0e620f4c116842d09890bbe18f831d05e90b3612182410081024e0498189096207943508245059a134c257868d068a08aa166c37906c2093e12a824d838e1bf2081c24d049e010207cc02d00ad03361f58417073a0eea049c20f05de033425882cb069603e408180d303920fac12a8249048a091c020869d01260e6c13a86f68207072412a82450e1503e61a5810301f207240208631048e110c20f83490d1a0c7426a40cd85de12c4165834b041e0b340e4820b0bb209140668254859b0c9425882cb0696040416685a90b5616f438784bb082a18fc0e4823f04a9) (ReplayFast.packedGroup 6 0xbd4005452d865e14b234ac5a5090d0bae1aa82ea8ccb01e4040800a8cc701dc03f800a8bd707bc0a0826c8b6b12942da45e980fa021c00543638e860d8c269405382b6014c11e82048bab056c368436386c601022e6c15b0da205da2e3c02b04d9168601580b88b3700b4166459582b6081a2b8c2e50acf00641364551816602e404b802d008103fe07f80408a6311141ec41038206107a013c02701710fd613983f50a61014e015815b040e08142a785eb00a602c227bc23d09ee002a1ecc27507b1153e0ad873b0479151e33286508a8b0b1c241426584ca0a0229ac6eb0e950dc61f2839b0dd61d542d143238646120a143c36f050e0dc2186c3e9061914b615c807305a1140624b874089ff1e34388434b8696121a27dc6b10689004e0df801289d312543a044b5882612d2272c3550e5d096e12d853489430244102442f87d6050c35b43cb89d20eba1e0c7190b7a1cca1ddc411013a0f742a743938d3609d21b3c47b0e3d0a46232829108c10cd6263819f0985023627d84ff0119036625080d8862710bc2b842ff85760af4272853d0a8e09c41e542fb81020bd60a081ee81c7038c05042e1807600b405080b6855b1974161866683e3056c0f8402980520ab430c42c1838e14b20efc23903bd0ab6107865283bf077c10041f187ca16820ebc50702ae06e40eb801702e507a6208809d0b2a1cb20ebc03d005e141a0c9c2cd0dee0102036c2010097120417a40298e3a0dac26086190052195424583ed07d2193432782290be2012c0348647032619240368573030f0274088c2270c11027609684110c5d01b624583e90c9e10cc1f6864d0d4e1b4c3838739029608b404e404b845217c424583ed0c9a0fa43278391086612341ed836b01460b2c036831305d20cbc0258227013a18240a5812d08221c1c35483ae813b122c1f6864d07d2193c1c883db0402072c1138609025a10443b4404b872208b411c863b093a15142e485cd0d3e1bec0eb833505ae15440d0825f04e214dc1fd8129072500a63b180a309820dac0c386490326191c03681f104ee193c088864d07da00a4209804b0c12054c0df85e8805310cc19684950ace12cc12b85b70b7a1b4c27787710a760b441a8822d056e1df417d8737013a002c0a283bd08fe08040ab8041038e00a40bc411188660cb424a83dd081a140433186d9032a044409881e9029e0af416041938d360b0c17f83ed07d209dc2cd836704f60c7434a82ad05c1061e24a80a305d209d428b804b0b8e160c21684330c9e056c2ea404b880e1034209864d0c120fb40df813f0bd205e41dd83c102ae0064017839d0096064c10c81868f131e24104820f0c6d1e26311820d0c291c8e391854487a70e8c0aa83d28a2f002428b47878aae0bea3c0c49509891df6163809b05f51dce0a080870eed1dbe3b785e68ee31254261476f841218e23b0c4e10ca11d5e257824b09a11d3e373864c8dbf0ae419b806b0dbd1d26164848289db104409684ed0c5d1c7630c82090c550b8e1628687090207ba136c2e505c60a4c13640af81e60ccc0574587881a161c38e473b82e6005c0bb451783c2145a39bc1e10ead15f62be84528db3103419684530db212ca28ec14502f107a619681e9097614743b9458d88660f742c64709845e15222c6c40d0b190f3e0358337079e0b4236ec06b066e1dba2c0c7090b91157e15c83550b0210cc0a5855e8cc7103438e857b0dda1acc2de86dc8b0b1034331871c8b0310cc38385850b02022c2e58203045a1ce2398c22f0a891cae31682090c351c8615c806b066e105436f470b892a0d54385471f848e110c268471d881a18be1c883dd075d18761aa87450da61cbc0fa87268a03103424a85008b5718bc104861c8a0316ac25940a58a020292385c33301e617b2384c6b10e2516ae21985b70d4e1c1a2c2c35508661c1c2c28581072e172c2d582ec8b8b103421985c50e0f0e441ee83cc88e311c40f5404f82e6013c0ba46ff80e601a42ef46fd892a1df2379c1e30ec11bae0a2813900150a5e14e82968dbb1dc425946db88de0eb2368c1c703720b3402086c3812a081a26dc09906021b6a1ccc3990e25098626d853104c11af620886068d4b025405b40e38172038c05a44e389c6079a0ccc199032a0f3221dc43b07420f4a351c29f08c902be05784ba8d370bfc247469787b6122a34ac2c305fe0b8a341c40d0e65198e2bc87328c5316dc39945fb87360e7c0af40e981d202822fbc41309750c9e216832683a307441fd4437886e10c437045ef85720cb438445ed8dba12da2f5c015003e05d22f4c3ed027e05ca2eac3e907ad171e39187328b8b1e0439941a187ba10cc0d0411387ba044a2ddc32d0975157e1008205045a022c2af84c88937126424d42eb85720baa2dcc4330a76132424c85348937126c37045b58742120a2d9c49b0985144e15285128b5711ac2c145a98446185a2aec69f0ab9168e0b98175009e00ba134c1ef0eea07740ed82688b430e6c1ea459f87d61c72134c2690015167631484970c710cae19585bc8b370bfc361442383be1c82156c02104d9057616682010406057439d41c5838a0ab42114599844217ba2c6c7330db2114a2c3c6a30b7e12d22c1c3550985158e03583370ac61c422b8c5eb044a18122b3c32d0ac612ca22ac1dd0a5d03be05d80ef0191))) (q (ReplayFast.packedGroup 6 0x163a031c0bd00c60322109c4970c8904ae19f83390501019e3738066824b0c3c2464067824a1c94329812b00ce1862095c4bd08ee0fac0e487670771019e3508067028a04e4005812b0ca107c60f886890de609d2095c75b09461294249847b025608b4120844906321a24366412b8406024431841258286019e23684a9084a18ec132875b094e124c23b859f0dce197420d87250cee0efc2a08283052e095c146829304ce10cc11485ff044e01cc30880670c6e08bc09285d1098904960e786c50a2207ac10a821302fa04ac05f80bd0a55019e32e80730866124c1f685e508f2019c2e484c5098608b41a884f7062a0e12033c1cf0d221a7c0f580670ebe04ac092846f0576150c0bf840b063511e60f2802888db109411186e70c4510961118619094e12941408477052e10941df828d041e082c31585dd07db0dac23d846c868f08bc18c426584ca0c8e111861884cb0c8c25284a704ca11dc28683b886470fb425284a704ca11e4191834705cd0c8e23b84a5094e099419183bf0f2604e43c8479380f618c4329479188ee1294253826506460efc3c5c01f00150c8e25284a70a190c8619083228d73071c35c81788f0f088c31c4075865a01d4243477981fa01022f5c1430bd50c26184848c8c9f0e1c02a83848c970c0c2464231893a08c206ec49d01b90dae083864e86230dac18842b386d60aca158c36b05610d961b5836487170e2c32543898712192a1c3c3870c950e161c2864a871b0e3432541098212192a086c10d0c9503f607e864a867b0cf4325433b8676192a19cc3390c950dfe1bf864a8217042c325437b86f6192a17ec2fd0c950c16182864a87030e04325437d86fa192a1c1c3830c950aae155864a855f0abc325437986f2192a1bbc3770c950d861b0864a86bb0d74325435f86be192a154c2a90c950cfe19f864a86870d0c32543418682192a1bac3750c950c2e185864a861f0c3c32543038606192a184c3090c950416082864a8d0b00b438a40a98d76055c05487028b37166c34244a183c6128235bc13702aa0f9c35b476983b604dc0f743cb88d20f2a39fc4970e7d1d962098503097514a608385288ec700b40bc475583b21c0c28486bb059a1de4058474b866e1e3a1ccc3df07220e623a4c10104a90e7e1cf800a85bf0b7c0f740db83b2036a20fc17d0a450b6e24082d905b6107c05c802d08d9107e24086bb020e090420f47478d7602da39cc3a303c2120a2cdc59b0da91c56166825486cf09141b347118db215cc04e464f838e03e206bc35901ae0dba1e1c2170c7509f61e1827c834b0f0c0d245318a62193a364c6c90c9d15062a0864e8dab1b5432743d387a6193a0adc15b0c9d1c3e3b2864e83e307c432742f585ea193a375c6eb0c9d16d62da864e8bab175432746cd8d9a193a2a7c54f0c9d16562ca864e8b9b1734327405380a6193a1ecc3d90c9d0c36186864e8a6b14d4327437186e2193a21dc43b0c9d1b8e3b1864e82bb0574327415982b2193a0aac1550c9d1106220864e888b111432743a38746193a1f3c3e70c9d0f961f2864e87d30fa432744478786111a0afc3c302bd0f5e1eb864e87ab0f5432743d187a2193a21fc43f0c9d0e861d0864e87370e6c327444b8786112a1f8c3c307e109de1e182768d0b1a1432746db87ee1692233c1c908cd16260e48546896b125c25a453f865a1c3a299c3330f1d02ae35d80ab0e05147600f80b086cf07242c487430d760d9c081441d8056147213ec1c9083a0fac23080910e061aec2c48255089614fc166827d0a1201ec2994263893a1b8a119c4ef0465020e24a8345010616da008c01104c51b660e7849d07ed1b561f3854f0ec917de19985f68b03091436a4523893a085427580bb017a148a136c5810aed02d613682e5000a02d2169c1dd00fa0b4a364c11707b1175e3c485d709b313642f2466b874a100c0904555893a155216bc3370966170403586b305ad08ce2b686c8816b006405a40dd8466085406e84c68993076435642318462084c0cd84c484df09ec13f842a80db1a9c3698113034214ec204814b04de08b41a8806c8937130c2648197093515e619986a881c7001400d80a10a1102d607180b48a630564298450582860fac0bc41b58cd60d3a08fc6b10efd013e02781b502e50026004811f09060c8416444f3823e00243a4440f865e03220eac4f30a0905f60ea817d09d50e660968335882a0e620a3c07b0db1008e011800a81071b4c19a40278106009a06dc081028e07ba046c6690132179a02dc0db00b6023216ac259081e0b520adc15b08ee11ec3a683d885ff0ae417f42f588fe0bd2029c3e500a507a61ee81e88a13041c284454187ca1502244c4890c9d13de39b84f685ab1b6c16a4529805a02e21e6c3df0c990c661f08528857b1c4c20a85790265030e18c82bd018506760ce83cc85170a2c1fb45eb83ba1c5227dc4fb0b9116460428711058a0b4e0f781430bd5019e03382d2877710cc1dd42a38a2610e418b85910546139a37bc4330ded1c7e24a87468e33127431d471784da008c1724711810a07bc17d813700151bde35386d3079a11a420446eb87ca1bac38b45338a6609ac1dc46d98106002a06fc0df05d91aa63c684b68d37127426240ff87be1e3207bc6fd0be501fe015807f016203dc07f42b7856e11ac3c342f58746) (q (ReplayFast.packedGroup 6 0x840118103020e1d74328822d014f0f84053410780fe1922081c1030cad028e0818657004602a40ae815302b6023405b80b1039209540bc83db07de194c13b822d00c2041c0a383110c8e121c33185a50b4e028c2f84107820602a40ae815302b6023405b80b100fe072412a82cd02f20f6c1f78653045a0c14141866301f217d400d8167077e00dc113866881471b4c34f832f056e0b4203fc0a902b6023405b810301460c3c32b8653020e194403f808d01520084081815b016202dc051820304a205e41ed82cd045a0ba414180f90036059c01b85f1044e0efc32a407f815205740ad808d0162054c0ab807f081506f601b8167853606f2083c08d0152056c05b80a3061e194c0ad808d00460084081815d040609440bc83db045a052c32b80a788660c6424384690d95024e24380930a91028e05382e902b602a408380a3059a094401680b702f20c441f786508147056c0514107820e05720adc15d02ae056a0aec6d10469041e054815702a6051c083802b0162056e04a81fd0e860102083c0a70152002c32880910392142438a40a78206008401180a70d5e1b9c32b86470abe1932053c0a90206008c083823504aa052c0a982cd03fa194c284814707c2121c2d285a70d3e056c33286630cc2029c313415b86aa1bda083c0a9049a0254128820702ce02c4352868f05d2051c18840a984da02a2081c021020609143a140a78a5a180a051c203004302340108171015207e412a4021811a078423d824d0da203ec121809502d21a9405880210916051c0dc824d06c6134c18883608043093407d808d012a02c403086d102d206fc0e481d9039611fc011823d00420ef4051867b0c4e19cc276861281470764368814b037e07240d680230146188430f860508660f7408984110af9028e368814b037e0724328864d004610cc383857f0df60274304408d83ea059c36840238d1217540118171005600b411e815c80471754011802d02de153c0ae40238046014e03c86868047029c01e81230baa166c34482730e1e1d34102822d048a0244011813507461b24216844904fe0ff420280a3020e17341f483db00a617542cd8425046e0234337878d04c902360ad808d0d06084c3b6408d8cfa0234340415b8b7a1b3c2438652820f16d416d84be81470b2439c408d890e169436984c50796127435e40238d1209cc3a6870f048a0814048822d014e041c2e683e907b6014c09185d50b361094011800b003e007409e8515053e023421686510ca6121c2d285ad0da60d2422880a30ce61a6c31f40a38cae1044262849d0c0d023608380b90b9a0fa402985d50b361a240ad83d9071e0e8413d842705620c2c1be84bf0b9a0fa41ed8053084a028c11b864d011a10341d786ed0df616f42d38683090e19fa046c67d0d02023432f86250c861e0c24e82b9039e1b6a13dc47d051e0aac173831084e707840f180a7020e09cc0fd878b016109ce3a180a782ba0b3423f848103c607842ca8023012a02640208531014d0996338863f0c1a15d434c42378baa166c32840a78b2a026404585cd07d20f6c2ea82550216029c05582e50ca6121c2d287450cae191c2728648846b05c40fac0a90d0907761a1833b050106f613d82a9071203ac1b440f5837a0f9c0ac81728023082c00882850c31004630c820d002207d40ee8235046e08bc23c8355092a0ccc07a85690ad615b43a286d30d621b3c17887710966121c1f9844f079209cc132843881eb0ccc24a8355008e0db415d87450da60bb4178877100720afc29c854b01ea0f241538487051212e215dc5b706890a16008822f05090a1e10685e6850b085c2cc426d83721aea023c04706dd03d621884370a260a1c1b6833101e907761058011045e08742d440118416004424e83c30c3100460ee8011041a082c39383190b961b3c24386190bba0f7c1ed86470ca2193404280db03e717ac25241dd841601f40f98625092a18740ee869483e701f40f984870b4a1b4c2bb865483e701f407b81dd857200441aa87270b92173c1cb872f05d607cc1e3832880fb088c355401184161864008822301ed004603e82b904160d54393861d0b92173c2a985690b4a0e5c243872f05d607cc194801104460772008c2b907ea00420eec32d065e11b430040f7892a127423c401185a20b3c1b683a9050a004203ec20b0c3203dc106826d03ba01f40f7814304160d5411082230caa1e142e486b10dfa1ccc18984150bf109b62ef821f057617ac305826d0cb103de10684a30b92172c35886cf090e088c17a865f044203da17ac2f50bce085c2ed877f0442174a17ac3db010a0bd4252814100561cf42c48178894b1a1c29781ee89471c242bb822308f3085c321446d84421892023c04706d910ee0858254884b1a240ef441b821a03f4020844102b21b320ddc1dd0a89064e166877b032505d61f386890875036e0a180070056107406d81750376057a03cc07901221d52205c07700150c9e3ab832703bd014e02980910dd50fb628184b48783104c1e043bf892a121c35485790b4a0c9415786d30aae0e221dcc7630081097612e86e0870b0e1c147838a870707b40bc433f817a02fc2a141b7836e118a18dc0fd021a010215dc2230cbd0a4e1cd814307ca1d4a146c2af07150a0e15783830e29099e04287170172159c3ba426589ea) (ReplayFast.packedGroup 6 0x2a61ee83910d4e0684054827107ee074429b405d805a017417041f581c20122067c0cf0be107b610d85f0821f003408741eb868217c2082c1050be1079e20a83df0e7d0776148816e825f0ebc1d6812f024e09820e5c0810b41071e24a842d088213141168058838b127c28741c383920fac0eb805883830b7c1de41bf834e09520dec655066605de11085f08237046c0bb41b7841e067e2708652833b08cc2ad419784be02a20c4c40d0dbd00760c4801c832706dc3044191831209ba027c04f0c11063e0e08608830b06240c24037831200da0c6c1890851060e0c8860882df0624215416d837e182201ac0350c1105260c4814882cf06241154165883218220b1c18f0c1105860c68608827704ec304415d892a1a320adc2e304cd05460a182688027004c304414f874a05440c18120828f00fc07d8550800704a4098800280bb02dc02e80b8828b087c304404b8096064a09fc1c50c1104e62108608826b0c1408582c304cd046e372815e8233104c22940ff81fe1c4a06fc35701bd045e0e9822f09d5043e0f8868906e1042619684b2820f125c0e9832a8207070c304410184321822068c4dd03cd033e11286088177138c0a740ab88220442054c39104b20bfa021c22f0085029e1a985b2814b067c0ce40998b62169c36286fb08e10256107809384161774006862a812318c430c408d83621cd203dc3e300f502260f2878909b101fe0ac817080f704b41da407986660dca024c4530092114203ac3e708c9019e2298451032e012602481b280c3052c386868880bf0b0c16281d90d0e07bc04285170bd100ce019803103a6107a02cc0590ef2095202cc10d04a9014e1bf825480871c8c25a402781e6029437e4021844619f200ec109005a015c05c809301a20e32006c4d50042009c00680990de601fa006c021003a041c04880530f16014c00e8107012200842f0801d01720404029800d00b2041c048808b0042010c1b3800b02820182029c02702b609340bb80210272008c029848507e20d9c09b800d00b20074083809101160f6c02f80b90202018632486190cae17c4272855d0a59017e09b82cb00c2022403a82290ca9016600e802702b609340bb8053090a0084011810b00b204e41f88367021e10ec1b4831d059a0abc1c640598042007408580b9003e1d64083401d804e0164250801c80b302ac013815b049a00341658053090a00840038119026a046c02c8367062210ec14182cd01f2059c01b80d507120c841b44059804204e4021c02702b609340bb8053004612141f8401d8156009c0ad824d02ee014c00682cb00461214010800b003a0b34021401d828a007418882af07e1009e010816102ae1aec0678026803b007428a4043862210ea013c021020607b430c80590472040c0308053001a008c010812300f2010c09f82270ce2190c1ef80268087040c01081ed001a0b2c0a980590cc6022402f82cd008607e411c8245045a007c030816102ca052c029802302461be4115806704fa120c1db839d097e023403d81dc811b19ec3228147069d01ee03d80a70c8101ee0e7849d03d60c6428c85210bfa183c07286d30d66107c2758231098e1bbc0bf825a80f300840f6823902ae1aec0a980530962004c331822a80b3040c1018021003e054c363400d801a141c35d811700f60254005805900f2078c048861b020602dc2b0806100ee17cc04680a9040d0236330802300a60084091822d059a08e4021863d039e1ca424e85190d220c6407286d30b4e196c10a80bf017602342a484c50462121c1e2828b03cd0236182808c815302a40104095801a141c04a802080f7045c283802100f6025600f8103012a0934020817703fa1d0a08bc021022e1b44372415b84861b0a03dc07b0015051e3498728827b073c276410f821610ec14682cc812707fc1c6400d8042191c03d8093001605040a2800c8127008409c8137001b003430c407b812201ec08140278a361ca2006c02300a612141f883670cae19341c8827709b61924010816507b6048c0ef863b039e12742508147001a002c08781350e6e182411682cd0732010c32a82290be2009c2948061076207ac28c80e50db213ac10a8523057e05fc0bd80bb04b9009e049830a801b00840b281df0c76073c0118053090a0fc41b386570c9a09dc26d864902da003400f813d0c120e6432a82290be2056c100822d059a094c0218027083e0c2c1d585c90a91056e010848103f61c5c0558254828f008403fc51f0f16040a029c65300fe014c056c6af0c8d01fe010816f00fe02b424740538ca6014c04c8307020f1c0c3a340538ca61d3c32986490572014c30c802100460e4408381470016045c09a873703be182427082450cae18ec3888650828f008c1c882b90ca6014c30c81e30122160438184230206195c35d863b00ee02dc36c85f1061e154c29641078046194c32480530c32008400f813d0206182404a824d09c2194404e81070af608a424686b30be214b4187410780a61864304865500460e44010812307ba02742c285730cae1a9c1228749064e08aa029c0530041040e38186bb0161033e0fe82548153058412a408d859a071c01087030d7601fc058801f050603e40c680cf037901fe0108163005a0b3410340218152056c04680b700fe0084051c6b50ca50086051815d0296)))) (q (q (ReplayFast.packedGroup 6 0xe240008462811f08a40cd40778442119414882af003d017e085802d014209540e4824d037208f411f8447040e091a00fc0a103f2007a02bc23d049901062a38652803f0884122401d8452095200dc0010716118c18e824b043d001e03e865480030a6403e801b0002115c1fe8459000e007c0b981a904ca05e40b9812b0bf61d42003c00108b20ff422b842d00360c9403e84e10bae10ec11680070442194c04d84fb0f01001e0d5825d023600b405040018036001c03e801d0002017c13b84e10036001c2eb807d053200740e4843b080e0c9433e82810c320ce412f865d00e6010424a86f10b7a13bc2ad8667060a0bba020c07d0456028406282af03060daa003c07d0532007400f8007008205140b783eb030e10742f586be808301f414c801d003e001c02f810308ba05bc06d85eb073e0ef40c3826a803f050c0b7813a800f007402f801b053201f40e48007070211941f58264800f072403e8255028a05bc1f58143085e014c0d3800702bd007600d829900fa138413f840107fe007c00e85d702ee0d3402082dd05b21da42b2800a8083138400d801d0392175c00f840307fe059414c81eb03fe00dc00581db026e014c090814f08b605ac02c831b00ae0e2c0758040803b0a6413f841702ca023c1ed845d08b6007403e810b02ee01dc185834c803b006c14c8407064a01f4270843b02160074185834d01aa03e4050865302ba026a050c237046a010200ec22d02160e2c00e835101d6010411a86530e3e026a047c01b082e059413f805f053201f427081c90876042c23282af06fa08ec03b80c501a602cc0738041046a069c0b981230ca60f3404d826903e901de0bb834d007f02140ad401f80be01dc22e83db0802006c203832500fa007c1bc810b0492023c0cf401f800e006c12a803f02be0284015801f02e2039c28e40a1800e006c0af8407064a01f427085d702820b0402080a1046d00fe00d8407064a01f4270803f046a069c00f80a18ca6023e0ae80878bce083431c401f800a00ac0b8801f017202c418280a080ef001c02f801b0392119439d8381037e057a02fc13302ca09fc02f83e700360a6403e84e10272117c1c082af06fa0f4c12a823b010e002c06085d70292031407a8077011e0102060c17703fe0d32043c73b02b2010407380c10bae05dc0a0834d02f2021c171857082730f9c374413380be01f414c816f003613840a286530003026c0958000813718e410586248003186410580010c59017e1f3829900fa04e420b805f0286072420d825508ca0abc11d80c504be0a0202fc299082e07241f3817302b20e6c232837707020abc1be82550082039c1e8828104ea0c7c17b405388ca05e4157802e80970c943c7401b80be003414c832500fa0724099804b059a090c11c8253055e006c0b1827702a60c741ba824b00a6026c16382f882c70f9c344817282a7003402f804b04a60b34157838b00fa08e400d81c902660a6419284e104ee014c3be8315067207ac16e82810eee03140b2405380a6054c005401b8392145406a818300361ddc06240538392138432982c102e60f6c1f5834b0bce002c10781e10c4a0514335816e809707240c9805304aa016408680fd06f2055c380817104ee00bc002804b013d017e0e4805f026708a412a805906f2089c11f405f82c6072414c807d00be05bc099868903e214d2099c3eb0482070a02fc163024600342708653053201f413f841702ea09b4107805f069a05dc0fa80ff0c49017e270865300fa00340918163082e05d4136820f07fe1004203832503b20d142de86ed0266017c30f41d980fa189402fc1d900be120a136c5e7057a178a134c39106690906166824104a20abc12e846484cf08a4123426582de051210cc20d0bb907e61098207050107d60fc861e812b02540fe419383921b520c7c42d0866081410c8244829b10cc2db85bf0d4e1b4c1a4814d081207d429d404f824604b4027818f02b20ee20b3c165032503160628166806f031401b425f867a17c206ac0d50be1034e06985f080ef01dc2f8425d8982112a12dc4c10891092e26083688493133c32b424789a6195a122c4d10cad08fe26b8656847b0d8432b42378492195a11ac2470cad08ce2228656845708fc32b4229848a195a113c4430cad089621e8656844310fc32b421f899a195a10dc4cb0cad08661258656842712b432b42078956195a102c4af0cad080e23782fe800704b400141c3801a070a071c00d01c5047608e84f28013047400440cb865e032a03dc41100f5036e1f580da83ff0b1416941d7801a075a0cdc1d90e1d06060cd818083fb1d8432941fb86ba195a065c06b01e6032a02dc35f0cad009611485f0801f125419684b70b8215bc2db86d301ae170c27880e50ac61b7403580f308e60324065823100b6003c01241f983f2082c006863283f306dc2f141d18a5a028a0c3c085061609a2074c06b00d2186a068c653015702a430c407d833e01f42ee820f064501f60cf800d044601f40548614804f02e405882f301d1005e23f80170ab10096012802680e3162c2c784df09f201c42ad835a8153003435040678646019c2e486fb030d019e055843309860d64262858300ce0f741c885730dda1a9c2cb81a1014a1cb413882a501a1019e21983dd0722027431783ad026204a4054859300cd) (q (ReplayFast.packedGroup 6 0x75406140338bba013c006862b005a00ec19781fd0036193424a80ff042e1bf42e0856f0b6e1b4c06b80e50b7e105431d80d9045e045c2aa817b07f20c5c01982a304b209e2027c02d008b088c32a40418c9a03fc00d4037844600da01dc177005b025430c401f83ba118200dc01f028a18640168061003e006c326803b009e01041078333081a12ec2e1865300d203cc27886f5019203bc05f86970666103425d85bf069216dc35386e3072210d40cc80450365013e0db8650805b00b405585dc805b00ec30c85dd013e177400f802d0083040431d402d80c2006c326801f033e19440b68073081a142c091800d0c5616ec2de86ed09de170c27885b70d4e149424b85ef014604a409881cf066600b407680fb081e010416a865309220fa419f8203038901061ed83dd009d00b612a822d014200b40b88041016d018632a801f022100ee00f80ce806f19f42708678803f193403d803b00ee151c03e8061006e006c00f8057011e021a01dc03b006d007e03e807700f6006c00f86510a8e19543c685f680ab0c0438b85c7028e02e4126807f0d75007e01b806104420f9c0e4829108ca007c02a8051070601d203ec177006d00ee030801b04420f9c0e48461052211940c881f902de007c0288249074200ec0bc836503761a1a03dc223006f186401b864d025a01dc242806100f6083c2eb85e7045210540c98547034501ee054807680cb003404d4037804a01dc03e85470c9a04b400d86510822121c2d885a70b5e16b404c83b30df615bc1a4807300de019403d83af011a0e541fd803701e2031c3b581af0315024e006862c80eb018400d83e70442072403a829108c2095415981f9032208dc284852904920bcc1b2407780c2018e371865280c3006c031864d00c202740bb83df0189018e04e80610126006c326819f0ca205dc2ee80f307ba10441c882170c7619542fb8333092e02bc2c385b70b8616f415081270d4e13c427786ed00c60eb403b812e813b088c030c06101260242030c64d0c32024c00d80b301a6194c3b083dd013a15cc37686a70b7a17dc2f38069027a18ec3b781df031e0182069c6190ca61d84208809d0dda16f40f6863b0d321952059c61901261934012819f0ca2177410e8069015b04f431d4093803602cc32683df015a024c0bb80c580ae1952059c64d0036024c0568391001a18ac32986550d5e123410b8647014618ec29f82b9020d02b611180938156186400d864d03fa027437685bd012617dc32a861903fa024c326821d0c7604f4039809e8127193400d80250126027e05686528127027437685bd082216ec32a40418116010203bc1970a99015e20a8532809711ac06f4041829607da01bc67504c1007631b84e10c69006e00d875b00fa194411180250082044410e863b003a0c6c04f8253006e015c32680e9027a186200ec01b009601043ad801d0446015e18487888097006c3ad801d0082012c326401d84ce015c00e404b84460094074821d0c76044403e86510c3204f43718788806b00d412a404180360c8c04985dd024a194a01bc2330489006e32a801b013e00740b681c90096194200dc01b01a600dc32881c90876038a01bc01b01a6193401b80410096042c3a084970b3a017610685da8097193406983e3003609540d6824d047a08fc216871b02310106242816d028a010201bc485042e00dc020c2550216175a01bc205006b093411e82468037034c32682370142093408680370036105401a865100ee0abc0258388806b03ac00d864d082a00dc050810d045208ac06983e3006a017417e874b0c8d00d607e864c803703ac01b80a1021a08dc1268235045208ac06984850082031415780b307160e2410d8225028a04ac07a824d0036043401680f9006a05841408171063e19b40af404181d600dc050810d045208ac06984850c9a19441f1840d0082051402e80f5860a175a02ec64f070a0e2c192829f097616fc1a48451085a07e41244041821a12140a2804100ba175a01bc0a1021a08dc12682290456034c326805b043e03ac07a80fd0ca20abc231803701c71774106862a806f093407c80e3053a00da07ec0fd0e8208342ce40fd882a03f432385dd00bb043402e40fd87c61d2a07ac21f03f603d4069401b821a09342428041062a0abc00d40f58456193407a80fd0ca10176185805c81fb140431d40f5846e0284157813f02ce0a02020c485008203d430b84ff0c8d03d6009870481d708a4069817701cf1a8430c40d582aa17a2069c64d01a6194c27080d50452027c13386e3047e095410381a481ab192c3b0840d0612138406a823f048e124c10386e3024a069412a81050bba192436f864681ab192c11580a10c76125c06a80eb028a039c32440eb8c961d8420683090b561cac07386df019d035632585dd021a0c3c02e40d3847a0934069809f0039034e11e824d01a609541bd848d0ca5034e069805b0c9a08ac31d849701aa192432980e78612191c39081770e390356115863b092e034c02d864d028a033c30c87890b5608243b08309031218b2069c23d01a608a404f824e81a708f4069824f02161772069c05b014204342ee805d061e194a03bc3db07be01da03ac22100e9027e114800d01fa0c6c0ab870304021a740f1826700b6027a062c1c907ce01da00dc01b0719030610f83888167) (ReplayFast.packedGroup 6 0x5c0f7400184a60002008c0110042008c0088037004e088c0028027042e03dc1a386428043009c0128020806f009c00887868047000c0088041004e008c01b40418f0e009a011c011004e088c1434011802218ac0028027042e000c011801c8023004401fc0250ca50046008862b000a009c10b8495068e0172008c011004e1944009800700c600b40e48033003e014c00a801700c1007e00f800480070014013804b00261944003804f000600c4005808500aa076c02b401d828a009a008c62b000a009c00980110ca2001c01f804f003a012c25240118076009c10b863b0022047c2e4403f8bba08340fe403b82ee009e0128026806b016c1828387070a0bbc1a6402b821600d2000c1c901420abc032846500020302013c027001a0244329402781a2175a011c0430c75003e0078144803f06a412e40198eca0012008c7310009003e1f083c0800b1b8c0088653000a088c0734005804600ac023862b007e0834009803b0082007c14a800f028a01240c6827f0d720d340188219003a0ad400280190216009c1c44049802600ec020801f001e072401880190065011e0bb80228057194c073822301ce003c01d8041042e004c01f802b003e101c12b8177043218b431c859d05ae1762015c00f0092012c0ac81550d76002c0e58081008e00ac188824d012e02c201fc013007d008e05585d6801f01a418680690046003a034c6e3002201a2007c6530d42003a034c089001d000e1cf800280cf061c0014017802e000a032c4670005018e066800280c31ab400140578382000a02ac1510005013e06d8002809717ac00140498526000a023c41d000501061f28002807f1504001403b8736000a01cc4c9000500ce2828002806313f4001402d885e000a014c297000500963738002800f001c36b401f877a000a00ec6c10005006e1f580028027050c0014011821e000a007c619001e000c042839b07ca1cf40f9400f80060e6c1f2873d028611540f780d50b45001e1d380038072003c00880030072001c00d8033001e19343298761002610cc1ee802d0caa125419986fd0b1a171420685b70b7e17040ca86d3069215bc06b80488027006c01c80470ca5000e01c800f0022006c01c8013001e007c001803f00520072001c003003e18640128007022219343b083dd0036003c1c880390066004c00382090076125437e840d0299009601c86528007000c01c86e30c6d000e3718039003e186401881cd0c9a006c01c80330026003c00384950dfa16dc2e1852501ca1b4c362820900821794012863b045e08c408b87090aaa098c10a83f9055a199c1a880bd00060c0417b806f0116060408a81f680831abc2ee4039807202a4020404789c21a241f481d707260f541eb83a104b500fe31686370d5e176201dc65f0bce1abc33e4013859600fc007c013001e191a009c0070026044432a40138076001c00981450c32006c32684950ec2103406786f10b6e1774104862b0dbe1b8c324830300d900ee09280138ca6003c3238007028a0244009801f800e0512009c10b008e1864003801280071ca405e8002801f007c092800f0ca500960038100801f00ec00f864d0616003c0128047800e0444032401f8096011c0038631003d011e023804b8612194a023c03b004a193201dc761008e00ec32940478ec20104329403f802200fc020c631007100fe008803b815200e60038038803f04440a28624802300443298761000e051400f801a8073051430c40118022194c3b080390c8e001c0a286190c9a103400d8495021216f4277803303a2122201cc0110c9a194c3b0840d0036001c24a839107ba00e4049814d0e6500e632683dd07221034006800700361254084814d0c5500ce00380ce806319f4016c007022100463238063000e006c0fe864d0caa019c0808718801f00342c88135010a120405a40078022003c3268007004b13a400d40118caa088c00780110c3218ac006863080231aac007c6530036001c326800f004a1254371839107ba004435386d3022614ec20480a501c2085c31d85870b1a010c09381b101750096022800f8ca6006c32680070c32003c24a812d0b0e1b8a00fc0290bb9003e30c8653000e193400786af0bba1954012821d00d218ec09e86e2801f186400786550ca6009409286ff0dc61934003821d0159003e329800f0dc50046326800700361044314400f8c9a1864096801b000e10440f484330c5e0eec15282a10ae606bc3a286a70da6068405385b9001e09c41aa85830096126a007c5370a7a11d4273849906b21022003c6510c9a013c20a84b1000e006c00781fd0e6603fc2db85bd0da61b3c243820d07b6072431581c702ea007a007c5dd03fa001c01681c902ee085c085800d087608b4007801b0c9a013c38985b70da61e143c085bd09de039424a8007066e18ec315817d03a6045c10a80dd046205fc05e80bf00e2079c21c400f8c8e0c2c01f40078ca207f4016803b000e013c326801b001e1c2c106805701fe1adc32386490c561a2c3b986f30015003e00d86fd0b8215bc2db86d3066612540f2864700821adc2f4800f00220d541088083008e035c01c8526801f0b8c2ee80550c91001e01d801b03fa1934197803301e601ac0ce8007082a125437e82d7079e17b4057820d0b8609641ac84f101960324018800f054e))) (q (ReplayFast.packedGroup 3 0xe400f801508ca01440174009800a009c001849500760ccc37e8579036a17041ed85dd0ca215bc0eb801300c6072403c825d0d4500062268000800f01140134003807e009c071804b042e004c008800702160514033800308ee11ec103821305f60a0400580310052002412a80a105560daa004c18502d20482001c005000e09dc00880e3004e004c0bb82230216019c01a805f00061134015823504a205c40af8009088e09fc08e4009800a009c02f8013005609440b8817704ee088c0858067006a00241244007804e01140718003004e05dc1998019003900060138013000e0724019800100b2095401e804d005e) (q (ReplayFast.packedGroup 2 0x943298005001600040138217028a19441f6863a80030024000400b804a194c007800b0ca1003e002800f004d002601280070ca6000c00482290022009c00181c9006600e40268254802312c40138145037a00643284009801200340014009804a194c00480068017009c001801300c600b40e4801b0066) (ReplayFast.packedGroup 0 0x38003001a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446505 : (runProg 5 (evenMask 217) (s2446505,get4 s2446505 0) p2446505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h44 h58 h59 h64 h84 h92 h94 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2446505 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1389 u92 92) u123 123),(R u101 Z2734 101),Z3978⟩,⟨Z480,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2944 121),Z4167⟩,⟨(R u96 Z796 96),Z2253,Z3437,(R u96 Z796 96)⟩,⟨(R Z1046 u5 5),Z2476,Z3787,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u94 Z1538 94) 96),Z2792,Z4030⟩,⟨(R Z545 u67 67),Z2025,(R u57 Z3124 57),(R Z545 u67 67)⟩,⟨Z859,(R u101 Z2313 101),Z3569,Z859⟩,⟨(R u71 Z1158 71),(R u121 Z2525 121),Z3837,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u96 Z1584 96),Z2839,Z4061⟩,⟨(R Z621 u5 5),(R Z2086 u33 33),Z3211,(R Z621 u5 5)⟩,⟨(R u84 Z904 84),Z2368,Z3663,(R u84 Z904 84)⟩,⟨(R u96 Z1222 96),(R Z2593 u122 122),Z3878,(R u96 Z1222 96)⟩⟩,⟨⟨Z440,(R (R Z1734 u33 33) u36 36),(R Z2907 u128 128),Z4139⟩,⟨(R u7 Z725 7),(R Z2164 u122 122),Z3322,(R u7 Z725 7)⟩,⟨(R u84 Z997 84),Z2418,Z3722,(R u84 Z997 84)⟩,⟨(R u121 Z1276 121),Z2652,Z3953,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1397 28),Z2754,(R (R Z4005 u36 36) u100 100)⟩,⟨Z491,(R u37 Z1908 37),(R (R (R Z3099 u122 122) u123 123) u128 128),Z491⟩,⟨Z802,Z2261,Z3469,Z802⟩,⟨Z1076,(R Z2485 u128 128),Z3820,Z1076⟩⟩,⟨⟨(R u84 Z179 84),(R u96 (R u94 Z1542 94) 96),Z2803,Z4034⟩,⟨Z577,Z2051,(R u121 Z3138 121),Z577⟩,⟨Z873,Z2332,Z3589,Z873⟩,⟨(R u71 Z1174 71),Z2544,Z3860,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u96 Z1589 96),(R Z2856 u103 103),(R (R Z4106 u36 36) u100 100)⟩,⟨(R Z675 u30 30),(R Z2112 u97 97),(R (R Z3236 u59 59) u64 64),(R Z675 u30 30)⟩,⟨Z915,Z2376,Z3675,Z915⟩,⟨(R u96 (R u84 Z1226 84) 96),Z2600,Z3882,(R u96 (R u84 Z1226 84) 96)⟩⟩,⟨⟨Z452,Z1758,(R u57 Z2923 57),Z4145⟩,⟨(R u71 Z749 71),Z2170,Z3331,(R u71 Z749 71)⟩,⟨(R u84 Z1003 84),(R Z2434 u103 103),Z3758,(R u84 Z1003 84)⟩,⟨(R u28 Z1302 28),(R u84 Z2682 84),Z3961,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u28 (R Z1415 u20 20) 28) u32 32),Z2766,Z4014⟩,⟨Z522,(R u101 Z1934 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z522⟩,⟨(R u1 Z814 1),(R Z2270 u100 100),Z3519,(R u1 Z814 1)⟩,⟨(R u94 Z1122 94),(R u57 Z2490 57),Z3825,(R u94 Z1122 94)⟩⟩,⟨⟨Z261,Z1568,Z2808,Z4043⟩,⟨(R Z593 u92 92),(R (R Z2058 u100 100) u103 103),Z3158,(R Z593 u92 92)⟩,⟨Z884,Z2344,Z3632,Z884⟩,⟨Z1198,(R Z2565 u58 58),Z3864,Z1198⟩⟩,⟨⟨(R u71 Z367 71),(R u96 (R u94 Z1634 94) 96),(R Z2880 u64 64),(R (R Z4110 u36 36) u100 100)⟩,⟨Z696,(R (R Z2140 u44 44) u58 58),(R (R Z3259 u123 123) u128 128),Z696⟩,⟨(R u84 Z944 84),Z2382,Z3701,(R u84 Z944 84)⟩,⟨(R u57 Z1245 57),(R Z2641 u123 123),Z3886,(R u57 Z1245 57)⟩⟩,⟨⟨Z458,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u57 Z2927 57),Z4156⟩,⟨Z762,(R (R Z2195 u44 44) u59 59),Z3339,Z762⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z2460 u44 44) u64 64),Z3763,(R (R u84 Z1017 84) u92 92)⟩,⟨Z1341,(R Z2694 u100 100),(R (R Z3968 u36 36) u100 100),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u94 Z1528 94) 96),Z2783,(R (R Z4022 u36 36) u100 100)⟩,⟨Z529,(R u101 Z1939 101),(R u57 Z3116 57),Z529⟩,⟨(R u65 Z845 65),(R u37 Z2294 37),Z3563,(R u65 Z845 65)⟩,⟨(R u7 Z1139 7),(R u57 Z2503 57),Z3829,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u96 Z1580 96),(R Z2829 u39 39),Z4048⟩,⟨(R Z598 u92 92),(R u57 Z2067 57),(R (R Z3183 u30 30) u58 58),(R Z598 u92 92)⟩,⟨(R u84 Z894 84),Z2356,Z3645,(R u84 Z894 84)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z2588 u122 122),Z3874,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨Z387,Z1729,Z2889,Z4134⟩,⟨(R u7 Z714 7),Z2144,(R Z3263 u123 123),(R u7 Z714 7)⟩,⟨(R u84 Z950 84),Z2392,Z3713,(R u84 Z950 84)⟩,⟨(R u121 Z1265 121),(R Z2646 u123 123),Z3943,(R u121 Z1265 121)⟩⟩,⟨⟨Z469,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2940 121),Z4163⟩,⟨(R u96 Z787 96),(R Z2220 u123 123),Z3385,(R u96 Z787 96)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2465,Z3780,(R (R u84 Z1022 84) u92 92)⟩,⟨Z1378,(R u37 Z2716 37),Z3974,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1390 u92 92) u123 123),(R u101 Z2736 101),Z3979⟩,⟨Z481,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z481⟩,⟨(R u96 Z798 96),Z2255,Z3443,(R u96 Z798 96)⟩,⟨Z1062,Z2479,Z3789,Z1062⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u94 Z1539 94) 96),Z2795,Z4031⟩,⟨Z546,Z2026,(R u121 Z3132 121),Z546⟩,⟨Z864,(R u101 Z2316 101),Z3570,Z864⟩,⟨(R u71 Z1163 71),(R u121 Z2529 121),Z3854,(R u71 Z1163 71)⟩⟩,⟨⟨Z334,(R u96 Z1585 96),Z2841,Z4063⟩,⟨(R Z625 u5 5),(R u121 Z2093 121),(R (R Z3232 u59 59) u64 64),(R Z625 u5 5)⟩,⟨(R u84 Z905 84),Z2369,Z3665,(R u84 Z905 84)⟩,⟨(R u96 Z1223 96),Z2594,Z3879,(R u96 Z1223 96)⟩⟩,⟨⟨Z441,(R (R Z1735 u33 33) u36 36),(R Z2909 u128 128),Z4141⟩,⟨(R u71 Z736 71),(R Z2166 u122 122),Z3325,(R u71 Z736 71)⟩,⟨(R u84 Z999 84),Z2427,Z3733,(R u84 Z999 84)⟩,⟨(R u121 Z1277 121),Z2658,Z3954,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u28 Z1398 28),Z2757,Z4008⟩,⟨Z493,Z1931,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z493⟩,⟨(R u96 Z803 96),Z2262,Z3495,(R u96 Z803 96)⟩,⟨(R Z1102 u30 30),(R Z2486 u128 128),Z3821,(R Z1102 u30 30)⟩⟩,⟨⟨(R u84 Z181 84),(R u94 Z1551 94),Z2804,(R (R Z4038 u36 36) u100 100)⟩,⟨Z579,Z2052,(R u121 Z3142 121),Z579⟩,⟨Z881,Z2335,Z3591,Z881⟩,⟨(R u71 Z1175 71),Z2557,Z3861,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1592,(R Z2858 u103 103),(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z678 u30 30),Z2117,Z3252,(R Z678 u30 30)⟩,⟨Z917,Z2378,Z3689,Z917⟩,⟨Z1235,(R Z2615 u59 59),Z3883,Z1235⟩⟩,⟨⟨Z453,(R (R Z1760 u97 97) u100 100),(R u57 Z2924 57),Z4153⟩,⟨(R u71 Z751 71),(R (R Z2191 u44 44) u59 59),Z3333,(R u71 Z751 71)⟩,⟨(R u84 Z1006 84),Z2435,Z3759,(R u84 Z1006 84)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u84 Z2686 84),Z3962,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1469 u30 30),Z2768,Z4016⟩,⟨Z523,(R u101 Z1936 101),Z3105,Z523⟩,⟨(R u1 Z821 1),(R Z2271 u100 100),Z3524,(R u1 Z821 1)⟩,⟨Z1125,(R u57 Z2493 57),Z3826,Z1125⟩⟩,⟨⟨Z264,Z1569,Z2811,Z4044⟩,⟨(R Z595 u92 92),(R (R Z2059 u100 100) u103 103),(R (R Z3179 u58 58) u64 64),(R Z595 u92 92)⟩,⟨(R Z887 u20 20),Z2345,Z3633,(R Z887 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z2566 u58 58),Z3866,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z368 71),(R u96 (R u94 Z1635 94) 96),(R Z2881 u64 64),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u94 Z697 94),(R (R Z2141 u44 44) u58 58),(R (R Z3260 u123 123) u128 128),(R u94 Z697 94)⟩,⟨(R u84 Z945 84),Z2385,Z3707,(R u84 Z945 84)⟩,⟨(R u57 Z1248 57),(R Z2642 u123 123),Z3939,(R u57 Z1248 57)⟩⟩,⟨⟨Z459,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u57 Z2928 57),Z4157⟩,⟨Z771,Z2203,Z3351,Z771⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2461 u44 44) u64 64),Z3775,(R (R u84 Z1018 84) u92 92)⟩,⟨(R u28 Z1344 28),(R u37 Z2703 37),Z3971,(R u28 Z1344 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 (R u94 Z1529 94) 96),Z2784,Z4025⟩,⟨Z535,(R u101 Z1940 101),(R u57 Z3117 57),Z535⟩,⟨(R u65 Z847 65),Z2299,Z3564,(R u65 Z847 65)⟩,⟨(R u7 Z1145 7),(R u121 Z2516 121),Z3830,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u96 Z1581 96),Z2833,(R (R Z4053 u36 36) u100 100)⟩,⟨Z602,(R u57 Z2070 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z602⟩,⟨(R u84 Z901 84),Z2358,Z3649,(R u84 Z901 84)⟩,⟨(R u84 Z1215 84),(R Z2589 u122 122),Z3875,(R u84 Z1215 84)⟩⟩,⟨⟨(R u1 Z398 1),Z1730,Z2897,Z4136⟩,⟨(R u7 Z716 7),Z2150,Z3317,(R u7 Z716 7)⟩,⟨(R u84 Z952 84),(R Z2404 u39 39),Z3716,(R u84 Z952 84)⟩,⟨(R u121 Z1270 121),Z2647,Z3944,(R u121 Z1270 121)⟩⟩,⟨⟨Z470,(R u101 Z1891 101),(R u121 Z2941 121),Z4164⟩,⟨(R u96 Z790 96),(R Z2222 u123 123),Z3386,(R u96 Z790 96)⟩,⟨Z1025,Z2468,Z3782,Z1025⟩,⟨Z1379,Z2722,Z3975,Z1379⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1391 u92 92) u123 123),(R u101 Z2740 101),Z3999⟩,⟨Z482,(R u37 Z1906 37),Z3052,Z482⟩,⟨(R u96 Z800 96),Z2256,Z3446,(R u96 Z800 96)⟩,⟨(R Z1073 u69 69),(R Z2482 u128 128),Z3791,(R Z1073 u69 69)⟩⟩,⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R u96 (R u94 Z1540 94) 96),Z2796,Z4032⟩,⟨(R Z568 u44 44),Z2031,(R u121 Z3136 121),(R Z568 u44 44)⟩,⟨Z869,Z2329,Z3572,Z869⟩,⟨(R u71 Z1165 71),(R u121 Z2532 121),Z3858,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z337 7),(R u96 Z1586 96),Z2850,Z4064⟩,⟨Z652,(R u121 Z2100 121),(R (R Z3233 u59 59) u64 64),Z652⟩,⟨(R u84 Z906 84),Z2370,Z3668,(R u84 Z906 84)⟩,⟨Z1224,Z2595,Z3880,Z1224⟩⟩,⟨⟨Z446,Z1755,(R Z2910 u128 128),Z4143⟩,⟨(R u71 Z739 71),(R Z2167 u122 122),Z3327,(R u71 Z739 71)⟩,⟨(R u84 Z1000 84),(R Z2430 u103 103),Z3755,(R u84 Z1000 84)⟩,⟨Z1288,(R u84 Z2677 84),Z3957,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R u28 Z1404 28),Z2764,Z4011⟩,⟨(R Z519 u3 3),(R u101 Z1932 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z519 u3 3)⟩,⟨(R u96 Z804 96),Z2265,Z3500,(R u96 Z804 96)⟩,⟨(R u94 Z1119 94),(R Z2487 u128 128),Z3823,(R u94 Z1119 94)⟩⟩,⟨⟨(R u84 Z184 84),Z1553,Z2806,Z4041⟩,⟨Z581,Z2053,(R u121 Z3143 121),Z581⟩,⟨Z882,Z2341,Z3596,Z882⟩,⟨Z1182,(R Z2562 u58 58),Z3862,Z1182⟩⟩,⟨⟨(R u71 Z365 71),Z1597,Z2859,(R (R Z4108 u36 36) u100 100)⟩,⟨(R u94 Z694 94),Z2126,Z3257,(R u94 Z694 94)⟩,⟨Z935,Z2380,Z3690,Z935⟩,⟨(R u57 Z1239 57),(R Z2616 u59 59),Z3884,(R u57 Z1239 57)⟩⟩,⟨⟨Z456,(R (R Z1761 u97 97) u100 100),(R u57 Z2925 57),Z4154⟩,⟨Z758,(R (R Z2193 u44 44) u59 59),Z3335,Z758⟩,⟨(R u84 Z1009 84),(R (R Z2456 u44 44) u64 64),Z3760,(R u84 Z1009 84)⟩,⟨(R u94 Z1331 94),(R u84 Z2688 84),Z3963,(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1470 u30 30),Z2771,Z4017⟩,⟨Z525,(R u101 Z1937 101),(R u57 Z3106 57),Z525⟩,⟨(R u1 Z823 1),(R Z2273 u100 100),Z3534,(R u1 Z823 1)⟩,⟨(R u7 Z1135 7),(R u57 Z2497 57),Z3827,(R u7 Z1135 7)⟩⟩,⟨⟨Z289,Z1571,Z2813,Z4046⟩,⟨(R Z596 u92 92),(R (R Z2060 u100 100) u103 103),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z596 u92 92)⟩,⟨(R u84 Z891 84),Z2346,Z3642,(R u84 Z891 84)⟩,⟨(R u84 Z1209 84),(R Z2567 u58 58),Z3868,(R u84 Z1209 84)⟩⟩,⟨⟨(R u71 Z369 71),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2885 u64 64),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u94 Z698 94),(R Z2142 u58 58),(R Z3261 u128 128),(R u94 Z698 94)⟩,⟨(R u84 Z947 84),Z2388,Z3708,(R u84 Z947 84)⟩,⟨(R u57 Z1253 57),(R Z2644 u123 123),Z3941,(R u57 Z1253 57)⟩⟩,⟨⟨Z460,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4158⟩,⟨(R Z779 u32 32),(R Z2217 u123 123),Z3382,(R Z779 u32 32)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2462,Z3776,(R (R u84 Z1020 84) u92 92)⟩,⟨(R u28 Z1347 28),(R u37 Z2706 37),Z3972,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 (R u94 Z1530 94) 96),Z2790,Z4026⟩,⟨Z538,(R u101 Z1941 101),(R u57 Z3118 57),Z538⟩,⟨(R u65 Z851 65),(R u101 Z2304 101),Z3566,(R u65 Z851 65)⟩,⟨(R u7 Z1146 7),(R u121 Z2519 121),Z3833,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u96 Z1582 96),Z2834,Z4056⟩,⟨Z605,(R u57 Z2074 57),(R u94 Z3193 94),Z605⟩,⟨(R u84 Z902 84),Z2359,Z3651,(R u84 Z902 84)⟩,⟨(R u96 Z1217 96),(R Z2591 u122 122),Z3876,(R u96 Z1217 96)⟩⟩,⟨⟨(R u65 Z415 65),Z1731,Z2898,Z4137⟩,⟨(R u7 Z720 7),Z2156,Z3319,(R u7 Z720 7)⟩,⟨Z961,Z2411,Z3718,Z961⟩,⟨(R u121 Z1271 121),Z2648,(R (R Z3948 u36 36) u100 100),(R u121 Z1271 121)⟩⟩,⟨⟨Z476,(R u101 Z1892 101),(R u121 Z2942 121),Z4165⟩,⟨(R u96 Z794 96),Z2250,Z3390,(R u96 Z794 96)⟩,⟨Z1028,Z2472,Z3784,Z1028⟩,⟨Z1384,(R u101 Z2729 101),Z3976,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1392 u92 92) u123 123),Z2753,Z4001⟩,⟨Z486,(R u37 Z1907 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z486⟩,⟨(R u96 Z801 96),Z2259,Z3458,(R u96 Z801 96)⟩,⟨(R Z1075 u69 69),(R Z2484 u128 128),Z3803,(R Z1075 u69 69)⟩⟩,⟨⟨Z178,(R u96 (R u94 Z1541 94) 96),Z2802,Z4033⟩,⟨Z573,(R (R Z2034 u36 36) u39 39),(R u121 Z3137 121),Z573⟩,⟨Z871,Z2330,Z3581,Z871⟩,⟨(R u71 Z1172 71),Z2541,Z3859,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u96 Z1588 96),(R Z2855 u103 103),(R (R Z4105 u36 36) u100 100)⟩,⟨Z663,(R u121 Z2106 121),(R (R Z3234 u59 59) u64 64),Z663⟩,⟨Z910,Z2372,Z3670,Z910⟩,⟨(R u96 (R u84 Z1225 84) 96),Z2597,Z3881,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨Z450,Z1757,(R Z2911 u128 128),Z4144⟩,⟨(R u71 Z748 71),(R Z2168 u122 122),Z3328,(R u71 Z748 71)⟩,⟨(R u84 Z1002 84),(R Z2432 u103 103),Z3756,(R u84 Z1002 84)⟩,⟨(R u28 Z1291 28),(R u84 Z2680 84),Z3958,(R u28 Z1291 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u28 Z1410 28),Z2765,Z4013⟩,⟨Z520,(R u101 Z1933 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z520⟩,⟨Z811,Z2268,Z3501,Z811⟩,⟨(R u94 Z1120 94),Z2488,Z3824,(R u94 Z1120 94)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1566,Z2807,Z4042⟩,⟨Z583,Z2057,(R u121 Z3144 121),Z583⟩,⟨Z883,Z2342,Z3620,Z883⟩,⟨Z1186,(R Z2563 u58 58),Z3863,Z1186⟩⟩,⟨⟨(R u71 Z366 71),Z1598,Z2860,(R (R Z4109 u36 36) u100 100)⟩,⟨(R u94 Z695 94),(R (R Z2138 u44 44) u58 58),(R (R Z3258 u123 123) u128 128),(R u94 Z695 94)⟩,⟨(R (R Z938 u3 3) u20 20),Z2381,Z3692,(R (R Z938 u3 3) u20 20)⟩,⟨(R u57 Z1242 57),Z2627,Z3885,(R u57 Z1242 57)⟩⟩,⟨⟨Z457,Z1765,(R u57 Z2926 57),Z4155⟩,⟨Z759,(R (R Z2194 u44 44) u59 59),Z3337,Z759⟩,⟨(R u84 Z1012 84),(R (R Z2458 u44 44) u64 64),Z3762,(R u84 Z1012 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u84 Z2691 84),Z3964,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u96 (R u94 Z1527 94) 96),Z2780,Z4018⟩,⟨Z526,(R u101 Z1938 101),(R u57 Z3112 57),Z526⟩,⟨(R u65 Z840 65),(R u37 Z2291 37),Z3545,(R u65 Z840 65)⟩,⟨(R u7 Z1137 7),(R u57 Z2499 57),Z3828,(R u7 Z1137 7)⟩⟩,⟨⟨(R Z298 u69 69),Z1572,Z2815,Z4047⟩,⟨(R Z597 u92 92),Z2064,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z597 u92 92)⟩,⟨(R u84 Z892 84),Z2348,Z3644,(R u84 Z892 84)⟩,⟨Z1212,Z2574,Z3873,Z1212⟩⟩,⟨⟨Z386,Z1712,Z2886,(R (R Z4113 u36 36) u100 100)⟩,⟨(R u7 Z713 7),(R (R Z2143 u44 44) u58 58),(R (R Z3262 u123 123) u128 128),(R u7 Z713 7)⟩,⟨(R u84 Z948 84),Z2389,Z3710,(R u84 Z948 84)⟩,⟨(R u57 Z1254 57),(R Z2645 u123 123),Z3942,(R u57 Z1254 57)⟩⟩,⟨⟨Z467,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z2939 121),Z4162⟩,⟨Z785,(R Z2219 u123 123),Z3384,Z785⟩,⟨(R (R u84 Z1021 84) u92 92),Z2463,Z3778,(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1367 u59 59),(R u37 Z2712 37),Z3973,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u96 (R u94 Z1537 94) 96),Z2791,Z4028⟩,⟨(R Z541 u67 67),Z2011,(R u57 Z3123 57),(R Z541 u67 67)⟩,⟨(R u65 Z853 65),(R u101 Z2307 101),Z3568,(R u65 Z853 65)⟩,⟨(R u7 Z1149 7),(R u121 Z2523 121),Z3835,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1583 96),Z2837,Z4059⟩,⟨Z609,(R u57 Z2076 57),(R (R Z3205 u122 122) u128 128),Z609⟩,⟨(R u84 Z903 84),Z2366,Z3661,(R u84 Z903 84)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z2592 u122 122),Z3877,(R u96 (R u84 Z1219 84) 96)⟩⟩,⟨⟨(R u65 Z422 65),Z1732,Z2901,Z4138⟩,⟨(R u7 Z722 7),Z2158,Z3321,(R u7 Z722 7)⟩,⟨(R Z969 u67 67),Z2414,Z3719,(R Z969 u67 67)⟩,⟨(R u121 Z1274 121),Z2649,Z3951,(R u121 Z1274 121)⟩⟩,⟨⟨Z477,(R u101 Z1901 101),(R u121 Z2943 121),Z4166⟩,⟨Z795,Z2252,Z3427,Z795⟩,⟨Z1032,Z2474,Z3786,Z1032⟩,⟨(R Z1388 u92 92),(R u101 Z2732 101),Z3977,(R Z1388 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446505 ok2446505)
