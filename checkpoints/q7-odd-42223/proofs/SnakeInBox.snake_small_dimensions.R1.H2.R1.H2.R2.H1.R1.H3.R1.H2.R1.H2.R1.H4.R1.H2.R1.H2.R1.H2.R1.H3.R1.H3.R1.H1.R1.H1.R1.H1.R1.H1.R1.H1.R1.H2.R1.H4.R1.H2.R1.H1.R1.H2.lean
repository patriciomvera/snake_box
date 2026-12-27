import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2471449 : Store4 := (node (node (node (node (node (lf 155653) (lf 101716168335497) (lf 1958095) (lf 17248821441)) (node (lf 927837191354318982) (lf 11879653521) (lf 69825364451415) (lf 3318163)) (node (lf 119307817394313) (lf 16980074669) (lf 1071984270166769830) (lf 1409103)) (node (lf 2886000675) (lf 55530236715013) (lf 17114718383) (lf 15435874383))) (node (node (lf 11074084997) (lf 129205167038635) (lf 1810649) (lf 3326221)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 123710025212065) (lf 1409159)) (node (lf 50579682525196) (lf 69823350956079) (lf 15638257833) (lf 125356405981236)) (node (lf 99517145063587) (lf 126457663250566) (lf 1071986469257216176) (lf 138553766936676))) (node (node (lf 40133852274697) (lf 7449485359) (lf 48934106505241) (lf 3309861)) (node (lf 98966248267908) (lf 855785096552431766) (lf 7181492323) (lf 98966247473176)) (node (lf 14966579351) (lf 106115691372719) (lf 16040943787) (lf 109963645616186)) (node (lf 1368103) (lf 745549) (lf 2072701) (lf 1368103))) (node (node (lf 7379382255801213173892) (lf 35737416572945) (lf 6510321755) (lf 3342661)) (node (lf 18143619768341) (lf 864792845495992488) (lf 127558718357668) (lf 102265856147496)) (node (lf 53328528744465) (lf 4362584112) (lf 16980484301) (lf 138551351017536)) (node (lf 127005875298467) (lf 14027432133) (lf 69826371108926) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 6789194545579406164104) (lf 53331750363153) (lf 3195139)) (node (lf 3288473609) (lf 3557187619) (lf 105785658223678075989245982) (lf 3309933)) (node (lf 7969822186296669536392) (lf 16980025517) (lf 57731273498697) (lf 15302230116)) (node (lf 93469629776035) (lf 125907840344261) (lf 16040960233) (lf 17046683727))) (node (node (lf 11074183301) (lf 1053944579064422562) (lf 120960776175764) (lf 3260687)) (node (lf 1220629) (lf 101167217803412) (lf 123710025113761) (lf 12886007872)) (node (lf 6375612447) (lf 69823216705591) (lf 128108474212521) (lf 102266795671606)) (node (lf 125906229436579) (lf 44535120453641) (lf 1007715) (lf 139654889193596))) (node (node (lf 9740205143287027277828) (lf 7449600047) (lf 6510288921) (lf 3326247)) (node (lf 30238650343447) (lf 855785096552431766) (lf 59930162520133) (lf 109961363914776)) (node (lf 4362346527) (lf 140200686117023) (lf 68726792429645) (lf 123157785346106)) (node (lf 56628003282983) (lf 1925325) (lf 8389607516) (lf 56628003282983))) (node (node (lf 112711552868493) (lf 11879702701) (lf 8389402717) (lf 3342663)) (node (lf 144128933447761928) (lf 864792845361676440) (lf 57731273252903) (lf 13892911144)) (node (lf 123705863954585) (lf 4362469408) (lf 139104127590573) (lf 13422477384)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 140754602934462) (lf 8486322024707295297670)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 123709085556937) (lf 3293443)) (node (lf 5436219409) (lf 3691405331) (lf 1843297) (lf 3285391)) (node (lf 10404369013426501148690) (lf 1564735) (lf 57731273269289) (lf 100067638165556)) (node (lf 55528894275619) (lf 13758931077) (lf 16040927409) (lf 15435874390))) (node (node (lf 1122439) (lf 11879686285) (lf 48384350666774) (lf 3227927)) (node (lf 1677893637) (lf 30239992635415) (lf 8302034753247350751392) (lf 1106006)) (node (lf 4228112407) (lf 69823216672799) (lf 7449976939) (lf 13893025846)) (node (lf 99517145063557) (lf 3837319128084159971336) (lf 8523849851) (lf 99517145063557))) (node (node (lf 110510650499205) (lf 12819226795) (lf 14564270233) (lf 3244337)) (node (lf 47832447049751) (lf 101717107974297) (lf 59930162274341) (lf 123155503644696)) (node (lf 53330676293663) (lf 140200551866543) (lf 16980484331) (lf 139650460008506)) (node (lf 10846928735012546469922) (lf 5436448837) (lf 140754468831452) (lf 10846928735012546469922))) (node (node (lf 1216014783430770704) (lf 106114751766697) (lf 16980353229) (lf 3293515)) (node (lf 396334361072533512) (lf 549471593488007194) (lf 495453140528414758) (lf 126455112319016)) (node (lf 123708011454617) (lf 17248559295) (lf 69826438324327) (lf 138551887888456)) (node (lf 26940786647049) (lf 1695823) (lf 141304359002337) (lf 26940786647049)))) (node (node (node (lf 2483200005) (lf 96218878664867) (lf 15101206729) (lf 3211529)) (node (lf 14026940553) (lf 29140480991253) (lf 436900847076114464) (lf 3187075)) (node (lf 6241394709) (lf 69823350956091) (lf 15638257893) (lf 12080242740)) (node (lf 55528894275589) (lf 1468220762757857351) (lf 17248886993) (lf 126458870415456))) (node (node (lf 1122313) (lf 1433647) (lf 53332287348809) (lf 3277083)) (node (lf 99516071190661) (lf 30239925518358) (lf 9445746396616225063072) (lf 16912539772)) (node (lf 12819112095) (lf 106115691405495) (lf 7449960547) (lf 126456051843126)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 8523833451) (lf 125906229502117))) (node (node (lf 110511187435657) (lf 16040583343) (lf 6241869851) (lf 3277119)) (node (lf 100615985504407) (lf 106115288703145) (lf 486445941139210276) (lf 139648178307096)) (node (lf 4362346513) (lf 7084410014100092207262) (lf 139104127639725) (lf 12885606464)) (node (lf 100617059377319) (lf 6241755205) (lf 69826438225983) (lf 100617059377319))) (node (node (lf 1695889) (lf 12953460909) (lf 69825498701915) (lf 3244369)) (node (lf 119307817394327) (lf 12953542829) (lf 130857454854342) (lf 12215222326)) (node (lf 1335331) (lf 17248559281) (lf 16040943847) (lf 15033172047)) (node (lf 468400752277372936) (lf 909391) (lf 141304358772929) (lf 468400752277372936))))) (node (node (node (node (lf 286725) (lf 101716705222821) (lf 1712209) (lf 1157564759124213952)) (node (lf 1187857) (lf 12953460881) (lf 69825364418591) (lf 3342687)) (node (lf 6789122479188201341064) (lf 12953493677) (lf 130857387475110) (lf 1695916)) (node (lf 11208532131) (lf 1459208065542299652) (lf 140203773485287) (lf 15436734566))) (node (node (lf 13221568645) (lf 129205167022243) (lf 1810629) (lf 3162383)) (node (lf 1543675923) (lf 3557064724) (lf 123710025179345) (lf 12080701492)) (node (lf 2214846491) (lf 69823350956063) (lf 128108608430249) (lf 126455917625396)) (node (lf 125905424130211) (lf 1646665) (lf 1153052362329948336) (lf 139653278580836))) (node (node (lf 40134926016521) (lf 7449468971) (lf 5973401625) (lf 3211559)) (node (lf 1237015) (lf 104465954168998) (lf 6913024035) (lf 100065759117336)) (node (lf 14966841503) (lf 106115691372703) (lf 130857723322538) (lf 12482895930)) (node (lf 30239321546787) (lf 876635) (lf 68727732019293) (lf 30239321546787))) (node (node (lf 7379454313395251101828) (lf 1369121227842846736) (lf 8389369947) (lf 3211591)) (node (lf 13745439023113) (lf 864792845495992472) (lf 129757741613220) (lf 105564391079976)) (node (lf 53330676293657) (lf 4362584096) (lf 16980484269) (lf 139650862661696)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 140203773386943) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 12396576851988690042896) (lf 3227907)) (node (lf 5435957257) (lf 3557187603) (lf 140202833862815) (lf 3342701)) (node (lf 7969822190145161576584) (lf 105565599989932) (lf 57731273498665) (lf 15436447846)) (node (lf 1351717) (lf 15369576645) (lf 16040960177) (lf 17047347326))) (node (node (lf 13221666949) (lf 11879686315) (lf 52232641372183) (lf 3293455)) (node (lf 1677893651) (lf 1499191) (lf 141302345490593) (lf 13422878792)) (node (lf 2080595991) (lf 69823216705583) (lf 15638012073) (lf 105565330604086)) (node (lf 99517413531813) (lf 3837319128084159971396) (lf 1007667) (lf 99517413531813))) (node (node (lf 9740205152083120300036) (lf 11879702695) (lf 5973286937) (lf 3195179)) (node (lf 47830836387863) (lf 104465886920854) (lf 59930162520101) (lf 10201194520)) (node (lf 6509830175) (lf 105015911309487) (lf 1639370194860933196) (lf 125356808634426)) (node (lf 56628540153895) (lf 1925327) (lf 68727664902236) (lf 56628540153895))) (node (node (lf 112159850864772) (lf 106114751783081) (lf 8389369933) (lf 3162443)) (node (lf 396334361072549908) (lf 1531963) (lf 61029808365639) (lf 11274993704)) (node (lf 123708011454623) (lf 12953575609) (lf 130307497500845) (lf 123158724870216)) (node (lf 1384489) (lf 13758931085) (lf 1153061708313116862) (lf 1384489)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 14027432137) (lf 3326211)) (node (lf 10805715085) (lf 3959840803) (lf 53332690051105) (lf 3309935)) (node (lf 1294491) (lf 35738356244535) (lf 7047258185) (lf 102266661453876)) (node (lf 29139809902597) (lf 15369543813) (lf 17248936145) (lf 16912449622))) (node (node (lf 1237127) (lf 15906218149) (lf 423386749323493398) (lf 3277079)) (node (lf 3556974613) (lf 34638307581975) (lf 9445746397716005191840) (lf 15033491552)) (node (lf 6375596055) (lf 96111964126363120197550110) (lf 7315742819) (lf 12214517814)) (node (lf 125906229469349) (lf 3837319128084159954952) (lf 8389615723) (lf 125906229469349))) (node (node (lf 92919001325701) (lf 16040452267) (lf 123709622395033) (lf 3309873)) (node (lf 10256632915856673923090) (lf 106115288719529) (lf 486445941139456068) (lf 125354526933016)) (node (lf 2214797329) (lf 140200551866527) (lf 15906726061) (lf 109964048269376)) (node (lf 10847144907794660253730) (lf 6241787981) (lf 2089087) (lf 10847144907794660253730))) (node (node (lf 1187975) (lf 97318390276241) (lf 138553499295948) (lf 3342667)) (node (lf 84122774184073) (lf 12819325099) (lf 468430992672604198) (lf 138549740404776)) (node (lf 123708011454609) (lf 141300197744817) (lf 69826438291503) (lf 139651399532616)) (node (lf 216195324652584968) (lf 663631) (lf 141304359002305) (lf 216195324652584968)))) (node (node (node (lf 4630683653) (lf 129204361732267) (lf 14027399313) (lf 3227913)) (node (lf 11879587985) (lf 3557179428) (lf 436900846807679008) (lf 3219847)) (node (lf 17593931038732) (lf 35738356211759) (lf 128108608659657) (lf 13893009460)) (node (lf 10773348921001831055364) (lf 1468229558850879559) (lf 15638077617) (lf 138553498501216))) (node (node (lf 22541666164741) (lf 3288719403) (lf 6510288983) (lf 3326235)) (node (lf 10268876933) (lf 34088551759894) (lf 6913040483) (lf 17046757502)) (node (lf 14966595743) (lf 106115691405487) (lf 8255299691) (lf 138550679928886)) (node (lf 125905692565637) (lf 8560262138234951729288) (lf 8523833435) (lf 125905692565637))) (node (node (lf 110512261177481) (lf 8781505959783715651750) (lf 6376087579) (lf 3350935)) (node (lf 86871620378758) (lf 106115288703129) (lf 129757943210180) (lf 11544100904)) (node (lf 6509830161) (lf 9371810785588751483038) (lf 16980484325) (lf 123158187999296)) (node (lf 127005338443943) (lf 7315497029) (lf 69827176546398) (lf 127005338443943))) (node (node (lf 1302663) (lf 11879686289) (lf 69825498701911) (lf 3211615)) (node (lf 119307280507017) (lf 16980123835) (lf 130857454854310) (lf 12483657786)) (node (lf 2617548835) (lf 9445602264933327044768) (lf 17114718443) (lf 15034081376)) (node (lf 468400752277356552) (lf 1712335) (lf 17249050849) (lf 468400752277356552))))) (node (node (node (node (lf 141839281831940) (lf 128104984289445) (lf 53331750395977) (lf 3162371)) (node (lf 3288473613) (lf 3691421747) (lf 105784551419033653416149022) (lf 3195245)) (node (lf 7969714099905612644488) (lf 16980123829) (lf 1908841) (lf 1409110)) (node (lf 11476967587) (lf 1459221259950268420) (lf 140203773485231) (lf 16912449615))) (node (node (lf 10000375941) (lf 837765199746654370) (lf 1613973) (lf 3211535)) (node (lf 1812111379) (lf 12416622757) (lf 141302345490649) (lf 12214919222)) (node (lf 2214846487) (lf 34638576148527) (lf 15638241481) (lf 138550545711156)) (node (lf 99517413499043) (lf 44535120453701) (lf 1153052362061512880) (lf 138553901154406))) (node (node (lf 40134926082057) (lf 4228243495) (lf 6510288969) (lf 3227943)) (node (lf 30238247673875) (lf 104465954168982) (lf 1876069) (lf 102264782405656)) (node (lf 1318945) (lf 140200686117047) (lf 1941613) (lf 13893058618)) (node (lf 56627600613411) (lf 1486246157188972620) (lf 68727664902236) (lf 56627600613411))) (node (node (lf 1207006482650996740) (lf 1369129474381430800) (lf 68725987057741) (lf 3227975)) (node (lf 48930482233367) (lf 833265998702641304) (lf 1062977070777794724) (lf 109962437656616)) (node (lf 53330676293649) (lf 35738289045536) (lf 15906480301) (lf 13422420040)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 140754603065566) (lf 8486285992611741450374)))) (node (node (node (lf 10872733828) (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 3252619)) (node (lf 3288604689) (lf 3959873587) (lf 123160269275294) (lf 3211631)) (node (lf 7969822190145161560200) (lf 138551351525548) (lf 7047274569) (lf 16912842876)) (node (lf 29139809902627) (lf 13490495621) (lf 17248936169) (lf 15033172054))) (node (node (lf 13221798021) (lf 15906218155) (lf 51682952798278) (lf 3326223)) (node (lf 29138736029715) (lf 34638307680295) (lf 141302345474257) (lf 1105999)) (node (lf 4228112411) (lf 69823216705567) (lf 1049465172316979368) (lf 109963377180726)) (node (lf 95119098552453) (lf 3837283095438648967176) (lf 811059) (lf 95119098552453))) (node (node (lf 84122371432581) (lf 12819243183) (lf 15101272265) (lf 3309867)) (node (lf 47832447000599) (lf 106115288719541) (lf 55531981545509) (lf 13892780056)) (node (lf 35736342749209) (lf 105015911309471) (lf 1639378441399517260) (lf 126456320278586)) (node (lf 56628540137507) (lf 15705161932) (lf 8389492828) (lf 56628540137507))) (node (node (lf 112161729937549) (lf 11879702697) (lf 15101305037) (lf 3195211)) (node (lf 396330512580509704) (lf 549473243359494186) (lf 61029808136231) (lf 123156577386536)) (node (lf 106113677861009) (lf 12953575601) (lf 139104127393965) (lf 125357748158536)) (node (lf 26940786663461) (lf 15906611405) (lf 140203706269886) (lf 26940786663461)))) (node (node (node (lf 4630585349) (lf 1400875) (lf 15101206733) (lf 3350935)) (node (lf 10805715081) (lf 3959840787) (lf 436900847076180048) (lf 3342703)) (node (lf 6241394715) (lf 35738356244527) (lf 7047258153) (lf 105565196386356)) (node (lf 55528894308389) (lf 1630279) (lf 17248919785) (lf 17046683734))) (node (node (lf 1368199) (lf 15906218125) (lf 51682885550102) (lf 3326231)) (node (lf 29138736029701) (lf 34088551858214) (lf 9445746397716005126304) (lf 15301927012)) (node (lf 6375858207) (lf 96114251527134608856825886) (lf 8255283307) (lf 123157516910646)) (node (lf 125905424130181) (lf 8560262142083443769540) (lf 8389615707) (lf 125905424130181))) (node (node (lf 110511187370117) (lf 12819226791) (lf 123159866572952) (lf 3211583)) (node (lf 10256777031044749778962) (lf 106115288719513) (lf 486445941139456036) (lf 126454038577176)) (node (lf 4362346521) (lf 140200551833775) (lf 139104127639781) (lf 12885549120)) (node (lf 100616656707747) (lf 7315529805) (lf 69827243663455) (lf 100616656707747))) (node (node (lf 1302673) (lf 11879686313) (lf 1826911) (lf 3178833)) (node (lf 119307280507029) (lf 104466155389082) (lf 495453140528185382) (lf 139649252048936)) (node (lf 864779649745617040) (lf 12953526433) (lf 13503516619794991923246) (lf 704591)) (node (lf 468400752277372964) (lf 647239) (lf 17249067233) (lf 468400752277372964)))) (node (node (node (lf 4630814725) (lf 102815948431523) (lf 15101206673) (lf 3178765)) (node (lf 14027071633) (lf 3557179412) (lf 436899747296051232) (lf 10201653272)) (node (lf 50579682574356) (lf 35738356211743) (lf 128108608659625) (lf 12080300084)) (node (lf 10773348927598900822020) (lf 1468229559387799623) (lf 1153052362330144976) (lf 139653010145376))) (node (node (lf 40134925950981) (lf 3288719399) (lf 53332287348761) (lf 3178789)) (node (lf 12147957909) (lf 105015777091751) (lf 7181475939) (lf 92369177608216)) (node (lf 10671579287) (lf 106115691405471) (lf 7449960491) (lf 139650191573046)) (node (lf 125906229436549) (lf 8560262142083443769480) (lf 8523833403) (lf 125906229436549))) (node (node (lf 110512261243017) (lf 1450033) (lf 1810525) (lf 3178821)) (node (lf 100066162565254) (lf 101716973658265) (lf 129757943210148) (lf 98967321215016)) (node (lf 6510092321) (lf 1581121) (lf 15906676941) (lf 125357211287616)) (node (lf 127005875314855) (lf 7315628109) (lf 69827176546366) (lf 127005875314855))) (node (node (lf 1433735) (lf 106114751733905) (lf 53332690001951) (lf 3244383)) (node (lf 119309428007063) (lf 12550840493) (lf 1071984270166769830) (lf 12886310976)) (node (lf 2885984291) (lf 1613893) (lf 17114718439) (lf 15301640271)) (node (lf 128104447402149) (lf 1695943) (lf 17249050817) (lf 128104447402149))))) (node (node (node (node (lf 1106053) (lf 128105521160329) (lf 53331750395921) (lf 3187075)) (node (lf 2214731785) (lf 3959857203) (lf 105785658228184424664121374) (lf 3244397)) (node (lf 7969822190145161576596) (lf 16980123821) (lf 7047274597) (lf 15033794656)) (node (lf 11476983971) (lf 13758963909) (lf 9372022478413690945710) (lf 16913129596))) (node (node (lf 13221601413) (lf 1053937981860438178) (lf 14832672917) (lf 3244303)) (node (lf 3422740499) (lf 12416622741) (lf 141302345490641) (lf 12483354682)) (node (lf 4228128799) (lf 34638576148511) (lf 15638241449) (lf 139650057355316)) (node (lf 125905692565667) (lf 40136939708425) (lf 1153051262549885104) (lf 139653412798566))) (node (node (lf 9740061028098951421956) (lf 7449468967) (lf 53332287234073) (lf 3309863)) (node (lf 47830433718291) (lf 101167352037526) (lf 59930430972003) (lf 105563317338136)) (node (lf 2214846489) (lf 140200686117039) (lf 68726792478821) (lf 12482953274)) (node (lf 30239724216359) (lf 1695949) (lf 8389607532) (lf 30239724216359))) (node (node (lf 95117487743109) (lf 97318524526761) (lf 6510321741) (lf 3260743)) (node (lf 48930482233365) (lf 864792845495894168) (lf 1892455) (lf 11274936360)) (node (lf 106113677910169) (lf 35738289045536) (lf 139104127590605) (lf 13893173320)) (node (lf 8486322024707362447494) (lf 14832738501) (lf 140754603065534) (lf 8486322024707362447494)))) (node (node (node (lf 1089541) (lf 8560118005452542083208) (lf 12396644407632502259728) (lf 3260675)) (node (lf 5436088337) (lf 3691405347) (lf 139652943691934) (lf 3244399)) (node (lf 3959644179) (lf 138551351476396) (lf 7047274537) (lf 17047060606)) (node (lf 55528088969251) (lf 15369609413) (lf 16040927441) (lf 15301640278))) (node (node (lf 7231862348606289805445) (lf 11879686309) (lf 51682952798230) (lf 3211543)) (node (lf 3556941843) (lf 34638307680279) (lf 9445746397716005191888) (lf 1695879)) (node (lf 6375596059) (lf 69823216672815) (lf 1925227) (lf 12214460470)) (node (lf 125905692598437) (lf 3837319124235667931144) (lf 8188084274) (lf 125905692598437))) (node (node (lf 92918464454789) (lf 11745452199) (lf 15101272217) (lf 3178801)) (node (lf 47832446984211) (lf 101717107974313) (lf 59930430971941) (lf 10201251864)) (node (lf 53328528793625) (lf 140200551866551) (lf 15906726117) (lf 138550948364346)) (node (lf 56628540203047) (lf 1679437) (lf 17249050845) (lf 56628540203047))) (node (node (lf 253969) (lf 12953460911) (lf 16980386013) (lf 3244363)) (node (lf 396334361072549896) (lf 549473243359494170) (lf 495453140528414790) (lf 125355600674856)) (node (lf 123705863905425) (lf 12953575585) (lf 1957999) (lf 126457259802696)) (node (lf 26940786663433) (lf 8707854109071898083468) (lf 17249067261) (lf 26940786663433)))) (node (node (node (lf 1409392645) (lf 1342130966160039970) (lf 14027432081) (lf 3178761)) (node (lf 11879456905) (lf 1482805) (lf 436900847076180000) (lf 3252619)) (node (lf 6241345557) (lf 35738356244511) (lf 7047028777) (lf 109963242962996)) (node (lf 55528088969221) (lf 56630687899719) (lf 15906709713) (lf 125359358771296))) (node (node (lf 1630343) (lf 8707655931444491223180) (lf 1777753) (lf 3244315)) (node (lf 3556941829) (lf 34088551858198) (lf 9445746397715736690848) (lf 15436144742)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 7315742763) (lf 125356540198966)) (node (lf 99517413499013) (lf 7969930299079227113608) (lf 8389615675) (lf 99517413499013))) (node (node (lf 92919001391241) (lf 16040452263) (lf 6376104027) (lf 3244351)) (node (lf 10256777044239291965458) (lf 101717107875993) (lf 468429893160960036) (lf 138548666662936)) (node (lf 6509830169) (lf 140200551833759) (lf 130307900350637) (lf 13893107776)) (node (lf 127004935774371) (lf 5436448781) (lf 69827243663423) (lf 127004935774371))) (node (node (lf 1433745) (lf 106114751766673) (lf 53332690034775) (lf 3211601)) (node (lf 88520954929289) (lf 12953542837) (lf 495452590436827174) (lf 12081004596)) (node (lf 1008911880453079184) (lf 12953460897) (lf 13503584176538449985582) (lf 1695830)) (node (lf 468396903785332744) (lf 778319) (lf 17249067201) (lf 468396903785332744)))) (node (node (node (lf 10000343173) (lf 129204227498147) (lf 8265082710607389065360) (lf 3195149)) (node (lf 14027202705) (lf 29140413874196) (lf 123710025212113) (lf 11275395112)) (node (lf 50579682574348) (lf 69823350956087) (lf 15638257865) (lf 123157382692916)) (node (lf 95119098552483) (lf 113263121064070) (lf 1153052362330144944) (lf 126459138850916))) (node (node (lf 22541666230281) (lf 4228259887) (lf 5973401673) (lf 3195173)) (node (lf 12147925125) (lf 105015642742935) (lf 6778806307) (lf 11543969816)) (node (lf 12819095703) (lf 140200686117051) (lf 16040960235) (lf 105565599039546)) (node (lf 8412490009117514285188) (lf 8560262142083443753096) (lf 8255266875) (lf 8412490009117514285188))) (node (node (lf 6198790635083801870468) (lf 35737416622121) (lf 68725987057755) (lf 3227973)) (node (lf 1253401) (lf 106115288604825) (lf 1062977070777794724) (lf 100066832859176)) (node (lf 35736342700049) (lf 35738356162593) (lf 15906676909) (lf 126456722931776)) (node (lf 100617059360931) (lf 7315496973) (lf 69827176415294) (lf 100617059360931))) (node (node (lf 1433759) (lf 12953460905) (lf 69825498701855) (lf 3277151)) (node (lf 119307280490633) (lf 16980074677) (lf 127558852591782) (lf 13423181896)) (node (lf 6644080675) (lf 55530505183301) (lf 16040911023) (lf 15302516836)) (node (lf 97318121824393) (lf 1827023) (lf 141304224555201) (lf 97318121824393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eae399843b0e69 0x1eb621d84490d9d 0x1ebe3c6843f0ed5 0x1ec621d84450ed1) (w 0x11dc24b47af8f5e 0x11f421747b388c2 0x10f421847b581a2 0x6c400647b7819a)) (q (w 0x1eee2d682b48f73 0x8423dec1cb09e2 0x1ee23dfc52103ba 0x6e429647b98342) (w 0x1a6432747c18356 0x1f0e03882630c46 0x184e00286150c25 0x17423e2c5b70b8d))) (q (q (w 0x1a5c33747c788de 0x1f2600283c50c16 0x1f2e03a807706b1 0xf323e6c2850539) (w 0xa1c14d47cf8ac2 0x14306860a8fa3 0x182434d86248c17 0x169a306c00500e2)) (q (w 0x149c14082130132 0x1f56143829c8fa7 0xa6a3ebc16306c5 0x15c10847d9832a) (w 0x6e426e47db8502 0x72c15a47dd8abe 0x1f860c381e88fbf 0x18b23f1c469092d)))) (q (q (q (w 0x1bfa316c0710c2a 0x17323f2c74105fa 0xa3415c47e788ba 0x13c42d682b88fd3) (w 0x188c34c86168fd7 0xdea3f6c0710096 0x13723f7c27f02ce 0x16442c581f50316)) (q (w 0x143c3b7458b84ba 0x1fc60b780808b23 0x171a3f9c0bd0551 0x110c3b447f58a8a) (w 0x1fe60a283628fef 0x1fee0d481bd0019 0x13c23fec16306cd 0x5541b447ff8396))) (q (q (w 0x200e21184e29003 0x138a402c39309c5 0xc7c1b04425884a 0xb1c09f80da900f) (w 0x1a6c33648098586 0x202e03883c50c4a 0x1692406c3290bbd 0xb74371480f84fe)) (q (w 0x149c3b6481185b6 0x2f421448138dca 0x1d740b88796902b 0x20662f8875a902f) (w 0x1ee240dc6a70019 0x1aa4006481d8d56 0x208620c84b8903f 0xef2411c38b09b5))))) (q (q (q (q (w 0x6ac38448258832 0x20a61c584e0904f 0x14a4415c1af09c1 0x1a6c325482d8716) (w 0x20be350800c8c97 0x1bf2418c6a30019 0x42a419c27504fe 0x14fc1e6483588a2)) (q (w 0x20e60b88104906f 0x20241dc5251051 0x764108483d84d6 0xd04160483f84d6) (w 0x210e0ea82c69083 0x934422c1390101 0x21260ea82c0908f 0x202420c1d91081))) (q (q (w 0xd142f3484b867a 0x12ec28384d6909b 0x2146142829e909f 0x1d72429c1d50411) (w 0x60c0064855909e 0x172242bc2110426 0x9b404048598b6e 0x21763dc82a890b7)) (q (w 0x199a42fc2dd017a 0x15f42f346678d22 0x218e0ee820e90c3 0xf9e1f483e70ba1) (w 0xfa60d582750425 0x12bc25c813b02e9 0x219e2b185a690cb 0x156c26e486984ea)))) (q (q (q (w 0x21b60d1820e90d7 0x21be13a81af0425 0x84a438c1d90101 0x202439c2110306) (w 0x12e243ac3470692 0x1c7243bc41908a6 0xe2c21448798876 0x7641a582c090f7)) (q (w 0x21fe1a782c490fb 0x212a440c47b0bbd 0x1854339433b8676 0x1d1a30ac635078a) (w 0xca43b1484b8876 0x22160e081889107 0x221e1a883530101 0xda2444c1b30551))) (q (q (w 0x19b41e2488b8112 0x223e18882c4911b 0x176a448c5ab0b91 0x10ec37548938ae2) (w 0x225e19482b6912b 0x22662c0826d0b49 0xbb244dc5ab0bbd 0x22c1d5489d8b7a)) (q (w 0x21c1b3489f875e 0x16c42e348a18112 0xe84291839e9147 0x229e34d8608914b) (w 0xf12454c4bb09a9 0x12da303c6070cd6 0x106c040466b883a 0xa0c13780809157)))))) (q (q (q (q (q (w 0x22be1a28860915b 0x15602a838d0775 0xa6a458c54f09b5 0x5c425c48b38316) (w 0x15e427c48b58c02 0x15442bc859c916f 0xcfc0d782249173 0x150c26e81d703b6)) (q (w 0x160c2aa84fb0bce 0x22ee2ad85d0844b 0x22f60da839309c1 0x196245fc51b1051) (w 0xcdc32cc6290d22 0xb7c1bd48c180e2 0x7da461c16d04fa 0x7d2462c1cb0a22))) (q (q (w 0x171a463c50b0396 0x82a464c4d50b52 0x5a43f848cb8a3a 0x23362d484d48fe3) (w 0x233e022844b01d9 0x8a612781870451 0xb0a468c38f09c5 0x3dc10448d383aa)) (q (w 0x235628e84dc81ef 0x55c46bc04501e1 0x236e18882c291b3 0xf1246ec15506c5) (w 0x146426e466f8cde 0x23860ae836891bf 0x188a471c1dd0585 0x102c03886750d32)))) (q (q (q (w 0x239e25d84ee91cb 0x2362312c62500e1 0x55c24e48d9888e 0x23ae1cb84f291d3) (w 0x2022476c0cd056d 0x654428480983aa 0x324062860c91df 0x23ce142829a91e3)) (q (w 0x23d626084c30f91 0x23de1b183130ea1 0xb0a47cc3110595 0x95442248fb83b2) (w 0xec2422c2c7058a 0x149426f48fd8812 0x10ec3ca44df8716 0x110c3ca48ff8f3a))) (q (q (w 0x23b2481c6d91203 0xa1415c49058626 0x24262af84e4920f 0xf1229fc53f0b49) (w 0x11a42e446738ce6 0x10a2486c5b71217 0xb4c420490f88aa 0x13e62be84f89083)) (q (w 0x10c230dc6970c35 0x1a5c32f49118186 0x1a6430280048cbf 0x24562d885de9227) (w 0xa7248bc4770859 0x16c10849199122 0x8740c4491b8502 0x15062a08226923b))))) (q (q (q (q (w 0xdea48fc6a70101 0x16c42e4492184fe 0x249629284da9247 0x249e20083fb0b49) (w 0x202494c0570141 0x20f2495c35506ae 0x1644372483d84fa 0x145c28686f08b23)) (q (w 0xd0404045918b22 0x30c21743418686 0x169c1f68836925b 0x36443848378b4a) (w 0x1402438c2c50586 0x1f62280c40107fa 0x154c2d1492f850a 0x15f42d249318af6))) (q (q (w 0x15942d149338a3e 0x1d4423d8746926b 0xa143ef49378e92 0x24ee0ca87089273) (w 0x24f60e0818b0419 0x10c249fc42b09e5 0x1a4431449418566 0x196632c80708c53)) (q (w 0x1a6c31f4943866a 0x25162c185e68c7f 0x140a4a3c56f0b3d 0x2a408249498ade) (w 0x12541d2842c9297 0x17dc2be859e874b 0x253e2a285a2929b 0x254624184811015)))) (q (q (q (w 0xf8e1f183ed0b45 0x179a4a9c5b10b95 0x17408649558af6 0x247e3a2891e92af) (w 0x256601980350581 0x3c305495b8102 0x19b434d868c92bb 0x202336c3c50aea)) (q (w 0x18f2134c27b04d2 0x140cd86050d32 0x257e2d684d48c0b 0x7da04dc09b108d) (w 0x182400248478396 0x258606687468c13 0xcca4b1c0cd0571 0x64c30546598cb2))) (q (q (w 0x17b24b2c28b0512 0x229c31749678ade 0x18a403848a7800a 0x25a6066842e8c53) (w 0xdea4b5c4bb09e1 0x15024b6c3450bee 0x10042c3425384a6 0x12361ff848c8a83)) (q (w 0x7a2247c3ff091d 0xd40f141e9806a 0x79601a81e483c7 0x1f820f3c03503cd) (w 0xcc06e4587849e 0x36e01980da81bb 0x18220fc3fb083d 0xc402f40618062))))))) (q (q (q (q (q (q (w 0x18e018806280bf 0x103a3f0c34f0bd9 0xfcc206440f87e6 0x121e1fb8486881b) (w 0x1222242c3f70909 0xfe42ba448987ee 0x102e1f9840a8aeb 0x20fa2bbc3f90aed)) (q (w 0x149c437483f85a6 0x225e146889690df 0x152454c5071151 0x14ac48d405588a2) (w 0x1fbe16f87ee9237 0x20da336c3f90cd9 0xb5c4384837924e 0xe9621c83a490e3))) (q (q (w 0x12307c60f0009 0x189c03840058c22 0x188e31180708c23 0xf12038c62b00e1) (w 0x1a6431143c58ce2 0x187e34d861e8c47 0x1822313c69b0d09 0x1a6c44646098d36)) (q (w 0x199634b86648c57 0x1912318c6970c61 0x1a4430746458d2e 0x1634080048c1f) (w 0xf12038c68100e1 0x196c31043c58d02 0x18d632d86348c43 0x192231dc65b0c75)))) (q (q (q (w 0xfd41cc46498cb6 0xe6e1fa839a8733 0x321cec3f50739 0xff41cf465b8d5e) (w 0xe861fe83a0873f 0x322c3c0350b0d 0x1ab40064671806e 0x1a1635783cc8d03)) (q (w 0x32348c3fd1149 0x1a7c00646978d56 0x1a6e35d800c8d33 0x32357c6b50019) (w 0x1ac4006488d8d6e 0x249e34e800c914b 0x324b7c6b90019 0x147411249718d66))) (q (q (w 0x19bc2a4819a844b 0x66e489860b0c7a 0xad24b9c02700d5 0xa1415b4975850a) (w 0x25e606e810292ef 0x118c23585b30cdd 0x16ba4bdc5cd0b8e 0x13c050497d897e)) (q (w 0xa24145860a92ff 0x104423683ee9303 0xd3c17a4411870e 0x112422286c89307) (w 0x1b44225876a930b 0x112c3674987930a 0x1fdc3644989887e 0x112c3b947f79312))))) (q (q (q (q (w 0x110c36849898db2 0x22923d6c7ad0f1a 0x6224c5c9270886 0x263610e819f03aa) (w 0x256e139826712b5 0x25dc14e80c31295 0x1a04306494b850a 0x2343168682931f)) (q (w 0x17240948457090a 0x16c448a836306c2 0x41410081069323 0x8060e082b90186) (w 0x264e20e85f50b4d 0x265620e85f50971 0x4724cbc7790c19 0xad24ccc46902ba))) (q (q (w 0x23c24cdc28d038e 0x3343ac499d8386 0x266e192899a933f 0x85a4cec1c71339) (w 0x15d2326c0050c9a 0x1a0a4d0c0710d26 0x16fc176463b8c76 0x1f3e38187ce8b7f)) (q (w 0x3c24d1c03b03ed 0x202a4d2c03f02c2 0x13ca4d3c47908fe 0x72c28589a98976) (w 0x1844332839a9357 0x102420289a6935b 0x26c62de8880935f 0x36a4d9c7310799)))) (q (q (q (w 0x26d616182c7027e 0x22024dbc71b0799 0x19d24dcc5bd0632 0x1352303c40b0c0e) (w 0x18424ddc4bb0a16 0xf324dec3210646 0x30c16549bf8eae 0x11d421749c18382)) (q (w 0x271618c88dc9387 0x271e1c4851b09b5 0x177a1c4c3891249 0x7044b549c9865a) (w 0x6dc0d2896e9397 0x177a4e7c70d139b 0x7044a449d18632 0x274e37483cc9293))) (q (q (w 0x27562de847f1391 0x275e1fc83f70bb5 0x276609381290bbd 0x27262de81331391) (w 0x3aa4edc8a701ad 0x27262de89d91392 0x1d8a4eec67b0909 0xd824efc5fd0bde)) (q (w 0xd8a4f0c25f062a 0x7ea4f1c14d062e 0x126a4f2c03b003a 0x1e724f3c3f307ee) (w 0x1d8a4f4c5ef0bf6 0x17fc3ce48199032 0x130c27945ff8be6 0x27b602281f693d7)))))) (q (q (q (q (q (w 0x27be38381b90f2d 0x27c60fa801303f1 0x3c24f9c15d06c5 0x3aa4fac03f02be) (w 0x27e60a789f78262 0x18924fdc18f09a9 0x179a4fec331065e 0x15644db49ff8622)) (q (w 0xb12500c6f70ada 0x1c22501c42f0186 0x156c3904a058ab6 0xfc0a980f0940f) (w 0x282e2b089be9413 0xb0a506c7870799 0xada507c2cd068a 0x5ec0fc4a11864e))) (q (q (w 0x5341b14a1383f6 0xec0cb81fa942b 0x286614985ae942f 0x67250dc15f0c21) (w 0x267415b463d8c7a 0x1c044054a1d856a 0x27ee25f89fa943f 0x6e4510c1a9105d)) (q (w 0x16ba512c1bd1447 0x3240774a2782fe 0x17d43d1414f829e 0x57c1b44a298f2e) (w 0x2340784a2b84c2 0x152c1e28688945b 0x194e3298264878b 0x1f7a344c3290bb9)))) (q (q (q (w 0x6343044a2f851a 0x28ce124880a9463 0x28d628f81e109f5 0xd82325c64b0c49) (w 0x7e251bc25f0642 0x15ec2f24a398566 0x18f6489863c9477 0x284614680c91421)) (q (w 0xbba51ec2410cd9 0x6740fb41238246 0x91c12081f4947f 0x25f6149897c9483) (w 0x48e18b812306c5 0x290e0928133092d 0x176a522c7791015 0xc442f54a478ade))) (q (q (w 0xc9c19286109493 0xc9e29c85ae864b 0x2422510c1bd1441 0x11ec2ed4a4b8372) (w 0x293e0e581f8949b 0x29462fa834f12a9 0x105e13d84171269 0x182249ac0cd0575)) (q (w 0x1832529c28f0522 0x62252ac0cb018e 0xb441634a578446 0x296e2d585dc94b3) (w 0x3c252ec0b30539 0x12e252fc03b0162 0xada530c46d082a 0x216a531c285063e))))) (q (q (q (q (w 0x198c1cc485b8502 0x95c2f34a658c12 0x18cc06a4a6784aa 0xae415a860f0262) (w 0x29ae0a8836294d3 0x16dc39d4a6d863a 0x5c0324a6f8e52 0x18ac22d811f023a)) (q (w 0x149c435445b8c3e 0x21ae0ab80ea8c3f 0x1372538c2cf1011 0xe5c3a34a73834e) (w 0x29de05d881a94eb 0x10c253cc3d51015 0x3342208a7b872e 0x29fe0b1836894fb))) (q (q (w 0x17942f381430919 0x2a0e1cb84ee9503 0x23624ddc1951375 0x10f421748d98166) (w 0x9741044a85819a 0x2a2601c83b0950f 0xda2545c5bb1015 0xe044c04a8d82ca)) (q (w 0x2a2e2dc8a8a951f 0x2302548c57d0a05 0xec2549c47b08fa 0x28c0694a95872e) (w 0x13940118060952f 0x2a6e0e084f49533 0x83a54ec1570fc5 0xa7254fc01f0052)))) (q (q (q (w 0x202a4b2c2a312ca 0xa8a550c3210646 0x2a960c58aa38152 0x19ba553c09d076d) (w 0x257c14d4aa98a8e 0x2604056829c9557 0x2ab631286110c12 0xa8c14d80b51301)) (q (w 0x2ac6144829a955f 0x202a559c5a909a5 0x37255ac47d08ee 0x9845464ab78282) (w 0xad40f6829a951b 0xf7422f866e83db 0x172255cc5c90b8e 0x2af622f8abb8b6a))) (q (q (w 0xd8255fc5310f91 0x25d20f6c28503da 0x29d42794ac1863e 0x2b1652982b89587) (w 0x3ba51cca3901dd 0x294c3124ac7819a 0x71c0e1860c9593 0x2b3633d84869597)) (q (w 0x23b2567c3970865 0x25840774ad1850a 0xc440a2837a92c3 0x19bc0bd860a95a7) (w 0xc6c18e87c295ab 0x2b6613a859e95af 0x10b256dc4cb0b5d 0x21c24d4add872e)))))))) (q (q (q (q (q (q (q (w 0x50c2f34adf8116 0x171a570c57d0bca 0x146427c4ab39566 0x24cc57088aa95c7) (w 0x157c0d784dc9157 0x187e0d7861e95cb 0x2b9e13f82d90415 0x136a3eec5190fb9)) (q (w 0x6541314ae98a32 0x12f432784d704c7 0x224575c80b0c46 0x8fc24d83b3026a) (w 0x17442b1830a95db 0x2bac19187510bde 0x119c3a78aed0812 0x1d0c22e846908c2))) (q (q (w 0xd8c11f835d052e 0x2bb628988e102ba 0x189457583c308b5 0x125c2028409026a) (w 0xd8c11f8aed093a 0x144c3a1815d11c2 0x116e0c8860a8787 0xa6c575c5ad09ad)) (q (w 0x2bbe217874695db 0xa7405780b70c15 0xa72578c5ad097e 0x26043048af3815e) (w 0x21a257ac1910332 0x171c3a748698bf6 0xf0c290874910d2 0x133426586e10df6)))) (q (q (q (w 0x16a42d6829b032a 0x2aca1e1c4bb0e9a 0x21a62d6829b0996 0xf0c559c43f0e8d) (w 0x9a443343c38806 0x12e443281690616 0x103c2fd846f0106 0x100c3a286a70e92)) (q (w 0x103e3a08749089a 0xa6c328823f04c5 0x2dc048860b06c6 0x57414e8369015e) (w 0x16b41ae8297081e 0xf0c3a0851f097e 0x21a21e1c4bb0e9a 0x16a42e384c70992))) (q (q (w 0x2bc433c83c2881f 0x10421e1c40f0e9e 0x15842d3830b0462 0x1d3c2fd835d052e) (w 0x22e41e64231881e 0x1d343a285fb0462 0x1064207874f0976 0x10462d687d88463)) (q (w 0x1d44263c5ef10c1 0x84c16b8729063e 0x2cc0c586c500ba 0xa7414d831104ba) (w 0x1044370836306d2 0x16b4118874902ba 0x103c3a784bb0e9a 0x148c20886e08463))))) (q (q (q (q (w 0x8c625d874d0462 0xecc1d6843f0739 0x11c0ac888a873b 0x18243318619073a) (w 0x2bc05980b7099a 0x144c208829d0536 0x12fc1e182310e82 0xb0a118c5ad0976)) (q (w 0x1ca41cec1dd05ae 0x17c42e843ad850a 0x26f426987510a8a 0x2bc214860b06fa) (w 0x11bc1d6829d0152 0x1b141b08311089e 0x1d0c1b4815502b2 0x1b840cc81910462))) (q (q (w 0x144c4708749032a 0x151c55d819a8787 0x182c1b4897b0232 0x6640c88743015e) (w 0xeb4362440f832a 0xda414e831102aa 0xf0c3a7840f06c2 0x18421e1c1950dc2)) (q (w 0x5240ac891f0472 0x8241b180d900ae 0xeb416b8311058e 0xa1439481dd0e86) (w 0xd8c06188f8875b 0x1b140aa844b01d6 0x260439481dd075a 0x13e21d6c29d050a)))) (q (q (q (w 0x1d441cf840f8a42 0x1a9c1ce8729063e 0x1d3437083110d8a 0x77416b820a873b) (w 0x8f44ba85210e52 0xd8c0a481590c4a 0x2cc30486c5073a 0xf0c12e83ad015e)) (q (w 0x62c3a087430e9a 0x65437081990322 0x90411e84f0873b 0xf0e4c08af2875b) (w 0x5641d686110c16 0x44225fc3630292 0x21408d812108b2 0x98c08dc06f02b2))) (q (q (w 0xa2c4c086370ca2 0x13261d68199053a 0x12fc18e81d11585 0x6440ca87430c4a) (w 0x8c428983ad0332 0x22453a83b0899b 0x182432384cd0122 0x8c426480af000a)) (q (w 0x2acc0cc81910a26 0x132618d8610800b 0xda41b0814902b2 0x15862b187c6899b) (w 0xa7433cc0af0c15 0x133614284cd0fb3 0x9240e886450c21 0x1d1c1cb84ef09e6)))))) (q (q (q (q (q (w 0xd840a48159099a 0xe74002874306d2 0x8c40ca81910332 0x1d3a002c7410a26) (w 0x10a422e846f1122 0xdf4362839d889e 0xa8c26b80a90166 0x8c447087490536)) (q (w 0x133600287410a26 0x125c04881350c21 0x1742322c23f093a 0x29343a888658bde) (w 0x1d3c33785310e8e 0x191422e846908c2 0xe743a4815d06c6 0x1b142a285ab0e86))) (q (q (w 0x2dc1be837f0c16 0xa2414580a90166 0xa6c15184d709aa 0x143a085130462) (w 0x163a08ab3099a 0x135c26a83db0705 0x84406c885a873b 0xb5c0ee805d058e)) (q (w 0x145428386e10e9a 0x1b1432e839d0a0a 0x2cc05b87291226 0xa8c14282890516) (w 0x8c43a286a70536 0x216a1cec0050746 0x8440868109026e 0x422266c2d703ba)))) (q (q (q (w 0x17b2433c10d026e 0x15f427d48698afa 0x23e616b87be9173 0x29d616b80d90215) (w 0x27e407880891559 0x8fc0ae80b30892 0x1d442f7859e93f3 0x1ca4278831f0ade)) (q (w 0x1d3c16b81c10ac6 0x14ac2348213041a 0x9740ae8091093a 0x1f643084ab380ba) (w 0xb5c3948a6d050a 0x2acc29587430426 0xda412e8363047e 0x1b14425805d02ba))) (q (q (w 0x5741b1836913f2 0x62c00282310e86 0x65437081990322 0x1f66283839d0df6) (w 0x83444c87f10401 0x97420c852b0bea 0x182c308815906d2 0xa743a880a9015e)) (q (w 0xa1418e831f0636 0x1743a286a70e86 0x1fc453b810c9097 0x1d1435381d903aa) (w 0x1fc453a49f985ae 0x27e4104826712b6 0xc44425872905ae 0x17422687450d4e))))) (q (q (q (q (w 0x12fe25f83608d4f 0x12c556813101d1 0x182431b86190236 0xda41458981075a) (w 0x1b140598155053a 0x1f643a484bf0d4e 0xe8c11887430a0e 0x6640c8818b000a)) (q (w 0xe7437d81950dc2 0x30c01c80e88097 0x1ca40ee82cb041a 0x14291818b050a) (w 0xda412e83110166 0x12c3a6815506c6 0xa741ce81950dc2 0xb5c431411b8166))) (q (q (w 0x1a9c3fc894a8463 0x8c439486fb08a2 0x148c08d86c500ba 0x1b84025874d000a) (w 0x6440cc818b032a 0x4ec43444bf873a 0x20c0ed8201123e 0x9743a88611041a)) (q (w 0xda4188831f0636 0x1ca43a18a6d06c6 0x12fc3a4815d0462 0xa7405480af0c16) (w 0x1741188729050a 0x148c08d86c508a2 0x664370804b0e9a 0xe740c581950322)))) (q (q (q (w 0x224414d4005800a 0x244c32e83828097 0x22b41a388aa8237 0x2132100cae110c2) (w 0x11dc1d2439d8af6 0x1cfc18386fa874b 0x11e424a4005800a 0x65415144bf88c2)) (q (w 0x18de22187468c33 0x171c231846b1551 0xa24448860b0cbb 0xa6c05780b70b56) (w 0x260432e46a78546 0x2aea32ec5ab1122 0x151c33787d988c6 0x2bc305897b0a92))) (q (q (w 0x6440cc865d053a 0x1d0c002874f0d4e 0x11a40598918800b 0x664057819a8cbb) (w 0x1f8a425c9190322 0x364164486188ea 0x9ac1a080810593 0x125a13ec2df04fa)) (q (w 0x171a230c46108f2 0xb9a23cc5b30a8e 0x2082173c2a90606 0x9540c44821889a) (w 0x111c078486384a2 0xc7c2ef4447808a 0x13bc2d485da90d3 0x32455c39708f6))))))) (q (q (q (q (q (q (w 0x19c427f494b805a 0x242a338c1b50346 0x25c107495b8b62 0x11d42ef49f98416) (w 0x41c00f810a94ef 0x2ace031810a9553 0x36a55dc1e1058d 0x58c223413d827a)) (q (w 0x5f411d860c888f 0x2b0e0b2835f05da 0x1792578c05d0425 0x177a57bc40107fe) (w 0x16042f34af988fe 0x19d42054afb868e 0x6840d8869a8817 0x2bfe0da821295fb))) (q (q (w 0x2c0619085730bb9 0x13c581c1ad0425 0x841084b0584e6 0x151426e4b078416) (w 0x7641aa82c29613 0x2c3605f800c9617 0x2c3e0198035058d 0x1b3a543c18b150d)) (q (w 0xd3c2f34b11872e 0x2c562d885da9627 0x2c5e163813f0585 0x1f2258cc47b0859) (w 0xeca58dc37f0702 0x11e455c4b1d8812 0x142425d88ea963f 0x2c86204849a91d7)))) (q (q (q (w 0x2c8e20481650939 0x13ea4d4c5091351 0xd2c1614b2583ae 0xce41614b2783b2) (w 0x27e4030820e9653 0x1dc030883e9657 0xe7e01b839e965b 0x9ac59680210415)) (q (w 0x13fa596c83f03b2 0xf32597c1dd0a3a 0x66426b4b318f16 0x37408543818702) (w 0x28ba599c07500ae 0x9843064a2f8626 0x2cd605b80af031a 0xa7414d80b71461))) (q (q (w 0xf7e1ef811e9463 0x21aa59bc31306c5 0x18a21ec0cd087a 0x219c06e4b39812a) (w 0x2cf60d882a89677 0x2b2601f803b1591 0x1a421d0c0370741 0xfac4b94691806e)) (q (w 0x25ce3a283cc87d7 0x281259fc7030799 0x17fc40c4a058ac6 0x20662ad8ae88bff) (w 0xe223e7c5630f9d 0x17dc57d43898aba 0x8962f9822495d3 0x2cb257dc28714b9))))) (q (q (q (q (w 0x2c4044b2d85a6 0x19c628e86709013 0x802422cb0f1089 0xfdc4d342018bde) (w 0x25461fb8950934f 0x2a4a55ac3f71569 0xfdc4d74a9387ee 0x133629084cc935f)) (q (w 0x29c2322c9e70c89 0x15e42a14a718016 0x2832110c2210aa6 0x24725a0c5650aa6) (w 0x226c3ef491d833e 0x2d1616a82c49687 0x2d1e2ae854f1419 0x2d260c9818d0c15))) (q (q (w 0xb0c0c4825106b5 0x11942e64b4b962e 0x18cc06b4b4d8a92 0x153c26e4b4f8c52) (w 0x2d4e22e892296a3 0x3ba349c0710d25 0x2d560b0803f807e 0x2d5e2ef82490bb5)) (q (w 0x17dc5acc57b0bd5 0x243e492890e96b7 0xf962d283e50b3d 0xa7a5aec3e10851) (w 0x18c082429f92be 0x2d8605b898096bf 0xa8c14d8261137a 0xad25b1c36906c6)))) (q (q (q (w 0x10c47e4b658652 0x2d9e05982a291fb 0x2da62ab856b0799 0x23425b5c5b11101) (w 0x2472468c1a70ad6 0x229c54b41d783ae 0x244e4898616914f 0x1c8a48ec0c301d5)) (q (w 0x2025b6c79f032a 0x2d925b7cb17164e 0x2bdc3c54b65851a 0x2dce2ca8b719146) (w 0x228a5bac8a30f15 0x31415c4b778a8a 0x15145b94b798522 0x11a42e64b738f0e))) (q (q (w 0x2df6188836096f7 0x14025bfc0cd14f5 0x17bc57b45018a42 0x149c0d98ae695ef) (w 0x2e0618885ec95cf 0x1cc45c1c0a30571 0x6440cc87e10c26 0xa6c14e89730ce6)) (q (w 0x16ac2db85b508ca 0x1dec2e385cd08f2 0xffc1e384010bea 0x15145ba83f10796) (w 0x157c3bf85631682 0x1d125bac1c10e06 0x15143a2c2fd0f8a 0x158c5a08b750e36)))))) (q (q (q (q (q (w 0x2d042a28b710e06 0x1e2a5b8c7030ac6 0x16dc2d889730fc2 0xf2c1ff83c70802) (w 0x2e162a285c716eb 0x17341ec86790cdd 0x16d42d987cd09a6 0x22a42e381910332)) (q (w 0x12ec1f887450e36 0x1e0c5c287310a0e 0x1ba42a28b710a02 0x157c3bf85631682) (w 0x6540fb45018e06 0x2dc62af87028cf3 0x1c0c2b18b771681 0x6543a2871a96ef))) (q (q (w 0x13e43c147459152 0x2d045bb878b0e8a 0x15141fe87030ac6 0x14062808b710efe) (w 0x14023a2c2790e05 0x14061e587cf16e6 0x17f43c5895b0f0d 0x168a5b8c77b0bee)) (q (w 0x140420087458e8a 0x2dc43a24b7387f6 0x1d1628083fb0802 0x1d5c3a2860116e5) (w 0x2dc6159842e8e8b 0x9744704b7388f6 0x2e160e582ba96ef 0x174c3018b770b45)))) (q (q (q (w 0xd7428083fb0802 0x2e1e24887450b82 0x202c57185490efd 0x1f7c0b2825f0f06) (w 0xff41f8836306c2 0x59431643fd94da 0xffc2008b809713 0x2e3618889f29717)) (q (w 0x10045c3878b0bda 0x2df25c3c74507fe 0x168c2f58b7d84ba 0xfec1ff84010bea) (w 0x20043664b8f8a02 0xda40a284b1089e 0x25425c8c3fb07fe 0x177c2ee89910a62))) (q (q (w 0x26462e483dd07e2 0x14643b38a830f05 0x14c42a3877f0a4a 0x176a3b3c5050a66) (w 0x202c2988767090a 0xc8c31686830fb2 0xfc45c882611322 0x17241ee845d0ef6)) (q (w 0x1e2c51b8b750b8e 0x1c0a3c1c77b171e 0x61c11b499184ea 0x184035865b0412) (w 0x6ac15480bd017e 0x14ac16789910e06 0x1e41e387830dd2 0x1e65c387450a02))))) (q (q (q (q (w 0x115c4ec808d1015 0xd8c298824107ba 0x177c2ee88a31246 0x1e2c2d8831f100e) (w 0x1e439883f1171e 0x1e63a28b870ef6 0x196e5c789230f15 0xff40bd80a30335)) (q (w 0x641f8897512ee 0x1e2c14d87311702 0x22442da85b316ea 0x24642e685c91246) (w 0x196c3bd83ff0802 0xff4234877a87fb 0x196e3a280790e36 0x1f22398c5330b5d))) (q (q (w 0x1d9c1e280af0322 0x1dde1ee83f10eee 0x17742ed83230909 0x1d9e33785310ece) (w 0x1ddc14d89810cfa 0x1f641ee85b107e2 0x2e3c3c588a30922 0x16c41f887668eef)) (q (w 0xa744c087d90cfa 0x228c1ee84910eee 0x1ba23b3cb8f0f16 0x6640c9877f0a4e) (w 0x1ba405b82a28dd3 0x1c6c1fe865b0ece 0x184203cc74500f2 0x1e1a1fec0490c36)))) (q (q (q (w 0x294561465b8612 0xbbc00c836106c6 0x1f443ea83190b7a 0xfc4374c28713aa) (w 0xfc4180897287e3 0xf1c3bd8af70f16 0x1e1c32d871b0796 0xf2e18f89f2878f)) (q (w 0x1c0a1f8c31313e5 0xf1e3a28079078e 0xf1c28085fb0f8d 0x1d5a03cc0790f0e) (w 0x7e21e3c77b16ee 0x17ec1e3465b8392 0x10042d0859d0bfa 0xf1e03c850107f6))) (q (q (w 0x1d5c38dc25d06c1 0x9e43018b8b04f2 0x10042d0859d078e 0x1c0c03c850107f6) (w 0x1d9e16882a88e8b 0xda422e81450961 0x9741fd83ff1246 0x113c3c3878b0eae)) (q (w 0x16843a286010bea 0xfec28080790b3a 0x20023a2c3c70802 0x1d5c3a286cd04ba) (w 0x1e42d0859d0c02 0x1dde28083fb0802 0x1d5c3018b810ff9 0x9741ff840104f2))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc381877b0d9a 0x140403c859d0b42 0x1d141e3840107f6 0x61e0c381e280f3) (w 0xa8a1e3c28d0569 0x65414f43fb96c2 0xffe0ad849a853f 0x32200c17b0c19)) (q (w 0x184a280c2a90342 0xb0a306c0ad016a 0xc4c1b046cd85a6 0x1d1606684308e07) (w 0x126a3abc31906c5 0x2d1a3bbc49707a6 0x27c108477b940a 0x7c214477f8132))) (q (q (w 0x1e0e0d6820d0046 0xf323c3c6711195 0xe4421443cd80f2 0x20603c80808723) (w 0x1fc219dc0790675 0x1e4456478b80f2 0x1ff603c88448fe3 0x21c2134c07904d1)) (q (w 0x1e443a480780f2 0x21c603c8886908b 0x26a43ac0791255 0x1e41a0409b80f2) (w 0x216e03c885a8683 0x1332100c0790401 0x1e413e44cd80f2 0x221e03c8b6884fb)))) (q (q (q (w 0x2dba41ec0791079 0x19141b1407980f2 0x24ae1c783cc915b 0x25ce24e84570911) (w 0x274a49dc93b0db5 0x264636d85590ada 0x78a561c471137d 0x8fc55641e38306)) (q (w 0x2d8609880ee95ef 0x2023e7c5510f9d 0x15445054b698b02 0x2dbe0c584e29417) (w 0x26d25bac38d0851 0x17dc45749b583c2 0xe3c2b584e4915f 0x15ae2b385d089cb))) (q (q (w 0x15ec1e64b7788e2 0x2e1e22e88589703 0x2e2e28b85150ed9 0x2cc25aecb5d0971) (w 0x24ac2704b8f88e2 0x14de29b82f089c3 0x2c4a5c8c34f0595 0x15542714b938ade)) (q (w 0x2e5e29084fe972b 0x2e66290857d09f9 0x13ee281869109f5 0x202348c5311479) (w 0x134086405980b2 0x21b60ea886c809b 0x2e6e5878875100d 0x1225cec1e109fd))))) (q (q (q (q (w 0x27c2cf4049801e 0x2e6a5cfc59d013f 0xb5c1634b9b85ae 0x2e8e42d87be9743) (w 0x2b625d2c31106c5 0x59c0404ad98a42 0x6ec2714ba782da 0x77413e4ba98726)) (q (w 0x2eae20d893284fb 0xeaa5d6c55709c5 0xdf42d08baf8806 0xebc44f80469763) (w 0x2ed64618b9a9767 0x2ede010802d0771 0x176a5dcc31913e5 0x2e5a5ddcb570cda))) (q (q (w 0x24b41634b9783ba 0x11441cf8b96977b 0x25c40f08a58977f 0x18a5e0c0b901ea) (w 0x1d409c81030042 0x1c4c4dc871c9787 0x1c144dc86fa978b 0x2f262988bba978f)) (q (w 0x2f2e451845f08ca 0x2f363c989b90e9d 0x65449d8a0511bd 0x1c040ae8b630316) (w 0x2f4612f8366979f 0x2cd647083171669 0x1b6a1fdc3fb0535 0x2f3e180870f179e)))) (q (q (q (w 0x1d2c502818b11bd 0x1d5c370800516c6 0x2f4e21b815d13ce 0x1f544f989e11669) (w 0x1e2437a87510fa2 0x1c4a59acbcf17a6 0x1bdc1b183010632 0x2cd43938bcf82ba)) (q (w 0x1e843bd88de966b 0x1e145b1818b032a 0x1bca3bdc95b02ba 0x1dee3bd8bd392b6) (w 0x2c8c12f890d1181 0x11a44708363026a 0x1dcc3d4815d0fc6 0x10dc3bd87890dea))) (q (q (w 0x2f564ad87248ef7 0xaac59a877b0e4e 0x26b61fa89ac8ef7 0x2a5c06980a70539) (w 0x29ae1918a6a966b 0x1ddc24d826111c9 0x1dee228877a91cb 0xfea579c28b15e5)) (q (w 0x5643084bd79692 0x9844de4bd98292 0x2f641b4836317b7 0x2f7651b8af317ae) (w 0x1e745efc7790dda 0x1dee3bd8be18e3e 0x28c4217862f152d 0x28c657985ab053a)))))) (q (q (q (q (q (w 0x184254bc15b1641 0x2bcc5eb8a3116ae 0x2f96098842e97c7 0x1ddc33785b91102) (w 0x2a5c5f1814b08c2 0x11443ac875308f6 0x1b8c3ad8af317ae 0x1dec38a87550ec6)) (q (w 0x1dee21b82ab01be 0x12f418a864b042d 0x85e2d782ef05e2 0xd8a25ec0050e95) (w 0x2efc3bd464b91b6 0x11ec0ee8bbc8ef7 0x2f0c15448db8eb2 0xc2417f8bc6977b))) (q (q (w 0xbf44ad870c977f 0x2f9e4ad8bcc9787 0x2f0e3bd8bbf1786 0x1c3a5f4cba50589) (w 0x16cc53c4beb8612 0x11f4130825f14f3 0xda42e485cd093a 0x2fac3d484690fc6)) (q (w 0x5743c484370f66 0x1dec5e186f50f2a 0x2fb618487069787 0x2fbe0d281b712e1) (w 0x2fc616882a90e0e 0x2f065e1877b1782 0xc4417f89b10e7d 0x11ec49682d1058a)))) (q (q (q (w 0x1dec21b87591787 0x2fce5e0875b0ec6 0x2d5c0a5815b0cb1 0x1d6423d8b6b0fc6) (w 0x2fcc3b085b1121a 0x1d8c3aa84370556 0x13ea5e0cbc10eb6 0x3d43b34bf384b2)) (q (w 0x2f043dc81dd14b2 0x1dee3bd82d1161e 0x137a5e0c19516c5 0xc402c44df8ab6) (w 0x126c130860680b3 0x19b25fac3670eee 0x1ddc5fa825f072e 0x2f6a5fac3f506ce))) (q (q (w 0x2bcc470836317ae 0x2f6e38e877502ba 0x16e42dd815d17e9 0x11ec4408b190bc2) (w 0x279c1308be29633 0xc8c06f815d11c2 0x2fd621b847b1632 0x18b45fbc7770ce5)) (q (w 0x2a5c0ae8571122e 0x1c8c38b88ab072e 0xc8c1908bf50e32 0x16445ed847b1632) (w 0x1dec21b82ab08a2 0x1ddc2b88a329633 0x22ac53583630f66 0x11442c886e5152e))))) (q (q (q (q (w 0x1b9c375815d08f6 0x1dec21b8b190de2 0x11f40988ace9157 0x114430887950ee6) (w 0xda41b1826104be 0x1e9c0ae8af317ae 0x22ac39387890dea 0x22ae5f0877b086e)) (q (w 0x1d4a519c2190311 0x11ec2288b1995ba 0x1dec3af8be18eb2 0x1d6c3b18bf5886e) (w 0x18cc06948ab9156 0x2fe623d8adc81a7 0x7ea5fdc7930ee2 0x2f5c4564bfd95be))) (q (q (w 0x11a4456c8e115e6 0x124c1b14bff82ba 0x300e4ad87929803 0x2f32602c8ab177e) (w 0x1f8c603c70d05fa 0x301423d843702ba 0x2f4a5dfc8ab177e 0x1bac4dc86e105fe)) (q (w 0x30165df878c97a7 0x8bc25d894709dd 0x151438389ef0f82 0xaa43b583971146) (w 0x1e6c3018451017a 0xb442878c0517da 0x1bb43bd87991156 0x10dc5f047c1977e)))) (q (q (q (w 0x1dec3e0875f0eb6 0xd8c12f8a928f83 0x57448688e10fc6 0xe5c47e8beb0f52) (w 0x143c22887950ee6 0x1e7445584370556 0x1f043d386f50ec6 0x16f44e847c18ef6)) (q (w 0x13c24a3c74d1157 0xeba2eac5a90baa 0x2fe43a349d1872e 0x27be2ef85bd0e82) (w 0x212434b8bf91149 0x14c02b8081069a 0x2efe16b887d0062 0xb5c5df87f90205))) (q (q (w 0x2f8659a842e977f 0x2efe16b888f177d 0x301638b8bf90e39 0x11842ed85710ce5) (w 0x1ddc4f38a8b0c5a 0x2fa60ae8be89813 0x202a605c7c105ae 0xc840488a8b1126)) (q (w 0x2bbe2de8aee9127 0xc643a08acf0e8d 0x2bbe4a38aef0bbe 0xfdc23d86e90e39) (w 0x302249bcaef126e 0x2a5c53583630642 0x10bc604c76902ba 0x30342178790981b))))))) (q (q (q (q (q (q (w 0x2294261895c981b 0x8240e081d509e2 0x1c124aec3fb0316 0x303423d8c0f8602) (w 0x30c2288437126e 0xb1249bc77b1816 0x15c430a4c0b85ae 0x2cd41ee845f13ae)) (q (w 0x228c49185b1162a 0x251c5e28bcd14d6 0x2ae43b8461595de 0x275c2168571072e) (w 0x2a414e85ab149a 0x302459a8631177e 0xaac06f8c0514d6 0x251c4ad87a4928f))) (q (q (w 0xaac06f8615181a 0xd8c1888c0a8c2b 0x11ec3c989230926 0x1f043bd84370c2a) (w 0x5945904615926e 0x119422f85711016 0x248c58a8b0114d6 0x1dd43c987690b62)) (q (w 0x2f2c58a4947885e 0x251c3d285b11246 0x11fc1fb87c2928f 0x2bbc041880695df) (w 0xda41b18b010622 0x1e442d889230926 0xcc4a3847b0f26 0x24dc22886150186)))) (q (q (q (w 0x1f040f5877b086e 0x114458c87588c2b 0x18543bd875f086e 0x24dc23d8758926f) (w 0x2e415446158c2a 0x223c48a8bfa926f 0x18543e082d705fe 0x704475488f886e)) (q (w 0xb043a387410e96 0x223c4f783110632 0x2f415481b3086e 0x223e30a87c105ae) (w 0x1c2c447847b1149 0xaa40d081ab0362 0x1f0416b877b017a 0x2172447c4510c2a))) (q (q (w 0x6c4452494785ae 0x3d44a349ef8342 0x18543e0888f0066 0x190c0e840f597ea) (w 0x2c0427986158c12 0x2dc2d585ad0512 0x223e57982a30536 0xc442ec8a9b0581)) (q (w 0xeb40bd8996928f 0xf4400e88f509e6 0x40c01c83b1075e 0xd8c1b0814502b2) (w 0x1204241888f128e 0x14341cb8af3085a 0xb5c0f582ab0ed6 0x11443c684370ef2))))) (q (q (q (q (w 0x75454383609537 0x10b44b88947111e 0x1dac28683970176 0x10dc16b81eb0556) (w 0x3fe54d80ff0f1a 0x21241a6891b0101 0xb5c43e86b303aa 0x1e6422880fe950f)) (q (w 0x10dc53d876a81ff 0x3fc06184510f1a 0x1dec3cc87c10e3e 0x25c207fc0f50eb6) (w 0x2f415481a10362 0x3fc07a87c105ae 0x3fe0ec820881eb 0xafc5db841b100d))) (q (q (w 0xb5c42d82110426 0x20220dc0d900ba 0x824133827384e6 0x5ec2794a9b833e) (w 0x2c66051843095df 0x10c405b847d114d 0x16b4261829d085a 0xc4416081c109e6)) (q (w 0x37c0ae8af306c6 0xe5c28682d70556 0x2c861cb8910914f 0x10dc3d384510ee6) (w 0x10dc2288773114e 0x1dec3e087950f4e 0x1dee07a87630f3a 0xaa2346c68d0aed)))) (q (q (q (w 0x1dec39380bd15fa 0x3d607a87c105ae 0x18423bdc4030939 0x9841b447c184c2) (w 0x10ec0ae832317c6 0x1c144f9870108f6 0x2cd615580df0602 0x26f40c983c317ad)) (q (w 0x9844ad878516c6 0xf0e0ae836306d2 0x1ddc3374b63966a 0x2efe048849a976f) (w 0x15c4405816506d2 0x117c5808b1514d6 0x11ec21d892308ca 0x1bcc3758b158b62))) (q (q (w 0x1ddc3d98892978b 0xda453583630936 0x1ece0ae847b0876 0x2d8c449c6e70dd6) (w 0x2f2e18086f696c7 0x1c725e6c2d116c6 0x1c645e68725162a 0x1d1a5b1c2d116c6)) (q (w 0x5743ab87430f66 0x2f125b1cb630f67 0xf6c08d4bc58dce 0x2fd62928822979b) (w 0x2fd25fcc43917f1 0x119c5214bfb8ad2 0x16ec518842f0cde 0x28c621d847b0b72)))))) (q (q (q (q (q (w 0x15c40a58461176d 0x2d5c4408a4d0666 0x2bcc5eb86571462 0x1d64199c43b08f6) (w 0x1c543aa82ab01be 0xbac5b186e305a2 0x290e4ad87609463 0x56c309846117ed)) (q (w 0xa6c5f180b7031a 0x29342b887d515e6 0x37c3ac847b0876 0xa1c2de87550556) (w 0x1c54518873f13aa 0x56e5b186e305a2 0x42408380950ff9 0x28c64dc871293ab))) (q (q (w 0x2fe40ae88e511c1 0x28dc5358b350e32 0x239617f8bdb08f6 0x2fec0ae8bc10f1d) (w 0x1ebc3ba871d0e0a 0x224c17f88e50876 0x1c9438c8b149127 0x1c32472cbdb0786)) (q (w 0x300c23d815d0fc6 0x2cd421d8c02966b 0x2f144728b3585fa 0x156c49248939126) (w 0x14941da48e58716 0xc245e349258716 0x1ece44987b296c7 0x1d5415580df0665)))) (q (q (q (w 0x1b8c3ac871505d6 0xbfc52143338f66 0x280a199c7b30666 0x11ec21d89b10622) (w 0x56c199873f0eb2 0x2bcc5eb415b8f66 0x1ece3bc8bdc8667 0x1c7c449c2fd0e0d)) (q (w 0x29123d9c6ed0f66 0x1e6c130892308d6 0xd8424084830ae2 0x2c042ef85dd17da) (w 0x16f418c8bdd0e3e 0x1de43c687b30e92 0x56e0ad875b0dda 0x2fd41c4854f0799))) (q (q (w 0x1c743ba8bdc8713 0xf0e1e18bd48f67 0x10ec4f38bdd1795 0xf0e0ae83c30f66) (w 0x2cd23d9c2fd0e19 0x18421e1c3c305fe 0x9843a187130666 0xda45358a370632)) (q (w 0x280e1e1815d13e6 0xf0c5018b6317cd 0x18a43198be08787 0xda404883211407) (w 0x57424d8a6b06c6 0x11ec37382ab01be 0xf0c36e86eb0876 0x7e21e1c3c317a6))))) (q (q (q (q (w 0xc0437e4b3595be 0x237a5dbca4316c7 0x62c0ca875d0ad2 0x1cfc37e82870536) (w 0x1b8c38a8bb71486 0x56e1e1815b0ebe 0x1d64521843b1785 0x1c7a0adc3c302b6)) (q (w 0xf0e0ad875b17be 0xb438381a512e1 0xaa4491845d0852 0xb445f6879b017a) (w 0xb607a815b0786 0x56e1cb84390859 0x20c02b895d1379 0x302418885d9100e))) (q (q (w 0x574579825d06c6 0x1dd43d7850d11c2 0xb5c38e87690f22 0x30340618be88787) (w 0xf0c16b847b0f5e 0xf0e01682d7161e 0x42c16281451749 0x216c20d88568873)) (q (w 0xb5c21c80d90a56 0xf0c58783a100ba 0xf0e07a802d05ae 0x42220dc52b0779) (w 0x14a41dd44398062 0x215a4aec05d0716 0x174295885b00aa 0x15c5f9808090af)))) (q (q (q (w 0x14743388230974b 0x2e945d14bb783ba 0x7745d080d905ae 0x2c3c0ee82d70586) (w 0xf0e01683c305ae 0x4245d2c0bb103d 0x24b402e82d71086 0x11ec21d8add0ea6)) (q (w 0xb407a875f0eb2 0x2f0e06c8ba29783 0x2f043ac843b11b5 0xf0e01682d70786) (w 0x42a46dca870e91 0x143448889470ff2 0x2b524a3cadd072e 0x23d427784f30ae2))) (q (q (w 0xebc1d883d1003a 0x223c24089470072 0xaac286839715ba 0x1f5446d488f95e6) (w 0x42405480bb12e2 0x215a46dc05d05ae 0x1dac42bc8db01b2 0x3d43c683a1111e)) (q (w 0x1de401682d703d6 0x223e3cc875b0d66 0x223c1d088570f5d 0x1acc01682d701ea) (w 0x234a42bc3c30e3e 0x3644b8808117e6 0xb5c0298057058e 0xb1a447c1dd0d66)))))))) (q (q (q (q (q (q (q (w 0x215c0ee888f1786 0xb416b83c30d66 0x2d2c17981888787 0x1ee2179c1d511a6) (w 0x2f408482a90066 0xc405e85008f73 0xb5c280c7b900a6 0x3d401683c30f73)) (q (w 0xa2c00d8bcc805b 0xa8c26b84d50512 0xf0e0ca84110536 0xc043a844d58a2a) (w 0x184423483170f52 0x1c3c1b183330c8a 0x23fc1b48a8d04be 0x1d8c3ce878902ba))) (q (q (w 0xb4393802d0dea 0x1ea4486875090af 0x1e74387830905fa 0x229a42bc02d10ae) (w 0x1c9c22283971222 0x1e9c3b987950f72 0x5dc04e841a911f 0x17416b810d10ce)) (q (w 0x1a6c0c58852813b 0x27405480bb0546 0x1741d0836904ba 0x1e740ae82d7111e) (w 0x3d442b87b90e4e 0x192a04ec02d0ec6 0x1e740ae809d03ba 0xb442b82d70ec6)))) (q (q (q (w 0x18a413089f0805b 0x18bc3198a53013b 0xfe42b9847f01aa 0x2e143de82911136) (w 0x1ca207ac1cb0fbe 0x1a6220dc31f0632 0x3d223fc1bd0352 0x13c207ac50f063e)) (q (w 0x19b22ebc5af0bae 0xfe44d0464b838e 0x214e43485e10b72 0x215e2b781c109f9) (w 0x1822447c08d177d 0x3543178633013a 0xa3c14881330ae6 0x1f7c5a18b850f7a))) (q (q (w 0x24fa04ec31f0396 0x143c5a18b850f76 0x59442948a78396 0x11ec2d8886890a7) (w 0x236e36f86eb0de6 0x192a49fc1511711 0x16e42dd82b5080a 0x2d0c44d85e1092a)) (q (w 0x5641b3464b8bbe 0x119c545494784c2 0x192c06882b5048e 0x10bc440889b0bc2) (w 0x23aa325c47b152e 0x2fb438f49a18396 0x25264a482b4950f 0x223256ac2470569))))) (q (q (q (q (w 0xad20d4c1a9037a 0x2d0e11e824114b6 0x25aa5c4c1cb16c9 0xc7c0f6496b8396) (w 0x248c6008868977f 0x2f725e0c5b1063e 0x229c07a4bc38e5e 0x2efc5e140f5863e)) (q (w 0xf2c36f4bc3805a 0x1cea5e1c02d1786 0xbfc3944bc592b6 0xb44dcc7331372) (w 0xf2c5e1802d0e22 0x1a54203862c9787 0x13b4203c5750cda 0x10b42f0849b048e))) (q (q (w 0x16e42dd82b50f6a 0x11ec18f88690b56 0x2f043c94bc78876 0x71c4298bc69783) (w 0x16c415a87850f6a 0x11ec21d88690b56 0x37c07a8bc1063e 0xb45e188db178a)) (q (w 0x101c1ff89ac81eb 0x16ec06881c7085a 0x25d42f0864b0b72 0x11ec440842f114e) (w 0x2d8c39f464b8876 0x192c46dc32910a7 0xb4371872b0eaa 0x2522325c0f50eb2)))) (q (q (q (w 0x226c2f0875f072a 0x10ec23d88a7085a 0xca417f873e9293 0x1d6432587151292) (w 0xb407a86e30e56 0x1f3207ac0f51486 0x229c04e464b8152 0x1cd204ec31f0a1e)) (q (w 0x1d6c376802d177e 0x3d4543894981ea 0x11e41ee8a3c950f 0x1f642e383611246) (w 0x1c1c3ee87970bba 0x2743cc85b1063e 0x1e6c06f87790dda 0x1d6c4a4871f150e))) (q (q (w 0x27601680f50e6a 0x3d61fc83f70bc1 0x422473c50711cd 0x223c501494980a6) (w 0x1cbc2f083610482 0x280e535873308f6 0x47c05b83d700c9 0x18e430e8111023a)) (q (w 0x127404886290c46 0x184457a83fa823b 0xc0437c43d78c4a 0x37c3d58a030836) (w 0x1c421fdc3cb005a 0xfec01683cb1372 0x140616e850087f7 0x117c5268bc91145)))))) (q (q (q (q (q (w 0x248c23d8b1508ca 0x1cbc39d87330b62 0xf2e1fd802d0796 0x91c3048a970c49) (w 0x17840bd80cf01a2 0x6423d897512ee 0x1d5414e829b11b6 0x1cac3ac843b050a)) (q (w 0xa721fdc3cb005a 0xfec3a9461d8152 0x13b43af84fd0a46 0x7042b7842d072a) (w 0x11ec04e89750bc2 0x1d6421d802d0e56 0xb439588db0796 0xf2c38a8a430796))) (q (q (w 0x2741e586a910be 0x23405b89968797 0x28c0bd823d0292 0x2b041b08363053a) (w 0xa1418f88f312ee 0xf2c01687350eb6 0x18e627383a087f7 0x1acc1fd885f0e3d)) (q (w 0x1f0204ec09d0796 0x10021e5c3690666 0xd8c4ba808d047a 0x27cc3ce43fb86c2) (w 0x1d44180870e8803 0x1d8c20083130f57 0x1006016809d0e7a 0x22fa3e0c0431595)))) (q (q (q (w 0xfc43a8485f8ff6 0x25dc05183fa917f 0x4741b443fb8032 0xfec18d815d15e6) (w 0x23cc42c85c90b6a 0x11a43c4891914da 0x10043d4879d11fe 0x2743b1802d0e7a)) (q (w 0x1d4417e870e805b 0x1c9c2e485b711b7 0x27420087a9005a 0x1e7420087a908d2) (w 0xf7426c402d813a 0x4c556409d87b2 0x6541e244018112 0x26e612284f091ff))) (q (q (w 0x280e58b885b0411 0x168a51ec1c71591 0xf5424e477b8ef6 0x11428b81fa9487) (w 0x2a1e2af85a694d7 0x2a5e39d82cf0de5 0x1a62556c15f0c49 0x2b0636d81b7034a)) (q (w 0x6ac0d081b1105d 0x1afa560cac115eb 0x1eca58ac6c505fa 0xc2437d47b385fe) (w 0x4323d9c7b30e9e 0x2564403805702de 0x11fe0d9847e92b3 0x432412c52b1049))))) (q (q (q (q (w 0x2a7c5954bbf80ae 0x2cae09283fa953f 0x74a5e0c04503f1 0x286a5e1c2ed0302) (w 0x1d406e4a1b829a 0x2f2617e870a978f 0x167a5e9ca7d0e39 0x159c59f4bd584ba)) (q (w 0x5360a68aac97af 0x3ba556cbc90e99 0x2c5436049c19382 0x2f6e13380809793) (w 0xd8c3e68b2b11e5 0x294c15b4a6394c6 0x2f7e0ac83689657 0x2f2a5f0c28b0539))) (q (q (w 0x15c1044bcb85fe 0x61e127818697c7 0x2d02127c55b168d 0x14645724b418ac6) (w 0x2d1e2368b5c95cb 0x25aa54dc00b1535 0x2c3c03c496b8a16 0x280e5878a0280f3)) (q (w 0x2ef24acc2d712b1 0xfe42034b5d827e 0x47611f811c880f 0x2d92179c1a305e5) (w 0x2ef614685bd1786 0x23b25e1c059076d 0xb3c4714a5b94b6 0x15d4324869497cf)))) (q (q (q (w 0x1774123853d177a 0x2ef61468b65113a 0x6f605c81bd0551 0x295c2a1825703cd) (w 0x4dc06d41e78446 0xa6c1be8aea826f 0x13605d804c8447 0xf323e0c03d0f81)) (q (w 0x10a405d800d11a2 0x183c06948d19256 0x136c5ce894a81a7 0x10a2307c51911be) (w 0x9845ef4a578176 0x295e1c98a5695d7 0x29d25efc0bb16e9 0x2d442704be982d2))) (q (q (w 0x296c42b82ba89c3 0x12042164857819a 0x2fce22b842c94b7 0x2d2a5fbc5491541) (w 0x1f0a5a5c189043a 0x3343c94bfb911e 0x2d2405689649803 0x13042774965955e)) (q (w 0x2fc4b84c058a62 0x30362ae84da9813 0x19d631186750819 0x248c1ee84570d21) (w 0x1f3c3e346919146 0x304614688ec8f8f 0x22ea609c1950fa1 0x1041d84c1588ba))))))) (q (q (q (q (q (q (w 0x29162a48a44982f 0x26402f80211051 0x30661c583bb076a 0x102e3bb840b0935) (w 0x135a3bbc47b1509 0x2eea208c1950822 0x27764eb862b13ba 0x249a1f4c05d07d1)) (q (w 0x14ac1f44927800e 0x145414f43e985ba 0x1f0a14fc545140a 0x16c43c24a858112) (w 0x15242e64c1b93ae 0x179c2458b68983b 0x27da5b4c5f50bd2 0x4d45f249f7824e))) (q (q (w 0x2d6623a8b58983f 0x1cd2610c3130e75 0x136a611c7490626 0x1a7a1f3c3e70ace) (w 0xb0a612cb0f059e 0x11744484c27869e 0xa1414387289853 0x2da643a8b689857)) (q (w 0x13e02781ad005d 0x116a616c88709c5 0x16d455c445b8332 0x68c1054c2f8cde) (w 0x2e660ee8b989863 0x10ca606c92b1819 0x82a619c0c308ea 0x1f325edc9f917b6)))) (q (q (q (w 0x1f4c54c4c358166 0x6bc2af852710de 0x30de23a888e9533 0x260a212c8870849) (w 0x21fc09e8a51044e 0x89e2ae85a6827b 0x2b5a443c135085d 0x3bc1b483630112)) (q (w 0x241614689049307 0x33422181551305 0x260e38086f90e0a 0x3961b180e512ed) (w 0x15da4bbc31d1429 0x134a349c3f90d26 0x49c5b04a1587b2 0x2d8616682c2824f))) (q (q (w 0x30e61cb850d09e5 0x30ee0b78ba70059 0x48c1b0823b0f85 0x217211dc5b705da) (w 0x30960f582cf184a 0x30f62e485b70df5 0x1aba61fc4490da9 0x2cf2620c88d0a0e)) (q (w 0x11e43844b3d859e 0x17b425585e69887 0xc4029800c8957 0x10e60198438988b) (w 0x260a59dcb3b0211 0x2fdc2e34c4783d6 0x2fde2d88aeb0fb2 0x29de20e8a77096d))))) (q (q (q (q (w 0x202a624c0ab01e1 0xf542d981350122 0x172454e849d13ce 0x29fc11f87d90b9a) (w 0x29fe0b1844908d2 0x12742e68a790b91 0x112424b813513ce 0x149c5434a7982c6)) (q (w 0x312e0ea8a9a950f 0x31362a7855d137d 0x176c2f0823f1515 0x10b406889ac989f) (w 0x69437e4c51885e 0x1c52629c029103e 0x25a2552cc53154a 0x110c3ac4c5388f6))) (q (q (w 0xbb412185dc98ab 0x282c2e842438656 0x1f4456d85c698af 0xf3262cc2870b6e) (w 0xb3c4444387870e 0x316e18386be9113 0xcb4177812f0bbd 0xf7460283c4825f)) (q (w 0x298a196c5c70b92 0x15741e64a63863e 0xc0435f4c058a9e 0x1774348836098bb) (w 0x176a348c5b1122a 0x11742e44c5f88ea 0x318e18c869098c3 0x31962d985470b89)))) (q (q (q (w 0x2b225e3cbc700c5 0x2e144b582b90492 0x14445e04c678396 0x198c1cd84309783) (w 0xae40e181cb0c12 0x110c47780ad016a 0x108c2e840b5819a 0x23be059843c8847)) (q (w 0x2c4a634c475159d 0x72c15c4c6b8afa 0x1a262de868898db 0x1f1a488c911058d) (w 0x30ac14d47c78bf6 0x31c6066878e98df 0x14f40be80a50c99 0x6444e82ef0bba))) (q (q (w 0x4c406a417d8486 0xdea06ac2b9056a 0x2aca121c0d90fe2 0x90c085464d9552) (w 0xec2121c0630682 0x18942028609007a 0x212a01ec8fd1016 0x17342e485b30fb2)) (q (w 0x22760568be09097 0xf2554c18d1561 0x1eec15c8249019e 0x11f42d684c30982) (w 0x56c61c891709ea 0xf628b81cb072e 0x56e28f85790b3d 0x3c23ddc45b155d)))))) (q (q (q (q (q (w 0x5541eb8aaf9116 0x110c3c84ab18166 0x2f7454280f09567 0xc8c1908ab306d2) (w 0x1e04059815511ba 0xa8c20080f0950b 0xda419183210512 0x55405988dd053a)) (q (w 0x14b42bd859e8803 0x11745a38821079a 0x17242fa814504ba 0x15143d3836306c2) (w 0x1c8c05e85c70d22 0x1e7c22785b71826 0x17ec2b0482183d6 0x1c8c5b686a68ac3))) (q (q (w 0x1b525a3c79f0f02 0x202c4f183171042 0x16dc4f085c70a92 0x20863cf84790f02) (w 0x1f6441082fd0e99 0x20863858b4715d6 0x19bc19982fd0e45 0x24342e6874d0a92)) (q (w 0x1e04410879908d2 0x1c2c3cf87d908f2 0x2d1e21d87909043 0x2db63cc802d187d) (w 0x30fe0db81a51119 0x48c47983fb0539 0x4542e44c73851a 0xc4c14682ef06c6)))) (q (q (q (w 0x29cc44641158b6e 0x2e6a539c55f14ae 0x2f8e16b81d517c6 0x223261fcc3f0e15) (w 0x27ca63ac1a10362 0x6a43f94a7f94fe 0xd9263bc2d11042 0x234c5f1831104ba)) (q (w 0xd9449b888c86cb 0xb440ae8c770de2 0x1bc463a875f0f4a 0xd963d2875f18ee) (w 0x1e941b28a7f0da9 0xc2438543658ebe 0xd963d38365126f 0x1e9463bcc631559))) (q (q (w 0xd963af8365126e 0x31de3af8c770f4d 0x1e944e282ff0e99 0x31de3af87a718ee) (w 0x1b541688c3f0551 0x15843854c3f98ee 0x1e9c4e28aac8ac3 0x1d7c61f80bd0daa)) (q (w 0x6a4212870a955b 0x138c2bd892a8353 0xc442fa855f0bce 0x1b540aa83630e16) (w 0x6a43fd82a905a2 0x2ab41b287990d6e 0x1f3c2e841a98ebe 0x1e6423785f10ff7))))) (q (q (q (q (w 0x22321b2caad06ca 0xaa405f80bd14e2 0x208437882cf18ea 0x1d7c0d483650f4a) (w 0xd96181870a8353 0x102424e41a98352 0x1d3419f87a68be3 0x2b12410c5b70b62)) (q (w 0xe6c4d68663038e 0xfe0a9803e838f 0xe6e20c844d1249 0x1e92406c5bd1019) (w 0x6a439c8115126e 0xbf43a683650ebe 0xa1445941a98e16 0x2bcc3ec811c86cb))) (q (q (w 0x4540ae8b4708d2 0x1e040d487230f4a 0x47653688e113e6 0x22ce3a683010e15) (w 0x47608e89f30626 0x4c4044801315ed 0x3ac078836306d2 0xa7414482a302c6)) (q (w 0x21fc549892c926f 0x2e6c16b80830f22 0x1e924d6c73905d6 0x191438584690602) (w 0x4744d686f10666 0x27cc11f815d168e 0x4760d4872311c2 0x17bc2f4847517f5)))) (q (q (q (w 0x243418b87a50796 0xc4411f811d0e9a 0x1e04470815d13e6 0x4765a381a90e46) (w 0x19163e189650c21 0x1b544b2c0b3126d 0x1e043d38b47023a 0x100208ec1a90e46)) (q (w 0x2db401686d50f02 0x1c8c248835d0ba6 0x2a0208ec11d0352 0x219423883cd0af6) (w 0x2a4e17c874c935b 0x1c2c18387a5121a 0x30c208ec11d0ebe 0x14c57f4aad83aa))) (q (q (w 0x2bde183870a958b 0x1c2a57fc5f71769 0x116c3374b4785f2 0x17416f821296db) (w 0x223443a88d2976b 0xb5c35b805300ae 0x2576228895c97f7 0x3e65d380f91081)) (q (w 0x5f2043c0870761 0x2bec36a417d8b7a 0x2a4c618c1a90e46 0x30c44594a938e16) (w 0xa043fa89929167 0x149c54287a716d2 0x1b5408e87990d6e 0x1e923fac1a90e46)))))))))) (q (q (q (w 0x24624c9c8b30b8e 0xa240cc87c908c6 0x152444e829d0546 0x264c61fc0b30a8e) (w 0x6a439186d50f02 0x29724c9c8b30f4a 0x1c8c36a89930b56 0x234c09e49938352)) (q (w 0x2a644c1834f1616 0x1e9c2fa83a10736 0x1b544c9879f150a 0x1e64549875f03d6) (w 0x1d340d48723023a 0x15843cc413d9862 0x2d1c3a643a1823a 0x7c455980f08ac3))) (q (q (w 0x2cc0aa82a306d2 0x1d7c0d487230daa 0x4f609e86f11526 0x264e0d48c590e45) (w 0xba43fa85ab0539 0x2a4c3af813d05c6 0x6a439186d50166 0x8fc60f8ab0827b)) (w 0x1e44221880111ba 0x1b543c0813d0f3e 0x6a4549875f0e46 0x27b))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,102261359853621),(22,139653010686105),(30,255044967790932804413021413417),(31,396339308874874897),(36,9740479889253112872969),(37,68725651185700),(38,7969822190145161535621),(39,59243748495756043683463301),(42,1044945627757355141),(44,905319193217540233),(47,756688309946753156),(48,900803498022609028),(49,900812294115631236),(56,1824000733125787664),(60,6899911046515465175184),(64,95668115996806),(67,31435318297265438485389329),(77,105015240040582),(78,468429892825489444),(79,9445804952208547651729),(90,250090184728802307448267677721),(105,16321753078515690612342788),(106,84023517550922875531362322),(109,10604445847),(110,12215107735),(114,3283813213184631152665),(122,8523472958),(123,455615133428830169469295992983),(124,65591346981557735961862278),(127,55617340003333672759754888),(138,68723839295543),(141,2804229396312455528452),(142,15435874401),(145,549474892626935839),(147,396351403905458184),(151,572024226845179935),(155,10805772439),(158,126454038765670),(166,14462598670296438546457),(167,3579064697305511960584),(173,9445795944459469922480),(190,4685752250338071846933),(195,100067035119783),(205,20771398479256600583512382829347618820),(212,15436521574),(222,1031425481885556869),(227,2068984064398590102674059879907332),(235,1040434329870999715),(241,819750800968704165),(242,1035923583082487970),(243,584378731420946396319946408099),(244,1035927981531652258),(246,292768064330965033),(256,9408979015304679530630),(267,20272775652228229230524936322814263312),(272,129208119943341),(273,887266307975061540),(274,77078356111406828315222185),(275,9445777926760882086064),(276,128655344099495),(280,70126220757662197494259848),(285,309508586273183539191775297552),(289,2854789422611554308242654901640788923720450180),(295,15906676860),(297,131403183644834),(305,91882088771732427979923472),(308,97318390186118),(313,6530931123547442233478),(318,69822587350213336656715910),(335,1139541001409732628),(356,7010591510957521100953),(371,55012803293035415825744020),(377,76775239019107007375679651),(402,14610172621787475927056),(403,67077659254834),(406,309521885896230007989437317190),(409,26642653225),(413,869299743993495686),(416,869299743725060230),(434,11073413173),(448,3837377684774920298501),(451,15705120965),(452,1876169),(456,990910679035838597),(460,179226167279687),(461,125909182521542),(462,1153061708111552695),(463,1638599),(464,16980426854),(466,3579082731498989232197),(470,468430992672432175),(481,468429891416006697),(482,4021867644610805350476),(483,34088820334630),(485,23576451797930922918281246),(486,1917132),(491,3726593612800409714704),(495,490942942085906458),(497,1153052361323290800),(498,1153052362061488304),(499,1153060608398893261),(500,905323042515001497),(501,13221625997),(504,53330676506679),(509,193138293460732052867383541781),(510,193140408490507962174721302532),(511,436900846807678993),(512,4685869354374750707737),(515,274854729019146898384798203934),(517,117269383594356077916061712),(518,1513262256791060496),(519,140203236311209),(520,468429891147571241),(523,1153052360249286801),(525,837769594772398143),(527,1008921229187940496),(529,140754468831429),(530,125905692557461),(540,972878684850651271),(542,436896996301938708),(547,3578997148809330630676),(557,1787984580960362514),(560,572010485097627680),(572,8389484645),(575,125906229436456),(578,12913153249393756520478),(579,12913288357932669026334),(580,12913288357382577635358),(582,15034212510),(583,17047478430),(597,1148548761964232865),(606,125356808290357),(607,572010485097627728),(611,140204712976574),(612,119686534126692401072554000),(614,571993586896374400416123781254),(618,55530169475113),(623,139103590490276),(624,15571132580),(626,1044961021390069924),(636,140203303690438),(637,130857387237542),(640,118759403888793),(667,4501496505172345896986),(671,9445800448059164459184),(672,1144045712696983726),(688,126456790040634),(693,1153060608197492941),(698,1648378493627318318),(699,1648386740300103726),(707,126456052408487),(709,8818575088861592231974),(712,126457260343401),(735,481919248948936746),(746,4686026994657910317094),(747,38387232159456449800847398),(760,3579082729848781930513),(767,1157564200911634496),(770,3689528979070252105732),(771,32039854998555396720361488),(772,216056316706820),(773,218255339962372),(774,1842001386934575125),(775,8707903660212201382022),(776,1783468336479453200),(777,224852409729028),(778,16322195845417702990692356),(780,55528894308372),(781,3252489),(782,9999654962),(783,139103590260905),(784,3350797),(785,1751943139087859728),(786,1765453937969971216),(787,3219821),(788,1805986334616305680),(789,1769972933713313868),(790,1842015131635269648),(792,3252503),(794,3350807),(795,102260554547225),(796,1630311),(797,2875675),(798,3689583022265780551684),(799,3219749),(802,23576009058058754641305616),(804,3350823),(805,9999671349),(806,534850550051423522048869318800),(809,1819489437118480400),(812,193137991266184148706750873616),(813,3837386664484639416328),(814,68725986730009),(815,3252549),(818,3252551),(819,3285319),(821,9445746397715736297617),(822,4095654622005155168302),(823,1783483732595425356),(824,1040457419346722981),(825,1837526928123871308),(826,29017208394613596604317712),(828,3837377660033761067016),(832,10872717391),(834,15705145479),(836,69826370822199),(838,1765480330611736622),(840,572025878998425662),(841,4649079464410648657936),(843,109962035494984),(844,92369849450536),(845,139648849444990),(851,563005483993440292),(855,125355198283876),(870,869299193969451174),(884,4685909886771397091381),(897,35738087776304),(909,11878801470),(920,67077525037106),(930,396364600662482969),(939,69823350923296),(947,824258248618221716),(955,572010484828921881),(957,633897239908037660842060873760),(959,8560230603689764896913),(961,574470677118281420653844545669),(963,8523427187535362990246),(965,1013405584475758726),(981,139654956302394),(982,15033630809),(983,15034024025),(984,13422567513),(985,12147720250),(986,436897548205482015),(987,436896997308817433),(988,972878136974057625),(989,1787984580960264210),(990,4058752127206357917737),(991,8523224525002375504008),(992,193140711054053807001964789769),(993,2877912777171883245584),(994,8389492795),(995,2072801),(996,32039854985043495507607556),(997,864796144299327633),(998,3691421716),(999,2072813),(1000,3959857188),(1001,77379960349964539169898641),(1002,3959857172),(1003,53330676531225),(1004,1024091),(1005,8560118005452541993105),(1006,127008962420909),(1007,463904850171019305),(1008,1148548761762881719),(1009,563003286044213280),(1010,109963310071866),(1011,14832083052),(1012,32439284318230),(1013,4058752127205888016406),(1014,193140408490553001469529890820),(1015,9445602264932320272537),(1016,106114751643782),(1017,101167217803417),(1019,13423018073),(1020,10805059646),(1021,17181941980),(1022,828762947555868816),(1023,4058752127208773836841),(1024,4362469401),(1025,129757741818020),(1026,129757741351045),(1027,7010586999660439797894),(1028,828762948092846232),(1029,32039854985043496313012240),(1030,69825297080375),(1031,9445804950007913652393),(1032,833265447134036008),(1033,1049448671051579432),(1034,990910678432129177),(1035,8412440461270913384512),(1036,139103724937412),(1037,102265454100538),(1038,900819442619162696),(1039,105563988983872),(1040,8486371573646226317414),(1041,129757943210185),(1042,8302007721203017785480),(1043,1026920232185536612),(1044,127558718398628),(1045,1044961020786090153),(1046,125907571679401),(1047,11544051844),(1048,98966919217204),(1049,11879653440),(1050,7416419867933875028104),(1051,1153049062788432048),(1052,68010047216041584393093256),(1053,15369576612),(1054,869292046204256390),(1055,8560158545546373832840),(1056,869295345141883030),(1057,828762948092846230),(1058,1148524020670529670),(1059,3837386668332527419400),(1060,7010591510957722460310),(1061,37782658519634101267660837),(1062,1153061708312879287),(1063,56631627382820),(1064,30240126828564),(1065,139101106339898),(1066,8412580045369423429668),(1067,574474000999981850562608422937),(1068,8389361723),(1069,97318121750662),(1070,828761848581095558),(1071,1040457421494329478),(1072,1004371442890637344),(1073,105015105847459),(1074,140204713017564),(1075,7969822189595405746312),(1076,572024229194113079),(1077,436897544044462100),(1078,70126146975197199200444552),(1079,1031425481348817032),(1080,1148522920890466438),(1081,8560118009301034098824),(1082,1148522920622030982),(1083,9445746396615218036889),(1084,98962556788788),(1085,1031445275444060308),(1086,6899911046515867852950),(1087,1148520721666203798),(1088,572024229395619902),(1089,9371810715761507786807),(1090,93469495549991),(1091,396364600192524310),(1092,1031424932129874068),(1093,35736275525641),(1094,126454709911654),(1095,436900846807425041),(1096,8389361715),(1097,123157853151328),(1098,92365487022120),(1099,69822948237334),(1100,9445881511201578803369),(1101,69825297104947),(1102,3556974611),(1103,3837319124235667931153),(1104,35738288791561),(1105,8523849836),(1106,10872717398),(1107,4685936913316762279977),(1108,59380540940324),(1109,69825297129531),(1110,29319845722916824937734176),(1111,140203236270263),(1112,129208187396292),(1113,139103657197670),(1114,8302025743848535761049),(1115,129208187412678),(1116,140203303690406),(1117,140754468774108),(1118,127558718136453),(1119,9371783728250885775415),(1120,311984466277949306299178270736),(1121,9445602264932320223377),(1122,3800358072196287201288),(1123,3800484172986323378212),(1124,563009334029361188),(1125,69823915520289693616095396),(1126,554002134774620196),(1127,328785314464317460),(1128,70730610047152242583347334),(1129,855785096552456355),(1130,1062976521021759652),(1131,3246955742287815188500),(1132,436889299586457625),(1133,139650124464186),(1134,4362584089),(1135,129757876101284),(1136,6510092336),(1137,1040435979876753577),(1138,16980418761),(1139,60480052568134),(1140,436899747296051225),(1141,463926292795432998),(1142,391847256133091353),(1143,436896996302168089),(1144,193135270555792614949463916548),(1145,3691421732),(1146,31133492715770148257153028),(1147,9371783728248738209824),(1148,8523220017553987543176),(1149,855785096552505513),(1150,31435650374687562276347921),(1151,269902968419197943424791945253),(1152,139646433173529),(1153,139648178307161),(1154,391848905669009433),(1155,30240126844950),(1156,1044961020786090148),(1157,8389607521),(1158,8389402683),(1159,71335072974976156246933652),(1160,6789226069122295193670),(1161,145687572529156),(1162,69827377741886),(1163,436899197540294726),(1164,68725651185684),(1165,905324691513983121),(1166,680091924392255508),(1167,837765198806908986),(1168,9445602264933326987424),(1169,8523849820),(1170,1031443075883933894),(1171,89070643503128),(1172,62870636635070971071570060),(1173,15705350341),(1174,83019436851287),(1175,55529028624425),(1176,9445881512850846253229),(1177,9445881510651823202480),(1178,391847256132993049),(1179,29319698103928238987485204),(1180,463904850171043881),(1181,1026915284315185189),(1182,8560081976653508829221),(1183,15089873544343584096289),(1184,3247018808627597598759),(1185,311984466314865314643757482000),(1186,1153061708111863998),(1187,35738288988177),(1188,65288783422201560281809029),(1189,108312969625734),(1190,9408902454662783312048),(1191,1153052360450637933),(1192,38387305910397901178519568),(1193,69827377856604),(1194,140754603040958),(1195,65289410679062857581273236),(1196,68010047202547279460507796),(1197,8523849825),(1198,1031434828875374745),(1199,486445941139071012),(1200,56218297500276246609862664),(1201,391843407506751513),(1202,3579064709952177610777),(1203,140202632265839),(1204,423386749323370521),(1205,495452590638030889),(1206,9408708773487305949344),(1207,138549337817212),(1208,123156175028320),(1209,7099155351487940967603626408411166),(1210,34088551882790),(1211,35737819144217),(1212,55617303037778584380014728),(1213,217711691792462),(1214,67076987772963),(1215,62870636635070970534658181),(1216,218256615301124),(1217,819749694543822873),(1218,109961364119641),(1219,123158725328985),(1220,1144024266716463193),(1221,89070643478617),(1222,842273747243442339),(1223,401132468977764085492573405188),(1224,139104127090728),(1225,1035896640617881659),(1226,9408852908468805566609),(1227,554626153516774707917492453380),(1228,563003284097548308),(1229,32439284391977),(1230,193135270371347692210505252868),(1231,864726316518416407),(1232,3800484190580187258921),(1233,3837107435809445978117),(1234,3579064689608527872017),(1235,38387305919409498479771664),(1236,463926291855884326),(1237,463926291654434857),(1238,1153061709319864544),(1239,38387305919409498815537198),(1240,572010484828979259),(1241,128656552149046),(1242,1040432681274597528),(1243,128656552132660),(1244,4058752127208773902383),(1245,486445391383273513),(1246,14610393306415957008400),(1247,128656552230976),(1248,57430728336364073327468552),(1249,122601452789782),(1250,69823350923289),(1251,1062976521022054601),(1252,4685869343927108313108),(1253,752161617890566245),(1254,1135006623510863996),(1255,138550613155964),(1256,31435871735624143573909512),(1257,128656552034344),(1258,7969822202789545296020),(1259,8523825231),(1260,69827175915551),(1261,25993897523213369436422148),(1262,2576168109073645564602134200680478),(1263,141304223744064),(1264,35738087710761),(1265,35738087579673),(1266,3837233542096906035205),(1267,53332220174368),(1268,141304223744096),(1269,468430990793293859),(1270,3837251552646923583513),(1271,99517145063510),(1272,468400752277372933),(1273,6510092350),(1274,3246919713490326421521),(1275,396351403905458196),(1276,8560118005452542083217),(1277,486445941138989091),(1278,14462819353826146312208),(1279,140754603065407),(1280,139104127189044),(1281,6789226070776797757576),(1282,16980484196),(1283,1139541009933041716),(1284,396339308874858513),(1285,139104127287360),(1286,138554170245244),(1287,1148524020133961894),(1288,32439284260889),(1289,468400752277348360),(1290,3984965149814424313933),(1291,3837377657284981891077),(1292,67076786446371),(1293,14610172622886114959385),(1294,193137386508090400267556749316),(1295,51987721358538431929761808),(1296,125906229493925),(1297,125906229436548),(1298,15369412773),(1299,67073565040675),(1300,1157550457016320096),(1301,35736879570961),(1302,3246847647099859902472),(1303,463906499706937385),(1304,56221692011957276891422772),(1305,788225053687054499),(1306,1071983718397567139),(1307,69823350825001),(1308,2109588495269298967992738181750792),(1309,140754603040990),(1310,193135270740291588581002256393),(1311,5922721126019523259307649279262724),(1312,499956736397221924),(1313,4021827107815978278944),(1314,37220919453081069725216976630066692112),(1315,131400163344478),(1316,1153061708313116735),(1317,1044961020786155693),(1318,572024230268117079),(1319,3837386668332997222408),(1320,1148547112696766647),(1321,216057726263300),(1322,215425142586392244015402713092),(1323,1031445275443667077),(1324,824258248752439446),(1325,572007186361409606),(1326,3557179417),(1327,396339309344661509),(1328,1153045214162165920),(1329,572000037992063029),(1330,3173164278886158188548),(1331,140754602549415),(1332,212942311331950671283905249284),(1333,328789163828871193),(1334,53330676473887),(1335,1135009372893569078),(1336,824258248953847960),(1337,574473699912643985166602281062),(1338,65288746528717261757423752),(1339,633893310161182119145451241534),(1340,2535541388632694724605089060954128),(1341,463919145969852438),(1342,463918595274367001),(1343,68725986828313),(1344,140754603065568),(1345,4058752127208774099017),(1347,9445764404414980137129),(1348,5054876298941544603718),(1349,38387933023129164310626320),(1350,53330676359185),(1351,14647169698224553762867),(1352,140203236311206),(1354,31435871735624144043712520),(1355,9297992278594801811496),(1357,55616971036922052972101768),(1358,563003286044213273),(1359,574464631308560197744541761685),(1360,314468809833471633321965903888),(1361,9999654948),(1362,105564190449728),(1363,65289410742128095838478472),(1364,3557105699),(1365,486445941139087396),(1366,70126146975197199670255779),(1367,3246919708542524096529),(1370,32040113316027771239383056),(1371,14966767767),(1372,14610384323408709820494),(1373,1040432681274597526),(1374,8389402715),(1375,274855635270704175494994214916),(1376,12148056104),(1377,1139539363417817152),(1378,70126146975193350909665413),(1379,3247018800379179769864),(1380,193135270740314107678650736649),(1381,193135270371347694958948777988),(1382,14462814860124271362078),(1383,3800452665933491150870),(1384,391847256133115929),(1385,9445602261634254364705),(1386,499933647189983279),(1387,23576451842971867531247632),(1388,9445804952208480247977),(1389,549499084701319205),(1390,463922444571959369),(1391,436900846807162889),(1392,140754603008159),(1393,140203236565190),(1394,127008962355369),(1395,1031430429688012966),(1396,17114341551),(1397,4362412049),(1398,468429891147571236),(1399,3837386691973973581859),(1400,70125113957525223174865049),(1401,434195),(1402,12148088997),(1403,139103657533542),(1404,572024229395415071),(1405,3959857177),(1406,1144013822497169534),(1407,9408708776785840775321),(1408,572024229798092847),(1409,70124486732196270763475077),(1410,8560118007651766509701),(1411,8560118009301034123397),(1412,127558718095469),(1414,99516675170438),(1415,12349530247),(1416,684603773108674584),(1417,1153061708312830135),(1418,99516003336216),(1419,101167352037535),(1420,396364600662204435),(1421,262473817026211141840735059986),(1422,31435650374687562141933576),(1423,14610384323408374276174),(1424,680100174488068169),(1425,3579082729848782200849),(1426,1071984270166532259),(1427,842274297670394025),(1428,869297544769233062),(1429,1769948742108233732),(1430,70125077104573321095487640),(1431,1040457421293019305),(1432,139653681873022),(1433,65288783480757152201777297),(1434,257520848090868980952139612177),(1435,35738087776288),(1436,900812295256481924),(1437,7969822202239789465736),(1438,824258248953725061),(1439,15705145516),(1440,15906218108),(1441,571991241227903023),(1442,869299193969320086),(1444,1787958191875989522),(1445,628931575185540754824962015395),(1446,68726255525965),(1447,212949262803023434589264822288),(1448,129208187396260),(1449,14832099453),(1450,3579064689608527888401),(1451,69827176415279),(1452,1153061708111528031),(1453,1148547112495489214),(1454,495233748711255771530059260052),(1455,4381495701185263034733794614706308),(1456,869299193969549478),(1457,139101107347520),(1458,69822948237350),(1459,3557064729),(1460,1148541612319703174),(1461,572025878663061566),(1462,262473817026211143488928784402),(1463,129757741613093),(1464,3468384250457588424743),(1465,38386973837479376142655527),(1466,990910678767403141),(1467,140754468774093),(1468,30239120105491),(1469,8389492833),(1470,12819243073),(1471,3800425643785031442457),(1472,17114718412),(1473,247725469846380563),(1474,463904850170945558),(1475,14832083003),(1476,572013781484757033),(1477,125357748199465),(1478,12818587713),(1479,1144053409278304382),(1480,1148520721598955670),(1481,1153061704890245231),(1482,1139539913710534820),(1483,127006882062505),(1484,1148544911861538985),(1485,1148518521636069520),(1486,1044962120432017571),(1487,1153052362330144913),(1488,824251651682672790),(1489,69822255308815611099938950),(1490,864780199165861952),(1491,869290396399902854),(1492,129757741424773),(1493,9445881510651353235601),(1494,1058471819668201636),(1495,7711207445555250249796),(1496,4827797863492606607893446817030214),(1497,5354813653491273922465216791248900),(1498,70125113998057619821199513),(1499,8523427186985137283208),(1500,69825498456123),(1501,38387896255756103330775116),(1502,38387896237719712239640616),(1503,65288783422205408773832849),(1504,3800358068347996520473),(1505,534852968530387177594783252633),(1506,1135007170179113014),(1507,7379517376985113370756),(1508,83566776451096),(1509,16980074548),(1510,4021714505177285935108),(1511,9334863219055458263092),(1512,292768063793995808),(1513,6641291777432923570201),(1514,1153052362330144817),(1515,1139541013557977260),(1516,1783468337754652705),(1517,574459795199453369606232850566),(1518,572000037992046633),(1519,990910678767444101),(1520,3556933651),(1521,77075773301490041740353689),(1522,423386749323436063),(1523,1040435979809628329),(1524,68010047171014384816431240),(1525,139654956753022),(1526,139103254782048),(1527,1008905833944490080),(1528,8264965603269759107168),(1529,418884799030812742),(1530,15839568073),(1531,314474552821514197060192559145),(1532,572013784035156041),(1533,77077507326958167091388518),(1534,257520848090868980952139595793),(1535,4612122915974116974633),(1536,1134975279509479447),(1537,138546988720214),(1538,1941733),(1539,9297974234509478731841),(1540,1008905833206161504),(1541,855784545856987286),(1542,128658431582413),(1543,16980074582),(1544,391847256401567769),(1545,55529297059881),(1546,140754468773981),(1547,31435318297265438485323793),(1548,70126147119322284827148440),(1549,16912474191),(1550,68726255485005),(1551,48384350609439),(1552,9297978736455878959163),(1553,8264979114614571147327),(1554,100617462030484),(1555,1148520721666203814),(1556,14832082995),(1557,102266795630643),(1558,125907236135076),(1559,14610384314612012662860),(1561,1004385735937810502),(1562,3691421721),(1563,1004356049123549201),(1564,463924643527991334),(1565,9371729704300569567366),(1566,102266125131868),(1567,4612176966317343416345),(1568,1035953269493497961),(1569,125355869315179),(1570,92919605436553),(1571,819749701523349529),(1572,396334361072525320),(1573,55617339989819574940057736),(1574,130307497394240),(1575,314470018906865200539743010832),(1576,252568181017997329591599218704),(1577,4685909892270431592473),(1578,105559089479705),(1579,1153060607593283648),(1580,68726255214645),(1581,139101174169624),(1582,139100771516440),(1583,122604070322286),(1584,14832083066),(1585,572025878998425659),(1586,68726658211932),(1587,2089338276640140509479552537509897),(1588,8227711776020429873174),(1589,1153061707843068087),(1590,463901001544704022),(1591,102266795630628),(1592,1026875694313054231),(1593,36875115483089753118007349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471449,get4 s2471449 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471449 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f609e88b30f49 0x1e9a335c16f0cd5 0xc4443886d58d22 0x19ac1d087a50d6e) (w 0x4743cc813d089e 0xe8436a87a48feb 0xc4408e87990bea 0x113c52b888c8dab)) (q (w 0x223609e811d0f32 0x25621c8c0bb0721 0x4743cc89190152 0x1c8c1d087a5027a) (w 0x29841e648b38352 0x113c5b48a5102de 0x1c8c3c08bdc92b3 0x25643d34a518352))) (q (q (w 0x4743cc86b714a2 0x29443d34959827a 0x4743cc89590bea 0x1a9c23c8b6c92b3) (w 0x1174235888d0f3e 0x2bcc22788b30fb2 0x1e044ac86f1131a 0x1e9409e811d0f32)) (q (w 0xe840d4830f0e46 0x11ac3e4488d86ba 0x2dc057884b0322 0x11e43ec87cd11e6) (w 0x6a439187811097 0x29ca459c3a10f4a 0x6bc293855f1006 0x1e6422788b30f3e)))) (q (q (q (w 0x22ce378813d023a 0x7b4575831d0991 0x22cc4798af31692 0x1ce40d487230f02) (w 0xe840d4830f111a 0xf8c1e644c986ba 0x19ac4ca89310bc6 0x5bc35b8269083a)) (q (w 0x21c408e8799027a 0x1fd452881430f4e 0x1adc36a844f1166 0xc3c09e811d0f32) (w 0x13241ae83a10352 0x1b542278a768cd7 0x1e9c3c580810b62 0x1ce41a7834b069a))) (q (q (w 0x1adc26483110cd6 0x1e9409e811d0f32 0x264c3a6434b8742 0x13261d087a50696) (w 0x19ae26485270f3d 0x83c109824b04e5 0x1e9a139c2d717d2 0x1ce409e8bfb18c6)) (q (w 0x1d341d087a5022a 0x19ac13946d58696 0x4f408e87990d6e 0x45439c870b035e) (w 0xe843d284c90f3e 0x1e64227834b0e9a 0x9ce36a813d023a 0x1f5409181190795))))) (q (q (q (q (w 0x16dc143878113c2 0x9cc378834b0e9a 0xe843d281a90e46 0x1e941a5874d10b2) (w 0x113c3cc42738742 0x1e9a1a5c13d023a 0xd044228739177a 0x7ac16f837b0622)) (q (w 0x9cc3af81710d6e 0xe8608e8799027a 0x1582264c0d91689 0x1d7c22e87a510b2) (w 0xe843a6456184e6 0x9fc1bd88210676 0x10743d286b705be 0x18042b0834b116a))) (q (q (w 0x1e64139875f02e2 0x24b21d0c13d023a 0x18c3c88105087e 0xdf4208879f14ae) (w 0x1dbc45a841d0852 0x16441a584b308ea 0x5c4300856110ee 0x4743cc82730ebe)) (q (w 0x1c8c1d086f1027a 0xb54121466b8352 0x2a405d87cd0e72 0x21dc20e83a10cd6) (w 0x1adc3008561116a 0x4f4139875f02e2 0x1c8c1a5811d0f32 0x9cc3af8af70352)))) (q (q (q (w 0x1a8c5ee869e823b 0xb1c3568a5905ae 0x1c1658339103e 0xd45c886bb0016) (w 0x2374493413d8066 0xce440f8311027a 0xd400580070596 0x1ec039891f0066)) (q (w 0xf2a09ec6a500fa 0x4140a2812313c2 0x1ab4019829d0152 0x113c2db82870062) (w 0x6a45cd869e8353 0x1a940198a590d46 0x1cc35c813d006a 0x6a41ad82ca8353))) (q (q (w 0xd74175807d00f6 0xd43528033027a 0x2784398880a8353 0xa1c09186ad151a) (w 0x8245be82c08487 0x117c121869f05ae 0x171c2e4818b07ba 0x1c0d489710fa2)) (q (w 0x4f42db80310016 0x1a940198a590d46 0x23720d4c6b9006a 0x249c16582438622) (w 0xd400580330352 0xb3458741a98d4a 0xdac58742738d4a 0x1a9401a80330596)))))) (q (q (q (q (q (w 0xb2a0d4c1a90d52 0x1a9401a8033171a 0xd2e0058007103e 0xd2c35987c70351) (w 0xb5452e89268353 0xa1c352800b161e 0x4f40d482730d46 0x1ac421f86aa827b)) (q (w 0xdc01888248353 0x10ec35841a98352 0x1874082427392e2 0x10dc018803302e2) (w 0x10e21a5c13d050a 0x10dc15582e10c3a 0x1a8c1a5813d050a 0xd2c21b81a88697))) (q (q (w 0xc4c17e891e8353 0x1cc1a5c363105e 0x51409e807d00f6 0x41421c82db103e) (w 0xcc21b81a9017a 0x262c003800b0062 0x1c139800b000e 0xdd40bb41a98016)) (q (w 0x41421c807b00e6 0xa7401880330152 0x9ce09e86a3050a 0x10e408282db02ed) (w 0xc40198273017a 0x10ba139c07b00e6 0x4f406680eb0926 0x1a6c2fb85e886d7)))) (q (q (q (w 0x206c18988970d52 0xc4409e800b000e 0x25c423486b88743 0x1a8a249c00b000e) (w 0x124c2b0c0b305fe 0x33403d848d0742 0x4f40d486b106d6 0x1c4b88273124e)) (q (w 0xbfc35c436b8016 0xa34351891f08d2 0x1ec03988ed15a2 0x25c4358813d00fa) (w 0x249c1b5800b000e 0x4721b5c00b04e6 0x243435c43a1872e 0x1c17b83051036))) (q (q (w 0x1c4b884938016 0x44305461d8016 0x58432b80eb01de 0xcd63568943066a) (w 0x1aa430e88ef0d45 0x249c09e800712e2 0x1ae232bc00b04e6 0xc6c48f8a790ac2)) (q (w 0x1f403d80730626 0x8f43124561827a 0x158415d8b2b06ce 0x127400884770116) (w 0x1ed407580ef092e 0x1ab4066865702c6 0x9cc493800712e2 0xdac09e81a90016))))) (q (q (q (q (w 0x314c09e42738d62 0x22a400e84d286cf 0x1a8c24986a886d7 0x4c075885102c6) (w 0x11de09e81a90022 0x1a8c5738983103d 0xe2c15c882b050a 0x143c62084e90d3e)) (q (w 0xd400580070a0a 0x124e273813d0556 0x1a6c09e89670fd5 0x13a6188800b000e) (w 0x243c2a784130d09 0x584045849d08ba 0x11dc29487ed0772 0x13a412281cb0d3e))) (q (q (w 0xdc01886ad0716 0x10bc23e84750746 0x25c41b387b70926 0x3341398455000e) (w 0x2c493813d0352 0x17a42c985ec8827 0xee601b80310772 0x15142e188650d71)) (q (w 0x14ac1dc837d09a6 0x584045849d08ba 0x91415687ed0b5e 0xc441d1813d0d5a) (w 0x222a156c69f0976 0x9244c78335029a 0xa3c148828d14a6 0x11dc15682b90fd6)))) (q (q (q (w 0x124c20986b518ce 0x1edc1b3869b0d5a 0x1154217847d08ea 0x6a449380cd04e6) (w 0x2c0038971027a 0xd429184fe829b 0xec0e342ad806e 0x1adc156869f16aa)) (q (w 0x11f43db83a3029a 0x3341398455085e 0x25c409e81a9124e 0x28f20a6c00b000e) (w 0x1ada0e3c13d0d5a 0xab609e81cf055a 0x1aa423483050d71 0x584450808b093a))) (q (q (w 0x1a7c1568477131e 0xa3c14886a3038e 0x5344768ad10576 0x9cc22a842f08fa) (w 0x4f40d48927019a 0x536005800712e2 0x3340a6815701dd 0x4f40d48971124e)) (q (w 0x10f20a6c00b000e 0x1c4b8814d0152 0x53609e800b124e 0x211a0e3c1b91759) (w 0x534358428f808a 0x2c003834a829b 0x4f403e807b00e6 0x25c440f815d055b))))))) (q (q (q (q (q (q (w 0xcd630e800b000e 0x14141d885210741 0x2b5c10684090112 0xd401886ad04ba) (w 0x62c47081eb027a 0x1ab414e829b07f6 0x1ed414284510d56 0x9cc0a686b1103e)) (q (w 0x6a409e83350d46 0xd2e005800712e2 0x24bc1b3cae30d69 0xf435b813d006e) (w 0x25c4356834b0d3e 0x9cc35884510d56 0x1c0d483350d46 0x53409e802d0016))) (q (q (w 0x24bc1b386b68697 0xdc356819b007a 0x2c003895b0d36 0x11a42e685c90b66) (w 0xa7400c87d915e6 0x4f40d482850536 0x9c446586b6806f 0x1a7c61c86b505be)) (q (w 0xdc0c6817b0322 0x11a42e485a9105e 0x2c0038971006a 0x53435884510d56) (w 0xa6c0c5834b04e6 0x4f419a86a3050a 0xd2c18386a0806b 0x7da01ac0350d72)))) (q (q (q (w 0x1a8201bc1f50112 0x464077414d8606 0x5360a686a88353 0x241448f82fd0d41) (w 0x1ac4039807d00f6 0x44a039c13d029a 0x514156407b80f6 0xc40198105029a)) (q (w 0x1cc34e844f017a 0x2cdc40f4073806a 0x2a4082814502e2 0x2bec34e829d089e) (w 0xc400580070066 0x1cc3518285006a 0x1c005881b027a 0x44e092836280fb))) (q (q (w 0x2cc34e844f1071 0xa7405480310066 0x1cc351813d050a 0x1ae20a6c6a9006a) (w 0x12ac42582530602 0x10a449586b505ea 0xb840f5868508da 0x1ec155835d0872)) (q (w 0x4140a283630622 0x1a7422780310066 0x1ab4531869b0166 0x1c005829d0152) (w 0x1cc3518285029a 0x1ee01a807d027a 0x1ab4531857b0d35 0x53403986a30016))))) (q (q (q (q (w 0x12ac003807b027a 0x4140a283630622 0x2cc34d869d089e 0xcc14e8a630152) (w 0xc4356800b000e 0x1cc3518285006a 0x169a003c14d027a 0x1742005c27f0a4e)) (q (w 0x146408e403188e2 0xd63df811c8067 0x472039c4e70a81 0x13fc08e407b8afa) (w 0x4f627e811c80fb 0x7a20a6c5030239 0x139c0f241e989ce 0x94e273858683cb))) (q (q (w 0x472139c51f0239 0x139c29642ad8a36 0xcd6291811c85eb 0x4721a5c51d0239) (w 0x77408e43678a42 0xe862bc811c83bb 0x4721dcc5830239 0x78408e44098afe)) (q (w 0x76e0ed811c83c3 0x472112c2250239 0x24cc08e441389f2 0x10f627385908873) (w 0x47222aca350239 0x271c08e4477929a 0x12ae571811c8927 0x472100c2010239)))) (q (q (q (w 0x8c408e44e995c2 0x13e640c811c8463 0x472263c4c70239 0x133408e44fd91be) (w 0x13fe3ee811c899b 0x472281c6710239 0x88408e41d783ae 0x14663c3811c8443)) (q (w 0x47227dc4fb0239 0x22bc08e451b973a 0x147e4a2811c8a3b 0x472290cba30239) (w 0x2b6408e452395ca 0x14b65d5811c8a53 0x4722a0c8e30239 0x9f408e4561936a))) (q (q (w 0x15e655d811c84fb 0x4722becbb70239 0x217c08e457f972e 0x161e597811c8b07) (w 0x4722c8cbe70239 0x183c08e4593964a 0x79e27381e68b87 0x472273c8570239)) (q (w 0x23e408e460f916e 0x195e5cc811c8c3b 0x472335c8b90239 0x235408e46719522) (w 0x103e207811c8d0b 0x47234ecc6b0239 0x15bc0a6411d82b6 0x16041a385ea82b7)))))) (q (q (q (q (q (w 0x36003800c8d3f 0x27aa350c0b310d5 0x1c04046a38732 0xcee003833a8103) (w 0x9a2352c0070fe1 0x1c4034269800e 0x1aae00388448d53 0x21d2356c00710e1)) (q (w 0x1c04d46b1800e 0xd0600383408137 0x802359c00710b5 0x1c2664201800e) (w 0x1ad6003883c899b 0x148235bc0071619 0x1c5d34521800e 0x9f6003827c8d73))) (q (q (w 0x160a35dc00710b9 0x1c2e14583800e 0x1b5600388d08b87 0x252a378c00717b5) (w 0x1c61d470b800e 0x1e00380f88e47 0x19e411f808907f9 0xae449c8131118e)) (q (w 0x3b207cc1cb050a 0x76c04043fd818e 0x33444b46798416 0x44e08983fa8e63) (w 0x15021fdc0d90101 0xb2435a473985ae 0x25b21b9c2df06e6 0xd1457f474d85aa)))) (q (q (q (w 0x1dbe1a0837a8ebf 0x1e062a080570681 0x1ab412686b106b1 0x17942cf8b9f0286) (w 0x1ec1b3824d8bce 0x1e2e0a483628f0f 0x2bec3684791862e 0xd823ccc35d005a)) (q (w 0x1e441eb8315075a 0x17bc4d6479f8976 0x1e662b187490f32 0x1e960d6819f12e1) (w 0x9323ccc3010f31 0x2192126c57b0a56 0x1e6438347a78f9e 0x2cc46b47998f36))) (q (q (w 0x1ede183875a8f6b 0x3c4076815311e1 0x1e643db879a82a7 0x15c1a086a88f33) (w 0x14660ee85188f6f 0x150a3dfc27f0b45 0x1e6438347dd8742 0x1fc615688228f33)) (q (w 0x17923fac3670279 0xb440de480780f6 0x20662ad84fc837b 0x1e6438f8bed0f35) (w 0x1e6e06c864c8f33 0x177240dc07b0bcd 0xcc33548218b62 0x20e631c895c904b))))) (q (q (q (q (w 0x150241ec2490aed 0x774169891b0682 0xd1446186a8908b 0x215e1cb878c908f) (w 0x195c290805d073d 0xb44162465785ae 0x217602b821290b7 0x1aea125c24b03c5)) (q (w 0x5b45df485f85ba 0x21ae60482a882db 0xaa2438c83b0ed5 0xc7c3484875859a) (w 0x222e16782a890ef 0x2372446c98701d5 0x90c46948a19846 0x2284167886b0487))) (q (q (w 0x21ae38381ab1126 0xa742d58c3f0b8d 0x20b444648938166 0x3c2446c0df0e0e) (w 0x1f0c044882d130e 0xda41b1823f0262 0x223406f81eb0e0e 0x2cc3bc88930f2e)) (q (w 0x1e640aa886b0e3e 0x1e963d2870690d7 0xa7414d80af08b5 0x22863f9871e911b) (w 0x1de423c866f111a 0x17242e383dd0f4a 0x21ac36887d90b6e 0x8da446c7490f32)))) (q (q (q (w 0x242410583eb0452 0x21bc2938b5100ae 0xa1c45048af84ea 0x1c1c4578797111a) (w 0x1b442e385450f4a 0x1e643a485b710d6 0x22862958af0911b 0x1d2439a8c23078d)) (q (w 0x1cd46118c72878f 0x223416e82d70e3e 0x16dc43586d10ef2 0x2e6a446c7990e92) (w 0x1de442548b380ae 0x1e3245ac79903d6 0x309c39c81c111d6 0x1dac45a8735069e))) (q (q (w 0x9d444687a51142 0x21ac368802d0e0e 0x22d439a47a586ba 0x1b443cb87a505ae) (w 0x44c15b47a590d6 0x44e14288f3053a 0x14343c687af13a1 0xfac11b48b58ed6)) (q (w 0x14c02b8971043a 0x5e44cb48b78e0e 0x25c405780b70106 0x1c1c11b802707d6) (w 0x8741c98970804f 0xc6c18e87cd004e 0x21bc16b87350226 0x9d44468779116e)))))))) (q (q (q (q (q (q (q (w 0x24242af886b0da2 0x1c1c3d281af0a4e 0x9c17e871e804f 0x1e62013c88d0e0e) (w 0xc0c38f47a598b2 0x70410a825a90d7 0xbb614682b505da 0x1d6a446c5f70f39)) (q (w 0x22de383802705f2 0x9c45cc3030eb5 0x1e943a448c78e0e 0x231c38f88b70f4b) (w 0x1b4416f88ae9197 0x6bc2af829d0166 0x1c7c46582870f2e 0x9c3ad8707118e))) (q (q (w 0xd2013c8b70e92 0x3dc42047818f02 0x1c1a07bc6b903b2 0x22de3ad88af8606) (w 0x25c2463c2f90e0d 0x1e720ddc1bb034e 0x10bc23a85d90bd6 0x2e143f583110ade)) (q (w 0x142c3c687ad019a 0x1b4401386ed0396 0x3e23d6c7970e6a 0x142c42788510036) (w 0x1bb41d18779032a 0x25aa07cc0df004e 0x9c3768a810ade 0x232c181802c9197)))) (q (q (q (w 0x1cd43d680f90e3e 0x1a9a07cc7970e0e 0x22dc38f87ad832a 0x1e643bc802d06ba) (w 0xa6a465c0270dda 0x213c1be84291852 0x2fbc15448d1832a 0x1144468871f05a2)) (q (w 0x9c37687070f32 0x1e4452285c691ab 0x1f6457585b711bf 0x1e6401386ed08f2) (w 0x23be17e874891c7 0x5541b4825f11c6 0x9c376870711f3 0x1d6c449871f1213))) (q (q (w 0x224e36887990ef2 0x1e92487cc130dd9 0x1c7c46a8893118e 0x3e446a88930606) (w 0x1d2207cc7970e0e 0x2a438f88c70faa 0x1b423d2c8af01f2 0x1bb438380bd11f2)) (q (w 0x186438f4893804e 0x2a43d2875b1126 0x9c376879701f2 0x9c30c86ec81f3) (w 0x22da30cc0a90f2e 0x1e5c30c871f1126 0xc0c484875a8c33 0x1e963cb87070da2))))) (q (q (q (q (w 0x1e3230cc61917e1 0x1e9430c87351342 0x1dac3cb80270dda 0xe9c4d5461981f2) (w 0x2e4c46547a5918a 0x1141d386d109de 0x1e9439a87d10e92 0x65428584bb09ae)) (q (w 0x3e43b586190e3e 0xe9e01386ed0f2e 0x167c2b7885709dd 0x15141d381fb04ba) (w 0x186438f81951376 0x9c376850b05ea 0x3e43b587970976 0x19d4065843081f3))) (q (q (w 0x29ac0fb823d0122 0x2dbc02283970a1e 0xec41d783d106fa 0x157c3bc86d1008a) (w 0x1dac1cb87af0e0e 0x9c376850f0712 0xdf427143a781f2 0xd4c35883c68a17)) (q (w 0x9a43ad802d0bd6 0x100c2d1827904f6 0x2b741be84750756 0x157c27a856f09c6) (w 0x1dac1cb87af0e0e 0x9c376850f0712 0x121a13dc3a701f2 0xf541e9868312a6)))) (q (q (q (w 0x4cc33a862d0782 0x1de41cb843115ba 0xe243b587af0f32 0x9c37681c901f2) (w 0x3e461687068267 0xeac44f8132874f 0x1ebc13d83a706fa 0x143c1c4876b072e)) (q (w 0x6ec07c80270dda 0x3e63c680f90e0e 0x221a099c88d0eb5 0x98422186450196) (w 0x118c55f41bb84be 0x442e384f108d6 0x16b4144828b1122 0x7bc14d82a30b56))) (q (q (w 0x1e5a13dc50f03e2 0x234421487af0716 0x4d422e80fd085e 0x2a45c88c270262) (w 0x1d2446088910e6a 0xa6c47982a30382 0x143c3bc81f70fa2 0x1e643c680270dda)) (q (w 0x142c45a40fd8ba6 0x6543cb855f17ea 0x1b4413d80fd0316 0xd8c130825f0376) (w 0x1de43ad860306d2 0x9c37687070b82 0x3f63c680f90f32 0x1f440ddc2f90e91)))))) (q (q (q (q (q (w 0x14dc47f427b8e0e 0xf7414387d9022e 0x1d243ea88590f8a 0x1e742d8827b118e) (w 0x9c37687790bee 0x21c213dc0f90f32 0x9243cb84f5072e 0x7d41b0818b032a)) (q (w 0xccc5ec825f0392 0x1de413d875b01fa 0x1e3401386ed0a1e 0x15cc1b0813281fb) (w 0x7241d684f10492 0x3e401386ed0a1e 0x16dc1cb832c81f3 0xbf45fa87490ed6))) (q (q (w 0x9c376850f0ef2 0x3f438f878d0f32 0x1f6438387970abe 0x238c45c41338f32) (w 0x3e407e871f0e0e 0x1c1c47781330976 0x1c2a07cc0fd0e3e 0xcc27e84db034e)) (q (w 0x3e607c87070abe 0x9c07c890f0f2d 0x1c1c0dd870710d6 0x16dc4f088de81fb) (w 0x1eb438f82fd0e92 0x1c1c3bc87d915d6 0x1e5c23c80270dda 0x3f43ad879901f2)))) (q (q (q (w 0x5342c6807c804f 0x1b6203ec3af072a 0xb4013865d12b6 0x3f65b683c481f3) (w 0x1b1407c8c5d0dad 0x9c36586d90dd2 0x317436240f9805a 0x11244f389648267)) (q (w 0x3e601380f902c6 0x19620ddc9f715f1 0x11ec4408adf16ae 0xa2400981bb13b6) (w 0x3c415187cd0b56 0x2bec0598157053a 0x6ee44e84490d42 0x3e436387630eaa))) (q (q (w 0x1272016c02d004e 0x2ad207cc40508ca 0x9ee24e84970122 0x172411f85b514f1) (w 0x58c3eb8a8d06d2 0xfd41fc84ee874f 0xf1e21687748783 0xf021e9c43f15b9)) (q (w 0x18e41cd44878a1e 0x14de18f80f48737 0x62c16b88f30e5d 0x186602e820d0422) (w 0x1a02101c2031051 0x80c10781a3036a 0x80e293805d0c32 0x1866224816313cd))))) (q (q (q (q (w 0xfdc1f981570935 0x1b2c22486cb004e 0x1d941cd80270406 0xf0427b850d0382) (w 0x121c37383f907ea 0x1df428383c08407 0xf4c3ba42038406 0x171c3c2439b8eca)) (q (w 0x16a45fa85450ab6 0xe6c10184bb0efa 0x334219420387ee 0x112c02283b08737) (w 0x10fc3ba43f38a2e 0x16f417d8742890f 0xf1a322cc1b13ae 0x121c1e3c3f707ea))) (q (q (w 0x19660d78684890f 0xb4101834f098d 0x17411846818f8e 0x1f4430c818b0d96) (w 0x80c2438765066a 0x9c3aa86810e86 0x121c3b288450f8e 0x19143c442318406)) (q (w 0x80c24387650402 0x131c1a986b28403 0x17bc29686ac8c8b 0x80c0168645098e) (w 0x121c3b287c70402 0x25d449e87d08a5b 0x1d0c189870304ba 0x1864365805d0a5a)))) (q (q (q (w 0x8c439782010eaa 0x80c2438765066a 0x124a100c7c7004e 0x155441142318ace) (w 0x80c11883cc8a5b 0xb2118c4870eca 0x1c02016c5ef0bf6 0x1b9c60987430602)) (q (w 0x14b411842018402 0x80c100877d055a 0x9a100c4870eca 0x17e40134231889a) (w 0x11362fd8026855b 0x9a237c46f004d 0x1804013444f889e 0x129625280268a5b))) (q (q (w 0x9a2b3c5f5004d 0x1054013446d88da 0x122e2458026882b 0x9a253c4a7004d) (w 0x1284013449f893e 0x106620c80268943 0x9a254c4a9004d 0x128c013441d883a)) (q (w 0x12b625680268947 0x9a229c453004d 0x5ac013417182e2 0x5a60b4802682d7) (w 0x9a0b9c173004d 0x12e4013416f82de 0x12be25780268973 0x9a259c4b3004d))))))) (q (q (q (q (q (q (w 0x12c401344b5896a 0x9e25b80268963 0x107a246c4910919 0x1244239441f8922) (w 0x5de248817688e7 0xb2248c4910c05 0x11445ef402d8bfa 0x17d6293882a896f)) (q (w 0x1a7a2fcc0770e45 0xb7c0b645fb8bee 0x180616f878082db 0xa3a07bc2df01ed) (w 0x16f4097428f8a22 0x8041828718825f 0x8c430c86ca8a23 0xc44263460388a2))) (q (q (w 0x1b2c288875511ba 0xfd421644c78f12 0x15441c3461987ee 0x11bc322c5d10852) (w 0x1dd430c843b0bde 0x1d5430184c7017a 0x10b2263c7890a22 0x180e1fb83f50886)) (q (w 0x30c397831110b5 0xfd421a853701ea 0x1d5430186cb07ee 0x3d626387750a22) (w 0x3d607a82010e31 0x3d4100c4870ec9 0x10fc1fb8adc81eb 0x169a1fac0f50eea)))) (q (q (q (w 0x2f432244358832 0x10dc22186cb08de 0x17bc07a82030e32 0x1dd41fa87650c32) (w 0x1d0c18c85e087eb 0x1c641fb83f905fe 0x14443aa80f50406 0x186207ac3f50f12)) (q (w 0x3d4101c7750876 0xfd660d878881eb 0x18621e3c437078d 0x11b425743f7887e) (w 0x17ac1fa43f9882a 0xf3441b83a10136 0x9cc20c84af004e 0x3d41e383f90402))) (q (q (w 0xf0625d83c0890f 0x121e243877d0a0e 0xe2c29288b10799 0x80424383c707f2) (w 0x121e07a8c1a878f 0x20da100c3890401 0x41c25c81410d4a 0x106405e82db02e2)) (q (w 0x10e413487008283 0x121c3c4848b0782 0xf1c100877d0832 0x131e0b881068783) (w 0x1dd41e083f70ec9 0xfde23684b88783 0x16c040813b079a 0xefa02dc231078e))))) (q (q (q (q (w 0x102402dc05b070e 0x16a288c4190462 0x8c428885a504da 0x122c1fa405b8832) (w 0x16c1d085a50d66 0x141c37387650832 0xf0428285150a26 0xf1c100877d01ea)) (q (w 0x3d605e885e80b7 0x16c24385670f11 0xe842c9405b8406 0x8061c6800d070e) (w 0x80e013848b0d49 0x209a136c48b0bd5 0xac427941b38366 0x4ac06942b18b5a))) (q (q (w 0xf0620a84b88257 0x1fb20f2c18303c9 0x16c46043c780b6 0x121e02d88f087eb) (w 0x25ea288c05b11e9 0x16c0cd453780b6 0x180e02d86108337 0x2672308c05b0cdd)) (q (w 0x16c311461980b6 0x1c602d80708c47 0x18a2312c05b0c49 0x16c316462980b6) (w 0x191602d86728c5b 0xf12315c05b0c55 0x16c40543c580b6 0x19ce02d89fc8cdf)))) (q (q (q (w 0x2872340c05b1379 0x16c192468580b6 0x1a7e02d8a54864b 0x2b2a350c05b15ad) (w 0x16c55c46cb80b6 0x1a9e02d86a68da3 0x2c7a373c05b1635 0x16c56446e980b6)) (q (w 0x1c0602d8bd88ddb 0x24fa10bc05b042d 0x16c5ee470780b6 0x1c7e02d8a8a8e33) (w 0x2d3a1e5c05b0795 0x16c47f472380b6 0x1cd602d87c28e5f 0x286a1ebc05b07ad))) (q (q (w 0x16c3e0474380b6 0x1d5602d8aa08e93 0x1f2233ac05b0ce9 0x16c5fb475b80b6) (w 0x8ee02d823a8ecb 0x313a303c05b0c0d 0x16c196476b80b6 0xf602d803c865b)) (q (w 0x10023bac05b126d 0x16c61f440180b6 0x1df602d879e8ef3 0x212a0a9c05b02a5) (w 0x16c089478180b6 0x1e1602d87ac8227 0x6ea07ec05b01f9 0x16c61741bb80b6)))))) (q (q (q (q (q (w 0x1e26305860280b7 0x29223c6c46d1365 0x97413483610916 0x98433747978ace) (w 0xd841b184570252 0x197c3084129922a 0x19fa3cec3830f33 0x11b459846678cce)) (q (w 0x1e9631c89248f3f 0x1eb605e82db020d 0xaa23cdc0750f35 0x1c2a3d7c0bd144a) (w 0x22c42a78543030a 0x1d920c2c3a116a2 0x14c41e247c188f2 0xa2c2d747c387ba))) (q (q (w 0x10d23e3c45b0996 0x2a2410444358a56 0x10fc1cb88eb0382 0xd8c046823a8f93) (w 0x1dc20f47038e06 0x9a3f6c0730faf 0x10641de480b883a 0x209e18f80e49047)) (q (w 0x1f64632831b0cdd 0x20ae23489f314da 0x21160b581730101 0x2372425c2690b45) (w 0x9d410548578f82 0x6ac16781dd06ce 0x14ac13f88368357 0x216e2958898906f)))) (q (q (q (w 0x9b6352836d04d9 0x217e40384e90919 0x1df242ec85d0101 0x10641db477d8a0e) (w 0x28ec245884a90d7 0x143454148718af6 0x179c20e86b0910f 0xae418e86ec911b)) (q (w 0xc6c1b042bb8576 0x29b4546860304be 0x224e23785d08ddb 0xa8a44cc46f0ff5) (w 0x1a3200ec01d0036 0x17e4040468d8c56 0x14ac20c83be915f 0x22de0a28368916b))) (q (q (w 0xc4c1b1815f0475 0x237245cc6d9051a 0x1d8c46d86d90626 0x240a460c73d01ea) (w 0x2b4c07548c581ea 0xa343ca80cd056e 0xb6405482f70ea2 0x1cf407a86d9118a)) (q (w 0xb6435d88c104fe 0xbfc47b48c19182 0x3d436c81630e7a 0x27a43d483050ec6) (w 0x1aea462c7a91182 0x22e446d48c78152 0x231439e80f503d6 0x1d44486852c9173))))) (q (q (q (q (w 0x231445c876305ee 0x202434d48b99182 0xb3c07a888b017e 0x212245ccafd1172) (w 0xb3c46e8311123a 0x29c400648c182aa 0x232e44588c5817e 0x23462e485b304f5)) (q (w 0x23562998531110d 0x1aca46fc5b30b8e 0x77428c88e3962e 0x114402e84cc8a33) (w 0x2a4059873d0db2 0x1dcc14d82a3050a 0x22a428a85130dea 0x1e043d144cd9192))) (q (q (w 0x1e0638781eb105a 0x21bc0c586a70f45 0x1e0439e82d70426 0x1c3c13a852b00ba) (w 0x1e8c3bc85c68f03 0x2cc14e882d0b56 0x1ea438787810db2 0x1b9a3bcc1950dea)) (q (w 0x16d414e84d3015e 0x171c2d585a90b66 0x1de43b947818a26 0x1ea426681910f02) (w 0x1f6457980fc899b 0x1a9c3bcc5490a8e 0x13363d484cd0f03 0x2bc1ec86e70235)))) (q (q (q (w 0x16d414e84d30b9a 0x171c2d585a90b66 0x13362e084cc8237 0x1822477c1971345) (w 0x2cac15a80c50386 0x51c36540c594a6 0x54c30c80ab01de 0x199435141478386)) (q (w 0x3340648603090e 0x2bb4547805a82a7 0x16e46485470536 0x11ba0e1c261149d) (w 0x174230cc45d1646 0xc7c0894665805a 0x1b2e23d888e8d47 0x23c6296817106f5))) (q (q (w 0x23d623d86cb1669 0x10b4276840707fd 0x34444d82b5048e 0x16ec2f085b9085e) (w 0xffe23d843b1102 0x1d24023800303a5 0x185c32383d90766 0x188c0388c510e3e)) (q (w 0x101c282849507fe 0x91c1ca84ed027a 0x15bc15a842d0382 0x34406785bb0b72) (w 0x10bc44085e11136 0xe3bb847b0876 0x11e17f83050e7d 0x74e02e84510219))))))))) (q (q (q (q (q (q (q (q (w 0x1c4a1ffc2fb0e29 0x11c1ff4407808e 0xc18f8329080e 0x101e17d8b6287ff) (w 0x1424b8c150e95 0x9fc2fe837b028a 0x1b84362873f05be 0xffc23d843b080e)) (q (w 0xc194831f0622 0x16a42758a4c87ff 0x10ba203c47b085a 0x101c2eb82af855e) (w 0x10ec1ff81cb0a1e 0x10ec4b4800308f6 0x1b2c5fe43ff88f6 0x2dca203c47b0876))) (q (q (w 0x1daa275c0030876 0x119c38f862b064e 0x11ec1d48495097e 0x7d4628847b085a) (w 0x101c33984eb03ee 0xabc1ff832f0662 0x101e21d847b0006 0x12fe197847b18a1)) (q (w 0x12542d784670e3d 0x7e430483a902fe 0x33c159826513e2 0x193c25f842f085a) (w 0xcc418f86730c46 0x5fe23d82af065e 0xc0bf8b7111e9 0x101c21d847b07fe)))) (q (q (q (w 0x1d74183870882ff 0x141450284dd0a2a 0xacc0f9818b0a2a 0x11ec3658adf085e) (w 0x5fc21d8003063e 0x10ec0bf851718a2 0xffc001832f08f6 0x1fbc461867882ff)) (q (w 0x7ce16f85fd04fe 0x99636382fb0d89 0x11c0c588f30e25 0x99417d836703e6) (w 0xc7c19483ff0eee 0xca442980030622 0x1b82023c003063e 0x5fc02386e305f6))) (q (q (w 0x11e0018329063e 0x1ae20bfc3ed0799 0x25a436b41f384d6 0x256c21d804708f6) (w 0x1d3c17c870c84cb 0xc194831f0ec2 0x2492001c95b008e 0x1f52023c4530832)) (q (w 0xca40bec7d102fa 0xca6229895684d7 0xe12198c5251831 0x12e21ffc5c707b6) (w 0x1cd2203c2310832 0x1de408d442d847a 0x5e452b800c8237 0x1174234860b089e))))) (q (q (q (q (w 0xf2a25fc5cd0a6e 0x5bc04044eb8e02 0x6640c8811a89db 0x18e42be411b8d4e) (w 0x24422bec05d12ba 0x14640ea85b9872e 0x5a4040451985ae 0xf541d545bb82de)) (q (w 0x6d440243db87b6 0x16c3e386d08baf 0x144c23285c70a8e 0x15bc27d405b8b92) (w 0x3dc02b876e88cb 0x180227dc2d70412 0x2ec4b7427d84fa 0x1e4c53d87708c03))) (q (q (w 0x175c00646178186 0x84c02b86a88c8f 0xdc41bc82d70a4e 0x1a5c5fc869a8c9f) (w 0xdc46054673914a 0x1b2e05d86728cf3 0x1e8a38fc95b0f29 0x1c7c37f88eb17f2)) (q (w 0x24a433980670c2e 0x2043a685fd0b32 0x7040ec81d511e2 0x36407d82090426) (w 0x1c21b864f0cf2 0xb5c1b8837904fa 0x1edc104400788a2 0x41a07dc2d706e6)))) (q (q (q (w 0x1ae416b816d07f6 0x166605d88a486e7 0xdcc0ea80bb0019 0x1e07d81d9000e) (w 0x211a07dc43f14f5 0x7cc07b4373800e 0xdcc339827c81ef 0xafc461808083e7)) (q (w 0x14c081861781b2 0x7640ea86cb03e6 0x3dc1b9827d05ae 0xdb416441f3800e) (w 0xb5c27d83738d6a 0x1c30b44fb800e 0x13ea30bc4fb03b2 0x17441a41f383e6))) (q (q (w 0x185c07b82d703e6 0x15c0ff876e83e7 0x13ec07b800705ae 0x7fe2d484f0800f) (w 0x113a27dc5270e41 0xb5c003810b03e6 0x40a003c0f70c2e 0x3de16b88410d72)) (q (w 0x1c0f9c1ad0dfd 0x193e4d8844e8c2f 0x193c0b680a90541 0x1a5c46983110682) (w 0x2ca43a082870c2e 0x1c0fe818b05ae 0x1c5c3af87730ed2 0x185e00381a10543)))))) (q (q (q (q (q (w 0x185c34b81b10541 0x113c08641b1800e 0x2fe438242a182e2 0x185e13e8007035a) (w 0x185c3ca8a7b04f9 0xa8422280c30ebe 0x1c16b802901ee 0x2fe413e46178362)) (q (w 0x14b440583408ce7 0x19e6247817111e2 0x19cc0b8844f14ea 0x174c003820505ae) (w 0x22940cf8704840b 0x185c0d88007040a 0x7f416b8b288363 0x1f443a841fd800e))) (q (q (w 0x6843af872703fa 0x1a6a0d0c0070316 0x185c0d881a10ebe 0x1ad443941a18a56) (w 0x114402a8a75001a 0x18e441f86b905ae 0xd0c16441b184fa 0x60c1b9887283fb)) (q (w 0x1bfa102c00705ae 0x3dc061870501f6 0x6c40068029035a 0x684102800704fa) (w 0x3de20e84b8800f 0x1edc00341a18682 0x7544718aac800f 0x14c34b41b185ae)))) (q (q (q (w 0x22dc08142058362 0x97435980d90176 0x6c41028697158a 0x143428387530eda) (w 0x81600382d70a0a 0x2c0a13ec2750dfd 0x67c10542c980a6 0x1bfc164869703aa)) (q (w 0x1bfa13ec2d704fa 0x7cc34b4373833e 0x2f416b82a883e7 0xdcc0f94617903a) (w 0x219c276810c83e7 0x1da421b843b0176 0x17b21b9c05305ae 0x15bc06182bf1386))) (q (q (w 0xb42f342bf8ed2 0x31641b187710622 0x21fc0818741028a 0x13c42b780bb057e) (w 0x8141b981c10976 0x1bfc13a820903b2 0x1c3a982d700a6 0xa1c18c817c857f)) (q (w 0x1bfc180874106e7 0x19cc08d87708ce7 0x204c10282bf0ee6 0x185c38b81eb04fa) (w 0x9f60f980070ea6 0x2f8c3a083730ee5 0x1d4c37f8275131a 0xa045cd42bf800e))))) (q (q (q (q (w 0xafc34b467397c6 0x185c38b81f304fa 0x3fe13380fe83e7 0x30e447584c30c09) (w 0x21f41a6808084cf 0xafe123861484fb 0x82408681d909d9 0x1acc33988a500a6)) (q (w 0x1e4a276c44f05ae 0x1a5e4858617805a 0x129c086802512fd 0x97434b816f094a) (w 0x5742b3402586d2 0x15bc2f68b13004a 0x2294278834f05ae 0xd3c61388d30382))) (q (q (w 0x16b41438b9b0e8e 0x9645982d70b56 0x11742f3858910c9 0xfd409a84970d2e) (w 0x97411f87930426 0x11140ae89f31216 0x36404184ed11c2 0xbac43f834f1736)) (q (w 0x22cc2e982d70556 0x15a42eb88a4894b 0x1c143c787931896 0x1d4276877d1216) (w 0x1d1c45982d70106 0x2a414d818b094a 0x12960f98b9b053a 0xb5c227886709d9)))) (q (q (q (w 0x1f8c30b44a79166 0x15bc2f685e708ea 0x16a410481c109e2 0x27cc252825d0622) (w 0x129c470844502ba 0xa74054829b0316 0x22cc0f9820505ae 0x2522012c205004a)) (q (w 0x1d1a0f9c8a50b32 0x15c05487d504fa 0xd8c0a2810b020e 0xb5c0f988490622) (w 0x1d1c4c6870483e7 0x2c9c040427d86e6 0x1664029810d0bf2 0x7cc06c827d114a))) (q (q (w 0x1e541b9874705ae 0x1d1a0f9c0070eb2 0x256c1b98793181e 0x1d643ca81f3089e) (w 0x27bc15441f3800e 0xb5c0f9871d017a 0x1c012875883e7 0x1f4438e427d83e6)) (q (w 0x312c58288a4894b 0x2e6c03a80570e0a 0x13a03ac1f305ae 0x67c339404f80ce) (w 0x229405c804e80cf 0x19c13e871d1736 0xd9c295870503e6 0x222c38e404f80ea))))))) (q (q (q (q (q (q (w 0x9d401a88a1004a 0x7cc003875905ae 0x7cc459804f0056 0x13c385800d0e0a) (w 0x62c4f784a4804b 0x22cc61387471406 0x7cc16b802503aa 0x15c0b7810a804b)) (q (w 0x9451887268057 0xd344578102806b 0x20c401a80530176 0x2e840ea81d905ae) (w 0x16b42d482ee806b 0x130c61c404f9872 0x3ec027810f0256 0x2ec08484510e2e))) (q (q (w 0x37c1558831001e 0x7740e08311004a 0x1ac402b887f0e26 0xb5c5d081d5006a) (w 0xe4c0da802e801f 0x3e0078c0a805f 0x30c38b8a7b0cad 0x9421d800f01b2)) (q (w 0x7543bf40358a56 0x114402a83bd1062 0x842027c05705ae 0x1c5c47581c10502) (w 0x9416b8639009e 0x36432b80570e42 0xd65cd8035001e 0x11ec21d892d001d)))) (q (q (q (w 0xd601280350e4e 0xe7c38b80fb0b0d 0x3c06180350afa 0x114c411400f804a) (w 0x6c4418403580ba 0x1b2027c4c509f6 0x11b40b783cd0aae 0x295c086802f1006)) (q (w 0x14c0da844f0176 0xbe00782d7009e 0x764104809b0d51 0x219c086816f0102) (w 0x13e16b800f089e 0x13e02781ad0ded 0x20c4033cc4b0ded 0x113c16b8867009e))) (q (q (w 0x67c519404f801e 0x14c37b883103b2 0x5a4083406d809e 0x15c036808101b2) (w 0x3c22782d7009e 0x1b63248644809f 0x15cc2b8837f03a2 0x12044d484ef075e)) (q (w 0x14241cb843f15ba 0x2e6c2bc87270976 0x17402b80f30e2e 0xb5c15581eb0072) (w 0x5e40178721004a 0xbe02780bb1062 0xb5c01587fd0215 0x3e017800f089e))))) (q (q (q (q (w 0x20c400780d900cd 0xbc16b804f0176 0xae1be8bae801f 0x4e45ae8451020d) (w 0xb4406c80bd058a 0x13e16889d4805f 0x19e0db81a50019 0x1d6427837d10d5)) (q (w 0x143c3d185830ee5 0x19ba05cc5150a2e 0x27843c880fb8a92 0x11e446487d915d6) (w 0x6e417e87a30ea2 0x10a2081c18b0e1e 0x42e227846f0e16 0x40c095cbeb0f51))) (q (q (w 0x1bd405e82a90172 0xe7c0a640b985a2 0x19ac03d82730207 0x178c17a85a48273) (w 0x4340138059012e 0x5742278567083a 0xc4405e8363028a 0x25e0de8a2280b3)) (q (w 0x273202cc0590271 0x25c02c41ad8612 0xaa416186b106aa 0x166168802f017a) (w 0x299c0f2848d100d 0x60c38685ef0216 0xbc05e82a9035a 0xf32017c05905a2)))) (q (q (q (w 0x9d445040599262 0xe34553804c8217 0x14ac01a404d88a2 0xb0409b837a806b) (w 0x4dc16241b185a6 0x14b4422837a826f 0x1aac2f1880a837b 0x14b42c08845037a)) (q (w 0x7ce22784c683cb 0xc3401385cf0961 0x220423a841904fb 0xd741b181450bbe) (w 0x143c2c187088503 0x170418642ef8a2a 0xbe1ae81eb005e 0x9f2140c4510501))) (q (q (w 0x8423a8063083a 0x51408685df1102 0xc64140864f06c6 0x1c14017870f0b7a) (w 0x7ac17580bd0552 0x11ba017c2d106ba 0xee42f28143091a 0x32c566427d8a3e)) (q (w 0x2fcc2188add0c56 0x2f5a065c441072e 0xa3437d42818aaa 0x12962a78b3e869b) (w 0x16bc21880a70dcd 0x159c40d40a7838a 0xbfc01786fa894f 0x28dc09444c78db6)))))) (q (q (q (q (q (w 0x6fa094c9230f82 0x7040c181f70092 0x186c094870f184e 0x310c46485490c22) (w 0x1f64575818b0e12 0xbc37d80970db6 0x1b6c17784c70e1a 0x2f422882a90f72)) (q (w 0xe8c37b80df05a2 0x8c43d28582805f 0x18e403a40498832 0x49c34e803903e2) (w 0x215c38783f50ace 0x98446e80490e12 0xaac221880104be 0xbac53f82310db6))) (q (q (w 0x1afc37b830d0e0a 0x1d638686fd005e 0x230404bc4430e09 0x309405480bf001a) (w 0xbc35f86f700ea 0x231435d40758dfa 0x2d6438741bf859e 0x2cfc4e284970622)) (q (w 0x11bc23885cf13e6 0x1c3a177c15508ba 0x1f3c1778865138a 0x1782177c2ff0df6) (w 0x7241908b010baa 0x55452f41c98ae6 0x27145e586fa89db 0x1e2227dc6bf0dfa)))) (q (q (q (w 0x1a7c07589e30156 0x2264470825f04c2 0x55417f86fb0bde 0x13ec38786db0d7e) (w 0x1bdc37e802f037e 0x1b6c35f84ed00ea 0x1bdc37e802f037e 0x1afc04b81790e0a)) (q (w 0x27fa0dfc6fd005e 0x2ee438783630af6 0x11c42e786fb079a 0xe3421482ff08de) (w 0x13b60aa800d0d6e 0x2ee438784210f4d 0x13b41188bcb0df6 0xbc03a86bf037e))) (q (q (w 0x2cfa017c6fd0dee 0x202435b407588e2 0xb3c57a82a9017a 0x1afc17786fc837f) (w 0x1c1421f81bf098e 0xbc37f86f70dfa 0x4a40df86da85df 0x144c2d885c9013a)) (q (w 0x2f462182a90316 0x27637b84c505a2 0xaa404e8a210e11 0x27637b82d1017a) (w 0x1f842b3870710c1 0x1ec40d85490c8a 0x97c62188c90fb2 0x145c38488eb03ea))))) (q (q (q (q (w 0x309c5608a210382 0x274387830d069e 0xaa4382818b087e 0x1bfc37b82d1017a) (w 0x1bf4177870d005e 0x1a740988a7a813b 0x18ac32a8567066e 0xbac38782ab0a92)) (q (w 0xcdc02281268253 0x18ac2c886550db6 0x4a42e6846b0196 0x1314621844b0556) (w 0x1c1417583110fb2 0x237411f830d0dfe 0x29fc0aa802f06d2 0x1c3404e86bf0dee))) (q (q (w 0xfd2065c6fd05de 0x8fc0228261024e 0xcde46986b68253 0x2372210c2cf1112) (w 0x108436d83690252 0x1c2418682eb069e 0xaac38781550196 0x112c37e82ef0dee)) (q (w 0xbc37f809d0d7e 0x1c8c21583f28197 0x1f0c05586750ed6 0xda446b80ef08d6) (w 0x1f6449188a31456 0x114225815514fe 0x1f0446e83210646 0x1bf406588dd0556)))) (q (q (q (w 0x27435f82ef0e1a 0x3c2094c02f0dfe 0xda439a8041118e 0x2374191832102aa) (w 0x4a422586db059e 0x1bfc04e86bf0196 0xbe37e86f7005e 0x27601782970615)) (q (w 0xc4402b871b0411 0x1bf40ee873900f2 0x32e36d82d7013a 0xe5c4438b19057d) (w 0x64406584bb11d6 0xa7414d80190316 0x1b6c012843f0556 0xafc44340cb805e))) (q (q (w 0x15c290412991d6 0x4a40ee8079162e 0x16b4144828b0702 0xb5c04e82ab0196) (w 0xbc36d80250a26 0x20bc29580548197 0x88a02ac63903aa 0x4a610783bb0316)) (q (w 0xa24145801d1799 0x83e14d8aed1556 0x114402a852b0251 0xb5c01785070c72) (w 0x1b6c06586ff00ba 0xcd43ed807880ab 0x32c37f805503ba 0x15636d82d7013a)))))))) (q (q (q (q (q (q (w 0x77403c850313f1 0x20ba065c2d70696 0x15c4fc886d036a 0x1b6c04e82d700f2) (w 0x1c2429380550e12 0x1c2204ec6db00aa 0x4a636d80550a4e 0x15438488bd105d)) (q (w 0x4a436d809d03aa 0x27629388bc80ab 0x4a60168b77167d 0x27636d809d0019) (w 0x149c04e81a309c1 0x91c0e8409d8db6 0x1afa0d1c4ef09e6 0xd8204bc055012e))) (q (q (w 0x10e2111c2490482 0x8fc46e42ef8ace 0x22434f430b9002 0xda4144819913b6) (w 0xa8c07580f113ee 0x55457988dd053a 0x1c2404b830b0166 0xaac37e86bf013a)) (q (w 0x1d202ac02f00aa 0x153438788650a5e 0x1a1c3c287190e1a 0x741bf85451302) (w 0x6542088aab0536 0xbc02a86fd0a2a 0x15428a8195041e 0xa5c187401d805e)))) (q (q (q (w 0x2cfa03ac5c1005e 0x14941c588b1181a 0x2761cb83da812f 0x2fd437f84451159) (w 0x22ec449845d02ba 0x1d4386824f005a 0x1c2402a86fd005e 0xc459f401d803a)) (q (w 0x21342bd802f8f9e 0x1bfa018c01d0bee 0x11b42038705110e 0x1562fb881b108a) (w 0x1afc3c280070db5 0x21342b780550cba 0x1c342fb834515d2 0xc600e84bb0062))) (q (q (w 0x147202ac5f70739 0x1c12018c01d0062 0x15745fa86ff07a6 0x17dc2f484751036) (w 0xc4384801d068a 0xc600e8055167e 0x17dc2fd88450969 0x2bc25f86be80ab)) (q (w 0x16ac14e80b70166 0xa042e840758b8e 0x1b32140c46f0bfa 0x228c387430b83ba) (w 0x2fd4384430d8062 0xc3e28b85150dfe 0xcd65fa839f0b85 0x23541ed8a5b0789))))) (q (q (q (q (w 0x1c141a5c43f072e 0x13142a2830f0dfe 0x151436d833517ea 0xc3c3c28708861f) (w 0xc34018870f0db6 0x5844ec8a1e861f 0x125424d83dd08be 0x14c42b985a10806)) (q (w 0x16c4526847b0ade 0x10d20b0c4430a8a 0x58438243358a5a 0x1afc2a2852b066a) (w 0x20cc1698541000e 0x6c20b0c01d06ba 0x2fe44d4852d0382 0x143438283970696))) (q (q (w 0xb4c2a081610dfe 0xc3418780071066 0xc4387801d06ba 0x1afc57d86fa82c3) (w 0xc3600e800705f6 0x17c2187c44b0f69 0x4bc45d860308ba 0x2bcc14d893b1692)) (q (w 0x5c435c84450472 0x514143830f0d7e 0x7417d837b0df6 0x2062097c6db005a) (w 0x1c140c5893b17f2 0x1e6c0e0844f03ea 0x145c00e816703fa 0xa020b3c6ff0db6)))) (q (q (q (w 0x1afc535893b0376 0x4bc12e86a502ce 0xc3436d801d06ba 0xa7c449412f8dfe) (w 0xb5435f80b311b2 0x1bfc18686db025e 0x83a097c02d003a 0xe8c384893b0a2a)) (q (w 0x1c3c0b0870d025e 0x2cfa0b3c6db0062 0x14941c584711162 0x5c420341fd9176) (w 0x4bc0fe81668473 0x1c3401680310e1e 0x4dc1bd412f82c2 0x1c41982d3026f))) (q (q (w 0x584386802d025e 0x5f2097c01d06ba 0xc443878161850e 0x59e00e83390df6) (w 0x4ba0bec41d0969 0x5f2018c03102ce 0x1c342e4890d08ba 0x11d4182836f06e2)) (q (w 0xd0418885bd0bbe 0xd1438783390df6 0x4be01886f7003a 0x6f403f80db1081) (w 0x24340978007059a 0xc1438682f70df6 0x20cc00e80310dee 0x2d8206dc01d06ba)))))) (q (q (q (q (q (w 0x1c2428a81f50382 0x36c36d818b1442 0xc437b801d04ba 0x101c37f4167825e) (w 0x30c49188cf08ba 0x2a450782c10e1e 0x1b6c485837706f2 0x21d405e86bf01b6)) (q (w 0xbdc37d85b7025e 0x59c182870d059a 0x5f600e80310dee 0x10642038427076d) (w 0x7045e086ff0462 0x158431c890b02fa 0x1afc417805f0b6e 0x2fc1bc83770df6))) (q (q (w 0x21d417b870d017a 0x9741418167060a 0x7401886f7059a 0x4da02fc0db0db6) (w 0x1bdc00e82cd0a5a 0x37c02f812f0062 0xbdc48686fa80bf 0xc437b805f01b7)) (q (w 0x1bdc182870d003a 0x20ba02fc01d0062 0x60c48582a10042 0x17c35f80bd10ea) (w 0xbdc37d85b7059a 0xc437b83050e1a 0x1bdc0978b61003a 0x27b200ec01d0062)))) (q (q (q (w 0x189c31240218a2e 0x17e28787fe8063 0x7da097c2911705 0x1842008c0110032) (w 0x1afa09bc5b30b6a 0x1be4227870514fa 0x29f43824167803a 0xa0621f870482fb)) (q (w 0x1be2148c02d1175 0xf1214fc01d0c96 0x1f6446f82a187b6 0xa04286839700ea) (w 0x2cfa03ac4c50e0a 0x113c214838f0c1e 0xcc255870f12b6 0xe8c1cf829f00ea))) (q (q (w 0x79c37d40758e1a 0x153c01986db1712 0xe3c59f84e10a02 0x295c214882f1442) (w 0x7437c8003089e 0x153c0f3429f817a 0x20bc510838f167e 0x7452b84290a02)) (q (w 0xf436d41e7817a 0x7437c82dd059b 0xaa40d982cc861b 0x1be40f3844f061a) (w 0x12ac05e84c5003a 0xa04382829f0e1e 0xcb20d9c3a3073e 0xe5c28684c5122e))))) (q (q (q (w 0xb3623a83d283cf 0x10a41c78b3f1476 0x16dc0f3844f0ace 0x1c3c25581b30df6) (w 0x1d437b80bd053e 0xe8c1cf87050502 0x3dc04040758e1a 0x13a409c8a670b76)) (q (w 0x159c28086db1342 0x1c1400e86f9089e 0xf3c546882a81ef 0x165437e8543167e) (w 0x1b6c0c3885f0bee 0x1be420784130272 0xe7c384807b003a 0xc3435d86da8273))) (q (q (w 0x1be407b81391342 0x1c1414083a3003a 0x2f403a87090e1a 0x1f425c40f78dee) (w 0x18c0c1840302de 0xe4011870b0766 0x10a41be8b3b0552 0x113c1d180bd0a02)) (q (w 0xb6c43b86fc8047 0x140436d89a10046 0x3dc3878003089e 0xa0400e86f90dee) (w 0x1c24289870d0e0a 0x2380ea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(2,102261359853621),(3,106115154387097),(5,9445795941159391469737),(6,1327236),(7,6752319071829623316532),(8,468396903785209861),(14,1499308),(16,328785315336847385),(17,9298149899635903766580),(18,100616656592982),(19,9445732883617782431840),(21,7711626289117695385670),(22,17249050677),(23,140754468815020),(24,200663959322640),(25,15638241382),(26,905332388095271008),(27,468396903785332753),(30,31133418919791601765507113),(31,396339308874874897),(35,1031434828875243616),(36,125907571744864),(37,68725651185700),(38,60755828175034758819020933),(39,7969817698090406297748),(42,9408839397669386854496),(44,9445881498007170842797),(45,4612235513113774465077),(47,495452590436704297),(48,900803498022609028),(49,900812294115631236),(51,12148121765),(54,162185079373900),(56,222654191878160),(57,1144045712696524903),(58,9298190458422104891465),(60,6899911046515465175184),(61,17114718310),(64,11678236816),(67,31435318297265438485389329),(75,15369576620),(77,12819243169),(78,32947065971185122567364681),(79,9445804952208547651729),(83,11145132064356775537102026716849021002300954845223),(90,250090184728802307448267677721),(92,76773541869103832089215041),(98,14499420095351925972996),(101,8449451059505949515878),(105,16321753078515690612342788),(106,84023517550922875531362322),(109,869294245428568161),(110,12215107735),(114,3283813213184631152665),(122,12148088985),(124,4612122915974922444832),(125,309517956961094224039691665424),(126,32947139699608022897958930),(127,55617339998828973620756616),(129,130855306838118),(133,7416419875081774465177),(137,35738289102901),(138,68723839295543),(141,68726456885301),(142,9445795944457456451686),(145,549474892626935839),(147,396351403905458184),(148,1139539363954524213),(149,139650124464252),(151,30239120072723),(153,139098421936152),(155,217711691915340),(158,1071984267951915110),(160,5192871330118640387263108660535392),(163,1784988232429828123374007145791492),(166,130855172620390),(167,3579064697305511960584),(169,17282053211673072554189224399710846980),(173,108862792130662),(176,69823149596725),(179,977375684052385865),(180,88521357598816),(181,106113677910112),(182,7969862727489610219665),(184,106113677860960),(185,106113677795424),(187,864779649745551457),(190,774675765655953433),(191,15906717917),(194,129208187396198),(195,100067035119783),(205,2535571103424877829778603610619908),(208,633891799004056244939211931744),(209,727940178971584252433408524322),(212,3431490728222557118472),(213,824258249222332518),(214,99517413499004),(216,633883637795498110115835592856),(221,572010483285401625),(222,7121298997547969658976),(223,12282405033),(225,31435871632023757810442248),(227,1058471819668267181),(228,4685941425712683933737),(233,7416419872882147139732),(235,842268249416818790),(237,96218610196582),(238,100616656707686),(240,100616522457190),(241,819750800968704165),(242,77077839516983477786771552),(244,819750800901554279),(246,292768064330965033),(249,7121271958906030162016),(254,1153060608197337260),(255,554003234286264358),(256,1044945627690377318),(257,633902377105045428038010142816),(258,7379521881134630510695),(263,468429891416006692),(267,2474704055180660948274191175729168),(272,129205167038566),(273,7449616431),(274,77078356111405726387478630),(275,9445777926760882086064),(276,128655344099495),(280,14564270176),(284,9445723868171183792224),(285,37781330218942359797039120),(289,6789226070776595619865),(293,819752450236145829),(294,77380661357792577218674857),(295,15906676860),(297,100067035111527),(305,91882088771732427979923472),(306,684616968858951735),(307,255041944922769754453662908420),(308,11879686302),(309,571989591960494130),(310,9445881514499107070048),(313,15638012006),(317,2150175606163239298660135277543456),(318,9445881522748263211110),(320,11543453769),(327,3800358072196287201305),(328,139103590645813),(336,269902968935805864379392008262),(342,141304358510688),(343,3468384250457588424755),(344,3837386676579804274711),(349,160948829534404260146438127625),(351,33549683922831348083081220),(356,70124486732196270763614341),(358,122602459422793),(371,55012803293035415825744020),(374,589316889170314816692704206903),(375,9408776336827094974560),(377,76775239019107007375679651),(378,1049464070926041191),(389,869299193969451110),(402,1783460091014864912),(403,67077659254834),(404,60755311598650549368684640),(406,37783433336942139647148102),(408,8449581673792694190232),(409,26642653225),(410,8707768532430694457440),(411,7010591510958527815829),(413,106115691405456),(416,106115691372688),(422,102266124558387),(434,11073413173),(435,15637749862),(437,3984965150914137309189),(441,69823350923317),(451,15705120965),(452,1876169),(456,990910679035879557),(460,179226167279687),(461,3468384250458058186777),(463,1638599),(464,16040943718),(466,3579082731498989232197),(467,4612122918173140131865),(470,468430992672432175),(476,140203773485158),(480,9445723876418326364256),(481,468429891416006697),(482,490950640211279948),(483,21762362033678585266511876),(485,2398315445654011510814),(486,1917132),(489,56631157776457),(491,454892702509809680),(493,4021858630813608386630),(495,490942942085906458),(497,1153052361323290800),(498,1153052362061488304),(499,1153060608398893261),(500,905323042515001497),(501,13221625997),(504,53330676506679),(505,360328107062009881),(506,38083487868852574695440400),(507,9445705857621770371168),(508,1153043564894724192),(509,824254399589310608),(510,3247018783885699997704),(511,11954053176794131505156),(512,572005535550185497),(515,1153042464376094816),(516,16040452198),(517,117269383594356077916061712),(518,1513262256791060496),(519,140201021481062),(522,14027432032),(523,1153052360249286801),(524,14027399264),(525,837769594772398143),(526,14026940512),(527,941364485729419361),(529,140754468831429),(530,125905692557461),(534,220698374591201296),(538,9445795925764081000544),(540,9445881498006969516134),(542,109962437927015),(547,3578997148809330630676),(550,17249050720),(551,14563876960),(553,119310501748832),(554,1071967224515027046),(557,1787984580960362514),(560,572010485097627680),(562,92919873527910),(566,14832738400),(567,16980353120),(569,138553297829985),(571,9408902454660233035878),(572,8389484645),(575,125906229436456),(578,12913153249393756520478),(579,16624427273292065200537604),(580,12913288357382577635358),(581,140202699120736),(582,14966571105),(583,17047478430),(584,1157564759123951713),(585,1062975419899781222),(591,122610379268192),(592,122610378874976),(593,122610110832736),(594,130307497492652),(595,140200484061280),(596,122609573568608),(597,140203102093414),(598,141302076940384),(599,9445732885817342951520),(600,8191345279406278180960),(601,9445732885817342558304),(602,9445732885816805687392),(603,120959769190533),(604,9445723876418527690848),(606,125356808290357),(607,8449297905228686966788),(612,869299193969369241),(614,1143983582974091317),(618,55530169475113),(623,139103590490276),(624,15571132580),(626,1044961021390069924),(627,574464024742419781414476505113),(628,140754602418278),(629,14610114069493889441822),(636,139103590449254),(638,129757741351014),(639,125906229502054),(640,118759403888793),(645,129757741350981),(648,3800475185030400983044),(652,567031852584685202960177356873),(653,1044943977483362406),(656,6789226070776260657254),(657,125905692598374),(660,9445804952204587901030),(662,17248559200),(667,26576134252),(671,9445800448059164459184),(672,855785096552456294),(691,17249067104),(693,1153060608197492941),(698,1648378493627318318),(699,1648386740300103726),(700,828762947690086502),(702,1031434827868741785),(703,108863933456486),(709,8818575088861592231974),(713,1071984266005733478),(732,55617339958258088631001161),(733,95668317397088),(735,481919248948936746),(762,125907236135081),(765,140202632290479),(767,1157564200911634496),(768,1134996176808091772),(769,217706389553168),(770,3689528979070252105732),(771,3911115112128210075664),(772,216056316706820),(773,218255339962372),(774,1842001386934575125),(775,129208187142246),(776,217710416576588),(777,224852409729028),(778,16322195845417702990692356),(780,9335047845198093099025),(782,6752301057431114416230),(783,139103590260905),(784,3350797),(785,213858098855952),(786,215507366297616),(788,220455168622608),(789,216061149134924),(790,224853215133712),(792,3252503),(794,3350807),(795,102260554547225),(796,1630311),(797,2875675),(798,3689583022265780551684),(799,3219749),(802,224307486343244),(803,129757741392034),(806,534850550051423522048869318800),(809,1819489437118480400),(812,1062975417752035430),(813,3837386664484639416328),(814,68725986730009),(815,3252549),(818,139104060407861),(819,2875719),(822,4095654622005155168302),(823,3911115109377417396240),(824,140201021456486),(826,3542139695506580029456),(828,5152266887761955594441840479379552),(832,1783495275789672464),(834,18740379571077383293370372),(836,69826370822199),(838,4649079464413601824814),(840,572025878998425662),(841,4649079464410648657936),(844,92369849450536),(845,139648849444990),(848,2398360486598624477200),(849,69823350890549),(850,12953460894),(851,68726255165476),(853,140200686117008),(854,140200551866512),(855,125355198283876),(857,11879653534),(858,106114751733918),(859,12148031637),(860,106114550341785),(872,1783494180103602273),(874,8634107671771513987225),(883,32040260867454665727688722),(884,1783494180103561313),(886,1783478783115190313),(888,70124486718683272657010846),(896,217707664752673),(897,37781330218942360132665384),(901,13221798050),(908,69823350874153),(919,32947139699608022897991717),(920,572004985391734809),(922,220701673193193488),(924,855784545856987238),(929,1783461189653897241),(930,396364600662482969),(938,38387305887873854989656080),(939,69823350923296),(941,3911115109376611991556),(946,38388006936219993885892649),(947,824258248618221716),(954,3579064702804546494484),(957,633897239908037660842060873760),(958,3800484178484619812880),(959,8560230603689764896913),(960,68726792429621),(961,574470677118281420653844545669),(962,68726255165481),(963,9445881513399528267878),(965,4362584095),(966,1053963821054165046),(968,4362559519),(971,9408911431621575180353),(972,178677753790540),(973,534850550051491080441796223129),(974,3911115109379162546180),(975,1144042963044647008),(981,139654956302394),(982,7969862734087149789334),(983,125906430894233),(984,13422567513),(985,12147720250),(989,1787984580960264210),(990,4058752127206357917737),(991,9445804952206936907945),(993,499959488733487194),(994,8389492795),(996,30575814025616610845231603439123431497),(997,864796144299327633),(998,3691421716),(999,2072813),(1000,3959857188),(1001,77379960349964539169898641),(1002,3959857172),(1003,941364485729673313),(1004,1024091),(1006,129758144053350),(1007,463904850171019305),(1009,563003286044213280),(1010,109963310071866),(1011,14832083052),(1012,32439284318230),(1013,4058752127205888016406),(1014,628945781908712744723743039585),(1016,129757741654118),(1017,101167217803417),(1018,1071965574308085862),(1019,13423018073),(1020,10805059646),(1021,17181941980),(1024,4362469401),(1025,129757741818020),(1027,140754602934374),(1030,69825297080375),(1031,9445804950007913652393),(1032,833265447134036008),(1034,990910678432129177),(1035,8412440461270913384512),(1037,140754602672230),(1039,105563988983872),(1040,69827377872958),(1042,140203101831270),(1043,4685873850826881409049),(1044,127558718398628),(1046,125907571679401),(1048,98966919217204),(1049,11879653440),(1051,9445728375619639058601),(1052,1031434826929086567),(1053,15369576612),(1054,1648386740300103743),(1057,828762948092846230),(1058,106114550341728),(1061,9445804952206936744094),(1063,56631627382820),(1064,30240126828564),(1066,8412580045369423429668),(1067,4686036000205347037209),(1068,8389361723),(1069,9445881498006969508009),(1070,574459795310156353695894454425),(1073,105015105847459),(1074,140204713017564),(1075,7969822189595405746312),(1076,572024229194113079),(1079,1031425481348817032),(1080,77380661357792577688281184),(1081,8560118009301034098824),(1083,572025878998425655),(1084,98962556788788),(1085,1031445275444060308),(1088,572024229395619902),(1089,9371810715761507786807),(1090,93469495549991),(1091,495452590436966473),(1093,824258248953856148),(1094,9445881514500180861024),(1095,436900846807425041),(1096,8389361715),(1097,140754468831328),(1098,92365487022120),(1099,69822948237334),(1100,17181941856),(1102,3556974611),(1103,3837319124235667931153),(1105,8523849836),(1106,10872717398),(1107,4685936913316762279977),(1108,59380540940324),(1109,69825297129531),(1112,129208187396292),(1114,7969898771131109802080),(1116,139650124816510),(1117,140754468774108),(1119,9371783728250885775415),(1125,824258248953856152),(1126,554002134774620196),(1127,328785314464317460),(1128,2535541388632621036715133051977760),(1130,490951190168395849),(1131,3246955742287815188500),(1132,436889299586457625),(1133,139650124464186),(1134,4362584089),(1135,563008784206323785),(1136,6510092336),(1137,828762948629766310),(1138,16980418761),(1139,60480052568134),(1140,436899747296051225),(1141,463926292795432998),(1142,391847256133091353),(1143,3837377653436489867269),(1144,7121298997547969486944),(1145,3691421732),(1149,855785096552505513),(1150,31435650374687562276347921),(1152,139646433173529),(1154,391848905669009433),(1155,30240126844950),(1157,8389607521),(1158,8389402683),(1161,145687572529156),(1162,69827377741886),(1163,436899197540294726),(1164,68725651185684),(1168,9445602264933326987424),(1169,8523849820),(1170,1031443075883933894),(1173,15705350341),(1175,55529028624425),(1178,391847256132993049),(1180,463904850171043881),(1181,1026915284315185189),(1184,3247018808627597598759),(1187,35738288988177),(1191,1153052360450637933),(1192,38387305910397901178519568),(1193,69827377856604),(1194,140754603040958),(1197,8523849825),(1199,486445941139071012),(1200,56218297500276246609862664),(1201,391843407506751513),(1204,423386749323370521),(1205,495452590638030889),(1207,138549337817212),(1209,7099155351487940967603626408411166),(1210,34088551882790),(1211,35737819144217),(1212,55617303037778584380014728),(1214,67076987772963),(1216,218256615301124),(1218,109961364119641),(1220,1144024266716463193),(1222,842273747243442339),(1224,139104127090728),(1228,563003284097548308),(1229,32439284391977),(1231,864726316518416407),(1232,3800484190580187258921),(1234,3579064689608527872017),(1235,38387305919409498479771664),(1237,463926291654434857),(1239,38387305919409498815537198),(1240,572010484828979259),(1241,128656552149046),(1243,128656552132660),(1244,4058752127208773902383),(1247,128656552230976),(1248,57430728336364073327468552),(1249,122601452789782),(1250,69823350923289),(1252,4685869343927108313108),(1253,752161617890566245),(1255,138550613155964),(1257,128656552034344),(1262,2576168109073645564602134200680478),(1263,141304223744064),(1264,35738087710761),(1265,35738087579673),(1266,3837233542096906035205),(1268,141304223744096),(1272,468400752277372933),(1273,6510092350),(1274,3246919713490326421521),(1275,396351403905458196),(1277,486445941138989091),(1280,139104127189044),(1281,6789226070776797757576),(1282,16980484196),(1283,1139541009933041716),(1284,396339308874858513),(1285,139104127287360),(1286,138554170245244),(1288,32439284260889),(1289,468400752277348360),(1290,3984965149814424313933),(1291,3837377657284981891077),(1292,67076786446371),(1298,15369412773),(1299,67073565040675),(1300,1157550457016320096),(1301,35736879570961),(1302,3246847647099859902472),(1303,463906499706937385),(1307,69823350825001),(1308,2109588495269298967992738181750792),(1311,5922721126019523259307649279262724),(1312,499956736397221924),(1313,4021827107815978278944),(1315,131400163344478),(1317,1044961020786155693),(1321,216057726263300),(1323,1031445275443667077),(1326,3557179417),(1327,396339309344661509),(1330,3173164278886158188548),(1332,212942311331950671283905249284),(1333,328789163828871193),(1334,53330676473887),(1335,1135009372893569078),(1336,824258248953847960),(1338,65288746528717261757423752),(1342,463918595274367001),(1343,68725986828313),(1347,9445764404414980137129),(1350,53330676359185),(1354,31435871735624144043712520),(1355,9297992278594801811496),(1357,55616971036922052972101768),(1358,563003286044213273),(1359,574464631308560197744541761685),(1361,9999654948),(1362,105564190449728),(1364,3557105699),(1367,3246919708542524096529),(1371,14966767767),(1374,8389402715),(1376,12148056104),(1377,1139539363417817152),(1378,70126146975193350909665413),(1379,3247018800379179769864),(1383,3800452665933491150870),(1386,499933647189983279),(1389,549499084701319205),(1390,463922444571959369),(1391,436900846807162889),(1397,4362412049),(1398,468429891147571236),(1399,3837386691973973581859),(1401,434195),(1402,12148088997),(1405,3959857177),(1408,572024229798092847),(1411,8560118009301034123397),(1412,127558718095469),(1416,684603773108674584),(1418,99516003336216),(1419,101167352037535),(1420,396364600662204435),(1422,31435650374687562141933576),(1424,680100174488068169),(1425,3579082729848782200849),(1427,842274297670394025),(1430,70125077104573321095487640),(1432,139653681873022),(1433,65288783480757152201777297),(1436,900812295256481924),(1437,7969822202239789465736),(1438,824258248953725061),(1439,15705145516),(1440,15906218108),(1441,571991241227903023),(1444,1787958191875989522),(1445,628931575185540754824962015395),(1446,68726255525965),(1448,129208187396260),(1449,14832099453),(1453,1148547112495489214),(1455,4381495701185263034733794614706308),(1457,139101107347520),(1458,69822948237350),(1459,3557064729),(1461,572025878663061566),(1466,990910678767403141),(1468,30239120105491),(1469,8389492833),(1471,3800425643785031442457),(1472,17114718412),(1474,463904850170945558),(1475,14832083003),(1476,572013781484757033),(1477,125357748199465),(1479,1144053409278304382),(1482,1139539913710534820),(1490,864780199165861952),(1492,129757741424773),(1496,4827797863492606607893446817030214),(1497,5354813653491273922465216791248900),(1498,70125113998057619821199513),(1501,38387896255756103330775116),(1504,3800358068347996520473),(1505,534852968530387177594783252633),(1506,1135007170179113014),(1507,7379517376985113370756),(1508,83566776451096),(1509,16980074548),(1511,9334863219055458263092),(1512,292768063793995808),(1513,6641291777432923570201),(1514,1153052362330144817),(1520,3556933651),(1522,423386749323436063),(1529,418884799030812742),(1530,15839568073),(1532,572013784035156041),(1535,4612122915974116974633),(1536,1134975279509479447),(1537,138546988720214),(1538,1941733),(1539,9297974234509478731841),(1542,128658431582413),(1544,391847256401567769),(1545,55529297059881),(1547,31435318297265438485323793),(1550,68726255485005),(1551,48384350609439),(1552,9297978736455878959163),(1554,100617462030484),(1557,102266795630643),(1558,125907236135076),(1561,1004385735937810502),(1562,3691421721),(1563,1004356049123549201),(1564,463924643527991334),(1566,102266125131868),(1569,125355869315179),(1570,92919605436553),(1571,819749701523349529),(1572,396334361072525320),(1574,130307497394240),(1578,105559089479705),(1579,1153060607593283648),(1580,68726255214645),(1581,139101174169624),(1583,122604070322286),(1584,14832083066),(1585,572025878998425659),(1586,68726658211932),(1588,8227711776020429873174),(1590,463901001544704022),(1591,102266795630628),(1592,1026875694313054231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471449 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f62d88adb1145 0xe5c05789131765 0x113c214837d081e 0x1b6c1d1839f01be) (w 0x1f3400c80a9125e 0xa6c03e870f0322 0x8c14282810a26 0x1c1438680750e12)) (q (w 0x66a03ec01d0df2 0x16d400c8b7b015e 0x64403e805b08f2 0xa1449787cd0536) (w 0x1c3403a87090046 0x1fea011c01d0df2 0x1d6011805b805a 0x1bea03ec44d1131))) (q (q (w 0xc1417f86fd07e2 0x3de00e86f900fa 0x8e03a86f70046 0x237203ac5010db5) (w 0xc3824139863e 0x8c57d86be82df 0x241418286fc8307 0x1bdc382801d0df2)) (q (w 0x60e01186bf0306 0x6ce00e81390df1 0x266c15c80b1028d 0x1bea076c0ed051a) (w 0x1fa437d414785ee 0x29f433882f70382 0x994066839f0e1e 0x1be401186bf0746)))) (q (q (q (w 0x19120f3c705003a 0x99663285c50a92 0x1c1214fc33f0df5 0x1f6407d42ff8876) (w 0x3ee57585cd08f2 0x1bfc1b18145080d 0x7437c83130306 0x1be41f8846f089a)) (q (w 0x4543864183803a 0x60e00e86f90306 0xc3605e82dd03a5 0x7f4479824d1275) (w 0x7f61ae801d0df2 0xc741e58b230e69 0xa044708113047e 0x57401781fd0dfe))) (q (q (w 0x1f3c432889308ba 0x1bec00e86f91796 0x5bc449402f8306 0x7437c802f0e1e) (w 0x54078402f8f9e 0x1c3a0c1c3830036 0xbc22685ef02de 0x44a017c01d0df2)) (q (w 0xc7415b416f86be 0x93618d8ad483fb 0x27215bc53b064d 0x57407c409d8a1a) (w 0x172429a85b5078a 0xbc38684c50b9a 0xc3e22e80970dfe 0xc3c0118a7f0d7d))))) (q (q (q (q (w 0xbc38680970dfe 0x11b425242ff85fe 0x12aa187cbf505fe 0xf14382839f013a) (w 0x16cc2da870f0b9a 0x8c22e85c91246 0x1c3404b86ff0502 0x3aa04bc4c5005e)) (q (w 0x1c140548443019a 0x1be418781550852 0xbfc11886bf003a 0x206a04ec0970716) (w 0x1c3c2b3817d82fa 0x1bfc46e8311063e 0xbfc04b86bf013a 0x1afa04bc01d0df2))) (q (q (w 0x59c53e86db0a02 0x1be42b3881b1342 0x1174011409d803a 0x1c340d989230d7e) (w 0x97c07d41b3805e 0x8c280845d0db6 0xd8c35f8149089e 0x274188836111ba)) (q (w 0x46c37b81b30e1e 0x1c3404b87090a26 0xc6c468409d805e 0x23844f980f90367) (w 0xa0404e846902ba 0xbc386801d0df2 0xda42a481b2813b 0x57421d8b7b13e6)))) (q (q (q (w 0x18e401a86be8367 0x159c36d881b188e 0xc7418d870f01f6 0xbc3868311063e) (w 0x7437c80970e12 0x3ee07d873485ff 0x1b6c18689750ded 0x1afc07d823d04be)) (q (w 0x23740a2808d0292 0x6cc17f836106c6 0x7437c80970e12 0x27437f802f0e1a) (w 0x245438740fb8e0a 0x101c258856708ea 0x8c422e8363028a 0xbc38684690832))) (q (q (w 0x98403a81748367 0x46c33786f70106 0x51409d83691886 0x206c20384af0a0e) (w 0xc7418d870f0ace 0x10640d98311063e 0x11a423584630462 0x1c341ae80fb08ba)) (q (w 0x1be404b8709005e 0x1c1404e86ff003a 0x228c56d829a805f 0x7437c828500eb) (w 0x16c403a40978b62 0x27605986be80eb 0xe2c37f80fb8046 0x248c0c5845d09c6)))))) (q (q (q (q (q (w 0x228c3e685450536 0x1be414280970e12 0x17f444c4097803a 0x1bf438280030237) (w 0x1c3400e86f9005e 0x8940944097812e 0x145c28687090db6 0x1c3c01786fd0a26)) (q (w 0x1bf42f9827c8253 0x6ce2388b3f005e 0x18143ad84050f91 0x5ec48b883305be) (w 0xf413383970db6 0xbc37e801d0df2 0x6cc112c7050316 0x11bc2388b3f0a5e))) (q (q (w 0x2dc05786bf0046 0x4a414d87cd0166 0x1c3c00e86f9050a 0x4a637f8281012e) (w 0x2cc05782250d7d 0x4a438685c90b66 0x143414d87cd0032 0x1be414286ff0502)) (q (w 0x17920d9c45d003a 0xbc37e85f7059a 0x11b459f857b0e0a 0x25c38786ff0366) (w 0x1be437f87cd01f6 0xa7c40d40fb803a 0xbc37e85f70b6e 0x4a438680fb18c2)))) (q (q (q (w 0x1afa04bc0970e1e 0x1bfc04b802314ba 0x25e00e86f9050a 0x20cc2958bb50139) (w 0x25c01786fd1276 0xa1414d818b053a 0x25c41d801d0df2 0x1be4142829b0316)) (q (w 0x14ac2cf4097803a 0xd34476409d9066 0xbc37e8311067e 0x30f207dc01d0df2) (w 0x11a401786fd05ee 0x4a611880970dee 0x1bf409483050e19 0x4a604b86f7005e))) (q (q (w 0x1bf407b80db0e19 0x36e04b86f7005e 0x63c15c803702a5 0x3143048a530492) (w 0x26ac5bc83990cc6 0x31628a81cb12d6 0x24d40d9c2af0571 0x216c21c86db0396)) (q (w 0x106401786fd0a5a 0x7437c80cd0886 0x211423a86a5091e 0x14b420384af02d6) (w 0x1c1420c802f0dfa 0x2e1423a81b282d7 0x3ec40d85eb0396 0x1b6c491870f0af6))))) (q (q (q (q (w 0x11b441b870d167e 0x3340b5845d08de 0x7437c87050886 0xbc37e852d0252) (w 0x9ca0b5c0db0832 0x1b6c0a0828d18da 0xca401380c30df6 0x2f40b881f305ee)) (q (w 0x10640b586bf05b6 0x1be409480db0a5a 0x1bdc01786fd003a 0x2adc01340db812e) (w 0x2f4227817103e6 0x1bf4296801d05b6 0x3ec40d4129805e 0x11d4140842e81f7))) (q (q (w 0x1bfc38280cd0e0a 0x1bdc06d81290d7e 0x50600e86f9012e 0x1c3c0a3c897028d) (w 0x1bf400e86f900aa 0x59c07d4055805e 0x15422e89230e1e 0x7437c80cd0282)) (q (w 0x1bf429680f70e1a 0x4a435f8705005e 0x36c37f80970dee 0x17ec491870e80ab) (w 0x9c257884508ba 0x3dc386814100aa 0x1bdc01786fd0a5a 0x1aac5ad4055812e)))) (q (q (q (w 0x117424f89230e1e 0xbc37e80f70e1a 0x15420e80970dee 0x1be4355817c81f7) (w 0x1bf429686ff003a 0x6a44674129805e 0x1c3c06681468283 0x7437c802f0dfa)) (q (w 0x1bfc01186bf0e0a 0x3ec01186bf0252 0x25c37b80db0dfe 0x105459f8055083a) (w 0x11a4474401d80aa 0xbc17b86fc8047 0x79a02ac0970dee 0xbc37e85c908ba))) (q (q (w 0x36c37f80970dee 0x15437d85b7003a 0x7407b870c803b 0x1c5200ec0970dee) (w 0xc3ac402f805a 0x115408140558e56 0x2ce4084409783c2 0x27c20f40db820e)) (q (w 0x23cc5128714813f 0x173c21184e30316 0xc2401740f78ab6 0x156c07b85d1003a) (w 0x1e1c35a859e805f 0x3de274807b06ce 0x26e207dc24503a1 0x59431241098492))))))) (q (q (q (q (q (q (w 0x1e641c2412982a2 0xbe4183874e828f 0x5ae57d84bc82cf 0x19120bec3070039) (w 0x21c2032c0650c42 0xbe400e41a98aa6 0x74650088928367 0x6a62bd888d0351)) (q (w 0x1c420f0c2790039 0x11e433741e797a6 0x896221871c83e7 0x30e211ec5bb004d) (w 0xe5c21f85a91282 0x21e047808684fb 0x80a140c47d17c9 0x7a2101c2ad0832))) (q (q (w 0x1dc04c829f90e6 0x16941f2841f0efe 0x6be0d7801c8133 0x9de13b83750141) (w 0x720bfc17f10f5 0x24ac27c41a7834e 0xbfe2388864855f 0x742186c00f0e21)) (q (w 0xc9e392830f889a 0x23f211ec4190479 0xc6458a4329872e 0xd2e38c85dd0d82) (w 0x4ca180c3010039 0x4ce0ae83630632 0xd3622e85cf0ef5 0x721b7c1bf0d81)))) (q (q (q (w 0x101c3fb43798612 0xe0622688ba86ff 0x1b221c1cc0d0799 0xe16416865911be) (w 0x12141c2834b0d79 0x151c29886d30bb6 0x564316866f0d06 0xf742a2801d0292)) (q (w 0x16c42e484631146 0x1b020acc07d0dae 0xd2e00e871905fa 0x1b4c1e283850d9d) (w 0x228c1ee8545003a 0xe143c08bc8870b 0xc64362834b0d7a 0x118c451815906c6))) (q (q (w 0x1f436b85b10b92 0x2c04190869082b3 0x1b5c0ac83218b62 0x16c4485815980fa) (w 0x1b5c09981588697 0x105c00e41338696 0xd2e1cb88e682b3 0xe1614683130e05)) (q (w 0xd361b4825d0699 0x158c2f382ff1701 0xd8c188801d0bde 0x4cc36c807d02ba) (w 0xbfc62d86c685ff 0xe7609986c685ff 0x2d942ee81c102b5 0x17c2d4890a82b7))))) (q (q (q (q (w 0x29a21ddc3050dae 0x8c419843cf825e 0x104658886c8881f 0x13d41ca83bb081e) (w 0x143c0f5896b0da6 0xbf400e43bb8396 0x1b1c08a8b1485fb 0xde436b43bb8776)) (q (w 0x20ec20843bb8776 0x143c27a829b0316 0xeec36082850396 0xeec4b586d28777) (w 0x103e221878e8777 0x4451c823f090d 0x2992070c0e301c2 0x1faa071cbc113e2))) (q (q (w 0x2692208c96b18e2 0x19a4304862d0022 0x143c20844138cc6 0x2832208c3bb0396) (w 0x11bc1c0441788da 0x194a1c0c4110f26 0x19841ff442180e2 0x235c1d980110c26)) (q (w 0xffe022808d0122 0x384210835f11ad 0x3240e5850f07fe 0x4451643ff847e) (w 0x19a4304862d0076 0x3241ff83990cc6 0x143c0e580e3047e 0x10dc19887f687ff)))) (q (q (q (w 0x16a4261839507fe 0x1fac02f84f50f7a 0x72c28781eb16f2 0xeec1c08411098a) (w 0x143c06687ea8663 0x13141ff43818396 0x130c3de85a90822 0x112427a8b7900be)) (q (w 0x1fac1dd83810662 0x10821ffc1cb0a1e 0x8fc06480e1088e 0x3842858b1c81c3) (w 0xa3c0c583ff049e 0x8fc2098399008a 0x1ef406484c301c6 0x2de43f5805f09ea))) (q (q (w 0x112420881cb0a1e 0x3261dd83810662 0x1d7418983010e95 0x143c3de896b02fa) (w 0x38448587a081c3 0x38602f85a912d6 0x1c5a071c03d0e39 0xc1450380e317ea)) (q (w 0x38e070896b005e 0x1dc2198c24f01c1 0x1e4c01e838197ea 0x242c07080e30662) (w 0x1d4a071c05f0b52 0x93c1c0830709be 0x1b4414d818b003a 0x182431780d5007a)))))) (q (q (q (q (q (w 0xa6c09780111692 0x32406f80e30f9a 0x16a42d681cb0a1e 0x38402f84c10986) (w 0xdc11f84208023 0x25cc24d40e183ea 0x38c333839881c7 0x10e0e1808b0086)) (q (w 0xe6400083a9147d 0x190433480e301aa 0x1c4316867f0c66 0x60e580430c52) (w 0x7d44f8863f0339 0x72c000835f0252 0x182a000c31b063e 0x27c4376829d025e))) (q (q (w 0x28c3e6407182de 0x10c314863301aa 0x4c40e5850f00e2 0x37c000831b063e) (w 0x4c427a896b0192 0x130c2d681cb0fd6 0x143c3de801100be 0x182c56f86028003)) (q (w 0x102a021c9f103f2 0x10c130835f0c46 0x401e80cf0856 0x4c426180110636) (w 0x1fac02f84f50f7a 0x1da2000c1cb0a1e 0x62c4b5878f1076 0x10ec0e5850f03ea)))) (q (q (q (w 0x18b41308001088a 0xe64334831d0636 0x13d400084450876 0x143c3de81cb0a1e) (w 0x10e28787bc8023 0x20ea038c2db0f5d 0x1c438e88510316 0x443c787590ed2)) (q (w 0x18d406a80a312d6 0x111427a83990cd2 0x17c2d680c901be 0x143c3f580010876) (w 0x30b400e40018396 0x22e000807c8023 0x123a051c39709e9 0x11bc20384af02d2))) (q (q (w 0x38e20c8453089a 0x4a638e80a30e2d 0x1e82097c5bb0781 0x114c20c896b124a) (w 0x22c3c980a30ee2 0x406481cb0a1e 0x11b402c408b8c72 0x10643ae823904f2)) (q (w 0x1e8c5c4874a80b3 0x3243ae805905f2 0x4641e540598002 0xa1414e831b0b92) (w 0x1d7429680588233 0x25ac09885a90232 0x2494483893900be 0x3240e584530832))))) (q (q (q (q (w 0x7fc08c40598002 0x143c0e58043063a 0x2a40418b5e8087 0x2ea43a087cd064a) (w 0x33c0708b4905f2 0x241c49c80c30262 0x1db42af844f03d6 0x10c3a9817112d6)) (q (w 0x428781cb0146 0x2ea403140438192 0x7402c804280c7 0x1f340c983ce8087) (w 0x130c02cc2850536 0x32406f81cb00be 0x10e04586390086 0x2e243ca858b04d9))) (q (q (w 0xb6c1bd82f70e8e 0x43de831102e2 0x33e28781cb0192 0x1d1a070c2690039) (w 0x33c3ac811505fa 0x1d6418f8794819f 0x1ef4067852d0ace 0x72067c0010a1e)) (q (w 0x25ac3c741198606 0x10c045871d019e 0x7944a785ca819f 0x5be20c852d0406) (w 0x11740b789230f45 0x16a43b684530472 0x28c16d805f12d6 0x143c0e5808b019e)))) (q (q (q (w 0x429680c902e2 0x17c4b5872080bf 0x1c4064405f8086 0x11c094407180be) (w 0x143c02f8071008f 0x18e400080c90396 0x143c023405f8086 0x18e400080c90396)) (q (w 0x402440478086 0x4543f24071808e 0x143c0e580a30ea6 0x33c045804700e2) (w 0xbf43a5404780be 0x1c843ae811500e3 0x10c02f804712d6 0x155c0bf40438116))) (q (q (w 0x1f340c580a909c6 0xa6a023c38b0536 0x1661428059031a 0x1a3202fc3131105) (w 0x171c2e4853108d6 0x266c045c5b70fb2 0x28e02181cb16ca 0x3262ff82ad0ec1)) (q (w 0x1d84067ca0b1125 0x1eb40e887248253 0x324227812902e2 0x2d9405182b90186) (w 0x3261468a2f0396 0x1ea4094c3050e4d 0x72c5b280c900be 0x17e051828d0fbe)))))))) (q (q (q (q (q (q (q (w 0x18a064c17d0f51 0x414041824f17ea 0x1e84199844f064a 0x6540f5817102fa) (w 0x1d72031c01d0fa2 0x18c3b0802f805e 0x1f440ca87cd0152 0x30c3ef8a2f00be)) (q (w 0x28c0e5828d0572 0x18e60086d680bf 0x18a082c99f0d8d 0x17c14682b900fa) (w 0x4a202fc1cb0146 0x2d9436c87a915f6 0x28e02f890d0396 0x10c2b785f30bcd))) (q (q (w 0x28c14687df0622 0xa340e582b900c6 0x28bc082805f121a 0x18e14681cb0572) (w 0xba051c451008d 0x28c3b8402f82fa 0x10ec01e802f0f42 0x1f440ca801d00b2)) (q (w 0x37c0e5828d145e 0xbe02f890d00c6 0x28bc39281190ec1 0xc2438a403d921a) (w 0xf400e8307145e 0x1b02017c05f005e 0x5fc271403d844a 0x6e405e838b038e)))) (q (q (q (w 0x1cac01286e280bf 0x28e21d873280c7 0x416123824912e9 0x4a63a2839509cd) (w 0x1f7c126831d0d25 0x9d400e416f8086 0x64e117801c82ff 0x720cec1b70039)) (q (w 0x67c00e41a5834a 0x6de119801c833f 0x720dcc5650039 0x15b400e41c38aa6) (w 0x1a6034801c838f 0x720e8c2370039 0x87400e41e584e2 0x7e62ab801c83eb))) (q (q (w 0x72101c5590039 0x8d400e421d845a 0x87e10f801c845b 0x72115c22b0039) (w 0x86c00e42198432 0x8be437801c8437 0x72119c98d0039 0x2d0400e42359496)) (q (w 0x9263c1801c846f 0x72126c5230039 0x2a6c00e424f89ca 0x9b636a801c84d3) (w 0x72138c3e90039 0x17d400e4275905a 0xae6378801c84f3 0x7216dca870039))))) (q (q (q (q (w 0x187c00e42f79696 0xc0e294801c85f3 0x72182c4ff0039 0x75c00e42218442) (w 0xc1e212801c83af 0x72173c2e70039 0x6ac00e43098f2e 0xcc65d4801c8357)) (q (w 0x721afc84b0039 0x3fc00e410b8216 0x59e0b3801c81ff 0x720d6c1ad0039) (w 0x6a400e42c98592 0x19e033801c8353 0x7213bc2770039 0x17c00e4047808e))) (q (q (w 0x17e0d2870a803b 0x2dd21c0c1590799 0x1da21d4c00d0d6e 0x7421ddc72d120a) (w 0x46439f43cf80d6 0x149c5a843e985fa 0x87e10f854287ff 0x23411d81130e51)) (q (w 0x1ab41b083631856 0x10742f381a90622 0x15ec18481c30b46 0x20f407d84f08353) (w 0xeb404682628477 0x8ec131c36106c6 0x1824328868f0c86 0x12ec283828b1302)))) (q (q (q (w 0x102e0ca81910332 0x98e28384bb04c5 0x17342e383d9026d 0x104628384bb09a6) (w 0x1d8c36c80070de9 0xa7e14f82108827 0x202211c3f90799 0x274a212c5430436)) (q (w 0x11b41e64427882a 0x86e10d8542885f 0x19e21fbc41507ed 0x10e60b8879b0d4a) (w 0x7f2226c1b913a5 0x2d3409b40d181a2 0x7f644e87bb0dd2 0x124a22fc1b302d5))) (q (q (w 0x22c459886390aba 0x1064292838b124a 0x7c06044878462 0xa5c06f879f0852) (w 0x9741b48762803f 0xe842ce85a10a5a 0x8c420c83bf003e 0x6e40e18b30803f)) (q (w 0x25c006401f803e 0x80437a42978742 0xe1c14b873d125e 0x121c3d1801f071a) (w 0x8ec1318762803f 0x1a543288643066a 0x18240e1817f019a 0x3bc37a860d0c16)))))) (q (q (q (q (q (w 0x6440cc889d01e2 0xe1c427852f032a 0xef41da803906fa 0x240431c85070976) (w 0x121c3d182310832 0x1bd200fc01f0f2a 0xe8c282852b0786 0x7e24387a3003e)) (q (w 0x3c44fb80410e69 0x2cc100c23f11ae 0x1d4211dc36906c6 0x2cc3ea82638366) (w 0xa5c11d8762852f 0x7e00f87731202 0x149c1698b2d0379 0x1054113423b84fe))) (q (q (w 0xc041438750844f 0x19743d480b3053a 0x6bc270401f803e 0x221c3b943bd8a4e) (w 0x14cc3d18049060a 0x171c23586450a8e 0x18b42db808b0b92 0x1f6446e8c1f07ea)) (q (w 0x22e437a825f1456 0x7c39383690f2a 0x45446d40499202 0x1c9c3b18049077f) (w 0x7c3938119003e 0x12600f87270256 0x31e06380ab01d5 0x1fc40c58a6b0ee5)))) (q (q (q (w 0x72c47740eb89fa 0x1c9a062c515018a 0x1d8a1e1c01f0256 0xf0c53f83f58232) (w 0x7e00f87270092 0xcc07583a117a9 0x23c20640498a9e 0x62c1ff8b30811f)) (q (w 0x149c393822711e6 0x3ae29688b904fe 0xcc0248c0d1661 0x3ac37a879514fa) (w 0x12624387730a5a 0x124075c1550ec5 0x146c34d4049803e 0x1dcc3ca83970066))) (q (q (w 0xebc1ca8393090e 0x121c3b9851706fa 0x460d38010872b 0x4434d8c050661) (w 0xef437a8045072a 0x37c24389890ee6 0xff2024c0490e7a 0xa5c39343958156)) (q (w 0x3ae00f80eb1172 0xa5e00f815507e9 0x1c9c0ca87d104c5 0x1bd40aa8763052e) (w 0x7c02487a301d6 0x1cfa00fc01f02ae 0xbc08c82fd14fe 0x16cc2e34049860a))))) (q (q (q (q (w 0x2a3411187c30d26 0x131455e83a712ee 0x55e32e871481d7 0x301427e80eb0001) (w 0xaea075c04902ae 0x7dc01b803b02a6 0x143c0e5828f1482 0x1f5c2d040378002)) (q (w 0x1fc412581e3071e 0x1ec412803309b6 0x55c075818b006e 0x12460282ab03d6) (w 0xcc23b4037803e 0x168c20180228077 0x78401d80010ade 0x7c60280370bee))) (q (q (w 0x2d406240378892 0x6cc389874b1856 0xee01781190556 0x16941f28083083d) (w 0xbd40a782410842 0x7ac1d180451782 0x401d856f0396 0x7c2fb835d0892)) (q (w 0x11d4403400183c2 0x42fb8449153a 0xa6a000c037003e 0x22442e685b30e5e) (w 0x14e461c40378b92 0x24e43478059107a 0xee5a480430396 0x10d2024c52d0471)))) (q (q (q (w 0x301427e40b582fe 0xcc0c28382818b 0x53e2f7889281d7 0x30920a9c743155d) (w 0x7244d341e3817a 0x11240b1834c8393 0x92e23684b48473 0x1c4a147cc130009)) (q (w 0xa5e00286e105b2 0x1cf215dc80d0e25 0x4ac45c80b9077e 0x4ae00f86d88173) (w 0x226205cc3f50172 0x11ac1ef430593d2 0x1b64227826c8707 0x11a41c7c52f003e))) (q (q (w 0xe0c01b861108ba 0x1c043018363025a 0x14dc3ec84cd0f46 0x2e43938aeb0666) (w 0x11ac1c78610806f 0x2e4393833308ba 0x31428781088707 0x12c2e4818b0b52)) (q (w 0x97c47083610706 0x1f6426687a3006e 0x98a01bc0b90e4e 0x98e01b876310b2) (w 0x5c4203844f0871 0x98c22e84690a5a 0x1b6401b876305aa 0x1dca01bc1eb003e))))))) (q (q (q (q (q (q (w 0x145428b87a311ca 0x616019818484c7 0x11f400a80d30861 0x101424a83b10756) (w 0x1e541cb89170c22 0x11145798aa9030a 0x2e3c2978bf50ee6 0xa4422e8263003e)) (q (w 0x2e4393855b0666 0x11bc39e80370f52 0x1ea405c87270522 0xa3a00ac73d006e) (w 0x1ea405c87270602 0x1cf400a87a3006e 0x77c10c8188802b 0x41c02b83fa806f))) (q (q (w 0x1c9a069c5bb021a 0x191a086c0b918b2 0x10fc2e385450a32 0x1e8c2db80250ee6) (w 0x1bd43d4873d021a 0x4343d1857d002a 0x1cf400a86f50f52 0x113c59380d2821b)) (q (w 0x2a4086875105ae 0x43639e80150dea 0x62605c84cd0e4d 0x237c0d18bf300d9) (w 0x1e8c0658205072e 0x171c3a883dd0312 0x16ac2d68289050e 0x1dcc21f829d1232)))) (q (q (q (w 0x5437a80250f52 0x43405c87270e7a 0x32c2be873c8197 0x1e8a065c0150dea) (w 0x1ea4065810d899a 0xc0409580b90e4e 0x3fc17b8c448197 0x1c22780d303b2)) (q (w 0x1f44054818b05ae 0x1b6406587510faa 0x5437a873d003e 0x1d42065c0b90e4e) (w 0xd7417d841315f6 0x2e439380150e7a 0x1c9c05987748347 0x15ac59841df8172))) (q (q (w 0x6d41c98b95171e 0x1b6416b82f30d36 0x1c9c222802d03be 0x5437a873d0172) (w 0x68c3b187730196 0x1d4430c877c836b 0x11143e783010ba2 0x1e8c05c87270ee6)) (q (w 0x1c9c0d18763005a 0x68e0da80cb0172 0x27cc0efc3110a81 0x1cf400f86d905ae) (w 0x1d8c06580150dea 0x5ac20941a38346 0x1cf40d1835d05f6 0x2e439381b5002a))))) (q (q (q (q (w 0x219c04181768347 0x1e4405483d703a6 0x238411f805d0faa 0xb5c3d5845113e6) (w 0x1cf400387630196 0x1c9c00a86f50346 0x15f43d141778172 0x5437a873d02ee)) (q (w 0x4aa0bbc12b0346 0x5437a873d000e 0x1ea42be810c8347 0x1b6405c872702ee) (w 0x5437a873d003e 0x3e411f827a821b 0x23844f984690b66 0x4343b9890b02ba))) (q (q (w 0x7c36c80250876 0x1d8c00a86f50e7a 0x5dc3d480cb0346 0x7e12983ce802b) (w 0x15c1268c05049e 0x9fc56282130416 0x62c29382ab05be 0x1c9c00a82850536)) (q (w 0x167a065c7a30172 0x301412782db0fda 0xffc293824d02fe 0x149c41480cb0922) (w 0xa143d1829b0316 0x2e439385c1002a 0x32e05c8727099a 0xc0445f40c98192)))) (q (q (q (w 0x1ea400a80c90ec6 0x832064c3050196 0x6243d440cb84ae 0x2c2425f410d8192) (w 0x1f340c58019015e 0x1ea400a82850536 0x149c05c87270192 0xea064c10d0f46)) (q (w 0x62c06f80c515e6 0x24bc3d182850536 0x1c9c06486f5002a 0x1144023403b8172) (w 0x1e8c142803b0ee6 0x32437a8015125e 0x5609580b90e4e 0xcc440181a70019))) (q (q (w 0x12ec2bf403b989a 0x2e620c82ee808f 0x1d9a062c47f0551 0xe1436f80c99582) (w 0x110c086c6bd017a 0x5de1c580108257 0x38a095c12b0dd5 0x15440a740e38ba6)) (q (w 0x10a41c380e3002a 0x110c37286bd017a 0x10dc23786eb087e 0x38e44a812b0de6) (w 0x4ae1bc890d0de5 0x129c37288eb0ddd 0xfac214823109c6 0xa940e0822903a2)))))) (q (q (q (q (q (w 0x30c05482c50596 0x20c04480ef01e2 0x554400825d0e6a 0x16dc2e4845d05d6) (w 0x1b7c4aa87c50a8a 0x1bac2b383110626 0x1bcc18b831501c6 0x38e18c80150256)) (q (w 0x38c35e80bd0191 0x432064c3130dbe 0x1f437980c911ba 0xbf437040c98256) (w 0x46437140c98192 0xcac33740c98192 0x11b4227812e81c7 0x5dc19888a4821b))) (q (q (w 0x4be2618aee8257 0x1fda0bbc1d5153d 0xa14135418981be 0x56e2de815a8347) (w 0x150a0dac07d0ee1 0x7e41984187830e 0xdb420e85a683f3 0x218c1ac42138682)) (q (w 0x27e04f859c8433 0x1d2a114c43b0f1d 0x109c2d1424d8b6e 0x1ec07b81a90612) (w 0x11e42e985670816 0x171c0ca8545050a 0x54c34040f78b56 0x3dc00a8321122a)))) (q (q (q (w 0xa643dd819b08ae 0x11e444e81950332 0x16ac2e388910512 0x277207bca5d16ce) (w 0xc8c30a845709e2 0x209c2ee89230bb6 0x15bc00a85b10642 0x14ac05a85a10ace)) (q (w 0x6640ca844302fe 0x3dc0c484190322 0x132c2a385490a8a 0x110c37584cf113a) (w 0x10420a9c19501ee 0x16ac14e80ad0f76 0x88c2ba40ad8b8e 0xd3c07287328337))) (q (q (w 0x5425387470622 0x110c2e385b10b6e 0x2b60fe80ad01ee 0x176c12e80b90029) (w 0x141c0cd845706d2 0x1a3c09b861101ce 0xa8c14d820f1122 0x151c2a4889d0f76)) (q (w 0x112c0c480ad02a6 0x182a056c1fd01ee 0x152c2da8687144e 0x159c00a40b9878a) (w 0x5fc1b382c881cb 0x11e45a6806481cf 0xc4c15a40658fb2 0x54e1e48c0c81ef))))) (q (q (q (q (w 0x66e05b80af0eb5 0x16f4520832b0bb9 0x7f619986ec8353 0x21942bd823905fd) (w 0x10020a7c203029e 0x540998afb0c6e 0x19920a7c301029e 0x53c1e681c708e2)) (q (w 0x71e602840e829f 0x71c056c0ad0f25 0x2b43c741c78886 0x110c0e3812b0886) (w 0x37c0a740ad8312 0x71e03e87928257 0x7c40098089078d 0xa8c078820113ee))) (q (q (w 0x2b41b488dd047e 0x4e0aa80b30256 0x19d2044c1b90799 0x113c40a40ad87a2) (w 0x8062a887dc8257 0xb6a101c0bf1679 0x9fc19a422382fe 0x816102843c8473)) (q (w 0x235a01bc1a7006d 0x14402642638896 0x1460d384e0809b 0x7211ec4530479) (w 0xb5c069401d88a2 0x3de14680f681a7 0x84a11dc0070475 0x4c0dd421386e2)))) (q (q (q (w 0x9ae1978b428377 0x1f213dc4bb06d5 0x17bc00a4289869a 0xa662fb80148523) (w 0x52152c34f0029 0x1ec00a42cb8bc6 0xb6e2bd801480f7 0x52175c5810029)) (q (w 0xcfc00a42ef868a 0xbde1ab801485e7 0x5217dc3550029 0xd2400a42ff868e) (w 0xc861a980148613 0x52197c3510029 0xee400a43358b0a 0xab61568014867f))) (q (q (w 0x521a2c48b0029 0x179c00a43478bd6 0xd362f480148693 0x521a7c5e50029) (w 0x174c24740158bda 0x1ce2e9807286a3 0x1ea1a9c5d306b5 0x14fc1c3435585ea)) (q (w 0x14ac257813b0d66 0x1ea1abc419080e 0x169a1a5c56f0696 0x8c425185a306aa) (w 0xd6e175834886ab 0x21721b5c1c306bd 0x62c15c86b303b6 0x40e19f810283b7))))))))) (q (q (q (q (q (q (q (q (w 0xdb61018a71103d 0xeba1b8c2a50691 0x1d641c1c3970882 0x2fd404f438f86fa) (w 0x8ac2cf43a78066 0x1d641d286e68457 0x2aa414d828b15da 0x65411582730ea6)) (q (w 0xe841d3875d0a2a 0x2b0c505852f0402 0xb403e845d08e2 0x26fa100c02d18ae) (w 0x1d740198153030a 0x54e10087610f0a 0xb020c2c07b0fe9 0x82406c8a750136))) (q (q (w 0x754228805d04d2 0x210c0798a028137 0x2e940ea82d7154a 0x80603e876081e7) (w 0x2c5c030807706a5 0xb3c17e82090586 0x5fc06081d50012 0x1de552800901e6)) (q (w 0xcc1f383a1013d 0xce03e82af0ab6 0x27e38989b10e39 0xd32060c2ef0691) (w 0xd44013422b85de 0xbbc1a08343083a 0x1932134c52d02e2 0x77410540dd81ba)))) (q (q (q (w 0x3941a7428b86ce 0x8240148978855f 0x14b4407402980a6 0x202029c52b0832) (w 0x15c17fc30905fe 0x96612c8073053e 0xa7e37980430e75 0x1b821a9c1c30799)) (q (w 0xe9636f86eb1822 0xd221a9c3ed06a5 0x54c37143a785f6 0x167c25685a082a7) (w 0xd940e843ab86a6 0xa408c806b0e4a 0x94412a84150556 0xdec20e808100fa))) (q (q (w 0x1a941a9852d02e2 0xaac0b8841d01ba 0x168c1a882ca81bb 0x1cea1a8c353004e) (w 0x1f41a880dd04d2 0x5c429686a506f6 0x2a414e872481bb 0x1d3c0838119051a)) (q (w 0x8e406e833d027e 0xb7c13f837b06a6 0x1c39d81710a5a 0xaa2083c44f00fa) (w 0x1f409fc0bd139e 0xd8c0aa86d6867b 0x1eca1dcc0f506cb 0xee61dc83bd8632))))) (q (q (q (q (w 0x1d3a0dfc1bf0e75 0xe7c4d082fd02b6 0xb4439d831f0f26 0xee437987a1027e) (w 0x271436b413f8746 0x554131413f827e 0xbf43a7415b8152 0x153209fc13f077f)) (q (w 0x60c26c84d70a66 0xd961de83648307 0x168439d88a704e5 0x106419e823705a2) (w 0x17741b0856f04ba 0x1e4c1df83190b7a 0x4fc3b88365180e 0x4fe1bc83b90de6))) (q (q (w 0x9ce02289c10041 0xc3a383730e39 0x1c441b9872885a3 0x22ac00242d185a2) (w 0xb44012800f08f6 0x1c4c26a86e0801f 0x26c460986ea85a3 0xb4418c809f0632)) (q (w 0x1d2a007c3a3001e 0x4fc007872106e6 0x4c5e7400f8602 0x1f409f800f0266) (w 0x5743ab8004801f 0x150204fc30100fa 0x1cdc16b802517f2 0x1c64188831f0dde)))) (q (q (q (w 0xd74009839d13e6 0x27e03e809f0eda 0x1f2099c3010e25 0x4fc007809f179e) (w 0x27e1b98724801f 0xa14068826b0e69 0x974046861d0e76 0x1e4c02e836306c2)) (q (w 0x4c36b85130ee2 0x1c9428a86f30a0e 0xc7c39c873a84d7 0x1bcc13582d18622) (w 0x4c36b85150a0e 0x15c30e426b8e4a 0x97416b81dd00f2 0x120c39a407986c2))) (q (q (w 0x26c300425d87a6 0x1dc410781d30316 0x1e425d83ad04ba 0xd8c1b08145011a) (w 0xb5c012809f0e9e 0x1a8c39d87190de6 0x1c9400986d704d6 0x219c026808080f3)) (q (w 0x3fc119860112de 0x83c228805d0316 0x221a026c2d70ee2 0x18e402683d30bb2) (w 0x9403c82d10976 0x1a8c39d87190de6 0x1b5c04f874f04d6 0x3c3d087250026)))))) (q (q (q (q (q (w 0xab41bd400f827e 0xa641a4404d85de 0xa641bd407980f6 0x61c0a6409b8506) (w 0x4c38e409f867e 0x1ec1a440ff8eb2 0x61e08a8736827f 0x30843a741d38f42)) (q (w 0x97616d83488467 0x8d6292838b0469 0xe5c0e2812f03ed 0x5206bc0d70c16) (w 0x4be16b82c11866 0x15bc09789410e75 0x23ac1cb81c111ce 0x3c37983110f26))) (q (q (w 0x222a097c445098a 0xbf411982cf066e 0x4c39281f795ea 0x1bcc188812f0dae) (w 0x9ae17f8078825f 0x57400782db0511 0x11cc2a885c10e2a 0xb6a141c8790792)) (q (w 0x14bc01982890392 0xce22e84970aa2 0x11844d7875517a1 0x125c20280330522) (w 0x145c2228b23093a 0x5741418bf50e2e 0x154422e852f0e2a 0x11cc0be83c908e6)))) (q (q (q (w 0x18d406a40338792 0x726331866914a6 0x1ad4141c3450699 0x220401a42c186f6) (w 0x9a168c6390dba 0x12c219bc1710a5a 0xcdc38a8b530ff2 0x1f439285df08ea)) (q (w 0x10dc21f87170832 0x285413243379102 0x12044a8862d0a92 0x31c3ad42658906) (w 0x65c1ec86c1028a 0x134c4a98049096a 0x15141a989fb1152 0x1c5429681e10b46))) (q (q (w 0x12ec2878419128e 0x20842b8856f0e42 0x227a19ec07d0e4a 0x1c5c1cb88eb014e) (w 0x11d42408265067a 0x20842ef85710ae6 0x2204287807d0e4a 0xf2053c7210976)) (q (w 0x1c5a053c0a7066e 0x220418743378712 0x12041cb832c861f 0x1c9419b850f0bbe) (w 0x29e05384c5061e 0x1c5a187c88100f9 0x29c01e843f05a2 0x5fc6028bb0866f))))) (q (q (q (q (w 0x12ca19ec52704f2 0x1c540b8852d16a6 0x994043844f06c6 0x11d419e87210976) (w 0x177c2b785710ae6 0x14341cb8b6b1042 0xc3c39282d10e2e 0x21e05386dd066e)) (q (w 0x29c20187bf0db9 0x1bc02084850762 0x1434296803d0d82 0x1c44398871280df) (w 0x1c7436083410676 0x12cc25a844f083a 0x29e188891508ea 0x4fe38b850d027d))) (q (q (w 0xb46388839b0d81 0xc3e0e181b9136d 0x50219bc2db136d 0x1c741f980450856) (w 0xb4c21b86c10dba 0x1c4422e84b305aa 0x176c344892308ea 0xcdc0d985b10e26)) (q (w 0x1c942b7852d06f6 0x208417f414180fa 0x107420181410622 0x106438b87250ade) (w 0x12d20a0c41500fa 0x1c942d8852d18be 0x1c4c0a08b8700fa 0x50603e87250ade)))) (q (q (q (w 0x51c337809113c9 0x1141f9838307a2 0xc44388823b0dba 0x33439084c1048a) (w 0x239c27784f51042 0x176c24184810862 0x1c942d8850d072e 0x1d2a0a3c71700fa)) (q (w 0xc441a4423b8442 0xbc422c83c4848b 0x1f142db821507ba 0x1d2c2a18859050e) (w 0xe8429782210386 0xf340ac8080842b 0xd3c1d38345066f 0x1bba10ac0e5042a))) (q (q (w 0x1a4418887390e32 0x85600986d3042a 0xd24190832f066d 0x454072874b0442) (w 0x85610a873710ee 0x7b44ba842d06c1 0xcde35088e083db 0x8a623a8229111d)) (q (w 0xe6219dc07b002a 0x10ec0e684f70392 0x127430285a9088a 0x4c23480af0b92) (w 0x15bc3e688f30032 0x24419d8229002a 0xc4419b816506d2 0x7b20e4c6a303fa))))))) (q (q (q (q (q (q (w 0x7241b08363011a 0xde43d0408d94da 0x6740d286ae8393 0x182a0cec0bd0ece) (w 0x297c29980c71432 0x118c301866f0b8e 0x97c130831708d6 0x110c40088dd0b92)) (q (w 0x7242db81550dde 0x1c40ce86d30f1e 0x6740c38070833b 0x2c5c15c40718392) (w 0xb3c44586b703aa 0x30c074418795ea 0x238c1048039058e 0x1adc36981d502aa))) (q (q (w 0xb3c44580a9017a 0x170417e874b03a6 0x1c60388af50392 0x168a074c2a50589) (w 0x12bc1bb8475148e 0x67620c8231080e 0x1c603881190eb9 0x1ec2d2841d04d5)) (q (w 0x15bc021807a834b 0xa640e6c3490393 0x756221896883a7 0x7b625a83530b45) (w 0x12e2114c2cb0969 0xbcc1a6426b86a2 0x1d7400783048573 0x1232162c5c102fa)))) (q (q (q (w 0xcde1a4834f05ee 0x1c8437781fd0e6e 0x174423883cd05b6 0x3c03882c5140a) (w 0x7f62e0817d0eba 0x20c18a83170e69 0x14ac20f836306d2 0x7ac0bf859f0b46)) (q (w 0x11c41e682db03fa 0xc043a58a050ba2 0xb140ae85c1001e 0x1c84016817d0eba) (w 0xbfc1a441fd80e2 0xb161e6841d05b6 0xb120d2c2ad0349 0xb1615684b90782))) (q (q (w 0x69613f83670349 0x1c439086a30eb9 0x3a659080e8862b 0xc7418d860b09d5) (w 0x44c00c818d015e 0x1c8439b88f30f9a 0x663ae86ef00e2 0x1c4390807b0429)) (q (w 0xa820c6c1fd0f42 0x1e3c21f88d5072e 0xccc29b87d9031a 0x7f43d0876d1716) (w 0x2f0a10ac0710e42 0xbac16d8345070e 0x114c1528371069a 0x278430142a18832))))) (q (q (q (q (w 0x1d2c14385b70246 0x2bac19986390542 0x28a400986d3031a 0x1c439081fd0f42) (w 0xd1411e4123842a 0x1d740918018842b 0xbd411d40198dde 0xf8c1d58859079a)) (q (w 0x7240f082c508ba 0x641ae8817055a 0x1bbc0fe87a1089e 0x1c8461a86d30e6e) (w 0x222091c73700e2 0x7842d1823b8386 0x48c0e48419055a 0x48e00c86ef0e6e))) (q (q (w 0x1c8211ec2d511e1 0xa86369807108be 0x48c17781e1047a 0xc4408940198032) (w 0x1e3a091c0710e42 0xd2423a807b07a6 0x48e3b68123069a 0x1741a983571169)) (q (w 0x6409182c5816a 0x1c8400986d3089e 0xd4c257412380e2 0x48e51481228677) (w 0x113c1bd816d05fd 0x2cc36982df102e 0x6403887210152 0x9fc3e6875d055a)))) (q (q (q (w 0x1d7403887210032 0xcb2091c7370246 0x8141cb80e9049a 0x10fc3ec82d7031a) (w 0x4c36980250eda 0x1c40fe87a10e42 0xa820b6c0190246 0x5b40c6c75d000e)) (q (w 0x1aba0b6c1230032 0x18e41c6807b08aa 0x1742298035116a 0x1c439080130da6) (w 0x5b60b681230032 0xbbc16988fb1089 0x9361a2822a840b 0xcf6102804d0d6a))) (q (q (w 0x63219fc2d3055a 0x6600c812302da 0x68c091c1b30e95 0x6439b83150e42) (w 0xc440b0416d80e2 0x6cc3a581e111e2 0x1c643ae816d05aa 0x1c439080190dde)) (q (w 0x1bbc38c875d0542 0x58603887210032 0xf1441088d503bd 0x11ac23188a30f86) (w 0x1b4c01282d71246 0x1e8403887210026 0x1db40b6801903fa 0xa1c091401982c2)))))) (q (q (q (q (q (w 0x1c36980b3053a 0x1c840b080190eba 0xb1a00cc16d00e2 0x18e40ee852101b2) (w 0x1b4c16b805d006a 0x1c4390875d0026 0xd60b0801902da 0x1b4c038816b0e41)) (q (w 0x5b40b08035000e 0x6f412b81b0831b 0xce413f852d00a6 0xd400382d3031a) (w 0x660b6801902c2 0x12742d984050335 0x242c55e8aa91232 0x574234876d088a))) (q (q (w 0x1c840fe87a10032 0xf54303403580e2 0x2af42e4849d0b66 0x11a45bd843b151a) (w 0xe8c3c7816182ba 0x64377875d006a 0x122201ac1fd0f42 0x2434091414b8296)) (q (w 0x48e0fe87a10032 0x2e42e64035806a 0x16cc05b84050536 0x172448c849d0b56) (w 0x574234844515e6 0x2e6197835a816f 0x7f43d0808d0e6d 0x1c4390875d0032)))) (q (q (q (w 0x8fc1408734811b 0x12741b489f30122 0x1b4c04680250876 0x1c843ae801302ba) (w 0x1e8400c846900e2 0x6601a81eb03fa 0x6201ac0b90101 0xd1401a40198246)) (q (w 0x39425c84b3083a 0x1c603d8096806b 0x1b72046c07d0dad 0x5b600981238192) (w 0x9aa0c6c335074d 0x16ec1a2849f01c2 0x1cac0c682af0692 0x113c4df82db125e))) (q (q (w 0x636072871508da 0x1454214837d09ad 0x1c540c684bb032a 0x1c540ca8aa3089e) (w 0x6345b386c6831b 0x54e38a819502a6 0x27a03fc07f0429 0x1d643a9839f1342)) (q (w 0x1fc1b5418d8e56 0x63616d818d0832 0x64c24f84a104d5 0x1d9c157834901b2) (w 0xd4c16d818d009e 0x2f4227846d079a 0x40a027c01902a6 0x12dc1c883cd0fbe))))) (q (q (q (q (w 0xd64006828d04aa 0x17c17e821907d2 0xd24188834f068a 0x113c095872b0392) (w 0x366033876680bf 0x54c05e804f00be 0xdaa027c0e50032 0x17e16d8345093e)) (q (w 0xf34081c2db069e 0x3b41f4412b88da 0x3b60668443008a 0x4ec1b5808906bd) (w 0x8c420c8407095e 0x72401f80ed0ea6 0x1b1c221872b019a 0xaf41a440ed8256))) (q (q (w 0xf4c154807b029a 0xf4c038414d80ce 0x1d4c0a680bf103e 0xfcc21580ee80e3) (w 0x12bc2598403028a 0x114221807108ea 0x8ec1aa40718ea6 0xaba0a6c34501c2)) (q (w 0xe7c038814d0696 0x1d64076812b0ea6 0x640a9804f0d8e 0x3b61b5838080e3) (w 0x1ec1c38639076d 0x5d404a80ed05b6 0x25620384af0276 0x4ac03882310832)))) (q (q (q (w 0x6e41f7404f809e 0x3b416d83cd070e 0x106409d81750126 0x3940274071880e) (w 0x24e1bc8770809f 0xd82095c23706bd 0x4344db413b848a 0xd8a086c2210172)) (q (w 0x1a4c0a4c149063a 0x4ec12f810d0086 0x72449781150e26 0x1c420a6c47915d6) (w 0x11ac33741538f0a 0xa3c38989e110b2 0x5d623c87d915d6 0xd616d842f0069))) (q (q (w 0xa3c389879102e9 0x2e42dd803482eb 0x113c0a6815306e2 0x13c072801902ea) (w 0x2e605e80d8806b 0x19ba06cc46b1839 0x97c06c814d8292 0x1f6423c81c90276)) (q (w 0x2784337413b95d6 0x11e417e87290f22 0x63606c8aeb0fb2 0xd407280b90276) (w 0x1c9201ac04f0032 0x4ee00c807d125e 0x3941b887d10009 0x1dc420b84068327)))))))) (q (q (q (q (q (q (w 0xb6c175834b0b76 0x64c0d1c0e500fa 0x65409d873b0f26 0x6401a807d0e4a) (w 0xbd404f8a0c8277 0x167c20c8415073e 0x183a04fc0e50b46 0xe7c506859b1342)) (q (w 0x1fc1fc80270126 0x27c0708169068a 0x113c00c82370f26 0x4ec0e480e50556) (w 0x1cea013c07d006a 0x9c03e807f8172 0x2372013c0350276 0x11e4360866f0636))) (q (q (w 0x364575892f0fb2 0x272c03d40358292 0xa941b882c30ade 0xd4072815302ea) (w 0xc9a01ac51505d2 0xd601a808d0026 0x1c204fc53d0aed 0x107407640e1885e)) (q (w 0xbec17b808101db 0x384211413b8692 0x1f640f940e18462 0x1b14575879113c2) (w 0x52600c82fd01b2 0xc5c2a387d90cdd 0x16dc06c83630b8e 0x19bc0f7812682d3)))) (q (q (q (w 0x38425d84f10312 0xd242b782db00f6 0xd8c18887d908f2 0xda4130825f01b2) (w 0x145401a814902aa 0x39402780270032 0xa3447687928293 0xde43d9873b0466)) (q (w 0x52401a808d05fa 0x4ec00c804f004e 0xd2c07080928277 0xde43c9813b05b6) (w 0x9c0a4804f006a 0x224a013c0e50032 0x11e430840359322 0x23cc057845b0fb2))) (q (q (w 0x2f82027c7cd01b2 0x1f6423c875b0336 0x36435381910332 0x6401381230127) (w 0x1bcc4f480348277 0xc0a013c0270276 0x316439f403580f6 0xd1c63487f48277)) (q (w 0x1c520a4c3110382 0x66e00c81758126 0x7ac0d8c8110fe5 0x5244b141df804e) (w 0x3341f4828d11da 0xe7c3ac834b0886 0xd4c04a41498746 0x2561188419016a))))) (q (q (q (q (w 0xdb439581490ea6 0x640ef86c701ca 0x2d6013819b15ea 0x2d43b089e9019d) (w 0x5fc11b8434816b 0x106419d8434819f 0x77e22782c48293 0x1a32027c04f0031)) (q (w 0x11e43ec8887039e 0x36425d871d1872 0x77c3898717021a 0x9c0f5804f070a) (w 0x43607280b50032 0x4aa0efc0e50691 0xcbc1908081083a 0x16fa095c0e503be))) (q (q (w 0x73c4438577013e 0x3dc0e081850976 0x1a54095874f0466 0x66414e80af0c26) (w 0xe7c1a588f30322 0x1dc414282ab0f26 0x43439280e5019e 0x27e05a80270032)) (q (w 0x6207bc0f5004d 0x2bc15f410d8126 0xa2c3ea8c39110e 0x64c0c581910332) (w 0xe7c1b88047000a 0x39406781a30ee2 0x1cec16b802502fe 0xc3400c81eb021a)))) (q (q (q (w 0x2d401380f7013e 0x11c08686d6808f 0x27c1c28bc8813f 0x11c36b802703d6) (w 0x24c1b7409f816a 0x11c36b809f0d86 0x1c72023c019004e 0x1c5c39a8041158e)) (q (w 0x27e0aa801303d6 0x1d0439a804112c1 0xc6c189809f05fa 0x55446e897706d2) (w 0x1c204fc1eb0312 0x3940a480e100be 0x37c04f823102fe 0x1c605a8047004e))) (q (q (w 0x27e15582fd0465 0x1c7438b834b0691 0x237418880e5012a 0xd2067c01301be) (w 0x15140208091152a 0x1ca428987c502d2 0x237411f87330e5a 0xbf40aa818906d2)) (q (w 0x25406f8af51196 0x1c406f80cf01ca 0x11c00c8027016a 0xd40df8724806b) (w 0x9c023801300e2 0x1a92013c07d016a 0x26da01ac04d049a 0x72420e815906d6)))))) (q (q (q (q (q (w 0x1c620e826a808f 0x11a04ac28f0e25 0xbcc18482ff051e 0xab40e64047855a) (w 0x640138047016b 0xc2403882fe808f 0x274a038c171055a 0x9c15683f704ba)) (q (w 0x38616d89d2819f 0x113c0f08071019d 0x9c02386bd02e2 0x1c2023c0270232) (w 0x304c3884071889e 0x33e17982ef0e52 0x31ba07bc1e10479 0x1a941bd81b305aa))) (q (q (w 0x4ae0b882ad068a 0x8ac0b4c2db0f19 0x113c09583470966 0x4ae0b882ad032a) (w 0x4ac07bc0f70e21 0x9c00c8119019e 0x4ae0d9828e819f 0x6401381190d82)) (q (w 0x64e17580c0830b 0x33e02380cf0309 0x1af416a81710069 0x9c06782ad0dbe) (w 0x7543a34035808e 0x285c342404788ea 0xa34508899b0842 0x11e1888515008e)))) (q (q (q (w 0x11c0e4841d03d9 0x1a9417982ad06ba 0xbfc0b980830612 0x5641b589b2808f) (w 0x12d2041c41d0596 0x107404181ed02d2 0xbfc3528173008e 0x6401382ad0612)) (q (w 0xdec08c82e4808f 0xdac0dc89b28107 0x12a405a82eb06be 0xd143528083108a) (w 0x11c1a680df055a 0x302023c027055a 0x8c41fb40b5855a 0xb6c1a589b70e2e))) (q (q (w 0x6cc147871d016a 0x2d2060c2ad0232 0x64060884505d6 0x11e0138035008e) (w 0x10740ac836b13a5 0xd1415682ff0596 0xd7c1b5844c816b 0xab442284a905d6)) (q (w 0x2bec36e40c1868a 0xdec0d98119052e 0xab400c80b50182 0xe9205ac02703c2) (w 0x9c18882f305de 0x211411580828183 0x2d4060834705d6 0x9c156804703c2))))) (w 0x1ac03501be 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58335319938915715913162777),(1,69825498636343),(2,102261359853621),(3,106115154387097),(5,9445795941159391469737),(6,1327236),(7,125352849408065),(8,15369535651),(9,4362510361),(10,130856783429758),(12,1867876),(14,125907571744921),(15,4787153801010441453774590746591335),(16,328785315336847385),(17,563003285641494553),(18,100616656592982),(19,125357211500640),(20,3732414030445179046652464711540869),(21,7711626289117695385670),(22,17249050677),(23,56628808704041),(24,200663959322640),(25,8670965109123694624809),(26,125355600887904),(27,125906363736227),(29,125908914012224),(30,98966247776308),(31,396339308874874897),(33,60480052191273),(36,990902431893364832),(37,68725651185700),(38,58337460022480482365063264),(39,125352714625077),(40,15571132579),(41,1071967225186164832),(42,864791192536883264),(44,3173087707797358166040),(45,16980344885),(47,9445791434262101082208),(48,900803498022609028),(49,7084238822330750910504),(50,4612140935317140119556),(51,1482917),(52,13758505101),(54,162185079373900),(55,143993601814129931695516169101336134781740076763458690465424375825),(56,7121303496748006621280),(57,1076488965479981159),(58,572025878931218482),(59,495234050905763141094955016256),(60,106115623796838),(61,16040050790),(62,2072672),(63,1135006622168350774),(64,11678236816),(67,445704660241359649037070352436),(68,1941738),(69,567522279974985774),(70,83571205996568),(71,1513262256791060513),(73,8389435445),(74,837768493515882537),(75,130854165962854),(76,42540123653067608339101475412367958113),(77,7121298997546895679614),(78,9445804952206466949184),(79,9297974232856251588663),(81,100062068416566),(83,42539758473132699314006991281603739700),(86,3542139691658289332240),(91,4612136431721338380341),(92,12282405017),(98,1031425481885515816),(99,396364598112100371),(100,12148080680),(101,72241877803954047448023176),(104,391848905400533023),(105,65288746551240207293907040),(106,84023517550922875531362322),(107,4427076333182397991314861566485774543441952772),(108,8389435469),(109,534850550051423518200377278596),(110,4482947372957402700664212701544544),(112,1076472472402903080),(113,314468809833462618975482658832),(114,17248010336),(115,828755250437464166),(116,463045192032510336915808641097),(117,1876070),(118,1153052357094940768),(121,7084373975955278045248),(122,12148088985),(123,58337681369885919318294580),(124,4612122915974922444832),(125,10846969271807239315490),(126,32947139699608022897958930),(127,105565196566553),(129,1153050712055201888),(130,61026586763311),(131,8154330168226705539168),(132,468430992672546863),(133,905324691513966745),(134,15301845045),(137,35738289102901),(138,68723839295543),(140,1581237),(141,16980123744),(142,9445795944457456451686),(145,11274715176),(147,396351403905458184),(148,574442565386721367666364702745),(149,106109650509865),(151,5111474260383530255411773276938280),(153,139100300984372),(155,217711691915340),(156,69823350890521),(157,7084387462561413988405),(158,1071984267951915110),(159,77378632008748644705312820),(160,4847973796349605620777800052768820),(163,272257964813297280542673154266508491653145),(164,77379443782593026465276000),(165,105785658232688024291557409),(166,32039854976030250348429328),(167,139098421993525),(169,6715425559489458651177),(171,7084360440963381329945),(173,671076481015029785),(176,4612122915424831021097),(179,12953026618),(180,8818539062814829183030),(181,125356808249369),(182,92363339137049),(183,311992930234457660347581276176),(184,106113677860960),(185,106113677795424),(186,864790092891070528),(187,4706014259680241662268149599502485),(190,2072769),(191,1450153),(193,495504962485992004805128438812750104494105),(195,127555631227049),(196,13422501913),(198,55012803076825793427849257),(201,1153027619761283198),(205,1026926280237359168),(206,633896634854944685938359353440),(207,11342749859),(208,633891799004056244939211931744),(210,869287645271605344),(211,15369281699),(212,4685941401522220113956),(213,100617462030438),(214,12148056188),(215,15369314469),(216,815241702775717928),(217,1581243),(218,109959485063240),(219,1941669),(221,69825498357785),(222,7121298997547969658976),(225,1941739),(227,8322285654),(228,131400095686697),(232,1062946280492531852),(233,869299190143311913),(235,102815679930470),(237,70124486700662825960652837),(238,100616656707686),(240,1581233),(241,100617462030489),(242,12953460905),(243,6715425547392951681049),(244,819750800901554279),(246,77380034105428831225774176),(250,12550758563),(251,76169337213714097244741695),(252,15772459141),(255,554003234286264358),(256,105561438552128),(257,100617462030469),(258,7121267464103233831008),(263,468429891416006692),(265,8707908144020149690464),(267,2474704055180660948274191175729168),(269,130857723322543),(270,1941675),(271,130857723322531),(273,140752857989289),(274,98962019614745),(275,9445777926760680521824),(276,633897541549340921010334974048),(277,1153043563351040126),(278,1941645),(279,125906430795912),(280,14564270176),(281,9297996782744185086015),(282,15369576629),(283,1941628),(284,1062960025931423840),(285,237),(286,7121298996998213673056),(289,6789226070776595619865),(290,140753461297215),(292,70125815077915212213698693),(293,9445732879219534594144),(295,127558718431396),(297,100067035111527),(300,325348827401290810495617364372725725077607),(305,328785314934104084),(306,172884214057987325119538708588742398296080),(307,255041944922769754453662908420),(308,7969862739586251432032),(310,1053968221651796121),(312,110513066680473),(313,470472526531647616034493693977),(314,15369576617),(315,7674714831105813479560),(316,15369535657),(317,486445941273698309),(318,4538362960727824130103),(320,436897548205547551),(321,1153025968882827360),(324,76473339803775395047153696),(325,6789226074625289781350),(327,102261359812649),(328,17249050750),(331,7121280983694181875752),(332,17248559230),(335,9297978760649094578279),(342,141300197212256),(343,130856782905440),(344,3837386676579804274711),(347,7449960498),(348,1153043563351072894),(349,6862999513178176938036),(352,633883637795502609866567958624),(356,8560118009301034016901),(357,131406606360702),(358,122602459422793),(360,450664581569994663533170180148),(365,16040943742),(371,6715430086732814680212),(373,16040452222),(374,589316889170314816692704206903),(375,106115691372670),(377,106115691405438),(380,16980418729),(382,1532085),(383,106115691053182),(384,2072763),(386,16979574880),(387,15369273493),(388,106115691176062),(389,869299193969451110),(390,6641589058989466239028),(391,15906275380),(402,1783460091014864912),(403,98964368785460),(404,257522661590278888780783230993),(406,37783433336942139647148102),(408,15839568005),(409,26642653225),(411,1153052358772506721),(414,77378373727311667160662112),(415,869295344738877536),(416,106115691372688),(418,122606217838688),(419,1153052361390276734),(420,140753461821566),(421,1076429586952806473),(422,140752388079742),(425,1941725),(429,140750240473214),(431,1153052362329948318),(435,15637749862),(440,1153052359041409150),(441,69823350923317),(444,2072757),(447,9445723845628443492441),(449,31435871731112847029248008),(452,1876169),(455,487806407755168008740316323848),(458,396364597642289160),(462,105563317854232),(463,1638599),(468,990910678767673506),(470,468430992672432175),(477,7379517324202783236121),(479,138550612820026),(482,490950640211279948),(485,2398315445654011510814),(486,1917132),(489,56631157776457),(491,454892702509809680),(493,4021858630813608386630),(497,1153052361323290800),(500,12147228730),(504,53330676506679),(505,360328107062009881),(507,1153040265621274720),(511,129207985578148),(516,16040452198),(522,14027432032),(524,14027399264),(525,837769594772398143),(526,14026940512),(527,941364485729419361),(530,1071986469458133136),(535,15705284704),(538,9445795925764081000544),(542,109962437927015),(547,3578997148809330630676),(551,14563876960),(554,1071967224515027046),(559,125357278011417),(562,92919873527910),(566,14832738400),(572,8389484645),(580,12913288357382577635358),(601,9445732885817342558304),(602,9445732885816805687392),(604,9445723876418527690848),(612,869299193969369241),(627,574464024742419781414476505113),(648,3800475185030400983044),(662,17248559200),(667,26576134252),(699,1648386740300103726),(700,828762947690086502),(703,108863933456486),(713,1071984266005733478),(732,55617339958258088631001161),(733,95668317397088),(769,217706389553168),(772,216056316706820),(773,218255339962372),(782,6752301057431114416230),(786,215507366297616),(789,216061149134924),(790,224853215133712),(792,3252503),(796,1630311),(797,2875675),(798,3689583022265780551684),(813,3837386664484639416328),(814,68725986730009),(815,3252549),(822,4095654622005155168302),(823,3911115109377417396240),(826,3542139695506580029456),(836,69826370822199),(844,92369849450536),(850,12953460894),(858,106114751733918),(859,12148031637),(860,106114550341785),(901,13221798050),(908,69823350874153),(920,572004985391734809),(922,220701673193193488),(938,38387305887873854989656080),(939,69823350923296),(941,3911115109376611991556),(946,38388006936219993885892649),(947,824258248618221716),(962,68726255165481),(965,4362584095),(968,4362559519),(973,534850550051491080441796223129),(974,3911115109379162546180),(984,13422567513),(985,12147720250),(993,499959488733487194),(994,8389492795),(997,864796144299327633),(998,3691421716),(999,2072813),(1000,3959857188),(1001,77379960349964539169898641),(1002,3959857172),(1004,1024091),(1007,463904850171019305),(1009,563003286044213280),(1011,14832083052),(1019,13423018073),(1021,17181941980),(1025,129757741818020),(1039,105563988983872),(1040,69827377872958),(1048,98966919217204),(1049,11879653440),(1052,1031434826929086567),(1058,106114550341728),(1063,56631627382820),(1066,8412580045369423429668),(1067,4686036000205347037209),(1068,8389361723),(1076,572024229194113079),(1081,8560118009301034098824),(1083,572025878998425655),(1090,93469495549991),(1091,495452590436966473),(1093,824258248953856148),(1096,8389361715),(1105,8523849836),(1109,69825297129531),(1114,7969898771131109802080),(1125,824258248953856152),(1126,554002134774620196),(1127,328785314464317460),(1130,490951190168395849),(1132,436889299586457625),(1134,4362584089),(1136,6510092336),(1141,463926292795432998),(1142,391847256133091353),(1144,7121298997547969486944),(1145,3691421732),(1157,8389607521),(1158,8389402683),(1164,68725651185684),(1168,9445602264933326987424),(1169,8523849820),(1173,15705350341),(1175,55529028624425),(1192,38387305910397901178519568),(1197,8523849825),(1199,486445941139071012),(1201,391843407506751513),(1207,138549337817212),(1214,67076987772963),(1218,109961364119641),(1228,563003284097548308),(1229,32439284391977),(1241,128656552149046),(1243,128656552132660),(1247,128656552230976),(1249,122601452789782),(1250,69823350923289),(1252,4685869343927108313108),(1257,128656552034344),(1263,141304223744064),(1264,35738087710761),(1265,35738087579673),(1273,6510092350),(1274,3246919713490326421521),(1277,486445941138989091),(1284,396339308874858513),(1286,138554170245244),(1289,468400752277348360),(1301,35736879570961),(1307,69823350825001),(1313,4021827107815978278944),(1323,1031445275443667077),(1327,396339309344661509),(1334,53330676473887),(1335,1135009372893569078),(1342,463918595274367001),(1343,68725986828313),(1350,53330676359185),(1355,9297992278594801811496),(1358,563003286044213273),(1362,105564190449728),(1374,8389402715),(1377,1139539363417817152),(1383,3800452665933491150870),(1390,463922444571959369),(1397,4362412049),(1402,12148088997),(1405,3959857177),(1408,572024229798092847),(1411,8560118009301034123397),(1418,99516003336216),(1420,396364600662204435),(1425,3579082729848782200849),(1433,65288783480757152201777297),(1437,7969822202239789465736),(1444,1787958191875989522),(1446,68726255525965),(1449,14832099453),(1457,139101107347520),(1469,8389492833),(1471,3800425643785031442457),(1475,14832083003),(1476,572013781484757033),(1490,864780199165861952),(1501,38387896255756103330775116),(1506,1135007170179113014),(1507,7379517376985113370756),(1529,418884799030812742),(1532,572013784035156041),(1535,4612122915974116974633),(1537,138546988720214),(1544,391847256401567769),(1547,31435318297265438485323793),(1554,100617462030484),(1557,102266795630643),(1563,1004356049123549201),(1564,463924643527991334),(1572,396334361072525320),(1578,105559089479705),(1583,122604070322286),(1585,572025878998425659),(1586,68726658211932),(1591,102266795630628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471449 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2cca023cafb02cd 0x20e0b9844f05be 0xd3205ac2eb00a5 0xab407640c1855a) (w 0xb2c013830905fe 0x160028712819f 0x7b425a82db085d 0x1ad40b980cf083a)) (q (w 0x9c156830905fe 0xd1406040cf806a 0x8e43fb40c18d6a 0xb7c156837f06a6) (w 0x9dc03483cc81db 0xd4c02f85a7040e 0x107413f82ad0972 0x8b410380a080bf))) (q (q (w 0x1b22034c35f0b4a 0x1c72050c6cf0696 0x2840b587170696 0x1a411880a18032) (w 0xab4040841d00be 0x9c16f82d904fe 0xacc219405f868a 0x1b24176839711d6)) (q (w 0xb42034c6cf0d86 0x5ac38b871d072e 0x17c17580b500d2 0xb7c0f5829708ea) (w 0x69400c827f05b2 0xd4c25a405f804e 0xd1c05084350832 0xab416f82d900be)))) (q (q (q (w 0x16dc076802704fe 0x640d981eb052e 0x33c0138375004e 0xd6c0de405f806a) (w 0x9c156827f00be 0x13202fc0cf006a 0x17c16982050182 0x13601a8027019e)) (q (w 0x1b5c02fc45f0e49 0xd402682d905be 0x20c0464069804e 0xa34188879311da) (w 0xbfc39d82f30e9e 0x20e0138035009a 0x28615681710581 0x248205ac4431385))) (q (q (w 0xbac42240c1855a 0x33405a83470182 0x28436b8793055a 0x13439d80690106) (w 0xcf2026c027006a 0xab401a804d05a6 0x1cfa013c07d004e 0x243438a803585fa)) (q (w 0x9c00c8093009b 0x5c03240698ec2 0x19bc0968999023e 0xda45468b4d04be) (w 0x5744f987d918ca 0x1a4013801908d2 0xf2c1408792802f 0x57447089f304be))))) (q (q (q (q (w 0x65428a820f088a 0x19601380190e4a 0x20e39d83f1077d 0x6b43b340a1804e) (w 0x1b5c03280bd0142 0x1b7200bc069002e 0x5c37980190126 0x13200bc0170192)) (q (w 0x13600b80270cba 0x9a032c10f042d 0x5c02680a194fe 0x20e0418760809b) (w 0x257c4fd80650c11 0x27843c88625119a 0x119c52140658a2a 0x297c03282730306))) (q (q (w 0x19628a844902c6 0x63c0f88c490c11 0x189432f868b00ca 0x278418886030c5a) (w 0xda41b18a2b13c6 0x112452f80830f66 0x1c9401381630032 0x13400b87610026)) (q (w 0x1340b686e2809b 0xb6c19b4017802e 0x1b02026c5d11586 0xcc4db4065829e) (w 0x1744147803388e2 0x643e782910602 0x5c1bc8017004e 0xa4401985d0816b)))) (q (q (q (w 0x9141b140338f9e 0x11c40ae89d305b6 0x5c3e782910ba2 0x5e05a86e3004e) (w 0x6c205ac8730e15 0x243401a40c195ea 0x33609a8734806b 0x27cc3f18b23047e)) (q (w 0x1114234815d11c2 0x18ec24440cf83d6 0x47c21d80a50222 0x21424e84990242) (w 0x29b455e87350122 0x27cc11f8469121a 0x1cb2042c15d06d2 0x2bd405e82710ece))) (q (q (w 0x7ac0498085061a 0x61c36040a5819e 0x14ac04280930d86 0x7ac06780a50d92) (w 0x28e01280a2810b 0x5c01380850031 0x30dc00a408580d2 0x27cc188831b07ae)) (q (w 0x1e4c21d836901a2 0x25ba00ac15d050a 0x1c9416e80a581ce 0xd9c03d8593002a) (w 0x13c415b8576802b 0x174295820d0382 0x4bc30587710d1e 0x6640c880af0636)))))) (q (q (q (q (q (w 0x23cc3e681130316 0x12ec36b81eb050a 0xbf439240cf8a0e 0x541f8874f019e) (w 0x29200ac17f0dae 0x1ee16b807b012e 0x9040b281510e69 0x4bc443836306c2)) (q (w 0x62c08540978976 0x141c04b8771041e 0x940f1872500f6 0x1b5c00a873b05ae) (w 0x7ac0138019010a 0x28400ac069002e 0x27c46e407b80d2 0x1ada042c0130e4a))) (q (q (w 0x1cec54b888b0486 0x1ec3928af5010a 0x7ac03480150026 0x1f2c1a44015802e) (w 0xb6c04e85a3083e 0xc042e884711586 0x277c3e788330556 0x1a4026872a80d3)) (q (w 0x5c00a87cf13be 0x28c032404d804e 0x24424e84490876 0xfc43c8823f0e6a) (w 0x1422e836306d2 0xa440ae83010ba2 0x5402683790f9e 0x5c0f580270032)))) (q (q (q (w 0x1b0c0098710802b 0x26c2648080802f 0x13616a82ef0d72 0xdea032c2990326) (w 0xc2403c406984de 0x1ee0be801480f3 0x540d987d10e9d 0x10a2042c07b0e4a)) (q (w 0x168c20f83e107c6 0x404175825b043a 0x15c17f837b0d72 0x15e16f81e50412) (w 0x15c0e0826701a9 0x2a405786090c5e 0xa1408587710f9a 0x6640c580070e76))) (q (q (w 0x1bcc36b82df0322 0x1e40ed40578e4a 0x1b5c02b82df06ce 0x9c04282990de6) (w 0x117c00a807b0032 0x15e03d8725002a 0x1ec02b812b0e49 0x5408c80150032)) (q (w 0x1e6175859e80af 0x540d9890d0009 0x1602b8019004e 0xae2013c2f303a5) (w 0x15e54e871308ea 0x1600281190029 0xe7200ac5b70d89 0x6ec36b407b8376))))) (q (q (q (q (w 0x25e4ad8004810b 0x1cea04dcbf90e39 0xbc3a7409f925e 0x28e06185788143) (w 0x176a052c7310eb1 0x15bc28381c103fe 0x11ec04e861d0422 0xb402e852b05ae)) (q (w 0x1d4c39580630f9e 0x27600280190ec2 0x274003817d0e75 0x1f408c805e813b) (w 0x74202fc07d0dae 0x25bc0cf820b0b2e 0x954128802900d6 0x12e40a1841d0102))) (q (q (w 0x41c1fb84b306f6 0x113c0b882df000e 0x1bcc0f0852d00be 0x1f4002800f0402) (w 0xa2c0db82128053 0x30e0bf83670616 0x1c4a067c10d0051 0x1c7439880d18366)) (q (w 0x2dfc38e40d5800a 0x46406a871081cf 0x1764037895081ab 0x51c1e9856f048e) (w 0x19ec38e839711d6 0x1f6423c85450c56 0xb4c06180d90b8e 0x46438b85b101aa)))) (q (q (q (w 0x1b0400280190312 0x1be01480cf0232 0x14c0a4856f18bd 0xa42d8806f0462) (w 0x14e296817f000a 0x16c42e4845d014d 0xb7c0bf837b0a5a 0x1408c852d02e2)) (q (w 0x14e0148053021a 0x1be38a87570e25 0xe7400c80130275 0x24460b40a7800a) (w 0x3643ec83690eaa 0x1400c850706c6 0x22ac23c82648187 0x1bc38a815f1602))) (q (q (w 0x142d880ff0e26 0x1be00c85070976 0x3563ac89c50e8d 0x80c0028077103d) (w 0x1d0203bcaf51116 0xc8c33780f10082 0x2c040aa89c511ba 0x1f6423c846b00ee)) (q (w 0x2bd444580a90b92 0x6242d880a700de 0x10600c8005073a 0x15fa037c1550185) (w 0xc6438a4077873e 0x15c403740c38e26 0x1c5438b8397110e 0x6400284bb0312))))))) (q (q (q (q (q (q (w 0xbf407f809300df 0x141ce80190082 0x106029802900ee 0x1c4c38881150e29) (w 0x29439f4077814e 0x106c46e40a58e56 0x1caa052c0a5014f 0x6243a9875916fe)) (q (w 0x704583800c81db 0x1c54395828512c6 0x1dc0eb836702fe 0x139a03bc005073a) (w 0x3fc03b8017063e 0xe7c002839d05c6 0x1bc07f407786ce 0x29617e80a480df))) (q (q (w 0xe74076801300de 0x29403b406f800a 0xe74014804100de 0x3ea020c00500a6) (w 0x176c0bd848100da 0x16842b7882109e2 0x134c2a285470a92 0x18e41da837d109e)) (q (w 0x16c400c84bb0a0e 0x6ac0cd406d800a 0x10640bf875900da 0x104155852b0462) (w 0x32037c02900a6 0x1c4c5a981d70492 0x1c7403681dd18c6 0xaac0378013030e)))) (q (q (q (w 0x14c1ce817f0052 0x14ac1188419000a 0xa1403a406d8082 0x13e027872a80df) (w 0x9ec22b83d90f39 0x16842a285c509a6 0xc7c410856f0ae2 0x12ec2d8801710d2)) (q (w 0x1d600280190a0e 0x1cfc02782fd0e29 0x1d64002872b0e62 0xbf420d8362809f) (w 0x1403a807782aa 0x89418f812880eb 0xe7400980ff002e 0x1b4027807500ee))) (q (q (w 0x1041d184190a56 0x14029817f073a 0x10fc2dc40178052 0xd9c204813c8083) (w 0x3cc06981d90082 0xe7c16b844f0ea6 0x4341864025804a 0xaac0298029004a)) (q (w 0x22d2012c01703c6 0x14ac02e810b016a 0x113c0bf82d7004a 0x1bc38a4025802e) (w 0x30400c872b000a 0x9400b80530052 0x1443b830c804b 0x1c7418f80868083))))) (q (q (q (q (w 0x142d8810d061a 0x13c0868040809f 0x5c014802501ea 0x960d986e0802f) (w 0x48a014c26911e1 0x1c9200bc017019e 0xe5c399404182fa 0x6543e88166809f)) (q (w 0x5c3c280170032 0x46402040538032 0x6a426883b28083 0x1f642d1866f0806) (w 0x5042a285470a92 0x140d988a3012a 0x78400b80190a2a 0x28240a281250a5a))) (q (q (w 0x5c0228263119e 0xbc40c0802080bb 0x1d6c08b818f0526 0x1f6442c80d908f2) (w 0x2ac05881b3012a 0x6242d8871700ba 0x1b0400b8019000a 0x8602f80530232)) (q (w 0x1f145a985450339 0x16c429681b3012a 0x6402f8021000a 0x62010c119002e) (w 0x1f400b8041013e 0x8f406e81a08083 0x7ac02082d50f36 0x840b8844f002e)))) (q (q (q (w 0xa2020c52d03c2 0x4742b7829f05aa 0x10641a98a0d0b46 0x14b41fb80410092) (w 0x5c0f5807d03c2 0xa60108171089e 0x12cc0d984750575 0x113c08c8171000a)) (q (w 0x24bc5a9852d0042 0x5c00c811902a6 0x3da014c0050052 0xaac0d9828f04d2) (w 0x113c08c80170032 0xa3a010c0290042 0x1d82014c01916c6 0x14007804186f2))) (q (q (w 0xa438a40498042 0x1400787610092 0x5d2014c0170042 0x126002801910ae) (w 0x2e244cd866d0d11 0x6423c872b07d2 0x1f640538053800a 0x6402482fd01b2)) (q (w 0x840148005073a 0x28c006405d802e 0x2a405f82a7119e 0x1d6c0478a5e80bf) (w 0xdf41ca83b312fa 0x11428a84290eb2 0x196a036c62b0cee 0x272425d866f075a)))))) (q (q (q (q (q (w 0x1b4054805f1412 0x16c43a9873f008a 0x12417e818900ba 0x145406c8479073a) (w 0x6400b80210fb2 0x19ba02fc0050052 0x28ac51b88dd0646 0x11e406c87d900be)) (q (w 0xa4002839d0032 0x38a02fc0170042 0x110c24188211412 0x11545dd87590ade) (w 0x15cc410406d8b62 0x2724337406f8656 0x2a462a80759412 0x1bc3ec80d908f2))) (q (q (w 0xe7400c804907d2 0x5c0108029000a 0x65c14a875a80df 0x10a41be88550b5e) (w 0x11e42d8817900de 0x1241f487d901b2 0x840148005073a 0x1be00c84bb002e)) (q (w 0x1b405580b10eb5 0x11e402e83e900de 0xea40bc87d901b2 0xe7400c804900be) (w 0x5c0108029000a 0x1743b288dc80bb 0x141ce801908f2 0x2d4c00b80210052)))) (q (q (q (w 0x53202ec0050052 0x14c0c68a3715d6 0x228c06c85470fb2 0x6405e80670ece) (w 0x1d943c54053800a 0x1f6400c80050cde 0x3642a38a3715d6 0x6402981751146)) (q (w 0x5c010805d000a 0x6a403a40538052 0x6428a81970162 0x25f43ad405d800a) (w 0x36423c87d900ba 0x1d4c022839507d2 0x12411885b10eb2 0x113c1ce8019086e))) (q (q (w 0x84014800500a6 0x215c00c4049802e 0x113c1ce8049000a 0xa400b802100a6) (w 0x15bc1af4017800a 0x1400787608043 0x11ec23285da8053 0x14e04b80168093)) (q (w 0x5f402981190e49 0x1c54029804080bb 0x256c042405380ba 0x1ec0be8005002e) (w 0x14e0298017000a 0x1400b80031805 0x5f400b8005178a 0xe00b800500aa))))) (q (q (q (q (w 0x144ad812b0de5 0x17400c8007002e 0x156001805302fa 0xde402ec95b0051) (w 0x5a02fc017000a 0x12202ec00500ba 0x1b8c03185bd03ba 0x174180828f0e7e)) (q (w 0xaac00b80050032 0x14c001805f0e2a 0x24c014404980aa 0x20cc04e40298032) (w 0xa3c371806317f2 0x12401485c10602 0xaac02a805f0e2a 0x5c00280190006))) (q (q (w 0x256c007400380a6 0xe0018017000a 0xe240014005898a 0x5e0758002801f) (w 0xa00cc7d30005 0x138c00140298a4e 0x14e26e80028093 0x152a02ac3930005)) (q (w 0x8bc001405d800a 0x18e00283c480bf 0xa036c92b0005 0x9b4001406f9006) (w 0x1de52b800280eb 0xa042c2750005 0x88c001408784f2 0x24e002832c811f)))) (q (q (q (w 0xa04ac2f90005 0xc1c00140118022 0x27641c8002812f 0x18f204fc0050f85) (w 0x69c00140a3800a 0x1460288002814b 0xa053c24f0005 0x7400140b18662)) (q (w 0x2d60d78002803b 0xa01bc0370005 0x31400140bf844e 0x3161ff80028183) (w 0xa005c00b0005 0x1405b40cf83f2 0x2de11a8002800b 0xeba001c03b0005))) (q (q (w 0x2c201dc517008a 0x1b82044c0cf0112 0x36a058c6e306e6 0x34e03b8b3b178e) (w 0x4600880890019 0x1e635280790101 0xb54026829900d1 0x1514029404d85de)) (q (w 0x1b3c57d874680d3 0x14e05a80528113 0x5c007809b0e2d 0x1dc45fc87928137) (w 0x5f400b800f12b6 0x36e56e801681b3 0x376201800b0db9 0x38e3b8865d0d91)))))))) (q (q (q (q (q (q (q (w 0x372075c00f0e2e 0x8c14c80010476 0x639286c10e22 0x8e11d802900a5) (w 0x14e379865d0d79 0x1b0c48680270d89 0x8c02988d90dae 0x261406c80eb0002)) (q (w 0x243402b4001801e 0x15e39286c10532 0x23c00c80a7083d 0x3c1698029016a) (w 0x6cc36240198476 0x14c46c86d7121a 0x15c07182990032 0x3c06c89850002))) (q (q (w 0x26416d82588003 0xb7c014827f06f6 0x6600b8299001e 0x6404c82eb0d71) (w 0x3c16f802904fe 0x34200cc0170532 0x15da029c725121a 0x2d24021868f020a)) (q (w 0x1ca43708057802e 0x2bc2d9829b0366 0x243448c85c91122 0xc9204cc0d908d2) (w 0x1f7c19980590652 0xa140e580270e9e 0x1dc439d86f3088a 0x3c00c843d0132)))) (q (q (q (w 0x364000805301be 0x3640008065002e 0x31412c400182fa 0x744004806a8033) (w 0xb4c129825703d2 0xecc01c805f041a 0x2fc1be8403083a 0x21c04780b50b3e)) (q (w 0x78411d852d0052 0x1bcc004c50d002e 0x5c03e800f0ee2 0x1da400486ea804f) (w 0x1fdc00b8001001e 0x641bd4009801e 0x2d400382df0b3e 0x240b886eb0052))) (q (q (w 0x4296823b03c2 0x32c0394009802e 0x5c02a80c500c2 0x23c05a859f083a) (w 0x14b40078029010e 0x660f0823b0002 0x2354231846b00c5 0x6437289231146)) (q (w 0x3c00487f7004e 0x1d0200cc0170002 0x82a013c6c915f6 0xb2405f841d003e) (w 0x23c00382df016a 0x78411d852d0052 0x2fcc0494007802e 0x16c40d986e110b2))))) (q (q (q (q (w 0x1b941cb843f087a 0x1bcc00b800f000e 0x2400c811b000e 0x107401040078002) (w 0xc441a183410bba 0x222004c23b0a5a 0x51a00cc71d0366 0x8ec0f085a30ade)) (q (w 0x100c00b852d001e 0x1c5c360839707e6 0x643fb80070002 0x180a00fc017001e) (w 0xccc241842b007e 0x20842ed86c90212 0x24c04f88d50a66 0x17243ec83dd00c6))) (q (q (w 0x1c28785b11146 0x7c00780190fee 0x11c0464019802e 0x64000811b0e4a) (w 0x117422780748033 0x228c031852f1246 0x43ec892308d6 0xbc0b3401f8032)) (q (w 0x16f40044021802e 0x1cec0d9823d0e9e 0x7c0f0811b0042 0x1e00080070032) (w 0x1c4400780e70e2d 0x1b0400b86dd067e 0x260008007007a 0x107417f828300f1)))) (q (q (q (w 0x8ec1568029011e 0x1af457d80248033 0x2400080070032 0x16941a982288013) (w 0xab417f841d0016 0x79c360400b84fe 0x22200cc0170e2e 0x15c0e584c11872)) (q (w 0x2cc05786c90d86 0x6cc6158c6f053a 0x2400c8017001e 0x92a00fc00f000e) (w 0x36c4db884508ea 0x100c2d182db05d6 0x78438e839707e6 0x3c38b82ad061e))) (q (q (w 0x11d406d4021802e 0x2401086c0804b 0x1c000800f0fee 0x224012822a8013) (w 0x1fdc15681b3004e 0x1c00f8009001e 0xb341a340098002 0x10c415882b50622)) (q (w 0x5c2868397087e 0xb7c0058920803f 0x2e0b882ad0052 0xb6c067821f0d31) (w 0x8ec22783f713a6 0x2e0058171055a 0x1054040821b0799 0xd1411d835f083a)))))) (q (q (q (q (q (w 0x5c021856f068e 0x105421289b28043 0xd1c2d18345083a 0x5a425940258476) (w 0xf4c3994027889e 0x784012802708ea 0xab400580210e5a 0x2e00b800f02e2)) (q (w 0x2c18486a500e1 0x2e0008009000e 0x10c2b7801f038d 0x132010c0170396) (w 0x1c004800b02e2 0x24a000c1190002 0x4c3a94007809e 0x1d82004c0010e2e))) (q (q (w 0x2e00087250026 0x26a012c00102ad 0x41ce80250026 0xe0c1be8010804b) (w 0x1434371804501fe 0x400b800f0012 0x7ec50980a28023 0x27d41308b190036)) (q (w 0xfcc24183d10cea 0x3fc1cb83d30706 0x4c58086dd008a 0x2428680230022) (w 0x16c4012800f0312 0x260008017073a 0x2c03e807b0e29 0x46000839d0012)))) (q (q (q (w 0x4400989c50265 0x41ce80090016 0x44ad80410013 0x6e4e287b28023) (w 0xe74004895b0022 0x1a445140118002 0x5dc35b402595ea 0xa40124027984a)) (q (w 0x1f43b080258012 0x12201cc0010022 0x4022850d071e 0x24033823b002e) (w 0x1b8c1ce800f0ea6 0x1cea01cc0010072 0xfe000839d0272 0x9401f82cf004d))) (q (q (w 0x1f40048af50052 0x4601c8011001e 0x1d0457588d50ea9 0x271417e80c901aa) (w 0x11ac3ec88a311ba 0x2400080171246 0xe41ce800f0022 0x6c1ce40118002)) (q (w 0x2401c80110002 0x2bec074873e8013 0x1cac004871505d2 0x5c00086c714fa) (w 0x4403380488023 0x1d641cb803b06fa 0x1b1c00781890ea6 0x401186e30476))))) (q (q (q (q (w 0xc3fd4011802e 0xb6c15740038002 0x2e00586d68037 0x96043802b011d) (w 0x21435e81610d9d 0x29fc36080050d92 0x2d403740058022 0xcc14886dd0ff6)) (q (w 0x440a787cf0012 0x1c4a002c0050016 0xba42db801901d2 0x1c741cb80230126) (w 0x3c072813f0e2e 0xc443ec80050012 0x44009803d11ba 0x14da009c001002e))) (q (q (w 0x24c199813707b6 0xe5c01287d90d7a 0x1fdc364850d0d9e 0x14004800f01ca) (w 0x4e00b80130d82 0x1400983050015 0x2e05b80058012 0x2ac301863101ad)) (q (w 0x297c155812701de 0x20c02284471456 0x29fc22480050de6 0x5741b188e1047e) (w 0x400b80110a1a 0x5741b1831103ee 0xde453f800b0ee2 0x2c52005c011000a)))) (q (q (q (w 0x141bc86d7121a 0x8cc608400b8016 0x1d02009c74f0e76 0x9f404940198776) (w 0x1f643a38729072e 0x18a012c0170a1a 0x11ac399802791aa 0x9442c81150f8a)) (q (w 0x19c46582fd0032 0x1405b88dd0fb2 0x1200cc0170022 0x714278402585fa) (w 0x180c235860b0a22 0x1e4442c80c70116 0x1d043b48a5f04c2 0x8fc3ec80090dca))) (q (q (w 0x440aa836911ba 0x9a004c017087a 0x1bac42c87c508d6 0x9e00b87d90dc2) (w 0xb9c31882ab01ad 0x3bc09386030156 0x114130826302b6 0x94004802714be)) (q (w 0x237411f8019087a 0x19c008815506d2 0x5c00280b70fee 0x232c17e80128013) (w 0x243c980670022 0xec2009c00506f2 0x9844f18383015a 0xe5c286836913c2))))))) (q (q (q (q (q (w 0x943a78017008a 0x1dc43c980130de6 0x2dc3fb83790012 0x440058155000a) (w 0x24c01280148013 0x143436783970fb2 0x23400280b70d92 0x1600b80090016)) (q (w 0x2600080230dc5 0x24411f80cd0fc5 0x5744f98369093a 0x1ec2005c00908d2) (w 0x2743b44011801e 0x5c00284450876 0x2e005843b0dd6 0x3e424a83970295))) (q (q (w 0x4dc33e840507b6 0x242c19985cd157a 0x1c543a9846912b6 0x4e00080170a1e) (w 0x3c0098bff0e2d 0x4d4018805c802b 0x3e42d485b30212 0xd8c5758b7b0fc6)) (q (w 0x4c00a815d1216 0x5c005850f001e 0x29404b40138022 0x1416e80c0802b) (w 0x4c00080348033 0xbf40b78728804b 0x172454685b30172 0x11a448689231122)))) (q (q (q (w 0x5c009800b004a 0x8c379400b800a 0x1d8401680028027 0xe000800b0e2a) (w 0x1b72009c00b0025 0x382012c013012a 0xa24201808f0162 0x11742388011093a)) (q (w 0x9402d8301005a 0x8dc001815d0026 0xd8a008c0010016 0x1c9401983010186) (w 0xc005815d0022 0x2b3c3c940138002 0x1dc41e581350262 0x9600b815d0016))) (q (q (w 0x117424b81350795 0x97c3d8802500b6 0x574009836906c6 0xe0018011001e) (w 0x1cea008c0190de5 0x2e417e80138142 0x1400b800b0006 0xc05e800b0022)) (q (w 0xe0018379000a 0x14001844f01a5 0x16c424080928017 0x1b41e984750036) (w 0xe5c001844f0852 0x40a008c005002e 0x248c4df801b81ca 0x1d64008845d08da))))) (q (q (q (q (w 0x24287800f0ea6 0x5c00080030ec2 0x2212012c00300fa 0x16b439f84f303ea) (w 0x1d641cb829d0faa 0x143c38a800f0ea6 0x2a945d280a90012 0x140008017004a)) (q (w 0xf6c07e829a8013 0x22443ec80af11aa 0x4422e87e71232 0x1bac00b8397087e) (w 0x1b74379843d0dca 0x1f400b800f0046 0xb8400540118006 0x163c25c400b8002))) (q (q (w 0x14410f85bb0b1a 0x70c001844f006e 0x34036800b000a 0x7ac22780770852) (w 0x14001800f0022 0x1c4c1b887108017 0x2bac5c3889102de 0x2d4c29780e505b6)) (q (w 0x440048327136e 0x5c001846d08ba 0x12c0c5806e801b 0x3e006835308ba) (w 0x3c38c801b1419 0x24005846d001a 0xc03e80110006 0x2ec00a88308013)))) (q (q (q (w 0x5a005c0050012 0x62c04b4007800e 0x24054800b0546 0x2f400c80c88013) (w 0x1cfa005c0050012 0x2e417e872b005e 0x1400080170012 0x1f6404f40018016)) (q (w 0x4c41088a31246 0x2405c82fd0836 0x1400b80010016 0x1d0400f87468003) (w 0x5c0e5802f0392 0x1cb45378006801b 0x143c07287d9001a 0x7417e80b90016))) (q (w 0x5c00080030012 0x3940104007800a 0x74003807f036a 0x400580090006) (w 0x1807d000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h14 h22 h28 h30 h33 h56 h58 h59 h60 h64 h73 h94 h105 h107 h109 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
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
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have good : Claims4 f s2471449 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1004,(R u101 (R u71 Z2000 71) 101),(R u120 Z3310 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 Z1227 120),Z2394,Z3756⟩,⟨Z590,(R u94 Z1535 94),(R Z2645 u123 123),(R Z4006 u22 22)⟩,⟨(R u1 Z823 1),Z1728,(R u120 Z2841 120),Z4122⟩⟩,⟨⟨(R u65 Z64 65),Z1058,(R u106 (R u105 Z2144 105) 106),Z3380⟩,⟨Z386,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2465,(R Z3902 u22 22)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1562,(R u120 Z2680 120),Z4028⟩,⟨Z892,(R (R Z1817 u97 97) u107 107),(R u120 Z2908 120),Z4156⟩⟩,⟨⟨Z159,(R u7 Z1139 7),Z2232,Z3495⟩,⟨(R (R Z487 u73 73) u78 78),(R Z1388 u89 89),(R u57 Z2499 57),Z3942⟩,⟨(R u71 Z749 71),Z1584,(R u101 Z2742 101),Z4053⟩,⟨Z917,(R u37 Z1875 37),Z3158,Z917⟩⟩,⟨⟨Z189,Z1199,(R u14 Z2333 14),Z3641⟩,⟨Z547,(R Z1442 u124 124),(R (R Z2591 u113 113) u122 122),Z3983⟩,⟨Z776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2793 120),Z4077⟩,⟨Z958,(R u101 Z1932 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1017,Z2029,Z3319⟩,⟨(R u7 Z340 7),(R u57 Z1244 57),Z2408,Z3816⟩,⟨Z596,(R u94 Z1544 94),Z2650,(R Z4011 u22 22)⟩,⟨(R (R Z859 u89 89) u113 113),Z1750,(R u120 Z2886 120),Z4130⟩⟩,⟨⟨(R u65 Z69 65),(R Z1075 u69 69),(R (R u106 Z2169 106) u122 122),Z3386⟩,⟨Z440,(R (R Z1338 u89 89) u122 122),Z2470,Z3910⟩,⟨(R u7 Z714 7),Z1566,Z2689,Z4034⟩,⟨Z899,Z1825,(R u57 Z2923 57),Z4167⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1149 7),(R u60 Z2242 60),Z3506⟩,⟨Z499,(R Z1392 u123 123),Z2547,Z3948⟩,⟨(R u14 Z761 14),Z1589,Z2770,Z4058⟩,⟨Z924,(R u101 Z1892 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z924⟩⟩,⟨⟨Z289,(R u120 Z1212 120),(R u14 Z2345 14),Z3651⟩,⟨(R (R Z567 u28 28) u140 140),(R Z1446 u124 124),Z2604,Z3989⟩,⟨Z791,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2797,(R Z4106 u107 107)⟩,⟨Z969,(R u101 Z1937 101),(R (R Z3260 u123 123) u125 125),Z969⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1021,Z2048,Z3325⟩,⟨(R u7 Z344 7),(R u57 Z1251 57),Z2435,Z3823⟩,⟨(R Z625 u5 5),Z1553,Z2657,Z4017⟩,⟨Z873,(R u106 Z1756 106),(R u120 Z2892 120),(R Z4142 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u94 Z1116 94),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3425⟩,⟨(R u14 Z451 14),Z1355,Z2483,(R Z3924 u107 107)⟩,⟨(R u7 Z722 7),Z1572,(R u37 Z2703 37),Z4040⟩,⟨Z904,(R Z1843 u164 164),(R u57 Z3106 57),Z904⟩⟩,⟨⟨Z180,(R u71 Z1169 71),(R u106 Z2264 106),Z3547⟩,⟨Z512,Z1423,Z2560,Z3953⟩,⟨Z768,Z1594,(R u120 Z2781 120),Z4064⟩,⟨(R Z938 u3 3),(R u37 Z1906 37),(R (R Z3205 u122 122) u125 125),(R Z938 u3 3)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1219,(R u106 Z2372 106),Z3668⟩,⟨(R (R Z572 u28 28) u140 140),(R (R Z1472 u30 30) u157 157),(R (R Z2616 u59 59) u179 179),Z3994⟩,⟨Z803,(R u94 Z1636 94),Z2817,Z4112⟩,⟨Z982,Z1958,Z3293,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1050,(R u120 Z2054 120),Z3352⟩,⟨(R u71 Z367 71),Z1296,(R (R Z2459 u64 64) u176 176),Z3866⟩,⟨(R u14 Z665 14),Z1557,(R u120 Z2674 120),Z4023⟩,⟨Z884,(R (R Z1787 u3 3) u33 33),(R u120 Z2902 120),Z4148⟩⟩,⟨⟨Z141,Z1129,Z2228,Z3446⟩,⟨Z480,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2487,Z3936⟩,⟨(R u71 Z739 71),Z1580,(R u37 Z2712 37),Z4045⟩,⟨Z908,Z1867,(R u57 Z3116 57),Z908⟩⟩,⟨⟨Z185,(R u71 Z1175 71),(R u37 Z2285 37),Z3610⟩,⟨Z525,Z1431,(R (R Z2567 u58 58) u178 178),Z3959⟩,⟨(R u14 Z772 14),Z1600,Z2788,(R Z4071 u107 107)⟩,⟨Z948,(R u37 Z1910 37),Z3231,Z948⟩⟩,⟨⟨(R u71 Z322 71),(R u120 Z1223 120),Z2385,Z3691⟩,⟨Z579,(R u94 Z1528 94),(R (R Z2641 u113 113) u123 123),(R Z4000 u22 22)⟩,⟨Z811,(R u94 Z1647 94),(R u120 Z2833 120),Z4118⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z3300,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1007,Z2011,(R Z3313 u124 124)⟩,⟨Z334,(R u120 Z1228 120),Z2401,Z3757⟩,⟨Z593,(R u94 Z1537 94),(R (R Z2646 u113 113) u123 123),(R Z4007 u22 22)⟩,⟨(R u65 Z840 65),(R (R Z1734 u33 33) u42 42),Z2843,Z4123⟩⟩,⟨⟨(R u65 Z65 65),Z1067,(R u106 (R u105 Z2148 105) 106),Z3382⟩,⟨(R u1 Z389 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2466,Z3904⟩,⟨(R u7 Z707 7),Z1563,Z2683,Z4029⟩,⟨Z894,Z1818,(R u120 Z2909 120),Z4157⟩⟩,⟨⟨Z160,(R u7 Z1145 7),(R u60 Z2233 60),Z3500⟩,⟨Z493,(R (R Z1389 u89 89) u123 123),(R u57 Z2503 57),Z3943⟩,⟨(R u71 Z751 71),Z1585,(R (R Z2748 u113 113) u125 125),Z4054⟩,⟨Z919,(R u37 Z1885 37),Z3166,Z919⟩⟩,⟨⟨Z190,(R (R Z1205 u22 22) u56 56),(R u14 Z2339 14),Z3644⟩,⟨Z548,(R Z1443 u124 124),(R (R Z2592 u113 113) u122 122),Z3984⟩,⟨Z777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2794 120),Z4078⟩,⟨Z964,(R u101 Z1933 101),Z3257,Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,(R Z2034 u56 56),Z3321⟩,⟨(R u7 Z341 7),(R u57 Z1245 57),Z2418,Z3817⟩,⟨Z597,(R u94 (R Z1547 u78 78) 94),Z2651,(R Z4012 u22 22)⟩,⟨Z864,(R u106 Z1752 106),(R u120 Z2889 120),Z4131⟩⟩,⟨⟨(R u65 Z70 65),(R u94 Z1104 94),Z2188,Z3388⟩,⟨(R u14 Z441 14),Z1341,Z2471,Z3916⟩,⟨(R u7 Z716 7),Z1568,(R u120 Z2692 120),Z4035⟩,⟨Z901,(R Z1839 u164 164),(R u57 Z2925 57),Z901⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1161 71),(R u60 Z2243 60),Z3519⟩,⟨Z500,(R (R Z1393 u89 89) u123 123),Z2548,Z3949⟩,⟨(R u14 Z762 14),Z1590,(R (R Z2776 u22 22) u56 56),Z4059⟩,⟨Z926,(R u101 Z1896 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z926⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1213,(R u14 Z2349 14),Z3661⟩,⟨(R (R Z569 u28 28) u140 140),Z1447,Z2606,(R Z3991 u107 107)⟩,⟨Z794,(R u94 Z1633 94),Z2798,Z4107⟩,⟨Z970,(R u101 Z1938 101),(R Z3262 u123 123),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1022,(R u120 Z2049 120),Z3327⟩,⟨(R u71 Z362 71),(R u57 Z1253 57),Z2439,Z3824⟩,⟨(R (R (R (R Z647 u69 69) u73 73) u78 78) u109 109),Z1554,(R u60 Z2661 60),Z4018⟩,⟨Z878,(R u106 Z1758 106),(R u120 Z2893 120),(R Z4145 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u94 Z1120 94),(R (R Z2195 u59 59) u171 171),Z3427⟩,⟨(R u14 Z452 14),Z1358,Z2484,Z3926⟩,⟨(R u7 Z723 7),Z1574,(R u37 Z2706 37),(R Z4042 u107 107)⟩,⟨Z905,(R Z1844 u164 164),(R u57 Z3110 57),Z905⟩⟩,⟨⟨Z181,(R u71 Z1171 71),Z2267,Z3550⟩,⟨(R Z514 u3 3),Z1425,(R (R Z2562 u58 58) u178 178),Z3954⟩,⟨(R u14 Z769 14),Z1595,(R u120 Z2783 120),Z4067⟩,⟨(R Z940 u3 3),(R u37 Z1907 37),Z3211,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z319 71),Z1220,(R (R Z2379 u78 78) u109 109),Z3670⟩,⟨Z574,(R u94 Z1475 94),(R (R Z2618 u59 59) u179 179),Z3997⟩,⟨Z804,Z1641,Z2824,Z4113⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),Z3294,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1053,(R u120 Z2056 120),Z3353⟩,⟨(R u71 Z368 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2460 u64 64) u176 176),Z3868⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1558,Z2676,Z4024⟩,⟨(R Z887 u22 22),(R (R Z1788 u3 3) u33 33),(R u120 Z2904 120),Z4151⟩⟩,⟨⟨Z155,(R u7 Z1132 7),(R u60 Z2229 60),Z3449⟩,⟨(R u106 Z481 106),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2490 57),Z3938⟩,⟨(R u71 Z740 71),Z1581,(R u37 Z2714 37),Z4048⟩,⟨Z909,Z1868,(R u57 Z3117 57),Z909⟩⟩,⟨⟨Z186,Z1177,(R u37 Z2291 37),Z3613⟩,⟨(R (R Z541 u73 73) u107 107),Z1432,(R (R Z2588 u113 113) u122 122),(R Z3980 u22 22)⟩,⟨(R u14 Z773 14),Z1603,(R u120 Z2790 120),Z4072⟩,⟨Z950,(R u37 Z1911 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z950⟩⟩,⟨⟨(R u71 Z327 71),(R u120 Z1224 120),Z2388,Z3752⟩,⟨Z581,(R u94 Z1530 94),(R (R Z2642 u113 113) u123 123),(R Z4001 u22 22)⟩,⟨(R u1 Z814 1),Z1657,(R u120 Z2834 120),Z4119⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u120 Z3304 120),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1009,Z2022,Z3317⟩,⟨(R u7 Z337 7),(R u57 Z1239 57),Z2404,Z3811⟩,⟨Z594,(R u94 Z1539 94),Z2647,(R (R Z4009 u22 22) u107 107)⟩,⟨(R u65 Z843 65),(R (R Z1737 u33 33) u42 42),Z2847,Z4128⟩⟩,⟨⟨(R u65 Z66 65),(R Z1070 u69 69),(R u106 (R u105 Z2152 105) 106),Z3384⟩,⟨(R u1 Z392 1),(R u94 Z1325 94),Z2467,Z3906⟩,⟨(R u7 Z710 7),Z1564,(R u120 Z2685 120),Z4032⟩,⟨Z895,Z1819,(R u120 Z2910 120),Z4160⟩⟩,⟨⟨Z161,(R u7 Z1146 7),(R u60 Z2240 60),Z3501⟩,⟨Z496,(R (R Z1390 u89 89) u123 123),Z2541,Z3944⟩,⟨Z758,Z1586,Z2753,Z4055⟩,⟨Z921,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z921⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R (R Z1206 u22 22) u56 56),Z2343,Z3645⟩,⟨Z553,(R Z1444 u124 124),(R Z2593 u122 122),Z3987⟩,⟨Z778,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u120 Z2795 120),Z4103⟩,⟨Z966,(R u101 Z1934 101),(R (R Z3258 u123 123) u125 125),Z966⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1019,(R Z2035 u56 56),Z3322⟩,⟨(R u7 Z342 7),(R u57 Z1248 57),(R (R Z2430 u107 107) u109 109),Z3820⟩,⟨Z598,(R u94 (R Z1550 u78 78) 94),(R u60 Z2655 60),(R Z4015 u22 22)⟩,⟨Z866,(R u106 Z1753 106),(R u120 Z2890 120),(R Z4140 u107 107)⟩⟩,⟨⟨(R u65 Z71 65),(R u94 Z1111 94),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3390⟩,⟨Z443,Z1352,Z2475,Z3919⟩,⟨(R u7 Z719 7),Z1569,(R Z2697 u124 124),Z4038⟩,⟨Z902,(R Z1841 u164 164),(R u57 Z2927 57),Z902⟩⟩,⟨⟨Z178,(R u71 Z1163 71),(R u106 Z2260 106),Z3524⟩,⟨Z503,Z1421,Z2551,Z3950⟩,⟨Z764,Z1591,(R (R Z2777 u22 22) u56 56),Z4060⟩,⟨Z932,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z932⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u120 Z1215 120),(R u106 Z2366 106),Z3663⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1469 u30 30) u157 157),Z2613,Z3992⟩,⟨Z801,(R u94 Z1634 94),Z2799,Z4108⟩,⟨Z971,(R u101 Z1939 101),(R (R Z3263 u123 123) u125 125),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1023,(R u120 Z2051 120),Z3328⟩,⟨(R u71 Z365 71),(R u57 Z1254 57),(R (R Z2456 u64 64) u176 176),Z3825⟩,⟨(R u14 Z656 14),Z1555,(R u60 Z2662 60),Z4019⟩,⟨Z879,Z1765,(R u120 Z2896 120),(R Z4146 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u94 Z1122 94),(R (R (R Z2196 u41 41) u59 59) u171 171),Z3430⟩,⟨Z454,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2485,Z3928⟩,⟨(R u7 Z725 7),Z1577,(R u37 Z2708 37),Z4043⟩,⟨Z906,Z1865,(R u57 Z3111 57),Z906⟩⟩,⟨⟨Z182,(R u71 Z1172 71),(R (R Z2274 u107 107) u124 124),Z3608⟩,⟨(R Z515 u3 3),Z1426,(R (R Z2563 u58 58) u178 178),Z3955⟩,⟨(R u14 Z770 14),Z1597,Z2784,Z4068⟩,⟨Z945,(R u37 Z1908 37),Z3225,Z945⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1221 120),Z2382,Z3689⟩,⟨Z576,(R (R Z1499 u89 89) u125 125),(R (R Z2619 u59 59) u179 179),Z3998⟩,⟨(R Z805 u78 78),(R u94 Z1644 94),(R Z2829 u56 56),(R Z4116 u107 107)⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u120 Z3298 120),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1054,(R u120 Z2057 120),Z3372⟩,⟨(R u71 Z369 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2461 u64 64) u176 176),Z3896⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1559,Z2677,(R Z4026 u107 107)⟩,⟨(R Z889 u22 22),(R (R Z1791 u3 3) u33 33),(R u120 Z2906 120),Z4152⟩⟩,⟨⟨Z157,(R u7 Z1135 7),Z2230,Z3488⟩,⟨(R u106 Z482 106),Z1372,(R u57 Z2493 57),Z3940⟩,⟨(R u71 Z742 71),Z1582,(R u37 Z2716 37),Z4049⟩,⟨Z910,Z1869,(R u57 Z3118 57),Z910⟩⟩,⟨⟨Z187,Z1182,Z2329,Z3632⟩,⟨(R (R Z545 u73 73) u107 107),Z1434,(R (R Z2589 u113 113) u122 122),Z3981⟩,⟨(R u14 Z774 14),Z1606,(R u120 Z2791 120),Z4073⟩,⟨Z952,(R u37 Z1913 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z952⟩⟩,⟨⟨(R u71 Z328 71),Z1225,Z2389,Z3753⟩,⟨Z582,(R u94 Z1531 94),(R Z2643 u113 113),(R Z4002 u22 22)⟩,⟨(R u1 Z817 1),Z1712,(R u120 Z2837 120),Z4120⟩,⟨Z1000,(R u101 (R u71 Z1997 71) 101),(R u120 Z3305 120),Z1000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1016,Z2026,Z3318⟩,⟨(R u7 Z339 7),(R u57 Z1242 57),Z2406,Z3813⟩,⟨Z595,(R u94 Z1541 94),(R u60 Z2649 60),(R Z4010 u22 22)⟩,⟨(R u65 Z849 65),(R u106 Z1749 106),Z2858,Z4129⟩⟩,⟨⟨(R u65 Z68 65),(R Z1072 u69 69),(R u106 Z2161 106),Z3385⟩,⟨(R u1 Z401 1),(R u94 Z1326 94),Z2469,Z3908⟩,⟨(R u7 Z713 7),Z1565,(R u120 Z2686 120),Z4033⟩,⟨Z897,Z1822,(R u120 Z2911 120),Z4161⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1148 7),Z2241,Z3505⟩,⟨Z497,(R (R Z1391 u89 89) u123 123),Z2542,Z3945⟩,⟨(R u14 Z759 14),Z1588,Z2758,(R Z4057 u107 107)⟩,⟨Z922,(R u101 Z1889 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z922⟩⟩,⟨⟨Z285,Z1209,(R u14 Z2344 14),Z3647⟩,⟨Z559,(R Z1445 u124 124),Z2594,Z3988⟩,⟨Z790,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2796,Z4104⟩,⟨Z968,(R u101 Z1936 101),(R (R Z3259 u123 123) u125 125),Z968⟩⟩⟩,⟨⟨⟨Z35,Z1020,(R Z2036 u56 56),Z3323⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),(R (R Z2434 u107 107) u109 109),Z3821⟩,⟨(R u14 Z605 14),(R u94 (R Z1552 u78 78) 94),(R u60 Z2656 60),(R Z4016 u22 22)⟩,⟨Z868,(R u106 Z1755 106),(R u120 Z2891 120),(R Z4141 u107 107)⟩⟩,⟨⟨Z87,(R u94 Z1113 94),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3424⟩,⟨(R u14 Z446 14),Z1353,Z2482,Z3920⟩,⟨(R u7 Z720 7),Z1571,Z2700,Z4039⟩,⟨Z903,(R Z1842 u164 164),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z903⟩⟩,⟨⟨Z179,(R u71 Z1167 71),(R u106 Z2262 106),Z3545⟩,⟨Z509,Z1422,Z2554,(R Z3952 u107 107)⟩,⟨Z765,Z1592,(R u120 Z2780 120),Z4063⟩,⟨Z935,Z1905,(R u94 Z3200 94),Z935⟩⟩,⟨⟨(R u7 Z304 7),(R u120 Z1217 120),(R u106 Z2367 106),Z3665⟩,⟨(R (R Z571 u28 28) u140 140),(R (R Z1470 u30 30) u157 157),(R (R Z2615 u59 59) u179 179),Z3993⟩,⟨Z802,(R u94 Z1635 94),Z2806,Z4109⟩,⟨Z976,Z1957,(R u120 Z3292 120),Z976⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1046 u5 5) u22 22),(R u120 Z2053 120),Z3351⟩,⟨(R u71 Z366 71),Z1288,(R (R Z2458 u64 64) u176 176),Z3854⟩,⟨(R u14 Z659 14),Z1556,(R u60 Z2667 60),Z4022⟩,⟨Z880,Z1773,(R u120 Z2897 120),Z4147⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1125,Z2223,Z3445⟩,⟨(R u14 Z457 14),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2486,Z3930⟩,⟨(R u71 Z736 71),Z1579,(R u37 Z2710 37),Z4044⟩,⟨Z907,Z1866,(R u57 Z3112 57),Z907⟩⟩,⟨⟨Z184,(R u71 Z1174 71),(R u37 Z2278 37),Z3609⟩,⟨(R Z519 u3 3),Z1428,(R (R Z2565 u58 58) u178 178),Z3958⟩,⟨(R u14 Z771 14),Z1598,Z2786,Z4069⟩,⟨Z947,(R u37 Z1909 37),Z3226,Z947⟩⟩,⟨⟨(R u71 Z321 71),Z1222,Z2383,Z3690⟩,⟨Z577,(R u94 Z1527 94),(R (R Z2620 u59 59) u179 179),(R Z3999 u22 22)⟩,⟨(R Z808 u78 78),(R u94 Z1646 94),(R Z2830 u56 56),(R Z4117 u107 107)⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u120 Z3299 120),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1056,Z2059,Z3373⟩,⟨(R u71 Z370 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2463,Z3900⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1560,(R u120 Z2679 120),Z4027⟩,⟨Z891,(R (R Z1813 u97 97) u107 107),(R u120 Z2907 120),Z4153⟩⟩,⟨⟨Z158,(R u7 Z1137 7),(R u60 Z2231 60),Z3489⟩,⟨(R u106 Z486 106),Z1384,(R u57 Z2497 57),(R Z3941 u22 22)⟩,⟨(R u71 Z748 71),Z1583,(R u101 Z2729 101),Z4050⟩,⟨Z913,Z1870,(R u57 Z3123 57),Z913⟩⟩,⟨⟨Z188,Z1187,Z2332,Z3635⟩,⟨Z546,Z1437,(R Z2590 u113 113),Z3982⟩,⟨Z775,Z1614,(R u120 Z2792 120),Z4074⟩,⟨Z954,(R u37 Z1915 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z954⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1226 120),Z2392,Z3754⟩,⟨Z587,(R u94 Z1533 94),(R (R Z2644 u113 113) u123 123),(R Z4005 u22 22)⟩,⟨(R u1 Z821 1),Z1724,(R u120 Z2839 120),Z4121⟩,⟨Z1002,(R u101 (R u71 Z1999 71) 101),Z3306,Z1002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
