import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 132504104607919) (lf 105785658223678075989245982) (lf 3473749)) (node (lf 1543675923) (lf 69823216705567) (lf 8389501005) (lf 3408255)) (node (lf 10805829787) (lf 12175328519692063703106) (lf 208915598884972) (lf 13892911144)) (node (lf 127005875314855) (lf 12618104419007622332438) (lf 3490073) (lf 12885549120))) (node (node (lf 581639) (lf 1482805) (lf 1585320401457250336) (lf 3440993)) (node (lf 3556941829) (lf 140200551833759) (lf 69826572574767) (lf 12483354682)) (node (lf 4362346521) (lf 7315496973) (lf 14093884496544902529118) (lf 14228488276)) (node (lf 792726454291169416) (lf 1794139) (lf 3506473) (lf 16912449603))) (node (node (lf 92919001391241) (lf 12282282134) (lf 195720318058532) (lf 3539303)) (node (lf 18143619768329) (lf 106115624304800) (lf 62129856716849) (lf 15436144742)) (node (lf 1008911880453079192) (lf 62127843418185) (lf 3252619) (lf 123157382692916)) (node (lf 8707709976289488486540) (lf 6241869909) (lf 3326271) (lf 15034081376))) (node (node (lf 1695903) (lf 103916399665325) (lf 7449976939) (lf 3391859)) (node (lf 14631026843) (lf 98531217785703672605851654) (lf 1666398940255895602) (lf 13892780056)) (node (lf 29139809902597) (lf 102157552558725185994768402) (lf 3195149) (lf 16912924796)) (node (lf 16040452263) (lf 139103053717709) (lf 3457353) (lf 126458199326806)))) (node (node (node (lf 1409359877) (lf 106114751766673) (lf 140202699612375) (lf 3408215)) (node (lf 5570256915) (lf 106115691405487) (lf 139104127639725) (lf 3539327)) (node (lf 12819095707) (lf 1794255) (lf 208915598770268) (lf 126455112319016)) (node (lf 8486322024707295297670) (lf 1761493) (lf 3391773) (lf 123158187999296))) (node (node (lf 1630343) (lf 1387137825643986964) (lf 15101321377) (lf 3539297)) (node (lf 14228324501) (lf 1581121) (lf 110620845065368920025317422) (lf 13422362631)) (node (lf 6510092321) (lf 15906480269) (lf 14093884494345342271550) (lf 16107536496)) (node (lf 96218878664867) (lf 6376087579) (lf 3211569) (lf 116561655005256))) (node (node (lf 1207006482650996740) (lf 34638576050203) (lf 1612353544697462822) (lf 3211631)) (node (lf 1261025489527685128) (lf 581699) (lf 1657386792661942320) (lf 16912539772)) (node (lf 2885984291) (lf 62127843385361) (lf 3350935) (lf 139650057355316)) (node (lf 7449485359) (lf 6510321749) (lf 3440961) (lf 16107823216))) (node (node (lf 1140957193) (lf 139101174472885) (lf 16040960235) (lf 3449251)) (node (lf 1279072873855795212) (lf 44535120453701) (lf 8523849851) (lf 126454038577176)) (node (lf 95119098552483) (lf 1531274456545771588) (lf 3211535) (lf 109963645616186)) (node (lf 62125695688745) (lf 1135028616763703500) (lf 3195211) (lf 126458870415456)))) (node (node (node (lf 4630618117) (lf 132504104607889) (lf 53332690051153) (lf 3539287)) (node (lf 3556941843) (lf 106115691372703) (lf 139104127393965) (lf 11275395112)) (node (lf 14966841503) (lf 5436448837) (lf 16980345020) (lf 12081004596)) (node (lf 26940786647049) (lf 1761433) (lf 3522851) (lf 139650862661696))) (node (node (lf 40133852209157) (lf 12617949348) (lf 1892515) (lf 3457381)) (node (lf 47830836371475) (lf 175926223028256) (lf 140203907735727) (lf 1695879)) (node (lf 53330676293649) (lf 778319) (lf 17114579134) (lf 102266661453876)) (node (lf 130303739125925) (lf 14832853147) (lf 3391797) (lf 131954818023496))) (node (node (lf 385031) (lf 105016045559963) (lf 1892553) (lf 3375473)) (node (lf 10805780631) (lf 5704851525) (lf 16175194289) (lf 11543969816)) (node (lf 1351843) (lf 132506252353681) (lf 3514795) (lf 13423263816)) (node (lf 7449600047) (lf 68725718556749) (lf 3547567) (lf 17047347326))) (node (node (lf 5435957257) (lf 1135012671898730668) (lf 16040943787) (lf 3391869)) (node (lf 4228128799) (lf 1477224663142154308) (lf 8523833451) (lf 11544100904)) (node (lf 98967322140834) (lf 1531274456545656852) (lf 3326223) (lf 117660227125306)) (node (lf 62125695639569) (lf 69825498701915) (lf 3178833) (lf 131956831289446)))) (node (node (node (lf 1105927) (lf 3557187619) (lf 1585320401457348688) (lf 3318163)) (node (lf 5704458261) (lf 105015911309487) (lf 62129856929895) (lf 12080701492)) (node (lf 35736342749209) (lf 6241755205) (lf 2089087) (lf 1409091)) (node (lf 1333088032240467976) (lf 1843401) (lf 3375401) (lf 14362001475))) (node (node (lf 40134926082057) (lf 105015642742935) (lf 23891640388) (lf 3408231)) (node (lf 118209782210711) (lf 106115691421873) (lf 8855513644349823500462) (lf 14362402902)) (node (lf 123708011454617) (lf 1827023) (lf 3187075) (lf 12080242740)) (node (lf 130304812884109) (lf 53332555817045) (lf 3522869) (lf 14228774996))) (node (node (lf 1302673) (lf 104466155389082) (lf 1974441) (lf 3482023)) (node (lf 3959676955) (lf 97926090784102505085681668) (lf 974899) (lf 105563317338136)) (node (lf 1351717) (lf 6107603027) (lf 3211529) (lf 14362787926)) (node (lf 11745452199) (lf 139103322218715) (lf 3342663) (lf 131955623329876))) (node (node (lf 10805715085) (lf 69823350956091) (lf 8389501035) (lf 3506557)) (node (lf 6375596059) (lf 1646789) (lf 8255135803) (lf 105564391079976)) (node (lf 10846892702916925472774) (lf 65427317907479) (lf 3375385) (lf 138550948364346)) (node (lf 11216124835161333678096) (lf 69825498701855) (lf 3227987) (lf 139654083887216))))) (node (node (node (node (lf 1335431) (lf 106114751766697) (lf 140202833862875) (lf 3490133)) (node (lf 1812111379) (lf 11732417495893935505438) (lf 13429788193594314408012) (lf 3441023)) (node (lf 10805829783) (lf 1695949) (lf 208915598884956) (lf 116559507521576)) (node (lf 127005875298467) (lf 12618104422856248573974) (lf 3522841) (lf 13893107776))) (node (node (lf 1122439) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3473761)) (node (lf 5704687637) (lf 7084410014100092207262) (lf 69826438324327) (lf 12885426183)) (node (lf 6509830169) (lf 14832771277) (lf 14093884496544902529086) (lf 14362706006)) (node (lf 1400875) (lf 8255152219) (lf 3522857) (lf 17046683715))) (node (node (lf 900812294115631238) (lf 104465886920854) (lf 1892455) (lf 3391851)) (node (lf 10330320810210796666888) (lf 106115624206496) (lf 1657386792662171728) (lf 16107044871)) (node (lf 1008911880453030032) (lf 62128917192781) (lf 3285391) (lf 126455917625396)) (node (lf 8707709976289488437388) (lf 8389369947) (lf 3350935) (lf 15435874383))) (node (node (lf 1695919) (lf 139100906021045) (lf 7315742763) (lf 3506547)) (node (lf 6241394709) (lf 98531217821735768159698950) (lf 8523800679) (lf 116558433779736)) (node (lf 3557105701) (lf 1744981) (lf 3244301) (lf 17047142526)) (node (lf 16040583343) (lf 1008927827197329612) (lf 3490121) (lf 131955757547606)))) (node (node (node (lf 2483101701) (lf 132504104607917) (lf 140202699579551) (lf 3424599)) (node (lf 1220629) (lf 106115691405471) (lf 139104396091597) (lf 10200743943)) (node (lf 14966579355) (lf 1925327) (lf 139104127525053) (lf 131952670539816)) (node (lf 1384489) (lf 15101255881) (lf 3440925) (lf 126456722931776))) (node (node (lf 1122313) (lf 1387137825643986964) (lf 15101304993) (lf 3375461)) (node (lf 1237015) (lf 35738356162593) (lf 110621361578709332567638062) (lf 13422878792)) (node (lf 35736342700049) (lf 1695823) (lf 115457101795695841518534718) (lf 16912842876)) (node (lf 102816082665643) (lf 6107586587) (lf 3309873) (lf 117661166649416))) (node (node (lf 13691388045) (lf 11585104751532957909034) (lf 1892519) (lf 3285391)) (node (lf 1261025489527668744) (lf 680003) (lf 1657386792527724592) (lf 17046683655)) (node (lf 10699336765825203077155) (lf 62128917192721) (lf 3416479) (lf 12483739706)) (node (lf 7449468971) (lf 68725987057741) (lf 3473729) (lf 16912449615))) (node (node (lf 5435957261) (lf 139101174472877) (lf 1941739) (lf 3187075)) (node (lf 1279072873453092876) (lf 40136939708425) (lf 8389615723) (lf 131951596797976)) (node (lf 99517145063587) (lf 1531274456545771540) (lf 3244303) (lf 12482895930)) (node (lf 62126769446959) (lf 1135030266232471756) (lf 3244363) (lf 131956428636256)))) (node (node (node (lf 2483200005) (lf 7084346957107568115856) (lf 53332690051105) (lf 3359067)) (node (lf 46732801122323) (lf 140200686117047) (lf 1135039063399416012) (lf 1409031)) (node (lf 1318945) (lf 6241787981) (lf 139104060407996) (lf 1491116)) (node (lf 10920688686960707141640) (lf 1843413) (lf 3211559) (lf 13422362691))) (node (node (lf 22541666230281) (lf 12617949332) (lf 1925283) (lf 3506533)) (node (lf 10256777031044682629126) (lf 1441187619047604256) (lf 140203773485287) (lf 14227767303)) (node (lf 106113677910169) (lf 909391) (lf 140203706269886) (lf 105565196386356)) (node (lf 130304812916909) (lf 14967070875) (lf 3424565) (lf 138551887888456))) (node (node (lf 647199) (lf 104466222637226) (lf 1892521) (lf 3408241)) (node (lf 10805780629) (lf 4899512325) (lf 1085498367919390896) (lf 98966247473176)) (node (lf 11476983971) (lf 8855446076609906966728) (lf 3547567) (lf 1491023)) (node (lf 11879702699) (lf 6241820749) (lf 3178821) (lf 117661971955796))) (node (node (lf 3288604689) (lf 1564735) (lf 1941613) (lf 3416479)) (node (lf 6375612447) (lf 1477220814650114056) (lf 8523833435) (lf 98967321215016)) (node (lf 1368103) (lf 14832803989) (lf 3211543) (lf 123157785346106)) (node (lf 62126769446929) (lf 53332690034719) (lf 3211601) (lf 138553901154406)))) (node (node (node (lf 73735) (lf 3557187603) (lf 12986944728738600452128) (lf 3342687)) (node (lf 29138736029701) (lf 140200551866551) (lf 69826572574827) (lf 1490951)) (node (lf 53328528793625) (lf 7315497029) (lf 69826975227967) (lf 13423181896)) (node (lf 1333091880732508168) (lf 1843353) (lf 3408169) (lf 15033172035))) (node (node (lf 79790579942186610048679940) (lf 104465886920854) (lf 23891640356) (lf 3424615)) (node (lf 963857191877664902) (lf 106115691421857) (lf 1974385) (lf 15033171975)) (node (lf 123708011454609) (lf 1958095) (lf 3195139) (lf 13893009460)) (node (lf 6936768500368374268044) (lf 68725987057755) (lf 3359035) (lf 14362001487))) (node (node (lf 1433745) (lf 106115557187765) (lf 1646761) (lf 3506545)) (node (lf 3959644179) (lf 13691846853) (lf 1007699) (lf 10201096216)) (node (lf 29139809902627) (lf 5704933395) (lf 3293449) (lf 15033876576)) (node (lf 12819226795) (lf 139103053766869) (lf 3375433) (lf 138552693194836))) (node (node (lf 10805715081) (lf 69823350956079) (lf 8389533805) (lf 3539325)) (node (lf 4228112407) (lf 647245) (lf 2072701) (lf 11274838056)) (node (lf 10847144907794593103878) (lf 65426780905495) (lf 3408153) (lf 139650460008506)) (node (lf 97318524526761) (lf 69825364451415) (lf 3375445) (lf 139654889193596))))) (node (node (node (node (lf 1327238) (lf 97318390276241) (lf 140202833862871) (lf 3539285)) (node (lf 3422724115) (lf 11732696719070832476190) (lf 139104396091627) (lf 3473791)) (node (lf 12819112095) (lf 1794253) (lf 1711436586065690716) (lf 117659019165736)) (node (lf 127005875364007) (lf 14967038103) (lf 3277083) (lf 116561118134336))) (node (node (lf 1237127) (lf 169328347856932) (lf 15101321437) (lf 3490145)) (node (lf 46732801122309) (lf 9371810785588751483038) (lf 69826438324271) (lf 12886007872)) (node (lf 4362346513) (lf 15906611405) (lf 14093884496544902398014) (lf 15033794656)) (node (lf 58827831861283) (lf 6241869851) (lf 3309867) (lf 13422420040))) (node (node (lf 900812294652502150) (lf 104465886920854) (lf 1612353545167495238) (lf 3441003)) (node (lf 1261025489527685140) (lf 106115489988768) (lf 1657386792662171696) (lf 16107233392)) (node (lf 1335331) (lf 62128917192777) (lf 3293443) (lf 131953475846196)) (node (lf 3288719399) (lf 53332555767885) (lf 3375425) (lf 15436734566))) (node (node (lf 927837191354318982) (lf 139100906021037) (lf 7449960491) (lf 3539315)) (node (lf 1279039888104259596) (lf 1035941177416278150) (lf 8523800663) (lf 117657945423896)) (node (lf 2751766533) (lf 46734814781461) (lf 3326221) (lf 105565599039546)) (node (lf 1450033) (lf 1135030266232520916) (lf 3539273) (lf 138552827412566)))) (node (node (node (lf 4630585349) (lf 106114751733905) (lf 8265145767599913156766) (lf 3473751)) (node (lf 29138736029715) (lf 140200686117051) (lf 139104396091565) (lf 10201653272)) (node (lf 12819095703) (lf 1925339) (lf 16980476124) (lf 138549740404776)) (node (lf 26940786663461) (lf 1843415) (lf 3490077) (lf 131954281152576))) (node (node (lf 13745036271621) (lf 169328347742228) (lf 1013431976714698912) (lf 3391845)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 140203907735787) (lf 1695751)) (node (lf 53328528744465) (lf 663631) (lf 17114710238) (lf 17047060606)) (node (lf 102815948431523) (lf 104576584825608357357961242) (lf 3326257) (lf 123158724870216))) (node (node (lf 139271) (lf 11585104751532957909018) (lf 16040911015) (lf 3309935)) (node (lf 10268893333) (lf 46734412161093) (lf 16175194349) (lf 17046757502)) (node (lf 11208532131) (lf 101553901283135817486237712) (lf 3449251) (lf 12886392896)) (node (lf 4228243495) (lf 6510321741) (lf 3506497) (lf 16913129596))) (node (node (lf 2214731785) (lf 139100905971885) (lf 15906726059) (lf 3219847)) (node (lf 1279072873855746060) (lf 44535120453641) (lf 8389615707) (lf 138548666662936)) (node (lf 99517413499043) (lf 1531270608053633044) (lf 3260687) (lf 13893058618)) (node (lf 35737416572945) (lf 1826911) (lf 3260747) (lf 138553498501216)))) (node (node (node (lf 4630683653) (lf 8855234388183685070992) (lf 53332689952801) (lf 3211615)) (node (lf 1677893637) (lf 140200686117039) (lf 1080994218401956012) (lf 1409159)) (node (lf 2214846489) (lf 7315529805) (lf 139104060407996) (lf 12483657786)) (node (lf 1333091880732508196) (lf 1745097) (lf 3227943) (lf 1695811))) (node (node (lf 40133852274697) (lf 12148048020) (lf 15705358498) (lf 3539301)) (node (lf 100615985504407) (lf 1441187619047604256) (lf 140203773485231) (lf 14228185172)) (node (lf 123708011454623) (lf 1712335) (lf 140203706269886) (lf 12080144436)) (node (lf 103915460010125) (lf 122060556427418) (lf 3473717) (lf 139651399532616))) (node (node (lf 647215) (lf 104466222637210) (lf 15503794345) (lf 3441009)) (node (lf 720660063086346376) (lf 5704884293) (lf 1007735) (lf 12215058456)) (node (lf 1368227) (lf 8265082710607389065360) (lf 3383707) (lf 1695926)) (node (lf 12819243183) (lf 8389369941) (lf 3211591) (lf 123159530176596))) (node (node (lf 5436088337) (lf 35738356244527) (lf 7584194667) (lf 3441021)) (node (lf 2080595991) (lf 1477224663142154248) (lf 8523833403) (lf 12215189544)) (node (lf 56627600613411) (lf 120960574849172) (lf 3227927) (lf 126456320278586)) (node (lf 11215908654132681310224) (lf 69825498701911) (lf 3260753) (lf 139653412798566)))) (node (node (node (lf 188423) (lf 3959840803) (lf 1585320401457348640) (lf 3375457)) (node (lf 46730922074117) (lf 140200551866543) (lf 69826572574823) (lf 1491079)) (node (lf 53330676293663) (lf 5167947789) (lf 69826975096895) (lf 1409103)) (node (lf 1333091880732491784) (lf 1646745) (lf 3424553) (lf 15435874371))) (node (node (lf 79791760533807327459983364) (lf 12752183462) (lf 23891312676) (lf 3457383)) (node (lf 1253401) (lf 869299194305052832) (lf 62129856946257) (lf 15033491552)) (node (lf 864779649745617040) (lf 1712209) (lf 3219847) (lf 116560312827956)) (node (lf 8707709976289488486564) (lf 6510321755) (lf 3244351) (lf 14362992726))) (node (node (lf 1695889) (lf 106115557187757) (lf 131956832010408) (lf 3539313)) (node (lf 6107389979) (lf 56630687899719) (lf 1007667) (lf 109961363914776)) (node (lf 2751766563) (lf 6107619411) (lf 3326217) (lf 15436529766)) (node (lf 16040452267) (lf 139103322218709) (lf 3408201) (lf 139652204838996))) (node (node (lf 11879587985) (lf 69823350956063) (lf 7584194637) (lf 3359103)) (node (lf 6375596055) (lf 745551) (lf 68727732019293) (lf 109962437656616)) (node (lf 100616656707747) (lf 12618104422856248672326) (lf 3424537) (lf 12885450816)) (node (lf 106114751783085) (lf 52232909938719) (lf 3391829) (lf 106114751783085))))) (node (node (node (node (lf 872488965) (lf 132503030833321) (lf 140202833862815) (lf 3359063)) (node (lf 1812127763) (lf 106115691405495) (lf 132507057873069) (lf 3506559)) (node (lf 10671579287) (lf 1925325) (lf 1711436586065690716) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 122060220711062) (lf 3375389) (lf 117660629778496))) (node (node (lf 1368199) (lf 169328347856916) (lf 15101321425) (lf 3514795)) (node (lf 117110136316053) (lf 9371806279240076607646) (lf 69826438291503) (lf 1105987)) (node (lf 6509830161) (lf 14832738445) (lf 14093884496544365527102) (lf 15436447846)) (node (lf 1342130966160039970) (lf 8255168603) (lf 3178801) (lf 13893173320))) (node (node (lf 1155085) (lf 1531963) (lf 1612353545167495206) (lf 3342701)) (node (lf 1261021641035644936) (lf 565315) (lf 13577312605488510795824) (lf 16912449543)) (node (lf 2617548835) (lf 53331750363153) (lf 3326211) (lf 138550545711156)) (node (lf 4228259887) (lf 68725987057749) (lf 3408193) (lf 16107044943))) (node (node (lf 1187857) (lf 106115557138605) (lf 13355992209000642732074) (lf 3252619)) (node (lf 1279072873855795220) (lf 1646665) (lf 7986798679) (lf 123155503644696)) (node (lf 3557072901) (lf 51132995510293) (lf 3162383) (lf 12482797626)) (node (lf 35737416622121) (lf 1135030266232520908) (lf 3162443) (lf 139652339056726)))) (node (node (node (lf 2483134469) (lf 132504104607913) (lf 1843297) (lf 3490135)) (node (lf 46730922074131) (lf 106115691372719) (lf 132507057627309) (lf 11274616839)) (node (lf 14966579351) (lf 128657491869900) (lf 16980476092) (lf 139649252048936)) (node (lf 22542605918217) (lf 1761481) (lf 3522845) (lf 138551351017536))) (node (node (lf 22541666164741) (lf 103366241058964) (lf 1925351) (lf 3424613)) (node (lf 47830836387863) (lf 175926223028272) (lf 140203907735783) (lf 1105999)) (node (lf 53330676293657) (lf 647239) (lf 17114710206) (lf 12215287860)) (node (lf 129205167038635) (lf 14967087323) (lf 3375413) (lf 126457259802696))) (node (node (lf 647185) (lf 11585104749883086422042) (lf 1974503) (lf 3342703)) (node (lf 88520954929289) (lf 5167980613) (lf 16175194321) (lf 92369177608216)) (node (lf 11476967587) (lf 101553901350691461298487312) (lf 3482023) (lf 1491011)) (node (lf 7449468967) (lf 8389402717) (lf 3522881) (lf 17046683727))) (node (node (lf 3288473609) (lf 864795044787683500) (lf 1958123) (lf 3375485)) (node (lf 2214846487) (lf 44535120437257) (lf 8389615675) (lf 139648178307096)) (node (lf 99517413531813) (lf 12544200348022960848916) (lf 3293455) (lf 116560715481146)) (node (lf 62126769446953) (lf 53332690034775) (lf 3342667) (lf 139653010145376)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 53332555735073) (lf 3277151)) (node (lf 3556974613) (lf 140200686117023) (lf 1957999) (lf 12080021511)) (node (lf 4362346527) (lf 5436448781) (lf 139104060407996) (lf 12886310976)) (node (lf 10920688686960707141640) (lf 1745049) (lf 3309863) (lf 14227767363))) (node (node (lf 40134926016521) (lf 103366241058964) (lf 7315431461) (lf 3359079)) (node (lf 118209782161559) (lf 175926222913568) (lf 140203773452463) (lf 14362001415)) (node (lf 106113677861009) (lf 1695943) (lf 3162371) (lf 109963242962996)) (node (lf 130304812884133) (lf 1810525) (lf 3506485) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 1974473) (lf 3457393)) (node (lf 1269787) (lf 5704818693) (lf 974931) (lf 102264782405656)) (node (lf 1400995) (lf 5839167571) (lf 3178761) (lf 14228570196)) (node (lf 16040468655) (lf 8389369933) (lf 3227975) (lf 126458065109076))) (node (node (lf 5436219409) (lf 35738356244511) (lf 68727060930667) (lf 3473789)) (node (lf 4228112411) (lf 1477224663142137864) (lf 8255266875) (lf 102265856147496)) (node (lf 56628003282983) (lf 1761367) (lf 3277079) (lf 131953878499386)) (node (lf 11216124826914795094032) (lf 53332690001951) (lf 3342673) (lf 138554572243056)))) (node (node (node (lf 319495) (lf 3959840787) (lf 12986944728738600452128) (lf 3408225)) (node (lf 46732801155093) (lf 140200551833775) (lf 62129856897071) (lf 12482723847)) (node (lf 2214797329) (lf 7315628109) (lf 69826438225983) (lf 1695916)) (node (lf 11879653541) (lf 1008923978503880856) (lf 3457321) (lf 16107044931))) (node (node (lf 79791760605864921497911300) (lf 12752183446) (lf 195720318058532) (lf 3506535)) (node (lf 13745439023113) (lf 106115624304816) (lf 62129856946225) (lf 15435874311)) (node (lf 1008894837821472912) (lf 53331750395977) (lf 3227907) (lf 117659824472116)) (node (lf 8707655931444491223180) (lf 68725718605909) (lf 3277119) (lf 15033172047))) (node (node (lf 1433759) (lf 139101174472891) (lf 1925227) (lf 3359091)) (node (lf 10404369013426501148690) (lf 98530627489893313900199942) (lf 679987) (lf 10201194520)) (node (lf 3557072931) (lf 5839151123) (lf 3178765) (lf 16107618416)) (node (lf 12819226791) (lf 139103322218701) (lf 3424585) (lf 123159664394326))) (node (node (lf 7674638256168252833928) (lf 69823216705583) (lf 68727060930637) (lf 3383707)) (node (lf 6375858207) (lf 876623) (lf 1711436586065690716) (lf 11274936360)) (node (lf 100617059377319) (lf 12618104422856248672278) (lf 3473689) (lf 109964048269376)) (node (lf 106114751783081) (lf 69825364418591) (lf 3424597) (lf 106114751783081))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13644534969825e22242804967813e08b2303c67f0c0d2596143825492c704dc10682c292c3096c118495f80ae0a144aec56d0c9616fa4adc07d00c92566218800484230844100806492af0a5429745e789160c3a0ebc07d03ae019229cc5390bce0c024aac49d07ea149a4a9c66d0a7525460f9834b0995253e2748500929b085c11588510a01050e33486748283050402c814292970d5c1bf494985e601c41784529813e089c26f836c8a4f14a426a8526928f13d4125494589b21374292494389ba250621e88f9905208922a6c3c70a9a08ac26e84df0a060dbc2ffc6750aa319a42ff454d8b6616dc2a685510cea180c47c493f835a094a49ec4dd0a0524ce0d5893292770d641df836e9273127426149378bd20c0249ac26104a924ce14c8252926311cc286458d8aa21632497c217045523a6202853085130a24474492d87ea1492495c92b04590a7614e82528c5f1534317843c9257203c2c5492984e608fa493c8730cdd24961608923852a0a5c032489b913618da490c287047d247e42c836c923b0a6c11f491b90b208aa48cc6310a9e16d41164917891a231a48ac26b0a2108de136816d046d244e0b688b2908b211407645898ce61622488c8b70459243e1368517891a145a486c1550009242e2398909876e1432483c16f11652416257852e920712342864901845a21f643e85b0900f201c11a487d8a9621f247fc3d511fb13bc28148fb8792108a47cc36f11ef136c28148f5852608fa479c61f084123c632c867691df02a411a48ed852614ba475c17d00090ca60dd81bd0652012a474c28b00c9239e31886590c01237e0bf88de91cb189c33c41d583aa041403248e3800a23860be824091bf0a3c11d48dd8a9e16d22c7c5530b1d236e0ff806491b3194c46bc6730c5923560b5823091a7152c30f842291a30f2446148cf8a9a1882466c3cf01d9232e1ab836c9193123428748c784d6143a462c3d50a0d1b1636280049187108c43fc87f0bf9230645e8228840f230410182070f19230638b820f0e5122fe34c8004917b16d445dc54f0c6210f245cc2ad044622de40585c68d2b1a5400248b584ce08c2459c26d04612116422858891631ad43dc8064915f1a9400248ad8cd218ba455c6a1000922a62a685ff06e110fe2a6862f087d229e43082ae914b21cc30e48a382160382450c3730a21227e0a88230913b0534002489b8cfe194244cc49f112f126444ac057060215a433685e891270c341f34891847a090408680ba911f173c15b488d84e6222e1f68530911320fc15b4887883a22162e686258c4e1892441c41d110319c443fc6730c3d21f62e382b690f71554329487990e61942430c5230cfb218433e463b8cd218ea43bc269046521d61e48129083921ce33f867c90e318ec334868290df09cc225823c90db18dc223486b87ea1072434c121056d219e1bf868310cb19a4305486388e6143a430c67f0b8916e62a985b890bf16c442ec6730af5216e149853090b3213c2db485787aa140a32fc65f09c1206602b803f0ace19ac2ab45718bb2152602b85490ae106260a981888a7b04d409d806486a31d4440c87b30a5a12bc3d786ab0f4e12c424b853104e60a4c14d82a10efe1da403284ef0a7a0d443d685030ce2152c2e3885582520ac2426c2171093058c112484387221eaa41dc12f05610d463d9877f0ed213bc42187a900ce1e94354839b0dba0d4441d8113071a1eac04c88490bfa17fc2a5854d0af6171c2c58675018a032c15680ed0a0e02bc00383210092157c22c85390dfa159c0f3805686a31dfc1cd86dd0f661da427788430f520484426835090a7085c283822710a3203c33a435186a21dfa427c5510c0521361cd86dd0132011c076858f1092154c3024351824202641a8854b0bfa2122425c217044d21261c6836b06ae1eaa1a8c3510efe15ec2e382ad03ca10ac065802b00fd210e42183930f59211e41f82b0908b19cc2e34843872e1b74420c12f0562140c41fc5c70aab19cc338453d907e0f543d4806709de0ac42e285c70b9a15542a585510c6e19c431284bb0f4a1e4c35484590dfa0e4c1c487ad0f560eec1e584e70a02111c23c81770602179c2f485390a7a17c42b4834d00ae0fdc210483f876e044c41d87ad025e0f1c36e83970f5120ee1a8842c904b048415848199032209441d483d8cfe18da41dc50f107309b438d483782a210d241ac6690b9120be00080570a7619b42b448198a6214b425787af095a12c424b87a70e6e133422c850d0dfa0edc40c881f02c61eb43d480a3105e08ac419c2170ed20a6c3a8482f8e6e028c0b185af0b6616d42db85550a9a153c2a886370b1618c4301843b087a0c6c16b882f088e20c626b836a905f1aac3d387930d5205d43a8829305360a843bf876900ca04a403380ed01ce150602480db0ac614fe00085410a7d20b6112882b887620a62da88278cb218c2412c48d0e35208e10b82249043181415685cf8aa6173a40fc3db07c20c3a40ec5c7103719cc2fe481987b20f7c1874817811608da40ac001060214fc33385ea90270f74286481184d2143a407c54d0b65203627785008a8f00042a48546901719cc2d841f780ae07dc2d3c5670cd6169a404c4b10a5d201e0b58004900b1da43b7880385a20da2400c14f00091ffe1a183cd08451ff61de83ef0839) (q (ReplayFast.packedGroup 6 0xfe444a4a77806604b40654a75807206722f3c71f0bce1ca2539c35b06d529c61c7877e94df24543994a6d812e089a535c09f044d29a63f984310cc1268e01c81ef1345299e0b6823094cb297c0654a6392261b12530c9130c95297e2bf85e105e529761a18894800300042d281a694af177c3128a5694b704bc52b4a5982b208c252bc039068a260417b83670845205e0ac88168afb048c1e4857d135529563f2838f0f65294e136851094a300e44b54a4f84e614c2526c57d130527662c189d894970cbc2b882e2929b25b4065421580b2085249bc3cf0252039a469c6ff0df620ba358c1eb08ee2252357c5490c351aae0b4817d048208f405a829900ca010410281a08d4f0a1c12e82bd141226fa346c203057919fe14d82588ce7086410d853e8cdb11ec385466b8762095a334c1ad0c95199e29f84810bd51996277894c8cc71af400246618d92001232cc68d0009195e34e80048c971ad400246458d720012321c6cd000918f634880048c4f1aac00246198d5e001200cc01900090cde35380048313009c0c442e5866e0b922e1c6b100090b8e19782e285c30cbc17042df865e0b7a171c2c905c50b8616482e085bf0b2416f45c18b8617022d6c5c30b5915962e185648abb170c2ae40578c32015a000c6190001156e30c855a8beb192c2fa43618cce0d822cac6670b2915d633385748baf199c2eb45d18cda24da29dc66d0a75158633685608acf19ac2b3414b8ba2052a2d1c5d10b45177e33485de8adf19cc2b7456b8ce615aa307c6270c1d178e31385e28c27196432b45f98cb218f22f0c6590bc10eb633f83ac89c3198c27045918cca13822b7c66109c1119e32284668ad7190c23343ad8c260eb21b0c5f906c1052e2c8814a80af15bc02b45678ace015a2a2c56b00ad00062a280009033139c469430186660c0229ac01b103105ee00f817a82f3007c0bc436185960d82255c33309550d36196834c89530ccc25444018662100216cc2c705b100fe00d803e807b006c01e403b803600ea171c02105c50b8601082e085bf008416f434f865a0d3a059c01d0165075e14d853480870cec0eb40238046010a1aac33506a90d4e19a83528177009405d418983b206220c3c027030d12e619d84b8881b0ce4206404580460112524c9cd0a05254e14982c28adb15b402b45738002254c2b94a0587aa2812523c0f1083929161e3850292bb25741414a43813e212a29dc53b000116ee16882f283ab19fc2dd407d80fa0752520c4030a6128fe425865f8b5e17a633f865e86030c0425485e90cda192205cc0b9047d28f61d7853091bb23741134a3b90a208b2509c9c70a051a963528a128c6f19fc31b84448b670094013823a8287050c2d94a39895a14ba51bc1630d9d28d6234852e87ff11cc0ac843a87f70ffc1fd889494670d941b442e988320ba41be4a31813e2612517c4b30a5d28160518a04945b125c2644a2b893a111a514c4e90a050fa6181830907d125764ae80568adb192c2b64143828623f2513c3b104a9289621b84fe94471dcc3bd83f50ee121b633f886c944320ac1144a1f8452167c0ca436586ca10f250ec35706d5286e3608004943302ac1bf4a178156090a50ac291051e01924ebc9d71059236e10688da942723ac11e4a11853e0a8403248e585422822301c60311ca1422507c50309b60da2506c35707010fae1a284ca87cb0fac18283e4941708f40bf8065141302d411f4a0789b2135c4f94a05844e16cc0a18502940705a40d681ba94030d741f7837c93ff19d427f49fd89d2149229bc66b0a6e00024fdc0ab0701234e16e88cf85e20df430385da8c171074467860a8ce3234c33849f984060afa4fbc83d0cdd27d641e859893e7089c4f8c85906d527be2e782b093db13bc4f5c3cf0a0517be2f7830090bb027c4f245b1813e0f1c065885d0b6127a6064896d056d279e0b1819c93cb160406549db93b6025c2c0c5810c4e16dc11349e3868e0bd2403c6cd100d27860bf823c93bf273c4eec5ff0a05276e04b80ca93b3188421149d789ba141c4eac6310875274e1ab82d106da27464738438939f0f1c1b549cd89b60daa2fec2d1087116c62d885fd139708a446ec4df06d5167e46e859e9393141c4e3c5ff06d5271628089c390f6132a448c17d1121270616e8448937f08240fe80648b4f07d42d38056937b14044ddc631087123c609184228c6323c4318457d8afa19a44dcc621134126de4728580936b11ec28045838cd215f22a9c5530b0526ce2e382b08ad315a402b4223842e058c11189b190be032a4d7c2dd0889152e2a585c68a9f153c2cf462d830208f22a5c54b0c5926b641a819c8b3b19a42ce49ab8132260a4d4c0ab1251269e4428422934b067415a8835906a16724d1c345025e0bdc15a88350bbd26861a28422933f0edc1b845eb8bd60c02461c8c3130926760f78039033a266e06589998b3e19642bf499790ba17f24cac2d10881264e0b98194932304bc062498f814626361e48984931707bc15b498987da106a4c3c2d11195261616883709307048c4c0c039019525fe135851292fb02dc11f497b813e0db24bcc26b0e59033e06781a08bdb05f411e45438602150c2f6497782e611224bac6270b0125ce120823d015609cc4b8c0c512df0ab44b6c8350af925ae1a282f48c5b18b421d48a789ba) (ReplayFast.packedGroup 6 0xc3a5a6c26d0e412d2e13c8b4983de0aba5a3c7b9061d2d1613687149687058c4b34b418066047c0654b3f891a12443e4830e967b02ac11f4b3b892e2ce6476872e966f09cc2974b3587da14b2599c6730bd52cc60ae843a965f086410d81610a7e2992093c12708452cb60a6823c96570ee420e4b29803a006c0644b2786260c441b84b2592ea17341584b2383d207340e88195086e1312590c32d0662108218cc36b06320db20bdc59302f52c7e0a68240963b0b2c163836c9637046413b82b09633079c13a82ae962f0d641dc83f1075915ce2b980b2962b03c4079852496270ccc198852096230b2c2f44b0f82ba0d942f44b0d89ea09fc25085228d232be4348843c96170d6c2f4469185aa17420c6c18d0e1a1a4437a4b098e020c3a54fc6850bf21112481c36d06e20d5c382838d07921c1a348c6f70d221bcc288826d0de1230623e85ea8d231c0c367809f109616d441386910e16115c37e82d1126210e2348c09f0d221be442585b7109e230437e89030e0e2a7c37e4b0184f22a5a564c16708792a7e1c689870e09240e04f884b1016171c2db8625025e0d1456f82b10842223438748c1813e212c2db884f071e0e643828ab10e0d1a463808691032e1bc22a0c2d11181065e1358a92831b240c3b087db0dda1de40cb87f70a821d1c22b87b30072113c3f982d113561fb41c687e509ce0b7417985db0bca177441e8ac111ae11240c6843c943f09e44d4cac50cfa0ac22b7c291042115063fb8a430b6a209c0b18a7b08ae1eca0cbc7610ef21bb43ed8a1f032e1e3c0f7856f0f6600e456086050a820b443f6838d0fca0d5c564456f87322c220cbc7db0dda087c0cb87fb05262c04160421f83ca2c041624197813213d4581821f0fda0e641c687b30fca00e4168835709ca0db42fd86050c0221cc2d185e1104e065c17b899502e612f411e82730a45087e54f84f50f961e843638451071e1fcc3f2849d09c60d5c1fa89a90a4217ec315868106da2bcc57c856f05aa0b5c10e821f10292c263f685418f1e02640f7812f056e17242ce8583157e00cc01785cd0c4a171c2c487a10d8e25cc0b9819502ba0f2407387ff0a8203b2583c34511852bfe0b68660953f1ecc01c8a9e93530fd4272860710e6252c4d48afe960705641188b0184ce1caa57fca971601287e3b087790dda1f6c3a3809f143e1e3c0f7884b15a216d4097854f1605287e10b86ed013e2bfc3fd8293058607940b18a1f160b05cc11e4b038fda058c53a83990f652c0622887f295ff085c04f8163045216d42dc882715fe29ec52a4aff89ea0d5c272859095fb1274271852095f71084260852695f311d421d4af386b20ee41b54a5b893611d42624a5390f21312481ca5b14a6240c3c289150e41240e3b786e315e6240c3ec4af7916e0892481c9030e412bd613c882495e71cf40f78aee95e309cc24b852e95df025c0908ad09513171c405884c94a7294c3904a5b9512296a576c43d0c6a18cc2dc884f0452137c4bd4aeb82e62ba6055824095270b141608291137d2a265498a8895cf1fa455887e0942f05cc50b4ae58eee2b8e22b87689527058c549896695c3259c42f898095bf212c13c8ace95bb143456dc47315ad2b6600e801b018d2b5e0b1843a95ab167c0ce4ad3815a14fa568c87d10952b3e45b82b09597175c33982df045211142fc85b494cb09ec13e85449337266c4f34a5b94b629945654acd831a0ada565cacb0e8914e61a685390be12a6e54d859a9597240c3884a6594ca2b2a54eca9d05e529be46b85dc917722ec3004a65951229bc288826d159a0e64394844f0e361c8c39382d10072048404c82dd14c92b361cf84570e5129be1c6838f0a2209b4392871b135726ac04c83c90af6206c4c24a5b94b62b345378710959b296c565ca530a2209a438b4ac789ce19042224ac18b46154c55f4a5b951207bc52d874b0e6221a42e385c91036160c2ce8abf00721da41cc838f0ee61dc4558c3571541296e5448ab114b62b0439f835710d2171c40d8ac70e820e6439b82d1159302641b64ac790d2296c39f835715552b1627a8279125921a60f7886895871cec1874ac183de21a42e4859d024202644b98173032a05644774abf833a066c0ac8173046a090404580ab018d2af623484b8957705cc55cc23d04822ace08680ba94b707bc2888a5b15662ae43a4850d08e62adc2e686250b96184c0f7812f098a125c29683ed0792107255cc1ef04f22a343a184510e6e2ab455bc38d0e812ace15b82af025e09cc13c874111d21d2252dc1ef04da0e341c78121056e17242c18a5b15652ad6221845c95671eb404c898094b7296c38d4ab18e5e14441368712955f1d541874aad83de04bc52d82b49557171c40d8aa09553181c2bc4aa7847e09040ef8aa5829a061a52bc3450992197432a865b0aa6295a46cc8d909892a8e312865a954302641e4836a953f0d1416882f7153b177454dc8d708792a6627a892c952f13d45404a5b8b9a18942e485df0b06296a54ac92d0eb12a2636b8a89146e208c549c5b5104e2a46498843a951f16d4413838f14f61b72546c4f504f20abc33e8a80951728dc4114a898da6294c3684a8784da1b42542c15911661b42541c9a7056524b6272892c9503138c24e852294ff177c32a4a7d82c629ee168843c8a2f09ac28b4a7987e2))) (q (q (ReplayFast.packedGroup 6 0x111431f863b0c1e1a0c1be8c4989b62eda623c43b188b05640b18715187f22cc3984c3d987a0e4436b4c3d987a1bdc1c48c3f0edd310e1a288c38132230a620c26b0e2930fe43b845b0ed230743b984590eee0d14461c1230792230a43bc08b013e21dc3984c3d871e0e243b4876f187730744d587729873143c2398be6986f058c21e4c3586ae0dac1be8c339036182260ecc1d0e2a1db448a826b07be0f64612850e985b0b445764c2b83c612e2611c80b14d5307661184730eca0e343b883930ede30b460e8c2b0ee930c621c8c2f91ce0da260ec45107361b5c60e8510985b0e4c3b78c2d0eea114422987690dee0e6c16886d715da2d165a28730985b308c1c9876f071a1dc42398c2b87321da4614c2dd09ce0d5c16889d3087218ac31986070bc60e0417980bf07361b5a613c0a304593096244830e9847308c409876e9847308c3b24aed813e2bb2611c39b07321b5c2868c1d8ed20e343b883b7183e181404c8553183a2eb43ba86f717ca11643bb4c2182420dac4cbc9970189307e1ab83631009307622884530ed21bdc1cd8bad0dad306e05580c298332fbc2624c0987920d140948c08982f143c2888489103d30562878485103e1442609c37f1552031240fc76d103d304609180c4981f183c31f4c0d87ba1442605c16b115530262118aa30995301e237852e980b17843114c0383de29d2600c4cb17ff2fbc15b4bfd907a2ef65de852c97f720d40cd4bf9907a11224d6c9ad056d2fd63b9838917e92fde2e7883a97eb288c20e4bf3823a0ac25f8c859044d2176097885c97df184c2e549c781320f544e388fe97db20fc2804beb856222dc5214be983be07842974be785a226144738440929b026c48082b7001625325eec09b1606032c2bd880b103608a400b897a960f059c1144b03801600345ee421f81322c1c58187f7043e1c3422d84530f661fcc5ef8be585a2139c16e89d3119617ec300883d0bc2111425e82f097c305bc130823097b3202c40d852897a72eb42c185c910d1168608780ba843f2c0c3fb8b0701321f2c3d086c717b21fcc22887b305a22bb43a38be10b4218cc5e986050aa62eb43c780391302044c10f8abf0ec12f4e168809906e229ec1e0816517a52f8e5a8843897c3026442788cb17bf0e343f24bdd923e08a25ecc18b16062c1c221839908b92f5e07380ed01ee01242b0856897ab0b7c2eb85ea97a710e40ae8b5096072c1c22c84570e1a1ecc168809915da2c0c1c6878f0fca2eb44cb88ca95db058c5764b038e8e0e3458187e5087a239c4654571888e11140bb857105bd2c1e3b087ed17b21fdc1e48123013202f43e587a10d8e2c1c3868bd517ae108c1a287b308a20e3c3f28bd30c0a18042dc8553104e03145e880ab17ba1d1c553823497bb0d0c0b1822915f219cc3fe85ea97b708d411f8241029a0a3c0c34bd988b2115c5ed870c97ab1fb43768bd50e1a2f6422b8bdb93561eca5ecc6ed01161fb409183c917aa1c345eb87cb0f421b1c3fb8423068a0d2c3d98451071e1fcc3f28bd309ce17ec302883d0aa603145e880ab047e09040b981df088e061c24f8145105d2f5e30f881b17a52f563f683c90dda048c0458459160f116c3fb8b070f652f4e50e898514a92f46017809501952f3e1ae835f10290ff61c0838306be14fc2f583fd0a8920be05780ad105d2f3644a85eb07ee14fc058894a911322242844bcb8c0a16e45354bc985a210e453782f6978f209c33b8508978b253c43d84c49787140c2ff8a1c96f711ec0b189670b6a202c40786130b8e19d45bd4bc184e62c125dfc5830c412ef624b8444977705b43254bb9904e19dc2804bb789ca0fd42904bb58a0221ec2614bb388f6058c28088510449064e06480cb0156022c120823502e605640c94b0f86e22bcc166889486cb0f1c2818675115a154433782d1130a17f45d58369090211e426f84d706b60d942f78b0f02ca151a0a1c14314852ec6105826705892ebe0b68662975b0264090898097570d641df8b97972e140a5c8c267172121e643c84c897531fa45d3c38d0fc12e96391838d0e4922a61e388a909fd2e8e2f08600822b036408a80e69133132c262834b068622625d0c20905892e7e39b84510e852e760b686c4973711ec4dec2d1137921061e38840962f037458b48a9915219d25ccc5550a052e5e33a855106d12dbe3df8b6e972b0f542844b9386b60db25c8c2c1058a08244914b8f81de03f420e4b8d84ce1c8235ac6b50f7215bc3ab4b8b839e07240ca4b8983920c025c3c4ad0a592e160ac843c970716e45c0c16304592dfe0f3827b055d2df60b688aa96f707bc2628b6d0a02142415b82af09d613b41e8811903a222525bcc8d716ef0b5c0b2843c8b5b02cc06445ab88f214020fcc0570b5607e2026c5ef0b5a151c00d801f009a01440fc819a96eb15544064b7386b20da2252c4a50a452dc6361879f11292dbe35d879b11292db60f6812b056d2dae24d852296d30af405c89be96cf00e417a4b6587a211fc27f4b63865a0cc420c4b6185960b1c1b44b1d95b22c7444a4b5f82be2d4224cc499088915be162856f05812d76095854496b7173c57a4b59805e05940ce4b5789b613dc27c83190bdd2d560ce81470335120e16a848296a704bc15b4a17942e066a5a8c47d08ea10dc2f7854706b6023c1b64b4f8f9a) (ReplayFast.packedGroup 6 0x9f444a4c9b85ba139c2244c9788ee325a64cc1eb0d62225464bc4eb0a0132560f981eb015e257a649c4a1093622524efc357078e277a648c357013e273a441c8830a05323e2dc822497eb0ac44b680c8912f207c3bc877b09d22fd4440c8810a05127e1fb83ef191e108c1e5849f0996130c0f58896893f139c328865d107a173c222849f0561323e273861d0c52188c41e85cf0c2611141588951093f127c6404c6d868a31f4636861d0c42181c2ef8383017e0bd2646c3451271302e6058c8b811608d25d1cba305ed30f661e861e991311ec4e24c87950211ec493c927129d321616e82f494471dc41ab8773078e1dec51184e909ca140c33786750cf2181c2a8862505d20da2641c81f08f61de25e3c4e318f1262e272849d135d193e097898a8b7f08d40ac8413978e10ea08dc3971009013601c82dd09ce207c3bc804d05ea176c2f285dd0c0e154c2aa83810706032426d84130a05013640f877902ee320c3b2803905ba139c34f876b068a0d1c02680c9023610542a4856d0706193c2df86090c1a219414188d70bf21a0c63f844513fa1184255404d82ee320c3b28345067e00e40ba82dd09ce1d9c3b585790af615fc303883d11ae153c2f08a010702111463f82f306be1184169804c990700e416e84e70d3e1d9c3b5812f019215e42bd857f0c0e20f42aa85e114020e041c182f509b60fdc208833f068e111444a881f08c213fc3bc4c8187ea0fdc4af489988f6253a1d1c1ef098a127c26589510686226431588ad0c0e0e8a44cc69f0ed610e421d8159002e058c3988235011604a41e785090cf6173c2c78bd705650e8e26584e70d3e1d9c3b585c90cea142428084110746105c26d837f113203ec1594c7f88761c540ac8163116a1cc2512cc0f070516462c885e90b7217ec337822b144a0dba5f1c35917c531f61a2842098f7124428a4c5b98b620ea63cc49d088931de260893109e2148a63ac9e70e6131ce442842090ff21fc20e4867847a090413980ab10ce149a638c1f3056d21e613d84a103d621e42934c6f90fe0da25a2c4f11689319e1ab837c98bf0bc42228c3b907a176a615c27b03d60ad2460c4751181223e4478628983b04c415b4c15893a2a0429384f114f12d162798894960b13cc2904a5d907a2422498c34b14b924265828446903f24c436b881f0ede24243bb845908ae1bdc61d876895bb123443bc26d0a1d207e4848777182a2d141c483950ed224243bb8459089e1bdc3ba88770ef60b9c49889090eee30743b8839f09ce0b746158497095a207c56e8c4f8c6e18aa615cc1d12121ddc297852d022210341ed850d091a1c52570c09f15c1307e04b898290ef21dc3b28c1d0ee6146449886d7025e288c60f82b70b8e173446b8625083a0edc56e4c1f90ee1d9460e877312621b5c09789090eee1c54246850d076e107404b86290b72154c116819101952b8e41d85c50c0e21cc1bf84db125924c6484877715c624243bb8931134f113c3ba493192620e5c3b7493185a2307417389090eee11641c886f70ee2139c16e835718a20df41f68a230a5a125c26684450a1a20f41db85fb183d242660e877312121bdc62f8769068a114c3ba89310dae0e5c1c8876f0ee20b4416e835705e220642ee8c4f185524c648486f70e2a24c44838730926321dc3b28c1d0ee604bc48486f708a61dd462f8769068a24c40f581f30d3e1dac633876f07121dc427382dd012e31b41fb83f51856257c1db89a7056131b6210861d0c52181c2dc837d18d3137c1134c2b92121bdc22984bb183a1dcc1f683f51855319e43b8765183a1dcc0978c5f0ed20d141688bd90c3e23ea2c0c581018930ae3bd852d0a6214342348c2a926330743b98c5f0ed20d1448486f712621b5c6348c6708e6132c329839711ae31ae2fe876e98d31324328883d08a61dd41c8877109ce26ba633c9090dee114c3ba8c1d092e12743bd852d0a5e143408883af07221032498cc1d0ee6317c3b4834510ee1d9409782b70b9a189421183b7126230743b988770eca317c3b48345025e132c43b8bff0ec9319644d84c898c714b429783ed04e61084630c8850569317e484845b0ded31761a284c898b722dc1134c5987b6144262bc3250a2130fe32988d70bf930f640d836a921330fc36b8c1d0ee60e743b48345187a11cc60e877310ee1d940f789090c52173c6224909983a1dcc62b89090845315e43b8765183a04a43b94c4582520ada61fc8770eca30743b9812f03de30fc15b85c710161c54136873102c6310604b822c987f218c61ec8770eca07bc60e8773187a1b5c1cb839d0ede30243b44c3d8e2a21dc3b281ef183a1dcc0978c010ed211443ba8bff098a125c24e877b0a5e09cc60b85c711ae10ec0ac8163187d300609781ef068a300260bc12f056921de6208877182e1c5244dc89b088921de61e8c1d188a21dc37b8c5588b60e7a623c3b70a2121de61e8c450ede310436b877110ee14441db8a1d0c02209c4318c4690bf08b442f8982989b0a5425c4c45989a1bdc62a8601104e311421d8473118e1c5262ac3970ede0e7461e8771183a1dcc1e48c1e98a70df4628c6090c1a235c2f085f9087a0bcc0c78448989f0edc40d8804989b30f43b883970ede0d5c1ce8769183a1dcc22c84530eee1dd4168834509ce0b7417888190bb60fb45fe8a229897)) (q (ReplayFast.packedGroup 6 0x9c4754d1f847e041c4b24a5d820602ea529c4e3093a11ec52984c504e62974328487b88f60f1c262887b09fd3476271827b094e148a61ec129079230f2529c4e914a534561ab8d149a370c341f14bc588f62f1268cc16b0c89345e0b586948c0702641ea860306d5345604c8d1387aa284a688c26304a9340e21f86748d931b24448866090cf340c11e463b86ae139c1fa863b093a05cc4334ce5909e19d467246b188f618c4685463b893a139422386b10c7602ac341823f04e62552687c5b9125d343614382be90130a544044a1987da2862685c47b087534261fc8524987b30f420e4d0188f613a46804d0789c628aa682c3c918e9340e0be86609a0313fc67fc4e3093a3126436866e8d630fd424e84470c7e18ec307868318920dfa282c1f301ce141406e86b099fb0b2c163836e99f704bc4c04107820e02ea67cc09b0062032a67bc183048133d62db880f109e19d45244cf387aa2872678cc2d0e0d33be05180970dc533b61e7888299d713a44f54ce98f6a1f744c78748989731bc20c495b85ba13941fa8c4a820304044ad4ce786760ce42964ce5939a13fa2d5c4eb0b552d4621b8b5106b20db2671c3bd07e21072670c1730341337e1a28418848702d412148ab878622aa657c22d044a024405084dd043224f429f850107860f5c6574cdd88e6204a66dc3f10831255e1f782e88ba7125c47642d98a6e174c16c44b7896e255a66cc1c70846107403b80ff0a89335e0e481c5088d33560af81670ce614ec669c091044d33460af853e999f058c2204acf895e2b3a666c06f00e2132a021c29305820afc5e68042989b0ebc51e8c4d0a592b3e202852c8ce319c428440c1817e030456782269997051c11246178c2e1002664c1130585331e16a88a88c6318c44a748f78aaa206c1e388f7139d33164fe867d1075330e0f986b188fe1ac2660c3bb0796174265fc451073d168e2d1860c997b11ec4444a239446171a656c47b0871320e0978c7f878e107252fca5f019131d629288a5083931ae23c815d10293076047809d0a75302e1df8894980311ec2fe4bbd8b920aba026c04d0e95294e540849d08f6294a537c43914de0bc21d1c4ed14020e8c2814b7d88f60b441e389bb0a112ba647385fc9447155444c48cf877622ae2768502912f11fc284481f8a06140418f83bb0bd51dde31c877190360da23b5c16305a2250c1b2476983da307234fc2d1119d168e2fc84488747155430442bb87ee0fbc44a411b8bf21802026c8ab0746113c3ba84570ed2116437b881f0ef21a7c3b5811b0ede0e5c1c483930dae1dc43b9803905ba139c09783cf112e146402684490c8218fc2e785a30c4a2db415881e719021072026c17315d2013208dc81f0ef20e8c227877508ae1da422c86f705a20aec36b839107361dc43b9835705ba139c1e3811b18a2288c2fd837d0d4320f424fc3ed17790aee15d87310746115c3b482d1093e181431a8cad0b7f10f404581590469127e1d184590dee115c3b4855317590e8e15d8731103e1de43bb849f0dee320c350876907320e54228838f0ee61dbc3ba8771078e16fc0458a1d0c02209c3098c7f07461d92350c7770d4222ae3b282bb0e621c541338b7d0461201614988ed089a08f2350cc830d421b5c24f86f718021dcc63a83930c6a31aa350c81f0ef20e5c1ce839107361dbc3b487710ee60d5c402449f85761cc422d8769103e1de423d849f0ede17f4319884f05a2302c656449f872e0e24350889111550aee15d86f708b2127c3bb4cbb8072058c65cc097136132de01c89a782c632d215dc163134e1dbc1cb86d7072a1da401c82bb0eca32d604b8121136326c41164cb3845a0894658c09b0ce5329e0b189ac98db15a42a2853b15cb19cc04682268b47173c2d18ca68ecf11ec56b449f85761d9440f8779134e1dbc34f87670ed60e241cb839507261dc436b87690ee604bc1a28ae503de07cc37b84530eea11ec27382dd093e31b2572c12f103e1de415b85cb0c2611ec26542bb934e1dbc40f8779072e0e541c986d70ed21dcc15d8715079e025c0918ae505260b0c10582030eee293437b4c2989a223b215dc715134e1dbc1c4839718520aec5e68c91817608fa614c113134e1dbc1c98773103e1de43b686a1079e2b9414982bf137e2f36081823e95cb0e4c44b49d993b2032a4e1c9c30a1127461e389f0934f269c3bb881f0ef211ec4e88769071e0e741cc87710dae1dcc64883c70c05274640f8779134e1ddc23d82d113a20e441c686d70ee6027c40284db115127464d38777103e1de423d877106ae20143b9839b0dae30b437b84531851201616882e708f60d8c1e389d11009269e1b1881f0ef21a7c3b3876b15ca1b5c1ce839107361da43b8877306ae0f1c40285fb0c02181c41e85e1104e269c16884e705ba17f421e8a0112921114224848108f2059c0af81cf179927c604f89f10cf619d42dc855111b927c604f893d0a0629ac26d89f0995f11e42f54cad903e1de446583710ee20f1c1c68772995719cc2f44ae588b22b92654c531070a08fa572cae50ded329e0cd8b6d056e0abc0e6811912bd2b9640f877902c6259c2da8827087629f423d8ae4994b20f44bb8240985330a43ba4ca382c611044a18bb89943058c0ca4c9f843614ea48fc91f045931d62d181ef00722b0463a4c9d84f6) (ReplayFast.packedGroup 6 0x27cc01c83b713ca044c0c647c99a3e1f342748a048617018410b804d0eaa0c261438c90801336dc004830903ae07bc24e871f09c621843e68a8d055e01342e388d706150c260eb8009093a07bc13c804d06121f343e484c508e6143c132871e8f9309e402683090f9a194c46b871f0617099456d850e8613075c00482e5893a07bc5e2417b97de1322004c7c50eaa21bc0b181d703de1e5435682af0b8e1724405859d044a08b44f38ca10432086c45380090a7612840bd41d78f920cec19a82e503ae0c243c142138246276a0ebc7c908b20aa43e4870103ae1f3467387d1089e115c3e287a709c6372439d830b0f82084c370839707221ee43de8c5385a20d5c1fa82dd18a5084e3e4816306760cd417284570f4e134c0f28dc683af1d5438082e50f921e54356832b066a0cec0eb82130e76058c269845703ca1e9c18587c106ca1ee41cb86e11b8f00e409789ac86171f2422b87a707261ee4616839b0dc1084e3e4830b0f4e113c109430b88ae1f22109c33505ca0cec3e484d319ce017403182a9042607943808dc70dc200e46e582610615372e3e882a900c601843b682a504f208f41578bfb82e62fea6e4c2e50f92018c02e83350676134c43b82129b8f1c040eb87950d5a0cac1cb839b0f720d943e04dc58a3e11126e1c17319410dd626f822485f3098c11942db86ea0be416d4dbd84be143a2e1c16d0b852d3e59e80c48613134c105871e85cb0b9438f430382aa061a172c2e50f920c2459f8b4f060636f42398dc30e76110c185c30b106e08c26e1c6311b6d0c0e1848b4f08e636dc18187c108ae1e9c4a78675115a17f46e0c3930f710c0e4a7866f0cea21cc45683029b7f09e4158430388ae1e9c56b85fd0e761ee4130826707121db43c18ac50f790b963e484590e01075e184830b06720c0c19d84ef09d20b940eb87d09b7b1f1421885c29b77051c6a34db982c62b5c414882291f3058c47c8ad69b6f0cec19c852d0fa136d607d80c491b3236421d4db38fb21d1437589d10fd518c63188ad69b63058c3a14daf884a14b26d6c5cf182d266601c819b1332031a430c4e910c22d224e5c09f078e13fc33d86750b7215444e54dab89ca1cfa6d4cb61012614ea6d3c49d1789369638581630e89368e3a281ef0de5368638381ef0fd5367e274892c9b3b1e243c6877f0f2235543c54c258922309254aca950eb5110623d84409b37025c090890098af315c2874d9989aa140249ec80b0aaa24f41134893860e224a6cbc3db07c22aba050c0a10ce5217e04b885e96a3027c5838b51045136560478a729b2707c40f48a7891b3127446c4143878e050a6c8c04500fd363e61687569b1b14940e885209b17015c3264d8980721d4259acb350831361640d89ca8aef13bc49788510a0d15b62b68577016527ae4f58163025e02f43cb87b70d66137427584ed044a16dc407858d0b9219d45a98b6d03ce361444a8d8789020f2c2844d8581ee0f3c67780e693d73614407867513d536160b18d83817a3606677822c8cd319a41294d7f89d216ac4a7850309020eec44a4cb19016155411682251962352a5e1c3d5178535f601289589af705840ad853e902f181431a836d102e10f25a7c48f090e2d3a6bcc3c9014635de1ab89f299fb0f6c2864c7780820352282c4ef0a0930861968c7697ab02646104ae389ca2b8a355c2c917a90ba600186aa85c30f1c27485030cde21cc5db860706ae13941fa837d0cea15441b486790c4a0ba449681d1129603ec199801d083a106403a85450bae0b8418885670be212741a64c9983e63262587ccfd161d255e1ae895699b32c8466c4ae387ea2b8a6a3c2c71a8d35162728d4499030cc46404c4d861a3132649c333192524c6196893085770cc415d482f803a20ba581c0a516050fee19883fa94f30cc453c4bd586622f5216cc2c705b12f3e1658bce96e31f1c5b84d7583160632469c68f11a522460018890979b0a845e64bab89da2eaa58bc4f9162d292e0108a4a8bcf179c59fc489167d0b963b6830e805300a41724d73855e0adc13a81310a8917661ac835b0a8e17626b8c153030d17662ec85ef05be1262610c3d5184135be1db83688b3f167c1124d6d86ae0b7416884490237046c1b647718ee217726b5c4890a1d35a61a282f095930b4c5644d678fa20c3a6b2c7371aaa1cfa6b1c8d50c85358623d8ca297ab0fd41f88bd496a3057c5a84d5f8b7218a268fc2871a3d357636088911435356e143823c853305fc14c823c9ab3189463e4ba397460da26abc3f518f9347e12f8d1e93f309ac4fc4d55893a256a6a9c0991319354601280049a9f05ac50d4d4d868e04c42114d4b8b56207a6a4c5ed0cb1351e16782d3102935161fa892d09b60df26a1c241021a08f26a0c29b0a5d34fe1c084e18c1e138269ec35707aa02644e44d3b85a20d145d189849a7314c429681e309720c1c1868d3788d20f8c2864d1b860e346a69ac2a1017523ae4758240884f10a4213807e9a6708fc2d085309a63183c3194d2f8c0e20f42228383092e2cd2696c09917c934a61a28d289137226c2614671879e04a43384a0f903615545074d2b82b2348a012c025004e0902694c123079e19c2693c1070cfd34960bf829f047916fe1688551115a16fc4c24c0f981e0e02691c47b1772342a690c5ed117d25de41e897691d7)))) (q (q (q (ReplayFast.packedGroup 6 0x37526c7c2a91b1e20a25eec4d914d6203c2e485b712ea027c26b812f10ba26445ee82b10e020adc07d81c70a691ab625d840f0d5937960b1843b08e614346e349db89b2276a6f1c16303391f363e68de189ae1364548c7a90f66027c53581630b6a27cc41383b71521292e6e6875c90c71e1c273878a905313640b1822510521ecc3bf843b0e3609ac431437b807213640b18225033a16dc0f881e912ea178c31280c914a231f41bd80fd1495377e3d784e70f552bc62da880f0c2617242648af1055d3776110870b1b4a32d43d84ddb8fe2376627387e2996b00e465a4dd78e12139c3824dd58fd2374e27387de9ba313645364c73825e31cc1584dc79b8e1f926e7c72309ce1c9a6e6c4e70eb1372e1c9875a9b8f139c3f94db382c61bc243ec3b7083d1ab6356870d13a21c0a356c0bd0442135426c812f10fa36cc4e881ef0f6e1acc3cb896916a61ef423b85c710161554356822690fb1fdc3ed81ef10f9281650287ec91b709ac6e340098012236a612c009184904060048100952700245494b9180122e425b4c00916d115be004856e832f00240cb49bf801226fa174c00905d10c3e004830e8d4f00243534a158012285203ec00900f928460048a10924700244914a0b8012282a108c009042114f6004853c924b0024492428980120a22032c00900c937263d387f89b8f1364287847311f1370e0f781630f79370626b84d5078e170a510c09f144136de2d5815f0ccd336e04f89908dc3216419c42e389c6336c27287e107121f5c171870909ae13645e586e09b3311ec5da4cdb88a6336a673c3891571336e17184e509ae13643828389071e336c381487d90fa29aa2bec57d139d336e5a886fc991f135c38186fd0e1a19b461fcae906712fbe26b8bdf89b22d465e5833895ef10c432b4a9988b61eba0fcc45308a21bf2077c0c7019603bc03981f894af295c3f042e389ca0b8c54c838907261f7a54cc2e309ca2a64558c039042713641094a99872a0e243d5496b92ea031a2d6c54f03310b8e27284e31532139457b87d305c60e343ea42e38b5a2bdc3cb87b709ca2ac427184510f5200e41a281630f4e1f6c5a885e50c5218d44b582f715f20b8c16787210baa24542e883b719b52d460b184d9191d2bde560845115ed288626c816308f6288257bc4e5111e30b456dc38d0f592b0604f84d9044e135c2db884f154116b62d684e30f161e1461684510efd2ac627284e31532113c3ec8c2d08a21ec2552c0ab12412a663f087d7071e30b43d7459f8b3e1ec252bc44f0fc5276e09089da940b1e9c3f5499d87121f7a453c4310d891f360b18039185a1f640f7819c8b5b16b4453838d0f99229e27287df07260e64447c7d3185a1eaa430c4310cc501760f7805c8fa32f045a447cd87120e3c3ea8c2d0f591f165ef87ec8b3f30b43ec419d89b2167c0ce45ad82c616b23e0c7e107121f5a2d6c12f0b5a1ef626c8af7056d1e9e26a84d9176516b62d6812f09b208942db880f0c4a172441d851d0627107418984208b5b07b40f781e7025e139426c82250b6e203c4ba86250b922ca4590883b04fa14745328567084215d42f8834d130200e404685ac8f2b15d405946e18fc2116c1c487af0fae0ce6168897a83af11643f8400986721f046e0800908a61f143ca83390f820e6c370800903ae116c69687a68673002419c81d71b6e1e546aa87a708b600223cac7bd07221e523e4c3450f7330fc26147958f2a1ef20bdc17b05691e56370838d0f820e3c3d381d7068a0e2446187b88f0707cc0f5847508fa29e23b6c2650a1d1d5613285108e7716545324701826231c2093c34b024d10b6005853487d30d5c2e1400980121c0219dc2dd06f90ce622987c4866b11ec6cc432b85aa10e209ec47f07ae1422050c0a10459018e6bd86730126089a030c4db15f901765a482731b8608f2004c75503ae0cac3c181ef00121cec030805d066a0ce43b686e1027a0cec3e08393071a0e6421680630f4e0fa401c826319ce372a19dc32b0f06002439d81d703de1db4370812106761ef415b85c70b92206c2c1859d157e00e43d3839515621ee2031c32b0f06002439d81d703de1db437081210316018c03082310f2a02ec3d3824108a22a923b6c1d707360e5c1ce87c10f721e9c09483c9068a223c211433b83ae0cac3c181ef00121cec19c833b07121ee41c783910f4e1b8401c8aad025e09cc52b85330fa2147c3aa876d18f91e56118823302b2022c4ce471f8af6206c4c3432b80121cec195871e8edb2b0431445ff897611722e1c2d108f60da42bec5ff09fd0cae2e188b4801336dc0eb80090dc20e6c1c887c10f7a0fd43b6430b86ae0caa004c75503ae00243de8389071a0e3c3dc87c10afa1e9a004c00904e602f41bb80611921002600483890f720e44370838f185a1e9a004cdb703ae1ef418587c107ea0024370876d872e1ee41ab839d0f4e0cae1a282d106130f2462540098eaa36dc0eb87bd06161f0418487a7017a0fd400487830f921a1c312812318f90c2618587c1017a36dc00487830eaa1f2434486810b72206c46b83090eda085c19546ad903e02346bd432b83ae1e54356832b072a1ee45a88ad68613018418447c98f7a367c54c87cd1a3e0132185c75500121e0c1cd830b0dc21ef46db818b07261ee404f83570f921db44e383990f4e) (ReplayFast.packedGroup 6 0xe2437147bd83de1ef2356c01b00ba375c1cb839d1bd61ab46ef405d8dca139c374403d803600f402e841787221b6202ec03d00ba113c228839117b900f6228803d0df21dfc0b1801b0db20e5c20b8784807b1144227805d17ba0e5c01e87070faa1eb4356c163082f0b440ce403d807a1c1438184d91af1067626c8940807b13640b182250b6a209c01e8a210fb100f60f78b5103de006c26b84d90f521aa43d286ad02c604740988225033a16dc2da880f15e22c0c01e884f0a9e184c2e484170aae0da45a48b230acd2f7600d84d90d9e1b9c3758a370dba08940f78b51868a2bc256dc1ef18b9146e00d86cf0a361bb202ec05d15b52bde26b880295b72bdc560c76309c61d723dec1290f792ac63b184e50eb10176558805c866b11ec19a4ab195220e4400d845314092a462298a0694db04a456f433585a226ec19a4a21887a0b443d8405d80ba006c1c6839b13b71bbc27286e48f4f0e44503451b8f4e1baa02ec51b0722281c227839d072e136402e870f0fba276c3da451b80362814227801b140a1bbc22886dd0db21b9c36784d90dd607bc51b82250b6a203c30985c90a35276e0b182d11281017626c84e50fa61c143ef87870d6e1eec3cc87e302c6276c112854f101e172402e451b98ba146c5a44a079bea138c27287e0940b1bbc27186e893b713642e585b516921c04113822514ca024c6bd486190c21fa246dc7130912365a461c3e1061d185614d82448ba70f842bec3db1acd0ee61a68418828b051400242238072088a1bdc18315710ce61e3857c85c72844298852f081612c403242138ff61f743fc87ef1b821ed2077c8c30f69006e17183b9003603bc56d8213071a1e24673875a8427006c0778bdd1bd62fbc4ed40ef88a6114422780ef0426323c2cf83390f4e0de661687da86731ecc51087a88427006c229844f0726281438340ef85c6006c229845101de0ee426b84fb042637442db85b5109e153c1bc83390e061e1401c8d8f13ce1c8414981e504d60afa1bcc3b900360b8c229845101de084c27d8de103f1084e6e58393100a1e22077c7ef0f6a0e4c461401b80360ee4077838906f20dec673876104261d5a1bdc78f04261e121bcc2e30ff6084c3ee40ef81de006c1bc83b905c613544318dc71bea292c1bd8dd708b2376c1a2847b0ba62ed21bdc0ef00362ac41bcca6d06f20e3c3d982130f510de66f58dc70427027c1e38a06803703bc20784d706f6236c22c8a911582006c1c48dd10b6e213c10983390ead084e14988ed0a620e1420488df09720c1c69b401b9bb60d1400d826b1b9d006e17184d90a1e144423983b7012e048c1098227003600c42db85b512ea16343128827018a039c20d84390876021c07a837907520b1c0af853b0c2a1002560ca9101de0ee426b886307122f7c3c24a9191b6116c0778a6d16a1236e46d837b081e02f454882e719920e7c6738ac10ead339e1498ca899932a4407783891562375a548c0ef14da2a441c78b5195821ea2548c0ef14da2b046f54a6d872a0e246ef48db81de0ee4431838915821e121bdc2e301de0ee43c887f509ce1f9c1c4838f0f6a0dec23989790a1d0dee17184d706f520a63da87cd88b61c3a1bdcc3f0fb903be1dc8453089e20a446d84430f9a03bc386866d1a521c2a077c4d90072058c112819d0b6e16d44ba854f104e066421d801f038a0dec23d87c7012e03ba1bdc03902c606740f287f70f1e1d841498cc906f5236e46d8ab10df2201437a48db85c61e4438788db0e5920a6228844f0772135426c81f90f622ecc41448c39be61c3a021c8ed004a010a3e6c44f08a60b8c3fd8dc90e1d0ee626b84d907721f345ee89db11860e345a88dea9187135c26c87d51796339a3e6c8c30772114c2278451152229b41c98c8f0772230c229844f08a22a4453683930f9a1e9c2cf47cd8f9a1c32548c451089e1ecc0fc87a70f61230e1dc84d709f6230c5488bdd1ba216dc4278ce7071a0ce46f54ce786721f525eec3890726375256dc7ef0fea0e346f74a9189f6230c17383b909ae114c2278a6d072637442db884f06721f343814a6d8e0e368401c8de291870ee446189db9bce2b6c6ef48c3877211440fc87ad072637821dcc9db0316116422d83b914da230c26b8dd10b6e2a4442783390fb129b63d487a517ba1ec21dcc8c313b6116c22c83b90712377c6ed84d914da2a4609785b7101e18942e48c7d111a0ac2461c9db08b6116417180bd0ff21ed41a2876319ce230c3ee49db825e13546e18ddd13b6274438187b70f2e1acc4f58163056232c42e349db89ae136454889db16a21c0a548c4d709b22a4437e4de58f66232438d4ddd9b860ee41c48dd7196e377a6e1c3b909ae13641c783951bd6375c04f89d102c608a42db85b5109e209c1b583b71bc91ab66e186fc8773114c22784511bba0ee42cf870a8773103c22880bd08a6113c6ee839f06ee1ab427d87cd0dfe1a3c0fc83b90e053776229844f08a237741c48453025e370c0fc8705012e136411385b712ea1894062837918f937d66f787f4877304bc04f82e309ae136442e822713e600d42db880f077225d431285c919b631f45a980fd080207ac3574ce787121f9c27387f50302339a6f9cc2d0fb937c65d987069bdf139c3f34ded88a61d724edc03913b537ae3eb8de989ce1f4a6f3c38f0732)) (q (ReplayFast.packedGroup 6 0x35f43058d1d1b3a238c11a8a571a9d238e01280cd11c5295e1cb823502d60e746378a5708b20134562863b0d061ec41e485be9a3b0e4468e80cd11c2191268ec3911a39182e1ce839112ee35f430587871b3b11646ce460b872e0e444bb8d7d1bc20e5c1ce83910c1637d422c8d8f1bf137d609484591be9182e39f87370e7a0fd43054df98f5237de6aa87d89beb0e741c88deb0f561f8c4dcc3c91372263a6b2cd650e8937863a187d71b1e1f826e4cd550d890ba617486628b2714ec2c981789a8b2384331416b82d6192a68ecd190469314e439860713fa1ecc3f282dd1a89287e2918d1d094629e2475c0b711d525de6be8a1f18a61fbc3fa8391073a0e5c3f387b50fba0d5c16e8d050ff60f1c6f0808b019a273c12089770bf53416366800512261cb2629cd7d1a0a1be43c4878b07220e741cb87870efe314c3c24a4589d22912682ca1f1a0a0e441cb87df0faa37243f684e91bea08d40458bc29beb34146e487ed07221f7c1ce87ad072e1f541ea81591b970d5c6174dc99a0a287c6e58dc89bcf05cc6b64de1846a0564617c2d1185e10f26e4c2310466033458f86629aa30f545144d05943e35f4682870907220e741cb87050dfa1c0c1fa835705ba0df44328683158a013452b8de09a0b287c6be8391072e34146f58d5107ea2d346e087da9a0b0e746828dc907ea0b843f987b30c170b7409483c90c1628ca6e4cd05073a0e443f286b70f761e646e487aa9a0b295c02684f504f2379c1fa81291a09379e1c88de704da1c8a6f3c391046608c40668b1f0c8935461198231014e033458f864a94af098c1198231019a09040a68d50943f35f450f87330f221be43c4878b07220e741cb87870efe379c3c24a1f943e295c3a0465f8cbe208a52bc707073a1eb41c887df072e295a50fcd7d143e1d243a186f307220e741cb873f0e6e37be39e83f506ae0b741be8dd18e7a36a61688c50943f35f450f8da90ff60e441cb87e70fba36ae0518d7909ba277a6d4cda907220e5c6f58dc30fb536a61b183911bc20e441ce8da906c60b846d54da98d6e1eec3cc87ab0fca1f8427483c7145219bc33d86750cf221cc2e785510c4a34746e88d4d010a15a42a2815b02c235ec6d4835b139d287e6be8a1f07220e741cb87e70f6a37bc3ee4df3842e35e26f7c7f505ba0f2405188dd0c7218242248aeb1419287e6be8def073a04a41c883971bd61f5c3d48d550fb21c84246876d143e01326f7c3911b1e37bc09480a315be01326f7c1290792028c46e85c705621c8c13982651ae12376405881b11b937ae1cb87d29ae3094c11e81d983b235c26f3c2dd14662754304438789ea085c2f4402980520e1a6f1c01d00420e0a676c12919d937865a5870c9bbb0f240518a1c9bb707b45324dd5822e04942a249e79af6028201bc1ed006e279a5c0c0a31701374613e8bf294670fd463340a181420892217c3db085d047616888d7103628cc4c240d5823a1072011c059020a008c06a480387aa140c33a8551100531be1fa835705c21ecc09483c905a231bc20e430b87ea0c2a2e1c4e907aa170a6e5c26d0e49298653087da9b9313a41b249b98aa226e26e3c44f0f19295e3ea835714ad247e0b182d1123d370e1fa8dc18252359a6d5c7e50fb6363e1fa8d3696971c141708702916f2d2c45b88228cfb09e442a867d1589359e2748cec9a6f0d5c525408589d20f1c281867b0b7219bc4398225045a021410c80a50a7614fc2b48a6507f227f2674c12f09aa0f1c420851d110533763ee84e50fa533263da84e50f55323e32184e50c892fbe00d8dab0e912f76149896303392c8e17989490075292e0518c3c93ab235c53e480583a2257a217c3e1085e0c3a109c9d50a0100f609b813300c9006e01e8805073600f410988050722006c26c8a4b0526009411f88ed047a14c405b80b503c21034032830d026e12e461482c2900b006c109805d0daa339c26cc7a71409084e26c8213072e135c2298451100a1d4437a875714af0b440b18a7b0c66213c051836c89b3006c10988050da9084e00d821307120e341c8838f0dce1b8c36e84d90dda0f1c57b8601104e114c51b8a7a89b3006c109839107121b8c1c786dd05a2135c2298a3714f618cc368884f04d61362109c01b13b60e5c5ee839b073a2c8c2218a57089e13941094b2389762c8a5efc7f909ca1f8a591ca211606084c2728b230fa52f7600d89db072e114c228839b16062f7c2728bdc97bf08843da87dd0e1e0b440b1843d0c66213c6744bdd8fa61eac38282d102c610f4391863304d6213c6238af696a31fec27187f2964737043d54b038fde13943ef4af188f62ee2510c7fb09ca1f92505c2d114dd27761c886d492830e5c3ec46ad93ba1c9226ccc4706d100f601e8a0b0722282c1c4801b09b21b8c22d86dd071a0b4437386ad0dda250467782269417006c229805d0736006c229805d1baa0e5c1ce8deb1bbe1ab46e382d112821364051822693bb1224187494189ae16dc2da884f104e0da43dec90b08711ab626a83c713ba2bda0cec0251422282a01ec03d071a067228dc8b70559067601e801b033a0e6c02e419d807a0e6c0ce844f0a3506761cd801b146e006c26c82250b6a209c1cc86dd14f610ec66e86e2807b006c01e86ad082e1ab400d83910d9e1b9c51b819d0f7a1bac22b86dd05a2) (ReplayFast.packedGroup 6 0x5cc23fc49d1892253a0adc6bb0f361efc25d87071b422d940ad816108fe253c33d85cf0b722db4636447f813e11fc23b8b330b8e2db46368895101e0efc605c67514512cce405893d044e0efc5994b6589d2027c4b38901101e04ac33a8a2916ca325c6054b7b80020dbc139827d04f6021404f89d10f421b1c3e587611a021c34229823f047a2dec3f94d01825e07bc5a98901129a171c2e4815b1016160c643ca7718d92dee0558173093a336c22386698bf215fa042cd7f0dbe1b6c34586e70dda1b541e38a290cf6173c33486cf0e02018e03180848cd3114c11e86e902e63402031c16100c50dbe0008d7f06de005c6bf836f0fda19a438384e908a6321c3f446698d761e6c3df8b7a86df1b9c37684e9078e28a4337867b10e6173c5408b490dd2068e22986ce800335fc0d186e30faa04bc1b787d90ae6013427a8279042e36fc2e285c703aa21cc40589470a46072c23287970d66212c411815f02ce023400045738ae6151e464872086df068c3ea8d7f06de151c2b9c2650e410dbe0d187d51afe0dbc2a3c54700990dbe3ea86e306de09cc334872086df025c42a85c7101608b40b1870310aa171c40585c510e6114c11384dd15021f5a0d1cd7f06de1b9c0d185730fd61c9413281210ee615ac3738a430b6e25d404f898108ae1eb22b9c72504ca1dcc13c857283470dbc0d187eb11921c924bdc51118ae25ea2b5c4590e0d068e6bf836f0dce38dc13982790eb6013412a825301ae068c090809f0d761e6c3df856b0af62d3a2b5c09f0b12202c46e80e514d6259c1db83c107a6003c26e82190436145429f84730ad538de6bf836f0dce15ce09082b10b8a171c439880b14d6259c26e8a810fd2114c0b1870686df35fc1b7809f025e15cc13e8e390b8e15ec30f82b71c6e26440658b2100de2994513c575144d38e604f8d8f87922372513cd8f079238e22b5c56b0bd525ee51383e28ad7126c2b5457386de35fc00bc12f013e0ac462d85c50b8e172426e84df0432086c439880b1036160c496852512f6259c1658e3713220fe400b85729c830b541b84e3f878a0d0c2114afb98560ad45a283f915f529b61fc8c9286df35fc1b78279009a29b413286d09c7b237430f4a6d84f20134139825501ae1b4446486eb19de04a46c783c901ce1b942c4861f13420e3c36e436f9c7a35fc1b782650dae151e6778a6c86df38f46bf868b0db61b7c46486eb19de04a41e488550b8a171c43985891016206c076822d044e003c26e84df0432086c4a2852306de151c1f8849b063a17ba71ecd7f0da136164058d849c77171443989449c5715e42c188730b9218847154e398166388610d8e2085970b2c163879712f61b6a71bc01d0d66336c3454d7f8c1635fc3b14bf181262fc45c94a578b9e16e415b89e714ad386608b80a09aff38641cb8d7e99ab1d743af87591aaa1d42050c5690a8a33540504e35862e01226bfcd7f0c161d5a6bfcd7f0c161d8417083910eb138ce39f838f0e6d03561fc80d49c43024c7104b0782620ad403b8422814b02945834c6198c22682442c88510e92e4e0498b929c630ccc19885269aff28cc3058d7f0c161d5c3a683911b1e1d626bfc72f120e1c4a5d7cbaf0461337e1fa8cde84af19d46bf410984a6042412b4e2f87ea33b26f0c1291bc138b623987b894970f240948c7509b6292a3b8c2d10ee20bc25a2cc93168a148a715cafb056927be4f7862894e7024c5394e298e4e244c50d4e2793421cda531ca630e51042608480e08ae312740f783f507f20ad40bd85c5068a0d2c41e85709c4b23243a2406389d20f1c281867b0b9e2dfc2dc854500c60212711c8c90ebd38861ad89f29c3f09cc70982630cad387627a804c9c3701c421146578e2624fc32b48c387b6230a519c3971465382e0f78c6118f92e26489800494673864305874d0c1628cc37a4a4b89ea30f4026808b05f128ce305839114661d846e1875894670e741c88a331c261d5c3ac875107ea0d5c43a8a4b0c3e1cbc40d82631c1608ca519c1290e9e1d5c3ac875107920fd41ab841d18ea1874314861f09e213cc30388730b9e206c5198527056a0da416e81ef059a2e22423c84714513866305875a965736a4519407380e62caa70bc2d708793856168871a9c2709e43a54cc1998215a26a2c22d044a10f421d8219043600546a2465f89de197a708c2dd1c1f36a45064e0d88220bc2705c08b130d26e609489b89c131c94703c76d04ca1244244851107b60c3a030c06106fd37066e087469acb35943a14e059bfa1c9a32fc2170cbd20b626e882c9c0708fc11e80ab02e628964e082dd14493806132871094a707bc5294dff9aaa1f4a6fec7230e3635543944dfb84c21caa669c5cf0b72376c4f3c9e70436334a6edcb7f1baa0ac46ed82b69bf30f3c49e4df58ffa22526f0c84719d536761fa88749a9f098c1184d1d9a3a1a026a2c31b05b134762aa8cea965701dc2104a5783da15124bbc3f11655238e46e85c68c1735f44bb860b0fde1fd452b87e7073a1ed416e83970fba238c0558a0d0c1a178422c87f905a235a261dcc3b05e5201e053880698df05a40d081fb040a019252bc0b711c72384321460b8c1625dc6be87e911c6351208dc35705a2046c4c548e387221f7c1ce87ad05ba0e5c3ea80ab141a18342fc845913161faa305c39d12ee))) (q (q (ReplayFast.packedGroup 6 0xe4064811d0af50dae00e856c813b146415483630aea14641548363013a0f1c2748001002202cc097899308460ee403b836a877309e402682730772276437887130bda1a524ecc26117c208c4423c16d0c790ee664183f5025e09cc1e384e907721c8c389823f01560e3c38d803901922e642bd43b984f20134130823102da0cdc13c804d04c208cc045812f164209f413d884703de0ee447b857b15b1211e4238279009a0984118816d025e2c8413e827b00320ee24c9c61f0aaa29121b5c503107e2d4a04ec51905520d8c1b58574805f02740174575800200440598d7f0aea09e402686d10d3309843ca4575802235fc6f086ec828b11643a240b393261cbc1398d7f0da634843a383c709d222043798747078e28a433d86750aa615446ca80b30b9e2db2059cc8307ea09ec13e87390e6a1a5c34c8a650ad215d40598991028a30724c9cd7f0e8e25be27488410da521ee4338760877315242fb83c709d225dc21183b9112a0d3423c82d11a0613fa1dcc481077227fa423c3c709d211ec27f887b0cf2147c3128c8286d713a442040119afe00441b58846928b013421fc263087d211e392881f84da1e560548232887f1e54129436b80220dac21f82630a9701341e4809904f2152a32bc3c90132152e09788550a9605862e68625025e03540b0443f802210fc1398279009a094c32b87958462009440046a5825e29dc0f6896e887f0dac0088c47087d17ce0e281f68b63264c120454b8b9217342c186251c36032a252c1f306962a0a006c2c7001a07bc64982cd007d10fe097843f094a03542a5807700de276206ac3f901aa31d430f8571903627322a5c55d094a04bc41d8161884625dc2e285c70b9221cc40d858302c110fe09782b50b8a171c2e485cd10e6206c2c1862501aa108c21f8071019612960458232887f108c4bb809902c32ca471880cb06e2273459382c702c10bbe711871282c30bbc042816087730c4418a843e82c30d342f985f10ba2159c27884a480230dac00087410772058400882791c020132008c12f00221d144f7851480230f2404c812f09760ac42e385c90b9a162440d85830c4a03b4008837082c300041dc86f30e820dac6bf84590e8a058413982790e5e013411f8255020e0ddc6218e328a2b0f240978d9d134238ca0b0c0010e820dac1dc86f308b205841db87410a2a11cc2a5883a82c31d140b0855d97ee18a20b0c12f083a26841fa8e32802300440b0449b856a07cc57d43b986d600043a0812f0e721a5c0c5849b1b460adc2e385c90b9a16242c1862501320f245a08d9d13220ee407380d514ca021c3ca431d863a2f5a1dcc00107721d0224dc9ab08ae1cda1dcc7450316368c09787390d2e305c55685cd0c4a10742b88b9e86d735fc00086d307721bac373836b01162a1c1e4845718721b721dccd7f00021b4c373847f07920ee223fc27304f21b54026823d04c608c40a68658877300046bf86e70da61a2c36d86df0772022c0948a4b07e20fe41fa86e5071e1b744d0861d0c52187c43985cf10360ad4615837103e60b345a243b9800235fc369836b950e08ca18fc09f078e361430f812d1c3616c212bc54914f217dc1dc4017839a111a000c257002e00040b186f90e9a09cc35242578002095c3c6847f0002095c6bf87890f0a1b643c6809f079236142bd898308ae1dfa12bc0010f0a1e241e480010f1235fc3c286d9013e361430f89670b6e213c50e836b0f0d005e000831f002e1e340b1847e82c30dc421180cb00e22c9c177834d007e15742fb40179afe00043c4831f0db21e141e4809f0d461df43c088dd0af6187c34080170c0a16e453584dd0432251429183f904ae128437c8161190d0dae0918423068a29c218fc0011afe1b643c4878512ce16dc18f878d06d611fe22c86f886d70f2404f884f143a1e1c4ba898314e10c7e3c48d7f0db2027c4b385b70c4a16bc439884f0792005e57986a30efa1e041b584db0a4a148c1fc84a10936005c498877f084604b458742579502114c3c540858a4629b42924017943a0e3c3c340019afe000400b86e30faa1f6c04282570fb20c7c23bc4590e050c7e4f587da84af005c0008d7f0dc61f543ed80850eae09cc27487b70f2e1acc12b831f0e0608f4229817308f611fc3eb431f83de05845a989690b8e11dc4058555103e2b946bd425784f609f427487b70f2e1acc18f81f314ca32cc4078256863f2d4c4b485c708ee202c2aa8cb3103d021627487b70f2e1acc41d8cc50b8a171c1f8887310161554291894f1452118418f85eb196617ac0af816700c7199c339808d18b5005e000808500c6005c3f687eb108e058c2b5484792ce203c33a8d5086df04841ea884682b713a42d7880f10e6172433a852305622dfc5b6894f145204642b4831f08c20efc2e84017800202140318d7f13a2005c139876102b6219c386415b84fa27443e586c7013e0f2446e85c70af6376c5138cda805f00bc06540639afe1b9c376815b04e609f413d86d51a920f1c514867b0b9e1a2c36d86df0d9e1da4031415b878e28a433c86250cf6173c337887309d21a2c36f89fd0a460fe40ad818b055e2c1c0e481f682b70f1c514866f10e627f41fc86790c4a19ec2e7868b0db61b7c3678b7f160e018a042c00106de09cc13e827b16f602143f6875b02b6114c11e87e908f6) (ReplayFast.packedGroup 6 0xb4404c8bad0af6206c46b87bd06e121be612871a90830f7c63d471f975a15b64b68af488cb15b42328bd30ebd18be2488aae8bff09cc7098d1104a614442878c57076211b4557456d97a61d12232c45d071a21bc01c836f0fc60264216c71f17590dbe0f7887a82c31d1439f898b05ba30ea019c00d073600ca0adc2d1087a18d42dc8c26806700cc36e8363146e0b4445e8d80806715b4006815b0daa1b74369844f00661ba41c681610dca02ac232415b801a00640ad839b0dd61a2c36d86df0dba28dc45b804d06de334c31a436f85a2333c239876d0da1056e0ad800d073610b43694019803215b41b3c21f0dd90d2630285510b7219d45358967129e16ac10c821b02ce199a172c5030c5e19d200cc00d00320e6400686fd09d20e341728704803300341cc801906920e34006434989d20d2200cc01906ce0dba2abc5570b910d9e13984e9047e02ac06ac1210132210442b40198032113c00c80d502b700341cd86d481ab056c006839b0dd2058405580d50481056e274800d06ce113c0ad4367871a115c1a4c7590ea20b9616885fe82b709cc0068033873608fc37480ab02c1006600c870d0fee056c1b380330691046608c8b5c80670d9c0ad80190e1a1fdc3b087cb0f421b1c0b1827d04f609cc04f81ef12ce0b9401985af0b6a18d453285690a9e1a445ac84f306b232aa453c2d11536300a1b3c019001a1c340ad874706ce1d843fb81ef07321ecc01c887b977a155e2c1859d157d0d9e3fb81ef04e61d8411f823d073202ac0b987b3013226620adc0190ada1bb200cc15b0032229a172c5cf05c9006600c800d09d20e6435243499692171c4058b4286030b1c21c41838ada1b3a00cc01903de288c157401982b609cc180869b047a060c00c430183de003443d83010e5e0d0623d81631ac20d9c4eb43018e9e09f427483990ea2215c23d8bc5138a155c168867506920d040ac855119260c0411a487b9afa056a019c12b16da00cc2e485830b3a285c0614699856e171c4a6869885cb16e45b68a6b165e259a0adc15b0ec2056c17286f4810b021411842e582b60b943af47d1973a08c2172c2e50eb9056e0ad870d0fa21c22420c9b701891f46385849d09d219b4280866f107a21cc54082731211056e420815b0fe621ec3f846998aaa325c599415b90821f443fb86990e8a027c274879f0f8e1b0c6d2822d101e20ac0ad85c90cea11e4240827b04fa2db428183bf16e11a6634c88a5809a09e41b74699817a0d8c34c87288fa321040f78a8d009a294c4528747013e1f42452c0bd06c602743ca487b89d221b6434883f907e215a39dc73b02f11f460b1822d0b5e203c41e85c90fa228aa1b3c82b06ce08b2423cb9d0e512106006839b0d9e1bb43758a530dd11a9637e866d1379195e1ef850c8abb13a42ae45ff86ae15722bac4310c4d15b61cd800c8abb0f545cb455785a211ec5dc84408a97241c39142c98592111228fc357067514560c0838d1571126e1df8502885b0e3421686e908962ae2216c00d07321b741c686e50d9e110c21686eb02c202ac11f84658482077c0b981871ada0534645442d801a0e6422185fe8603022c49d416188ae0e3436e8e110dc90356274817301aa19bc42b40d5907a21cc54086eb08ae0e3436e89c10dc902ce11a8085810a05bc68b4085908e1bc2006c51905520d8c000800d0e8235fc373808501661c94136836f0fd902ce0068663001a1c9428c82a906c600045338740810b0aa428c800d06c600043a082790ee602cc1548519001a0d8c000874104e602143ad40b384c21c92042c231047a00460a68662801b02cc28c82a906c600040088d7f0da602143a3816106021bcc22c8745025e1ce439a869701320f2428a80d50c3e15c40064301855214646bf8363000202cc042874702c21b4c04c846482c309e43988e0104e609e43988711127e22fa059c0b30601003609784a502c230ac2b38557056a31d41f8842d0c3a18a430f88730aa6206c29180cb001a0dc2216c12f094a058461589a11c7e126c3448553085a032a059c0b30cad1196352883b079205821dcc8a518f90c0615485191afe02143768a85002102ce04280b300210b363128b20816709e40268159046202761318dfa810b027415485191afe0d8c000808512dd027628c82a906c60004042872f04e608f40088d7f0da6027437981810e8605cc09783c709d228a4441866f0a3e21b204ec27d04f61ce409783c705c228a433d86750b9e154c2a88b6d16a636540c8836b01910216274801102b20214420812f078e13a413d827d132608d45908c830846022c1fa88f71426171c2bd835b16a6264403b836a810b0f1c00881590a320aa46bf868b0db60b8451486e50cde0e3c43986dd046a022c04e804d04f227f41e38a290cde21cc27482790a460fc433c86251a9a19d42a881d5139e0dc426f82cd128e021450f81cb08ca0c0204ec1590462098436840118a320aa41b18011013a35fc3768657013a14641548363002202cc386827310f502ce28c82a91afe0d8c008809d0dda152c1e4851905520d8c008809d1afe1bb41dc855d0a320aa41b18001002202cc04e8d7f0dda04bc20e83f50fca0e3c3d9872b04c208cc08e808b0af626021dcc2730ec208fc0558099079226445df82730ec208fc055812f083a0fd43f2838f0f66)) (q (ReplayFast.packedGroup 6 0x136636a846589b2119421f82a9072e1464381845307361f5c271860a828f138c0a3446589b2062c21f85190552119226cc43f0dc60e2455c81550cb111961cd8a3309ca0e446f540218042007c224443f803213940068519087e113c26c443f8dd60e443f141a3890210e207ac7e5016e1bb2043c0f5010e0daa006c1a3001a0d241b6c01b00310d2600c84e30a51068e1a4800d034617242c180190036138c3798bad173d0d260d1800d024212ec00c801b1b460ada006c00d0bb2068c28c801909ae138c272836d02420d2422884530dfa1c1c1a288d115410d261a4870886db0e34548870485f309cc13c8944801b0be41b6800d0eb6068c26b81ef01322a8461e86050a3a36b21b6c2f90346062c11084bb0a320064560845108ca1d4219ac09905a22eb4453857b02ba059440d88d717c60db217cc1a303de176428c801909ae138c17c804d04f238a419a838d08a210fc3d68aab182d10fe2ec85190346006427182f9009a09e43d343358a32068c2ec801909c60cd471442f983de062c1318d4f05f2056404586a5066a0e34228843f04e607bc45387ad025e305c4b885c9015616742d846a5940e35c41c682730fd204bc4b880ab154d176625d801909aa176443684530e1a1144352486d8032138c26a851916a2281c1c78b9b0f5d1e9e0d1803906dd17660d1801909aa21b410f4335817a0dec64741a38346006428c833507222ac223fcaf108710cd60d180190a321e9a0d1c0190a3228140d18019003614644ed8335071a1b9c23f88d50bb10cd600c86ed0a320cd42ec48d583de0f240948c608f4f35f43d3447f88fe1b4a2ecca0508a21b72252c3570bb104c609884a48cbf006c32f425796c6095a2ecc4d70bb1229600d8aca8b23006c2c843a387760e8a43dc5b316d121c62738a2480470434011484184362fc2001c00318dd1f162738d6c8a3f139c28f432b826e31da18cc26911a90bb602081a0830311f419540938126058610d8226824b049415b41198242026406240bf825607cc15a4033893a2f140f781468033006422c80bf00320034019811902c21a24006416188b60e6c28a87ae8233003400c8ded05a208841cd8515071a1ba43e186bf0f3a1fc43f0809f17b2261c2e386050b7206044124033817e00cc00c881d001a006422d839b0f621b743c986a90f4a046418c4033806602fc0b087c505a22f64340857b0c721d7c580804d013e1d7c24e8bc702421c4c065876d05da38b23e2c0bf05a200340b08bd90c72027c05e838d0aea1f8c55d8a2a82c300341cd838d0dd61b94051811a817f00cc05f81608b2b048404c8997130d0586006801902c202f42ca87430a2a1cba2cac01908a60d26483872682c3114c2ca40bf80661f141a4800d071a006405f8161103b116c3a8446b88d610d20b0c0bf003220743af8099023502fe00c845b017e1cdc483871a817f006440e883905ba0d5c168874502c2262c08d80bf181d20e61ab82d10aea1284045862b170a08d240ec54b0e7d1f16019800d00320e6c39dc6d3120e1b42344c3990ea115d61ab8987094217ea294c4530e8500ce1a4803289430b7430389fb19490d2622c8018830309cc13d827d047a060439d411984e609ec13e823d02e628ac32085cf0b720462019c03309421fdc3a285750f3e1f1c361801908b61ec41688bab069214a45c985b5101e209c33a85fd159236dc21e4575903a0032250c0330032003434480bd09421d1c2ba87f30a2a1d822bac019001a027c207845b0f662f943e244a18d1215d423d84e9017a0064006894f0cde19ec33a88730b9e16e42a88b131072148c4fe82b1094203cc5cd873b073214543a84839817a09ec13e873b07321454397875105a214a239dc6bf0f3a1d0c08cc96714d6059c0af867318da046463845758aea0062344c00d0e760e6c37643198146209430286891502137426d84f109e6089c40785c9055e0ac40f981eb022e0c6444a48258b9e16e415782b103e607ac70c473b803215d400c800d0e760e6c28a86d48e7700342cac39b0dd115d60c58147893a11ec274894f0d62369c5da866f03e607ac196883d10e628ac291801f028e1cea084c59502f100ce08480330fee229400c8be10e5100ce0848019006600644128183009a13d400c8b9b08b615d43d74825809a2c045ad86888307114c3f9403397c2116c019410980320034084804d030620761cd86ea830700341cd84f5001a1bb41cc8b9b0db9042622d8be10e5200ce38d872b09d22e6a00cc033001a00640c181090de61ef440785c908da2bd4026446d88da1bc23deca4312ce01342368db2821300cc006810903060e6437e838d0e0a0b440908099120618142a980c501561bd422782411bce1c22084c00d003200cc0c18109009a09e41cc86fd05a20264412881d1205191e54088711315042623682630a1e144462b83d90211060e019818288db09943b68841091214441ec8b08806700341cc80328213125423681088907098c700403380321ef4019883902c6259c2d781d51212013427a8279042e092c126887b0b6a209c35487a5013e13ec09080d91172079c0f685490c8e058c6dc843d08c6120a484c839003200cc3de88bd82c621ec3d884fb1bca22de132871a90f707bc6cd4839806630b43dec03300321ef439b8363107202f43ca47bd8032) (ReplayFast.packedGroup 6 0x1d7c3f184a30fd517c609080bd097617fc2f844a388a6128c3f845f18ea61d3c34d87590eb60fd42f845ff88a608fc083825504ca3814392456b8e5e11643168d6507261d02254c51908ca2fbc00c818b017a0aa43e9873d0eae1acc3db8797000214543eb82dd09521932232c4fb05f21192236c46d0ad60e240a3457383de00e40908ca6828f17fc00d80190e06058c0a385730b3d17fe39e800d0e22120c712456d82c615b22d1c3930e0d15b665a870288db09ec13e82730ad611b437e88bd0e6d11b628c8bef0ada11b409785a307ea200c65b86ff0df61bc413288c90e1617c663e86290b9e16e438080a08b4732dc382446d996e11b4383456d817a1cbc3798711090600e446482550e8a368c083886917f609122b5c2f904c617fa254c09702420b7413d827d006200d42548219044e16bc407883d0b9231e40fb82b6869f159c2f8834e89470b741fa8273047a08fc0b980ab0b460e0a1fdc0250ad50c4e230844485cb048404b8ade828f00340f788690f5220d453a40638e7a2fbc00c402f887e00bc03181470e1a1d8405e83890d910b36055817310e1051e17280630ada1eca031c02f0712018a039c5b91881018e172802f087e051c1c9875100360b3403986a50f32018c436407380360b34274827d04f61d3c34d87590eb604bc1fa888307960eec189816702be01ca189c6b109460c4c1fd41478c62051a031c15f02ce13a400d87990d6e1f7c41d8cc50b8e0fc42aa894f1a9616ac03142cd89d22c4c3df8687025e0b32039c8d10b5611e433d867912d216e4312807318d923462f58c9d0ce614fc01a808d13c9193609080970c9921b627486b70fbe32c42e3883a894704ac2748cb107ea0d1c479431385ba13a400d812f19620fd44ad83a30c3e0c4c21084a3068e3272326c01b019627942bc84df0c0e20f46e2837c895309ec4178a650ce616021fdc27b04fa13a400d8a6500ae32cc32685af101e21cc33a894f0b56120425483fb0a411a963ad801b0d49200e5948aa91bc518c61728163087e200c2d6863108f2120435487930f4a058c21f8d9b19a607b433d88ab1939200e2b682e48c7b058c2d6c121012e2444158456d996e10fa172c02f07120b943b082e50ada1c3421f80bd0d9115b6172876105ca1d1c31e87ed0f661f9428c8a2107ea10fc09780390b5a09cc1588ae30b8a02ac629856d100516b61fa843f025e00e411f8e03047a02ac2b681730b5a032231ec393005d15ae44880048693108460282f485cb00bc1c482e5069200ba172c02f07120b940a3c02f087e051c2b5863d08a61c1c6e187048c7b1f846e187e88ad702f42b5851506f618f22b5c0bd1aba1c220a3c393028e21b42b58dc308b21c12436c7eb1b861f8a305c4590de50b96172802f07121eac1c98dc30f590b9601782e507120d261c987591b861d6a172c2e5071200ba172c2e5005e13a41a48799072638bc3cd4349887e048401c84e9069221b42b689ad0c16079c0f6833100a60bec17e82ff19da0e4c5b7456d887e02f40ac856d114f1c9c1bd86948c17048401c88030156182c064801f0b5b16b42bf486d87261d041fa8dc0900708fc120827302e60ac441a819886930e4c35b87bb00721f7c401860a85cb00bc17283890ea210fc3a9874f0692138c27487590d3623421a4c7530e9e1a6c1a4875885cb10fc01782e502b221b439b871b04620e4c13083890f5a013433e87aa90db00bc1c4886c8c1704842748bf513d203240f6857b0aaa182c280486d887e00bc172839310da10fc01c815909c613a40908903114e33ac35d879b11a1240e39f856d0e45234616e815d02ca048445385010b5622ac21b84810bd62f3c628853f015a0e02453c66f0cf620f42e78acd19350b96274839307120b943d68e2f0f551a961fa8cc485cb21b427486a5058e1e6c1e782e490db0ccc3dd895b0f7d1a9609084e30d4a00843348b288d4b0d2435287df100702ac4948de08d4b00e409089ad01922fd40f6857b11ae155421d860b8b5622ac2408c9c86930b7401c8121135a079c0f6834907860f5c30585790b322f44064819902ea20ba305c4e3107a21cc22284a307f632744fe4349824200e427482e514520b4c337867b107a173c2a98c9b1bb603240ba8ad2805f10fc05e802f003600643ed83490e06182c3eb87570036146415485150001182e00d80190e06051c2ecc4590fb115760b98c9a869310fc00d8019196e1ea2047c2cf0902328a019c3490e7900be0178803087e00cc271808f0307114c3eb408f89c6060c2718ce908a61fa2019c02f08b200ca017c803087e176435284d70aba1cf434b87350e721d1c39b86f30e8200e416883c7025e2bdc5d186050c02154419f8553104e188467d802f14f610e44bb808f18d5157630584e30aba113c3f9455d887e157467487ac8abb135c168855c8c171c8421f87a90e0600e43054803900611644018033071a16c2019c0190fb61f6422980330fad200e21f85d90a321a943d3c44f071a281a352c0190e7a1ea421f80190e0600e4390860b977615b621f8121046208d4130808b009a15b406545d98bb2003400c87f70f62135426b88028bb31f6c38187d909d211ec5f688688b63146466e800d17bd14a60f681248a3b085c02644d987220e6c5f78d7e88cb387c3b0443f89b20e5c21f84650ead))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cbc3a9874f0d36027c53588e90a6216bc2db85b5101e1d641f6860712ea213c3098675143a0dbc2d884fd02563264232412b89aa04ac19888e90a4d04ae05e83630596027c27684eb02562c722d8c0f101f6304a095c9f107a2027c09581f30d310ee62d684dd0ebe0c84139852f095e14c41f6872f07721d7453585af0c0e147c344449b8f76126a2d6c2731a2a0ee22d1c73f111e1c122b6c4570f4e113c3da87f5071a15b22cec75f0ae7116437a45478a62101c05d4527865e319c3dd43218642013413a82770a8e149a2b6c8390fcd149e000804d09de15b43f7812f078e140c44186790c4a149c3f783c70f9e1b2c1bb838f0f6a35342a4861b08020b445d5456d800201341c685278a4e1f9a2abc5e105e9151e190804d04e6155c0268547195202f41b1856b847a08fc298852f17d2043c226839f081a115c18684b88aaf09cc2a384ef0eb604bc1e3888b1105151e05e88e90a62101c64887590a4f0d5c4e3432184e60c8419885270f7e10fe0978099087d149e00087cf06620cbc47487bb06ae02641ea8d1309aa30d228ac3b3114512fe49f866286430484190449b8f321adc44a446d8bea1612232c1d109890ee64748758864309cc19085c7003a071c15b432187aa0264000881b11ee28741ea858901ce035c49a83b8803b0f5404c801d056e171c18ec81b0aaa292200ec0d5003a0f5404c83210cf619d42a9858f0aa2032c076837100de001c18e432181aa00741ea809910ae14244e686050aa6163c06580ed00de001c1908bd681ab035426d8bd4887f23dc30f8c7e877f15541b6881b0a0614245078b6109d60c6c2a143b98e5a0dfe39288e90e450dbe1e8889686db13b424d427d84fa10f4635843885f3085c51f427d877e2dca13dc26104f32eec11841d9829a2ae20c1c08701cd05ae04c8c3c82a3230c288400d82a2286a000c00d071e0002031c1d904a50006031800d02d60e540004063801a0e5428c846d00c610fc05e8231157205343258519191e00620bdcab900be077c6484063801a0e3c03140bf81be0392031c00d08b600341ca816b02f602fc000c51905522fbc0008062817f05ac13c843f03061464131827b009a2ac405f80190fa5018e28c806284f705ac13c843f017a060c27d82a904c60be40268141107602fc6ba85c70fa60edc40d8019013220c213cc51908c905ee0bd8702832733ac04b8a3a8307060c1ca800c830700341c781830a321f6c5108018830705ac21f81830faa370c3e941838a3200646748b0282d70e6400640bf84f212fa019c3570dc2290a006c00d071202fc21f803308b2114c0c98147817a0fea019c393001900be1a28c72801b02fc0068033001a0db405f827b055214645f7801907721cf421f87d30bb21e5c3db86b3017a20943208757131614543eb400d817e09ec21f802f08b209f40a3804d09ea003435987970faa1f640978183068a127454086870d0a18943098c7d191a1e0c264414797c21c84006c00d0032138c22987f0805f02fc13d802f0a320e34229837f140e00643e987d7028e013427a864708b20dba0a3c16b1a9d02fe0a380bf02f6128e1c4870282f7003400c870b09c6113c3844147817e0e240bd8527005e10fc154836d028e013438f873d00360ee20bdc0bf071205ec017843f094601342ab871f169a151a2abc7a90032138c22787ae8947098c46487210032098c46484e3089e1c9a1b6c73706da1ea20bdc43f017e09ec0178527094601341c4827d02f61c7c3ec44a38aae0e2413e817b0945155e131838904fa05ec3f587d9025e006416884d70466205c0458553130105ee01c800d03de1acc3cb87d5182e04bc1a289a30b962694705817b059e10dc30983f907e225446494527871a02fa251c59f0e8909f63d4800d0f61064e66a875a817f09ec017843f017e013428c819317de006413e87050e06149c20785a284fb064c13e812109462a246df44a38e7e19f43a043b98a32000439e42e582c62b54426427d8a32064c5f7801907260b9439e419384fa064c3d583930cfa1eb20c9c27d09460ee40c945278e0e12fe09789a887730ee4392867d0e450ee6136890f06e70dcc11941938946064c382870b0e0e0fd4562812f0771064e251803909ea048425f82b50b8a172443985830b3a064c54a44bf83de368433e87e28953155c15a44a3872609f605e837f04fa0e7a232cb0300321f521bfc519199200643d4436f8b6200643ec427d8a3209f43d38019017a207c390427d8b62006438187d900720dbc3ab40bf88ca09f405f837f0c7a1c142d183f5012e215471d8c5a86ff120c62b850f0a221214177c3db158502fe232827d072602fc37e863d0e6d02fe05f8da50b5a1d1205fc51917de0bbc37f86fb0de61c1438383f5025e0d147158c7d10f233e430e86290c3e181c43985cf11ae24b429382b5017e136c25f843b06fe057c41742ef83de048415a85cd0c4a15cc39f8d570e8109f61318465181a02f413e86f50ea21d643ad812f07ea382c17744658a3211945f780190e061cf42b687a888cb02f428c846508db2ac400c875688cb098c13ec231004a227455c427b805e10fc13c804d08da119413d838900671464154803300360e34000427b84e602f413d8751047e041c45b825484f709cc2368465095215ac28c8bef04f609f41c985f108b2) (ReplayFast.packedGroup 6 0xac213850d0a2206e4378442581321ec4216870a871700a41cc838d06c602f41c584250546087c69982a1087e11a605d8334887f241c21f871b01322f94393443f81321ec43f8859515d61f12212c38b00520e3404c8121003a0d8c05e87e3021a087c699854b066a1c1411c81ef12e50e2e014838d06c602f422c83351a6a34ca19ac23f04820a7c0c3814d11dd00a6014838b08a60e643a7869b0ea61d4437a83350ebd0ed635b87bb0f321f8c3d583350e090e2e1cc8029024200741c587510dea1d7c0f7843e87170e3404c818b0eb21d742ce8be50ea100a612882a90052115c25d80990eb2167421687508547007409080990219094604c8121003a087c086c3d5056210942b885c6820f1584024402991d2101429681e3159e041c151838b021a00a2083c107080a2e1c474830f07b20ed41288510887f0ab44b68bac884b20fc158432185360c82205ccf10f590dfe14d837e878b0f147204401842e1d2a1dfc01d17d60132017c3ed005d0916535883304890bae0268285853614c450c824484c711641c6845706c6168a0bdc17b030d063614d823c80e327bc4d0401d800201c400e83770d9a02f43b1809d921a2ae2016c21713e50076038800106c600743a4809f013a03bc3fc8d8f025e000403887a30f9e1b2c2e3857b16a6071c01640ef88b2115c077409d800201c43f3838d0fdd0076139809d047a112c0aa846b00e200043f3801d0ff60d8c139818d04c61dec1c787b504ea1fbc09787cf0a1a0edc04c814f0c0a26320a7c0990aa6053c065418d80e200041c687e6829f026409085530b1e046407380ed00d2021a04ec0010ec601c6038809d04e6053c29883ed1a6d053e038835706ee09cc0a7852f013a027c00e8363017a0bac089828506fe013410b89f3076e14340c6846908b210fa1bfc5310b422472175c0bd06c602740388273029e14c41f68357013e006c1bb8c1301560a1448e804d1486085c2d785b70b6a27cc4f28607109e209c1db837d11961434175847306fe315456b870686ff14bc2348a4106fe1004187437f87321c6a142c273029e14c43ad8a41050a2abc2008712850b14bc23484250a1901c6090809d050a013452185b70c4a25d410b827704ea09cc0a7853107da0dfc42e8cdb0792388420d832d00e20daa1bfc04d148616dc4ba852f0a620dfc3ef8a41080e1ae43dd809f018a0efc187872308030f7c248850c86ff14bc474853108121af43df840b009a290c2db858d12ea027c06280cb077e0c3c1bf84910a1a0edc71080ed00d20daa1dfc469096a143403283b700ce38841b5428584e6027404f81210a620fb414283c911ba187c20e428584e6053c190826506fd060e3e287b082d713dc2f4402d813e032c06283b9003600b4521821715a216bc2db806f109e15241b58b57161500b6000895f050a1c0401685bd02d6171a095cc7d006a04aa0a7c121029d05ae3398c22829f0274139801d0ec2027c0a7835700360efa0a7c273003a053c097809d013e05ac6c7857a82d700743b0809f04e62d3a095c6af0801027604e818302d60d5c1bb827306c602f429883ed02561d040978c550132120c48284710e8602ac2738c128907368c4428b5288e302740c1816b017a0d8c1bb872f025631541398905048904ae04e818302d609cc29883ed06ae2904090809902560464609857b09ce206c3a18a1d145e0edc561850d09221c42095c09d030605ac139872f0a620fb40958099015611c437987450e6a1a5c39c833507cb0e6439b424587ca0912238c45308b61d0c11d80d50e6d10fe2298d25097104ae1b1890508ae11643a187370de604ac28f43218a5e144451e8c570a1e11a4187426384c625ea0eec47103ba12e20b5c16b04e60ddc05e8d3282d70d5c139853107da0c840b5875a864309cc2978a4106410f965f48302877f14c41f68b3d1825060e04e837703060efa165c547047d060e00e8273017a060c1b1840f0ad5060e11f85470fd9027613980bd013a34cc3ac41078916195a04ec273020e23a404e83e50e820b2c097873904ea14c41f68099079221d431485cf0aa6163c3808182859709cc47487410e8a115c22c82ca87cb09cc1f24183830604621f2cca90a5e14c420483218e2609b462b850f08d22aba083c09d048e041c207801d0ec209cc1b182a9017a219c0a083e50319041e00e87e504e6041a0a7c7e5020f23a43f6409d813a1cfc3988273003a1d1c29884090906315c2878a3515850276026801d04e602f421f809d0fca3444083823e813b09cc190801d04e60274129814f046110fe3ac83bf04e60c821dfc01d0ec10c86131832086db0f24073432184a614c42978c57081211c418742cb8e6e26ac379414f829e198206ac1730f890076000801d06420b2c3a4401d85960c8406a8741003a0d5c139853107da05aa00ec2cb064203543a083c7025e1ce4000843f01fe007415b85c70aaa0efc1b686168beb1c243f889810be3115c3d745b1800e14d217cc4ef05f116b6198852689fb11ec61f84db17350386070867e88cb19d464c43b981e236d21b7c9871866147a06ac0d505970f544f8412b85ba139c6e8401d86421ce40e3801c81ab0c84139812b059613bc02680d501562472165c8e91a2a1cfa095c32102561cbc4e8875a82570ee42d684ed09b6135426e832104e6)) (q (ReplayFast.packedGroup 6 0x2ac1f682e30b0102e600e8703071a1f54097819b020e1e5c35987b701720134041827708b20a8c3ec40b985360a64298862d08b202e42978409097206bc0704107803a02f439e8be1009a1d5c090838b020d0bae090827304ee08fc05580c50af6160c2c485550b920baa083c4590fb211ec083438b8242007422c87d90f2e1acc3db838d071e1f543d483cf134218a430f85cf0b1e155458d82eb8a0a0ada095c217025e212c4f285b70c4a26841de812a85c7137c609400f812e0b8c05680af05d60adc6cd85c70b12202c49e822707ae0864007421b812e0b8c2e7821b192a0ada175c1eb03e6257a171c84b04ee04c4568880f07ae0f0c23242cb83d607cc4af80f701ca001c024421b812e173c2dc85530b1e0adc1168227018607ac0f982190436002c4af853701ee157c07380e507ae012205fc2770595003e2a188150b0a003c05f42cb89de006c4258ad1101e19d42808cc306ba0be2151c84b02622b4440783cb07761192041c21709de0ac42e285c703aa202c2aa824b049a212c41188fd0a0205242318083074a026c333425184ee09d410b8ad103ee01bc4f2403185a600c452f4245934224f430f419b828e1bc20a7c1551571051e0a781470e25053e1c4814e820f116c1cf81070595053e00e8720826323f4428884a823b0d145168c62823311ec694410d933a1f52017c52f0a5a09cc017410784e60a6c158804d16ea171a077c01d0ead021e0b38cd080e30ebc69c403f967e179c24287288053047430f401d8052000400e80870fde04bc15885c7101600fc387807116861d22038c02900020a8c68287fa807f000401480870fde01c43fc818b025e007415885cd0c4a38fc2e485830b8e162404c83c901da032c09889a1000e00fc0838558810f00a400080710ff2021c3878bd307321ed2043c02900020e343f380710ff2116c22987b51a5a1fd2038c001005211643878001005201c43f7845713561ed2038c029000201c42b6874906c603ba038c00100521d8a019cb55033605dc4174029824200741b180bd0052053c0198071010e31541bf804d021a046439f8da306ae094208cc121077d043600e87411b420f4a043c02900660d8c05e8cbf029e00cc0148363017a34cc62a82a108d101c605e83630052098c019c029029e00cc227845308a20f041e4801d0242026403887b10dfa07bc1bc897307da113429640338066021c086838f07920264090801d0562171c2e688dd0c4a389c3a2410d810e00a43a08029024200741c784270f59021e0a78099024200741b180bd010e043419a80ab164a2642086c01d024202640148033021a053c1b1821f1a7210241c288e108d610d4286830707c5021e01480330132048400e8363021a1fb469c840905d500ce01480990242007422c8457048a0b8c1e48033055a171c2e488dd0b061cdc5d686f280670f2422b80990066206c46e837105a21cda019c45706ee0264090857b0232032c03780330e6e1bf43d2819103ce259c04385b70b1a0db2019c57b0c720f241bb809902422eb437f86f30e12006c01942e388161d02122c02908ae053c22c82a9017a050404c8121003a0d8c19a802501560e1408c857b0b06162440d88d70b920ab40f28245079203b402382e30a5a133c6c8424581321eb41688a7b0e4a0dc40ac83d511661fb20a7c14f071609141f284510ea201c61e48121003a01c44d5870a87cb114c0a7438b80521d6a122c44f029f053c0148121003a0d8c1228d3907da0e2c3ad43c18f5a1c1c5e987ea87170f241bcc88705610bae392826d0a1e315c356414f80520d8c05e814f04c7115c1cf425190422a82122c09902420074122414f805204841bb845708b209440a787090f5e1d0c6d88ae0829f1d440a786f313561d02128c45908ae00a41288add0ea21d6c4d586f084a3116401484570132048400e87510eb604344d5870c848b04343b0414f80360264090801d0eb60f2446e85c70c720ab43a98033931a335c0a7860480530264090801d017a00a41c5803308a60e64227826306ee0dfc026842505d61bf439b81ef02c6085c45c4033871600a404c8121003a02f4131837706ae0914019825106fe01341758379078207bc15685c71016290c1f243c186ae0ddc04c8121003a1a3c37f86fb0de6375c3de83c100590de63a283790e150f4e28d8a4280670914131835706ee0e2c01480990242007405e845b06fe013401987930d521e943d887371bbe00b452183c1842e0f041e985af0b6e203c2f489750b9213dc08c82ad0ba202bc0f981eb0ad100ce04c80330e8a2f943a1424584c60d5c1bb838b0052026405e845908ae09141bf804d05d61bf439b83799b72242c01642eb813210b401986f2848b115c22c838b06c6091438687b306f21d1a122c4570052116425d826306ae0e2c04c812117aa0ed405586050b72154c2fa84e705d62eb41228736876b026467942eb86ae1bcc38683d511ba00b430482ea84c7098c21f8399071a0ed221fc38b0242007422d838d0e7e1eac213c2d117b226ca131c263071700a404c8121071a0e641c58453089e0ed41288425084e1bf40f78973089a14b46d7840310de1432213c02907320e2c229844f071a0ed4212802504a202f46998a110132048400e8bd30b2a261c05586050482173c2a9844d055a032c2968daf03ca) (ReplayFast.packedGroup 6 0xa22069c2cb12820e5c100873d089e0b943ab80d301a22f6a172cbb10e41080610087dd0eae0b8e14985b31852254c404803c8403115c3ab83910fa61c0c3d482e3089e0e6c3eb87d505ba0fd417284970e42145c135820b040204dc16242e580360924156847309ea36f43b7420185ca0bac100828f09a6142c15f42eb916202d4148823e85cb0c8c1aa42e38fb60e443e982e307361f52171cd1d1b3d0b2e1cb85d883470d7c1ae8bcf1a8e068a156ca9f0a550a8e37a8761050311ec131c1630425049664b88ab027a225464c812484b3007400787dd07121f9a128c03905c90186272860710e60182109c82d042502de05b891c843712bc6a041cb8f1a116410d877f04a2098c1c4838d0f12072c11a815904b1098e3bf82511b8e1e2c37c81cb0f0e218c16e874d046a2a9c05582630726383c3c242639b8e1dfc128878b0f0e1d340e58235154e218c3c48263165a380c11e818707da0fd40f085330f21098e0bd8ab284a3371c3c586f90e6609440b1878704c61b6401c874d1576066664d89f50331098e16e816300360e5c1cd87850f120d5c1688da913aa30bc1be85dd1c1909663c2817b0db21dfc168843d0c66213c6a9425187121e1437c8733185a105a125c3950732346a124c01b189e2b5a117c62110d5072e0e5877f0437115c3c641f79176261a0e5c1cb011607dc3c282d104361e1c4c38601104e08bc3998249186e1be2124c4590f1908be3c6817b04c5086e0fb8391015107de1c487870e9a1e3422c86f9072e1b640e587890116113c55c878b02e6260c0f8c6691935072e1cd83930f0a022c3c6838d0f0e1d342278ab901aa1e2a0dcc2dd0072058c00d89b1045a16bc2db85b5107a25d42f1854f088a031c17982f5015e0b3c03a8b8b069d06ce0918d6682f705ec1cb8784835f07c40f4889482f70e743bf817b07360e443c383570efe1e2411a8159079230ba0bdc08b115e0e6c3c4898d0aa219d40bd878f12261c5a0bdc17b08f61e3422783910f16218c3c388390e99066e23d89ba82f705141cd8788828b0f3c284412b89d611e427f411d825e0472083c3f5070503e6140824d01f21492060c17b157102e600087dd003a1bba041c27f0496072c2914071907a21cc6838bc11501000e0be8002805304a41e48029134101be14d82870ff600043c7402f8666362c255402782ae145412c400f803a066c00780270e061bfc37d868f024200bc385806f04da0994379804d012e085c038870507261c1c1138ad113ca16dc40781eb03e6163431285c90ffa1ffc41d8b1b112a09cc27b84750a5e03042984071804e0074251406f98ae143c288848907b62c22017c48d0a1a204c67e83e1161212b45c3852f02220e242064027801e14640cd82a9017a01c4041802f0256114c1c9845b071205040908145009a085c08380b9012e009c1db822713ca2b442db806f03d6163431280ed022a2c844d085b082df18dc30e4027897614442868491036606dc0dc835313ca00ac0d0807f004e05fc5088abd0a5d02e610b81210fd21eb404b80b8820f085c09086b70f761f7c3d58097044e041c568414584ca0c82095c19b001e020c01780710712381c0268401072604843ad812b0a1a33f41db83e1061e117c3ac80970e9e1a6c3a9822715a216dc0f581f30b1a189408a87ff1be904ae041800f033601c40178e0707261d6c0908401009a11cc2488489061e0e8404b874f0d361d4c1138ad113ca16dc40781eb03e6163431285c90ffe20ec58d8273112a14bc29884f70183125c1f6846718fa092429a800701c900be03880950d2e1cd409084530726116c1c487430e821cdc39f84e705ba00bc1a2849711363194222847d08ea07ac0f9863f0576356204ac16f04da22841174083801e066c0388083012a0134060821708b2114c22d83890d861f1c3f187f102421ec404b884b01de27942c085af101e09cc01a80af107a172464d85f30559030622c875e812b09943b6851107b62cfa041c00f0336241c0a240718a32007405e87b70d66048404184bb012a0134038873d19de03043ea8c5506ee0e3c4258ad10f52041e40781eb0256172458d40c1803a1cf410b80bd19de04841c683990fa61ea43ab84530fae02e607789e50b0209cc060407184da114c62b850f0a2212245a383d900e1025600e82650eda315c2888489168e28f414d8756810700742ec400f820e02e40d787050e1a003c02684ef0d1e1bec37f808307261c1c09083cf13da220c33d867907ee173c2a9862510762d4c211827304ea01dc11f81f701560bac4d080c9012a14d2098c0970261003e05c870d0d1e1bec37f8083033614641238107035e1c144ec86f300360944385866d0242025c10d867b136a325c28488ab09ba0f5c11385ef0b6e203c2b289750b1a172415882b7001e0b2c061425185360e54298852f0dfa0fb424b84af09621c2416e84450c7e183c1c180ab0606185210dc1210b9e086c15841af8712020a083c0b90de903be10b884b0b0216bc055883d0aba08ea05cc083017a02e4070c38907f502e63b080830726116422d80b8817f0f3c4d040b98eb61d7c08c87508107066c00e80bd0e06020c04580b919de1cf205cc16f0469020e00e87db01de048400e80b90fa61c0c0cd81070f2e1acc3db80e1009a020c05f825081c3006c14d891d0a62))) (q (q (ReplayFast.packedGroup 6 0x1f6012807c88e30094508446b804a248a108c0250421119e0128924851300941444065804a019222ac0a307aa35da229c8470461114623d87d8889f0fe458a841c8887025c6084005804a0012115c4b1052a14ca10dc3d50146086c11585b7101e339210dc4dd09be2722031c44300c5077622181dc8017086c005444b88862a9a060c443018110d62218abc866b110c19a4431888611aa217c42f0015109e4ac800a884b33dc005437b86f6002a20bc62d00150176221805c8817110c6e743d388862b021d8c443140d07e60fc800a874b12dc00543a1888631320c2c18500150e2e259800a86ab10c4005435388a6002a193c45500150c96228800a8313110c0c441878886061a191c44309710c86225800a85db110c41b4299888610d2117c44f0015083623d84c283af16e4426413d901e172442a4025804a1a7201dc25f026e0b041068288801b22ac64b813d101600ea005c00b0fd20e6c00640c587aa237201dc9e70bd50036374800b0fd200343a186c100761fcc0eb870906461e2c22d87af018a1f5c17683d50eea08bc30285510b7219d453584dd0eba141c14382990a7a11ec10382c285db075c38486e900161fa422d87af001a1d0c04f8a430b6e213c4c38ba6845f0034518874283af062c01d87f303ae115c21241d780161fa41aa87af0dd200346168742818b002c1c987e880771ba400587e900761e2c00e83548077002c3f483550076002c1cc87e880771ebc3ae800b17521fa41c686e9001a1d0c04f8d1f0eea261c10b8bca8017002c0eb822f07161ba2005c3210fae00343a182ed0fe6062c11786e9018a0edc0eb87f10f3a1b0435f83a1073a0d5c3d78e21068a0b441b48ba30c0a18042a885cf104e188421e8cdf0016057c39387f50a76156401d80670e021e2c49189f8864308bc1e942ed818a0edc0eb87f105da1dd4277822f0dd20e5c1ce83910fae0d4c3d742ed8e4e0bb40068743003608bc374840f1afe075c3f880c5076e11ec28486770cf2184c312832506421ebc1a284c3092e2cd2192c00d0e86075c3f8847b04250bb627d822f0dd20c941d2820304ba031420786c1038606f419383e703560ec401e89650d1a06241768288864b13ec06281d7081e0c94449849280db01b417a43e58c6610ea1dfc84f139909161358d6a845f03140068743048a1fcc04b822f0fae0f841ed830f077e102c12587ae877f08bc3eb83890fc2031412287f307c20f6c187800d0e86025c05e875d1a3e1dd41258217082e1eba117c123001a1d0c04b80c5076e075c3f8840f003a23743c5861f134210743d783ed071e08bc3fa853105261d72122c00d0e8627443eb80c5076e075c3f883950f5e025c0918244818b03143848a9907ca1fcc0eb87f1077e046437440c587ca1fcc062877509de00343a1821703ae2ecc3f840c5877e1ba40eb83e50fe603143c5832303161092062c3bf0dd20f943f9800d0e860f3c04b8123018910963f8847b08cd0f960068743077e1ba41f287d7072a109c191878b012e0fa43ba82170f5e10943e0442787ca1f5c1ca87af077e1ba401c800d0e8636c417243e5877e1ba40068743003a1e2c1f48775042e35e40068743077e1ba404f801d0f160fa43ba8a430b6e213c57985b5104e178c0eb87f10fc20e3c3d78345001a1d0c3e1879d0d7e0b4421e843905ee002c5af43bf87ca00343a184270fe60efc1d083e91be61dd2213c00d0e86028c21340639ab60a1c12e8062877f1e2c1ce87af001a1d0c3e1879d0d7e0efa234c3c711f9119e00687430e1236c41094321801a36c4190443f8a8a10fc44a40bf825202fa232c27704ea330447e445d807a034446f444d83de311221fc08715f1082616282c104120a22216ca3b0a11109e1e3800d0e8633d42138c691425109e1e384dd09b627ca212c3d3082f075c3f8800d0e86048c113875d0b6e189463e83ed07ea216c3fa440b83ae1fc43c5832310d225b467d43e984be1442145c28704a503160068743127a15ec3ae8aa50189075e2f8800d0e86075c384816305161dd410b82250b6e213c4ba8c1f131e1ba41f2c3970fad0c0e407867513d90a2e181878b05160974393428b87ca0c0c3c586c104220a2c1608103047e1d721f2c3030f1634343ae43d7851a0afa0ebc4bb03ad0f0610b824e860700043fa83c10fae0c0c38483950f5e04a4006874302c60f0c1e9c3970dd10f0e01c8cb8878300343a187c30f3a1afc2f883bf8792028c4c788dd0c0a171c30f85b9188a215443a8d4d038e03fc050430383160e5c18143a582d2286a006c00d0eb90e861c887e087170e7422e4387879223c2148c80112c10a1616282c105220022117c7e10fd22b9c09183c9013b1544117400d813a0034118409d813a1fa4142835587261f5a142c09d0fd20e6c374801d06aa1e2a04ec09d0fae0a141aac2670e4d0d4e1f487e0813b1b041cb838901390a163c580010fea1f0c3ce86bf003a1ba41a987f3078e0d5438483870fe2115c1c887af0fc20b441b28357141e13542778609050a1dd21c3c01d0dd20d5438483c703de11ec4e18345073a1eba1aac3c7073a11643d787f103370b4423d819b0a110d4e13687268647000400787f48643116c3844303801e1ba2175c08719650b960918cb882c302340b042cb86ae247a100c01b070d04de16282bf026e) (ReplayFast.packedGroup 6 0xf9e21387bb09ce07c431f860f06621edc22b84590f4a1bfc12383970dbd0cc6198832f18cd09c6198832f065a09c21f2c51118ae0f8e1c9830e87bf139c2504205840a1daa1eec4e70ae909fe273827e87b311ec1f2408389ea020a07cc4f501f1053e1cb814e8773007c2c942af855e0d4a19dc4e70675041e2728106827f103c09f439f881e0f9a1cdc40f07c50e66207839e8277103c206400d8276003209ac13500190e4e1ec800c871b10ac0064139827200321bac42900190d56203800c867b100c0064329880a003217cc3df00190ba61ee800c85970e6c00642bd871a003215bc3990019081610286ff01c6058c15b86df06620cbc00d822f064a1f1c3d28c2d0f6e0e4c1c4800d0f7629442ed85e50c0e16e41ba837c856f038c198832f065a006c19287a5072e0e443db87bb04e30d5c34f420586a6038e0718333065e0cb400d8271040a116437f4205857a1e94102801b03e2058c31c839711ae29ec3db42058dbe038c197832d00360adc37f82bd040a1e9215ec0e3056e1bfc199832f08ae1f1c23d8248856f006c157c333065e0cb422c82718f8e11ec44d40e381c61edc13886ff08b6038c3db801b0f4a0a16199832f065a0b4462f42718662006c13885270c1a17e40f84271871e0cbc196801b0f4a0e4410286de848f0cbc196820580720bd410285da81c7038c0fdc3930019038e071861d107a07ea071c7cb06620cb420c8b21076e091c0718217009a0fa40948780848f006c10285ae81c70cc419684191642038c1134205907a07c20fdc01b03e30cbc1998444839b1de4426870c83730a043fc4125867e0f2c211411798ae1444244857c80ff0a043fd401987723422008c25d096d003643080110e82045c00c87ad001a0d8c03f87070f7e1aec1cb86e7012e06e2022c28704ba0afa00cc395022d00360068789003201143a0401980fe1c1c1408018801b00640e6877300fe1c1c3df879b0d7607ec00685c716320ab4253867b0249073603f84bb1b421c1c00c87bf0f361aec123801100021d0400685c70b362d2415b852901e2257c0e68ca0801b155400641178faa00641ea807f03e21fac14287891b42006413882050f7e1aec23d89c31112142403a81170cf619dc2e78613055e20142624285840a1dcc13887ef0e4a097414684be84e300443a087d5003201fc38383d5014628a45c1867a840b00640088741042e13bc0f887eb00fe37c20f8c1f103f700443a041f18faa00641ea81f10dce27c400c41f1814601fc383845707221eb416587de836b099c11941ad840a07ec03240cf807a05fc06788de8213126422484450bd6073c084414191ce32b203fc45b0f5a00443a0807f0ee600640a087df07121f541ea80a305a20dc442c884a8283116c3d6807f0ee600443a08217003600643df86bb08aa1f541cb86e708b20d4c04b87eb05ba212c17c85af0b6a0d741af883d104e326c24c8d0b1b7632b2086c20304ce0afa042c267010901fe392807f0f120974331828502d2080c0d6832900f201fc3c4872504ba080c15e82870eb501fe27b86e700fe1c94174875a80ff043422c801900221d043b984ef1096203c33a807e821b13dc373835308b21fac3b980110e82085c00c801b09de1efc35d845b0f5a0e4403f8d230fbe19bc33a801302be0b7441e85e9115a12640d1407f803226d43f540118cc60d5400886e700fe0e5c3ea407f80221b9c1ce807f003211ec3d685fd115a19d45ca407f80221b9c3f5845707221eb43ef8dd3072e1f5441c875a802300443ea801d0f1201162828baf0e4900460088707071202f4269866280230d8c0868861072a1eb416e83891ba602f400c84fb03161d6c01c80110a0e1e2400087ef0282048425c827308e20a6c254827103ca011411a808b1572032c0b981f0808b02f422581b501560114064807f0afe0cf42ab4507802214161338724802308c40088ab889ef00043f782238316003a099c2230266084200cc72500321d043f6826d175d134e448875a855b09dc08b82b083a7097c080c28704a625940128d0d03a60402111c4a3057e0a3c01e413784be04da100c4830585006611187d50036080400c801d0fde1b9c05182ad0e0e00740b18c270b6a209c0b186e7087a0b4428242ad873a0e441a987ad0fbe0b744c3836f0d4217ea100c7ed044608043f787890eb6141c02142018faa1e2426986e709ee1eb422d870702c61f543ad838f0fbe0d5c68f804d040216bc15644f7813e1e2416884f7076e0dc430088270bfa11cc463872489a7134c27b450784d61c92269c4d30a0b0e743d644d3876e1c9413584b7009a0e443ef835705a20da410085fa84471fb411180010f12134c46184f7922a1c92269c0010f12091439241b983720432111c7ed0fde0e5c3738e09009a1c941ca81510f12088c007415184d609140a84223812e048411187ac894f16e452b89e71ba90ab64b386e684ff13d413f84a70559133e01a89e2897308fc11e80ab02e603245fc8578896f082409b813309250a161018a0283670fd40d94025804a0a1201dc02500751176012845c841300941044291804a0a4225ac025171104de0128136884f0094213403d804a00f2004c0250011040601281008967009454944af804a2e42251c0250add065e0128196892700944df4485804a1a9a241c0251429)) (q (ReplayFast.packedGroup 6 0x109c004895307620b2c1cb80ab004a0564100819f04730b745068d3114f50806165802502b237ac68c82d10e7e10f40bec633109e263a067c2cb08b2009446f803d02fa033a0cfcdf70fb905f60cf8952819f238421386431b921912012c02502fa033c1c8864483070e7442140cf819e0b2a0bfc2dd09ce2fe2069c7b10f8a1f62067c39d09a6033c0128173084e05fc13984830656022c22c818301a505fe11f80cf804a05fc11c4025819e009410080090572090a11cc0b50472258c03244d397ba109c1cb839d09a61f743da834507920822269cd550c761ea2067c1ff019d05163ec87db08f6051225cc3af027512a61ea831c8403068406780410401121e0438cd886370c6c18a82f083ff07fc01e4121804a048409a8009057d0e961d2803c88ef058c109847900360b740cc832187460a260ba84a084130d5c16e877080f707bc5ff407984ba082410181d313f20a2403c807b037606840c48320877f066c3da4291878e027c4e584dd12362732145c3c7013e058c23d83d9077e272a0cdc7fb12f21cb43fd82e71052045c3ee87fb048a066c3a4891305320c920cdc7fb0a22143c1db80a308e6058c5f387b5073a1bbc4158966822f045c28740e18f2209142e98510810b1d8c042819b0dde007407087dc84b7096c148828a810b1e440c580850e590d3e5be882881fb03f40e7834e8337201c3ee839d0f6a358c396826d0ff60f540cd84590ff111ae174850c8633349418c8d40806300c4390433d87260be45a342fd85f2143213dc155030d09e64fa8c9a84ef04a4159888d18f9068e00482c28243120c006802481b7036c06e84a0817f09dc5f940318eae09e403e878504f61dbc05f847300021f7443b87db08b21c0c3598457045e1ea423c82fd067a1b8c19a8121007202ac06485790af6160c41e88d70b9220ec15e87d305ba0f7c64d803102ea068a19ec7db09de01f43c280010fba0e4416587d31bd233b416e89ed07da2ff433742fd8fb609cc11f823d015605cc17e86e307220b2c3e98c9b13ee27b217ec121007203242bc857b107a155464d87d313da0af213cc0bf08e621dc22887da820704d4006849308d60afa072c1bd058902fe05f87dd0002039205fc0bf01cb1e141338278817f09ec3b7810310ee1f6c27786b30f2e02fc3ec85d908ae1c0c3d485010cf619d42e7858f115a0ab42948b19166210ec21c82fd05fe05640b282cf0abe08d429d80490116036c49b80e50596048437140bf820621dc13d876f0fb613bc05f41bd838606f403c81050971040e53081030fb209ec3b784ef1a560cf445a8784867b0cf400087dc867b09ec3b784ef02061f6405fc5010cf2189433d85cf017e0b2c371822310d21c0a05fc0bf0f520e7422d86e30c9e1c0a081c27b0ede13bc243807d0f0a133400087dd0a5a0fb4676833c81a304d4006806480fb08bc3ab807d0976034c13984a900fa12ec06982730586034411f407d88ee115c3d486e3007201f467781030fa60af408fc16305c9040e01c807d0f2e0b740b18a9d045a06644d882d30b6e05dc0ba811f07ce25aa03ec73d171a1cf425d807d057e09cc069879480fb084435a807d020608fc3ab44c98b722b1a25fcc2912a5123e2778852890f123c2438b468973076c03244b784ba082415f800d051112a65048210894f12243174007800e38d2084c625083d013e0278108887f013c21f4465809e11920d1c04f0345129602788c0835f013c0d744a3809e14e2019c04f006509f6027827c8943013c40a434f809e0d3a050c04f01410dae027836a8937013c4ae446f809e129222ac04f0b4d112e0278d728857013c6584429809e352a207c04f1a8d10360278cae8813013c64c4407809e3052202c04f179d0ff602783fc8807013c5eb43e7809e20ba1b2c04f06c90f8e02788948667013c3484331809e1742197c04f0bdd0cb6027854885ff013c2b44057809e015a17ec04f0acd0bee02785ea85eb013c2a242af809e257a142c00d090509c60518345079238f41c3424784d208c210ac05f042904ce09984a2841b007436a409588121b9202ac6d1003a1c5a029c13500c9013e123820d0f4a013c3db80950f960cbc19680530dfe01541e38b630c3a188430385df0b5a0bd41c880390dbd015610680550f49091e10687a5048e015615e80550f75091e26a80950f96013c3db83c711022d8a106c38f0805015604a87cb009e1edc197832d04e20b442738a6f045e11ec3e34053809e1edc1428352809f0e5c36f83950f4a013c04a87cb06660cbc19682af0dfe00e412382f5045e177c3e386550419013e17f82fd05f60154029804f0662139c1c4849a86630cc411787c68663135404a87cb06660cb46cc431988de0c8a071c2f907c5025607182bd012907c617c851281c7109c071873903e20cc43c083190c310cc60f8809500021f3c11183910dbd07c637f8095065e0f9c3e381f10f020e441c786df0f4a29442ef8655084e038c39c8333065a0cc426141f187ce1f1c199832d03de132453f81f087cf109c0718739012a115c3d2832f065a0e441c486df0f6e0b4400e8a6f0f020cc6239881083e30254197832d071e0e443d28b670dbd02561f387bb084e139c0f8863f0c1e0cc43db80e30e72025438e43e7884e0f9c55a84038f76109c27381f10c7e183c19883950f6d) (ReplayFast.packedGroup 6 0x5941f3803302ee09e2056c4e7019234bc2bc4033815a14fc019434780ce0d1c238888b069100ce05782f503ce00ca27bc38907221cf400e86d28417082c01f44ed8c1609c6165839d072e0e4439b873d0e7e08bc1ab82d105ba139c13844d58e8e135439e801d0e6613ae48b803e89ab1d1c26984d519fa1396246803e89ab2b0c08ec38904bd01ee379812f0e8a368c03d811c89a70f842868491892200fa241c4830e660b2c369801d095707ec39e44838e8e120c1c982f915860916122803e89071d1c23fc915007d11de12e803e82830d5c168814106d111760448360884b122401f440b80920fce2b2832e877311cc1d9c76d007d0ec61e7812911110e862eb82f4849709ac1228c570a220e84561422788e60826080850e828f0b7416881470411066e16882d508dd0406135803e81c30404021877b010a1d240708217004a1bbc090818b0e92025c11385b7109e20a41c48d530fb903860128043024202143a484fb0552066c1cc80e104950e9e12e826b0ef10d76303835d0bd20e9c19d41798bc217e40bc438385ba0cec1c1835d015e0f8a1b9c3f1160907461ad83590941005e0e8801682f305e4591855b0b2d0cae0108449088a073c53c84ab005e19241f9833084bf12b412f8b86854b23e437e427d872237fa0ffc52d0a5e0a5c09d403b83fe00ea13ac3cf11e1042e1d9810b0275097e29781110275090e27584ed05f509065bb827c80ef131403b84c28473235c6a24219898a130c0e3807780ee11520bcc4450892073c0bc420182c20ee410c8cca80ab09d4050403f80aa1ca412f803f0e22080412180550e52115c120403f854a1bc402a8729040202f4121822f047200fc39583c706c6115c38d80390e2616fc33a81230132354c67586050e5a154c60d833484bf1164378424b84020e2439180550e521c6415286f1072a1c6c01c825f01561c4c125822f1b660b740cc8a9d02e605d40bb82d304760f9c033848284970e2439182a50de20e5438d80550e52092c117425f854a1bc41ca825e854b015422c872884bf0e2438d872300aa1ca41178163040200e401f872b00361a4c16e8199153a1c4c0b9817505a60b3c1258d5b0e2a13bc10b88f91a7e11e4202424b8472080401c8163007e1cac16e8a9d059e0b4c38c86930e2e04bc4d8808d08ed015602a871b04be1c8c1258201007e1cac23d83570c05097e02a838f0e35092e1ca872080ab080411c803f02321caa01fc201007e02f402a82438e421c4c1c4814f0009046e1348d530c02209c52c8a7a809f0f2404c8d3a807f046c027871104d208e438d803f0976143c2888c57092a0c341b9839a807f013c388826904720804287851108e600fc1ed872115d2354a08dc38f0e26013c3888201017a091c0ec8694809f080408d86f11b6608e4091804f0e52115c12f404f8472090c25d82010246046c6d986f1009e143c2888c57092a092c12fc3c30e35013e10080970472048c05e804f078608b4286871b0b6e0edc1c7862510d61c8a121c201012e08e4091811b0de236cc38980bd0e5a010c02783c3045a143438d85b7076e0e3c1ca884f0e462874390411b8e2608e410080bd06a611640e9845b0e521c5438d83450246025c10b811b0e5a216c021822707da013c2db850d0c4a21f2120cc2d0e3508e611c82410de20af439181fb0e420adc38d82011a5a0d4a120c239056e0af425d8201017a062c3898ab5114d08e65d28729040208bc22b871b0e2607ec390809907b90806389824304021c8436882390de20e441ce87230e360d5c12f822f0e5238541a2824107ea0c22120c2010e421b4411c86f10482090c12f839d1c2a08bc39483910e460d5c38d872d054a0da43008551104e188419587111b6610f2195c2b90e2e09a402142b982522682152c2010e420f24121425f87221c8c1ab839d0e36102c16e825f0e5a3854138cda90a3e0fb4296849718be1114208877684bf1c6c39182dd08162caa121c2cb0da1090636882cb0da2090439582010e422df41ce871a84830804390872b0da208e4378872905960e441ce83c70e461c6c1ab8e1506d217ec300883d0bc208bc16e8c9b185e063e0c785ba84730d4c1ce871b072e1c8470a845907221ca439182cb16fa0b741ab83450e561dc40a3c90b14dd013e11c86f106a6006c23987190da2051c38b825f0e2a085c04b8459044e116c39485af0b6a1c6c303883d104e17f421d84390e42057c167838903f61c8c16e8a01009d046e04b84590e52116c38d811b057a0e24138872082371c6c39487231bfa046c0fd8720847311cc56b86350b72058c613822d0e42025c100c3970da1077e1bb8d5506f5067e693891c833b33fc44c4169861a0c8a029c16900a60b0a0b4c00d058503562da88270871033e6ee80a3123500a61368afe8047008c1cb87dd073a1ed41c882cb0fce033c0ac80d5046605a405580290ff208bc1d8823882d30aa411f824103be0a94130872c81ab033458f8642819f08d4321808b019a090406a8424804723940008023016b0e5c3ee402391ca00046a18173016a08fc1ce87b500460e4404586430fce1f14212400391d6000a02cc97d0005010623d84ef08fd000e067819d00b201040018722819f00943c380010fcd000e0018644804b116c06780250c4e05a438d40cf8722033c05a845d08b2)))) (q (q (q (ReplayFast.packedGroup 6 0x38c25685ed0531038e2978c07064501561568054805b035401686d281ab00fc43b826d01c500b60fd86e3057a1b941ab82b70dba0b4412586d7005a14342398cef01aa212a016c3b7014600b2125c03f04ca1db4071c5110912038a044c5fd027618aa034c45900d2047401f40698d9e125c14d86d7054209cc34586db0dda13bc04486d300d21b8c19a80bb06ca0af2034c2930db211c4033806903f5022636784ef0d161b6c00d8217146e23e4426865f090211e42d785b503aa20f4413824d088e2b241d5808905110476246811d08d61b8c43b829b0dae116436986cf146e21342da882714f608ae22b86dc823b123414d86d715ba00d428684590d9e21342db884f08ae1b744c786e3118633f408e421190ee00fa0d3c913007d0526132803e81bb0d1423d867080d30f3c36781490dd6000437783890dca08bc03480dd09020cfc3384069879e04a4034414983de0d1423d89c281bb0f3c094837709ce0b7406e844902e62ae436a40dd87da1a2c36d86410c72173c2aa812b0576079c52782b280d333b420e84db0c3a181c19d405780ae0f8c2d283bd01ba13e407385870b16075440783c1045a05240d34007824625d42c68625019603b4073841d084601a4003831707520fca0e4c4cb0392130a107c07d0fb107fe3fc800103950796372801d0fa5073e22d87b308b21fdc01286ed043e1f6c1a981fb1aaa1fec42d83ed052623d4166823c834b21fc6ee4165807e299c313415d82ba1164375415d85c21b941c78b7d0db9052e00080850e1e13bc281867b0aa608d41ca808b13061ed2083c00f0d9d03c60bd86d88193362437a40af84ce299c002407587ee03c4210406d80ea01b2030c3f510e620f424e895500c22bf41b9801701f613d419785c1050500d60b28745045e02bc25581cf0da600d40578099156e1cfc1ee872e815f02bc39f81cf0da605943a284590de600d41c489ab0e7902be0e786d3006a05943a284590de600e4019874909c6000439987350d2e0fd416e872f01920cec500810709be0d7c05580af15d6248464d87310c8218fc13f85e3099e0bcc19682ff05a60b3c197853b034a05740a540c9806a05943a280330e920004399872f0c1a17e464d81730192350c10840c980661d240008733006a073c36981650e8a1164379872f0c1a17e464d81731ab61cc427a8aeb0072219434186110aa603240efc113058609cc49641cf82ca1d1422c86f300661d24271803505960e441cb8def0e7d0596019874902ca0b2c24186d309d211ec15e81fb0e7e34f439e4169832e00fa0b2c0330e9205943698035068a0e4439f83f5072e1cf41688357061105960b2873d188600d20b2c72f00661d241c4873f006a02f40ef88be80f70f1c27f40358e5e00cc3a48737072a1cf41c7873f056e2e7c22b863b0e8900ce01a86d302d201ec39980330e8a059427b839705961cfc39e835705a20d4c379834507920da4625860107da184c296849715b505960198745006a1b4c0b4807b0e6613dc1cb82cb0e7e0d140b281470e7905a61ce873682cb00d43698165072e1cf20b2c0330e8a2df43a3413b89ce0b74303883d093e147a03dc0350da60e5c39e80330e8a0b2c1ce83910e6e1cfc5be83450e8e051c1d2803f04d62e84233403580f61cbc149853100f61cbc01a837506aa254c027c493007d00d601a8b9f006a1cdc1c7807b0066073c397829310b6013c09d830d06462fa411e404f821e23d201ac07b00661d141a2803506a61bcc01c803f039e125c1c5804f0e7a05943a3826b0a22315c177416588f609d455184c2806b00d40f281650e7a0e2439f82dd09ce05a431f8445092e073e59c807a82d31cfc16e807b00661d142f18a510de61cbc692885b12a62f3447681690275063e27382dd0932335c107416580f600cc3a28b7d0e8e092c01f403580f600cc3a2834502ca1bcc01a81ff0e8e089c59d84c6806b01ec1a980330e8a0d1439a86970ca2194c32a8607107a235c2ef818f0e7a0e2439f8c8505ba139c64d80351ad2126422281cf059e083e15d8382831f2df42fe82270e8d05960198745068a00e40c7865502ca177c64282f70e7e0b441c4873c831f00e4019874500f60d140ff8747044e063c5e4873c831f0e240c741ff88f60faa0c7c227098e125c0ff8305061a0f6c67e89150929059601c80330e8a01ec1a286550bbe0bdc168873d071205943a3847f07b60f840ff838b158505960198745068a196c312827480f700cc399801d04461cf40fd839500f61cda056c12f09de220c28183ed0cf614c42e78273107500ce0198733015a13b4369880909aa034425f872e815b00cc399822f08ae1cdc05681650e7a07ec1c4873f09ce0b743978c29057e23b424b84450c72155401f825d13da1cc20b2c0330e66059439f8ce70e5d05961b18165015a115c019873306ee0e640c786f3041e2024029418f86c6059422b837707321cdc0198733045e0b7427382d118a21cbc28f84bf07da08ac068416588ae1cdc117839707220b2c39e873f078e0b441ab84e705ba30bc1b484590bf61804379883d0bc2063c22440ad80661ccc149872e806708bc22b87370c1613dc39f82dd04e21b4c00e873d0e5e07ec056812f00720b7439a8697006502b601c812f068d00ce056803303322a740ba817705a60f9a019c03902ba) (ReplayFast.packedGroup 6 0x9cc0f1832309a213340c280470ec204a41e7884510a903560f78cbc818307ec06a80c101e200c40818099021a0134071878f09de0af45e1878681830304165810301c604820a0c35705a20da42fd83df0da90486018801d0dda0f5415e82b70dca1b7409080d386ae0b44069412180620074376822f0282014a081c0d503f6227c01882cb0cb2007445740d5818202ec0818202818307ec06a80bb113e0af40da812101821912090c0d5056e02ec0b240d584d61e440e580f101aa1e3c27482bd03f61e1c0fb8030818300c4060826b06ae04840e580d50b861e3a0fbc47b1a79048604580bb0462056401882d103ed030613580850f220af405d82cb113e1d8c10380c102422ae2135c1fb059602e20a9c12b000900fe0a9803e815f02bc01f4029805200fa134c3a7007d040e081803e84cf129c01f426198f600fa12dc4b7007d045e08b803e80f301e401f41b5836a00fa0d6c1ad007d09263aa803e80c7018c01f4237896a00fa115c9f9007d081e259803e840712bc01f41ff90f600fa0fec68d007d0786242803e83b325fc01f41c3926600fa0e0c237007d06a60d4803e837f07f401f41b1836200fa0dbc203007d06160df803e82db070401f414d838600fa09dc1b7007d04ae0b6803e8177099c01f405382561f643fb80530f1a1fdc229801d0dd60114385879f0d8600fc130804d09de0d9412440538ebe05343ec804505961bac15e801d0f1a04ec47a826700a602ea0a6c7d903fe0af43f183570ebe0b2c375825b138e013209dc2cb057a08c455c814d0d8904ae01f82670fa104860c280d0823722d401f410d84c200fa072c1e306450116022878d03fe088c37580e5128103f616e8357078e0b441b485fb0c021544303883d0bc2209c33a851f12920bc42fe812b062a0caa072c089008a1e340ff82230dd60d4c1ce83910f621f8c165835705a20f1c069c369027617ea044c0450f1a07fc11186eb0fee0e5c1a9839d07221f643d887e306ae02241688473027614342fd8d6e808b09b4137835301320d8c361811b0fee0f5402282bd08b61f8c6ec87b106ae2874069836f05ba0b442fd860113a6181c41e85e109020e04222894901fa0bc2022c0450e8a09bc154845b0f62354c300882714f617f40ac8473007e081c086826701c9046e022874504de048408d845b0f610486022874504d20482022c26f045601143fb81bd03c10116115826f013e01141da898d03b1011613782a90f3e1b0c30285b90ebe259c1038044845709ac026826f08b61ec404f82d104e21fdc1ea83710aa219d4115803e84e3027c0de899f07d109ae137845b0f62027c3cf86c3007e0b440e887f704d60486090875e83a30f541b886050b720744497426f841e0e243af802507f509b637580250ebd09763af878d004a1c2c0b182cb0146097430285b9125e09960268011802200fa12ec98f04930e743d84247943a1f8a115c20304ba12dc67583d70ff1011601f81d1008a01320e8c5510cea17ec0af8167003613bc10b88c50bd211e424081d0837b00743c68601104e18142dc80970ebe08ac0e9845b009a1ec449785fd02b211cc01f820704d627e40de84b28457088410acda5045907866a98ddd03b31ec40ddc38f0fc506ae31a8a7a80771f9c000803b0f0d06960d5803e826f0f241fa81a4807700ec09b419f837600fa0cbc74d00061be20c3c4f116d5054e05382370009017e02e86ec80a7017c14b821500a50546018873c823b00f4161410f865a17da02ec6d50087010c087822f0dd60c9436e805d048e089c08e86e3029f054401f411d805a0d144ca8633007e18940cb811311f5043e021810f045e1baa087c6d90086043c36983250dba017436781ef00021bbc016811d0dc610bc286847307d6197432d85cf0c4a09da08ec1ef181200fc2398876821f00b402e86cf021e1b8c2268cef0792238a087c0010dde0174367802d072a1b74034c34503de04a422685cb0b9a184c3128adb07d6125c239852d0a1a0fb443e404380d21b642758042812b13841be40698086017401680010dde025436984570dba043c14f811d07120cd41c280690a5904761cc814f030e2ae2087c52f0a6208fc2668385021e12e4286409580021bbc021805d0d9e28dc08e829b1a8214c424b84ad02a60e5446186dd0a1a11cc2458249061e0b7404a415380021bbc371837f151e309a08ec05d146e088436782a900861b5c6dc884d08e616d4287850d104e10f413780010dde047429784ad11861b8c168822a827b06346a0819f03c2054c0c340438dd601743678ab5071e0e54371813d00861b6405c837f0a1e1b5c2398db90da608c40ec80c080871b9401680430c761bba09ec2650dca1b8c05c837f0dae00fc016826d1be61b4a071c26d007d017601684590dd609c4377835308b61b741a283190dae038c14f82790a5a125c21a83230a1a0c1c186813d00ba0e241cd405d8dca017416e8c5f086e226a13cc2710dde038c1508273005a0d4c13c8891097210c4286427987da00b437782790db20e2437183c902520de209ec2710dde09e436c80e304e61cec0168217027a0892071c27101c61bba13cc101008509c622c86eb005a000436c835308b6127436e83451aaa1b941c486e3044e1ee2123c159146e091c369426582021b62125cadd007d038e2978d25082e)) (q (ReplayFast.packedGroup 6 0x2c0008013023e1bba009c2cb045e02f400584bb004e023c026808d08ae026c3b183d30ea213d41cb8391041e1d64168835707ea0b74063851f06de0254009860d043a05e204dc00b004a04cc1cb83910e1e2d2c080870c811b009c00584bb0119023e013800b09760044046c1cb000200be22c870e804f12ec01780010396009c132402f805e01b60118034805f002c22b806d005e03243da403388062152013c023006a009c017c00b097600bc0e58001016900be1cb807c804f12ec01380c9006600bc0368001011713ac0e5406d80160e443f34033804e085c00d83c709de00a41c886b706c9009e10b845702c60e4406787aa8017038c005808b08b2115c01386fd045e00cc0698704804f002c0b1815b08b2115c013822f0016022c0c18df3009a1d446a0818d096209ea01bc0030eb100ce1c88026805f0e443f2400b80160e5c013400b88b2054400d87970d66115c3d48027097601b40e585190e06002c026821702c621342d785b70b6a181c41e85e30a9e209c01b8391045e1f4c6dc8c9b05ba0d744d7843d15920c6c230817502ee103c1fe80b1005d002e3ab84570f52009c1c8800b053624740c687d30a6202ac0b983ed10e1009e25d806d0396022c013803302a2116438186e3025e115c06a83c3004e00cc0a8845902c61c0a019c4bb00da072c060802701fa116400e86cf0db61a2c22b808b01aa008c1028032804f008c22c822f004e013425d806d039603041b18457011600cc083808d0d161b7436d86ed151613bc10b801b0b5e203c0ea883d0b9219d405f8b190ed223f440682f5065a0f2c1dd832f08c2118c4d785e908ba093a046c0c10066022c25d806d039611640838027045e115c1c4808d092e022c25d806d0396009c0268459020e2cdc544883a811b00cc0268363011e0234277812f042e1aa43c982a502c6213423c842b101e171c33a8b6d08ca0ac2046c12f0066085c01c80ad13ca0f2c1dd808d01361e640b182130cbe11e41b082fa81370b740eb8ac6811f1ecc3f281cd05ba1322013c08f0536002c51c80270a61023e36a8389045e008c25d806d0396022c06084570446041c3b08dcd025e00cc3a88039011e098c0b184791362026c046875900720b740cc874f0d360c82060c457097601b40e580f108b2010c00e80c101aa1c0c01c801d134e0542060c3890182022a078c08b01e20e24060c0c111861394286411b8b8e043604b8df881fb1bb400e87da81e301b408d408b856e022a06ac6dd003a1ea2013c027053103260b180c68117008c0fd8033003612ec03681cb05960af4117808b0446007400787d30f521acc3cb816300720b7408d8a9d033204f416782d302ea05dc026884d1b7209442d781ed0c0e20f41f3831307f9022e11781fb00da0b2c0118033057a1b7437286e301161164367408b86ae058c53d811b07be18aa036c08b09a2115c03680f10ea20a4c06a80c881e301b46738750811701b4476808a80db01b4071c023006501b607880e302c608bc036839700fa031c1718758818f29ec31985e30c56181c16882dd06ae147c16582f1082230ba036c06d01e2032436a406d81e2038c11780bd01921d6404b82dd02c600e454e82d3033205dc0ba874f045a26c42db89750bc6031c03683e681e30e2403e845919ce1bd461689dc81c7116437a80c90e0a08bc1cb807d01a60b2a06ac809023903360b8814c81830c3412f40858396021422c80c119ce23b406484b1007a12fa064c8f514ba12fa060c70f08ae1ed40b180a90dde0e5c1c8807d0fce0f1c6e540a982c6217a042c459039602a4042820e81531bd40b184570ea205f453d408b88ae1d42042c6f502c60e5c1ca86d501920b9202cc68b0d3601643474031808a1c2a014cb110bf62d82011c0af004600c4014817b015100c60118031003a033404586eb0496008c018801d019a022c37580c107921bb422c86cf0db61a2c01180310182115c36e836509b613bc617804d02b20212045c001004600c4014808b01820e441ce823700a608bc06a84a90c3e21d41f680e306a21ed2071c0230062030407183370c8a139c07e40e3804600c406083c70256021402688ff0b7e19d206ac001004600c406087fb0fca1ecc069c3c901a5033601180310052030406a80e3019a0e7411b86610f661d84470823f0e1a09cc46a40e381aa030425d80230062007405c86ed042204a40718c570a2211cc212830f075e28f42968a4f092e078c19183530d9e07bc07840d58182008c0188029011604a41e3801d08f62df406a85090cea154408686dd08b61b3a086c3c707220e744e6810c813b027450e411b8e9a08343ab410d878e0c744ef861f05721eaa014c029004600c2014c023018208cc11a810d01c604ac0268029046a056423484ef0cea22b408d8a7b0c4d046e22b8d2300a5040e16b819a81e3306415a4023846e054c0114085821a08c2011c0230182046c3c781cb01e204641ca877e804703040008103010a055c3fd8155021a01343b180230dde001409583cf02950556081800102a9055e08180011a09055644f86428207109c08181550422070421841558206109c060823505da0c1c186839f05b5048646d8510820700140aa8157086604ac0458397084e030444f8389034e043455c804d02060fb43b084ef19d9040e06085310a5a) (ReplayFast.packedGroup 6 0x11441a284c30ca615540a240c58002009c35980bd0016088c01180350fb2041c0b1806b1b0616d42a78c03056e1ea2061c01b09de085c58840c18652009a05acddd131e060a059c0a3018902c607e878e814f026404b873c811f0ba419e406180621c343818b7d0df9014e005803080a3029c059403b878e1422010c0270002002c010808f0076097401a403b80160084047836314c6014a010c06d01620084192803b00a201f43a84051804e023c010803b00a2058c008804d0146343c0d5405185960e441a981f906161c1201dc22109b100861658027093a02c40478001002e13c427a84f3009a008c01a83b904920edc05a816302ce057c0108639107a206c46b8651060210e449c84c505aa0d2c19885a903ea014453984a08043009c000808f0162005c27a804d004600d427884f3077209241db80b502c6136c1c8802100761c12010c4e3093a0b2401080b502be059c61882d5094229cc03085fa816b1274271843b11b218ac31988ad107a21cc312865500420b2466b893912620d2c1a183f9148e101a00bc06d0002005c340881b1bba0e443c3807d0eb1005e24e8bb7002e0e4435b4017893a138c29182730a420fe41b98bb70002005c23a847d0772013410b8b0d016a058c060862b115a20f45888655178e06bc62e86aa81830fe424e84e3087a29ec16386ab035e24c463240b5832e0e441158704802f1274271852107f2148c5db801715ae02d200bc4e30c5622b441e8655178e005c646893905be0d2c1d040b5893a17f421d83010872059c0af80b50ca2086205cc1c7098902d6271883d178e066c16f85e9193e1752058c027059602c423d808f09d201ec33a855116fa008c01a8ddd030502c601382cb14d20e741c880a8815b040412283e481531ecc6aa87e4812b06dc08082c4811f009c005839d072e0e4416587a90fb237ac6aa842680ff00943ab4075825a3334065402780fe009c3ee80950ff6023c005834f0061009e04a87fb011e02a43c880230e9201fc387801b0f461b2c03a800b08b600c43da839706a60e2437787e7025e058401382dd05d618e430f83a30932049417d407580fe1c3c03a845b0f6901d603a83970ddd01d604780950ff602a43c8880f0cea233c2e485b70c4a01fc3d186cb001604bc018883b16a604941a2825900ea1022054c08f00fe1d8c38780250dde002c01880a90f6a0d1404a87fb00461d2413a810d0c3d02a603f87cc812b01fc3e6807f0e1e1d8c01180950dde009426c40958ec601fc38780bd012a02e43c8810101c1025603f870f00461ed41c487e70e92025c047812306a6002c01887a30d96045c08081490f221dec4258aef0b5e16dc0f98607107a18943ff818e811f02543b1826b011e1e4204ac09505961bba04dc2dd08f6203427780410cde0b3c41e85e90932101204ac7fb00fe002c018870f00461d240fd845b0fba13f43da408f820205a41c6851080ff1d8c03f808f0ff602540808790812b002c3fc81ef00461d2415481631b361364377408f80461d2400581b880ff002c3fc80230e9201fc08b87dd0046023c3c884d90171023e011874909f601f43778c2d077d02360f08477038600f2042c84d0099020623b825480fb04040b4803d051e06fc15f406b82c604bc00e81ef0c9e26b42e38039101608e202fc1b704b500be07d80f7018624dc0c8892a804f202c0b0880b0aaa0bac0174013848a365a005c00b057a01f400984bb004e072c0058389041e1b6c345805f010a13a4035845906ca1b3a005c01300fa1b94005808507ea017c27484bb004e072c1058ceb1ace19bc43981de801701f4009800b03f61b8a005c07d00261164367800b13b61b9402f806b045e0b741ab86db0d160b446d486d5141a0f741ef8141010217ec31583d1048101f602f84bb004e072c0468023006a01f423b804d079e04c203ec4bb004e072c0358023006a082c1628113197612ec01381cb011e01f41c4808d010a017c22c81b30e09023e02f8085011a01ac03683c7013e26142a88c0a811b12ec01381cb011e1164035805f0976009c0e582d100da30b404f86fb0d1e082c12d81d10099021603584bb004e072c009800b0dde02140fd820f08b2025438740858976009c02f808500d901ae22b800b0f6a017c04680130dba12ec01381cb01360f3c09184e90366140c3d5867b0cea19e41c4858f0aa218941078099078a365463f838712ee0db407683f900d60d3423680de81370f3c09186a913da06cc337867b0cea19e43d581d510e6163c2a886250712083c5508099078a0e1c26f84d7022a03b4035834d0106043a046c2bd0119023e0fd807c811b1eac0058cc900be1ed427480130dba12ec01381cb03f6083c02f83b50bf60d5c2f484bb004e072c011820b04b6147401a405f811a017c15b808e811b026c2b9809b00be0af425d80270396023404d84bb004e072c02f81fb041e0af4009802d045e116404c83dd0e09026e25d80270396017c0fd820f0026026c04a80430dd9026e25d80270396017c0fd820f00261d840168095985a01b2046c7e5039e1c32045c2451611017e02f808b08b21c3202fc013011a017a047c7b3011712ec013808a811b115c25d80270396023427587b2811b02a4036402f8852361c121402780160004017800b0002004c05c83950f6a1bbc01c81fb00da))) (q (q (ReplayFast.packedGroup 6 0x19b402983cf0a1219dc30989510d1e1bec33d86f50b72173c337883d00360ec442a81eb04e6015415780ff019608f41a284c102e6111c0fc4015803a0054019c3970dd900560118005006a0a04017805700120f3c0b1821308f2120400a866f0cf6173c2dc876910aa311442489e703ce137426f82f505f603dc07f83ac802b058c109848108f204a41e788cf081a140c2db880f128616342e4876910aa31140f383e301ee24dc0748015018900864ab840e803b0074002806900661b3c004870d078e002c011803500a619b4284867b0b9e16e403780210ded01be04987010d1e1bec10b8823017e02940af808711a607ac0714021804600d40108dab0e0900ce036801d000a01a4004801b02c600cc05886c70f42002c3fb81ef00de01340e685af0b6a203c303854f104e17240ca8b490e022c6405f817304e60bfc11d8333015603d41f7894a80df002c3fb87a10d8e058c00d806f0042042411e87e5015605cc65085990b36181c40588d716f2252c112843b0ce601161f784a480670a040178163078e04a40518b810166153448085b70b8e0b5416b81e703da1634019401d80460072020c00b0ebd007601a800b05461d7a004c009015a0072004c01d014e04b43b080a7003a002408b811100820af4022404185961b52004c0a7003a043400480410256041a020c041014e007408683750345010600e80410182029c022c75901fa013427780cf03f611ec69e875680830074053810d008203ec09581a28083002c00e810d0082068c09c86d48083011423d8023006a062c00e80fd08021a6c36a874f03f6035402040a783f6029a098c3970da9029e0118035003a029c38687db02c6028c3b080fb057a046c3f28269125e16dc4278987056e1eca053c0350016007405386fb0d1e1c0c37a866d07aa028c07d82bd02361c1423b804d042e13bc2bb80d51a7a28da053c0350016058c09880a7045a16dc2da884f104e1d9c3ec82bd07aa091a098c00b05520104092c34104ba034a06ac0a307aa002c018801b002201342778577118a057c0b3866f0cea20f44568c01030207e423785e880830b2c371401d83f6001409882bd00d20b2c0f2813b003a00b4069847b08b603541a982d10bfa01043158125009904ee10680688267003c01186f2826304c437c8023006a003c16586ce826300141658023026200b40078034826304c401a402d805a1bb2098c00f0502034a097c023050200d2096c12b020e00240868116825703ec4f080d0824b03c411e817302fd01e60808079036219aa08fc34508350476103828502370afc16081bf01a10426078823e8097012c0b6410781f60b0a032c109020e019208bc0fb0221042e1f4800480e703c403981dd04a50396085825480e703c408740398072058c04b8123183e266c526857b0b060f3446b862115f2364c63e400580e601a400580e50e9a0e5c08b8389156a0dec002411780e60e5403440e580e601a41cb838907f61d32039c0e50df2008c399811700e60c943bf817d14f901ce03986d901ca002c1ce8ab4822f01cc16586d880e7039437c80230e6630b43bf82b701ca1be4011873302c6027c08b81cb08f61e3c1dc8765042e08a42db8625109e01cc616877d0d462bcc70b84a5023637cc45284bd070d046e192877e822f008c07287330df2058c21d802301ca1be43998163013e2462072c45b0efe062c0e580e50db2065c08b878f05960d4c1a28146822f2df416540e588b61dfc01187330396027c072878717ca0d4a072c45b0efe072c62182bc804f009c0728110822b146415340278a5a009a088c531004d043e2998026821b0d540134109852e009a083c295004d03f6146802681f70a4c01340f18536009a071c0bf089503862cf8030816f11fc0344021816e008206fc20f00d102260058088819f002c022406980d21e1205ecaaf04ce0bf2007c0bd001d01ae00587b0801f003c035402f80161b0a007c097003a01a40fd800b005e0004013800f0236193a017c001004e003c0c58221042a0004013800f0016203c2e4867516a62db446781e70b56361c5b8810d0b8e20ec5a9857b025e0004013802f001d01ae0008027001e007403486c700161fdc03581fa80e701cc31a40bd803a01a405e8007800e33f400383db019e092402640cf80ba085c2398001004e23e40074007800e134c1874007819e001c02640d380161baa003c05d084a11ac0008027001e025c094845f15de212c0f781ed03ce16dc40785c9055a001c02bc00b0f3d001e4ba8b29012e001c1e68056819f0524067830f084a0eca067c3e104c1032601381a50539031645585ab1b0e102a034c0c50dc601a404dc39d0f5101a60118035018a1b8c04d849701921f6c06784730a1a0edc1658001004e006c00587d9068a04a4034870306a60e446f5842305ba05ba067c001004e125c00d800b0fb20b2c1a280690e060d4c1c8889b05ba37aa064c09b092e031437184fb01920b2a04dc0c50dc60b2c00587d90002009c06286e3068a026c3ed852f0a5a0fb4088812900d21c0c1a981ad072237ac25c8c7d05ba1444286861d069204ec41e802b19c2326a04dc00b0fb2008c01a801b0002009c06286e30d660a0438187571a820d4c001804d008213bc10b82d31a46057c04d40cb8a12270c33c82ab0211032600587d90fb6) (ReplayFast.packedGroup 6 0xd040698c2d056e01aa010c00303f6000400280bb0f2900360268019005a01b40b180850b6e16d42c688270876000c000800500da088404c818b08e6087c080851303e20edc1c9800d0202081c1228aae801b000c0008005022604d4068800d01da013c02580470352033200cc01907aa008c01a80a3091e11ec029401980060004002802d0032087c0808207012a1bd200cc003000200140368a430b6a209c2db858d0132044c09a80d1001a013c10f810100320edc17c80ed008e008402583ff033d00860018001000a04040ed811a8033000c000800508fe087a007c12103b100260008004800f000c003801709d2002402980230df61a3c38186cf08f600d403d809f003619bc33d8677052222a419c88730aa6184c0b3815f05aa0d641ad801900ea12844698187038e296a004c017000e008c02980350012003c1a9400980421ea419380210f5211ec00184e9093a0e3c004400f868a11ec00184e9001d008600d847b000613a40ae807b013e19bc33d86750cee22a419c88730aa622b430982c705aa0d641ad8ad9003201d4649843f0172148a00ec3c709d20c7c6c2857b0c3e1a0400c8256802f001c001801700a6008c38186cf006a048c09b8c430e0a0e3c37e401786a6008c01a800300a6001c00b87db0dda048c09b8c4314a9005e0018001000a02540898017016e0edc00e89a10c46184c1138c8c803b116c3d4401780060004002822b012a0414139849d004600d4677813f00b6007408a801707721f2200ec3c9006a074c0268a9711ba1a0200bc09500b608ac0828003022a116c6de810b00f221ba003c003004600d400384fb09d2005c02986fb0d1e1c0c25d847b078e01ec030866f0cea19dc33c832510e6154445686130c4a24e424e8a8115fa342c262841514e6121a00bc00700a6000c0008005003a00f400240078006000400280070e1a01f437a4007884e005c001800704fa014a003c01705ce000c0008005004a014c1a2849d0f7211cc1048006802f000c000800500a6008438687030dfa005c192402181360d4c0018001000a014c1ce87b3002f005c0088e1c801f12745da40098fa6249c5db4003800602bc01a800f004e000c00480210502003c04b802700120f3c09180030042058c11685b70b1a039c06b804101f600ac004802702c60c0c1164021812e048c1e7805308f6142433d858f01ce035c010402b81020132010c48f009a03f4040400f801e009c00480350036058c015868b01a611ec1e7834107b2142421686e30c1e189433a8091071222b43728af908822cc41ca80210db900ae01a8163004e00241e7802b08f6104a015c03500060aa400ac3970029003e0138009079e000c1548035001e1a2c36780d308b611ec28486dd0cee19e41a286130c4a049c20c81c91386108c0798454801f003c029802b072e1c0a015c0030062013407e8477005500c610b802709de000c0db8009079e11ec28486790c4a19dc309866f03aa0e5c1ce86b30f520d1464481c90986125c01882c3021e044c4c44031855209cc032824d00ce036422a400f804e002400786cf01a62df422d86dc801f000c13280a3004e00241e784fb000613bc10b800b006211ec01d86650cde19d40af883d018622b401f868f001e16440818438807f002c018803d804a2df440e40278046009a015c1fd019200f2013c02700561d1c0018009072e1bb401f8163072a217c3d9403f872e1bb43868123012e06dc1a9838908b61f943d9876101f60afc07782688057053c00140278006002401387db00560d9c3ed402b8e8e028c01b8011009a00ac3868163125e16dc427898f008900ae10b83c901461e8436381b7004a0e743d9898f1a7615043028601005605640b3815f0b1e209c0d08353031217f4239847d08ea061406d804701d5009e213800900060404005850f09221094288839b075e009a01bc00b0fed007603f8702802b002c12e80de801f002c0048397064a0182003c7510ec20e5c5be87568007001c001800f09f60222007c0050006001c0048023006a003c02e8023006a006c09484bb073a0e5c1a9839100d200dc1e480a3137202d41ab86a90ea21e4c2fd86050aa200542dc858f0c42013449780e70ffe085c0b5816702be036a00ac14901e203940394003800a007400a86ed072e00543b08007002a1bb40018069004600d406787a10d8e00241a9803f008b0e743d9403f86ae0b441a282dd018e210440c8a0b010e011200ac007019e00240038005002a008c01a847b079e04a41d8850903d607cc33d86750cf2173c2dc88ad0c4a2154180803f0d16028422d80ff023e1b7201fc47b079e142433a88ad060219ec2e788550cf218942c785b9076207cc0f581290426057c0b3836301ba2074001845b0d5201540508c81087203dc20f8311126e024416c4015804600d423d818b00d200ec33d86750cee173c2dc858f0aa222b4309830112a204a4051821b1bba060446681670092158c42a809304e601640434007800e1be409980070df2002436780a500a6008c01a89b9073a1bf2003c051002a01bc0348007007e0172003c01500de01a40028007014b0e5c0344007800e1b4a037c023000a002401a8b810b6e203c42785c9089a02d40694015802a0146002801d801e01b200ac01d002a1b3c02880150de60014004870d0016)) (q (ReplayFast.packedGroup 5 0x240038797029e001c0028797072e1b6c01180350f42004c000400780060024002800d001e0044003800b004600d40c58017002a1f6c03e80b702d22ad41c783b702261f4c68f886b1abe021200bc00f000a00440018009004600d4006800701be1acc00a87db00fa0c9437180390f5100560028011004600d4006800702c6037c3588002802300640018009072e02bc01a800102c60054001800501a61ac40084015801e000c0048427000202bc01a8013006e000c0c58015009a021427a80710b5d005600180630011004e0b1800d0326000a000c003001202bc01a801b000200340298013093a006400a84e9079e33ac6d3819d08f619bc33b8679003e071443986130c4a113c03b401580a60034001870d08b60e240544013800600241cb805306a60e5436786fd00261c3408084d318b2022a009c1190019003e0028757000a008c01a8427002a010400787610502005a007c00300120404009800e802f00340018ceb002e064a00cc003029e002200bc19d1b4e19ec0b381c50b72080200ac1310ead004601987da800b00640018363000200340058023006a00143fb801501a603840de8ddd0375001600683630032005c011803502c6000c00080050792028c00881231b0a02742bd861f0d0229dc22180ab171e0094026802112420072012c01b161a38841b5402180060d8c000800d0022006400b8023006a2bb416a812302c60f240518d850c3e338c163857b14ee2b642218b8f19260e1c3408653003601341dc84c503d2126c6104011800600040028011004201f402140218022008c01a80a3001a0d8c00c801702c6000c00080050dda0234026892f0b5e16dc427898f0006023402684f50f6601c41924011801a0d8c00c8017004600d40b180a30022013449785b5104e2be4001801b0b5e21cc586840103aa03e42db8625109e2c5c27a83c900520f14093869b07c500460018001000a004436a401d8ec200660018001001a13a41e380190016001401180350036058c01281430516027c616831f052201346c28057005e008423c84770c3e1a0400e8d8d07ea0fc43f184a30846044c020828703fd009600c8023006a002c001800102490086006800309d21204663401986c6001c006c00303f60004002800d00321f6c05b8245011d006600681fb004600d400d80030002001406f800b0d66114400c870300be1dbc10b880d0cde19dc0ea88730c26020c07c8077093a0d4a00cc1fb001a04bc06f400d8596000c0008005001a11dc00c800b0046017c01a811d0dea0d043af401980060004002800d08ee04743b0810b048a0e4c05e400d809a00640068021006a) (ReplayFast.packedGroup 0 0x3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1217,Z2408,Z3712⟩,⟨(R u1 Z389 1),Z1569,(R u50 Z2770 50),Z3882⟩,⟨(R u71 Z733 71),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3989⟩,⟨Z952,(R Z2194 u44 44),Z3437,Z4068⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1288,(R (R Z2460 u44 44) u64 64),Z3760⟩,⟨(R u14 Z457 14),Z1598,Z2815,Z3908⟩,⟨(R u14 Z770 14),(R u37 Z1915 37),(R Z3232 u64 64),(R Z4008 u22 22)⟩,⟨(R Z1017 u92 92),Z2276,Z3514,Z4099⟩⟩,⟨⟨Z184,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3792⟩,⟨Z551,(R (R Z1655 u92 92) u128 128),Z2869,Z3930⟩,⟨(R Z807 u78 78),Z2023,Z3322,Z4027⟩,⟨Z1126,(R u14 Z2336 14),Z3612,Z4119⟩⟩,⟨⟨(R u71 Z331 71),Z1531,(R u37 Z2703 37),Z3835⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1788,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3950⟩,⟨Z878,Z2086,Z3373,(R Z4048 u27 27)⟩,⟨(R u71 Z1174 71),Z2372,Z3656,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1222,Z2420,Z3718⟩,⟨(R u1 Z405 1),Z1581,Z2788,Z3886⟩,⟨(R u71 Z745 71),(R u101 Z1895 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3994⟩,⟨Z969,(R u124 (R u108 Z2252 108) 124),Z3452,Z4072⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1312 u28 28) u58 58),(R u108 Z2468 108),Z3764⟩,⟨(R (R (R Z488 u66 66) u73 73) u78 78),Z1606,Z2829,Z3915⟩,⟨(R u14 Z774 14),(R u101 Z1941 101),(R Z3236 u64 64),(R Z4013 u22 22)⟩,⟨Z1050,(R u37 Z2291 37),Z3546,Z4105⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),Z1461,(R (R Z2618 u49 49) u52 52),Z3820⟩,⟨(R (R Z571 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),(R (R Z2884 u52 52) u64 64),Z3936⟩,⟨(R u1 Z817 1),Z2030,Z3328,Z4033⟩,⟨(R u7 Z1139 7),(R u14 Z2342 14),Z3616,Z4125⟩⟩,⟨⟨(R u7 Z335 7),Z1539,(R u101 Z2729 101),Z3861⟩,⟨(R (R u14 Z676 14) u30 30),Z1819,(R u57 Z3106 57),Z3955⟩,⟨Z891,(R (R Z2138 u44 44) u58 58),Z3384,Z4053⟩,⟨Z1189,(R Z2380 u78 78),Z3663,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1228,Z2437,Z3724⟩,⟨(R u14 Z446 14),Z1585,Z2799,Z3900⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z3999 u22 22)⟩,⟨Z982,(R u124 (R u108 Z2259 108) 124),Z3486,Z4078⟩⟩,⟨⟨Z156,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u121 (R u113 Z2529 113) 121),Z3780⟩,⟨Z506,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2841,Z3920⟩,⟨Z778,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4018⟩,⟨Z1109,(R u101 Z2311 101),Z3564,Z4110⟩⟩,⟨⟨(R u7 Z312 7),Z1476,(R u124 (R u116 Z2681 116) 124),Z3826⟩,⟨(R u108 Z579 108),(R u50 Z1726 50),(R u116 Z2892 116),(R Z3941 u22 22)⟩,⟨(R u113 (R u65 Z847 65) 113),Z2057,Z3337,(R Z4038 u27 27)⟩,⟨(R u7 Z1149 7),Z2346,Z3620,Z4131⟩⟩,⟨⟨(R u7 Z341 7),(R Z1550 u78 78),(R u101 Z2742 101),Z3874⟩,⟨(R u7 Z713 7),(R (R Z1839 u44 44) u52 52),(R u57 Z3116 57),(R Z3980 u22 22)⟩,⟨(R (R Z914 u66 66) u114 114),(R (R Z2143 u44 44) u58 58),Z3390,Z4057⟩,⟨Z1201,Z2385,Z3689,Z4158⟩⟩⟩,⟨⟨⟨Z88,(R u57 Z1244 57),(R (R Z2456 u44 44) u64 64),Z3756⟩,⟨(R u14 Z453 14),Z1590,Z2807,Z3904⟩,⟨Z764,(R u37 Z1910 37),Z3211,(R Z4003 u22 22)⟩,⟨(R (R Z994 u28 28) u52 52),(R u124 (R u108 Z2266 108) 124),Z3508,Z4087⟩⟩,⟨⟨Z161,Z1384,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3786⟩,⟨Z538,Z1634,Z2855,Z3924⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),Z3318,Z4023⟩,⟨Z1122,Z2330,Z3570,Z4115⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1499 u89 89) u125 125),(R u124 (R u116 Z2691 116) 124),Z3830⟩,⟨(R u14 Z602 14),Z1734,(R u57 Z2922 57),Z3945⟩,⟨Z864,(R u57 Z2070 57),Z3352,(R Z4042 u27 27)⟩,⟨(R u71 Z1167 71),Z2358,Z3651,Z4136⟩⟩,⟨⟨(R u71 Z362 71),Z1557,(R u50 Z2758 50),Z3878⟩,⟨(R u7 Z720 7),(R u116 (R u108 Z1858 108) 116),(R u57 Z3124 57),Z3984⟩,⟨(R Z938 u27 27),Z2189,Z3432,Z4063⟩,⟨(R Z1206 u22 22),Z2392,Z3701,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1219,Z2411,Z3713⟩,⟨(R u1 Z392 1),(R Z1574 u27 27),(R Z2777 u22 22),Z3883⟩,⟨(R u71 Z736 71),(R u101 Z1889 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3990⟩,⟨Z958,(R Z2195 u44 44),Z3439,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1309 u28 28) u30 30),(R (R Z2461 u44 44) u64 64),Z3761⟩,⟨(R u14 Z459 14),Z1600,Z2817,Z3909⟩,⟨(R u14 Z771 14),(R u101 Z1933 101),(R Z3233 u64 64),(R Z4009 u22 22)⟩,⟨Z1023,(R u37 Z2284 37),Z3515,Z4101⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1392 u92 92) u123 123),Z2594,Z3803⟩,⟨(R Z567 u28 28),(R (R Z1657 u92 92) u128 128),(R (R Z2880 u52 52) u64 64),Z3931⟩,⟨(R Z810 u78 78),Z2025,Z3324,Z4029⟩,⟨Z1128,(R u14 Z2339 14),Z3613,Z4122⟩⟩,⟨⟨(R u71 Z332 71),Z1533,(R u37 Z2710 37),Z3840⟩,⟨(R u14 Z665 14),Z1791,(R u57 Z3010 57),Z3951⟩,⟨(R u50 Z879 50),Z2117,Z3375,(R Z4049 u27 27)⟩,⟨(R u71 Z1175 71),(R Z2377 u78 78),Z3658,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1223,Z2427,Z3719⟩,⟨Z440,Z1582,Z2793,Z3895⟩,⟨(R u71 Z746 71),(R u101 Z1896 101),Z3204,Z3995⟩,⟨Z970,(R u108 Z2254 108),Z3454,Z4074⟩⟩,⟨⟨Z141,(R (R Z1313 u30 30) u58 58),(R u108 Z2474 108),Z3775⟩,⟨Z493,Z1614,Z2830,Z3916⟩,⟨Z775,Z1958,Z3237,(R Z4015 u22 22)⟩,⟨Z1051,(R u37 Z2294 37),Z3550,Z4106⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R Z1469 u30 30),(R u116 (R u113 Z2624 113) 116),Z3823⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u1 Z1677 1) 37),(R (R Z2885 u52 52) u64 64),Z3937⟩,⟨(R Z833 u49 49),Z2031,Z3331,(R Z4034 u27 27)⟩,⟨(R u7 Z1145 7),Z2343,Z3617,Z4128⟩⟩,⟨⟨(R u7 Z338 7),Z1541,(R u113 (R u101 Z2732 101) 113),Z3866⟩,⟨(R (R u14 Z677 14) u30 30),Z1822,(R u57 Z3110 57),Z3956⟩,⟨Z892,(R (R Z2140 u44 44) u58 58),Z3385,Z4054⟩,⟨Z1191,(R Z2381 u78 78),Z3665,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1229,Z2439,Z3733⟩,⟨Z450,Z1586,(R Z2800 u114 114),(R Z3901 u22 22)⟩,⟨Z758,(R u37 Z1907 37),(R (R Z3208 u125 125) u128 128),(R (R Z4000 u22 22) u27 27)⟩,⟨(R Z991 u28 28),(R u124 (R u108 Z2261 108) 124),Z3500,Z4079⟩⟩,⟨⟨Z158,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u121 (R u113 Z2532 113) 121),Z3782⟩,⟨(R Z519 u27 27),(R (R Z1630 u30 30) u64 64),Z2843,Z3921⟩,⟨Z790,(R u37 (R u7 Z1974 7) 37),(R (R Z3262 u123 123) u128 128),Z4019⟩,⟨Z1117,(R u101 Z2317 101),Z3566,Z4112⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1495 u89 89) u125 125),(R u124 (R u116 Z2682 116) 124),Z3827⟩,⟨(R u108 Z585 108),(R u50 Z1728 50),(R Z2909 u128 128),Z3942⟩,⟨(R u65 Z849 65),Z2058,Z3339,(R Z4039 u27 27)⟩,⟨(R u71 Z1158 71),(R u14 Z2347 14),Z3632,Z4132⟩⟩,⟨⟨(R u7 Z342 7),Z1553,Z2753,Z3875⟩,⟨(R u7 Z714 7),(R (R Z1842 u44 44) u52 52),(R u57 Z3117 57),Z3981⟩,⟨Z917,(R u108 Z2156 108),Z3424,Z4058⟩,⟨Z1202,Z2386,Z3690,Z4160⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1245 57),(R Z2457 u44 44),Z3757⟩,⟨Z454,Z1592,Z2808,(R Z3905 u27 27)⟩,⟨Z765,(R u37 Z1911 37),Z3229,(R Z4005 u22 22)⟩,⟨(R (R Z995 u28 28) u52 52),(R u124 (R u108 Z2268 108) 124),Z3509,Z4089⟩⟩,⟨⟨Z162,(R (R Z1388 u89 89) u92 92),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3787⟩,⟨(R Z541 u73 73),Z1635,Z2859,Z3925⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),Z3319,Z4024⟩,⟨Z1123,Z2332,Z3589,Z4116⟩⟩,⟨⟨(R u71 Z321 71),Z1527,(R u124 (R u116 Z2693 116) 124),Z3831⟩,⟨(R u14 Z605 14),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z2924 57),Z3946⟩,⟨Z866,(R u57 Z2074 57),Z3357,(R Z4043 u27 27)⟩,⟨(R u71 Z1169 71),Z2361,Z3652,Z4138⟩⟩,⟨⟨(R u71 Z365 71),Z1562,(R u50 Z2764 50),Z3879⟩,⟨(R u7 Z722 7),(R u37 Z1873 37),Z3158,Z3985⟩,⟨(R Z943 u27 27),Z2190,Z3433,Z4064⟩,⟨Z1209,Z2394,Z3707,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1220,Z2414,Z3715⟩,⟨(R u1 Z395 1),(R Z1579 u27 27),Z2781,Z3884⟩,⟨(R u71 Z739 71),(R u101 Z1891 101),(R (R Z3182 u30 30) u64 64),Z3991⟩,⟨Z961,(R u108 Z2203 108),Z3446,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u108 Z2462 108),Z3762⟩,⟨Z460,Z1603,Z2821,Z3910⟩,⟨(R u14 Z772 14),(R u101 Z1939 101),(R Z3234 u64 64),(R Z4010 u22 22)⟩,⟨Z1041,(R u37 Z2285 37),Z3524,Z4103⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1393 u89 89) u123 123),(R (R Z2615 u49 49) u52 52),Z3805⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1658 u92 92) u128 128),(R (R Z2881 u52 52) u64 64),Z3932⟩,⟨Z811,Z2028,Z3325,Z4030⟩,⟨(R u7 Z1135 7),Z2340,Z3614,Z4123⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1535,(R u37 Z2716 37),Z3841⟩,⟨(R (R u14 Z673 14) u30 30),(R Z1814 u97 97),(R u57 Z3011 57),Z3952⟩,⟨(R u50 Z880 50),Z2126,Z3380,Z4050⟩,⟨Z1182,(R Z2378 u78 78),Z3660,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1225,Z2430,Z3721⟩,⟨Z443,Z1583,Z2794,Z3896⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3997⟩,⟨Z971,(R u124 (R u108 Z2255 108) 124),Z3456,Z4075⟩⟩,⟨⟨Z152,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2485 u128 128),Z3776⟩,⟨Z497,(R (R Z1627 u28 28) u30 30),Z2834,Z3918⟩,⟨Z776,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4016 u22 22)⟩,⟨Z1054,Z2299,Z3551,Z4107⟩⟩,⟨⟨(R u7 Z303 7),(R Z1470 u30 30),(R u116 Z2627 116),Z3824⟩,⟨(R u108 Z576 108),Z1723,(R u116 Z2886 116),Z3938⟩,⟨(R u65 Z840 65),Z2034,Z3333,(R Z4035 u27 27)⟩,⟨(R u7 Z1146 7),(R u14 Z2344 14),Z3618,Z4129⟩⟩,⟨⟨(R u7 Z339 7),Z1544,(R u101 Z2736 101),Z3868⟩,⟨(R (R u14 Z678 14) u30 30),Z1825,(R u57 Z3111 57),Z3958⟩,⟨Z895,(R (R Z2141 u44 44) u58 58),Z3386,Z4055⟩,⟨Z1199,Z2382,Z3666,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1231,Z2444,Z3752⟩,⟨(R u14 Z451 14),Z1588,(R Z2802 u114 114),(R Z3902 u22 22)⟩,⟨(R u14 Z759 14),(R u37 Z1908 37),(R (R Z3209 u122 122) u125 125),(R Z4001 u22 22)⟩,⟨(R (R Z992 u28 28) u52 52),(R u124 (R u108 Z2263 108) 124),Z3501,Z4082⟩⟩,⟨⟨Z159,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3783⟩,⟨Z525,(R (R Z1631 u28 28) u64 64),Z2847,Z3922⟩,⟨Z794,(R u101 (R u71 Z1988 71) 101),(R (R Z3263 u123 123) u125 125),Z4020⟩,⟨Z1119,(R (R Z2325 u105 105) u125 125),Z3568,Z4113⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1496 u89 89) u125 125),(R u116 Z2683 116),Z3828⟩,⟨(R Z593 u92 92),(R u50 Z1729 50),(R u57 Z2919 57),(R Z3943 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2059,Z3341,(R Z4040 u27 27)⟩,⟨(R u71 Z1163 71),(R u14 Z2348 14),Z3644,Z4133⟩⟩,⟨⟨(R u7 Z343 7),Z1555,(R u50 Z2754 50),Z3876⟩,⟨(R u7 Z716 7),(R (R Z1843 u44 44) u52 52),(R u57 Z3118 57),(R Z3982 u27 27)⟩,⟨Z921,(R (R Z2168 u105 105) u122 122),Z3425,Z4060⟩,⟨(R Z1203 u22 22),Z2388,Z3692,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1253 57),(R (R Z2458 u44 44) u64 64),Z3758⟩,⟨Z455,Z1594,Z2811,(R Z3906 u27 27)⟩,⟨Z768,(R u37 Z1912 37),Z3230,(R Z4006 u22 22)⟩,⟨(R (R Z996 u28 28) u52 52),(R u124 (R u108 Z2269 108) 124),Z3510,Z4093⟩⟩,⟨⟨Z163,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z546,(R Z1653 u92 92),Z2862,Z3926⟩,⟨(R Z805 u78 78),Z2011,Z3320,Z4025⟩,⟨Z1124,(R u14 Z2333 14),Z3609,Z4117⟩⟩,⟨⟨(R u71 Z322 71),Z1528,(R u116 (R Z2696 u114 114) 116),Z3832⟩,⟨(R u14 Z609 14),Z1773,(R u57 Z2925 57),Z3948⟩,⟨(R u50 Z868 50),(R u57 Z2076 57),Z3359,(R Z4045 u27 27)⟩,⟨(R u71 Z1171 71),Z2367,Z3653,Z4139⟩⟩,⟨⟨(R u71 Z368 71),Z1563,(R u50 Z2765 50),Z3880⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),Z3166,Z3987⟩,⟨Z945,(R Z2191 u44 44),Z3434,Z4065⟩,⟨Z1210,Z2395,Z3708,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1221,Z2418,Z3716⟩,⟨(R u1 Z398 1),Z1580,Z2783,Z3885⟩,⟨(R u71 Z742 71),(R u101 Z1892 101),(R (R Z3183 u30 30) u58 58),Z3992⟩,⟨Z966,(R (R Z2222 u105 105) u123 123),Z3451,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u108 Z2466 108),Z3763⟩,⟨Z482,Z1605,Z2824,Z3913⟩,⟨(R u14 Z773 14),(R u101 Z1940 101),(R Z3235 u64 64),(R Z4012 u22 22)⟩,⟨(R (R Z1046 u5 5) u22 22),(R u37 Z2290 37),Z3545,Z4104⟩⟩,⟨⟨Z247,Z1447,(R (R Z2616 u49 49) u52 52),Z3817⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R Z2882 u52 52),Z3935⟩,⟨(R u1 Z814 1),Z2029,Z3327,Z4032⟩,⟨(R u7 Z1137 7),Z2341,Z3615,Z4124⟩⟩,⟨⟨Z334,Z1537,(R Z2722 u49 49),Z3854⟩,⟨(R (R u14 Z675 14) u30 30),Z1818,(R u57 Z3013 57),Z3953⟩,⟨(R u50 Z884 50),Z2135,Z3382,Z4051⟩,⟨Z1187,(R Z2379 u78 78),Z3661,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1226,Z2435,Z3722⟩,⟨Z444,Z1584,Z2795,Z3899⟩,⟨(R u71 Z749 71),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3998⟩,⟨Z973,(R u124 (R u108 Z2257 108) 124),Z3458,Z4077⟩⟩,⟨⟨Z155,(R (R Z1335 u89 89) u92 92),(R u121 (R u113 Z2525 113) 121),Z3778⟩,⟨Z500,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2837,Z3919⟩,⟨Z777,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4017 u27 27)⟩,⟨Z1058,(R u101 Z2304 101),Z3563,Z4109⟩⟩,⟨⟨(R u7 Z306 7),(R Z1472 u30 30),(R u124 (R u116 Z2678 116) 124),Z3825⟩,⟨Z577,(R u50 Z1724 50),(R u116 Z2891 116),Z3940⟩,⟨(R u65 Z843 65),Z2035,Z3335,(R Z4036 u27 27)⟩,⟨(R u7 Z1148 7),(R u14 Z2345 14),Z3619,Z4130⟩⟩,⟨⟨(R u7 Z340 7),(R Z1547 u78 78),(R u113 (R u101 Z2738 101) 113),Z3873⟩,⟨(R u7 Z710 7),Z1831,(R u57 Z3112 57),Z3959⟩,⟨Z901,(R Z2142 u58 58),Z3388,Z4056⟩,⟨Z1200,Z2383,Z3670,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),Z2450,Z3754⟩,⟨(R u14 Z452 14),Z1589,Z2806,Z3903⟩,⟨(R u14 Z761 14),(R u37 Z1909 37),(R (R Z3210 u122 122) u128 128),(R Z4002 u22 22)⟩,⟨(R Z993 u52 52),(R u124 (R u108 Z2265 108) 124),Z3505,Z4085⟩⟩,⟨⟨Z160,(R (R Z1339 u89 89) u122 122),(R u50 Z2560 50),Z3784⟩,⟨Z529,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2850,Z3923⟩,⟨Z801,(R u101 (R u71 Z1997 71) 101),Z3317,Z4022⟩,⟨Z1120,Z2329,Z3569,Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u89 89) u125 125),(R u124 (R u116 Z2690 116) 124),Z3829⟩,⟨Z599,(R u50 Z1732 50),(R u57 Z2921 57),Z3944⟩,⟨(R u113 (R u65 Z856 65) 113),(R u57 Z2067 57),Z3351,(R Z4041 u27 27)⟩,⟨(R u71 Z1165 71),(R u14 Z2349 14),Z3645,Z4135⟩⟩,⟨⟨(R u7 Z344 7),Z1556,Z2755,Z3877⟩,⟨(R u7 Z719 7),(R (R Z1844 u44 44) u52 52),(R u57 Z3123 57),Z3983⟩,⟨Z924,Z2170,Z3427,Z4061⟩,⟨(R Z1205 u22 22),Z2389,Z3696,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1254 57),(R Z2459 u64 64),Z3759⟩,⟨Z456,Z1597,Z2813,Z3907⟩,⟨(R u14 Z769 14),(R u37 Z1913 37),Z3231,(R Z4007 u22 22)⟩,⟨(R u116 Z1009 116),(R u108 Z2271 108),Z3512,Z4095⟩⟩,⟨⟨Z164,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3791⟩,⟨Z548,(R (R Z1654 u92 92) u128 128),Z2863,Z3929⟩,⟨(R Z806 u78 78),Z2022,Z3321,Z4026⟩,⟨Z1125,Z2335,Z3610,Z4118⟩⟩,⟨⟨(R u71 Z330 71),Z1530,Z2700,Z3833⟩,⟨(R Z625 u5 5),Z1787,(R u57 Z2928 57),Z3949⟩,⟨(R u50 Z873 50),(R u57 Z2080 57),Z3372,(R Z4046 u27 27)⟩,⟨(R u71 Z1172 71),Z2369,Z3654,Z4140⟩⟩,⟨⟨Z386,Z1568,Z2767,Z3881⟩,⟨(R u7 Z725 7),(R u37 Z1880 37),(R (R Z3179 u58 58) u64 64),Z3988⟩,⟨Z948,(R Z2193 u44 44),Z3436,Z4067⟩,⟨Z1213,Z2401,Z3710,Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
