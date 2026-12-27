import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2165092 : Store4 := (node (node (node (node (node (lf 286725) (lf 5704818693) (lf 3211535) (lf 16912449615)) (node (lf 1253401) (lf 1744981) (lf 3539285) (lf 1253401)) (node (lf 3557072901) (lf 140202833862815) (lf 15033171975) (lf 3557072901)) (node (lf 3557187619) (lf 140203907735727) (lf 117659287601196) (lf 3557187619))) (node (node (lf 1368199) (lf 12101424440460528091144) (lf 3522845) (lf 138553498501216)) (node (lf 119857371906203) (lf 1843415) (lf 3514795) (lf 119857371906203)) (node (lf 32438613270563) (lf 15705358498) (lf 10201096216) (lf 32438613270563)) (node (lf 1482921) (lf 1007667) (lf 131953475846196) (lf 1482921))) (node (node (lf 1302673) (lf 7315497029) (lf 3375413) (lf 1302673)) (node (lf 35736342749209) (lf 122060556427418) (lf 3252619) (lf 35736342749209)) (node (lf 11068532859376786292748) (lf 1925227) (lf 109961632350236) (lf 11068532859376786292748)) (node (lf 139100906021045) (lf 1711436586065690716) (lf 12885549120) (lf 139100906021045))) (node (node (lf 46732801122323) (lf 1827023) (lf 3506497) (lf 46732801122323)) (node (lf 10699336765825203077155) (lf 123709890928845) (lf 11274616839) (lf 10699336765825203077155)) (node (lf 62126769446953) (lf 8389500973) (lf 11274936360) (lf 62126769446953)) (node (lf 483359) (lf 17114710238) (lf 13422420040) (lf 483359)))) (node (node (node (lf 872488965) (lf 98530627489893313900199942) (lf 3326223) (lf 123159530176596)) (node (lf 1261025489527685140) (lf 1531274456545771588) (lf 3473751) (lf 1261025489527685140)) (node (lf 3154452519) (lf 8265145767599913156766) (lf 16107044871) (lf 3154452519)) (node (lf 417811) (lf 1974385) (lf 138550008840236) (lf 417811))) (node (node (lf 40133852209157) (lf 876621) (lf 3506467) (lf 139653412798566)) (node (lf 10478164982626875817996) (lf 1745097) (lf 3359079) (lf 10478164982626875817996)) (node (lf 102816082665643) (lf 1892455) (lf 117657945423896) (lf 102816082665643)) (node (lf 1384601) (lf 1040503) (lf 12482797626) (lf 1384601))) (node (node (lf 927837191354318982) (lf 7315496973) (lf 3506485) (lf 927837191354318982)) (node (lf 53330676293661) (lf 68725718605909) (lf 3375485) (lf 53330676293661)) (node (lf 401455) (lf 1941739) (lf 117658213859356) (lf 401455)) (node (lf 139101174472885) (lf 208915598770268) (lf 123158187999296) (lf 139101174472885))) (node (node (lf 46730922074117) (lf 62128917192721) (lf 3342663) (lf 46730922074117)) (node (lf 1351717) (lf 139103053717709) (lf 12080701492) (lf 1351717)) (node (lf 132503030849709) (lf 139104127639725) (lf 123156577386536) (lf 132503030849709)) (node (lf 11732696719620588290078) (lf 3285391) (lf 126457259802696) (lf 11732696719620588290078)))) (node (node (node (lf 2483134469) (lf 1035945575865442438) (lf 3408153) (lf 139652204838996)) (node (lf 1253525) (lf 1531274456545656852) (lf 3211615) (lf 1253525)) (node (lf 1384489) (lf 1585320401457348688) (lf 17046683655) (lf 1384489)) (node (lf 1387137825643986964) (lf 132507124990160) (lf 12080144436) (lf 1387137825643986964))) (node (node (lf 79791760605864921497911300) (lf 1925325) (lf 3424553) (lf 79791760605864921497911300)) (node (lf 270367) (lf 1646745) (lf 3285391) (lf 270367)) (node (lf 129205167022243) (lf 925799) (lf 138548666662936) (lf 129205167022243)) (node (lf 12617998506) (lf 8389615723) (lf 116560715481146) (lf 12617998506))) (node (node (lf 3288473609) (lf 13758931085) (lf 3506487) (lf 3288473609)) (node (lf 53330676293649) (lf 68725987057741) (lf 3473789) (lf 53330676293649)) (node (lf 1450033) (lf 1941613) (lf 138548935098396) (lf 1450033)) (node (lf 139100905971869) (lf 139104060407996) (lf 139650862661696) (lf 139100905971869))) (node (node (lf 83418980840616371454885892) (lf 132505178579089) (lf 3260747) (lf 83418980840616371454885892)) (node (lf 29140078338083) (lf 1826911) (lf 1105987) (lf 29140078338083)) (node (lf 132504104607917) (lf 139104127393965) (lf 139649252048936) (lf 132504104607917)) (node (lf 106115489988768) (lf 3449251) (lf 14227767375) (lf 106115489988768)))) (node (node (node (lf 188423) (lf 44535120453641) (lf 3195163) (lf 138552827412566)) (node (lf 10404368998033204142098) (lf 12618104422856248672278) (lf 3375457) (lf 10404368998033204142098)) (node (lf 3288670217) (lf 15101321437) (lf 94568200896536) (lf 3288670217)) (node (lf 319511) (lf 1007735) (lf 116560312827956) (lf 319511))) (node (node (lf 9887797112474236461060) (lf 5436448837) (lf 3391789) (lf 9887797112474236461060)) (node (lf 6375596055) (lf 104576584825608357357961242) (lf 3359091) (lf 6375596055)) (node (lf 59926672416805) (lf 925769) (lf 98966515908636) (lf 59926672416805)) (node (lf 106115557187741) (lf 8523833435) (lf 131953878499386) (lf 106115557187741))) (node (node (lf 82814444134824463330082835) (lf 778319) (lf 3375425) (lf 82814444134824463330082835)) (node (lf 1335331) (lf 123709890978005) (lf 3383707) (lf 1335331)) (node (lf 35737416605737) (lf 8389533805) (lf 102265856147496) (lf 35737416605737)) (node (lf 532527) (lf 14093884496544902529118) (lf 15033172035) (lf 532527))) (node (node (lf 116560313385109) (lf 6107603027) (lf 3375445) (lf 116560313385109)) (node (lf 29139809902597) (lf 105785658228184424395685918) (lf 14227767303) (lf 29139809902597)) (node (lf 132504104607889) (lf 110621361578709332299202606) (lf 11543273516) (lf 132504104607889)) (node (lf 1613893) (lf 3227913) (lf 15435874383) (lf 1613893))))) (node (node (node (node (lf 9518817198302440767492) (lf 13691846853) (lf 3244303) (lf 17046683727)) (node (lf 13745439023113) (lf 51132995625029) (lf 3359063) (lf 13745439023113)) (node (lf 94569275629730) (lf 140202699612375) (lf 15033491552) (lf 94569275629730)) (node (lf 3557187603) (lf 140203773485287) (lf 123156845821996) (lf 3557187603))) (node (node (lf 1630343) (lf 936859236700815496) (lf 3178785) (lf 139653010145376)) (node (lf 1286173) (lf 1761481) (lf 3539297) (lf 1286173)) (node (lf 10994520702001000833058) (lf 892997) (lf 109961363914776) (lf 10994520702001000833058)) (node (lf 1482905) (lf 679987) (lf 138550545711156) (lf 1482905))) (node (node (lf 1433745) (lf 5167947789) (lf 3391797) (lf 1433745)) (node (lf 53328528793625) (lf 1810525) (lf 3449251) (lf 53328528793625)) (node (lf 11068532857727317475340) (lf 7315742763) (lf 10469629980) (lf 11068532857727317475340)) (node (lf 103916399599773) (lf 208915598884972) (lf 13893107776) (lf 103916399599773))) (node (node (lf 29139004497941) (lf 1958095) (lf 3522881) (lf 29139004497941)) (node (lf 11476967587) (lf 139103322218709) (lf 11275395112) (lf 11476967587)) (node (lf 62125695639569) (lf 68726792233005) (lf 13892911144) (lf 62125695639569)) (node (lf 1040443) (lf 3195139) (lf 116561655005256) (lf 1040443)))) (node (node (node (lf 1409359877) (lf 98531217785703672605851654) (lf 3358995) (lf 126458065109076)) (node (lf 1261021641035644936) (lf 1531274456545771540) (lf 3490135) (lf 1261021641035644936)) (node (lf 6912548903) (lf 1843297) (lf 16107233392) (lf 6912548903)) (node (lf 1482805) (lf 62129856716849) (lf 139649520484396) (lf 1482805))) (node (node (lf 22541666230281) (lf 876635) (lf 3522851) (lf 138554572243056)) (node (lf 10478164982626875768844) (lf 1745049) (lf 3359083) (lf 10478164982626875768844)) (node (lf 102815948431523) (lf 7449927719) (lf 123155503644696) (lf 102815948431523)) (node (lf 105565197238424) (lf 974951) (lf 109963645616186) (lf 105565197238424))) (node (node (lf 1187857) (lf 15906513101) (lf 3522869) (lf 1187857)) (node (lf 35736342700049) (lf 53332555767885) (lf 3391869) (lf 35736342700049)) (node (lf 385063) (lf 15906726059) (lf 123155772080156) (lf 385063)) (node (lf 106115557073053) (lf 16980476124) (lf 126456722931776) (lf 106115557073053))) (node (node (lf 46732801155093) (lf 101553901283135817486237712) (lf 3457353) (lf 46732801155093)) (node (lf 24741763391523) (lf 139103053717661) (lf 12482723847) (lf 24741763391523)) (node (lf 132503030849705) (lf 139104396091597) (lf 126455112319016) (lf 132503030849705)) (node (lf 1581121) (lf 3326211) (lf 131954818023496) (lf 1581121)))) (node (node (node (lf 4630814725) (lf 1646665) (lf 3424537) (lf 123159664394326)) (node (lf 1269787) (lf 120960574849172) (lf 3277151) (lf 1269787)) (node (lf 22542605918217) (lf 1585320401457348640) (lf 17046757502) (lf 22542605918217)) (node (lf 169328347742228) (lf 132507124990128) (lf 109963242962996) (lf 169328347742228))) (node (node (lf 110511187435657) (lf 1925339) (lf 3195179) (lf 110511187435657)) (node (lf 2080595991) (lf 1794139) (lf 3342703) (lf 2080595991)) (node (lf 1053937981860438178) (lf 843849) (lf 139648178307096) (lf 1053937981860438178)) (node (lf 12617998490) (lf 8389615707) (lf 117660227125306) (lf 12617998490))) (node (node (lf 5435957257) (lf 15906611405) (lf 3522871) (lf 5435957257)) (node (lf 87046201075363972919820304) (lf 68725987057693) (lf 3506557) (lf 87046201075363972919820304)) (node (lf 35737416622125) (lf 68727060930667) (lf 139648446742556) (lf 35737416622125)) (node (lf 139100905906333) (lf 139104060407996) (lf 13422362691) (lf 139100905906333))) (node (node (lf 117108525703317) (lf 132505178546321) (lf 3342667) (lf 117108525703317)) (node (lf 3020202019) (lf 53332690034775) (lf 13422878792) (lf 3020202019)) (node (lf 132503030833297) (lf 1957999) (lf 98967589650476) (lf 132503030833297)) (node (lf 565315) (lf 3514795) (lf 14228774996) (lf 565315)))) (node (node (node (lf 319495) (lf 4899528713) (lf 3244315) (lf 139652339056726)) (node (lf 10404369013426501148690) (lf 12618104419007622332438) (lf 3408225) (lf 10404369013426501148690)) (node (lf 10920688686960707141640) (lf 1925351) (lf 98966247473176) (lf 10920688686960707141640)) (node (lf 974871) (lf 974931) (lf 117659824472116) (lf 974871))) (node (node (lf 9887797121270329483268) (lf 6241787981) (lf 3457325) (lf 9887797121270329483268)) (node (lf 778271) (lf 14967087323) (lf 3391859) (lf 778271)) (node (lf 59926672416781) (lf 925737) (lf 102265050841116) (lf 59926672416781)) (node (lf 139101174472891) (lf 8523833403) (lf 138550948364346) (lf 139101174472891))) (node (node (lf 1220629) (lf 909391) (lf 3408193) (lf 1220629)) (node (lf 2617548835) (lf 139103322218715) (lf 3441023) (lf 2617548835)) (node (lf 35737416605713) (lf 68727060930637) (lf 105564391079976) (lf 35737416605713)) (node (lf 532511) (lf 17114710238) (lf 15435874371) (lf 532511))) (node (node (lf 1677910035) (lf 5704933395) (lf 3391829) (lf 1677910035)) (node (lf 3557105701) (lf 105785658223678075989245982) (lf 14228185172) (lf 3557105701)) (node (lf 7084346957107568115856) (lf 110621361574202983892762670) (lf 109962706092076) (lf 7084346957107568115856)) (node (lf 5704851525) (lf 3178765) (lf 15436734566) (lf 5704851525))))) (node (node (node (node (lf 1335431) (lf 14228750533) (lf 3260687) (lf 17047347326)) (node (lf 18143619751945) (lf 51132995624981) (lf 3408215) (lf 18143619751945)) (node (lf 1368103) (lf 140202699612319) (lf 15435874311) (lf 1368103)) (node (lf 483379) (lf 140203773452463) (lf 126455380754476) (lf 483379))) (node (node (lf 1122313) (lf 630851) (lf 3359011) (lf 131956831289446)) (node (lf 51129505521677) (lf 1761433) (lf 3424613) (lf 51129505521677)) (node (lf 10994736881380318609451) (lf 7315431461) (lf 10201194520) (lf 10994736881380318609451)) (node (lf 1581225) (lf 1666398940255895602) (lf 139650057355316) (lf 1581225))) (node (node (lf 1302663) (lf 7315628109) (lf 3424565) (lf 1302663)) (node (lf 35736342732825) (lf 53332555817045) (lf 3187075) (lf 35736342732825)) (node (lf 11068532859376786243596) (lf 13355992209000642732074) (lf 13892812828) (lf 11068532859376786243596)) (node (lf 139100906021037) (lf 208915598884956) (lf 116561118134336) (lf 139100906021037))) (node (node (lf 46731190542357) (lf 62128917192781) (lf 3547567) (lf 46731190542357)) (node (lf 1351843) (lf 139103322218701) (lf 11543085063) (lf 1351843)) (node (lf 62126769446929) (lf 139104396091627) (lf 116559507521576) (lf 62126769446929)) (node (lf 1040431) (lf 3227907) (lf 117661166649416) (lf 1040431)))) (node (node (node (lf 2483101701) (lf 963883583378350214) (lf 3195157) (lf 131955623329876)) (node (lf 1261025489527685128) (lf 1531270608053633044) (lf 3539287) (lf 1261025489527685128)) (node (lf 88859811084653856798556166) (lf 53332690051153) (lf 16912449543) (lf 88859811084653856798556166)) (node (lf 169328347856932) (lf 62129722499121) (lf 102266661453876) (lf 169328347856932))) (node (node (lf 40133852274697) (lf 12175328519692063703106) (lf 3211559) (lf 139654083887216)) (node (lf 88521223397517) (lf 1843401) (lf 3457387) (lf 88521223397517)) (node (lf 102816082649251) (lf 13208400242012120989734) (lf 126454038577176) (lf 102816082649251)) (node (lf 1531963) (lf 974935) (lf 12482895930) (lf 1531963))) (node (node (lf 1140957193) (lf 14832738501) (lf 3359031) (lf 1140957193)) (node (lf 53328528744465) (lf 68725987057749) (lf 3416479) (lf 53328528744465)) (node (lf 909359) (lf 16040943787) (lf 126454307012636) (lf 909359)) (node (lf 139101174472877) (lf 16980476092) (lf 131954281152576) (lf 139101174472877))) (node (node (lf 46732801187861) (lf 101553901350691461298487312) (lf 3195211) (lf 46732801187861)) (node (lf 29139809902627) (lf 139103053652125) (lf 12483354682) (lf 29139809902627)) (node (lf 132504104607919) (lf 139104396091565) (lf 131952670539816) (lf 132504104607919)) (node (lf 4362477601) (lf 3350935) (lf 138551887888456) (lf 4362477601)))) (node (node (node (lf 1105927) (lf 44535120453701) (lf 3490073) (lf 126458199326806)) (node (lf 32437673631771) (lf 1761367) (lf 3318163) (lf 32437673631771)) (node (lf 26940786663433) (lf 1585320401457250336) (lf 85772107743256) (lf 26940786663433)) (node (lf 103366241058964) (lf 132507124760752) (lf 12080242740) (lf 103366241058964))) (node (node (lf 110512261177481) (lf 128657491869900) (lf 3309867) (lf 110512261177481)) (node (lf 253979) (lf 6376104027) (lf 3457393) (lf 253979)) (node (lf 1417261) (lf 843817) (lf 92369446043676) (lf 1417261)) (node (lf 103366643761306) (lf 8389615675) (lf 123157785346106) (lf 103366643761306))) (node (node (lf 5436088337) (lf 663631) (lf 3359035) (lf 5436088337)) (node (lf 106113677910173) (lf 68725718556749) (lf 3539325) (lf 106113677910173)) (node (lf 62125695688745) (lf 8389501035) (lf 94569274638376) (lf 62125695688745)) (node (lf 7084401006900703232156) (lf 139104060407996) (lf 14227767363) (lf 7084401006900703232156))) (node (node (lf 117110136316053) (lf 132506252353681) (lf 3178833) (lf 117110136316053)) (node (lf 3557072931) (lf 69825498701911) (lf 1105999) (lf 3557072931)) (node (lf 132504104607913) (lf 69826572574827) (lf 102266124582956) (lf 132504104607913)) (node (lf 581699) (lf 3547567) (lf 14362001487) (lf 581699)))) (node (node (node (lf 581639) (lf 44535120437257) (lf 3391773) (lf 126458870415456)) (node (lf 102815008792731) (lf 12618104422856248573974) (lf 3440993) (lf 102815008792731)) (node (lf 792726454291169416) (lf 1892515) (lf 102264782405656) (lf 792726454291169416)) (node (lf 1396180759026647062) (lf 974899) (lf 123157382692916) (lf 1396180759026647062))) (node (node (lf 9961593105864873607174) (lf 7315529805) (lf 3522861) (lf 9961593105864873607174)) (node (lf 14966579355) (lf 14832853147) (lf 3424627) (lf 14966579355)) (node (lf 11068262641749675245580) (lf 598057) (lf 105563585773596) (lf 11068262641749675245580)) (node (lf 103916399665325) (lf 8255266875) (lf 139650460008506) (lf 103916399665325))) (node (node (lf 29138736029715) (lf 1712335) (lf 3440961) (lf 29138736029715)) (node (lf 2885984291) (lf 139103053766869) (lf 10201653272) (lf 2885984291)) (node (lf 62126769446957) (lf 68727060930605) (lf 11274838056) (lf 62126769446957)) (node (lf 1040449) (lf 2089198) (lf 16107044931) (lf 1040449))) (node (node (lf 2080579607) (lf 6107619411) (lf 3424597) (lf 2080579607)) (node (lf 29140078338053) (lf 140202833862875) (lf 14362001415) (lf 29140078338053)) (node (lf 434227) (lf 140203907735787) (lf 11543371820) (lf 434227)) (node (lf 5704884293) (lf 3195149) (lf 16107044943) (lf 5704884293))))) (node (node (node (node (lf 1327238) (lf 56630687899719) (lf 3293455) (lf 117661971955796)) (node (lf 10330320810210796666888) (lf 46734814781461) (lf 3424599) (lf 10330320810210796666888)) (node (lf 2751782947) (lf 140202699579551) (lf 15436144742) (lf 2751782947)) (node (lf 417827) (lf 8855513644349823500462) (lf 131952938975276) (lf 417827))) (node (node (lf 22541666164741) (lf 745549) (lf 3424547) (lf 138553901154406)) (node (lf 10478164982626875818004) (lf 1843413) (lf 3457381) (lf 10478164982626875818004)) (node (lf 10994736881380318601250) (lf 195720318058532) (lf 116558433779736) (lf 10994736881380318601250)) (node (lf 1581209) (lf 8523800663) (lf 105565599039546) (lf 1581209))) (node (node (lf 1433735) (lf 6241755149) (lf 3473717) (lf 1433735)) (node (lf 53328528777241) (lf 68725987057755) (lf 3219847) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 16040960235) (lf 116558702215196) (lf 8707709976289488486540)) (node (lf 139100906021021) (lf 1711436586065690716) (lf 117660629778496) (lf 139100906021021))) (node (node (lf 29138736029701) (lf 62128917192777) (lf 3227975) (lf 29138736029701)) (node (lf 1400995) (lf 139103322218653) (lf 12080021511) (lf 1400995)) (node (lf 91882494582086001678942224) (lf 132507057873069) (lf 117659019165736) (lf 91882494582086001678942224)) (node (lf 1040415) (lf 3252619) (lf 123158724870216) (lf 1040415)))) (node (node (node (lf 4630585349) (lf 1035941177416278150) (lf 3375385) (lf 138552693194836)) (node (lf 1261025489527668744) (lf 12544200348022960848916) (lf 3490139) (lf 1261025489527668744)) (node (lf 783718705347707014) (lf 53332690051105) (lf 16912539772) (lf 783718705347707014)) (node (lf 169328347856916) (lf 13577312605488510795824) (lf 105565196386356) (lf 169328347856916))) (node (node (lf 40134926082057) (lf 1794253) (lf 3309863) (lf 139654889193596)) (node (lf 8117414157133615890572) (lf 1843353) (lf 3244399) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 130857387475110) (lf 131951596797976) (lf 129205167055019)) (node (lf 11585104749883086422042) (lf 8523849851) (lf 13893058618) (lf 11585104749883086422042))) (node (node (lf 2214731785) (lf 15906480325) (lf 3408183) (lf 2214731785)) (node (lf 53330676293657) (lf 53332555767837) (lf 3441021) (lf 53330676293657)) (node (lf 16040452267) (lf 1925291) (lf 131951865233436) (lf 16040452267)) (node (lf 139101174472861) (lf 16980345020) (lf 138551351017536) (lf 139101174472861))) (node (node (lf 46732801122309) (lf 132505178579145) (lf 3244363) (lf 46732801122309)) (node (lf 2751766563) (lf 8265136760400524181660) (lf 12886007872) (lf 2751766563)) (node (lf 132503030833321) (lf 132507057627309) (lf 138549740404776) (lf 132503030833321)) (node (lf 175926222913568) (lf 3416479) (lf 139651399532616) (lf 175926222913568)))) (node (node (node (lf 73735) (lf 40136939708425) (lf 3522841) (lf 131955757547606)) (node (lf 32437539397651) (lf 12618104422856248672326) (lf 3342687) (lf 32437539397651)) (node (lf 26940786647049) (lf 1585320401323032608) (lf 92369177608216) (lf 26940786647049)) (node (lf 417815) (lf 132506990543024) (lf 13893009460) (lf 417815))) (node (node (lf 24740152582149) (lf 1679437) (lf 3375405) (lf 24740152582149)) (node (lf 253975) (lf 6107586587) (lf 3482023) (lf 253975)) (node (lf 26941055082509) (lf 6912811049) (lf 94568469331996) (lf 26941055082509)) (node (lf 12550750362) (lf 8523833451) (lf 126456320278586) (lf 12550750362))) (node (node (lf 11879456905) (lf 647239) (lf 3277119) (lf 11879456905)) (node (lf 106113677893777) (lf 68725718556701) (lf 3359103) (lf 106113677893777)) (node (lf 62126769446959) (lf 68726792478765) (lf 98967321215016) (lf 62126769446959)) (node (lf 532539) (lf 2089087) (lf 14362001475) (lf 532539))) (node (node (lf 117110136348821) (lf 5839167571) (lf 3342673) (lf 117110136348821)) (node (lf 29140078370853) (lf 105785658228184424664121374) (lf 1695879) (lf 29140078370853)) (node (lf 132503030800529) (lf 69826572574823) (lf 105564659515436) (lf 132503030800529)) (node (lf 680003) (lf 3178761) (lf 15033172047) (lf 680003)))) (node (node (node (lf 1122439) (lf 5436416009) (lf 3490077) (lf 131956428636256)) (node (lf 120409073885339) (lf 1761493) (lf 3490145) (lf 120409073885339)) (node (lf 1400875) (lf 1925283) (lf 105563317338136) (lf 1400875)) (node (lf 1581237) (lf 1007699) (lf 126455917625396) (lf 1581237))) (node (node (lf 1187975) (lf 6241755205) (lf 3178801) (lf 1187975)) (node (lf 18144022470681) (lf 14967070875) (lf 3539315) (lf 18144022470681)) (node (lf 11068532859376786292772) (lf 7583899689) (lf 10469531676) (lf 11068532859376786292772)) (node (lf 103916399665309) (lf 8255135803) (lf 109964048269376) (lf 103916399665309))) (node (node (lf 46730922074131) (lf 1695943) (lf 3473729) (lf 46730922074131)) (node (lf 2886000675) (lf 139103053766813) (lf 10469212167) (lf 2886000675)) (node (lf 35737416572945) (lf 8389501005) (lf 109962437656616) (lf 35737416572945)) (node (lf 483375) (lf 2089182) (lf 17046683715) (lf 483375))) (node (node (lf 5838675991) (lf 5839151123) (lf 3490133) (lf 5838675991)) (node (lf 3557138469) (lf 140202833862871) (lf 14362402902) (lf 3557138469)) (node (lf 3959857203) (lf 140203907735783) (lf 116559775957036) (lf 3959857203)) (node (lf 46734412128261) (lf 3162383) (lf 16107823216) (lf 46734412128261))))))
set_option maxRecDepth 524288 in
private def p2165092 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2c052808880b309ec03d80588e37153c2a9867d0a991c6635285388e2f01ac0c74715831606aa389c2a30bd91c4629686e9863a12f2328c1d3079d144e132868489ff0cf42f544fb867e161a27bc683098113ce325808e89e30b4c06480a689b317642fb85010c9113360ab83530d0909d613a8396898f0fb424b44c58c72113a0c0c18103060f9a261c3590ad913061d68650897f140c00344bd89ba001a25dc4fb000d12de27f8006896b144c00344ad89c6001a255c4f3000d128627a8006892b0054003425f89e2001a108c25f0421083612f820c841f097c107446d89ee001a105c2570415082612b8208841707d4105420983ea082201ec4950079119e260846688cb131c2364003898e000a206c4c708190ff626383fc87ff13141ff40e188ca038221ec465087910ae261842a880f130c2034429899a10a215cc4a10571122e250848a884f12dc213448f896e12d2235c4b708d50d1626c834488171364205405989b201621d2c4bf074910ae25e83a4885312ec1d2434589560d12213c4ad06890ae624782b881c310ac070442588520382205c42501c1101e21380e080b3102c02c403d880e00f21ffc3ff0079100e201803c82ab05840aa43f780321ba21c3c01707ed0de612d8378821b006c086426b84aa09aa1bdc25b06f50bee12c82fa85ef096417b4031802e00c2105c01d0415082600e820884db095413642f984b20be2087c263070d0086010810e861309841844133829e04ca328c27700fe0a62202c4050079058e16b816288ab01ac32843e380fe16ca001c3e300050bf626c845482e70bf41ef416982e605a4024466989b219a2277c4ef0e1f070c204441b81ca001a1f2c00307ca106a15dc2bb07bd1b8e371818e8dff19540c946bb8d760f1234dc34707b5111634d84448d7f0df41ee44b181f6145a22bc04b0d09108e1a383dc87c30dcc1f04383870600f210ac311042a0a5a1c1c3ff098a108a0f4c38307b9058e03686fe82ab05540b181e908ae00f2202c4b108091a6e35f869a8e1b05c40e581f0857b0af40d9470b86fe0e5223fc06d078f05f40c784450892130c25084cf08fe0c8e1458291073e0c8c1e3444b88ca112c321470984ee0a2a383c507000d0bce1d782f282f306e40d981f1013a05e232fc17d0cbd1c160be865c8d2711fc34983c88e070f141cf82888e0309dc14d46ff831e0bce22286bf078904ce1a6813284fb09f41798296890f133c1e043f989820fe21f8c31307e2121a265c3ab0c51127624e84ca8dfb063c37dc66d051511ce16983c4845b11cc11646f980d61bca37bc1bd03291bd6046864b03dd1bce20a808e810f05f403f8087082b10542508449031d1bc60eb85bc8ddf016c04746ed859a0a2a375c39f05151ba603e807b0c911b9e07d86968dcb0644371c3a305151aee35d828a8dc31a4c20a441786b20f0a209c4c308250fd61fa84168803100401e46df8ce2023a218c4c3086119be03286d088df11bc116447b8cde11ea187c30f01111b7606780888db701b436cc2cf0da51b5e0b081ee8dab07ec08146d383f60a42368c0c70d9f00bc047447180d60a321f4c22d07d211c2366c4a10829192e32584128d97006400d819c8d93033c32783c28d8f01ac0c9448389b2120a22bc4050962115a362c37d06ca0e420b5c16b00911b0e18e800682f305e40b680488d830ebc1e146bf8986133a35ec27705311aee267847d898611f235cc12b03611ade1d083c48d6b047c0d8446d88da08b2359c1bd0365107e1a883ca87e70fcc20f42ff85fe0f7a358c1e30ba11abe09681b0881310240d846ad85d61aae0e383ce8d5307441e7424d849a0812353c2eb0d4b073c1e741b5825206d2351c66d05191a461b68690883b133420e43d586da0f52350c35105860f2a34fc16f06da0e5a126c24f049a0f2a33ec37f07b9110e0c983ef88860fbc33e469d875e0d841e1469b876a0f1234cc39f07891a5e0be81908d2b081411146938942134a210c3f5084110ee25b843a893b0fbc24d831687e30fc424e410384ee0a32071c0e302051a460e683cc8833131c20c4439899a10e2285c50b000d1a3e27480068d1b18e422d4433898e10ca345c4fb0be60122344c4ef000d129626184a489db13b4003468785fe0f6a0bac17507291a1601e822d0802131c236468385e20f7a327c64f03dd1a06230849f8942127a33fc3130996133424d467d88b607ba229c3f508a519ee16780c90625135e26c84d68583027c1604679818a07ba33bc4c3090d19d61fa844a8ce7022c338c4430cdf133420844b9874a0f1425c84d9099119b632984488cd70b5c1e2466989720e921fbc03d00620ffc26283f68ccf02740d9466580ee0652331c1bf03291026095800687db00f41f684088cc30b4c189465f81ee063232ec0ff0319196e0d2855e8cb303ec0c64657854a179232ac63b099d194e1f9847e8ca305fc0c7464f88b6193626684ca89531364254444d89b21132325c4c308b91926001803d07c6131c20043e780060f961f383e4894f12dc253464782fe0632322c17d0319190e0be818e88c70fd4231464185ba0ba411a463f899a11ea31ec003045a0f94260846e85c70b8c1e5463b87e211121f5c00307da0faa31cc4cd088518de01e816707fe131421f463587020f72319c0e3000d18c616f82ed0469) (q (ReplayFast.packedGroup 6 0x19cc38b408785c610b43c6858d03da021a3c6c4ed03421562043c06b010d10b62d8842d054e16d2216c4ed0ab20b8c27585a9034a06842d3858d019e05f414f82a90de616cc2d5806700ba0eb403f808d081e10442268639033a06340ec80db000610b4199810c899b05941adc35b09991e2e0be83468f13081c14e46498212041c32444ed866a13b23c3c11301151e06067853b859a0c4a276c4ed0b6d147602f806900050b8e28e853b05c6147213ec3b304fa1e041e2478586b60f22122c3c507860914163846e8f0707bc0ed81d901a21a123c0c64d09091b7e36f81928efb064c0c6806703011d4e200840300061bee0c0805d031d1b8e1ae83c88daf0b34351c06b0d461354267867508fa1b8a351c06b0d6e0f1438b839f0df519861a986608cff055c26686850cc30ec41e1465184ee01ac37646418cfe0f122bac0c70cc1144e06786d689db0c74276421184ce0c52107c2110546083a262c3ff07f600e2134c16503dd080e13b8296839b09a4289407b8d4606842c6817d039a16e4328851d00f616cc15185ab053e16c403587170892111c32984a704060f2c16186d284070d441b6857503ab03fc0fd832680f71a8c0d0858d02fa07342dc84c50b4e01ec2da86510a3a033c03f841f0c8216c42ba877d03aa0bac1e5836b01fe063422486cd0112016c14982a904051d4603186d08d4715640e685b9098a169c0ee85bd07ba0dfc19a85b68ca30b8c29dc2b10b550b8e0d482e2839b01ec2da86a30b56099c26285a7039a05742ba833b0ab206a40d0851d0b1a033c0be87510b621c5c224849f062e0b0c16786510a751d4626285a7039a05742ba833b0ab206a428e81a10b1a190414f85b28c8305f426285a700f616d4067807f083e16c432081d30a761d06031872f882a0222351c33b0ab201ec2da81a90546068428e85b3055216342d8841f82fa1cba1a3c1a10b19073619d8559039a06a428e41cd80f616d40e685ab04ce13142d380cf03de118424f83170586107c03d85b5098a169c0e685ab04ce033c351838f06e61d041a346a3898a1a8c2d34741898a07742d3434787ba16f20e6c33b0ab213142d3807b0b6a06a4151851d0b66033c0d0858d039a0aa42d8827700d60eb403f87410ef61d442de41cd898a169c03d85b5067615640d4851d019e073429d806303de116c31c8642839b0cec2ac81a90a3a073415485b0839b13142d3807b0b6a033c0358781079a0d1c0e687528f0301ac0e98753888603fc2ba4659819201b40f7868d031d16be0be8658839b16bc1e7837103991cce12983ce8cdb19b436944c5834a156426285b305461cca262c1a50ab2069c28e819f0b1a01fc26285b1055216ac01787810ea6018c352853a8f03022c20886390dcd131603d84c48e5f01ac39744c580d613142da475385560bac28e80630a751a8613b828b0d420a5a397c30f0e2d1a8631f84848d3701ac262c30f0dcd073616f82348207122c224407b8206067c2c681a50ab213140e6857501ee073c29d82a70b62069c28e8753088e10ec22486530d9a1104226817d00d60a842d987090d4201ea262c103054e16c40d3851d034a15640cf858d0ea61124329806b079e0b0c38484c48207040c18cc2a70b610b8e19e855882070ab42d582af0a3a0a842d982e30b4e040c18c81dd0b790c662d783cf05ca0b6c18c869b04690b8e39782e30b611cbe2d383cd0e5e0ab42d5477f818a0a2c23d80888e5f0a842d98103055e1472081c1fb04ee1cbc29d8065018a040c24083f507f91cbe0e881d30b1a15d407f872f0d8d19061e683cf06d219023bec3cd06ca19041e7477b85321c9404446418b5e19023bcc0c701111a8e35181ee8ee705f43b94777819e1be2351c48f08bd13ce033844303de00342794177801a003c351416b82ee05aa351c6a303210ff603f80888077029c05580b500760ff42004775830e062400143f187e21302327c64f07911dce03586ed0ee3120433a87168edf0e9c17a83d88edb0d6407d83c30caa06323b5c27905921dac1e2467982c219e205fc3ad0cd1025604a80bf014d1dae267847d05111d862fb87608ed305643aa476786aa0f0a3b2c5110bbe1a123b1c5090bba1a123b0c5010bb21a123afc15f0ebb032c0f740c3818601f4046475b83ee07cc14447598e5a1d0c34247578afa13942bc8684877f05742aa43bd8196100a11fc39f077a0efc11f822c8eab033c0f745f38be608d23a9c0fb0d8d1d4617883da8e9f079c0f284008e9b0604237474b8056032c04747498032005c046474781d206520e4c1c903a214f23a2c25504b20c52165c2410521099613282cb062108fe145823f05191d0e0fb81f3051902e606080b901110e0e13c82b50515034e1c180d28e830ea403f82f50e4d1cfe198856a8e7b07ec146473b839e14d239cc279058a0a2a39ac61d0e6a185239bc5c304691cd613b87228e670cf42d54731867a179a397c4490ca611c2396c019002e022a395c0f7088519be3378065059e104431f86d28b2f165c11a4729819e03142a5472784ee1b7414c87258906103a391c065059e0a2a390c2a30e3f0cf4291430f80fe09dc220844909061b3432984c1061e0a2a38ec33d0bd9131615085b287ab07341ea4115898a0642052c02b019a023a03dc3ad00fe01ec0ce808b022a051203dc27700fe) (ReplayFast.packedGroup 6 0x118c1fa875503b605240cd87870ea5055e3cb8395034a17143cf83ad0c0e0a8430480cf0546178c27c85f10e660ea438d81570cfa183238dc797073a063c0c6806301fe151c2bf81d308ce0f341e783690dcb0b7c11a43958f2e02040c5839b073a06ac372879b0aca0a8403586fd0ad20b0c166856f072a0f3a372c39b073a1e9403587170892194c38d86ed07561b9238dc2b50e360a84398471b867a1e62372c7a500d60e7438b84490ca60e6c37e82c30102062c0d583a906161c8c3d382a30dca0f3c0e78541067e1c6a3d3c7630d4a1d923d2c797075a181c15187a3867a178a15ac2a3055a0ad23d0c15d0ea91e7e1d5860a8f3b0eac3ca479b875a159a3cbc7330f2e0a7c15483390f330eb42f2478f8f1e0cf419a85e88f2f0a7c3c883ab0cfa1e561d686148f230eb430b478f8abe0ccc2b542b5875a184a133c0ff01f615520abc267089218ec24f845d03b603440f7815707da125c1088317056a0bea3c6c4ed095916ae15485aa8e670ea41cd839d075a186c15185ef053e1ccc308478b819e112431d86cd08ba133c3aa819b02ee1e1e016808c8c6313b425a417582ea18c203dc17500f505ae0ba816a846b05d411a417982ea05e20b4c17502d101260ba80488eff0eb42c047798756172a3b8c3ad0b8d1dae3148767863a12d23b2c3ad0a911d8e1d686188dbb01ac36e473f8672178a39dc15d07de1c5a399c77104d10bce179818c8e070cf42df46e581f60e6c1ce806b067a06442f685e70892194c37646d9867a17a235bc33d0bc9198e18e84be8c0b185414f860a8bff0c4c11d831484530e74112822900060494070426983f611c2131c0f50ea50346068826882eb05d413145fb81b606720bac33102e9170e07b819280ef01dc331456381aa0912236c1bb079905d60ba833504c717ec18e846c82eb05d42b1426182b61a1212ec46502a6056c20041758bfe097413181750b86077413042c185be0b02130c26304c20f6c3024687859a193a33fc0b7011119c630685a10a5e1b5c30f464985e213022dac0fb0b3d0f0603582cd07821354267867508fa1b922d6c67101110e9e1d3859a8b570cf42f744ff89fe16a619a833b0c4913fe39f856c89db070c35c44d7867613fa221c063018a110a233c73307990f661cc83c2872b15a42b782cf0e750dde31c864d0d6e063a125c39504960e4a1a5c63b099e1a72197c2cd052105360a683d8825f04bc0d843118c7e1b9214bc09f0365096e1a581b081db0d7c16883c881ab03e407683e680430cbc18e80d5004108e6167806d04ee1bf210ac2dd0795082e03284ec80b3017c02c4055859a0ebc1e284c909ae1dbc2418277074e0bd414b84cf08fa0a24269849f042a053435e80b704b60064189831100aa100c233820b04720ffc23a837704d50d160b2867e84ab09541a241cd84aa073200dc01b0c9115163018764841f17f43b1418987661daa02cc18900b1008e011820e822b05f40358115033913b616b877e89d701fc3bc449d8caa0f22216c35d085911ce1f6849705ed0e363028234868b0e341a2420d80460832227c1cf05da0f4221fc0650db110b632683c88467059c1224231846208ca038c26700e1103631f864d0e0501c606382d300e108ce11982ee8517019416b869305150f8e16b86ba849f07040d942058446093c10243d38b8e05742c0438b8b8a05742bf43858b9605742c242878782133c2528327050e12e21a2c1cd07160d121adc06d00c6149a1a3c2d30c810c661d7847285c7151411a427f8f0e067210bc6eb0781059e1d8876681ab0e141ee40bf81ea0f9a043c2ed06d60f4a041c37f0d0d01ee06b80d50091014e029804f062901c624e83c880531e4410b84ed0ab21e2c2d685a909d601ec2dd84ed0052021c02880830ab201c40bb84d50cea063c1a34083889e19340bb4071810e002c17180cf00520144276855909d616a42d68319099213542698675093e076c0ec83ed08020ffc1c3843f00e20c5c1338167034216340c680f10ea501c620682e3010e020c005807b0b7613ac2d485ad059a0b4c16382d10b6208b41d8829f0b660eb40ce80bf04fe01c400180db03190c66043807b0b76014427684eb0b5216b40bbc1d903b60fb41ff843f02ee0b1c168867f045a059c11ec3b106ae0f0a0bbc3ff087e0f141e483b107660d6c342836302cd00a604384ed05c601ec2dd85ad047a116c230863f0c9a127c0bb85b5019e00a42d882cd0d320f1418b8069073e014c14481d903b608741c3402985c608f422d863908b2113404384ed0ab213ac2d485ad053e0aa42d985ab075a01fc0ed802d005206842c6817d031a06740ec80db0ea508f61718755042f16d40bbc319010e13b417185ad054216cc1d6807f04ee1e342c6817d00d61c5c0bb81d903b6110422484830d9a194c380808908e2032c061c217070d021e216808705c60a9c2d886730f1a1632043c78f0b4e021c17185b5019e07bc22e841307c616b42d4807b0b760b8c043878f0b4e16d414a80c3053e16c2061c0cf03de118424f845d0826116c32682cd0a76030c18b864f078a08f41d783b107660fa43c9c49305f50f8e1f1808c810f021c216c5b3085a0a842da442d885a0b8c3c6858d00f61b5c2dd46998c9a18fc16686990dd9021e04387918b4e1e3e27681a50ab119ce03f817d00d6))) (q (ReplayFast.packedGroup 6 0x22202fc2b703421bec0d68199032e017c077c41101c318fc3a181670d0a0b54191405f80fe0adc01e8435011e1ebc367811700be0fdc0b381250d0a0b541e286eb0ca61092041c74b0c961d7a00dc1db0035017e2eb82a30ba5006e0af81dd03421bec034805f035a04ac26484d5099e118c1fa847d03de1d2401e8401086a020c11282d500361dd428e80e107ea1d240cd87d70451020e1fa80830eb60fd43a484010a3a01a43ba805f003600f421a811901c306b407780e1024a0ec41aa828681071d242028493080206b40aa848300d2017c16682c9050a0bdc260808306be19a408cc19b02310d7e0c3877509b2083e3ef85de81070ec42a286850ec2083c19a85d70106176a095c12b04bf0b541af83c882570adc0af81a10df61f543f083c5076206c43ab812b092a097c34247e1856e077416687e3075a1f843f2c5110a020bfc27e47e3859a07743f187490a22140420782ff09061a323f1c2cd056e0774202849305ee1f8c3f281ef08b2120c26087e08fcb0adc202849305ee1f84260848d07ea04623f1c07f0fc3059c34285450ec21f7e17f85d682bf016c0d086fb0ebe1174218815f00561f5408d86f487d3193415b863f078a0f24206875b076209041f4411b83321d1c08d47dd8b161f6e2c182ff0b011e1616a8784856f0ecc15b47d98b221a123ebc117011906060c083e68dff16cc0df8548863f08d418f800686330c6403186fe8fab06fc0de85368fa70a7c2b246df80c61b7a16ec3cf06ca0b723d6c15d0f591f461e4835786c60d5c116432783f20c9a204c1bd081100763a4872500390ce619c85928f9f0ccc2f147cd8666182a3e5c593067a155a3e4c1a10b311f1e19d85648f8b0cfc30644bb8976151a1dfc33b0aad0d3e0628679077e07ba190c34f01ce0c820ffc1ff0521080610084298eea10a215cc27905710b1e0e381c50a6d098600b8260845310cc114427d858e09f2130c04d04c11e5e3568796822b055c08a477183821dc20c1c183031d0e0e0628065011102e605c83830eb11f0e3da81ee8ddf1bbc0ca47c186da132a36ac6d50c850b9e17385488f7f06a40d0851a8f6b03043da471782fa1c5a3dec1c1079a0f3c233836505b608d23ddc53905cf0b9c35547b98ece1532370c0c500ca1b8433543bd81820ef23cac7950a9d1d360f7845b09e61d323dbc6fb00511b8637080888e9b1934330874c85cb0b941e5455985aa119215bc2c9078909ee2ac81bf0a69054e15b827b013504160a981048f6b032c20047b389da097a3d8c4ef0c311ebe03487ae8f0f1e4429c4737883a1042141c283064d1bee3c3853484c30024262411982320232086c1dd0b8a04343bf85c90a3e1b5c2e7410d8efe07742e485c50a3e098416182cf0a7a1aac086426180d6107c32185c708920a8c329826086a70bb416f873684c31b4c2df411d88321002082c23d04c103e6029808c81ab058407c87550d92116c1a986390c9a091437d80d4804b0414012811c8f5f009c047474d8c720ddc0c782c90e991e5e0e38796813309e413d80988f5b03fc22146e5879e119c15e82ee8a430f3c37283cc862318e4188447183ee07cc2ea84710a411eae22d86390cb909760ed825c864b0c941e4425d84ba1e0a3d4c7a90b15127632e8361093918c6318858a8f531ae425a477f8efe06a415883948dab112432986d486970d2c32e47a7838a0f3a3bfc1a90efd1cc625583390a1504360f185a681b7036c086406182fa018439846818d0219ea0c0c18101e206323d2c36504691e7e32a86428f3b156c344831d0f330cd42e54797879e119c1e682df06ca17ca3cac4ed0a151e46276868e810f021c1e783cd05be0d942cb473184f61bf216ec2dd0e611e2e19e85408f0f1e342aa477f856207742df833d0ab507ee0fd857a86e3132c0e2837106d20f3c16e82348ee307142b947678b0a1d9627687068e570cdc2df416385ae058a372c3650dc91c8619b857a87770eec0bf86688e2b0bb41c646bb8a9a081c2a0401d8032007414e403381921aea00fc01f00651aee0ac81ee8d6f0b3c03687088d1b006400e870109f912ee27684ba89af1adc2b343a78d1a191a1a3c3af068d0e8e0ac872a82c701b41d7816307461aea152c157074e16920abc2a5034e055c0d285170e42055c26b46e983ae00a2152c157054a1ba40d483ab0a591ba615281a902ae1ba226bc3ad0a51132e0e283cc854b132c26b82a50e29135e38a879d0f360ac433e84d68e671b941e743e187c20e3a019c0330091132e39983a909951d8e18e86888e670ea43b346638cc61872398c2e904691c7616b86fc8ac719842b1471b86fa08d2010c37f00410e461bf83908dbb0e0402444ef85461c742b74395872a17ba1cec09d06110e6e1d68606872b0cf42b842b5866618720e9c4ef0aed055e0ab839b00d60e7438b84490ca6074c37682b50729074e0e982b5073a055c38b84490ca60e6c1cac395054209a42f34395873609a43cc41d3872a1ccc0d2839d02ae1c5c31d845d07361124329872300d61bf416181d30dba09a42df46dd873a055c38b84490d9a066c36e41d385460eac3b187650f2a0f3c0e9877f0ee21e8433e879082af0e540d281110f2e0e641ce85c50be213e42ea83ad0c0e0a8415186090bc6033c0ab860f0f16063c0c6806700ba03d41f3823309aa) (q (ReplayFast.packedGroup 6 0x80c2fa403b87be0f7418086dc80731a141a2875c8007000c374401b819e0b3434186408007000c12c801b0bee033c01c854300ca03ba01cc01b0bee06fc0d880cf09ea0964077805b0c66065200dc1dd0c06096412b82ff0bea09dc00d854300ca0b5c1f183990d41006e0df8037037e1ae42504013846e08d2008c5d709fa1a12001c1dd0006031400887d50f52000c06280110faa033c00d86b9097e077400180c5019e00443ea8013003606cc01d81d9022e032c060817307be0f7417880bd0982123422980a10faa1ae41d6803900be0d643ca405f855a0dfc3dc8337095500e615b83c307920e841d882d50d961ecc342401b8faa00da009c7d50f521f543ed86b9096e1ae417f84be8023004c09a800303da033c06580c1018a06b40ee81d9003600ec00884df0a2206fc01bc3dd0362039c0994011847a0adc1d6807f080a00f41ff83ed092610d41fd847505ee1304246848509120fd4229843d0c7e11ac008835d06c60d5c13687610eb207d40f982ad010a08842e94011847a0f0c1e483a105aa06740088107024d006e3f2840508060fb4200849305f21f940958155036606c4049811f006e006c0c380eb020e04fc20584368023050409f8011007100ee1d6807f052a076406780cb01820774264848309821a34380840503ea124c17b82270456017a009c00303da076401d83ad00fe0a5406280f3036606c4049811f06c2004a02fc3ad04ee0a540ec80cf0196132426a84cf09060fd423e84c10d1a020c05c87b507660b2403487750971004e0af80cb0182004c15b823d07920b540cb86848027132426a844d090610f43468141027e0ef43da801100261dd42fd403b83ba031406780cb01821f941de87b50fca0fb4202849305f21f9409a80f302be083c0d981b10186024c08f80d9003600de1ab82b700be134a00dc013056e08f42ac83c88027132426a8059087a0f9c0a08011027d000e001801300fe0462009c00305ae019400d81ad006e1a64077811908b602ec00c81ef02b6004c082403780060b5c032803b0036056c00182d7035a07743f28013020a02dc08c401382920b5c03284d50842029c05580b50276100420c81530515000e00d800303de116422d84830c9a0adc11e809d00260d7434383d9006e020e0ee81db098201fc17b8701092207d4232403783ba07bc22d84390256117420981d903b606c408f8141027e098407486ee8027006c0018125006e004c00181ef08b6193415b8082813b0b541b1864e810707bc22e84130e92116424181dd03b2076c260807f05ee1bd4249802b080900de00181ef08b6193415b8461093e077401b81dd0036000c0f7845b0c9a04ac0aa87e5002608f415b81d903b602743278363010502760ee801b000607bc22d864d0fca004c11e82b705aa076c0ec81dd02560554041c685005607bc22e843101061bd402d811a8027006c00181ef08b6193411e84590906004c04e812586c21a1a04ec64d056e07740ed84c100fe0eb417b87010922124c0fa846505aa0fa201bc2cd0a760fa405d87928027000c0f7845b0c9a0adc230849f03ba076c00982cd0a760fa43c9401383b607640ee80f30036000c0f7845b0c9a08f415b863f0872117c22e8459026a1f941078155036606c4049811f00b2030c06c809d0c9e0f140ff8363073e18f40348037051e004c09e409d81e606c409a820f018604b400281b30826050c0258049013a152c1508548818703cc09281b08007006c0ac814902b605740ee81db0416041426484d5099e120c1fa847d000609dc03f83ad0e120a6c144808d00d2030a001c1890005041615b810506c60f220c4c4d5099e134c1fa847d093e1d243ad853b062e0fb4200849708ee0bec1138739076609e40c4826b00d208743ba808d033612e20ffc7e5000605541f682b70fa103ce0d681a104f5000e26987e5025605541f681b3092e024c17c805f06ae083c09581b102aa1f94267847d09aa03cc0ff8002841f06842b841ff80d207fa001c4c9025606cc049805903621f942008155026a000c06c812582660f72079c11f087a0fd4079805b00d21314092420b83b6006c0a4815b02ba077416682c905aa041426484d5099e134424183f5087a050c260874908e5050e16687e50256050c0d9809300b1050e1f684b308020b5416482cd025605540d8822d06ae047c1d8820b01e7047c044808f04c2050c00680f307ed082e034828506be10ac21383ab06f104160ac815f020a065e0d084e082bf06842ae4155841e1762095c1ad037e1bfc2a982ff0a9504963a381428037006c092845b025605240f7412585ae01940ee863f0d321c24092412b8012006a092c2d7083a029c04986b30fb9002616b8065001200ee0f7845b0c7e1934375866a8013046400c82d700ca049426a84cf07ea108423e808f01560a440288009048600ea092c11900320b5c032866b07921bac24083f50842023c05580510012092401d41198dc20e7c105411783421bea00dc1d903b6006a077c699093614ea070c2b702ce097c342405f87660b2415c401b8036077402f87490a22103c20884830d320f7c32487e480bf006c0d086fb01061f5402f84d5099e118c1fa847d03de022404787af0e8606640cb811707ee1ad4203405f8036068437d8083056e017c0f780e108b5017e15b805f01de) (ReplayFast.packedGroup 6 0xec378408f80120774378804d0002077400180090c5e093c049807f0169017e06185a4809b00240ee8553009a000413b80030c5e017c2d2806b011e071c0ee80090de1023e1e7846705860b7c37e838d02fe096c2de405f83a21aa423382df06920e32026c00104ee077400180090c5e0f341e581d1038e0b0c2d285bd00d6003e0bf86fc800307740048281000618bc0eb85bd0c360a8400785a502fa01ac31180cf03b6076438b877708821124223863b0d9a0fcc329849f094e11740268351000218b4151836d0bde07542c54001819e077430185110f421d540688000809b16f43018511079a0f2c0e382c30aa61bf405380ab02a6013408e400f849e070405d809f08ce003c1e6403b83820f3c23383cd05b6003e12d838c8013002401b86e9001e00ec06280cf011e1ca430980b1038e017a047c2ff05cd017e23383cd084608d201dc0090e2e18ec22e81ef02fa055c220844d0d96112424f865303b6076400783df05e201ac140808108e21bcc028803b0e7219ec3a283130bfe1a141618341079e0f2c35582c70a920574181854f06d60b8a01dc05f00121c5c31d845d03de01ac0be86f300a2076c0ec800f07ba0dcc1ef861300760c0c30e867d03d2187c11a873b08ce07143ed405f80121c5c31d845d03de003c1ee81eb05fe017c30b83d3038a1ae425b405f86fa023a007c009006e003a00dc469003500de38b8441090613da007c0090e2e18ec22e8449093e194c366844102fa076c0ec81d703ba000c300850d00d6003c06787390eee07bc02883ff07da11d424b82fb062a17fc01b862b0e7600060b08000806f0e24050403186d60bb41e54009801200dc02f81d70b1a03842ce807f075a0f7c178872700ca14e40e386ab05be00c2070c07f07be0bc4260848d07ea0e0c3dd40bb83821b9205cc34d029e043a05ac0cf00ca0e0c39b80b480bf0f7c1ee86e9049e07040d882bf08ce017a01bc0030b46002400181d70b7601fc28783df05e2130424683f5070615440df870f006d00260eb8008811f05cc11a836b05c9003e30c82ff0c410026004800f0b36023c2c640b186060b02047c0030b460bfc2ce83df05e20c0c01881c70ee214e434087a08063119c1e684230b2d003e0588028800300f421a84050926100c1fc808f0e72003c17d81230422000401840b1800602c430c80b7838206c41ee8467079e0d3415e82348163002405880b6801f10142498739011e1d0c17d831504220e1c007828d073e095205bc003034215bc19f87128163070405840b5859e029a058c1b107be0f74233830300bf0d3411a40098006002414080b10c56168430b85b9038206c41ee846707be0f3c1a6830300bd02c60018009016200a415183df07ba0c0c183838106fa02d42d184e90b3a164c2cb804908ce0dac13881c7017214e43378556816b0f741be837f07be0c0c0d080b50382119c11a40b5854617b431383370add02c630c859b0b6607041e78467079a0af43d240a1843e09aa02fc17505dd002617f86190b36185c3de85b28007028400181dd001216940ab806b04ee017c36b86030a2207640be871700fe1bf422084490592120c36684c101120bdc06584c6814300240ee861b03ba002400185a50dae0a84311409d866a15a2042c2950d1a1c94396405f81760272009c0b10cfd004619b85568013075c001801103b6076400483b307620a0404080130ce2021436b87170bee1764280863b08ba133c02f408587660ec42ca84e70b22167406782cd039a0c5c251849b08c6193402fc7850071004e1ef83dd06fa0e0400986d70e2e140c220848309ee184c1818307046a012411b804b0ec1004e17884e90b2a139c2c8859d019e0b343c083f10936166c326840d060e0f24024824108ad002600881db03b2004c00486d70e2e17dc2ec85010c76117426786610f0a0adc1a2875d0ec1002600980030022076401485950b3a033c16683c509aa118c3d0857300121e1a01dc5010bee0fb4234871708921b3422084a902fa01ac0ab86f30112066400dc32d04360822009c003002207640ed801301020a0433886d70e2e17dc28185d90a02110431d8483099e0f7c1ee84f70702184c183804900960382009c01b0b390046009801107660ec41cc83a1000607640ed80850e2e1104224863b089a120c3668653099e1b2c3c2803a80730ecc1d8803880770e6401d825905fe017a01dc081050211c403583b3076200ec3ac40858b2a139c2c882ff0b360f7c03f82f10d7a02142468785068a118c23287c280230044009409d816202dc3bd403b8d460b5403580cb02ca1d32008c00303b2076c18582ff07be0bc404286610f0a0adc1e180110982123423186750e2e1654273859108ca13343e1401183ba1f940aa859b0bea0044266871701960fba009c03b07420e641d883b301420f740b9837d00260f7c17882ff000607640ed80b5013a0044260848d0cea114c38b86cb0b2a1f62008c5f50021030e0358717017b01fc2d640b982d60e5a01dc0a1000607ac040803b0355028600185a105fe01ac1ef86170c860bc42208483098100ee17f800307be0bc405083c306a200ec05ac00509d212dc03584c10206190a01dc3df060200ec0b5827481430bfc1ef82f101090276025803a810b135433a84c90906130438b859a810711ec384405f84ae)))) (q (q (ReplayFast.packedGroup 6 0xb422e84cf02ee07ba05fc35902fa030422d86390c9a0634330841701be0f2200cc17d003203a430c40538096002c27682a90e62012c154800b09da04d425583330cfa1d9a00cc0cf00fa190c00c807f0c76185c2fa85d700a502f614f804a80731ba4025800b0342168c14f87910a720a9c2ce82d30b3603141d682a90b26038c2d083df0cfa0bc42cf8313040e00e424c404b8002012c2b2800b0dd2000404080dd06b612ea025c00b0002159430780dd0096075c01480bd0002031425d40bd800202f2025c0010aca0374321863b099e11742ea84f90be203843aa8177017e012c30683df07ba0c1c1c0868a81c30a8430440dd80021f2203ec5ad0c85014e22e80e68037075c20480288017002c00d8535018a014c2b7807d0ace1ba405b80dd0aad023e33e878e80fb00043e940538016006c29a855500021594029835d069e116c32683c905a60382029c0010aca15b4154855f053e159c3cd867d0ad6081c01c8499054e15a43418574807301fc24186830539006e00d803900fa068402980c5011e160406e8572811f031404782a9016a1e8407e84610b26127c3418210816b031415380dd0b39023e3d6859a80fb014c06280010c0e068406e859880a70a7c00082a30e7d00e600d800b0002151c2a1853700720574067829f0a9201fc0d085390f421bd4279846103b2076c1ef849f05e2084402983868037002c00080ef0342006c2b9857f01860a7c07e85808037068407880f3016a0404154801b01fa164c33e808e803703142cd85e502ae05f403187050882112437984a90d9a00b4044807d0bea13f40ec819907ba19f41f6837300361852080c5a10c2e03f603180f582fa105427540b5800202d2079c0c50002166406e860681e30a7c00082a30c1a178c33e87cc81df00042a385370a9e0aa40d08539053e055c2a4807f0e0a110424183df01d719f417886bb053903a603f872e81cf133c05f40e386b201c205ac0b500c6190c22486cd018a00041fe80cb054e0a8430340dd80fe05f43a040cb8c120a7c30940398a8e0a9c2a5402586ba05743d086c908b60e841d986390c9a063c03380248017002c01c80010016075c01481c70d56119c1e682df084617ca01cc6ad0dd1009611e83c307920e84168846f031e01740c0400b8016162401c80cb0ae615f42bc84e50aaa033c06e8581004a161c1ac80c108b618e432686430c8a059c20b83c900ce017406fc0f507660b4431e40c183b60764060402580fe055c000857f004a007424640dd80020a7c2bf40c181a202fc26a86750c8619140338262817f1d540688176804b0aa41ef83dd0af60bc41bf829d040e1612005c0390196002c2d181570002183c07f8645088218ec241845d0f4218ac14f861900fe0aa41ef83dd0bda0bc41bf829d040e189a00ec17d02ae118c33a83f508a607bc322808d033a054407480248017037400e829f0016039a00ec5610aba13840608556801701fc1d6800b017e037c071845908b6117c1ae815d0906193424783c3073e0a64178830d07c1002e03f83ad03b6076406782a907be0f74178837f003a002c11e80f101de1d5437a845908b611842418639093e0a743a2805303ea03aa077c17d03b2076c1d6807f0016033c0a8815b01de18e432280e902720f0c1cf8299091a0fd4229808d004a0672077c4850822126c14e8089011a1d1418a806701dd03c61d685950b22164c2cf820704fa0a74246848308c612642ff825c8017033c26484d509a6120c23183f5093e0a743aa8089011a1d1418a815b001603be10c838681cf17d42eb859b09fa0302071c0bf01be10b422d40df8b4217742fe8509018102fe3d087550b4217742fe8509017d037600085f109f217540608598819700040eb8029034206fc2b281b101c61992060c0bf019e1d5422d86390c9a1914321823d01e203f402e83e707d609141d983570c7a0b4432740bf83b607640ad81770caa03aa01cc001017e039c37480010072183c15386208073000406181a1035a037c2ce85010bee17640008609019603040ec81ed080210cc07584470c7610ec22e84cf0072187c1ee82a906fe0ad42f34039847a0d741e483c30072091c0a0814501ba049a075c64501e203aa06fc0cb018200040ec81ed05fe0a9c2f884f90b32181c1cd840102fa01fc219836101fe197422084470c76113421d84cf033a04fc11e80df024d03ae32280fd0ea502fe00080bf01ce06841eb80eb054e18842ce85d90bee14042c1835d02ae05f40ae864f03de116422d845f089a18e4326848f0c8a190c33083c301e203f402e83b3053e0f9c31e8613095e08ec03f838f03b20674195837a81d700040f5857f0b320e2c0be87ab03dd02fe00080bf01cf1594070c2a70ad102fe00081a1017e030e2bf82a70b0502fe00080b502ae05f405f86090bb217dc280861f0552179c14f861300fe07640ed83df0cfa0bc430e82070e5e0a7402e8067091a118c33a81ef0302056c20140bf854e00041ee860d06fe182c15687ce817b181c05dc0bd0c8502d62cc82a70b3902c608080be8157199c02440a1849608d2041c065059e020c275408f8666167a02fc24d04450136336871680630f2c0188365046a0c0c1ef403b846a002618283de80071e1415b834480030134062800103ba002402f81dd00060024317808f0c46) (q (ReplayFast.packedGroup 6 0x25c31382cd00c211fc2a683c700de000c31d86450096116c32683250819012e03b86250036167c2fc85db0a0a03440ed81d90806075c0c080ca8007117426781db0006012a04bc5cb01921e9c04b40c98036167c0be85cb00ee18941c286590a9a1aac04b40c180ee0cfc3124091803616d406040798c160a4c019c0330122006c03c4033806616dc0eb85cb00e701cc055c1a50ad501ce03b85a880cb032402dc01b01ea167a02ac0770c4a144c06d40338036167c055858500e6189c03b862506ba00cc296805b0bf2176c2828643004a015431d85cb0a9a133c0dc86c100ca18a2039c0ab0066016c2c2852d0036167c05f85cb019e0e8c06d40338156161402d80770c4a006c2cf80730a9a015431381a90ad603dc0c9863b08ba02fc01985ca817f06ec1e740558f3e0152055c7650a9a1e9c31382d300b601dc312801b0b3e0d643cf83c88143006c2cf85cb01b60ddc22d867880ef006c2cf80bf0ad603ec05085b702fe02ac2a6818d08921b3403b85e905620a8c29680370c2901de00d859f017e15ac07d80a10b6e05fc055854d031a112436680770b961d44064c1a70a5902ae03b85cb0156189c062c1cf01921482055c0ab0c16006c2cf80a10b6e05fc05f856b01f60b34222818c815702ac15485e8815702fc07140a180ee172c06281b9015605b405040c986d6113a055c0770b96141c06280c9037202aa064c50701ae05e2062c0c5017e1e3a062c2a90a9a006c2cf80bf0ad603ec185860b00da064c224865301bd028614b81b1025e053c05040bf80ee02de0d285ca815b01ec0298129015a051a05ac17f035d02a601786de80ef01dc30580010a5a024e0d482b10f1d01de0ee862900ee15ac15486d880ef044405f407582fa0312025c6610f0a0adc3c1401b833e172c00d860b0002068c296401b833e172c0ee862901c202dc313801b009601dc2a682d300e901de0708507083601da025c04b00eb0a9c30e404b80ea0d840cf85cb01c20c841e484d5099e118c21084a5036206dc0df80930a9a13c406480a90096016c09b8327052501d62c280e1037a0c840d8401b8a0e006c06e861c8037189c16180e1033e172c0ee8629053e1854283800701ca01dc2a680c901ce016c03a852d016a13ac209845d0ed2006c2c240e7833e172c0ee862901c21bdc0d18585016a0d840ac864e81c70cf42b540e1833e172c04bc1d70b6d01660ef840307ce025c02c40df85620a8c39a852c81bb0b8416c831e81b70774005862881971d9c2db40c5859a1272060c6290ad602fe0d480b5801614b2058c7650b6d00f6058877c8063031c36f401380ba060a006c07f00d605f40ab847909021134241867507ea0674380819101160224009814b04fe00340278387007a081c21780308107055c1dd405585a61b8a026c0010016184401cc29f0c3500c608980da805b00c42c7802d0ab6068c28f80390e0500c60c5802d03561dfc01680df0ab500b60d081a90b1e147c01685bf05460ab415485c70b92107c2e2402d8342163c01680310b8e06a42e6804d00aa020c15380be8107173c28f85c700fe17342e48083016a074a02ac5a700aa1ac205ac17d00aa0d2c2e840838a7a031c03e404d8342163c01685cf0352173402685d100ab0ccc060404d8a3e018c29e817d03c6169c1a581d2805b06a428f80310b8e01fc2e681a10b1e00b42e8804d0b8a0a9c2e4808300c60152041c07d018e01560f1853d0f2e169a026c5c70a3e01ac36a40318352173428f81a10b1e0a7c15085c50b9202d4035804d0e2e112432986d3087e0b0c018853c809b06a415085c9053e17142e782cd0342163c28f806b009900de03184ea805b171c2e6815702fa00dc2e28055088216bc32e855b005a15da02ac07f09060f7c33e82f10f12172a01cc5cd01060a8c15482ad0b96171c2e285c901ba12341fa8039083e163c06285cf00aa032a062c31b0189037e04185cb0cfa173206ec4c105ea032e33e85d08107020c39540c58a7a07241a983ce81070374065858f02160ca43bc81a30a3e173415482ad054617142e485c700fe020c29e80df0b9e01542e880e108a2122c26082f1018a0f6a070c19d030a169c1ef81bf052e0e740d940df86a61aa206ec0cb0b1e173406e8365079a0f2c0e8872b05520ab411840dd8b9e0374151872a81bb17342e383370b7e0aa415685c50b92015435f85d081971c0c15482b1055a0a8c2e2851f0b8e107c2e440c586fe1e62060c67d0b9502f63b180bc817f1b542e240bd8666172a05cc63b073e121a05ac10d0ba101a616683a9075e0bd413b83f10982079c0f280cd090a100431f86ed00d210a2038c6550cb9019e063834680cb06c405c83dc80a7070c0da807a809703240f7403980ca13aa00ec131036100660ee8611000214ca005c019001600741b886e8805b0db40b783cb042a0e4c174871a803b1ba400081c50996119c1e78369057617ca00cc6e90032012c005878d0a6a00742b482a9003215bc2af808f0ada130c038401980321ba200ec2a70095006605e80390096014c1538729003a02d400c806300ce01742a8853f09be150c05f854e803b014c02582a7055202f401c872902ae00b4031854900fe00741ef848d01d502d6153818b0002152c05a80ca805b1ca40be864301761bcc31d861909fa17d42eb86130bca) (ReplayFast.packedGroup 6 0x168c04385930552166403b80d7076e0ee4151859b04ee0bd406a851b0b22139c03f84c1091a121424183f50c7e126414481fd0156004c057408780d2168c2c982a90b320a8c2cd827700ee00442d282f5054a035428d81dd0b1e1644273807f0982123424284830cee0fd431f849909b61c8c29c81cf010e1684132876f002605340f380af06ea02b410080d280d3164c151859b0552166406a851b00ee00442d2859109ce01a206ac2b10b25004606a851b00221684158833881af0b0c167871881ab035400880d70b41037e0d2855681ab163c00080530b320aa43e5401181aa146c3df82b10021035606f858f0002166415485930b1e035400540df834a01bc2ab40118b26004402540dd82e2020206bc1a5077d034e16282888187030c05e86a7055216fa061c5c501860346022860c8187030c3e340bd817a030c2b285c5008a1f12061c1a50b8902f635380bc812f0ec41d9809681230b54165408181ae0344040857300d6030c069858909ca03742c082a303f60cbc22584808103034406b8081033e0242068c0d10afd035619b804a81a303542aa82a901a10376006865081a703742bb80d701a615540ee858b01be15ec070804b09f5038606b80dd0aee034c2aa872101bf035c06e808101220aa42bf40dd81ba0694070853701ae030c2aa80df0b021a6c353857e81bf037c2aa40e181ae030c03181a50aaa1b9c22486cd0ea200dc2bd82a30b01037e15180d081b7003413440c38186036c0d2855481bb067c2b940db867a01dc2bd40c381ae020404880c281af146406d85190562161c06b85190096162c0ee81a70aed036e0d4833b0aa9035e199857a81ab06940d485770a32034e0ee80530b15034619e857a8107020c01440cd8562195a045c1bb0a4e14bc16e846c809f0224027808a816302c41e583cd05d6073c2e8877f003102c61b280b10d5602c437886a50ba102c616f8714813f06842b28335013e01142e281dd0096184204fc09f0c1a077430880cd0162149a066c60d05621cfa058c0530f8d02a60b78396813f17140c580d0808b033430881e3034a15940d3852701a216c406980450c1e1a443cb82670a8e0d6c06380bb0152181c15185e2808b034c06686110b6203440be81a50aca069c29380fb06960c642bf854702e2072c3868005008a027c05840d3834a159403b87a281a3067c2cc40cd834a01bc2b240b186de0d9c2f9406785a60bca027c04f01610166033805880d3019c034400d80ce0032065c0670c6d032603382328183019c0bb40b780ce08fa058c06701a502be033874e815b019c34240ab80ce1192050c06707d902760338400812f019c237409383421e72048c519000215da033c067003901ee18582ee80f30c2c18440658542019203bc2ad00c9019e033833503521582033c52500ee17040338001001617c419b82a90bc101de0d283350ac101ce153806480cf019c03981dd0ed501ce03381dd066617bc3bf82a90031019e0168007066200ba032c663013a0194033406f866a012a036c06d0e39019603281a90a55019e0d285c880cb077431180538222002a012c02507b5012608881a50352173429781dd001618b2023c2f500cd001600280ac808b0014029403f800a1c3a00ec00500c9006e0028168802b00140244007800e001600a8111000a069400e4015802a001400d82a9095500560028015097a00fc15884aa807f001400a84bd034e1dfc256833b0a160086199804a802b001400a84b7095a0cf415184aa802b001401f8047008a1a2c0008689002a12fc0cf841f0d1d005600282ad0956005419e84ac802b001415784bd007e011c02282a70d160ab425582a1096e09dc27a801503421a3c00682688007008400140658d86000a02dc3290f1d01561c8800280470ca4011404b8cfa000a019c70b000500be18e8002804b0dfc001401d8d1200740d484dc803b00140ee800b0969006e19e84e28027033407c4003812614b400d80030b96036c08881aa8007000c30e8013054e182a009c01300060ab430e4013800618742f4852d034a15ac017801305421852009c52d003619cc2cf40038066000c0d4852c800701dc001862700261534012801c8027000c3138073002500960d284fe802701dc312801b0b3e17e42ed85050b96009406d80550b0a116c00980b0800701cc001403380ee13fa001c00300ee189400d859f0b96000430582eb0a9a077406d81610122110a00ec003058601dc312801b0b3e018c05040038006172c055804b0c4e00742db83b50036167c0bf80770eda1892009c3b50c72193400985630c8d000e0258627003a16dc1da801b0b3e000c29680770c4a17e42ed850501b6015406a83a6803b000c2968077003a172c2d480da803b000c296804b0c4e006c2cf86d70c0a00742a6806300b500760dc80330e0e019414b8251003a08d2019c0330372141c057807b0d5e1c1a032c0030a5a012c313801b0b3e1b5c03c404b8036167c001852d0096182c03780db0b961a9c2a6806300ca1812037c04b0c160aa406085e88097000c296801b0b3e00042e580bf0b6e05fc0378239009501be00d859f000614b403580010b9602fc2db845508921b3430a82a30bd201bc2b586d1009501be00080b68007000c155860a80971a942a64003834e006c2cf80770c4a17e42ed85050b96))) (q (ReplayFast.packedGroup 6 0x2c400180070032077401c4007805a0774299807f000e00bc00940078c5e14cc06785df0a22062c03e81ab00ba0444003845b082207bc046805103b607640be80cb00e20302003c6390c9a00f400440058002002c00285ab000e00340f1801e801b067c009817d0696001c002828103d6030c043800a800f001400382a9000a0a7c0cf8013000a0a040058011000600041c480fb001e14cc006808b0029003e03186e708921b3401b86d10bc9003629980670a61001e005878b05520016005819f00260044001838901a2001c0028515067a1a6c2a082a30a9100160cf801307120344008800f0dae00441c4819f0026002c068800f00d6003400b80050d2e0c3c23681a50f6100160dc80f701ba00140f8401787120344008800f033e004c005869b06a2005c0d287b1001a06e41b583650e65005e1c480d10022003c0cf801300d6002c0be82cd002e197c05c86fc802f00441c480d1001e067c009800d0002002c31883af01f60f02007c0110002000c29980c50a620e2406882cd033e004c0be81a509620bca006c001000600a400681e30a650036014800d0712000c008819f0026002c068800702fa055c03587170882112422686cd0ca61b2c0ef81e1014a11c404e80a1083202dc0f1801100d61c5c22486530e7211040f0863b099e0bf400080b10c5e0b343b982170132024405a83430a890036000800703c6154a003c0110002000c0cf801307120344003800f0dae0e2406880110002000c0cf8013000e003c28680170c32003435b4017800e0694277400f8a66058c2984007833e004c001835b0712034400882cf0016001c0be80e10472170c29484490546194c3698522800f067c009800306b60e24068800f0022031c1c480d10006067c051801306b60b3c00581ad01c606ec1e7846d01fe170c129831100620184224807b0822005c01383f30ca60acc04480a708e2001c059809b01b20f92007c011018e0b3c005819f002600a40be8455001e1be42208449002e009c01583f3012a006c07080ff0242041c205401b83ee0162005c19f002606940be80030a2e00042b880110016011414f8567003615bc023834b03c61eda00dc1a50016011400d8003053e159c28b80110abe067c00980fd03d602f429a400b833e004c0d280030a2e004400d855f02fa055c03580210ade008c22484470cea194c25386d30db61cf41618535073e037c0e780ff07a20d440054023834a000c28b819f0e2e004a010c1a50006145c0cf80130dae004200dc2a90035007e01f8028803706940cf8013000600441c480d10546024a008c07700ca004200ac1e300510046008802f00260e2400a807301a201ac0ab801b09ae021400f805b0abd007e0008011003e00bc0098015071201cc068815700d6006c26b8085004209dc0f580fb01c21a5c0be807f0046112408a806d0d9a04240f3804e802b000c00083890029007e0018001071200540cf801302ae006c0088001071201cc068806b00ee019426b801f010a008200fc0770036135c1c4807301a2067c009801101fe1b1c2248653088201dc0358157003e09dc04287090586008c05f80828047016c2f6401f803e004c00880ff071201cc0008003003200b406886c70c76133c220848302ae01dc032868d0d3a00862f7805b0c35007e00180010712067c00a401b800600041c481a5002b02a4016401180060e24000853303ba00b40d280e480170a0c1d24009819203b404b400383520ac40d38001071200b40ee83948003000c000808e800706a400080030a460ccc38840038712000c016805300de01a2000c00104de09cc35f80088003002c00d82a90712000c016804b0562000407380210712000c01681a100a601d4008400b803e0334069800b001308d431a80090029007e0408003056200bc0d5401b80060ac400d802f01ae06aa00dc00b0c6a00541588389000600b415180ab0d8a0aa4010801b072e0f2c06a81a100a60044293817502fa02ba00dc36b0075002e00582a9003e012c01182048017002c00f82a900aa008c02f400b85520ac4001801f071200b415180ab00820084012801b00660e5c011835104460cd40fc800b006900961c48003005a008415482b100020a8c02080430022015c03c802500eb01d4293402580060e24016805301ce0092000c5310002183a02bc2a9003e08bc02580230d29010e15482b100060e2401681a1013e00040378516806b14c429382cd04ee1a4c144401f80ae00cc1c48003005a0cd40208043003e00d4034402180ee01bc1c48003005a002c010855f0352148a049c567083e145a001c00300de196c1548045033e004403b82b100de000c0d285170126107c2b34003800606940564003834a000a02dc27701b5000e109820d00b6000a056c0210712024c19a82a30159024e151855e809301242b6402f805e067c049402f81d2077425a81a10ae20cd401740e9834200740d180e7866a01a2072c51700ee1c7a054c07300310206054808081c71f040404005800a0202070c6910101037e1ea80808037006c04040d78d3e020206ac13502f5034e1b38080819b0dbc040403f807e0202033c17d00cd02be11c8514815b012c2f540ab8426033415485290002181a043c33d055217b2034c00b0a2d004e00885a503ba163c06f833d002216940ee858f00d2) (q (ReplayFast.packedGroup 1 0x1401681dd000e154c0018533001215c40d0801300c6004406780bb009900260008389000a00b40ee80030b560062003c01107120014016800103ba) (ReplayFast.packedGroup 0 0x7419a800106620122000c0010712)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2165092 : (runProg 5 (evenMask 217) (s2165092,get4 s2165092 0) p2165092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h27 h28 h30 h31 h44 h50 h52 h58 h64 h66 h73 h113 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2165092 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u50 Z1732 50),Z3384,Z4128⟩,⟨Z546,Z2117,Z3715,Z546⟩,⟨(R u50 Z884 50),Z2418,Z3925,(R u50 Z884 50)⟩,⟨(R u57 Z1244 57),Z2841,Z4009,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1840 u44 44),Z3458,Z4151⟩,⟨(R (R Z647 u69 69) u73 73),(R u124 (R u108 Z2255 108) 124),Z3763,(R (R Z647 u69 69) u73 73)⟩,⟨Z1028,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3946,Z1028⟩,⟨(R u124 (R u92 Z1435 92) 124),(R u57 Z2925 57),Z4030,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 Z1911 37),Z3563,(R u71 Z320 71)⟩,⟨Z764,(R (R Z2325 u105 105) u125 125),Z3854,Z764⟩,⟨(R Z1100 u30 30),Z2700,Z3968,(R Z1100 u30 30)⟩,⟨Z1533,(R (R Z3179 u58 58) u64 64),Z4068,Z1533⟩⟩,⟨⟨Z450,(R u101 (R u71 Z1999 71) 101),Z3618,Z450⟩,⟨(R Z833 u49 49),Z2366,Z3899,(R Z833 u49 49)⟩,⟨Z1200,(R u50 Z2771 50),Z3988,Z1200⟩,⟨(R u31 (R u27 Z1565 27) 31),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4103,(R u31 (R u27 Z1565 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1787,Z3390,Z4133⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z2138 u44 44) u58 58),Z3721,(R (R Z569 u28 28) u44 44)⟩,⟨(R u27 Z922 27),Z2430,Z3931,(R u27 Z922 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2859,Z4015,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z156,(R u37 Z1876 37),Z3485,Z4161⟩,⟨(R Z676 u30 30),(R u124 (R u108 Z2263 108) 124),Z3784,(R Z676 u30 30)⟩,⟨Z1051,Z2594,Z3952,Z1051⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u57 (R u27 Z3012 27) 57),Z4051,(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 Z1915 37),Z3569,(R u71 (R Z333 u69 69) 71)⟩,⟨Z774,Z2335,Z3873,Z774⟩,⟨(R u31 (R u7 Z1137 7) 31),(R u113 (R u101 Z2732 101) 113),Z3972,(R u31 (R u7 Z1137 7) 31)⟩,⟨Z1539,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4072,Z1539⟩⟩,⟨⟨Z455,Z2031,Z3651,Z455⟩,⟨Z864,Z2372,Z3904,Z864⟩,⟨Z1212,Z2788,Z3992,Z1212⟩,⟨(R u31 Z1577 31),Z3324,Z4109,(R u31 Z1577 31)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1817 u97 97),Z3433,Z4139⟩,⟨(R u108 (R u92 Z588 92) 108),(R (R Z2143 u44 44) u58 58),Z3752,(R u108 (R u92 Z588 92) 108)⟩,⟨Z970,(R (R Z2456 u44 44) u64 64),Z3937,Z970⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2906 u116 116) u128 128),Z4020,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z164,(R u101 Z1892 101),Z3510,Z164⟩,⟨(R u31 (R u7 Z713 7) 31),(R u124 (R u108 Z2269 108) 124),Z3823,(R u31 (R u7 Z713 7) 31)⟩,⟨Z1067,(R u52 (R u50 Z2648 50) 52),Z3958,Z1067⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R u57 Z3110 57),Z4056,(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1938 101),Z3578,(R u7 Z340 7)⟩,⟨Z778,Z2343,Z3877,Z778⟩,⟨Z1182,Z2753,Z3978,Z1182⟩,⟨Z1545,(R (R Z3208 u125 125) u128 128),Z4078,Z1545⟩⟩,⟨⟨Z465,Z2053,Z3666,Z465⟩,⟨Z869,Z2382,Z3913,Z869⟩,⟨Z1223,Z2799,Z3998,Z1223⟩,⟨(R (R Z1656 u95 95) u128 128),Z3333,Z4114,(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1825,Z3443,Z4145⟩,⟨(R Z621 u5 5),(R Z2193 u44 44),Z3758,(R Z621 u5 5)⟩,⟨(R u52 Z989 52),(R u108 Z2462 108),Z3941,(R u52 Z989 52)⟩,⟨(R u31 (R u27 Z1358 27) 31),(R u57 Z2919 57),Z4025,(R u31 (R u27 Z1358 27) 31)⟩⟩,⟨⟨(R Z269 u5 5),(R u37 Z1906 37),Z3528,(R Z269 u5 5)⟩,⟨(R u7 Z723 7),Z2299,Z3833,(R u7 Z723 7)⟩,⟨Z1089,(R u52 (R u50 Z2659 50) 52),Z3962,Z1089⟩,⟨Z1529,(R u57 Z3117 57),Z4061,Z1529⟩⟩,⟨⟨Z410,(R u37 (R u7 Z1973 7) 37),Z3614,Z410⟩,⟨Z811,Z2356,Z3881,Z811⟩,⟨Z1193,(R u50 Z2764 50),Z3983,Z1193⟩,⟨(R u31 (R u27 Z1558 27) 31),(R Z3232 u64 64),Z4089,(R u31 (R u27 Z1558 27) 31)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u57 Z2070 57),Z3707,(R (R Z490 u66 66) u73 73)⟩,⟨Z878,Z2407,Z3921,Z878⟩,⟨Z1228,Z2831,Z4003,Z1228⟩,⟨Z1712,Z3353,Z4122,Z1712⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3385,Z4130⟩,⟨Z548,Z2122,Z3716,Z548⟩,⟨(R (R Z913 u66 66) u114 114),Z2420,Z3926,(R (R Z913 u66 66) u114 114)⟩,⟨(R u57 Z1245 57),Z2843,Z4010,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1867 u116 116),Z3469,Z4152⟩,⟨Z652,(R u124 (R u108 Z2257 108) 124),Z3764,Z652⟩,⟨(R Z1044 u5 5),(R u52 (R u50 Z2553 50) 52),Z3948,(R Z1044 u5 5)⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u57 Z2928 57),Z4032,(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1912 37),Z3564,(R u71 Z321 71)⟩,⟨Z765,Z2329,Z3861,Z765⟩,⟨(R Z1101 u30 30),(R u37 Z2710 37),Z3969,(R Z1101 u30 30)⟩,⟨Z1534,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4069,Z1534⟩⟩,⟨⟨Z452,(R u101 (R u71 Z2000 71) 101),Z3619,Z452⟩,⟨(R u65 Z843 65),Z2367,Z3900,(R u65 Z843 65)⟩,⟨Z1201,Z2773,Z3989,Z1201⟩,⟨(R u31 (R u27 Z1566 27) 31),Z3319,Z4105,(R u31 (R u27 Z1566 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1788,Z3401,Z4135⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2140 u44 44) u58 58),Z3722,(R (R Z570 u28 28) u44 44)⟩,⟨(R u27 Z926 27),Z2435,Z3932,(R u27 Z926 27)⟩,⟨Z1288,Z2869,Z4016,Z1288⟩⟩,⟨⟨Z158,(R u37 Z1885 37),Z3486,Z4163⟩,⟨(R Z678 u30 30),(R u124 (R u108 Z2265 108) 124),Z3801,(R Z678 u30 30)⟩,⟨Z1054,(R u52 Z2601 52),Z3953,Z1054⟩,⟨(R u92 (R Z1441 u91 91) 92),(R u57 (R u27 Z3014 27) 57),Z4053,(R u92 (R Z1441 u91 91) 92)⟩⟩,⟨⟨Z334,(R u101 Z1934 101),Z3570,Z334⟩,⟨Z775,Z2340,Z3874,Z775⟩,⟨(R u31 (R u7 Z1146 7) 31),(R u101 Z2736 101),Z3973,(R u31 (R u7 Z1146 7) 31)⟩,⟨Z1540,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4074,Z1540⟩⟩,⟨⟨Z456,Z2034,Z3656,Z456⟩,⟨Z865,Z2374,Z3907,Z865⟩,⟨Z1215,Z2793,Z3994,Z1215⟩,⟨Z1606,Z3327,Z4110,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1818,Z3434,Z4140⟩,⟨Z599,(R (R Z2168 u105 105) u122 122),Z3754,Z599⟩,⟨Z973,(R (R Z2458 u44 44) u64 64),Z3938,Z973⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2907 u116 116) u128 128),Z4022,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z185,(R u101 Z1901 101),Z3519,Z185⟩,⟨(R u7 Z716 7),Z2276,Z3825,(R u7 Z716 7)⟩,⟨(R Z1072 u69 69),(R u52 (R u50 Z2650 50) 52),Z3959,(R Z1072 u69 69)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R u57 Z3111 57),Z4057,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 Z1939 101),Z3579,(R u7 Z341 7)⟩,⟨Z782,Z2345,Z3878,Z782⟩,⟨Z1184,Z2755,Z3979,Z1184⟩,⟨Z1546,(R (R Z3209 u122 122) u125 125),Z4079,Z1546⟩⟩,⟨⟨Z479,Z2056,Z3670,Z479⟩,⟨(R u50 Z871 50),Z2383,Z3916,(R u50 Z871 50)⟩,⟨Z1224,Z2806,Z3999,Z1224⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3337,Z4115,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u52 Z1828 52),Z3445,Z4146⟩,⟨(R Z625 u5 5),(R Z2194 u44 44),Z3759,(R Z625 u5 5)⟩,⟨(R Z991 u28 28),(R u121 (R u113 Z2525 113) 121),Z3942,(R Z991 u28 28)⟩,⟨(R u31 (R u27 Z1360 27) 31),(R u57 Z2921 57),Z4026,(R u31 (R u27 Z1360 27) 31)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1907 37),Z3531,(R Z270 u5 5)⟩,⟨(R u31 (R u7 Z725 7) 31),(R u101 Z2304 101),Z3835,(R u31 (R u7 Z725 7) 31)⟩,⟨Z1092,(R u52 (R u50 Z2660 50) 52),Z3964,Z1092⟩,⟨Z1530,(R u57 Z3118 57),Z4063,Z1530⟩⟩,⟨⟨Z440,(R u37 (R u7 Z1974 7) 37),Z3615,Z440⟩,⟨(R u1 Z814 1),Z2358,Z3883,(R u1 Z814 1)⟩,⟨Z1196,Z2767,Z3984,Z1196⟩,⟨(R u31 (R u27 Z1559 27) 31),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4093,(R u31 (R u27 Z1559 27) 31)⟩⟩,⟨⟨(R u27 Z496 27),(R u57 Z2074 57),Z3708,(R u27 Z496 27)⟩,⟨(R u50 Z879 50),Z2408,Z3922,(R u50 Z879 50)⟩,⟨Z1229,Z2832,Z4005,Z1229⟩,⟨(R u50 Z1726 50),Z3372,Z4123,(R u50 Z1726 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3386,Z4131⟩,⟨Z557,Z2124,Z3718,Z557⟩,⟨Z917,Z2424,Z3929,Z917⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2850,Z4012,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z141,(R u37 Z1874 37),Z3477,Z4158⟩,⟨Z667,(R u124 (R u108 Z2259 108) 124),Z3778,Z667⟩,⟨(R Z1047 u5 5),(R u50 Z2560 50),Z3949,(R Z1047 u5 5)⟩,⟨(R u124 (R u92 Z1438 92) 124),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4033,(R u124 (R u92 Z1438 92) 124)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1913 37),Z3566,(R u71 Z327 71)⟩,⟨Z770,Z2330,Z3866,Z770⟩,⟨(R Z1102 u30 30),(R Z2722 u49 49),Z3970,(R Z1102 u30 30)⟩,⟨Z1535,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4070,Z1535⟩⟩,⟨⟨Z453,Z2025,Z3620,Z453⟩,⟨(R u113 (R u65 Z847 65) 113),Z2369,Z3901,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1202,Z2781,Z3990,Z1202⟩,⟨(R u31 (R u27 Z1571 27) 31),Z3321,Z4106,(R u31 (R u27 Z1571 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1813 u97 97),Z3413,Z4136⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3724,(R (R Z571 u28 28) u44 44)⟩,⟨Z940,Z2437,Z3935,Z940⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2875,Z4018,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z159,(R u37 (R Z1888 u5 5) 37),Z3500,Z4164⟩,⟨Z680,(R u124 (R u108 Z2266 108) 124),Z3806,Z680⟩,⟨Z1060,(R Z2620 u49 49),Z3955,Z1060⟩,⟨Z1447,(R u57 (R u27 Z3015 27) 57),Z4054,Z1447⟩⟩,⟨⟨(R u7 Z335 7),(R u101 Z1936 101),Z3572,(R u7 Z335 7)⟩,⟨Z776,Z2341,Z3875,Z776⟩,⟨(R u31 (R u7 Z1149 7) 31),(R u101 Z2742 101),Z3975,(R u31 (R u7 Z1149 7) 31)⟩,⟨Z1541,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4075,Z1541⟩⟩,⟨⟨Z459,Z2035,Z3663,Z459⟩,⟨Z866,Z2375,Z3908,Z866⟩,⟨Z1217,Z2794,Z3995,Z1217⟩,⟨(R u31 Z1614 31),Z3328,Z4112,(R u31 Z1614 31)⟩⟩⟩,⟨⟨⟨Z88,Z1819,Z3437,Z4142⟩,⟨Z602,Z2170,Z3756,Z602⟩,⟨Z976,(R (R Z2460 u44 44) u64 64),Z3939,Z976⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R Z2910 u116 116) u128 128),Z4023,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z186,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3524,Z186⟩,⟨(R u31 (R u7 Z719 7) 31),(R u37 Z2278 37),Z3829,(R u31 (R u7 Z719 7) 31)⟩,⟨Z1076,(R u52 (R u50 Z2651 50) 52),Z3960,Z1076⟩,⟨(R (R Z1497 u95 95) u125 125),(R u57 Z3112 57),Z4058,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1962 7) 37),Z3589,(R u7 Z343 7)⟩,⟨Z787,Z2346,Z3879,Z787⟩,⟨Z1189,(R u50 Z2758 50),Z3980,Z1189⟩,⟨Z1547,(R (R Z3210 u122 122) u128 128),Z4085,Z1547⟩⟩,⟨⟨Z482,Z2057,Z3689,Z482⟩,⟨(R u50 Z873 50),Z2388,Z3919,(R u50 Z873 50)⟩,⟨Z1226,Z2808,Z4001,Z1226⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3339,Z4116,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1831,Z3452,Z4148⟩,⟨Z628,(R Z2195 u44 44),Z3760,Z628⟩,⟨(R Z1019 u116 116),(R u121 (R u113 Z2529 113) 121),Z3944,(R Z1019 u116 116)⟩,⟨(R (R u27 Z1365 27) u28 28),(R u57 Z2922 57),Z4027,(R (R u27 Z1365 27) u28 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1908 37),Z3534,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z746 71),(R u101 Z2311 101),Z3837,(R u71 Z746 71)⟩,⟨(R Z1097 u30 30),(R u52 (R u50 Z2663 50) 52),Z3965,(R Z1097 u30 30)⟩,⟨Z1531,(R u57 Z3123 57),Z4064,Z1531⟩⟩,⟨⟨Z443,(R u101 (R u71 Z1988 71) 101),Z3616,Z443⟩,⟨(R u1 Z817 1),Z2361,Z3896,(R u1 Z817 1)⟩,⟨Z1197,Z2768,Z3985,Z1197⟩,⟨(R u31 (R u27 Z1560 27) 31),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z4095,(R u31 (R u27 Z1560 27) 31)⟩⟩,⟨⟨(R u27 Z499 27),(R u57 Z2076 57),Z3710,(R u27 Z499 27)⟩,⟨Z881,Z2411,Z3923,Z881⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2834,Z4006,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u50 Z1729 50),Z3373,Z4124,(R u50 Z1729 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1773,Z3388,Z4132⟩,⟨(R Z568 u44 44),Z2126,Z3719,(R Z568 u44 44)⟩,⟨(R u27 Z919 27),Z2427,Z3930,(R u27 Z919 27)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2855,Z4013,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z155,(R u37 Z1875 37),Z3481,Z4160⟩,⟨(R Z675 u30 30),(R u124 (R u108 Z2261 108) 124),Z3780,(R Z675 u30 30)⟩,⟨(R Z1049 u5 5),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3951,(R Z1049 u5 5)⟩,⟨(R u124 (R u92 Z1439 92) 124),(R u57 Z3011 57),Z4050,(R u124 (R u92 Z1439 92) 124)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1914 37),Z3568,(R u71 Z328 71)⟩,⟨Z771,Z2332,Z3868,Z771⟩,⟨Z1126,(R u101 Z2729 101),Z3971,Z1126⟩,⟨Z1536,(R (R Z3183 u30 30) u58 58),Z4071,Z1536⟩⟩,⟨⟨Z454,Z2028,Z3645,Z454⟩,⟨(R u113 (R u65 Z856 65) 113),Z2371,Z3903,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1205,Z2783,Z3991,Z1205⟩,⟨(R u31 (R u27 Z1572 27) 31),Z3322,Z4107,(R u31 (R u27 Z1572 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1814 u97 97),Z3432,Z4138⟩,⟨(R (R Z572 u28 28) u44 44),(R Z2142 u58 58),Z3739,(R (R Z572 u28 28) u44 44)⟩,⟨(R Z964 u91 91),Z2439,Z3936,(R Z964 u91 91)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2883 u64 64),Z4019,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z161,(R u101 Z1891 101),Z3505,Z4167⟩,⟨Z704,(R u124 (R u108 Z2268 108) 124),Z3821,Z704⟩,⟨Z1064,(R (R Z2645 u116 116) u123 123),Z3956,Z1064⟩,⟨(R Z1472 u30 30),(R u57 Z3106 57),Z4055,(R Z1472 u30 30)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1937 101),Z3574,(R u7 Z339 7)⟩,⟨Z777,Z2342,Z3876,Z777⟩,⟨(R u71 Z1171 71),(R u113 (R u101 Z2745 101) 113),Z3976,(R u71 Z1171 71)⟩,⟨Z1542,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4077,Z1542⟩⟩,⟨⟨Z460,Z2049,Z3665,Z460⟩,⟨(R u50 Z868 50),Z2377,Z3910,(R u50 Z868 50)⟩,⟨Z1221,Z2795,Z3997,Z1221⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3331,Z4113,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1822,Z3439,Z4143⟩,⟨Z605,(R Z2191 u44 44),Z3757,Z605⟩,⟨Z982,(R (R Z2461 u44 44) u64 64),Z3940,Z982⟩,⟨(R u31 (R u27 Z1353 27) 31),(R (R Z2911 u116 116) u128 128),Z4024,(R u31 (R u27 Z1353 27) 31)⟩⟩,⟨⟨Z259,Z1905,Z3527,Z259⟩,⟨(R u31 (R u7 Z722 7) 31),(R u37 Z2294 37),Z3830,(R u31 (R u7 Z722 7) 31)⟩,⟨Z1088,(R u52 Z2657 52),Z3961,Z1088⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),(R u57 Z3116 57),Z4060,(R (R (R Z1499 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u7 Z1971 7) 37),Z3610,(R u71 Z366 71)⟩,⟨Z798,Z2348,Z3880,Z798⟩,⟨Z1191,Z2762,Z3981,Z1191⟩,⟨(R u31 (R u27 Z1554 27) 31),Z3211,Z4087,(R u31 (R u27 Z1554 27) 31)⟩⟩,⟨⟨Z485,(R u57 Z2067 57),Z3696,Z485⟩,⟨Z875,Z2406,Z3920,Z875⟩,⟨Z1227,Z2811,Z4002,Z1227⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3351,Z4118,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u52 Z1837 52),Z3456,Z4149⟩,⟨Z635,(R u124 (R u108 Z2252 108) 124),Z3762,Z635⟩,⟨Z1023,(R u121 (R u113 Z2532 113) 121),Z3945,Z1023⟩,⟨(R u124 (R u92 Z1433 92) 124),(R u57 Z2924 57),Z4029,(R u124 (R u92 Z1433 92) 124)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z1910 37),Z3545,(R u71 Z319 71)⟩,⟨Z759,(R u101 Z2317 101),Z3841,Z759⟩,⟨(R Z1098 u30 30),(R u52 Z2666 52),Z3966,(R Z1098 u30 30)⟩,⟨Z1532,(R u57 Z3124 57),Z4067,Z1532⟩⟩,⟨⟨Z444,(R u101 (R u71 Z1997 71) 101),Z3617,Z444⟩,⟨(R u1 Z823 1),Z2365,Z3897,(R u1 Z823 1)⟩,⟨Z1199,(R u50 Z2770 50),Z3987,Z1199⟩,⟨(R u31 (R u27 Z1564 27) 31),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4101,(R u31 (R u27 Z1564 27) 31)⟩⟩,⟨⟨(R u27 Z503 27),(R u57 Z2080 57),Z3713,(R u27 Z503 27)⟩,⟨(R u50 Z882 50),Z2414,Z3924,(R u50 Z882 50)⟩,⟨(R u57 Z1242 57),Z2837,Z4008,(R u57 Z1242 57)⟩,⟨Z1730,Z3382,Z4125,Z1730⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2165092 ok2165092)
