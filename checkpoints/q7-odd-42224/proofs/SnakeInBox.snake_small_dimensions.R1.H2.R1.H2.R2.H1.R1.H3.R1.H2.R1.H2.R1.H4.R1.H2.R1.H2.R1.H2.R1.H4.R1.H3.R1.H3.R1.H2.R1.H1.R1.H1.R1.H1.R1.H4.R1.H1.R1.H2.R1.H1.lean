import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2484648 : Store4 := (node (node (node (node (node (lf 286725) (lf 136901614297257) (lf 128108541542568) (lf 139652204838996)) (node (lf 100615985488019) (lf 869299194036617376) (lf 2056403) (lf 100615985488019)) (node (lf 106113677861009) (lf 53332287332377) (lf 572024230804963390) (lf 106113677861009)) (node (lf 11879686315) (lf 436900846807679008) (lf 123155503644696) (lf 11879686315))) (node (node (lf 92919001391241) (lf 12953542813) (lf 7315693645) (lf 136354877866086)) (node (lf 14564139161) (lf 468422745127419912) (lf 8523800631) (lf 14564139161)) (node (lf 15369347241) (lf 6376087579) (lf 3244301) (lf 15369347241)) (node (lf 16040452263) (lf 1876069) (lf 138548935098396) (lf 16040452263))) (node (node (lf 3288473609) (lf 69823350956091) (lf 8523735143) (lf 3288473609)) (node (lf 2214846487) (lf 15906480325) (lf 8523849851) (lf 2214846487)) (node (lf 127005875364007) (lf 68725718556749) (lf 3326241) (lf 127005875364007)) (node (lf 3288670225) (lf 4353927054535982366758) (lf 123156845821996) (lf 3288670225))) (node (node (lf 12013723795) (lf 140200686117047) (lf 60480119504944) (lf 12013723795)) (node (lf 35736342732825) (lf 14698569875) (lf 16846250171) (lf 35736342732825)) (node (lf 15637881001) (lf 1826911) (lf 3318163) (lf 15637881001)) (node (lf 65424633159703) (lf 7047274537) (lf 1523770) (lf 65424633159703)))) (node (node (node (lf 1327250) (lf 136902151184537) (lf 7449960491) (lf 2031736)) (node (lf 48930482233353) (lf 5704818693) (lf 1126034062429536434) (lf 48930482233353)) (node (lf 8265006124671624773784) (lf 8120967257) (lf 140203773386943) (lf 8265006124671624773784)) (node (lf 1941677) (lf 1013431976446263456) (lf 138548666662936) (lf 1941677))) (node (node (lf 42334217805837) (lf 16980074653) (lf 7315497005) (lf 139654889193596)) (node (lf 32437539397651) (lf 1925325) (lf 8121139304) (lf 32437539397651)) (node (lf 30239321546787) (lf 1810525) (lf 3260687) (lf 30239321546787)) (node (lf 3288719405) (lf 59380406698052) (lf 116559507521576) (lf 3288719405))) (node (node (lf 11879456905) (lf 69823350956079) (lf 140203773485287) (lf 11879456905)) (node (lf 6375858207) (lf 794705) (lf 8523833451) (lf 6375858207)) (node (lf 57727649128487) (lf 123709890978005) (lf 3350935) (lf 57727649128487)) (node (lf 797232803100295312) (lf 127558852821158) (lf 138550008840236) (lf 797232803100295312))) (node (node (lf 14295474323) (lf 140200551866551) (lf 974931) (lf 14295474323)) (node (lf 35736342700049) (lf 414379549934633028) (lf 8389607532) (lf 35736342700049)) (node (lf 32438747504683) (lf 1576329145188302878) (lf 3342703) (lf 32438747504683)) (node (lf 101717107957927) (lf 8121032805) (lf 116561118134336) (lf 101717107957927)))) (node (node (node (lf 1122313) (lf 1531963) (lf 16040943787) (lf 126458870415456)) (node (lf 396334361072549896) (lf 15302492357) (lf 16980549861) (lf 396334361072549896)) (node (lf 441380254091886627) (lf 136904298930389) (lf 140203706269886) (lf 441380254091886627)) (node (lf 7449485359) (lf 6778806307) (lf 100066027552796) (lf 7449485359))) (node (node (lf 1302673) (lf 16979959965) (lf 139104127639781) (lf 1302673)) (node (lf 120409073885339) (lf 5436448837) (lf 136904835801273) (lf 120409073885339)) (node (lf 56628540203047) (lf 68725718605909) (lf 3277079) (lf 56628540203047)) (node (lf 35737416605737) (lf 15638241477) (lf 126455112319016) (lf 35737416605737))) (node (node (lf 1204243) (lf 69823216705591) (lf 139654017663150) (lf 1204243)) (node (lf 12819095703) (lf 15034097868) (lf 8255135803) (lf 12819095703)) (node (lf 468400752277372936) (lf 123709890928845) (lf 3260747) (lf 468400752277372936)) (node (lf 3959840803) (lf 66527500755045) (lf 116560447045686) (lf 3959840803))) (node (node (lf 1237015) (lf 1581121) (lf 811091) (lf 1237015)) (node (lf 87046200935750735069642768) (lf 50583441154116) (lf 16980599021) (lf 87046200935750735069642768)) (node (lf 10994736874783114616866) (lf 139652943790238) (lf 85772107743256) (lf 10994736874783114616866)) (node (lf 855785096552530070) (lf 8121032745) (lf 136352327729216) (lf 855785096552530070)))) (node (node (node (lf 22541666230281) (lf 549471593488007194) (lf 8389501035) (lf 126459138850916)) (node (lf 12416393367) (lf 5973352517) (lf 8523817079) (lf 12416393367)) (node (lf 15235080355) (lf 136354476007636) (lf 3252619) (lf 15235080355)) (node (lf 16040468655) (lf 15369789603) (lf 123155772080156) (lf 16040468655))) (node (node (lf 1187857) (lf 1564735) (lf 139104127393965) (lf 1187857)) (node (lf 18143888236557) (lf 7315496973) (lf 1121530463204868280) (lf 18143888236557)) (node (lf 127004935774371) (lf 68725987057749) (lf 3277083) (lf 127004935774371)) (node (lf 4362477613) (lf 61029808136231) (lf 102266124582956) (lf 4362477613))) (node (node (lf 1237139) (lf 106115691405495) (lf 60480388137040) (lf 1237139)) (node (lf 35736342749209) (lf 5704933395) (lf 16980598971) (lf 35736342749209)) (node (lf 15637749927) (lf 139103322218653) (lf 3277149) (lf 15637749927)) (node (lf 12550824099) (lf 860263) (lf 126456051843126) (lf 12550824099))) (node (node (lf 1252017190694215698) (lf 4362469408) (lf 2056437) (lf 1252017190694215698)) (node (lf 123708011454623) (lf 9003002018649834406084) (lf 2089087) (lf 123708011454623)) (node (lf 1417261) (lf 53332287299617) (lf 102264782405656) (lf 1417261)) (node (lf 106115288719529) (lf 128108608659625) (lf 125358553464916) (lf 106115288719529))))) (node (node (node (node (lf 286739) (lf 136901614297241) (lf 1925227) (lf 1835104)) (node (lf 86871620378770) (lf 1613893) (lf 2056371) (lf 86871620378770)) (node (lf 123705863905425) (lf 8120901717) (lf 572024230268092478) (lf 123705863905425)) (node (lf 1417387) (lf 436899747296051232) (lf 125354526933016) (lf 1417387))) (node (node (lf 24740957921293) (lf 16980123835) (lf 7315693613) (lf 138553901154406)) (node (lf 7969822190145161576584) (lf 876621) (lf 7986798647) (lf 7969822190145161576584)) (node (lf 11544101026) (lf 14967070875) (lf 3162383) (lf 11544101026)) (node (lf 16040583343) (lf 486445941139456068) (lf 94569274638376) (lf 16040583343))) (node (node (lf 3288604689) (lf 35738356211759) (lf 7449927727) (lf 3288604689)) (node (lf 4228128799) (lf 8707854109071898083468) (lf 8389615723) (lf 4228128799)) (node (lf 819750800968704162) (lf 68725718556701) (lf 3227943) (lf 819750800968704162)) (node (lf 4362477585) (lf 131407277777063) (lf 125355869110316) (lf 4362477585))) (node (node (lf 14161240211) (lf 140200686117039) (lf 59380607877168) (lf 14161240211)) (node (lf 53328528777241) (lf 119860996235410) (lf 16846119099) (lf 53328528777241)) (node (lf 15637749897) (lf 69825498701915) (lf 3342687) (lf 15637749897)) (node (lf 531458844581576742) (lf 8121032805) (lf 123157785346106) (lf 531458844581576742)))) (node (node (node (lf 872488965) (lf 136901614182553) (lf 16040960235) (lf 2064508)) (node (lf 17593863946248) (lf 6778560517) (lf 16980582645) (lf 17593863946248)) (node (lf 8265006124671490523280) (lf 6510288921) (lf 140204511707358) (lf 8265006124671490523280)) (node (lf 1433647) (lf 1013430876934635680) (lf 139648178307096) (lf 1433647))) (node (node (lf 9887797112474236461060) (lf 12953428125) (lf 68726792429613) (lf 9887797112474236461060)) (node (lf 50029725442067) (lf 1925339) (lf 8121139288) (lf 50029725442067)) (node (lf 30239724216359) (lf 53332555817045) (lf 3326223) (lf 30239724216359)) (node (lf 35737416622121) (lf 59380608049220) (lf 1376296) (lf 35737416622121))) (node (node (lf 14026940553) (lf 69823350956063) (lf 140203773485231) (lf 14026940553)) (node (lf 12819112095) (lf 663569) (lf 8523833435) (lf 12819112095)) (node (lf 26391030841352) (lf 139103322218715) (lf 3342663) (lf 26391030841352)) (node (lf 450611) (lf 130857387704486) (lf 139649520484396) (lf 450611))) (node (node (lf 14295474329) (lf 140200551833775) (lf 974899) (lf 14295474329)) (node (lf 53328528744465) (lf 50583441154130) (lf 8389607516) (lf 53328528744465)) (node (lf 32438613270563) (lf 140202833862875) (lf 3252619) (lf 32438613270563)) (node (lf 105015777091751) (lf 66527500738601) (lf 1572928) (lf 105015777091751)))) (node (node (node (lf 22541666164741) (lf 34638576050203) (lf 9224444023324234498218) (lf 136354475212896)) (node (lf 48380659310600) (lf 21878325319) (lf 16980549845) (lf 48380659310600)) (node (lf 1368227) (lf 123709622493337) (lf 1148555359906676926) (lf 1368227)) (node (lf 4228243499) (lf 7181492323) (lf 105563585773596) (lf 4228243499))) (node (node (lf 1433745) (lf 105565599924380) (lf 139104127639725) (lf 1433745)) (node (lf 837756402579759250) (lf 6241755205) (lf 136905574121688) (lf 837756402579759250)) (node (lf 10847144907794660253730) (lf 51133398294557) (lf 3326231) (lf 10847144907794660253730)) (node (lf 26941055115281) (lf 9003074085041039229124) (lf 136350717116456) (lf 26941055115281))) (node (node (lf 1812127763) (lf 69823216705583) (lf 7449976937) (lf 1812127763)) (node (lf 14966579351) (lf 14027423888) (lf 17114833147) (lf 14966579351)) (node (lf 57177826205704) (lf 139103322218709) (lf 3293515) (lf 57177826205704)) (node (lf 12550856883) (lf 7047274597) (lf 1490998) (lf 12550856883))) (node (node (lf 17044108140563) (lf 35738289045536) (lf 811059) (lf 17044108140563)) (node (lf 123705863954589) (lf 119311307530437) (lf 16980599005) (lf 123705863954589)) (node (lf 10994736881380318601250) (lf 1843297) (lf 92369177608216) (lf 10994736881380318601250)) (node (lf 828762948696850582) (lf 860201) (lf 138551351017536) (lf 828762948696850582)))) (node (node (node (lf 1677860873) (lf 12819325083) (lf 7315742765) (lf 136354743648356)) (node (lf 14563877015) (lf 5436383241) (lf 8121147495) (lf 14563877015)) (node (lf 11611218083) (lf 123159866671256) (lf 3285391) (lf 11611218083)) (node (lf 11745452199) (lf 15772475619) (lf 125354795368476) (lf 11745452199))) (node (node (lf 1140957193) (lf 35738356244535) (lf 1067481769849749676) (lf 1140957193)) (node (lf 50579682598938) (lf 14027432133) (lf 136904768684216) (lf 50579682598938)) (node (lf 100617059377319) (lf 53332555767837) (lf 3326235) (lf 100617059377319)) (node (lf 3288702993) (lf 65427854647335) (lf 105564659515436) (lf 3288702993))) (node (node (lf 1269907) (lf 140200686117051) (lf 60480388137008) (lf 1269907)) (node (lf 53328528793625) (lf 6107586579) (lf 17114816747) (lf 53328528793625)) (node (lf 128104984289447) (lf 139103053717709) (lf 3342685) (lf 128104984289447)) (node (lf 12550824083) (lf 7047274537) (lf 136351656640566) (lf 12550824083))) (node (node (lf 1252030385236402194) (lf 12953575609) (lf 2007267) (lf 1252030385236402194)) (node (lf 123705863938201) (lf 1777753) (lf 69826975227967) (lf 123705863938201)) (node (lf 26391299309580) (lf 436900847076180048) (lf 105563317338136) (lf 26391299309580)) (node (lf 106115288719513) (lf 136904835915945) (lf 126458065109076) (lf 106115288719513))))) (node (node (node (node (lf 141839281831940) (lf 106115288604825) (lf 7449976939) (lf 1867876)) (node (lf 100066162565266) (lf 5704884293) (lf 1859795) (lf 100066162565266)) (node (lf 123708011454617) (lf 5973385241) (lf 572022031244836926) (lf 123708011454617)) (node (lf 11611234445) (lf 1013431976714764448) (lf 126454038577176) (lf 11611234445))) (node (node (lf 24740957888517) (lf 12550774941) (lf 8389501005) (lf 138555109113976)) (node (lf 1269787) (lf 181426532859980) (lf 2039929) (lf 1269787)) (node (lf 15302230184) (lf 14698569883) (lf 3211535) (lf 15302230184)) (node (lf 1450033) (lf 59380608049250) (lf 100066832859176) (lf 1450033))) (node (node (lf 5436088337) (lf 35738356211743) (lf 8523735087) (lf 5436088337)) (node (lf 4228112407) (lf 1712209) (lf 8389615707) (lf 4228112407)) (node (lf 1035923583082487970) (lf 68725718491165) (lf 3195179) (lf 1035923583082487970)) (node (lf 106114751783081) (lf 130857454854370) (lf 126455380754476) (lf 106114751783081))) (node (node (lf 10537345171) (lf 140200686117023) (lf 1007735) (lf 10537345171)) (node (lf 35736342732817) (lf 1744981) (lf 2072701) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 69825498701855) (lf 3285391) (lf 8560118009301034123400)) (node (lf 531458844581576726) (lf 860261) (lf 125356808634426) (lf 531458844581576726)))) (node (node (node (lf 4630618117) (lf 864792845495894168) (lf 16040943843) (lf 2080894)) (node (lf 48380659310614) (lf 125908377247941) (lf 16712114405) (lf 48380659310614)) (node (lf 1335331) (lf 66526963769369) (lf 140204511707326) (lf 1335331)) (node (lf 3288719399) (lf 6913040483) (lf 92369446043676) (lf 3288719399))) (node (node (lf 385041) (lf 16980123821) (lf 59930162339885) (lf 385041)) (node (lf 50031738724379) (lf 15705260236) (lf 66528373178456) (lf 50031738724379)) (node (lf 56628540153895) (lf 68725987057755) (lf 3211543) (lf 56628540153895)) (node (lf 3288719401) (lf 128108474425541) (lf 123156577386536) (lf 3288719401))) (node (node (lf 14027202705) (lf 34638576148527) (lf 140203773452463) (lf 14027202705)) (node (lf 10671579287) (lf 6510223377) (lf 8523833403) (lf 10671579287)) (node (lf 57177826205734) (lf 139103053766869) (lf 3195211) (lf 57177826205734)) (node (lf 483379) (lf 1908841) (lf 102266795671606) (lf 483379))) (node (node (lf 10470228114) (lf 140200551833759) (lf 1007715) (lf 10470228114)) (node (lf 53330676293657) (lf 48384216547396) (lf 68727664902236) (lf 53330676293657)) (node (lf 58827831877675) (lf 140202833862815) (lf 3187075) (lf 58827831877675)) (node (lf 105015642742935) (lf 7047258153) (lf 123158187999296) (lf 105015642742935)))) (node (node (node (lf 1677795333) (lf 549473243359494186) (lf 1941613) (lf 138553498501216)) (node (lf 10805780631) (lf 5973270597) (lf 16443547861) (lf 10805780631)) (node (lf 1400995) (lf 136903762026649) (lf 3195139) (lf 1400995)) (node (lf 4228243495) (lf 15504023779) (lf 116558702215196) (lf 4228243495))) (node (node (lf 1433759) (lf 138551351525548) (lf 139104127590605) (lf 1433759)) (node (lf 981871590655615122) (lf 5167947789) (lf 136905574121656) (lf 981871590655615122)) (node (lf 10847144912193109418018) (lf 68725718605853) (lf 3195163) (lf 10847144912193109418018)) (node (lf 3288703017) (lf 1892455) (lf 138549740404776) (lf 3288703017))) (node (node (lf 5570256915) (lf 69823216705567) (lf 7449976881) (lf 5570256915)) (node (lf 1318945) (lf 1728595) (lf 16980599019) (lf 1318945)) (node (lf 12416524455) (lf 123709890928797) (lf 3342667) (lf 12416524455)) (node (lf 12282388643) (lf 57731273498665) (lf 123157516910646) (lf 12282388643))) (node (node (lf 30238247673875) (lf 4362584112) (lf 679987) (lf 30238247673875)) (node (lf 106113677910169) (lf 14564368595) (lf 16980549853) (lf 106113677910169)) (node (lf 129205167038635) (lf 53332690051105) (lf 94568200896536) (lf 129205167038635)) (node (lf 855785096552431766) (lf 8121032745) (lf 1736788) (lf 855785096552431766)))) (node (node (node (lf 2751602697) (lf 9224227823600260169882) (lf 68726792478765) (lf 138553766936676)) (node (lf 119307817394327) (lf 468418346409820168) (lf 8121147447) (lf 119307817394327)) (node (lf 15369314467) (lf 6376104027) (lf 3350935) (lf 15369314467)) (node (lf 16040452267) (lf 15504007331) (lf 126454307012636) (lf 16040452267))) (node (node (lf 2214731789) (lf 35738356244527) (lf 1957999) (lf 2214731789)) (node (lf 50579682598924) (lf 15906513101) (lf 1121530463204868280) (lf 50579682598924)) (node (lf 127005875314855) (lf 68725987057741) (lf 3178785) (lf 127005875314855)) (node (lf 35737416572945) (lf 4353927054535982596166) (lf 116559775957036) (lf 35737416572945))) (node (node (lf 1466515) (lf 106115691372719) (lf 495455339618631728) (lf 1466515)) (node (lf 53330676293663) (lf 1522266157712302098) (lf 17114816731) (lf 53330676293663)) (node (lf 101716168335497) (lf 139103053717661) (lf 3211615) (lf 101716168335497)) (node (lf 1499191) (lf 8121032807) (lf 138550679928886) (lf 1499191))) (node (node (lf 100615582834835) (lf 12953575585) (lf 2007219) (lf 100615582834835)) (node (lf 123705863938193) (lf 6510288981) (lf 572024230805094494) (lf 123705863938193)) (node (lf 59376849494058) (lf 436900847076180000) (lf 116558433779736) (lf 59376849494058)) (node (lf 136902151184567) (lf 136904835899561) (lf 136353669906516) (lf 136902151184567))))) (node (node (node (node (lf 1335443) (lf 136902151184553) (lf 7315742763) (lf 1884262)) (node (lf 1253401) (lf 6778691653) (lf 1859763) (lf 1253401)) (node (lf 123708011454609) (lf 66526426865689) (lf 4686022498755334094910) (lf 123708011454609)) (node (lf 1417357) (lf 1013431976714698912) (lf 136349643374616) (lf 1417357))) (node (node (lf 42334217674757) (lf 16980074669) (lf 8389500973) (lf 139654620758136)) (node (lf 32437673631771) (lf 1794253) (lf 66528373178456) (lf 32437673631771)) (node (lf 1368103) (lf 9224371956933029675162) (lf 3244303) (lf 1368103)) (node (lf 35737416622125) (lf 57181383442500) (lf 105564391079976) (lf 35737416622125))) (node (node (lf 5436219409) (lf 69823350956087) (lf 13503584176538450182190) (lf 5436219409)) (node (lf 6375596055) (lf 6510223437) (lf 8389615675) (lf 6375596055)) (node (lf 1384489) (lf 105181121531399715726917660) (lf 3277119) (lf 1384489)) (node (lf 106114751733905) (lf 1071984270166999206) (lf 136350985551916) (lf 106114751733905))) (node (node (lf 14295441555) (lf 105015911309487) (lf 974947) (lf 14295441555)) (node (lf 53330676293661) (lf 48933972369477) (lf 68727664902236) (lf 53330676293661)) (node (lf 1400875) (lf 1576312652513886238) (lf 3309935) (lf 1400875)) (node (lf 531454995955236886) (lf 7047258153) (lf 138550948364346) (lf 531454995955236886)))) (node (node (node (lf 37384200716293) (lf 1116994424628641944) (lf 16846282987) (lf 125359358771296)) (node (lf 48380189523976) (lf 14228750533) (lf 16712114389) (lf 48380189523976)) (node (lf 2886000675) (lf 8120901657) (lf 140204511576254) (lf 2886000675)) (node (lf 4228259887) (lf 7181475939) (lf 94568469331996) (lf 4228259887))) (node (node (lf 148437157003280) (lf 16980123805) (lf 68726792233005) (lf 148437157003280)) (node (lf 10404368998033204142098) (lf 1679437) (lf 8121024600) (lf 10404368998033204142098)) (node (lf 56628540137507) (lf 53332555816989) (lf 3227927) (lf 56628540137507)) (node (lf 4362477615) (lf 130307766132933) (lf 125355600674856) (lf 4362477615))) (node (node (lf 7674638256168252833928) (lf 34638576148511) (lf 131407344877742) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 123709085556881) (lf 8255266875) (lf 14966579355)) (node (lf 57177356419080) (lf 139103053766813) (lf 3244363) (lf 57177356419080)) (node (lf 3959873587) (lf 7047274597) (lf 105565330604086) (lf 3959873587))) (node (node (lf 14228357266) (lf 7084410014100092207262) (lf 1007699) (lf 14228357266)) (node (lf 53330676293649) (lf 50583239802948) (lf 8389492828) (lf 53330676293649)) (node (lf 58827831861283) (lf 123160269373598) (lf 3219847) (lf 58827831861283)) (node (lf 855785096552530086) (lf 991337) (lf 125357211287616) (lf 855785096552530086)))) (node (node (node (lf 2751537157) (lf 549473243359494170) (lf 7315742821) (lf 139653010145376)) (node (lf 10268893321) (lf 5436399625) (lf 1135043461982748884) (lf 10268893321)) (node (lf 11476983971) (lf 136904298930329) (lf 3227907) (lf 11476983971)) (node (lf 7449600047) (lf 15772459235) (lf 1277980) (lf 7449600047))) (node (node (lf 11678236816) (lf 138550948757660) (lf 139104127590573) (lf 11678236816)) (node (lf 1286173) (lf 7315628109) (lf 136905573990584) (lf 1286173)) (node (lf 100616656707747) (lf 53332555767885) (lf 3244315) (lf 100616656707747)) (node (lf 35737416605713) (lf 61029808365607) (lf 100067101294636) (lf 35737416605713))) (node (node (lf 369322658980085779) (lf 96114251522628260181950494) (lf 7315529777) (lf 369322658980085779)) (node (lf 35736342749213) (lf 6107603027) (lf 16980599003) (lf 35736342749213)) (node (lf 11342766217) (lf 139103322218701) (lf 3227987) (lf 11342766217)) (node (lf 12282388627) (lf 8121032807) (lf 125356540198966) (lf 12282388627))) (node (node (lf 30238650343447) (lf 4362584096) (lf 549504032302579762) (lf 30238650343447)) (node (lf 123705863954585) (lf 14832804051) (lf 1139548161054703836) (lf 123705863954585)) (node (lf 1053937981860438178) (lf 53332555735073) (lf 100065759117336) (lf 1053937981860438178)) (node (lf 855784546461073558) (lf 136904835916005) (lf 123159530176596) (lf 855784546461073558)))) (node (node (node (lf 2751668233) (lf 12953542829) (lf 8389501029) (lf 139653278580836)) (node (lf 12416458905) (lf 468422745127436296) (lf 8523800679) (lf 12416458905)) (node (lf 15369347235) (lf 6241869851) (lf 3178765) (lf 15369347235)) (node (lf 12819226791) (lf 1053968771944571042) (lf 136349911810076) (lf 12819226791))) (node (node (lf 2214731785) (lf 35738356244511) (lf 8523735147) (lf 2214731785)) (node (lf 2214846491) (lf 14832738501) (lf 2056315) (lf 2214846491)) (node (lf 127005875298467) (lf 68725987057693) (lf 3277089) (lf 127005875298467)) (node (lf 4362477609) (lf 4353927054535982596134) (lf 1409068) (lf 4362477609))) (node (node (lf 10403111059) (lf 106115691372703) (lf 60480387940400) (lf 10403111059)) (node (lf 18143888220177) (lf 14698586323) (lf 17114816699) (lf 18143888220177)) (node (lf 15637815465) (lf 139103053652125) (lf 3277151) (lf 15637815465)) (node (lf 34638307581975) (lf 66527500754985) (lf 105565599039546) (lf 34638307581975))) (node (node (lf 100615985504407) (lf 12953526433) (lf 2056419) (lf 100615985504407)) (node (lf 123708011454621) (lf 66526963769429) (lf 572024230805094462) (lf 123708011454621)) (node (lf 59376849494028) (lf 436900847076114464) (lf 1245208) (lf 59376849494028)) (node (lf 101717107875993) (lf 136355080093924) (lf 138552693194836) (lf 101717107875993))))))
set_option maxRecDepth 524288 in
private def p2484648 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1d4304417186c60d9433240b9803e0d9a03ac751091615fc05c82510d9613dc20a80750bd208b42de822f0b2a114c0da824f049a147429381cf02fe05f40148025042605ac0b685550a321c1416d805680eb094424586cb09ee17ac116822f0b7e1054126824f039e06d40bf817d042605ac2cb8023004a190416c807500ad02e624585eb02e21b2c27b822d045e105405c85bd0b2a1cec0da81cf02fe05f4011802502d61c142a984650c86085a05cc48b0d9613dc117822d017216fa229c1b3004605fa05cc1cf0e7610540da817f02fa05ac2cb8023004a02e410b84650e0a154a05cc0b90d8d0d9e1f9815282e317d426684a1039e08b4280854d02521a6c03b807509fe1d4c21f822f0d3e085c190851706ce15742af85350a8a14a4057817103660064011815308a605fa28bc4cd094214040e7821706421a6c03b807509f214ac2c780af0a2e14e4009852901d61c3a295c30106e6038c295475585b20baa3a9c4a10256078a3a8c5e104761d3e0df82748e9b108c37242c7858e1992296c0af0a5a01e23a5c1b104e91af600f86bc8a57024c046801300321d2c19d852b0e36078a3a5c6170e7a14ae095852a8e93157c1b3474784721d161b0850e8a2f073c25084cd0d3e085c280816b0642145a3a1c1690c8114ae0948704852714ac14947418372118a39fc03103911cf625081e28e77073c095816903c6119410a473988920f12384c1af08321992341c51d0ac5104e224839b082515be187857e8adb0c2418785808ad7074c13486828ac3076c0ec80088aaf107c2d74553839607922a6c1cb03c5152626b87088a8315242a0453b8a9214ea299c5490a650a962b082a485bb15ac16e45438ad6150a297c56b0a5d148e2b7854c800b15bc002402f8ada00ba16ec55705b90a962a982a4805f148c01745278a4e00ba392c1ff0e491cde1f986ec8e6b0fbc25746f986a21be215dc35105750f5e24d83d68c63128c318470985be1c2234dc1cf0d35145613485148cd3123433447298e5217d2330c48d0cc11cce13082808a5314a4017451589be144a002c51500091cc61b085128a6f02bc10c4517815e001428b85368e5f0c1c2bf471786520c0c38b43dd89360f7229ec53d005d1cb621e83ca8a7b148c2b6853c8acb112428645298aca14a2395c2ff060e1602394c2ff0c05127624e85d28e4f1a84275472583e207bc03f868c8e4710f427f425d84be097401b4675838e19d2136c26b04da00da390c42709dd1c7e16484628e3b0fc4254471b88d20baa38cc4c109d51c5e255846509d51c5623d86a48e27107c277467783f219da388c33f09d515562aa82a48e1f0c04049470d87ce054a385c12703ed05760f8815d03ed1c261a683268e0f0ce4175470580ee01d432046e9850e1ba2331c1370cc51c0e07183828e030c4425b46cd86161b3237fc41f09d11496292802e8d8b0c2c36243bd871a0ef237cc1050df1191e10486468dfb082c32346fb87c612ba15dc48108f20aea050c48108f2028417c46f9890211e418982bb87160aec17c46f7827a07ba37ac47909691bce16483828de3119c1d3454f8a9e0a92377c0e104ed1bb60df86eb803e054a374c38d07451b9e14382ec8dcb0a1c1f283aa8dc7049c0a646e1860203b404646df88460e9236ec1b104f11b6e14386d9874e11c417646d7847609da36ac33b05fa1b4e14382f08da306e413c46cf847207ba366c0e30d891b2e269860c8d9306fc13c46c7860a1b1600f80928d87080c18b84b68d830a1c1d343dd87ba12b22a8c13703dd146e152851b0aa118e6095824d03c50e5e248847f072e18e427b46bf89da11b623683a48ca703dc32946bd87e60b2414f46bb861e12ba35cc42701f91ade24e84ac8d6b0e94359c46d09d11ac61ea86af825a053205ac489043a0b7c06680b48d5b04b41f0814e8a8f04040e382050501095e01782570a5215942a346ab893212aa354c07f006d1a9e16f82f88d4b04f41e446a3893212a2350c46f05d5141618484ae821713042744109821200c408545038a0a1194281469f899a085234ec3f5095d1a6e250825103c91a6622084588a9b1534152469785fe12aa34ac4d909be18a2349c26903e11a460bd817f080e05ca347c25903e11a3609d80368d1701ac2cf4689865213da160c2c1057e13da25ec31709791a1e26984f68d0b123425c468389be0872340c4c1085613a233fc4c709d519f609b81d503e519ee130850c8cf30e341e883a6897b122c25e4677827609740fa4675838a00da339c34309d919c61f184a88a5b14b429ac56f0a6919be08f80088a8b15bc2a243d787ae12a2336c067001119ae269850a8cd30fdc2594667819e02d2332c02f054a14942b7854c8cc707bc0f980d1010519861fb84b48cbf091c13a465d862a12e232dc0e104f119661b084fc8caf0b7c2444655868613aa329c103006d152e0e5864c8a57152c28ec02f0a3a14aa328c0f9020e00da327c2fb09591936251812d03c5192e07682768c93080c323c315091e12da322c1b104e5190e05480a70c83001401785150ade149228cc0050a2f146428b463f869a18f61ad82ac8c77098413482328c730d2c1ab82ac8c6f00c4019826e8c6b0e341d2463386a613da07ec4c709d103ce07e80f3006d18c60988443077d18be18486028c5b08ec315c1b904e9) (q (ReplayFast.packedGroup 6 0x1fe2147c48d051d1ba61ec86e888eb11bc23a471f87e61c7a03ac14700e9219e26287b4904f0804413441389b6104a39cc39b0e71045e08b81448fd30f6c3f4405980b2028a432c23b0aa5218e08e800890c30f840a647a184761e8242fc0310042217604280a290b70114021845e90b304f41fc485784b2074c0f748558f7607ca429c11b00110fe61fc87c48ea308b42df42a9824216fa147c395078a1d44154840b051d0bce1ca831b078a1d44207840b05e60eca133c1d30276099c0f7485183a61782427c41f0749213609085b68cc7001c331406980d20022425c4df04d21432424c2310b75211e1718488908b108c31a484383ae020a420c597045616fa41fc2c908b1202624688088fd7038c3f5483d80be15aa41dc13b04d607ba331c1d50cc503360eb80cc8aa307542a840cd80b207c202fc05f019920e62608366906f17ac0dc85be906b17a40dc85bc906708842f04831883e18d2040c1d704ba020401b482f8602180a040c08103e103360668082905b0054049482b86d613742874727860a1c9a414c4c10e21209e1fd871509710c9e21882e1886a0ab20e3c2e100b60c9a0e2c205038e071412e8037104b01fc0fa4815866a2052411c44d04c614321bec1ff00fe028a023c18f07060df402380c90a4d18ce2498632904312441d943df89360f7c2544641848a1904196833d0ff1207e261841d09d1190627584ef098a1902380c48f0e01207619c83010e4d1c260e18641884a1c22095c32d067a148a094c12b0252190240dc3310cc9206600f8150902f123c32e468587fa1a1240ac4c509d5204e13a82790f86090c07786648fbb0fdc3ee481187ee1a123f3c1bd0fcd203e26087b2901b1d640fa480b891a0804404c3fd0969201e19c8726900b0804401c3fb0e2a1f5a3d3c3e70f4d200614383aa8fff0ce438c4635879e18d23fec3e702990bce17987bb09111fee124824b0cc91fde20c87f68ff306bc38486650fef130c27447f5888a10fc33247f38472192a3f8c23904ed1a6616483d90d311ba620f86e88fdf0ca427547ed867213ba3f5c33f0705147e0ea813f03ed0a3e14783b2805f00bc28f802a8997070c13c438185920e02264c4c909951fa60df814c8fcf03bc13c47e5837e1f52281c44106ce140c26481708997132c33247e387361222166c4cb09f90b1e16682c68fc3091c32547df88e20ea20c9c19304ad1f761ca87db8e760f223ecc38d07a61b023ebc3fb09691f5616483f308c11f4e135844e8fa3122c25b47cf862212ca3e6c31709651f2e24584b48f9306fc32f464d8396091c32647c781ce09e23e2c39507911f0e12287c181ba09da0cfc19f034214320bbc19b02ed1ef625087bc8caf123c32b4177822e05da3dfc1fd096d1ef60e5824703c91a3e0e9868e8d53049c367434986920dac1c2414183f609740f781f102821aa23ddc1d503ae00223d3c41f0f4d1ee626086fe850b0bf41788773050a19923dbc1fd0ed611f40f847b5866213aa0a1c3f702851ece21384e882870e541e483c5089a050a3d8c1bf0cb51ebe0e782510c991e961fa87a48f5b0d0c38c47ab867213aa3d3c1bf0f4e116a3d4c2d905d902fe11f8277017e085a31cc0c1011d14de0e78638849f073c03b824e88eb11d416c8536835706ac12482748f4f1e7427484ef04f209d426184c5068203640cb86648f4b1aec2be87a3860612ba3d0c1cf0c991e7e12884fe8f3b06f43c9479b84c207c2273c341084a139a3ccc39107491e5e03a85aa8f2b192c2d6479381d209e23c7c01b0125093e12781e480eb01d43c783f50d7615f23c8c22d0b791e3e03a872f8e5e1a720d9c1b302a51e3600c80df01251e2e03881f08f1306d40df85ba8e1708e43854787803203a404947858e5612aa3c1c0e704ed1e063bf85588027004c0a9477f85d60acc17645598a3615641a3477d81b208fc13b477b835608f413a4779860e1aaa3b6c4cd06ca1db2129c4cd04a6111427f407580ea16aa396c1270e591dde20a84f68bcf09043a9454f8b1a06e411885a280eb01d42a786250bba179c2c485ff0eee1cdc2f947778b1207f43bb862904c20a040d280b90b111dde0fe80b9034a0a0411c87530c46198416d861c8eeb150c09a454f8a9e182220bc441093e13f21c7c417071e0e923b9c2d706560baa3b6c2550a01153e2a7857d0eda17a43b8c22d0edf14642de476d8e6e15f23b3c239087a14323b2c65b0b29172e0df87608a9f01d42a7407388a605fc0be8029004a01ca2a7c57f0e6e1d9c2a785cb036a1d922e5c0b90afd153e3b3854f07ee02e40d281b50b7616e42db85c503fa0a0411c82610ea6172a2a7c48b0eda14660da80b880e707340b5816902da153c2aa85190a3a0b64054807300ad1db62dd85b70ed707f425a476985b617ba3b3c22d0bd51d962e182db860a0b6a375c1b10dd51d8e00f870c8ec303b413c475f8492092c293475d81c21d6e120827681a307bc0f980d10eb30164041475781da03842cc4753899a0d9a3a8c3c507920684228473b878a06840a1c11302851c7e0da84230e3d1c3e0cc844e8db70e34360469b86560cdc2aa4643847214342aec43d08b5153612082748a5709043a74517872a118421e83c486cf127c22084fe80eb01d430542db87da1b6a126c38506c2140203ac0750bc1084e00f814a80eb) (ReplayFast.packedGroup 6 0x12d41e68469101217d42d582eb003e06fc0498341066207a206dc155017611a40f080db10120b6e2fa86e70c09036e05d815503c2036c0f5c5f505b616aa06dc0bb02aa0784147860d09ca12d41e680db0dd616aa0f0c7010c05055638880bb03d620240f084b705f60ecc30581550c0d0ece26980ed07021d1c13b42a186520eea0f5c1e1017612dc17d85ab003e0b241d9860683c302ec25a83fb01da1b242d541559062181205dc0bb0402100c23484570dce181c0aa8604817716ac05d84b105b502ee25881eb05420bec05d85d10bf2007c1f681e08963021c0f5820d04e212c43a2473b8c22128c2ea44b183d6050c3884403817617d21ddc4150d0d07ae0f580bb08d2231c0f581fd08061cdc3b441eb83d616aa1d9c3e1053e0eec0a741eb83d60eca0f4c0e901b209d43fb81e887671cdc3a241eb854212c417d80bb0e2211a41ca873b0b520bb414183b3082a07ac44185b483d707f42d38395096210dc21884350b460ab40dc87610b5a20ac0f583c88e770e5415084b105f611a420182ed05060ecc39d841511051cee1ca84b108d20bec1768283076607f439b85f3086e1ce63c480b88a431dd42904403817607f439b85e8854302ec23484b308060a842d485a5094616c437387628543100c043820d054202ec46041e1811e07840a742a184e20a82376c62309461772344c5d1094617ea201c0bb03fa1bb42f485a70ed20a86334874483d319940ca881881b70e8423485f50c160c1426988af0d120baa05dc0bb01b6081c2f540db81761c4423380db0b56007c0f4860507da0e9420f80bb01b61d1425885ab0e22007c0f4860507da053c09383c908fe119c1d284150e72182c31f84f683d31d142d584b105f611941ca81e90a9e0b241f984e9082a0a820f4c74509620e541e487390b560c4417d873b03ba07f40f484030be60b241f984d30542195c17047678c32128c2eb40db81b602ec3a2c5eb03fa1af622b86068577136c15d82ac81b712cc1fb83b5079a02ec388808708ca16ac00f86050dfe036c2d58153036a1af410686c58ea2182a35ec46703ba07f420185ef0be60e9426984150c65100e2f681fd0ba9036e185801f0d8a03ac06d8153035a0a4c35e40bb81761d14100840311961d1410084570c0e05560aa83f88e8b1bb418880bb0e6e22542d646ed89660f3437685aa8c8711843b3827488af128c2e940bb8176115c10084038a9e174c25184028a9f0c44301445781761c4422b84b3079a153c2b1c7370b69153e269856301c21d1420a8643037e153a321c4d30c8609d23a2c4f70c660d743ab456389a609e413b8889037e06e411c86330b4620ac21984390559115e18887370b5902ee138828f010e03b405d81dd0946083420182fb0ac5100e259837f87f6181a05dc0bb01da1c4413c8277037e08e43a284b306fe08042ee84d30616100a1bfc3cd08ce16bc2da84d30a1e0d841d2841508ae13dc194837e8e8b0bec46682010e8a1772466c5b50e8b134c201c745070102ee388828f01da09e413b81bf037206bc05d8201109902ee11c80ed0b6a168c26984370a1e13dc434822704620d84194835b0bc216341bf82ad047e02ec0568403058d232e232876109d213ac20f8425065a175c3e187f88ac70b243e180ef04f206bc28e856307020e0c18e8368912b03b4232827904ee13a42758425065a1fe4064830b07011b4607686d08e230a3c30644a188ca1c42147c499051e1822160c8950b8d0a4617c82c105210a3e250828f0ba51c5611385b6851f127c303828f07f61c5414782010fad0a3e14785aa919311a4463c5a90b5e1b9e18286e6918b0fec259476387f60fdc2d7428f851e1d8c438c8b10c091d8e00f88c5051e051c443860b02a606d43a842a187660a0c15042f3836a054a147c4990c121d8c2f5828f093e13e404388b310e207f4303849507ee0bcc40848b38942174a147c49f051e181a3c8c8bf0f210a3e45988c107ee13e4147484f88ce0f9c42748c58ec617aa461c3390e3523062fa82db85b6181245fc467084622f61f383a49177085c2f048b9893e181a3b1c49f1166181c27c85cb0ec6180c18885f505b6181445bc3f7051d1d8e33487630c0922d63ad85e08ec706fc3b148b389321822354c1bf0ffa1aa43a748b188ca1bfa457c605086e16fa456c3ef0d7519761fd820b0cb922ae10084b89153081c40440ef81de132a453c30f094d229618384aa91470c7c38448a1884a13ba44fc425068a13ba44ec0d504f104d63fe87990269226e1f38899883e1ad244bc0e70d91225611385e09127038c049489180fa07ca0dbc23b0f050576077851c812306dc332401180221a1417d809100e2057239ec1cb048e1cf2447c2fb0955069e29181a7036e1492440c1cf1101223642285be8a3f03140464099827e147c04c81ee88e711cc23381e29117186c20f8624911306fc2d6488787e60f942d748858bae186432685ee879f0f3c1f383db0c310f3e2d783cf0b61220e23284e89103094439e487f867219fa43ec3030d3921e619c887889fb14040cb84fc90f7082418b84ba90f310ac276c4c709d921de18686aa8a6314a4298807a90eb187c12385d690e70cf42774871891e0c443df486f83f607c229ec53d01e121b611285e090d712343b548698d96124c1a684f688eb0b5c23a47f98386))) (q (q (ReplayFast.packedGroup 6 0xa041168199089e0724155803106dd0ba635e820910d61f2c30286a90c150a862b78209031202ec32387d1096e11f423c848d04da1d9c344873b0d521bb2136c26110de19ec0f7850f00fe06841b782ab089d062615083fb0ade191c0c4826c85430a842b78209031212d443d847b078a10f4305860507ca107c41f8602854315bc10486470312122c3eb826d8c0a16ac30085f4831301cc33082090afd0296052860882871a2c2fe40a5814a1af40c4814284d7090c0d7827483130fec039857f04161f2c30588170bea202425d8605062e1aa43014143814a06242b786bd0b5609ac18a85f502861804302426b84d616ac35e869304da182c458860507ee1f12136c3f30d7a13e4233848b0cd2181437882870bea0e9420a868710d218f2135c5eb024e16ac35e81430c0a06fc3fe414b89a61432052c2a10296029210dc74d0bf9052e03985870ada04f410d807d10a6052c2e3421b8ada04f40ff8854829715b41fc861b07ca108c0a54167827a09b401b8487089a0f2a0a5c4670749029615085f10312029430d85090b66029430d84d30296184c10d8616829716cc17480a58b660e8c05285fd02ce052c31241678746184c2b680730b0e134c19981bf094209a413585e10ca6134c19984a104721244232846b042a059c209834b06d61a1c1c3866b082a0b1421e83f308b9104e19384130559128641584b10a1902962d983a30c2602942508624874715b41ca83a289430fcc23443a387e60e8a234c1bf00e611940a98279003a05343a784e90fee065406184250a52199429f881501e10e8e0df814d0e5a1f92174c1bf0f8e186c1f386510b3e01cc2c3806b0bf904fe09f83c8829706fc232865500e6161c3a7827909d2139c3fb84eb0186109c19885c70aaa047c2a087bb001203c403e803f02950a860c484a1040201cc232857f05420c5c34287d10c0a1bfc30542a180e615fc100860310161bf430285f50dd61aa430587cb079a0a1c354860b091611a423382e905420e8a136c26d0e49128625080730afe080c18b8649096e12ec2fa848d079a1c2a314c3170fa112860c485eb0c0618a4305860308d212842fa86eb0e0d128630180730afe128417946298c5216aa385c6510c091bae17e85f48c53134c0df83f30592190a0c4c1890c511aa619c8469050e0bf41744629916618320c4c1890c521822352c317040212da328c2870de118ee3ff85888c53080440180ba83130624304414b84ea1c2c0a5461f80ca002230bc5fd0c03119c31d458b8bc2142e073875a8583039c13c875b03620b020c4c1890c52142c2b783170176182c40888708a17062403986290fa20c5c2bf4189831215bc32484650b16185a0c4c48b0c5212d40c480bb0cc219241e684670a16187c36086008c5301cc101857e8c2f180430b87ab0c5118ee14383ed074d162e30586030ffe17d22b7c0730afd142e2d585eb0c0a14ac42886a889f709e407382f380d6165a0c4c0730ae616042c5857b037e1f5427d874e817722e43064073817615b4039849d05e501ce0c48073027a021c1fc86050ade1bea0c4c18900e604f405d807307f2186c284c8b10c490626456818883ef105421c883708b5062605d871100e604f40c485fd017611a437383f90c35062605d81f709a601cc09e83530c66194413583f90d26142c28486a5031218ea352c23101e610ec15e83868a171a4c26986330796142c1ce836b055a10e4034863a8d2711241cd83ca8ca3134c319841508ce20ac193861b07ca0e920fbc0bb03ee15b6304849b0c0d115e24386a483ef01cc04382f3093a15b442c81f686a307e43dd81ee83ef1bec30240db84d2074c0fb40738b5601cc06d884f0c090b6e26d845681b71c4416d84dd09b60bcc03980db055a194438b83508ca30bcc38882db09ba136c2408479010e1e9424a86eb05f10d461a885f485b70bcc16d80db0e22021c397865104c21272328c49b0a1e143430386930bea0db422686510dd70bec34e46518ca21b7e1a8838b059e00da039c0db05b601cc305828f8c0a22fc3a8407380e61c44147860b0d930ccc349c49b093a181c130867b105612c622482ac866712441ab84b0851f134c305407381760a3c3138625014a17f4117859f060a02ec147862709221c6c19483330d0e105421b82230b8e17840da807281b7036c1794495851a0ab21adc49506b612c621a868688af112433d42f38176182216dc5ab05b60c3c1794403827e00221ddc1d30d250bce34e82db817617c439b85b28437119c319841511790296269846508d618cc193882b06d6152411c80a5043622ea0aac4df03a6122206dc0870ada1a7205dc0bb091a122c438860a817702ec25b828f02aa0b6c30680db0bd61af40f085f504c20bec23486e70c0a20242d5801f011e01c40f881f509060eea16dc0bb096a0fec33082db05e6230446442f38176055433087010c1e22c430a42db8176055425a83fb0cc2036c25b84690c0a153c37385a90f2217a20aac0bb02aa119430582db0b56202437f860485b7036c2f580bb096e0bec25a83cd003e224c2cb822b05e616fa0aac0bb096a0f3416d880902aa119c302822d0dbe16fa1ddc1d50767067c0a242db82aa02ec25b82fb0b56007c44981e9845e165a0aac5eb01b702ec234815503c20b6c05d84b702aa036c30581e105f6) (ReplayFast.packedGroup 6 0xd1c1af86150322091c2ea82410bc2074c11c82b701d21e7413c85ad008208043c5808a856f1c641a185990662042c15b82410bc209241258665103e0e920c8c4c109fe09dc13a810b0e32064407480d90a4a0adc20283310a450d7e02380e7068e2074076875b0bc2192c11c82470bba074c1af85b5040207c403886e086bf092c123881d06020fe42d0831906be1b821fcc81d01da1b742e4875b10d90d26260827901d21c6427387f710350d1e021863b0b01039e07385f7008615f407688b5044e08a441a876481cf010c07383470b010c7e17d882c85b31474294855b0a7202bc18f82ea815f0b5c16c80ae868f0d1c11382310bc609041a443478b8206e402985e10452196c2cc431f8efe0c7c1a343498eae09da073c0e701da1d6c2f08349044e08a41258247060203bc36886e10ebe163c1afc52f06760fe21a4c64b01cd0c261b287f481cf010c1a482410bc208a42b880e706760c221a4c349008608c411385710a1615e21a7c35f069e0ab21a4c043061b18ac2ba40478086011c2be85f710ee17f2023c04700860c343c28612861b18ec40e830109561892023c043061a161c30985fd01da1d6c2f08047067608a42cf404780860c342c386130bfa0c0407683490c9609e43708247008e14bc1fcc75500f50c36021830d0f0a17da186c043061a12aa150c2b305410c36186872b0af9069e3e181a710250fd621584ee8087010c30643df825a1fa2094c01d02510c96123873d0e5a13fa021c0430c05014e0dc854c808717ac029806b064a010a029c5f507f217ac02182470f06010c043805287a30f9421182c90e81014e02982ff0bc10ef634b85f086430f441de4053899a072c12387bd042e1db42808053064214b2021c0430ba50f161058684864b091c3c1859686130bf437942e9844a16da09ac3e70846211409a415d81ba0572150c2b707550a3e022853c8257091c12085cc80cb04ac29240438c1a0ba40218065104e0a3c0ff86850c1e1844150888d0583046c33642a18bee209c0ff86850c1e1f64308428f808607fc03282e90d0a0a3c150807d05810a860ff867d0cd90a3e02181ff00ca0ba41508685051e1812150c2e9008601940ff868505410b063038853086d0a86303861f023610da136c227106d0196136860880870b042f682a10c2a16b4032820305d20c24408860f096e123c2fb8325010e02dc34085c1044a010c2f143258f5a1662184c2c10c220194184848d091e183c3ec85f68613019410182e9096d0b06032864905810bfe1148596858317d41fc82a180ca080c17487d0851f119c2fa426d8c5e1aaa032c0650c261c742d6406580ca17c418484ab0be1026619282e280cb0bfc2d9806500d60a3a032c2ff0bfa0fd417f85b304da1884160859f00ca1eec004809904721d2c2e3822505410bfe0e2826d0b620bfc2d4806b00ce163400480e703aa1fc404c426d84da184c1ef85ac863306ac1d98277078a09e2136c46508d209b418c83df0b5509b6234806b08d611a4035826d0b55121e11385be88d7182c414859685ff0bfc35544698c121ca435544658b4e0f7c2f843198bc2090403587830b3d0ba6306860306320ba40ff809b0cfa187c2cb846910521192234c3fd0c0a12941f884678daa165a232c7cb0c1510de446860486330c6444783f088271a340fa431985ca0c62174c5eb0c06223c174860d07e20fe63ff860a87eb1ffc31242e98c1a16ac17485970b1609b6113826c87e3182418a85f4833708c42df41178336045a1f6c2250b790fae11485de807f00fc29e4043899a07343ad877b017e14f4120804304e909b62cb826d0b7d0f160de875e8767035c0728526874b08942e043a3837a00740a9434984961f02174c229054314ac2f0428f8b3e20a4160862484db039c36e41f787da059e21586b4827f13543f140a5873a04fa039c0a5094a15b4052849d051e0ba4039857f03ee0984136854700fe059a0fbc28f027a0fe430281f71162182a0fbc0a507de07dc3d185f483ef0ba415084d3014a0a3c09e80730afe0fe41f786930626124c1a986330522121416f83cb055a10f40fb428f851e16aa150c0a50542127216dc3e90a090a8614780a50b56216430283e306910a3e147849d01490a3e15082e904c201cc1d1828f105615fc16d84650c160ab41d285f50caa1ecc42043a5820a098418986f91046143c1b686de851f0a841d180a505d2134c364828e874702941f883498c5e12ba150c2a10bd60e8c1a4860b014a0dcc1fa846886930e8c05283490bea0e9430283eb0ca10e9617484d3066602941f881bf05d209e432180d5058a1d3c1c4823906d60624156434987460ba426980a508ce18cc20a83490c0a0fac1d2434987460ba42698633066610dc21882ad106e22741a443a3874617ac2fa856f037e13ec30143a390fa0292174c0a509321832150c2fb0d3a0292136c1ff027a07d20e2c3090d39062626d8564805310a4014817e814b0294304415b827a07140b240bb820203d401b40a5814a062405d856f04da1af41048317096e123423e810510f6098439981ef02b61002136c0a505420bec301826d0c1615bc32388c30be909b615081890ade180c05d86470bea1af417483cd0412119c269826d03aa0e8c360860487470984269850f0296082440483a3013a0ecc0fa43a384c2)) (q (ReplayFast.packedGroup 6 0x13341a383670bb1039e24084d509ae039a002c1ab0216027c0de85e1000a14ac3ca400580e60014266852b0b520c441a9824c837b1d3c14c41ab813e042c12085e1032308a42cb8249090d04d61968133885e10742aa410b8c12182c09a809f021604cc40586030fc2174a099c10b013e16ac2e5860282170c9409a810b062219a2085c135091a0c94188810b07fa22ac09988390c0d04ce123819082170c9409a83110cd2042c41c874f0b61042e04f810b0266203c2df410b821616c43d8859c821716ac260879d0216109420c87fb0e320c7420b41358c161ee43024133848221b2095c01f0d5a174a05ac0b700d9027e0218608812306f4045407587aa1b6a021c4f904e215fc18c809f078a027c192827109f215fc18c80b5008601d433485b080eb09c427c83190cd2094a021c07309f209c4021820300ea0244099880f0b8902d62bf832500e613e41388043016a16ac22081bf07b614ac2f084d905aa18ca05ac60b0b5615fc192809f016a11043e483db0e9e203c09585b705960ada05ac4f904e2123c18c8203016a205a099c0670cdd039e24a82f8816b0ed4260874f0a56203c11c85e103a607c40f7807d022e16fc19887ef05f201ac14683ad016a138427182ac813f09c427c857f06320a1404f861d01ce16bc10587d081cf027c2bf832509f2192443a874e813f0a142bf8325013e01cc27c82710086039c10586290c46211416085c8813f15fc192828500e613e413880430632192409a85b50b4a0d4c12386290356089c2f084cd00d6027c3ad858d070a04cc1b084fc868f13341238073049b1d6c06a824c8253005c09441358a5617840df865f0bba08a42c88227026a16da142c57f064a0a143dc880f0582170a142c57f064a1ee42d783470c3206fc142865f0bad0a16101874f0472090414285e0868f16bc247827109f20c641da816f11090cc62428481044a02d2192c073000a17d218cc31700e6010a165c1bf021610642128461102a0b2c3fd40998aea08942bc406380c60262071c07301c504ce1d985430bce073c266813311010a461f786a280230804008415b83f2056a01dc4930521002e01d800a861b01cc43241c380e6154a075c0730e39039e247865c81cb18ac2e340e380a60014304408b81ca09e2029c3ef0951011e2378046800b001407184f905ca22dc303400581d6038c0908005048e18ac2df4005800a03ac07183fd0116048440580e7038616dc02981b90bc208a432d8590838715dc2f382470bc2089c18640e7841612f2045c08b01ce182a045c0eb0116082c10085890aee091c41c4191901e2132045c0e301d60014045857e81c7181407187d903220c1414383e50db1064600280eb0916181c2bf83fb0f99038e0e1847d08f603ac18c861d0982038c0738619064a0fec100813d03de0cc41e340e7832220e2071c4c108f603ac002858301ce18640718325864a175a073c5e701ce1782198c2390e450c26418860a838703ac18c861d0612064441c8619100a070c2eb4309898203ac0028583062e082c184861906ce03ac00284f90d4a21d218cc7b90c150c261fd84b881d703ac2d542998452089c125c58d0b4609260dc865a835718ac2d141358362197c0d583190a8604d2075c737000a03ac24584f905ca0cc445b8299062e1b0c1f987c90bb211042f385e10452164411385b70e96092c12481bf000a09e422d846101aa039421482c5099219641c4429985ca13e400288b7061216141f981bf091611042f385e103a60a6416ac41508b50a6626c83f3037e0e5c27b848906520b5417582ef05321182198c33109161b0c0df865f0bae14ac2f0874d0e290cc62c1852b0bc21d341138574861315dc3268584856f08942c8416f840612da075c0eb02de158a075c16f0b6a03ac2c4874f0472090412385e1056e1772163c07d001105be260816f0322042c27f845504e904ce10a810f026505be26080eb000a05bc2b982c70216155c04882030b4a13fc22a865e858f08e412082470bc2169415bc203050b074c0f881ef00fa100a0b7c3f3000a0dcc1d1816e84ab0d04450416f8f5a05ba0c8c4c1049606443da87090215070e26084e7048e197c135827709d61fdc0e180d91035094e3e485d883230924125834881d703ac2da85b1101e168c2f385e10f5a08942c640eb81d6182a0b7c1bf03561d3c13c824b0a7903ae0df854d0bc2042c21385bf0f5a08942cb40e78216109c2e187ad044a166a071c317104d024618b881081170c5c3424075862e1f44408862280b7016c10e400589f20b941388004808f1e04350400b801600ba002c043008e15ec2f685e90602001440385f2800b022c02385ed0bd2001419d8593012201d42d382290bbe09442e7880b0bde1b94211884880eb010c023857b0bd217b4002833b0b260ca4272822900ea03543634091877a17b2002c0470bda022c02185e90af60c0404880b707d60c043aa82f105d6094c12a82c905120e0c0758525050a14d4002816f08e902462c980e30de5022e02385e90bda010c2bd80910676164c19b83010ee60fac266850101160dd43c7409186021dcc175846f0a0213fc1b28445087e0b1c1c180eb0509022e27f83090a01011e02180e7008e15f42fb85ff0c9609042f0824904961d8441487190b2a0cf419683ed103e0242023c0e7008e) (ReplayFast.packedGroup 6 0x3b413c867f067a0cb43be87f8809f182410087010bc201a43ab80f30b310046304818900360804380804704e2021c26f81d304d2099c1dd86f70aa2089402f81090eae15ac0ba8181030a113c28a80d3006e0dbc153865705a20e7c008804e8037174c05e801b0bc21b5c0768602817b006c2f086090312123c18884b3079a0ff405e85dd1132175a05ec23b061a01dc070860a803703540c48609017a0c4417d85d30eae024c2cb860b0c06006c377864104f102f606a804702c21d5c3018121017a16442ee85d7067e1c4a05ec2770b2e02f430541618312182424784b302c21c02079c0f304ed02f619f8279031e03bc12280bd0fee13bc40a82b90cc9016e0ed805a831301042fa414b861603b404986f3065e0a12079c23f0cfe09e41a283350ff103a626386fe81c30734263867f042e09d445184e881b3048430d40d5844a011a065c33f09dd011e065824b008e09242df40478c12032c020858f0da216542c78599091e0c4402388c507fa1674422859a8197010406580d901aa03842d485a306ba0494269848b09ee01042d4835b08620ab416f80f30622011c1d782f881c3122c26980410402202c3e583cd01c216f41ae870109ee170420a82c908b210f43f9814a81c3122c3eb804101c21c04368860f108a1842070c5f9108a17ea06ac0d5010e010406580d90b46080407485bc81ab036407080d501e71b442d640d5837201042d48311008e0d541e6827901e6035426e82ba81e706e413a827904720354286838b087a0b1423040e181b2032c070880b084e108c30e40e1819603640708201010e03a6331806881c303640658041101617e402088050c6a17ea06cc0cb0b66171c070818b0c36068c02085fd06ba134c05b84f90c6608a420a85e1037218d40bf817d0c4205b40b480f301b203a428e8569088e0f941d5845d05620a2c01740f3816e09cc11c823f0a1a143c4158189089a0db415680f3006e0abc15e8039005e0c7c1c5418b808217f40c581a283230f64231418b89a618cc193843106d620ac42c87d30cd5038606580e10c3609c411a86250422171c21581dd09f2062c0be8279032609d20c5c1b90b8d038607085b2819716fc02080cb0c12122c0c585a50322175c36885d10baa0c4442288c50bb1064602085d107fa011c0dc87610ba9062e06582290c5a1782072c63705a5032e06580e50da216da072c0cb01da09dc07285c901961d84077864081cb1b44065c04104e2021c07280cb0b7e180c02085f5091e0c4402388c507fa1814422860681cb16cc31285c701ca109c1f286b481cb186c070c04101ca17f2065c5a90b5a08343804047891e1f3a020c1bd0c1a01cc45280410c12011c245860a811b03f42f040418c120104023848d0c0a1e9c2d5828d011320143034041808209042e94047808e0384126404780820224023864b0b31011e04680cb0452022427282e5010e062c2f08253046220bc020804701da16fc32285aa808f01042e085ad0f0e191406c8046831702240c582128113165c0658073011a08a41188191114a18241b9808d09ca010413885bf106e09cc06c80e9008e0bec04487d1096608041e681530b55011e0e68047042a085c0b482d88323010431585b8808f133c2688046819702342cb80cb008206420d1c6d10c25032e138835904521a1c20a82cb06660b041b5882b0cd618dc0d182d304de032c1c342cb8dca1812160c33308620ab2136c1cb039a1732046c60b008209dc13a80d9011909060e1807704d60902126c04104ed091e13481ee83170c1c1808612811b095443387f8808306f430681bd049a08e416086cb0a1e052c245818b05ca021c16a826d0082035407080ed0c06165c1b683590d0e1e5c20582468083093413685e1047e08f416a8239058202341808040811b07740a581bd0d96143c138860310560db4182848b011a0ba415682cb0b7e0d5c21c86868597122c0bc82cb055a102c27b835904650ba6205844b09ee00dc19480390eaa14c216ac26d0bc208ec2e9426d858209b407082fe85970ccc3a6860484db09e4160827104d9093610983070c11084e39a86088083024c12682790082084a142c38100360a12160c18b0c15084e07681bd04250ade21e8730850b1a0c1b4425384020c6c3e84247900a0a14227419d8822067422741198232001c42342138a52157c3b983690701062e0c581bd0c1907c614387df0dcd064e06c80e90325062e03988a50316137c0f885e08317091c11c86090a1a062c40285ab037e094c0ca82128317091c1728607051a16ac3d382530c0a062c11e848d089e178414cc411081a15ac0318154851b202c3748604850b00cc100883b1086104a129c1bf04f20364120424d8186147a123c24703e308f411f867f10ce0d043fb81f0848f091c2e98243048a095426284c3049a1992123c5e1048e19542c884e9084e0ba2126c0e90995091e12182450fee095443384e90cca1c243c9424190ce1fdc12a81f18cca1fe43c941e58646199a0dec779013d06ae0e8816b0d3d04be04f83e90d46027a085c1e303ca04c4097870481cb0474034409f83561784120809f000a042c3ae859f046203920d5c10b013e001411382290b8e09242cf40058356027c00281918c96180a002c325000a06ac085848b013e0c443e88201118a06442f083530622)))) (q (q (ReplayFast.packedGroup 6 0x55c010825d03e9005e33b80bb00ba005c2fa405d84c20ccc0af87b6802f07fc34785e10cfa183430f8597099a0cec00380870012183402e83d9002d00ce0ff828106fa19d2003c0070042058c1538140800f048408080310066056c1bf83cd052604f40ff87bb057607cc130807d029e046c129818908a20aac205840f06e2048c07680c1000d03b624980ed027d048e17181d5092e048c27a8180824701cc253812283030bec375832e829f04f40ff81338f760b1c0f941238c3617f43a685c682431eec0a0410d8c3a179435c85c28207040c07b803681cf146c3a440c183f204f442b40b986061bea057c493062213da054c13310e50286192831b0559024e18d84f680ef08fc3e0407181f2041c01b406d8d660ea2028c30d0975001e0358236800b1244272847f097e136426a84d70d9600142788291094a027c2f08007024222a41fe82ad0bd216ec41087cb039a0abc1418201041612cc2e7857b05f608cc12881c3016e01dc10a821705da0bc40b682d7015e156429d869a800f0a4425286cb013e001400385a90bd201441a3824c80a3001414884a50d96027c2f486f5041208b43b7857c800f0a4425286cb013e13c4269847f0922001c03885a700a2208425984b505060c64106857b03ba039c05c81ad0125014614884a50d96027c08f800900a20fcc26c85e109aa135c15684f1092209341d8806d030e0b0c16281a30af6007c18280b90d8e023c0a7818d038203040c7829e80db135426b82ad094a027c26c85e1069e0c6c2c9806d034615ea038c22d000d007618684b6802f01cc175857f08e2082422083bf03020d9c09386cf0ba5001e00380090b56044c14886cb09b2178425f8483002e129404f85bb003a15d400f8305011e01c405081fd03e502862db87af0569005e26a84d7055a005c050401d841208443d782e0802f13c400282910d9608bc089810d09b2178425f848308fe12442728017068209341048821057e048a00bc7af05c20f840e681b50172054c2b88577003a005c0fe81ef047202a2170c2090ba607bc11c836681430a4425286cb013e13642f084d309221e2405c857b06320284139412384fe1e5a003c00702450a4630482910d9508c613f83288347134c18c80a081cf039c2bd859304621ce2073c22f045a15c428c858e81431ebc0b784b70412173a049c305003e1e343d4809280db0c1416481a2806b00d439f40058142039c36584a5000a01b42f540e789aa135c24a847f01ce13c441040e787fa028626a863f0922039c17d86090d561b2a036c34909aa135c24a82e1014201b21a4c22f09aa135c24a82e101420f34248863f01ce0bec03984ad0b3d01b605b806d09aa135c24a82e1079a0d22036c491062201b418980e686931414304406d845a01b409140a187fa093405085ab06921b340f4434989220c442a780e6868f0d1c3b885a8868f17d4050c0a101e7191c2bf40a181e6135426b849505c20f3436584d90906124411684f301ce028417d809b0246044c0f984af0bb617843d785b281e7135426b849505c20f342c3863f01e612ba170c4d709aa11fc17088208353110c0d48460868b03e401b4341849a12d2085c4a302150cce0fe873286630dcc1b7432f870a180a194c38b0c05040e0818602820f041c30140f781ee180a07cc0f90c050c961a58602820b041430142cf859e180a18fc36d0c050c761b5860286370d5c30140fb81f6180a18bc3590c050c4e189860286230d4c301430d862e180a07fc0ff0c05024e049808f018214c216cc77b05b2022a180c3430da50be603e83ba83af075c44841d383a6091a17bc73700210ba61a184ee835706ac05442e58cea0a0216fc0bb0145075612981d509110b6611f80d704ed0b5624884310d0d06060398180857707fc15d42d1825a218215cc22704220934101820b05710a2e103828a859706d435742c1876a1c3a0cec3b5033906260c4860685771bdc30342b98fb6181a15ac7dd0c0d04fe09f860685630ed42b642a788ae181a052c0a50c0d056e0ad8606852721643034117876a045a146c3b5079d0a2e3eb86068283050430342858a2e181a139c6690c0d04e609c860684df113430342678892181a129c39d0c0d04f609e8606849b0fdc3034145876a0512125c3b5089d09261e5860684830f2430342358736181a113c3950c0d084e1da83fe8423198430341e583ca15aa029c07300a5079e105880880cb08fc11e80650cfd078e10580d483b701cc25341bd82da05f2009c1b5002506be018804910b9068e19d8702826b13ac09a84e883270f0c200418f852604b429840c5867e1c82054c4cd042e1a7c05380a90e8501e60f381e3018a01e20c5c21f0bc1022e3fb8815113e19943fc808a8313044c1e54185885a05fc15a83aa830313343cf4175838206b4332416189c21222036c00700d9052e061803e8213116c2318443051d03ce24882fb0606039c2be40ed85ee13da070c3cd00e612a206ac3150fa1031e20f80c681a701cc33840c787c61ad205ec2a7055610ea027c1b50ff9011e1f486ba8037031c0e140118b56182400884f9008e0624118801b04021c0411385e10eae180c0278596803700440238231044e17842e9801b0b2d013e13c81af0efa052a00dc23b0ddd00462d581890036004430586090402021c33185e1009e) (q (ReplayFast.packedGroup 6 0xb42f082d90b2e073426387b300760fcc0df807300b617d401fc0bf0ef609e401f828f02a211841dc83b7053a047c14f405b820201a2016c00d094a010c306803b04e2015400883f3037e00c42c4805b005a109c2fa81e1041a1574425405b801a1294021860d007609c402a801107e600c42c4848d00ca017c2a7805a80bf00340df80430c1a017c2bb80ad025a152c13c8151048a022c0a54065891a089c139854f056a0554031813d0ad50156006803b006212341fe84b30a9e17d401682a880770034018858900aa0254032803b0bea003413880430c1a046c24684df00d2029c17a84b9023a044c08a80790419019602a800d0062162425280430c1a0ff4032801080ab0034138811b015201dc2f0800d007600c42c482c907e606fc02a808080ef0034091403b801a00c42c48271005a046c43f8098806300342bf81e70b5600c40bb82b9037e0b442e940318062225c2cb4031801a010c30680310bea134c114819b0bc206e43a58077007500c600680430c1a02ac018819b004e036e2cb889701b500c60068043091a00c400680430c1a03741ad82d50559037600680430c1a02ac0dc835d0f8e165a06dc1e70b5500c64348031062a15fa055c4d3091a02bc2a78031030501e641e80da80b7137c24784b7041a02a4134884b0a1e067402d81e4801b22b4006402f863a1832013c57f004e0c3c39a80278afe003604f80dc800702dc09f40018c5608ec2fa80ef0002090c12280ef03721f1c13c851d0a4a05242a286910006009c00682f105de0de416b80ab034d000e29285450d2205ac01782a302e5000612182450a4e14bc0e581b90f8e01cc0208001000605ac087807882d705f40bd8429005d052634d83770157106c22f840902f901de03b80ef037209d411e851d06560cdc34d841b0155037617b860c80bf137c425819d053215ac125805f033e036a055c27901ba1f9c3bd81bd0cc9015e055805682230e440b581d10f3204440a4817c82b3074c0ac856a806705b40194183864e02ba036c20705c900f627283a10be2222c07e85e1030618ac0dc83f50f6601b4122824304f2131426182b3007a19920c1c5f1026b02a40c140f1826a2102071c3070be9037e06f878e808b229c2bf4033842a085c0b48032805b00b42c4403d807a05fa016c1b904ea09e4061842701c61fdc277825510ce0ba428d82a5067214fc2b380f1005a216c0228191088d00ee11c803a831b054c2da405980b206ba0c5c48b01f70a2c2d540c9861a032425d40ed81f6165a010c02101d906264198596830f122c24785fe806312cc1d780308307165c06bc26b0116035c122827683030d0c3934109848a04220bcc2210b2d05de245805c82cb0c343e8416381b219fc2f0416186861afa014c1b50051057e0cd859681ff03fc2cb415d86721c82052c2ab05c602920adc42b03e1015626381cd00e601dc3bd87e70cfe03f4293851d067a0cb42aa8393080e11dc02a82188237046c2b840bd82f202f201ac179006905660bc817682af10cc2df414f82f210ea0a2c1790391050621c85be824b05e4092413f82f208da09ec1830b7d04de00c81b2826b0d0c17840c9879a1b6c1bf401b8192006a099c5330aa904c60d0814482470aa42b941218e9a15f208fc2e708ed046e08d85730af61f1c0dc82a88237225c2bd410d8c3a0ff42da410389360c82080c11f0b7d02a611285be80cb01940d88275032e1f52032c1b10fce01940e2809e80cb09d413c80dd02ba207c0328257026a1314054881281db016442f4011802215ca041c2070d0901860f78061010503860c585be81b3087c2df405580aa0b72068c22d1119033e1b182cc819b040c19440c18012176a05dc323019e0cc2056c6310262090c23940a78732076424440a5846a0582040c24d050901fe247854f096501f6247806f8a9e1efa01dc2fd05921f5415b837a80630d343534025862200ea011c0250046073c0d540098b6601bc03e807f001200c43ac81f9010100262d9807d014e04dc09d81f9001102063dd879a80ff16cc03f807d014a189411680810b8e211430d81f9019a218a052c627014a087c06040a5815a178200ac0a5068a0a02007c289002a003a056c627099a1ae437f80d90b8d029e2d9807d00fe02041a840a5820e0a02040c2590102178204bc4410a0d025635c85e0810308e413087530c4d0026040800880fb01bc03e858680ff01bc2c3807f00fb01f42f8407f8b6601bc0fc813d0f76034203ec09f0022189a037c0170b6500ce05680a70cc9005e00b80e10065005e019860906fe005c302888d023607fc004815903ad0176186816e8067005c30281ff00660e341e983d70c12205c36085f4806707fc09e80a50265005e14983d703ce1822003c007012e0172003c07d03fe01bc33a8165002e129400380ed00fe0b1c019407f85f601f40ff806f0cea05941e68017000e126c253407d80fa04dc163407d83fe04ec05d80a305f6005c1ee800680df097c412403383fe19dc16f4017802e01f44318033000e0fc43ec86048067005c0378095006501be04b8016806707fc00b807f0cea00cc12c81ed02ca005c03e800703fe040437e8685096e01bc245822b06120432080c00901db0474109401783fe19dc05d805d002e028a060c80f0b8d005e30482fb062a005c186405d83fe) (ReplayFast.packedGroup 6 0x15fc1f78009020e00bc2e9802505f61ada019c6050bc216cc1f9826d005100be00b86cb001218140178207007e09ec13f8033015e0c4405e860900b3211437d805705f60ab415e83288067002401782050afe081c02c402f802e1b2c004802f03fa07ec059857f007e09fc0198059015e102c0a782bd06520bec06a81db0a3216ca02cc60900ab0fbc03980e3095900ce0048017008600cc02b80a080670a3415888a70c1100be00b86cb006601dc01f803300aa15fc10780118012005c30286cb00d600bc032884500ae016c156803706360b3c00881ea80ab005c01986cb00ee181400b800900661b2c035802f00ca014403983ef020a00fc422805700b6028401b82ad059e193c19440518012041400b802d007e1b2c30285b30bb606d4358805700ee01ac0508065005e016c1568037059e0ca4189821a807f005c3a88008802f182c00b80d30c0900ce13d8008802f005c302800900661824103805100860184054808900d20a0401f82c080a3081c20f80b700a201a403b8479097e00fc14582c1050203fc33985f480a3015402c800300a2018c03a405980a202dc420815b0be90146103805d020e02dc036805100b215fa028c841108a0dfc0288120806700240198605002e182405b874d0be900ce00480170c0a00cc03ac609016e17d414380f080670024019801700c7182405b83050be900ce03280170012181401980630092041403c40638012005c032806300ba00cc302807500f3161c05b812080eb041c010830d0c1101b608382fb0afe0086102802080c7010c030804880b30084189830d060217f2019c605083e00cc00440498cea01b414082050b0d00ce2bf860910821bf402485f48053108c2368215005200ca00bc0170c15015e01f806300d5005e00b80c70c09009e05c85a88033017405840178c12182c01380170b56181403f83cd02ce002403e85d30c0a002400c80f30011009e30580170c0a009c2d54049868602aa00cc07307ce107c35f838f0542036419a85e10a4614dc127852502ea0064386402787ce107c0b085f4802f005c30280270b6607dc312404182f20232013c009004e005c323857f0a3216aa01ec05b00d5009e00b8605004e00c63a685fe804f181406a85f508562002012c04900b1005e420800980e600243388604801317ac0138009002e17ac0188605108a005c00483110626015c2f580310d9602bc01284850cda04e404b8249029e016c15e80cc80631b2c057815f090e055c0a08027055a00bc03a85488013021c00b8057028e18140188009007900c62478030802f015c2f585f5008215fc00b860500ae17ac2fa8079010201042bf86090123122c01840798bd6015c30280790bea01042bf40798bea005c03c8081893a19c203cc03d00a20f3403c403d807a1892028c20b00a101e644c86250416032201ec03d0bb501d6188831300ce020202bc5ab0bd6009c07585eb0c0a0f9c03a80a700f206fc02b809b0c920244312409b837e1774048c6cb015e10543a7809b08b5015e0df83df039609d41218245029a054c1c780910a3a077c2b4844708b61184210829b074e11c43328057025101d62fa8605113601d405dc87d0be901d62f5860507e6182c30486cb091606fc0a68075024e025c05087770dc9029e44d860480f301e4043c0270bd501e603c80d7014d01e605d80ed01b6021c2da85b30d9601e4245830d02ee0ca427b82ff057a053c20580e500d5036e05d808702be16d2043c5eb0c0a0f9c04381bf02a605343a78279032a052a06bc0b90c0903561f28604817f2264302409b8472026a05dc605083e221c35a4061808607e400380f900e204ec0308676816f081c0f04081865e03dc04040b3808601aa058c06b0502016c0a240ad80860a02055c4ed01c1017602f805d006d02a60218076814f0bcc2fa40a58406035204dc43d00d50266182801f0c721b1a04bc23500c60922045c6d502bd020605b80b280f30c5c2cb40778a1e1832035c50d0c1901a6288860c80cb0c7c306406384ce183202fc2650c190176131860c80b709bc306405584b61832021c2610c1900fe26d860c8077127c04b403184160072016c20902c900460f0854f04610006008802d01b6004400680430c1a00ec0008203077600c404d83c480630034021860d002200b401d80010152080c17c8561048e09a42468031062a00fc11380a502aa018c0ac403f89be045c10e80b101760464098851280630044000848d02dd0006008806b007600c401680a90bea00040ae85dc807700c430585e1007600b443f85f4807701ac008402d807600b4008830d04e6123400680430c1a017418684b3079a137c0df800d00861834039874f0472143421e84610ba604b41e0829702a100ee2468011061a12cc1e68273003a082c02e8031074204342d2803b084e06e4006827901ae0424315403b8022123400e820b00ba169418684b3074200c40868135005b1234008830d09660f34139801d0416017401883a1005a01ac2cb803b021a035c2d2403b891a0044186805d003a082c018827309660f34016806b0b2e17841ef82d90bb900b62f085f5005a17743d085b4805b16ac2f0826d098e003403981bf0caa00fa008c00d094a010c3068055002206fc1f9802d049a089c3718240805b129400680430c1a015400880310b12))) (q (q (ReplayFast.packedGroup 5 0x32005c00910820032004c009000e0b6c3024009800e006400480110016004c06286cd0b11004e302800d000e191c36a80c50bfd004600c800900161894003833f0c0a10ac1f986be8017006430283e7036a108c3658009000e114c00585e1039a00a411c806b087a0b2422e400b84460032004c00d0312181400480190022008407483e7036a108c0a380730b1204440bf817d030a06340278013026e05a4005802b049e1482010c0110c0a0034010864702f2178421180fd00610086006818900221894302800710f2050a00cc605003200842da80258846009a010c0210032002400680070c0a009414586d5018a061a012c007018a1892010c0190c0a003401280210b69009e30280d50d6900963028009001a009414581790bc21d3435c8186804b0064302800d0c4a0086215804080330024006818b0c1100460f4800d8bd6003400383d10c0900362f580210022001c3028019004a034c006857f028e03040f186d50be900662f5800700420064012c15f0043182c00bc60507ca02fa008c0170b4e003430280d3002e169c003860507a2005c2d985a7000e00440af85730c0a022c2fa80a50b4a006624381b70bc1005e09280110bd6057c44b80068023004400685ea8023005c00385b50aae032c00b801105e615ca00bc5eb0022029c0038589112e0bca008c5f5002e004400340178c0a226c30540118b6a155c3f64009908a1812003c009002e001c00880b70c0a011c30440178012005c0178011000e18140238751108a086c00ac37f0f95001e00880170d9600242bf8007020a005418980af06220ca415e802105a500560048011002e15fc01781050d960054140867500ca01da00ac0090c0a005c008801507de017400a857f0ea20414003802105f61adc3a685d0802b15fc08287510122001c3a685fd06260c4419780650092008402e4011802a0fbc0398045001204143028017001200bc00880ad0d9602a403280b3033200dc026801507de10f401384af05f60ca4050805702060a5433c40158012005c3658011015201940598027005e00644068127034200540d280250b660fcc0a6402583261f2a00cc02d0c11004600480170d96009c3028751002200640578311017a016403888450079006600c805500210066004802f004e005c2bf81050502004430286cb0ea2009406880188023002400b80330afe1b2c01387510c12004403b403380a2009e3028017001200bc021805f00ba09f401983ef00e6229c2bf802706260c440338329010a012c05140278176009a019c00900ba00e40218239002e088c0f4875100660024017801703c200b40f5857e804b) (ReplayFast.packedGroup 4 0x1784128810b0046003a008c027000d00160108007003600b4018860b03d2146400880050a9e0c4405782230052005c2f085a5055a133412880b5002600ea018c80f003715fc3a8860b003621040c085f48037001c0168841001201bc3a8860b0036174a016c0310ea2182c164857f061600b2018c57f06160092017c2cb0041006e01084c1082e006c0174003800a1a54001402f902a1fdc44f80e6805700ac420402d8fd62102015c1790129009601083d90042127c22080cf05921a6423081a90852106c0dd85030cca05c40618380801703d40054021804a001c01080090ed60002012c00700120004145802480270d840e34011800a00440098092800f014c30440018bd6000400340298106001a002c005000d009e4548006804b0ad40034021849a001a00cc80b000d005e2188006802710d400340118922001a004c48d000f001c302812f0012005c36285ea801700d4140400980a6001c4078007013e17ac30480090016191c28c857e80171814018800b00121824003809f0bd6122c28c857f001b082400e400b80121c7c30240098c0a0094003809f0bd61824004848f0c0a211407d40098c0a00c43028007013e17ac304884500261d342d440078022002400680070016005619f8162802300443054013840e0052008c0090ea2)) (q (ReplayFast.packedGroup 3 0x15fc2fa8519003e0d0c06c87550bc2026404782eb09da01ec16b8419084a04ca002c007004e000c00685ab004204ac2bf4003801e001400880150006008400280170086001c0fe80270032005400580090f7e02a405983310556092c16081a1050202740fa40198026003c366857e802f008400983e1002a00bc2e9401580221b12009c007004e16aa008c00f067e1c8400a400d80120032007c02b03d2182a002c00f000e00240028209003a191c3758024801f1d443058007000a2104004820910520072002c57f0036001c28c8005003216aa002c021000a006c018860b03d2146400885a90b4a0c140e580df0446) (ReplayFast.packedGroup 1 0x2986090002001c001800d002600142bf85190d890016003800f0026002400287bf05f6000c006806f03ba)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484648 : (runProg 6 (evenMask 217) (s2484648,get4 s2484648 0) p2484648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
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
  intro h26 h28 h36 h43 h56 h58 h64 h74 h82 h94 h100 h107 h123 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484648 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1429,(R (R Z2696 u100 100) u120 120),Z4139⟩,⟨Z531,(R Z1657 u128 128),(R u121 Z2940 121),Z531⟩,⟨Z801,Z2236,(R (R Z3234 u64 64) u191 191),Z801⟩,⟨(R u94 Z1104 94),(R (R Z2460 u64 64) u176 176),Z3953,(R u94 Z1104 94)⟩⟩,⟨⟨Z184,(R u94 Z1529 94),(R u56 Z2765 56),Z4159⟩,⟨(R u74 Z588 74),(R (R u36 Z1844 36) u164 164),(R u57 Z3012 57),(R u74 Z588 74)⟩,⟨(R u82 Z903 82),(R u37 Z2291 37),Z3375,(R u82 Z903 82)⟩,⟨(R u71 Z1174 71),Z2541,Z3978,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1557,(R u56 Z2811 56),(R u7 Z340 7)⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),(R u57 Z3106 57),(R u7 Z710 7)⟩,⟨Z961,Z2346,Z3475,Z961⟩,⟨(R u56 Z1201 56),(R Z2619 u179 179),Z4010,(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z427 65),Z1586,(R (R (R u56 Z2884 56) u64 64) u184 184),(R u65 Z427 65)⟩,⟨Z770,(R u121 Z2109 121),(R u121 Z3149 121),Z770⟩,⟨(R u82 Z1011 82),Z2382,Z3756,(R u82 Z1011 82)⟩,⟨Z1361,(R u36 Z2657 36),(R (R Z4057 u43 43) u107 107),Z1361⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1439,(R u37 Z2716 37),(R (R Z4144 u43 43) u107 107)⟩,⟨Z564,(R u36 Z1727 36),(R (R u121 Z2945 121) u123 123),Z564⟩,⟨Z807,(R u36 Z2240 36),Z3257,Z807⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2486 u128 128),Z3958,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨Z267,(R u94 Z1536 94),(R u56 Z2769 56),Z4167⟩,⟨Z605,(R u101 Z1892 101),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z605⟩,⟨Z919,Z2329,Z3386,Z919⟩,⟨(R u56 Z1186 56),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3990,(R u56 Z1186 56)⟩⟩,⟨⟨(R u71 Z366 71),Z1562,Z2843,(R u71 Z366 71)⟩,⟨(R u7 Z725 7),(R u56 (R u36 Z2028 36) 56),(R u57 Z3116 57),(R u7 Z725 7)⟩,⟨Z977,Z2356,Z3613,Z977⟩,⟨(R Z1231 u120 120),(R (R Z2644 u99 99) u123 123),Z4015,(R Z1231 u120 120)⟩⟩,⟨⟨(R u74 Z473 74),Z1592,(R u57 Z2921 57),(R u74 Z473 74)⟩,⟨Z775,(R (R Z2138 u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z775⟩,⟨Z1025,(R (R Z2408 u39 39) u43 43),Z3825,Z1025⟩,⟨Z1369,(R u36 Z2661 36),Z4070,Z1369⟩⟩⟩,⟨⟨⟨Z141,Z1447,(R u101 Z2742 101),Z4148⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z2977 121),(R (R Z571 u28 28) u140 140)⟩,⟨(R (R Z833 u18 18) u145 145),Z2261,(R (R Z3262 u123 123) u128 128),(R (R Z833 u18 18) u145 145)⟩,⟨(R u7 Z1139 7),(R u57 Z2497 57),Z3963,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1546 94),Z2784,(R u71 Z320 71)⟩,⟨Z635,(R u37 Z1906 37),Z3098,Z635⟩,⟨Z935,Z2335,Z3427,Z935⟩,⟨Z1193,(R u82 Z2583 82),Z3994,Z1193⟩⟩,⟨⟨Z387,Z1566,(R (R Z2856 u103 103) u120 120),Z387⟩,⟨(R u71 Z748 71),(R (R (R Z2058 u100 100) u103 103) u120 120),(R u57 Z3124 57),(R u71 Z748 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2366,Z3666,(R (R Z995 u28 28) u148 148)⟩,⟨(R u57 Z1253 57),Z2649,Z4041,(R u57 Z1253 57)⟩⟩,⟨⟨Z493,Z1606,(R u57 Z2926 57),Z493⟩,⟨Z780,(R (R (R Z2143 u10 10) u58 58) u170 170),(R u94 Z3193 94),Z780⟩,⟨(R Z1046 u5 5),(R (R Z2434 u103 103) u107 107),Z3939,(R Z1046 u5 5)⟩,⟨(R Z1390 u123 123),(R u56 Z2665 56),Z4076,(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z1472 u30 30) u157 157),(R u56 Z2755 56),Z4153⟩,⟨(R u74 Z575 74),(R u36 Z1829 36),(R u57 Z3000 57),(R u74 Z575 74)⟩,⟨(R u65 Z853 65),(R (R Z2270 u100 100) u107 107),Z3322,(R u65 Z853 65)⟩,⟨(R u71 Z1165 71),(R u121 Z2523 121),Z3973,(R u71 Z1165 71)⟩⟩,⟨⟨Z334,Z1553,Z2799,Z334⟩,⟨Z654,(R u37 Z1915 37),(R Z3102 u123 123),Z654⟩,⟨Z947,Z2341,Z3446,Z947⟩,⟨(R u56 Z1197 56),Z2613,Z4001,(R u56 Z1197 56)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z1580,(R (R (R u56 Z2880 56) u64 64) u184 184),(R u74 (R u65 Z415 65) 74)⟩,⟨Z764,(R u57 Z2074 57),(R u121 Z3138 121),Z764⟩,⟨(R u82 Z1000 82),Z2371,Z3746,(R u82 Z1000 82)⟩,⟨(R u121 Z1279 121),(R u56 (R u36 Z2653 36) 56),Z4045,(R u121 Z1279 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2931 121),(R (R Z515 u3 3) u43 43)⟩,⟨Z794,Z2164,Z3211,Z794⟩,⟨Z1076,Z2453,Z3944,Z1076⟩,⟨Z1425,Z2677,Z4134,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1430,Z2700,(R (R Z4140 u43 43) u107 107)⟩,⟨(R (R Z541 u67 67) u107 107),Z1712,(R u121 Z2941 121),(R (R Z541 u67 67) u107 107)⟩,⟨Z802,(R u36 Z2237 36),(R (R Z3235 u64 64) u191 191),Z802⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2461 u64 64) u176 176),Z3954,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨Z261,(R u94 Z1530 94),(R u56 Z2766 56),Z4160⟩,⟨Z597,(R u37 Z1876 37),(R u57 Z3014 57),Z597⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u101 Z2317 101),Z3382,(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u71 Z1175 71),(R (R Z2562 u58 58) u178 178),Z3980,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1558,(R u56 Z2813 56),(R u7 Z342 7)⟩,⟨(R u7 Z713 7),Z1957,(R u57 Z3110 57),(R u7 Z713 7)⟩,⟨(R Z964 u67 67),Z2348,Z3501,(R Z964 u67 67)⟩,⟨(R u56 Z1202 56),Z2627,Z4011,(R u56 Z1202 56)⟩⟩,⟨⟨(R u65 Z431 65),Z1588,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u65 Z431 65)⟩,⟨Z771,(R (R Z2112 u97 97) u107 107),(R u121 Z3150 121),Z771⟩,⟨(R u82 Z1012 82),Z2385,Z3757,(R u82 Z1012 82)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u56 Z2658 56),Z4058,(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1440,(R u101 Z2729 101),(R (R Z4145 u43 43) u107 107)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R u36 Z1728 36),(R u121 Z2973 121),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z810,(R u36 Z2241 36),(R (R Z3258 u123 123) u128 128),Z810⟩,⟨Z1129,(R Z2487 u128 128),Z3959,Z1129⟩⟩,⟨⟨(R Z269 u5 5),(R u94 Z1540 94),Z2771,(R Z269 u5 5)⟩,⟨Z606,(R u101 Z1901 101),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z606⟩,⟨Z922,Z2330,Z3390,Z922⟩,⟨Z1187,(R (R (R Z2567 u18 18) u58 58) u178 178),(R (R Z3991 u43 43) u107 107),Z1187⟩⟩,⟨⟨(R u71 Z367 71),Z1563,Z2847,(R u71 Z367 71)⟩,⟨(R u71 Z739 71),(R u56 (R u36 Z2030 36) 56),(R u57 Z3117 57),(R u71 Z739 71)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z2358,Z3651,(R (R (R Z991 u18 18) u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z2646 u99 99) u123 123),Z4016,(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u74 Z479 74),Z1597,(R u57 Z2922 57),(R u74 Z479 74)⟩,⟨Z776,(R (R (R Z2140 u10 10) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z776⟩,⟨Z1028,Z2411,Z3854,Z1028⟩,⟨Z1372,Z2662,(R (R Z4071 u43 43) u107 107),Z1372⟩⟩⟩,⟨⟨⟨Z155,Z1461,Z2748,Z4150⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R u121 Z2978 121),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2262,(R Z3263 u123 123),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1143 7),(R u57 Z2499 57),Z3965,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 (R Z1547 u90 90) 94),Z2788,(R u71 Z321 71)⟩,⟨(R Z646 u69 69),(R u37 Z1910 37),(R (R Z3099 u123 123) u128 128),(R Z646 u69 69)⟩,⟨(R Z940 u3 3),Z2336,Z3430,(R Z940 u3 3)⟩,⟨Z1194,Z2588,Z3996,Z1194⟩⟩,⟨⟨(R u1 Z398 1),Z1568,(R u56 Z2860 56),(R u1 Z398 1)⟩,⟨(R u71 Z749 71),(R (R (R Z2060 u100 100) u103 103) u120 120),(R u121 Z3132 121),(R u71 Z749 71)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2367,Z3668,(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u121 Z1274 121),(R u36 Z2650 36),(R (R Z4042 u43 43) u107 107),(R u121 Z1274 121)⟩⟩,⟨⟨Z494,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2927 57),Z494⟩,⟨Z788,Z2145,(R u94 Z3194 94),Z788⟩,⟨(R Z1049 u5 5),Z2435,Z3940,(R Z1049 u5 5)⟩,⟨(R Z1391 u123 123),(R u56 (R u36 Z2666 36) 56),Z4077,(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R u94 Z1476 94),(R u56 Z2757 56),Z4155⟩,⟨(R u74 Z576 74),(R u36 Z1831 36),(R u57 Z3001 57),(R u74 Z576 74)⟩,⟨(R u82 Z891 82),(R (R Z2271 u100 100) u107 107),Z3324,(R u82 Z891 82)⟩,⟨(R u71 Z1167 71),(R u121 Z2525 121),Z3974,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1554,(R Z2802 u120 120),(R u7 Z335 7)⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),(R u101 Z1932 101),(R (R Z3103 u123 123) u128 128),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨Z948,Z2342,Z3449,Z948⟩,⟨(R u56 Z1198 56),Z2614,Z4002,(R u56 Z1198 56)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z1583,(R (R (R u56 Z2881 56) u64 64) u184 184),(R u74 (R u65 Z418 65) 74)⟩,⟨Z765,(R u57 Z2083 57),(R u121 Z3142 121),Z765⟩,⟨Z1003,Z2372,Z3749,Z1003⟩,⟨(R u121 Z1280 121),(R u56 Z2654 56),Z4047,(R u121 Z1280 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R u94 Z1633 94),(R u121 Z2932 121),(R (R Z519 u3 3) u43 43)⟩,⟨Z797,Z2223,Z3229,Z797⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R Z2456 u64 64) u176 176),Z3945,(R (R (R Z1097 u18 18) u30 30) u150 150)⟩,⟨Z1426,Z2682,Z4135,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1437,(R u37 Z2703 37),(R (R Z4141 u43 43) u107 107)⟩,⟨(R (R Z545 u67 67) u107 107),(R u36 Z1723 36),(R u121 Z2942 121),(R (R Z545 u67 67) u107 107)⟩,⟨Z803,(R u36 Z2238 36),(R (R Z3236 u64 64) u191 191),Z803⟩,⟨(R u94 Z1110 94),(R Z2484 u128 128),Z3955,(R u94 Z1110 94)⟩⟩,⟨⟨Z264,(R u94 Z1534 94),(R u56 Z2767 56),Z4165⟩,⟨Z599,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3052,Z599⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R u101 Z2320 101),Z3384,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1182,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3982,Z1182⟩⟩,⟨⟨(R u7 Z343 7),Z1559,(R u56 Z2815 56),(R u7 Z343 7)⟩,⟨(R u7 Z722 7),Z2011,(R u57 Z3111 57),(R u7 Z722 7)⟩,⟨(R Z966 u67 67),Z2349,Z3519,(R Z966 u67 67)⟩,⟨Z1213,(R (R Z2641 u99 99) u123 123),Z4012,Z1213⟩⟩,⟨⟨(R u74 Z467 74),Z1589,(R u57 Z2919 57),(R u74 Z467 74)⟩,⟨Z772,Z2117,Z3158,Z772⟩,⟨Z1021,Z2392,Z3823,Z1021⟩,⟨(R (R Z1364 u28 28) u155 155),(R u56 (R u36 Z2659 36) 56),Z4059,(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1441 u90 90),(R u101 Z2738 101),(R (R Z4146 u43 43) u107 107)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1755,(R u121 Z2974 121),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z811,Z2242,(R (R Z3259 u123 123) u128 128),Z811⟩,⟨(R u7 Z1135 7),(R u57 Z2490 57),Z3960,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z305 7),(R u94 Z1541 94),Z2772,(R u7 Z305 7)⟩,⟨Z609,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3076 u28 28) u58 58) u188 188),Z609⟩,⟨Z926,Z2332,Z3424,Z926⟩,⟨(R u56 Z1189 56),Z2570,Z3992,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z370 71),Z1564,Z2850,(R u71 Z370 71)⟩,⟨(R u71 Z742 71),(R u56 Z2031 56),(R u57 Z3118 57),(R u71 Z742 71)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2361,Z3663,(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2647,Z4034,(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z1598,(R u57 Z2923 57),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,⟨Z777,(R (R (R Z2141 u10 10) u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190),Z777⟩,⟨Z1032,Z2418,Z3866,Z1032⟩,⟨Z1384,(R u36 Z2663 36),Z4072,Z1384⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z1469 u30 30) u157 157),Z2753,Z4151⟩,⟨(R u74 Z573 74),(R u36 Z1820 36),(R u121 Z2980 121),(R u74 Z573 74)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2265,Z3319,(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1146 7),(R u121 Z2516 121),Z3971,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z330 71),(R u94 (R Z1548 u90 90) 94),Z2796,(R u71 Z330 71)⟩,⟨(R Z647 u69 69),(R u37 Z1912 37),(R (R Z3100 u123 123) u128 128),(R Z647 u69 69)⟩,⟨(R Z943 u3 3),Z2339,Z3443,(R Z943 u3 3)⟩,⟨(R u56 Z1195 56),Z2594,Z3997,(R u56 Z1195 56)⟩⟩,⟨⟨(R u1 Z405 1),Z1569,(R u56 Z2863 56),(R u1 Z405 1)⟩,⟨Z758,Z2064,(R u121 Z3136 121),Z758⟩,⟨(R u82 Z998 82),Z2368,Z3670,(R u82 Z998 82)⟩,⟨(R u121 Z1276 121),Z2651,Z4043,(R u121 Z1276 121)⟩⟩,⟨⟨Z496,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2928 57),Z496⟩,⟨Z790,(R u74 Z2147 74),(R u94 Z3203 94),Z790⟩,⟨Z1058,Z2439,Z3941,Z1058⟩,⟨(R Z1392 u123 123),(R u36 Z2667 36),(R (R Z4132 u43 43) u107 107),(R Z1392 u123 123)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1499,Z2762,Z4156⟩,⟨Z579,(R (R u36 Z1841 36) u164 164),(R u57 Z3003 57),Z579⟩,⟨(R u82 Z894 82),(R u37 Z2278 37),Z3328,(R u82 Z894 82)⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),Z3975,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z336 7),Z1555,Z2806,(R u7 Z336 7)⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),(R u101 Z1934 101),(R Z3104 u128 128),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨Z952,Z2343,Z3469,Z952⟩,⟨Z1199,(R Z2615 u179 179),Z4008,Z1199⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z1584,(R (R u56 Z2882 56) u184 184),(R u74 (R u65 Z421 65) 74)⟩,⟨Z768,(R (R Z2086 u33 33) u43 43),(R u121 Z3143 121),Z768⟩,⟨Z1004,Z2374,Z3752,Z1004⟩,⟨Z1341,(R u36 Z2655 36),Z4048,Z1341⟩⟩,⟨⟨Z522,(R u94 Z1635 94),(R u121 Z2934 121),Z522⟩,⟨Z799,(R u36 Z2234 36),(R (R Z3232 u64 64) u191 191),Z799⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),(R (R Z2458 u64 64) u176 176),Z3951,(R (R (R Z1098 u18 18) u30 30) u150 150)⟩,⟨Z1427,Z2688,Z4137,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1438,(R u37 Z2710 37),(R (R Z4142 u43 43) u107 107)⟩,⟨Z546,(R u36 Z1726 36),(R u121 Z2943 121),Z546⟩,⟨Z804,Z2239,(R Z3237 u191 191),Z804⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2485 u128 128),Z3957,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨Z266,(R u94 Z1535 94),(R u56 Z2768 56),Z4166⟩,⟨Z602,(R u101 Z1891 101),(R (R (R Z3073 u58 58) u64 64) u188 188),Z602⟩,⟨Z917,Z2325,Z3385,Z917⟩,⟨Z1184,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3984,Z1184⟩⟩,⟨⟨(R u7 Z344 7),Z1560,(R Z2832 u39 39),(R u7 Z344 7)⟩,⟨(R u7 Z723 7),(R u56 Z2025 56),(R u57 Z3112 57),(R u7 Z723 7)⟩,⟨Z970,Z2353,Z3610,Z970⟩,⟨Z1225,(R Z2642 u123 123),Z4014,Z1225⟩⟩,⟨⟨(R u74 Z470 74),Z1590,(R u57 Z2920 57),(R u74 Z470 74)⟩,⟨Z774,Z2119,(R (R (R Z3179 u58 58) u64 64) u190 190),Z774⟩,⟨Z1023,(R (R Z2404 u39 39) u43 43),Z3824,Z1023⟩,⟨(R (R Z1365 u28 28) u155 155),(R u56 Z2660 56),Z4063,(R (R Z1365 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),(R Z1444 u90 90),(R u101 Z2740 101),Z4147⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z1760 u66 66) u97 97) u100 100),(R u121 Z2975 121),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨(R u1 Z823 1),(R u36 Z2243 36),(R (R Z3260 u123 123) u128 128),(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),(R u57 Z2493 57),Z3961,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u94 Z1542 94),Z2773,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z621 u5 5),Z1905,(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188),(R Z621 u5 5)⟩,⟨Z932,Z2333,Z3425,Z932⟩,⟨(R u56 Z1191 56),Z2579,Z3993,(R u56 Z1191 56)⟩⟩,⟨⟨Z386,Z1565,(R (R Z2855 u103 103) u120 120),Z386⟩,⟨(R u71 Z746 71),Z2052,(R u57 Z3123 57),(R u71 Z746 71)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2365,Z3665,(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨(R u57 Z1248 57),(R u56 Z2648 56),Z4035,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z1600,(R u57 Z2924 57),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z778,(R (R (R Z2142 u10 10) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z778⟩,⟨Z1041,(R (R Z2430 u103 103) u107 107),Z3868,Z1041⟩,⟨(R Z1389 u123 123),(R u56 (R u36 Z2664 36) 56),Z4073,(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z1470 u30 30) u157 157),(R u56 Z2754 56),Z4152⟩,⟨(R u74 Z574 74),(R u36 Z1825 36),(R Z2998 u90 90),(R u74 Z574 74)⟩,⟨(R u65 Z849 65),Z2268,Z3321,(R u65 Z849 65)⟩,⟨(R u7 Z1149 7),(R u121 Z2519 121),(R (R Z3972 u43 43) u107 107),(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u94 (R Z1551 u90 90) 94),Z2797,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z652,(R u37 Z1913 37),(R (R Z3101 u123 123) u128 128),Z652⟩,⟨Z945,Z2340,Z3445,Z945⟩,⟨Z1196,Z2607,Z4000,Z1196⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1579,(R u56 Z2875 56),(R (R Z410 u10 10) u137 137)⟩,⟨Z761,(R u57 Z2070 57),(R u121 Z3137 121),Z761⟩,⟨(R u82 Z999 82),Z2369,Z3701,(R u82 Z999 82)⟩,⟨(R u121 Z1277 121),(R u56 Z2652 56),Z4044,(R u121 Z1277 121)⟩⟩,⟨⟨Z499,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z499⟩,⟨Z791,(R u74 Z2150 74),(R Z3205 u128 128),Z791⟩,⟨(R Z1072 u69 69),Z2450,Z3943,(R Z1072 u69 69)⟩,⟨(R Z1393 u123 123),Z2675,Z4133,(R Z1393 u123 123)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u94 Z1528 94),(R u56 Z2764 56),Z4157⟩,⟨(R u74 Z584 74),(R (R u36 Z1843 36) u164 164),(R u57 Z3010 57),(R u74 Z584 74)⟩,⟨(R u82 Z897 82),(R u37 Z2285 37),Z3372,(R u82 Z897 82)⟩,⟨(R u71 Z1172 71),(R Z2537 u97 97),Z3977,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1556,(R u56 Z2808 56),(R u7 Z339 7)⟩,⟨(R u7 Z707 7),(R u101 Z1936 101),Z3105,(R u7 Z707 7)⟩,⟨Z958,Z2345,Z3472,Z958⟩,⟨(R u56 Z1200 56),(R Z2616 u179 179),(R (R Z4009 u43 43) u107 107),(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z424 65),Z1585,(R (R (R u56 Z2883 56) u64 64) u184 184),(R u65 Z424 65)⟩,⟨Z769,(R u121 Z2096 121),(R u121 Z3144 121),Z769⟩,⟨(R u82 Z1009 82),Z2375,Z3754,(R u82 Z1009 82)⟩,⟨Z1358,Z2656,Z4050,Z1358⟩⟩,⟨⟨Z525,(R u94 Z1644 94),(R u121 Z2939 121),Z525⟩,⟨Z800,Z2235,(R (R Z3233 u64 64) u191 191),Z800⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R Z2459 u64 64) u176 176),(R (R Z3952 u43 43) u107 107),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨Z1428,(R (R Z2694 u100 100) u120 120),Z4138,Z1428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484648 ok2484648)
