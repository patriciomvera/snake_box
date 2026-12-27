import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2456845 : Store4 := (node (node (node (node (node (lf 286739) (lf 4228259887) (lf 123709622395033) (lf 2056403)) (node (lf 14161207443) (lf 7010591510958326464662) (lf 123710025212121) (lf 141304358985919)) (node (lf 990895282651873420) (lf 141300197695649) (lf 7047258153) (lf 3178801)) (node (lf 368675) (lf 14027432077) (lf 139104127590605) (lf 125355600674856))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1810525) (lf 7986798647)) (node (lf 100615582834835) (lf 106115557073053) (lf 13060772241828668530722) (lf 141304224686305)) (node (lf 10671579287) (lf 112163609419908) (lf 1049465172316979368) (lf 3293515)) (node (lf 127004935774371) (lf 132505178579145) (lf 132507192090799) (lf 126456051843126))) (node (node (lf 918820095555379332) (lf 62126769446953) (lf 139103053652125) (lf 1007723)) (node (lf 2214797321) (lf 4228309039) (lf 1099005867797004484) (lf 3293443)) (node (lf 53328528777233) (lf 3837319128084159954952) (lf 16040943787) (lf 3195245)) (node (lf 128104984289417) (lf 14698602707) (lf 508967238281003088) (lf 138551887888456))) (node (node (lf 11879456909) (lf 132504104607917) (lf 123710025162911) (lf 141304224522429)) (node (lf 6107144219) (lf 1581121) (lf 8781695141208057757862) (lf 3277079)) (node (lf 106113677893785) (lf 745549) (lf 68726792429613) (lf 109961363914776)) (node (lf 128654538801323) (lf 9076798002144061472918) (lf 1007735) (lf 131956697071716)))) (node (node (node (lf 10872832132) (lf 4228243495) (lf 123159866572952) (lf 1728691)) (node (lf 237587) (lf 9076653869361651826838) (lf 123709890961617) (lf 9445881521099734106334)) (node (lf 4228128799) (lf 9445602264933595545760) (lf 7047028777) (lf 3350935)) (node (lf 827437) (lf 15906611405) (lf 9298240007368016167116) (lf 105564659515436))) (node (node (lf 92919001391241) (lf 35737416622125) (lf 68725987057741) (lf 17114783927)) (node (lf 118209782161559) (lf 105565801250972) (lf 15772475619) (lf 1157564759124345056)) (node (lf 14966579351) (lf 179226167279687) (lf 7449976939) (lf 3227987)) (node (lf 100617059360931) (lf 132506252353737) (lf 140203773485287) (lf 1572928))) (node (node (lf 148437157003280) (lf 91882494582086001678942224) (lf 53332690034775) (lf 16980599003)) (node (lf 101715094462601) (lf 8523341855) (lf 61029808365607) (lf 3211529)) (node (lf 53330676293657) (lf 128107668906183) (lf 1941613) (lf 3244399)) (node (lf 1044931881915957384) (lf 1761367) (lf 508966138500743216) (lf 1867876))) (node (node (lf 14026940553) (lf 132503030800529) (lf 140202699579551) (lf 9445872513900345000124)) (node (lf 119857371906203) (lf 4362469408) (lf 1908841) (lf 3326235)) (node (lf 106113677861009) (lf 1925339) (lf 132507057873125) (lf 131951596797976)) (node (lf 7315234859) (lf 6510288983) (lf 811091) (lf 138554572243056)))) (node (node (node (lf 1122313) (lf 11879702695) (lf 6241869851) (lf 1040503)) (node (lf 30238247673875) (lf 101717107875993) (lf 9445746397715736690848) (lf 9445881518900173848766)) (node (lf 6375596059) (lf 1613893) (lf 132506789404873) (lf 3342661)) (node (lf 30239724216359) (lf 62127843418185) (lf 69826572574823) (lf 125355869110316))) (node (node (lf 900803498022609028) (lf 62126769446959) (lf 12839366271999406604316) (lf 2056315)) (node (lf 963857191877664914) (lf 4362592303) (lf 7315693667) (lf 1157563658807279808)) (node (lf 35736342749213) (lf 14362935495) (lf 8255299691) (lf 3277149)) (node (lf 1035923583082487970) (lf 1080987069898653896) (lf 1144046262788374702) (lf 131954281152576))) (node (node (lf 11678236816) (lf 132503030849709) (lf 69825498701855) (lf 68727664902236)) (node (lf 972865490711134344) (lf 106115691372703) (lf 4353900032388126785574) (lf 3211535)) (node (lf 87046201075363972919820304) (lf 128106595131529) (lf 68726792478821) (lf 3252619)) (node (lf 1400875) (lf 4353854988144777773078) (lf 132507192074417) (lf 2080894))) (node (node (lf 7674638256168252833928) (lf 12282388627) (lf 1843297) (lf 2089087)) (node (lf 2214830107) (lf 141300197744829) (lf 57731273498665) (lf 3227941)) (node (lf 1335331) (lf 6241787981) (lf 130307900350637) (lf 117658213859356)) (node (lf 846773498580123788) (lf 5973401625) (lf 2007267) (lf 846773498580123788)))) (node (node (node (lf 40134926082057) (lf 12819226795) (lf 14832853147) (lf 8523800679)) (node (lf 47832446984211) (lf 4161093658) (lf 7181475939) (lf 141304359002305)) (node (lf 3468267126628559306774) (lf 125907840344261) (lf 132506789388457) (lf 3162443)) (node (lf 10846928735012546469922) (lf 53331750363153) (lf 13503521126143666995246) (lf 109963377180726))) (node (node (lf 95118293082253) (lf 35737416605713) (lf 139103053766813) (lf 1024123)) (node (lf 2214797335) (lf 35738356211743) (lf 130307766132933) (lf 3227907)) (node (lf 53330676293663) (lf 44535120453641) (lf 15906726115) (lf 3318163)) (node (lf 3288670217) (lf 1728595) (lf 62129856946257) (lf 117661166649416))) (node (node (lf 5435957257) (lf 106114751766697) (lf 12913288357382577635358) (lf 8389492828)) (node (lf 972878685320454280) (lf 140200551833775) (lf 128108608413863) (lf 3326223)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 68727060930637) (lf 92369177608216)) (node (lf 96218878664867) (lf 9076798002144061571270) (lf 8892402629997261095088) (lf 131955757547606))) (node (node (lf 1812127763) (lf 64875347238934) (lf 436900847076180048) (lf 572024230804963390)) (node (lf 846764701413228684) (lf 106115557171361) (lf 7047274569) (lf 3162411)) (node (lf 11476983971) (lf 7315628109) (lf 132507057823917) (lf 100066832859176)) (node (lf 1062952877965025420) (lf 5973286937) (lf 2023651) (lf 1062952877965025420))))) (node (node (node (node (lf 17314365458) (lf 7449485359) (lf 123159866687688) (lf 2056371)) (node (lf 12013756563) (lf 9076653869361651925158) (lf 123710025212113) (lf 141304358887647)) (node (lf 990895282853224588) (lf 141300197630113) (lf 7584161865) (lf 3244337)) (node (lf 827427) (lf 14832738501) (lf 139104127590573) (lf 126455112319016))) (node (node (lf 92918464454789) (lf 8781505959783715651750) (lf 68725987057755) (lf 7986667575)) (node (lf 118207768879251) (lf 139101174472877) (lf 15504023779) (lf 141304224686273)) (node (lf 12819095707) (lf 125358017388676) (lf 1080992019110232232) (lf 3342667)) (node (lf 100617059377319) (lf 132506252353741) (lf 140203907735783) (lf 131953610063926))) (node (node (lf 918828892453707908) (lf 62125695639569) (lf 1008927827197264028) (lf 1007707)) (node (lf 396334361072549896) (lf 4228309023) (lf 1099008066820260036) (lf 3326211)) (node (lf 53330676293661) (lf 114912455614661) (lf 15772442795) (lf 3244397)) (node (lf 128105521160329) (lf 14430134419) (lf 508967238281003056) (lf 139651399532616))) (node (node (lf 14026940557) (lf 132503030833297) (lf 140202833862815) (lf 139104664527069)) (node (lf 10404368998033204142098) (lf 35738356162593) (lf 9076843046387410583718) (lf 3326231)) (node (lf 106113677893777) (lf 876635) (lf 68726792233005) (lf 1245208)) (node (lf 128654538793122) (lf 9076798001593970114710) (lf 974947) (lf 138553766936676)))) (node (node (node (lf 13221568645) (lf 7449468967) (lf 1794139) (lf 9224480056518695862450)) (node (lf 237593) (lf 9076653868811560468630) (lf 9445746397716005191888) (lf 9445881521099734106302)) (node (lf 6375612447) (lf 9445602264933595480224) (lf 132506789404901) (lf 3178821)) (node (lf 1315106069726691362) (lf 14832738445) (lf 1957999) (lf 109962706092076))) (node (node (lf 110511187435657) (lf 62125695688749) (lf 53332555702301) (lf 16577781975)) (node (lf 100615985488019) (lf 138551150084252) (lf 15504007331) (lf 1157564759124345024)) (node (lf 14966841503) (lf 179227241021511) (lf 7315742819) (lf 3277139)) (node (lf 127005875298467) (lf 123709085524113) (lf 140203773485231) (lf 117660629778496))) (node (node (lf 1302673) (lf 91882494649641645491191824) (lf 69825498701915) (lf 17114816747)) (node (lf 119307280507017) (lf 69823216672815) (lf 61029808136231) (lf 3227913)) (node (lf 53330676293649) (lf 119310502125705) (lf 62129722712165) (lf 3285391)) (node (lf 1044936279962468488) (lf 52232641470487) (lf 141303419363565) (lf 1884262))) (node (node (lf 11879587985) (lf 132504104607889) (lf 1008928926708973726) (lf 9445872513899808129212)) (node (lf 119857237680274) (lf 106115691421881) (lf 62129454243941) (lf 3178785)) (node (lf 123705863905425) (lf 15705260236) (lf 139104396091627) (lf 138548666662936)) (node (lf 7315267629) (lf 53332287348761) (lf 67078128943186) (lf 139654083887216)))) (node (node (node (lf 22541666230281) (lf 12819243183) (lf 6376087579) (lf 974951)) (node (lf 30238650343447) (lf 106115288604825) (lf 9445746396616225063072) (lf 9408965512754617893054)) (node (lf 4228112407) (lf 55530505183301) (lf 132506789404841) (lf 3211591)) (node (lf 56628540153895) (lf 62128917192781) (lf 62129856897071) (lf 131952938975276))) (node (node (lf 900812294115631236) (lf 35737416605737) (lf 12839492372788972978204) (lf 8523849851)) (node (lf 963870386419859607) (lf 4362592287) (lf 7315693637) (lf 3162371)) (node (lf 53328528793629) (lf 15436677319) (lf 7449960491) (lf 3211615)) (node (lf 1035927981531652258) (lf 1008921229187940496) (lf 1144046262788341934) (lf 138551351017536))) (node (node (lf 1187857) (lf 106114751783081) (lf 69825364451415) (lf 8389607532)) (node (lf 972878685320454294) (lf 140200686117047) (lf 4353927054535982366758) (lf 3244303)) (node (lf 88521357631641) (lf 128107668971721) (lf 68726792478765) (lf 3187075)) (node (lf 3020251171) (lf 4353827965996922093590) (lf 141303419314385) (lf 123159664394326))) (node (node (lf 188435) (lf 1499191) (lf 53332690051105) (lf 69826438225983)) (node (lf 51129505521691) (lf 106115691389089) (lf 7584161895) (lf 3211559)) (node (lf 319523) (lf 7315529805) (lf 139104127639725) (lf 125354795368476)) (node (lf 1062952877965025450) (lf 6510288969) (lf 2007251) (lf 1062952877965025450)))) (node (node (node (lf 1188972293469110281) (lf 16040452267) (lf 16846151899) (lf 8523800663)) (node (lf 47832447049751) (lf 8187789354) (lf 6778806307) (lf 141304358904033)) (node (lf 10805829783) (lf 112713432342661) (lf 128108474212521) (lf 3195211)) (node (lf 10847144907794660253730) (lf 62127843385361) (lf 13503584177088541573166) (lf 1490998))) (node (node (lf 112710479126669) (lf 62126769446957) (lf 139103322218701) (lf 8523833451)) (node (lf 1677910025) (lf 69823350956087) (lf 9003074085041039229124) (lf 3252619)) (node (lf 35736342732825) (lf 3837319128084159971396) (lf 15906726059) (lf 3309923)) (node (lf 468400752277372936) (lf 6107619411) (lf 62129856946225) (lf 125357748158536))) (node (node (lf 3288604689) (lf 97318390276241) (lf 123710025195735) (lf 141304224768189)) (node (lf 1269787) (lf 140200551833759) (lf 131407143297191) (lf 3178773)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 68727060930605) (lf 94568200896536)) (node (lf 129204361732267) (lf 8191327264458147414166) (lf 9445818464107209818288) (lf 138552827412566))) (node (node (lf 5570224147) (lf 64874877337622) (lf 436900847076180000) (lf 572024230268092478)) (node (lf 990879889489084556) (lf 106115557105825) (lf 7047274537) (lf 3244331)) (node (lf 1017911383730471075) (lf 14027432133) (lf 139104396091597) (lf 109962437656616)) (node (lf 1433647) (lf 123709622509769) (lf 2023635) (lf 1433647))))) (node (node (node (node (lf 1335429) (lf 4228243499) (lf 123159866687640) (lf 1859795)) (node (lf 945853788618670227) (lf 9076653869361651925142) (lf 123710025212065) (lf 141304358887615)) (node (lf 2214846491) (lf 7121298999747529801888) (lf 7584161833) (lf 3260721)) (node (lf 368681) (lf 15906480325) (lf 130307497500845) (lf 138549740404776))) (node (node (lf 92919001325701) (lf 1450033) (lf 53332555816989) (lf 17114783975)) (node (lf 100615985504407) (lf 139101174472861) (lf 15772459235) (lf 141304224555201)) (node (lf 14966579355) (lf 1630279) (lf 1080992018976014504) (lf 3244369)) (node (lf 127005338443943) (lf 123709085556881) (lf 132507192058031) (lf 138550679928886))) (node (node (lf 253969) (lf 62126769446929) (lf 1135028616763637916) (lf 17114833147)) (node (lf 88520954929289) (lf 8523341879) (lf 1099008067021611204) (lf 3350935)) (node (lf 35736342700049) (lf 119310502125765) (lf 16846250155) (lf 3309933)) (node (lf 828759099802173576) (lf 14698569875) (lf 508967238280806448) (lf 1753174))) (node (node (lf 10805715081) (lf 106114751733905) (lf 140202699612375) (lf 9445872513900345131228)) (node (lf 87421711769747) (lf 4362584112) (lf 9076870068535266164902) (lf 3195163)) (node (lf 123705863938193) (lf 181426532859980) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 1417261) (lf 1777753) (lf 1007715) (lf 139653278580836)))) (node (node (node (lf 13221601413) (lf 7449600047) (lf 6376104027) (lf 16980549861)) (node (lf 151734483877906) (lf 106115288719529) (lf 9445746397716005191840) (lf 9445881521099733975230)) (node (lf 2080595991) (lf 9445602264933327044768) (lf 128108608659657) (lf 3195205)) (node (lf 1368103) (lf 15906480269) (lf 62129856929895) (lf 1409068))) (node (node (lf 110512261177481) (lf 35737416622121) (lf 68725987057693) (lf 16577781943)) (node (lf 118209782145171) (lf 1564735) (lf 15772442787) (lf 1157564759124213952)) (node (lf 8191210140627843104918) (lf 179227241136199) (lf 7315742763) (lf 3342675)) (node (lf 127005875364007) (lf 132505178546321) (lf 140203773452463) (lf 123158187999296))) (node (node (lf 1433745) (lf 97318524526761) (lf 69825498701911) (lf 17114816731)) (node (lf 119309428007049) (lf 69823216672799) (lf 4353927054535982596166) (lf 3326217)) (node (lf 87045020344130017658339344) (lf 128107132035269) (lf 68727060930667) (lf 3309935)) (node (lf 8560118009301034123400) (lf 52232641372183) (lf 132507192107217) (lf 1966192))) (node (node (lf 14027071633) (lf 8855234388183685070992) (lf 1144037465621479582) (lf 9335178535360133824700)) (node (lf 119857371898002) (lf 106115691421873) (lf 7047274597) (lf 3277089)) (node (lf 123708011454617) (lf 1679437) (lf 132507057873069) (lf 139648178307096)) (node (lf 103915728511147) (lf 5973401673) (lf 2023669) (lf 139654889193596)))) (node (node (node (lf 40133852274697) (lf 16040468655) (lf 14967087323) (lf 974935)) (node (lf 47830836387863) (lf 105565532897448) (lf 1859683) (lf 141304359002353)) (node (lf 6375596055) (lf 178125984563269) (lf 128108608430249) (lf 3227975)) (node (lf 56628540137507) (lf 53331750395921) (lf 69826572574767) (lf 138550008840236))) (node (node (lf 86321394720901) (lf 26941055115281) (lf 139103322218715) (lf 8389615723)) (node (lf 963870386419851410) (lf 8523358271) (lf 486445941139456068) (lf 3187075)) (node (lf 35736342749209) (lf 15436792007) (lf 4501501009324950700074) (lf 3244383)) (node (lf 1384489) (lf 1080978823225868432) (lf 1144045712696983726) (lf 139650862661696))) (node (node (lf 2214731785) (lf 132503030849705) (lf 69825364418591) (lf 8389607516)) (node (lf 972878684850667656) (lf 140200686117039) (lf 4353927053985891008550) (lf 3260687)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 68727060930661) (lf 3219847)) (node (lf 7181017131) (lf 4353854988144777674774) (lf 9445818464107210014928) (lf 125358687682646))) (node (node (lf 221203) (lf 34638307581975) (lf 53332689952801) (lf 572024230805094494)) (node (lf 6241361947) (lf 141300197744817) (lf 62129454243913) (lf 3227943)) (node (lf 352291) (lf 6241755205) (lf 139104396091621) (lf 138548935098396)) (node (lf 1062946280693907596) (lf 53332287234073) (lf 2007219) (lf 1062946280693907596)))) (node (node (node (lf 1188989885655154697) (lf 12819226791) (lf 14967070875) (lf 8523800631)) (node (lf 10256777031044749778962) (lf 8187789338) (lf 7181492323) (lf 141304358904001)) (node (lf 12819112095) (lf 125907571875973) (lf 132506789159081) (lf 3244363)) (node (lf 10847144912193109418018) (lf 62128917192721) (lf 132507192090855) (lf 117659958689846))) (node (node (lf 95118293049477) (lf 62125695672337) (lf 123709890863261) (lf 8523833435)) (node (lf 5972893719) (lf 69823350956079) (lf 1099008067021611234) (lf 3260675)) (node (lf 53328528777241) (lf 3837319124235667931144) (lf 16040943843) (lf 3342691)) (node (lf 101716705222823) (lf 5839151123) (lf 62129856716849) (lf 126457259802696))) (node (node (lf 5436088337) (lf 132503030833321) (lf 140202833862875) (lf 141304224653533)) (node (lf 2080612379) (lf 864796144030826654) (lf 9076870068535266394310) (lf 3227925)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 62129722466349) (lf 100065759117336)) (node (lf 129204227498147) (lf 9076798002144061571222) (lf 9445818464106941382832) (lf 139652339056726))) (node (node (lf 10403111059) (lf 100617327796375) (lf 436900846807679008) (lf 572022031244836926)) (node (lf 990895282853224602) (lf 141300197728433) (lf 57731273269289) (lf 3309867)) (node (lf 3020234787) (lf 14832771277) (lf 139104396091565) (lf 1376296)) (node (lf 3288719403) (lf 123709622509721) (lf 2023603) (lf 3288719403))))) (node (node (node (node (lf 1335443) (lf 7449468971) (lf 119311374549144) (lf 1859763)) (node (lf 204819) (lf 9076626847213796245654) (lf 123710025113761) (lf 140203773386943)) (node (lf 2214846487) (lf 9445602264933595545776) (lf 62129453998121) (lf 3309873)) (node (lf 827433) (lf 13758931085) (lf 139104127393965) (lf 100067101294636))) (node (node (lf 110512261111941) (lf 26941189365801) (lf 68725718605853) (lf 17114783959)) (node (lf 118208171548823) (lf 139100905906333) (lf 15369789603) (lf 141303419248833)) (node (lf 12819095703) (lf 56630687899719) (lf 1925227) (lf 3342673)) (node (lf 127005875314855) (lf 132505178579089) (lf 140203907735727) (lf 109964048269376))) (node (node (lf 385055) (lf 91880723694654925561987088) (lf 1826911) (lf 16980599019)) (node (lf 119307817394327) (lf 8523341871) (lf 1892455) (lf 3178761)) (node (lf 53328528744465) (lf 110514274869385) (lf 9224444023324234498218) (lf 3211631)) (node (lf 1044936280432255142) (lf 119861130453138) (lf 508967238012370992) (lf 1835104))) (node (node (lf 11879456905) (lf 132504104607913) (lf 140202699612319) (lf 9445872513900345131196)) (node (lf 120407194837147) (lf 4362584096) (lf 9076870067985174806694) (lf 3244315)) (node (lf 123708011454621) (lf 1925325) (lf 110016824868412175078228012) (lf 125354526933016)) (node (lf 3288703019) (lf 53332287348809) (lf 1007699) (lf 139653412798566)))) (node (node (node (lf 107761535877253) (lf 11879702699) (lf 6241869907) (lf 2023543)) (node (lf 1237015) (lf 106115288719513) (lf 9445746397716005126304) (lf 9445881521099197104318)) (node (lf 4228112411) (lf 9445602263833815416992) (lf 128108608659625) (lf 3227973)) (node (lf 30239321546787) (lf 1712209) (lf 69826572574827) (lf 117659287601196))) (node (node (lf 110512261243017) (lf 62125695688745) (lf 68725718491165) (lf 16577650871)) (node (lf 118209782210711) (lf 4362592311) (lf 1876069) (lf 1157564758318907584)) (node (lf 1318945) (lf 127008023060679) (lf 7449960547) (lf 3244381)) (node (lf 819750800968704162) (lf 132506252353681) (lf 1080995317913796782) (lf 125357211287616))) (node (node (lf 1433759) (lf 106114751783085) (lf 53332690001951) (lf 2072701)) (node (lf 828750302635278472) (lf 106115691372719) (lf 4353927054535982596134) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 128107668906181) (lf 62129722712109) (lf 3342703)) (node (lf 1044936280432255112) (lf 4353854988144777773126) (lf 132507192107185) (lf 2064508))) (node (node (lf 14027202705) (lf 12282388643) (lf 1144036915530088606) (lf 9445872510601273245884)) (node (lf 1286173) (lf 106115691421857) (lf 57731273498697) (lf 3178789)) (node (lf 123708011454609) (lf 5436448837) (lf 139104127639781) (lf 1277980)) (node (lf 130304007577771) (lf 48934106505241) (lf 2056437) (lf 130304007577771)))) (node (node (node (lf 40134926016521) (lf 11745452199) (lf 14832853203) (lf 974903)) (node (lf 47832447000599) (lf 101717040758936) (lf 6913040483) (lf 141304359002337)) (node (lf 6375858207) (lf 178127595208773) (lf 132506789388489) (lf 3342663)) (node (lf 56628540203047) (lf 62128917192777) (lf 69826438291503) (lf 139649520484396))) (node (node (lf 95117487743109) (lf 62125695672361) (lf 123709890977949) (lf 8389615707)) (node (lf 1253401) (lf 35738356211759) (lf 130307497681093) (lf 3195139)) (node (lf 53328528793625) (lf 1646665) (lf 16040960235) (lf 3277151)) (node (lf 3288670247) (lf 1080987069898653840) (lf 1974385) (lf 1638472))) (node (node (lf 3288473609) (lf 132504104607919) (lf 12913153249393756520478) (lf 68727664902236)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 131407277777063) (lf 3293455)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 62129722662989) (lf 85772107743256)) (node (lf 10994736874783114616866) (lf 119311441649815) (lf 9445818464107210014896) (lf 126458199326806))) (node (node (lf 679955) (lf 64875347238950) (lf 53332555735073) (lf 572024230805094462)) (node (lf 121506840682637) (lf 141300197744801) (lf 62129454243881) (lf 3326247)) (node (lf 811043) (lf 7315497029) (lf 132507057823949) (lf 139648446742556)) (node (lf 1062952877763674252) (lf 6510288921) (lf 2056439) (lf 1062952877763674252)))) (node (node (node (lf 1188989886728896521) (lf 16040452263) (lf 9224371956933029675162) (lf 7986798679)) (node (lf 10256777044239291965458) (lf 8187625498) (lf 6913024035) (lf 141304358772929)) (node (lf 14966595743) (lf 125907840311429) (lf 1080992019110461640) (lf 3260747)) (node (lf 100616656707747) (lf 12396644407632368042000) (lf 140203907735787) (lf 125356540198966))) (node (node (lf 112711552966797) (lf 35737416572945) (lf 139103322218653) (lf 1040507)) (node (lf 18143619768329) (lf 69823350956063) (lf 1062977070778040516) (lf 3285391)) (node (lf 35736342732817) (lf 3837319128084159971336) (lf 16846282987) (lf 3178861)) (node (lf 97318121824393) (lf 1522266157846519826) (lf 62129722499121) (lf 131954818023496))) (node (node (lf 5436219409) (lf 106114751766673) (lf 140202833862871) (lf 141304224653501)) (node (lf 1946378259) (lf 1144019320927797406) (lf 9076870068535266394278) (lf 3211543)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 68726792429645) (lf 105563317338136)) (node (lf 95669055742114) (lf 9076770979996205891734) (lf 9445818463007429755056) (lf 139653010145376))) (node (node (lf 12013723795) (lf 105015642742935) (lf 436899747296051232) (lf 141304358985967)) (node (lf 8117414157133615939724) (lf 141300197695665) (lf 7584161893) (lf 3326251)) (node (lf 335907) (lf 15906513101) (lf 132507057627309) (lf 117659019165736)) (node (lf 3288719399) (lf 119311441666201) (lf 2056419) (lf 3288719399))))))
set_option maxRecDepth 524288 in
private def p2456845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10bc31a871c89c313842fc84e48e5b237435d86ef0e3a157c0c5470987e622ba2e5c2210b951bfe38486fe8def1c2437b46e98e121ba2371c7090dc51b3638486cc86cb1ce41b240498e720122001c73900051af63a586bc877f1d441df46f58ea21bd2378c7510de11b763a886dc8e2b1d4438a472b8eaa219a35bc7550d6d1ca63aa87408e1b1d5438646cf8ea61b3a37cc7530df1128639d84a08e431cf425043bf8e520efa36bc72d077d1b4e39583be86cb1c841b240498dae0122367c6cf00911b06369804880071b0400146bd8d7a000a2e5c6850a6e172c2d84901852224023f8c6210fe123be31288ee897f143c25f48898d2a2222429c51910a5238e28988e2902b085c40a494985a61a7418649478b22251624b84ce928718ac19784dc86b70cbc1ad46d58daa01224a0c09d10ef000c43b86de927f171c2c58692927b025c13d493b8bf217b426146b78d6e000a49cc023038924de2c88676926b06fc0674933894e05ea498c5ff09bd24be05682848d67000c0c586b30ea61bba421c843051524b6131825100a124ae071829e9253063413d471b83ba05ea35cc0e300061ae4373470586ca166438d87550e8d1bb6382874b0dd9249e31780af05092496301868c8a7f14fc34681a31247180c14149218b4e176a48fc0a907b5247601780d89237115422988208dd71bac0244919894618ac273414d80920534375c6cf0ea61baa48bc57909892456026804b05bd070e0e1835687c316a434543db87b617ec1f04913831a09da36ac74b0da924461e684d0921f0a5c182490d830e1e42485c6150c2e1e72484c57f0bb511160778444920f0a4c187490588422112481c5490842196225fc4a3097d24061428283014a215247fc2ad0b1619da47ec417082a0f6247dc38306fa0d5247cc2d1059e014247bc2ad0fe51e060c481850f0123d60c287788f0706143bd45d18ba2142427c87828ba317443bd483384ca20ca29fc6290d1e1a34301853f0506069c2d748f385b20b6c02840d78152035a348c02900e11a3e34885f70d1d23c62f68688898b13142f884be91df06942d684de91db145c25d48eb804e072a474c6330ca9236625188d891cf099c18648e58bf217b431484bd0f3d238e2f685f1034a169426f48e1805a073243fc5ed0be221fa224c3bb08920f3a46fc6330cf123763a986b300051c3e3a8870e91b707fc2e146cb8ea21b2a46cc6250b46137241dc28d1075235e12c830691ab18e4469c42d0ca91c8e3918364906f0e6419f421d850e0a1410e883691a317dc141435b805e0d6a467c49d093e200a464c0111191233604980911011232e2a484c2919306340dd48c7812e2316311827891870c9c26847f784be093c0284247848e1fdc02448c187ea22ba45fc23b05d11b463688048917b08cc17448bb8c8a1f4245cc12501d922de0d38282916b050c17448b3870e130a458c50b097922be1cb847e915b02b4143471d8e3a0d9209dc13b05cd048605483de80fb01f409048ab81520a12454c50f0979229e01f8102818b03140e248a58a3a177a451c19f05051c7e39886bf86ca1afc38f48a1807e07e244fc191058209da44ec21702f2078a090c12101d9226e18e84c09133072c25e84c1070a002c19048978a0e0e5c19f489581520a1a449c4a30c560cbc28684e29123156c3fd485b8a1e071a42cc8590cce0e0c42d488f82d20994149830c911b1554329406b823e01ac02846db8006023435987530db5222e05383dc9113167c2b585d4910f02940284885825e0b9a441c4210ca9220612a805090ff069c271487d8b46069c26f48478c8a211a43dc26b04ae014238cc06b042a014235ac6b50e320d9243cc0a9065e0f7a43bc7550d6d21d61ce85c890e70cd428a833090e318cc32948598cd619a42b5857b10b119f619e8059067519ee33e85e10cf521be31f829a90db1f34435c6a10f8d19be30e82c504f119ae33585ef0cdd21a62c885c0903f1a6440f48678e360d92432c6290509218e22f86270d19218616287b490bf113433c485d8bda19a242dc64710b319241b5485785aa0b5c028485583460142429c25d039d214625184ba909f160c25e484d870a0e0c332484b834e072a424c6450cc9211e2d1868a8ac318cc2b08652908b18e432a484389b61a4a420c19f04de0a1a41fc2d30c521a2a41ec61704ed20ee0d18835906a0b3c41cc5fd051120de08e8050906b0b3c140483384a60142418c57d0ccd20be31383dc905b0cbc271482b8dbe1b963aa86e48f131e2412c825d0f611e263c482670f2520a630685830ccd209e28d81c88f5b1a5c3d648258ef61eec28c87be90470b1433c482180920d9436887550e35207e3228666903b128c28784de8f7b113423d47b98326133a1f8c3f10f71174627d87bc8b9f17442e784bc9037004406148198c4209ea36cc7170d8b012436286d8902f05640b48050902b05e40d9481384c20c2a408c15d02de01423f9c6210fe5203e2bc84bc901b0524173480b82860b9a404c00300921adc3aa86d08d77000c35cc6bb0d71201e1e083e2900b15d425e480380060d9435c87510e3920062a486528fff1ff42eb46c380061b1436147fd8a921fee31c86528ff3012412487f78d9e1d4c38047f58a26069c0e647f3832609da3f8c1970b26133a215c393085611fa3f7c23b05c9) (ReplayFast.packedGroup 6 0xd2e1a58330850320e414048b3864e186c22684cd0bca19d2272c62b0a2a0cbc272481f8b06207a1c6c38d11651e1e47a878694c718d42a8865289370e5c23c44998932126a144c29304ca094c47c8051014a0a2251ac62514c5109e2138a3494cf1094225847893ef18b44fb431591ba1c2c18a4a658aaa21c2531c5ad05aa1a2a425c2911095298606c811b01a9297e100847f08f6017c08b86c094bb1bd43604a5b840607fc2674a59850e182441748478d2a18944234a558306295252bc1830d75295604486b694a7142c528c4a30c1a12ea527c16302aa0142526c579097e07e41c3c00d070e0c82501c60d1405292e02b80590b91292621088a6924b0b4c3148309060e249438c48d98a162362523c45f0d361a22522c5a30c4a1a24095868a9487016402a847c948327c41e7475184ba175a380c2b705721b1436787010ea2108c2148a2b0e46092451fc6350aa6194a3a8c6cf0e02195432c86350c6e1d444108563049128f6097830c947709143a8c5590ea128e604b80c30212231a0c7c191031e202249ec621127927b64f680c2946f108c51ac6370ca928ce32a865306f2108c38e4a3185ca0ba44fe82b702962082517c23f02960ba2516c6d1010e1ada492c11b023e2492510c4530c36164433a44f789ee2882515c2310ea2208431a8652945316542c78820928f0e5c4a34869872e13d44344a27807a07e40f8853b03c528960c684d2944713d4510c5930b8d251e27a8327067d13ae2758946924b24941424a1f84de18b40d5828a894f129c26084bd0b020c8250ec39708f9286e1c18322943324dc2f284cc942f111c23e4a15864e134a509c63b1425263e2a5898e942718f44104a1180220cfa507c5e90999283631e867492c30e744b04a0b864e1332504c3970a0e171a503c6010ccd2816132830e940715d433388590bfe12ea500c4a309c5201628c880493ff18e43d249fd857204e417346bd84f609dc35e81130dc202724fdc6b70e260ca2440c269110127e638a871c80ff01fc05a49f7851e23e44fac283050a06b444349e5871e17624f1c26f121309c4004426384c60e9c48445ab8b561a2a409c61b089a19d2374c29b053a14b407186e90e4514be29785ea8daf0b143f942c185860b0436040038ec6229c31c86d713c627943e68003030a194c3c6808b10260a843b749e58c72279400141058566041417348138c7214b42a9829b0f1a0ab44094105820a0a724f9c2030e0926e604989b893e317a426849ef8b3e192c344449b8e3a126c35d49ed84ea06ea4f5c22d057a0b924f4c20d10411b5e3b188a70dae000e31c8185108a194c043817f06f2000c35d86fd0e3a104414f829d040a075a4f1c7a913af266c4cf89db0da2021c4ef46d78c720d8c4eb87a913ca1f34353869d0f8e1f4430888710a5214ac043817f0cea17ac361844d0dad275e31c89e30f8e279c3e6869b0fa2275c294887093cf18e44f2c54d0ca5278e0a482e9010e08fc116899f13c31b444efc17f0d6d277616286768e8b15941b2874493b708fc4ecc14505d1275e30882b50ced275611285c293a705dc2f549d187f21eda4e7c58f0ced10c638f843090cb0b4c43249cd8ab219424e5c4a30a1a12f2453c8a70ef927260be86ba938f051436049c5826a0b9a4e1c173037526fe0ce81ba914f229c3e749b9858609e2453c763114e1d8c4dc81850f1a022c153876e937b06143c649b9937a19aa453c8a713721f444df89b90fa226ac0c287a913830a8c3c649bf8f9a21b435187a9056a2032453c1850f1a26f4453860d1375229e33686470c920dac04588a70edd26f60c2878d0b0626ee0c387c893731a6434b86950f521f1c4d8c9b10f9926de0c2875a936b18342ba866492c7258c4d1c58106d5258e4b187e08f2715f44d147918f2615d43c849b382920ba24d8c149135f090417449ad828211fa4b9c5c912e60e7436849ab856a26a612082e4934f127c26849a58d321a943ef47ad8f5a1ed24d1c5830fc1268635b86f2933f04d44cec2b305cd266e11682b105c926664cc87b50d2a1ec24ccc6990d461faa4cbc5830c1a19b243bc877013d132626481ba932b0424085867882a31bac0a849858c7e11444c249738b92170c1c98972932718fc16385950ced26462c584de931f155c38e498d856a19e24c5c2b512ed2626151897c930f164430c8674930b0b2433c48ed863223b24c1c3190a1a12ea4c0c0db088e107a4bfc5c3055a162c345497d861e0c2416887f6921b061448642bf857a0afc360497b8a6e16ba040c0810c1525e631f885e92ef18fc49b4975842a16ba4b9c58f0e5525c6192833a90bf186c42f49378c3224da4b7c6c10e2a0caa4b6c621032613c424b84d092d7048c095841e92d30a8c4b3c57d0cd52596225845110412546151895092c715ec1b54961872620824afc447064a0f6a4aec53312b7000c37e81d692b318141ec495784660b924aac019112d254e00c83f5112d2546334866b0c8e19244a7c58706d5253639b84568dcf1b9c071494b8db20cb21c2c4c1097a0e141904867809609b23aac61d04ed1d4e31285a909b91d46118854d10411d2e2d484a90a8d1d0612c829306090fc63a083f10ec11d061f683f90ec91cf61fb83f30ec11cee01180708da7112c22687230d7e1b4c361849b0bd51ce632c8653084e)) (q (ReplayFast.packedGroup 6 0x1f243e58b358b462cce44687cc965f185c3cd49e58c9627924aac611165e0e960ce8b230c2e228459189550c9a192c38683a506d610f441f43a5833a1c345918b3112aa193432585ef0c06185c309860f0d3e117c34787cb0f360dac2d683a51022123a4aac19d0e1a255459144d7833a135c3864b2f830e1f9226bcb2f16450e961d2837f06f6014442880af09ae0a2a597c9550c8a1f3a4aac69f0c2e2cc443188a185a61e6a386c19d016e2c8c38686450c9619343e7836b01161dbc2f08185165e194c3c681550a920a843fb88a08e1b2c8c3e3870d107f022c3b7470d9376067430987cb0c2e1e6c59287cd07ee141430a87c5016e178430784af107e1f3c59987b700320e5c4aa8341065a1c4c386831706ee10a43284b33912606b45278b2f920a000a596c50d09460f0c44d8008907f0b4c34c860d054a20fc34683890b5211941b54b258d3a168c41f49e58b5220fa45ec5a3134906763be87a9117a2c8c0ce89e5165e1f34592845f0d36185c30987cb0f36168c4d2868f030a192c32688f30f1a098c1b54b258c2a184c5968b24965f17843e6869b07522cc422f83fb1106122a4f2c19d117a2c8c4f287cf0c26183c3228b3108be2cba598c6150f892cbe34487cb0b461f32596c3310fae23643ec4b0f965a1f2a4f2c6970d361fa20cec6170c26090428289a905d2276c08480c102fe06ec104819c9363168c28885d4917b1f1c3d4877d163a05241fb86150c262c8c4d88b0f0f9623642d1850b165a0c943db8509003222f4174878d044a15e44f2833e965b1f143e6832f11b11d4e3e2876f065e110421c875306d52cae52b8a8e96530a9c4cb4b278a1214143df4b25830e1f52591c6110fa12c86479868d0d1611a42d38050924b249441f4b1f8f8e10fc3b747df8fbe10fc3bb4ad38cd215cc5694b1d93761df2589c11301851f9e58987e69637128c2604b19811e2c5e0c68b15855a0a02589c61f0fb9201e23288068107020c20f4b118b46137a587c5b713612c363e7878d0ede191415388289617111c50e4b0988fe103422c49b193621df254ac54909791516251880e883315140bd40f98bc2234a076c0f902061064076487f8a2a0cbc43f482b8a1e128c44c8a948f2b01a403781cc81c70c0417b8284813f01e4071882b013d1e463c887950af21fa2583c78d132e1f22582c7d50b061e3a581c47b06e211f2580c2b505cd2bfe11d8afd855e0b92552c32715492bee0c18a2c93b309144ec4af980b2171a57bc14b15eb091417449ad873a26b2579c08f05012bc61cb85c695df021c3614aed851a0a02575c29d05ca041432a8411144d2ba619383ce95cf17ac24f818a95cb05cc4044ab38ab22aca52ec559085e19620ceca5d033906be2f3898682f305e40d74ae3811e0f52570c60107c52b7e050828695bb179426748ab8c5e22aa56dc2ad10192b66039827a95af08e44104ad5812209ea569c43906d52b461cb85c0959f0ab44d44acd817e06ea2f1c5e304ed085610a85b0959718cc42f4ac98ae216141b543898cce0e243344ac78bc2194a41bc017106d1d561628754958b0a9c2c186490cd92b0e2ee837f0bad2b0614f81e90ca52afe2a48870957b18fc14e4abb8ad619aa55cc0490e992ade2b5836a956b061c3964ab388521962558c17f0d752a6e2bb856906d52a5e14782848dd71bac0a74a898c42064c13d4a4d8b4e175a4c8c18d13210fd62bf856d06d5005600a83f49457097452644a78c1a129a43cc62f10f1289e1228a2a87eb0fd441b4a0f8c3e283a416c28d1059129e00284a69443001451348eb8c7a288244cc8eb113121e61ff887895030a3454b44f7845e13da49cc25b127117f62fe8a9a804f146c0134a7b8a362a02529c69d14f5291e3148a88934b189c52341218c5e0482458c4a31161201630688049307128c4c148ed8aee23b241cc62f107102b631780ac934715d4529494f8ae6253a3d6c56f13451e4e4d287ac8f231e4c3c8474b8c961d2a4b4c6a312d11d4e2548752955f0b9417482b102961b02556c17903612aae2f685f907092aa61578278954f15cc3334aa5872e13d419d4aa3854e15cc3354aa189ea0c9c507ca0f07a52a7e2fc85ed09792a660d3862d140129d61328a749507160c0fc482d8a2a18b40d3832f105a138c132825315310d261f1834907b920b60d38515150620b2475c51b11d52a0e30385f9034e14545414a018a1e280254ec56f0ccd2a6e304827d07c52a663038926952f068c12981c6924f23e44938050952b29ac01881ca95270a94220866a91af0a8c46b402384ca008a459c4f50b2222ca548c4ab0342137a056c3c3015a0f8a461c399029611fa277c4ef092e230a547ca6314652a361cc834095170c4c4014127850e049c14145358b1a075429a40b184e202c2544c1a305b20a0a543c61f0bca13424f8c25b0047008c0e748a384de228a1acc9f107a5009e013831d06b12a162ad887095070a0c0e6802d11f1165e30c82bd0b2e19da540c027039d29fe319893694fb1ea411d878c92ef0b144bb4a7b85aa169c34544eb8c3213aa53cc27111f20144055828494ef00bc0e74a75805a073a539c14b05c60a6c538c17503fa202242cc60d0aea216433385ff098529be13781ab050d29b626c833294d7071c03381ca94d3022c3b148ad8c66234a41cc2711159) (q (ReplayFast.packedGroup 6 0x183c3e981a705b60b4c1468281050602a441686030ed61d9c592888d0ed10cf619e867d003500ee30a803b0efe069c0ce87db00ca1d9459185e10c1e20d41988a0112b21f523adcb070d1906765978b230c8a00ec30a860f16720b6c34c82d3164a0a3c0ce8a350546205c186828904da019c3bf80a9019d0b6e59c860f0eb602a43cf87d30522069c41c828704de1ea459182db055a1f1c44b829100121f3401287f4912f1784082829d05360b9457b807514e11f5e2fa8607034e1f5c4f1479f96721e7c3ad47d380761df23cfc03b01522cac3be475b967218542f087ab0fa61e7c156875a906b00bc28a884a8f3f185401d877f034e0a44591860f16560a0c45180a1014a181c2fa800914e61f5c49c87d503121e3a3adc29d05ca0b9c07cc075113100ee30b879b167200ec07c8b230bc2183c169828f166202a454b8a1f106a181c2fa860304e22c943e787cd0eb622343e4475b8bc21f3c00480cf0ca6002c465403b8c2e1d6c01d88970f3e2c8c32280f90d3206d430b878710530a8c4144897964603e434c8645146a183c16980a9051e205c58d80ce807703e4032803b10870a8c4db419d851e1a0a01dc75b164603e434c8645146a185c032860f0eba0b4c4f2868d033a11a41b5805114d21d5c52784410076040a3adcb2301f21a64322861500ca242c3b2828f124a0a8c386c1850f1d03e6032870d166203e41fe876281f31ea44dd875b16621c3459c83ff095e01942f087c70f9e1edc0c280f90ca619540bf86db084610a403a88430e8a14b414f4843935e26a457b87e713ce04e44f4475b9376185c3cd860d094612bc591864f16621c341f2860f0eb60ffc44b818510861e4445887cc9087061430a8613135e26a4084860d0f8e1e343db8af70b060e5c3f384c3041a0c444a5833a8eb718343868065030a1d6c2c189cb08111c363d4861716721c343cd860f16462cc422f80a9105e0f6c3048601117a210c4d1c2ad13521f32386c70d13751e7e0c3879e912f2c9c34a89f486871a541a1470d8f522ce459186170c2a184c2f0860f16621e6c3e380a913461f3c38685f310f204841ee87b7064a11a428483f3112e1f342d1850b030a194c3c68549122e24b418885d9071e0cea386c6170f3602a425186150c262cb43db88970e1a142c3e649a381521f1c322860d165a1edc44b89a30f99225e1f9824105d204bc09c814b13522824068820d0022252c44b4b2d90f2224c0d58b2c9347168c34a857513452ce60328762906b0a3c40b81ad10690e9613883a4966f02a414780d2966b15d430688b096670a440694b2b8522069c1404289834e0a22076c03901d90676326819c87c3192c1f04b1b861a1a340338b0788d201423a8c5130ea1268e251850b1346250c2ea85d7109a01bc1d9484f8c1a213a57dc0d301b2029c014805095a30adc11882e4958f057c02847f591021fd2539c1a7134a01443038a6b8b5a21ca4fac6450b46142c2ba8b2113e7175403785d6868723642ba89a306620d0c4d849a591e62402498c19f0395248e156858b088e1a3a010c02101b1228647989f4913304e45394811805601423f3c24114111f5e28788988f4314a44f947538fce186430d87d6833b119434640658c1e067403287530c26185c591869f124622843d0845f05a60a34346868f0c06192c40849238ea60194591869f0c2e067405b860f1262117c491879a92631a7c3078931121520b614681a7105a143c4158a81124f29ac2fa89269023291c49385af102209944a44931834e0b4c146892305020a0c23180b09247069c169828d12461a323a9c75310c7184c3e54753965e1d4c59187a9033a069c032860f1662117c43189310b461f3c4d2819d034e183c50083250f9a067428789d10f6e140c5638549098a0c4419e833b018216fc17449318c1e06740328b31103a24c43e789a58f92178459949318a2624c2439c4e710e6137a4acc88d0fb2144c2d184e0926324c44d2475380ca183c59186450d2e1d4c15682db05b22cc422f86890b462562510c50f1635256603284710bc201443d487cd01162c7c3b7829d0fde059406d878d054e03f2431c3fb0a2a0cbc4ac84e28ea7185403286970c8a218c3e240658c2601943e546838d32191449240658c2e1e6c3418b23033a02dc30781a705a60a3414185f50c062c9403286150bc21f3c3e287cd1442223441587c880cb183c0ce81a716461a0c169828d0506180c1408699146a1a34094883300a20c3403281c48d071f1c30987cb165e0fdc30a8b23033a178430781a70d061ea40a487cf0f8a28843db808716561f2428784a31402137c19285a30f9a1d4c1cb82e9044a28440e44a219126139459a87c8917f162c2818ad08d072cbc34182ad101a1ea2341cb23108e1ea445f878d01161dbc15386828ea71f3430a87c509fe1d4a45fc14910ff22fc3e647538a061f2444987b68d0705243e6819d16461d4c3db8683107d1d4e0a48b230c8a17843848421117e0ba458382450462041457d468381de18543e281a70c8a183c28a887f065e13943a984e30cd216b42558683117e02b4174878d00120894510409f821a027a4afc08f12bd25562b784c29143184c30a87d68e1b178454a865289af1a5433443a58786182a0cec77d033a1c3426b83a512aa185c45086130d3e1784598845f0d1e) (ReplayFast.packedGroup 6 0x256e1518666813b09ec13b8113013921be103886f053a19dc299817500ea256a1aac207058a19bc3aa886f0cee01cc0b9895c8387070c1aa42b995a229745d382b917292e9e4f3842714ba20845138b488b57192c2d54ba5831a20f20d7c61b035d2e8e00b8ba1848606ea4eec63f13b92e7e34582190a8d2e7631c85ea9737145c50144fd89fa218a491c097118e283c49183d497330eb42ee47a18c66184446f867705ca21c42dd87a096cf11341ea4835821220d2164c6530caa0de45b3874482230b2414e81110cf1210e421875883d707ac2e348598d4621625cbca3f0cb210a438e4b658b1a2d925cac42705ca0b9c0988a26972700ec31c88d50ca6060c36d8b9189622e1a163c21903bd081e163829b040e19da588c62516212cfe59f83d492df0f441e7809b12dd28d60cf8a349677146459d487d8c52144c43e4a6b834a29aa5c7c2af0fe52e360558008883f193420f4aeb8c722baa5aac11516a92e2e0b5881712152e2630a832709f21342589c10916252ae655c859a938b0ae44e2482d828a20b25c3c0770bd52e1615b8b8384520b925bbc7cf0f1a2e0c5bb87c697071e342388a3f0c722b04422808b0ca610442b18430970315dc2ef4ad3854e2cb4569866696ff025c3ed4b2f8ae22cba497c271125d2df60ba86ba96ef2ddc0f589b296f7023c5aa4b798e3a18dc5194b7796ee194a1b8c37108612dde31b8a3f0cb210a438e8b75810e0c8a5b9c6370852200a20dc41b08dd2dc61c785c08f2b168c28988810f2a17725b6c62900a223cc2d6868a86930f8c1a483328f5b1eb44b1856b0fc12da63608b630ff129462bb85170ba92136426858114a12d1627984ce8a831a544b3421b8a82086c2d747d391021f4a592c5630cb1271e2af865883a7074c43747d3805a01c2191c1810d75053e18c8b688217271c3b78b25029e10fc2388b6f0f1a042c3e6886d12cd042e4e38b25056a11c430882e50462042c3e9414f8f9e18cc19189c7056a2c942388b6d168a18440a743238c22271c15a8b2508e218fc19149c7856a1d943e48b6f138e184417282e7027e04c43fc82030c7e19da5b7c1890f912d163088b4496db1f3c376c5610f91053e33b82e505ce080c02d899504921bb40a74b6b84ee09e40cb819511991ef61f587bc96d315dc26247a190e223a41bc840d0f411c8e2b185530e452d9e2948b65893a13324c8c61d13212d8e0438ab0877710341dd83ce96c308fc5a44ab78b2213d4266457b8af62ada5afc42f0ca92d761bc86e896b71f6c054876a96b3041c13c4191832209da086c10d04f12d4e2878b5296432c1c2e3410b85ce0b9402d810a958318e456045358a9e14d2278c62109e1269631489a486b714541ad4ac58c1a2b1240fc60d103d1c1630f8704958f18645634a198c322862492c61f12492a863148b20928b187c55045358c8214d2001c1b5000513c62788944851318b414448a18c5a22821adc3ff06b52aa601d8aa896af00ec13d40ab84e202aa596c2a716591fd630687f489df187c27744d78c8a135a2a2c50b0a892b1621c8ac4903f0a8c40f4b55807609e24aac60d12a90f8631283e08f2312bc3c84179842e05e25a9c4a3109d2d4601481c4969f14140dd4b4d8b86171c1b9839e815f02bc0284b4b848a2d2609f82e8968f127c2f54b458c6619dc5a2865286470c8c33c48958c5e225252acac90979271e17282e7048a08c452a410b82161baa4e1c135138d26fe4e189be968b16ec17249eb807a03ea431c01903750c8e4f582e70216218a072c84d064502ae05580e501092d0e01480d8968317e42a34b3f8ce6283a59ec6dd09f20c9c33984d2916f18b445b49918eaa264433b4b3b8af2177a4f2c37308fd0e2e1c581f88e4f049c4f246cd8d9a1c9a59cc3bf0bd52cc60c381850e892cbe25284bc965b11042c3866c964b03e43e34b238c7a112c33c4ad787ee1d8a518c9fd147e2b5c5184ae584f201cc572418f802e063a572c2e505ce09dc02d81ff15c92956098874e9433164450c4955894a2552520c7a30f3a22cc3cc474f94aa1b42382c3e709fa0c9c52046c5889a0f9c24d439592c21664382874f072a1b1258dc31d09892b1e2c88ac6945328a4509867692cf0a9c4b34b17814e0f6a4a2c19312892c1e02e86ea94e3016c5384ae38996171a4cec99b13c104e609c899c958f133c2f28986835f06bc1e8484b8a1e212a492c3d5064e1eda36ec4f9064e2b8c492408d8dba0232556c089156129ce456877094e3017c23e4a6f830a1e123a3c7470b35242e48587d094b30ef403983d2946b071450fc24d04b601424fac1a30389242e48587c693d30b9c172805b04521baa4f2c8810389256635b86f3033124961e785e70bd219e458b84d0921703e43d448cb804a057c067815300a1057e014815f019d22f60a98ac690ab21541404885910a033a44cc63f1319225e10b8aac90c70b94173823f0dd51d960448ab113d61d9241ac0550dd520b611c82e88feb15d428b84bc8fa718fc33c479f85ce04bc0678769804a00223b2c67d05d20b9c11f82be8cfb04c409f86c08c1f22b43e745e18fa203e631f82b516020a7407c82e485b711b41f1419d8c5a29ba032c575116100ee43186170f3600ec591860f0fa6069c598845f167202a414883fd14b100ee30b879b0076067459180650bc2)))) (q (q (ReplayFast.packedGroup 6 0x1f1a0b5c16b0f8d05be0b787c682af055c3e3415b82b61f1a0aec15d0f8d116e22d87c6886f10dc3e34435886a1f1a0b6c16d0f8d0ff61fe87c687f70fec3e3440188021f1a244c4890f8d0ebe1d787c6890f121c3e343ab87561f1a1d4c3a90f8d121624287c68907120c3e3446188c21f1a231c4630f8d117622e87c688bf117c3e343a387461f1a21ec43d0f8d10ee21d87c68d371a6c3e3416582ca1f1a21fc43f0f8d120624087c68d4b1a9c3e346978d2e1f1a34fc69f0f8d059e0b387c68d431a943e345bf8d2a1a84485459b8c1a16044c144d58c560cbc27143eb87d6025c1ea42e387da2ba2124c3f702920ba440682490cb2195423f8a5f156a18dc1b985bf16ea1d12124c14907ee00ec04382e9101a08042148423003e2de435f83651006233c5ba87370e0e1d340b982490b36011402b8a7109aa030c1e68458803f0fdc57b842308520524174880d16f20b8c51386cb003e2c4a5b9c4230852021c29389b10ff529f653e87cc93632dcc3a24991874226c23a5c1d10e9521de1628990808f030c43b8047008a2c4c173824a818b205c0d180c510751d6e529875a844709dc14d818d03a2088a083c03b020e09e253bc51d14ed2b7e1388ade939327240dd80130d812fde2c584e69137146c44d4b4382d22d0a5fac8bd019d2a1e27a8327150d2fce106859a97e3294c0284bef8a16128c5884bed8c4a168c3454beb8946182a5f4c0a501a52f865f0815910f5028e19780a297cf168c34449a18a261a8c133856b0b3a175a330c3050cc20c3246dc8f912011656165859511b620f20cdc7550cde066c04889a097cb125c01d81310e9e0ac452d82e4899f162c0b98177099d04c6159813105cd25fe11d897f0fdd2f8e2d1851302571a2c34485d713e604ac10988f305b92f865ee8307059e205a5efc8f906192526147894897bb0a3c184830f04d623e25edc42112d12a763068a9c97b30a4c17a8833162b02941404a258b2213cc1938a251629277601d89dc97af0a4445b46858bea17c431281a705220a1c14180a90d0a21ca572c887119503b6148895d148e269445e804b01d9041e0838ae491ff23fc1414bd584ca1a425e9c62d05152e0e39c80890645269e19489a6905b20b40c0899f145a0ac45c14ab594c6021c0c486550cb218dc0c18ab4979b08dc2e142db8c5e048405483fd05b52c5619384f90b2225140478b15143129ae2d382d50d1d131e2638bcc92eb131c4ba421b898e086a3e5ca6b0f9522a645487ca90fb21f43e54b1196221f2a4bdc4c712f50d2626383488f2b1e543e54b6d96da1f2a426c84d0f9526464c887ca95232a443e548b7916e1f2a54cca990f952d4e5a987ca80cb01943e5484b90961f2a59acb350f9506760ce87ca85130a243e548a191421f2a40ec81d0f951f5e3eb87ca8ea31d443e545458a8a1f2a3a9c4c70ea52cae59587ca87c30f843e5485190a21f2a4d8c9b10f950d0e1a187ca944328843e5435b86b61f2a439c8730f95225e2638896905720ac3e5487990f21f2a272c4e50f95280650087ca945728ac3e5494392861f2a458c8b10f95211e42387ca948b29143e548d991b21f2a4fbc9f70f95260e4c187ca9397272c3e5474b8e961f2a471c8e30f95174626385d0923324643e548ef91de1f2a25fc4bf0f95216e42d87ca9127224c3e541ad835a1f2a0d2c1a50f95136e26d87ca89b313643e541a183421f2a0d5c1ab0f950cbe19787ca8b4b16943e545ad8b5a1f2a2d4c5a90f9516762ce87ca895712ac3e541a7834e1f2a312c6250f9518ae31587ca8a27144c3e5450f8a1e1f2a28ac5150f95148626385208c5b18b43e5450d8a1a1f2a288c5110f95205626388148363131c0d845af898e16ba0d9c4c70365139e27387ca89c313843e544df89be1f2a271c4e30f95137626e87ca8b47168c3e545b3898e16ca254c4a90f95128e25187ca866b131c19a45b5898e16d228fc4c70a3d0cce26383328a17142c3e54523898e148a5e8c5690ba92f3e13385190bbd2936185830904b20a5a083c10705cd0e061c083b4906317dc2f686a31061248e21389e7124509461288a4c90df18fc01d886e979b08842da492394ba248a5e5c2b50c7e1fbc4374bc9856a2f1a1aac63f06a923261478305044a1fdc05280cf11920a025e3c63f10dd2f161ce82430b912a9e1518aa6978715545e0c42d0cb122be01d88450c7210a421189e70bd60d940bb84a085c708c417188af143a108c08b8820818f205c063883a977f0a8c4cb4bbd805e0a4c0e74b7394ae1c7206bc3ff01ad1d6e31388570eb52a3e0c180870d762a3c5318b7310892eee01281ce9773067c0e34b3980762ce25dbc2a310b12676517899c928301cc4a04bb58d2a21225d9c637084619420c8c2cb0321208e31f88229763189c3454b5d861e0c24168883296a30a44137819f16a226924aec291014209c40af89a481e718e4157861704f20a7408282e70ca6195403c841101e62d721b8c55b13ce194c32c85c90c6e11dc1b84923955a1c72382c5790555185630984f9064e248a284c5090c2a064c19387051712134c227849f0bc609ec106809912b92ebe31c803b108a298c3298379086212c45d6c40f0bd522a625188a89637146c58d48b9883a22e25d5c03b0c7e17aa5d4c22f04861b52051c3c301460f7a4aec8371011) (ReplayFast.packedGroup 6 0x171a29fc6290522257429f88a3117227ac00441f783ee0b92402c367064225520b2c16500a112ee25d837b0ba914ae43d82ed16790dc62898645108e0a1c522845d06e222042954787886a16ae21d836a842705742308490841f084c1078b410b551dfe246837d09211d9621d86648dbb0fb422686dc81c323e40b7890a81bf037c070880284a3168c128812b13e601442ff8469066213723a8c5a30a222644095864d0c960daa38fc25d11491c360988ba705622e5210cc5a30ea1047608e82188e07184446f46e9925a176a2cec15d02de0142023c40b05c21f3402382b5011616743b787cf087217da023c40b0f9a1f44326865b008e1f2404f845d0f1a1f343e48579133e022c0438b0d0c7219543fd8379077a1ba43be82ad055e1464472868c813f1e340a4808b010e2c344cf82e70ff62674157809e8cb719341438bed15b61172023c78d007602dc3e684ed092e196c56b814905d2021c0c3818314b6295c4cf82e70ff21c0c157805714e225640618911008d196e32d8437107d196e045876f0a822ebc3e745f78f9e1684085865b0afa17da32dc7cf0b42042c335883f0b42042c15385f7905a1e322d0c0311369167631987a910e219541bc86330c220b9c172805b0cee26542948203104114b638f84328a570e8c1d7805106d616842b585d689b30ebc2484227832613f40be8227046a2332250c1670615113e347862911e61a244f782630c9a0daa10cc21900a1106e1f6832709de063450881c487af147457b43cb8c4e117c346409f8f3619c43be825d03ca00ec2db83d70c720f6c3b18ad70292022c406865505d20ac415984230852021c3fc89b114e2015c061852d0a560a7c2f583cb013d0f6e3148b510522073c0128029001223cc138890087af1df428c85130f9215441248b92877b05fc598852d053e0a6c08780750d710e3649688810f1a255c3be437188c61a1c44085dc863f00ec5c88a56860300ec18040c98c5a0322180c365100612845c342f980760794180810b056a0be2180c8e9095e18cc01d81e5131a18cc206865305f70de4294874485f318cc17282e700b6080c4ca8b6885df1ea417780b702160ad417d42ef8ec60be417787a885f31ea417c87a910d61d944ab8b1f0ede259c3c642fb966a0be63d087ce85ef0ad417242ef93b62d8c15f42db8b3a2f42143c62517cd088e387871c842b07742b981f2842323c433341f785d204242ad85c306e208345d34101864e0f4c1ea83bd089e2022066c58b09b903260d3881c8067140c3bd40318c92191c1b585ff0c1a1604261831f07060dec18c838d16ba22ec322864900662014454833301920a9454981010206293c0aa86a100fa0c040b1830302c211b4204883b07b600c452082f50389032631886010c0617fc0668a27042a17dc30188da806707dc30685ff0b02130c18f8319097a2d7445d86450c92191c064865b054a03341bd86310bee180430185ff00661ac417782f905f6205c108879b13ee0a0c291821f0bb500ce1c1837b0c62180430185ff00660856108879a8067180c2ff828f042a029405480a108360024247840301b2088c019817b009a0782111c1ab04fe148c43d830c842b0a3c2fb86010c060a1414380d305a229b416d841b0806123a108c66f058a1d54047829d0536063406d81d102f6021400440c983ee17fc3068581097a130c18f838306f60c641c68b5d1176184432286490c8e18c42fb86010c06193c33588590d42148c10880c9042a229c05b89f70f0e04441aa866f058a074c4bc8940842b184418082f7042a205c4fb8787058a27742c58222842b1024534876f0202055403e846d050a0f743c383310eaa0634273858b13b9032602685b101921ac452780cd94d21dba064c04b08da229c0388215051e0334064878707ba0cc427382f5831a1d5210ac04b060a0ab448a885f042a1c343bf4215912a136416d421186060bfc17a8215114e084403380d9019e100c04783d7115624644948786842300cc13680d9019e084420183d709cd219e027886683ef17fc3068581097a130c18f838306320e345ae86450c8e17dc3278bb7054619ac0fc81f704b21fdc12f830305fe085444e85230066229c2738331014f029c0674b5d8f522d7445d8b678c221df415a8185178d26ae4d587cc96bb1ea42ff880511761924323860d06d61f342c0898b115129ae5358bdc96b3164c11585c6923f0ff448f4b43875605bc2484b3d88c61a3a245c3af10ad01b6246806d09152c4e313845f13dd2bde1d485de95d3117c48f4ab788be1a2230ec40102da124a1aac61d06a9289630c8b3c92df18845b546dd8c321b72311c61914491856311896e87df0fbc30a42078c7e081a088c63f02212ad60848b5885c7187c17141918c3a06423cac04b0f29043630e810c818b0a4c0624a6b851e2f82283c5071745186e30d8b668fa7012c3e94a5f8c322ada528c2931685028e1ff80a2944f05a45ea48238c3a208a485c28d16b91f1e1d08a508e9b1a7453546b1809a2e2a354c519122d16fe35185be88e311c435446ad88e21ab2201c471080510262388408880b11c4202444388e2110a357c4710d5d1a9e23886b0876711c41d943b788e20eda1d8c471076111b6238846c88d711c4235449189221f1a247c48f0f8d123624687c68917122c3e344938926)) (q (ReplayFast.packedGroup 6 0x284c36383750682063c00d4045889a185c1f4885f0c7a19ec31d88c5013609dc10585e7079e132c1ca847908fa06342c5832509c213a45658045148605041a083750a59017602e8478808b011422683e910be19ec15385e70c7a18ec1e78395065611e438987150e561d241bc85c90b310ace352816d06190a9e2268a70820f0aec08340e1851a1a8448580e102ba20cc1834251851a099c12886a5060d094635280e0845b1afc4a6421d812e024c36088cd0e2a269a10cc013174108162df86ae83fb022c3b640f98ca6179431a8637096a1964044837515160c52076c0d701521ac410e40ab8e561d1a04fc0a102be02ac028405593fa28bc360822d056e0b92023c591141e286458c84d2803f011c04f87cd01da1f4400f877d04820ba44cd82e5056605fc02a81451459015600f877d0076027c3e68505030e1f240bf824105ca0acc0c28afd13360ba407c8b4b00aa2c3436d89bf0c72279c03b86f70e4217aa07cc7c90d822ac45568077161a22bc375401f8c4a007c3b180f9055a0abc3cd81a705222f5c59588a30c0609c43eb80a500121f245b68939039b06243c640f985ca0894083879b034e0a445a881c50052009448489a4803f027c3e6801f0f360abc07c401f836a027c3e6899f010e03e404582ad05620f8409887c90a1e2a644168b0d13ce1fec42285490ab2007c26288a9086217bc20583cb06d60c64198413194ae270c57a86c081f3021c078863905ca0b9c09d87ef161a08c44e18a570f9103c614d82e505ce021c0fe81750d76270a076c7cd00762f2a04fc09f0bc209543cd80f10ec6196c416878d01da0fd410c877c81e303e43be89bd01db168c170844f01da15e44dd40ed8c4a1d44128850b1375027e07680f10fa2168c12a879b026206143c6844f08ba073404f864b07460daa04fc3f5013e113a0e6c5a3148a2fb45b682ad075e255c1c6878d07ea176a098c62505c21df443e80f90bfe1d8c5f1865b07ea2dda07cc87d034e0a443038795114103c607687cf0c7216dc170803b05de0ad43be81070f3619dc2c582f901921bb43c640ed85c2193c07687d105de17dc3be8b1f086a1e1c289808b0af612a4085860d097903b631285a30c8a0dc4344877d08be0d0c4dd40c189f2282a04fc4630dd1011e10285b701e2011c0da8b67133606140c387d102fe1f245868639108a1fec1bc83bd06c610442b2829f0e7e1be40eb404781e2081401d877d013e1f2427684970312060c3c680470f6e03044e880ed17921f42076c77d013e1f2427681890f1a19c40768baf14c60922076c99f010e125c3b787cf086619142a08b1f1186052426782e681831dbc01d810b0db61f4403b85eb0c6218e43e78ad3054e17d407640478f9206243c6825d0a3a011c3b1810b06dd011e28e81890f1a09742db80b7008e0fd42ef83d7071e0e8456b814908fe0dac5b98432813f1dbc09880c101f220b43c6857907ae027c2f040f981821dbc09885190ec600bc07c87d1056a0734083879a839b0a444988bbb039a00240d180a117e903e63b1851901f20abc1ed879a81f31d8c017851903920f6c0c6883d0f3503063b781310a321edc27c80c10ec603e41b7c7d107b609a63cd8255855e041a07cc03b056a044407c89e9178d03063db85190b6e2744416878d008e15e43548b3b0bae0c441c7837b06820dac060859f16021f42098c519044a0974134825511021e341b78afd05ca1e6c15682b50fa218a409889010522029430385f511960e121b7c25d0f1a2204112882d05d21d8c097802f15fa1e6c148813f814a033a098c82d0ec503c61028131027e0b94173805b01e20dbc55e87d086df022453481070f360dbc0fe8298883713b45f2413f811229a409882b5055e0ac43e8879b06de014c09f8b6105d21df4112805f052226941ed8a770c0613a428c87b715421f2420d87c486df1d3c36887c913be1adc3be81810a321e3412e83da840b1f34279898b0fa214fc3e78645040a1f241b78089026219f45a584ce8cfb0b94173823101e219f45be8298899f00ec15682af05621e6c36886290d6e133c345436f8f9e1c3430686450ede2c3458f844108721fbc0c2823b15fe0dac156877d0f3612942b78629097a1a2c28d858b15e21eda102c7cd13161f4429f87cf0c8a13cc0c4818703061e343be836f17ca08143b78b1f054e2b4c09c85f501da28b411889b281db1dbc3b186db01da01cc397436f8c8a2d2c122876f05d22bf41538ad3028a1e6c2fa80ed0ec508163e681870efa06243c68183092e262c3e8853f0f9e19142798be50ede0a9c5518ad30cd617d42a48587096a0dac20582050c820dbc04380730ec603b4397caa90f350dbe36d8803133e28b41b782310b91081601d81050bd601dc35c86b7053e0a7410286d0886706243c684210f9e00ec3b782a7154619ac2a48587096a0dac1ba840b08661cbc3988a570d7e01dc32085ea8e1b191430688490a92160c3c68aff12fe18a43cd453f8f9a00ec31c8891108a1fec446810506f22bac158853f0482091451d86cf081e1bbc573453f8f9a13cc01d87fb108a0de457582af0f360ac4156870d084218e408289e71122262c3e882e90a7e26cc0a28431145a103c5a3453f825e1dbc3c687cd00761d8c29f877d02fe1b6c03b80750bd60a7c0eb86fd0092017402a84c98992) (q (ReplayFast.packedGroup 6 0x65e0d3882a8203064c31087b91032127c4664015864e005430f893d012e06540cb8100874f0e9c2ef44ab84c21e32228c28d0d061f42111c223062d1136226847e889f112c506444d881a11f2219c209033104ae52286250b46175c43d812a88370c8c5cb416582ae0592209c23d10e903162c880c485371f14022879a83ab06143be41d38c8e2a7203cc63f007619bc14e81d30cf2261403c84130d71043e1b181d50c820a7c14d810f0d710b3631f887684f313cc2c88617143209e44af867a821b04dc166810c88330b1431f829d1302208a092c41d024a11aa1fac5b70f1214742eb431f8c6621c42a8855f11d20c7c2588bad0e390f8634d8b12823314c4297401d803a2d3a086c093021a114408c43dd8d4219aa1edc5a90d250f5e5bd80ce865718e419543d58b82080c12340cd8a9212e425b80cd0b810b8e22382e287a718d431b871c86eb170c1ba85c08743025c5ab41b7844a06ea04dc6df048606dc368809d013609ea1cac61709f61ee21acc03106b1035e40b881101ad046e08d805084ff069c28a827e871b1a941eb437786ee0dcc1a0437580be091a1b8c69d0e9a1674247436f841a080c17242f98a2a0be21acc60d17d501ee03d8097077d0d4e352859d06190d0e1d687d285fb0a8c54142a7861a0c1c0b382aa851312b420c860a84ff0a3416888f910662382126c1110d8106fe12e8a7682d7117421a848e82432c442d185110662139a056c1a70c5a027c1e48291134a23cc30382810f96221a04fc2910f8a02a43178841015a0484156816b07fe027c19981a710721e7a04fc7c5037e048413882911072068c04f41bf8f8a18bc14880a9108200240128121055a2214056416b82d6048409782ad05ce02b20b5c7c501522cca090c7c50c5e02a414888ab0c1204841fe83dd01a611840b5885482431f1414888ab0c1209340548b2b09da184c24b8281031a02b425784d1064a04841ff80b70216068c317892f108200243e888cb037e1dba126c24d0f8a0a4445585f50c0e278c44d87c8849b02b43e280a916560a4414081a30c5e24bc420800911961dbc0df85e0824704bc50e40ad806a1ea204fc29101520f0c04f8085015a048c20e80e883f7106c1228b49083501be1488ae4804f29ec0378026837f1edc19982910ce218a40bd87c5015221040d788b507e6050c112801f00122354012880b0f9e071415685bf11561f3458585fc835f0ff4574417b84e205ec4d287d082f700a4050829102f61ac4067417b8052028413882910c520a141568884827f09344fa40c785a22c52062c63f102500d606280c70522033c09f80c5006a0a4401481bf17bd031e09f81a3006a031a09fc035018a242c148834310660bb458a40c7814a09fc4478050818b0a9c0624035806a031c0d1813e82e30fb419384f90c260d6209fc8170522294444380d2818f04fc144829104e62f640e38895038a13a4008802f004a00a44d288f912020a042fc808f0142029402880c702e206bc004817b03b21e3c2b087d50a3222443ec41af84e60a2409f8291112a2f640e384e9038a00bc0128029134a23e448085f90502023c05080a500a200440638171036a06bc004817b03b21e2c2b08891104906be144829107da1b7435286230f9905c60fd8753036a1f743e18009064e0fb40b8817b03b218e43cb83590caa0f540cc87fb081a1bdc39140c785c2031c3ee87c30fda0fb435089471331031e04787c5018e1f0435186a10f7e0fa422681ae818f0fb406386dd0d4a0e32063c6dd0d4100d60638291006a0bf4063829110662f64052893485fb0c1447c8029038a09fc06740cb84ce29da01ac289018e04fc14882fd05e222ac065802f08022ef41a98a770a360714274818d033e0dbc4d288650d321a440508371006a00221b8c7cd0f921dbc5e187ce86df1f441b787d909d61f521b7c44d158e1f32065c13f05220bc445582fd0512031c1f280b706de0dc405080a5019607140e7818d0346067c1ba851f00a2252435185d30d22002401a803707420e541e987bb0f8615843c543d389de1b743f2439594e61f721b8c13f05220bc445582fd0512100c15986a107290dbe17882fd027e0a24148836f038e2ee40e78bbb034600a40658051120217ec54f865f171a1c141ca436f827e0a4417888ab051214641b8836f07290dc628c813f05220bc445582fd07ca0a2406581c5031a1edc3e684030f8a1a7c54383710fa10f3e20a846a8743023c3098b5b0f820c9c5c485e907a50e5645583e510ca0a040c687d10f9e1edc3e687c50c660dc65128936827f0a441b8813f038a031413e80ce871b1fa43f687c10c461f6a1bac2b30802147a09fc371052220cc0ac813e86e309c41378768808f13d401d832707da011a144c291034e0a240e280250052278c4fb436f88061a821a1c291038a03140148bde81e318fc15a80f08657194c2a8831f14650c561bb83730675056e0b5815b00a108a609c81810d7608a455742a983ca0aa2114c23904521b0217cc4ab03421352177c3a909250aee3298377062d0ade200891c854f094c40b4045858a011202ec05d08f5092e25184bc82fb092c0be86b6831f1a8c50141418d461682022c8c7089a0fa430b88c510be19ec04d80990bce18f431d858b04ee0f3c0c6820b064a132c270839509d211e402286cf0c2a) (ReplayFast.packedGroup 6 0x26c4cc411381322354089811f81161daa089c11301321fcc15680550b16191434c8bb10d161a3c2f6808b036a09cc4218669052e0f3c08f83088227064c3aa81fc813704f40c9858d043210ac10e8821072e113204cc7f3055a185c0c9827b0eaa2e3c02a858b036a026c0dc811314d20262089c2ad0ebe024c3d98097022619141e587aa8133089c089868f08be02642708b7f0ed5089e3f687770fbe059c45341b98136064c3f98755171e01542c587a9030a1e34156816d0fa2044c34784630fee0c2c05e87ce82271e4c34f87b2815707a42ae80df053d026e30b819300aa026c05b8755113e02ac080c17f0cb502ae49180aa8137185c0c9875500aa13ec3e8819304f61fcc16182ad0eaa227c5c7858b020202ac0898ad50f52026c3c68a3f139208d455c41138ebe026c4db40ab8c72109c32986550a5210bc05541018b16064c2c688910f1a04043af892301350406448878d04321ea404d842714ba208204dc69f0d1e117c23187f701320a8425040998eae025c3b84093855e218202fc17f09c5015602f80550792040202ac055013613c404984fb0326044c0dd8237048202640db41138126015402f80b7032613ec30b81b909a6044c2e38339003a1b345a641b78f1a1f6c3ea87ab160a183401886a112b5026e049809b032613ec30b84d300be02dc02a81b90226170c2e3855906720e7c366801c8227090c57c409b80be13ec0c980b701261fcc30b8819022606ec5d486e1013613ec0c980930376026611787f31032044c12186c101322ac2049c3350126017c080c0b70326185c1ca849f09c503961d485170bbd024e3e68395092e039404987c881cb01540c984fb0c2e1a6c544839509a617941e686750fa1024e30b84fb0326285402a805f030a1e342bc87b708020ea428b835d0126177a02ac19309f6206402a83e90c2e017c05b83f309a60ca438b86e3013501660dd86bb14861b0202ac059072a127c0c9861700aa2b6435d409d961211f204dc0730139024e00881b680b3024c1ca849d093e179424a819309f61fcc278861700be02dc56c8ab10d6e1b7c04e85091466185c56c86df013a01140c2878d00b2026c07287e9103e1ec2072c7cf176e1fd43d3409b8fda1ed45db87ea80b3185c02c82010135024e1ca85e509e2017c05b80930fc6234c32f40938fe613c404982af0f5d024e04984f10c9e13ec3f982ad0c2e064c2698325072a127440c8113011e017c05b8699017a00ac0c2805901770ab4112820104860c2c3608161155a1dca02cca090376170c2e3805906e600742b387290d9100ae34c87e1017600ac072830b04c22432072c645102e05643a68a53079e17b426b40bd854626f2015c6990c8a189c5d883ff100e1d6c2cf83df075a00ac1b585f306ae0c6c07240bb8fc21a6432281b50f76148428487d50c4e2ec4403875b0b3e1eb413583a706d5024e27886d70fc9017e31e80bb00be0fdc080819309f6185c56a8819072a134c3f9808f092a127c192823f06520cdc00c8227017a024c3c880b9151a0c4449d84c3081217cc30683df0fb502ee0c9893c80bf18f41cc8101095e064c27d861715aa20641ca84d30fe6179424f805f07f227ea02fc193017627ec27d80b90032017c1a086c30e220aea1ccc399012713ec31e81930432185c2748ad5103213f4049822f13c113a627d81930432185c56a839509a6206424f80bb0652024c11786d887331f3c31e81010c1a0e64274886b0b4214f60458b1e89d3040431e8193036a1efc2918395092a206425e82270f210e6608087cd10d615d428b83a90c1a16842ef85d50f0e14f42e741018c7a02f408084f10fc615943f0886b03260e543aa84e882030fdc2b2819309f6185c56a8819072a134c04b849f017608fc0808328847f1adc38941018fe6080427887e30fc2064c40c82270f1a040411f814707321ebc5ed847e8acb0e540c984fb0c2e134c24f81930c2e2b5413d80970176185c0c9827b093e08bc12188cc89d3064c27d8617092e1f942f1827b09a60ab40478097064a1f541e5862708be2b8205dc4fd13f502e605d80b913da080446640bd8c7a064c27d81870fe62a240498091017602e405e89ed072a13a40c2865504022ac424e865306f21b043a182190ac918f631e84f10ecd18f631e876b0cbe248c32f863d095e1dac1ca8185155a109c2f2849d0e722d7c3a2465f951201cc1ca849f0db5196e56c86da8c7b13c43b387f3030a0b145c7878d0eda207c3af44e395b21af2197c32f0c56244c271438b8b0e0a8c130838b12d113d63aa8677031a2fda0f5c96103d613d2310cbbf0f1918562ae84f48bef23e418345e788b612322f0c3ab080d13860b3843f114d09fe13f84e08ba7146425e41cd8afa07322dfc88300050ef621483bc8b2f142c25dc5770975098e131878c850f1a6c22f8286857b18cc2cb82bd0f41166620684308ac3265c3c6455f864e20da2a8c5790f19080e2e482030b81150628c8a9e8a7f146c5de400d8986003417e4535862e0cea298c3a90c3914be562878c876717745618069876601a40e7451d8ab6170a27ac9610b8113be24e853489d3184c56e44e18fae22da267c0c90c5a069c3eb88fe899728dc5c28a3108522c92076c0a90bda17d41478a9710ca03b401588f8897310a44e644b7922e1e32258c9890f19))))) (q (q (q (ReplayFast.packedGroup 6 0x177c2d18687111e14820b5c06710d61d8c0b5866b054a20fa0b5c1ab10d6019c090859d02d6001c2d541ab800e05f63c38067075e215c322886b176a01ac2f6846317e1048612b892081b307342ba87c880d71914346868f0bda173442440078c8a21ac2cf856b000e1a242f6884900d612240f6406b8b3e21ac003868f00ce136442b406790d6018600f87a8800f15ac322859f000e151c252886b0422176c23188811639001e030848110d6167c2b582110bb6118c322820f00a2019c035888110f6001c314829501b20484003862910d618941f087630f361f141f787b68243118c435859f0ad608442ed88811112145c58e40078a86118c435859f0ad608442ed888110f6191410784e107c20da43458121112e0d5c16382dd000e09bc0be4121824205e40d581de86af1834030848110d6167c2b582110bb6118c322820f00a2019c440888909c20f8419a852106ae286c00281de8553061c3be406190d6167c2b582110bb6118c322820f00a20184035887b09c22aec5da85f10bda151c34582c70552001c45c80fa8423118c2b5864510d6120c1d78bb500a217c42f68b9e83db1914435856b0bb61a2410885f90bda14ac2a3884903da10fc154457d8b8e14741cb87c089971e6c26587ce8697034c1a580ce86cb0d9437e45798076026c55a8a1c8ac309644e0830e8a8b07f43b7435b8062158214cc4350bcd079e18e835a83b318ac2a240dd845608f40f382c10da2037414c401d933626a408486eb003a26720d4c1a903b224ca1f3c421078d08061f38aa483ff0e442e3416782ce1dba04ec09d0b8607fc100883c8ae7165412385c889b305bc26c431f8c220c7a10ac31112e203320dec0870375046610a81bd023115c643886330cee1c0c20682fa803b1b04365807700e613ec30989af04821bac1f48a5907a20c9c23a8ae3003908ee1cb83f3068107de279823b03ed15b6375856796ea1b02098c2b10261159630889928a7f096429f454585f2028c00445338a2614cc30886330b16169433b82ad06a514ce3528abf0bad14a64a58953029912663528530831f14640c742198432233220dc17709321aca0d0c1a1039106ee20d8a3f064606ec519450987462e0227ec2670a320a34540835289e328dc1dec639108a0ef43fd44ad83b601420eec4ad03ba151a274c60d0b0210ec424444d8c8e113205dc0bb0f190e2e564878c854f0e2c3c6400d801a1e320f2c1e5054d04fe09f878c837f06fc3c642fd85fa1e32271c94f0f191386374878c89af1c7c3c64215842a1e32268c1e516ed12860f28866893b079453e4495943e1e3223ec97d0f191136553878c87a720c43c643cd949a1e321e5c8c90f190f1e594878c875b28ac3c642c783ca0b1a1d3ca350f19046608c878c873f2cec3c64399965e1e321cac6a90f190dee52a878c86e72d4c3c6435d965a1e321a4c84f0f190d162a2878c867324e43c6431b93e21e32161c8d70f190aee407878c855f1d043c642ab8fee1e32151c9690f190a864a8878c8513214c3c6403980721e3201bc0370f19076e0ed878c83b307643c641ed83da1e320f7c1ef0f19093e127878c8087079402141dd83ba1e32136c5730f1909862b8878c807b00f43c6425984b21e3212fc1e504d9077e0f281de83c307940f041f583ea1e3201fc03f0f1909762c2878c84b7161c3c641f383e61e320fcc1f90f19090e0f282aa847f15b43c642358afe1e32117c57d0f19089e2c1878c843b096c3c6420d84ba1e32105c25f0f1907f6150878c83d307a43fd41f18c4e2ada0ddc56306460f4a0dcc3fd091905f61e38288823312b438d41138c721fec32a85530ac62b04208843082030dec4284079858a01e205fc491091a0df41da40bb806220a205cc1c5038e00bc28f409d8416083441e409b822e2d5204cc1f10f19024e2c8805480b31ad439f8566805718ec4e74013802600ac05b80928057185c04c88d50136004c05b81930fe60b0c44f8b8f030a05fc0c3878d00be2b641e483e9066a1f3c3d4861709f6064c13d808f0fe60ab402a858b103e1a6405e802b01761a3c22380588137064c3aa87d08027064c3aa87d100261d8a049c61703260402009c0930c2e13ec0c980990fe60b0c156827b0eaa227c5c780550b1606d456a83f7013a1a3c2238013025e051c05f80490da206ec383817d0b7a06e423c864f1491004e161801301361b4455c86e506c61904299892a813b02641fb8617032609ec04b84fb011e1fcc16182ad0eaa227c5c780550b16044c223809d0c4e1a4c2ff85ef0c0220bc1f183490f520c9419983450d3a13444b6849f0172086426087e0813b0fdc27d87ab0d3a1a643ec87db0b1a086431c86d10daa12e43958737176616e42dd8acd0139044e04c861703262b5404984fb0fe60b0c156827b0eaa227c5c781130f521a740dc84fb0fe602641fb8013160611ec30b819304f6025c56a889f00aa026c3f484230231004e0098a7113d9046616182c110420efc08c41b98f520fdc02a819309f609cc0978147017e012436881bb0e0e05f411281b50b1a08dc2de85bb0f1a11e40dc82a1121d06e63ba8bb308522082089c1931332086455882c08137064c10c8a1d0439024e04c87f305860ab430b819304f61d5444f8b8f00aa162c27d88d502261d7c04987b3012e0fdc32287ab1762) (ReplayFast.packedGroup 6 0x10442f5829f02ee0fbc0eb407383aa003c032860d04aa1e6c170806101e21f4426886850ec50196039877d00ca003c0c289cb0a92089c3fd87ce80e7003c032850d094603c43e88625113601f4064836b00e62a4403b80088193003c07887d10b520324134407d801e0194286859b13060c6412e837f09a21d8c017835f1096132c200407381e21f44312800f00e628042d480650946226c28688ef00ee002445484c1068e06841128afd0f36278c49981e103dd01de037800f094603c43e88625078a182c138826880e7069c134406580de03c43e88625001e1edc03280fb0f9a140c03e877d048201cc198845f00ee1f3c31c892305d2194c2ac8aeb020a266c4eb82ad160e24fa066c19d001101de07880770fa101ce07887d100ca01cc3e780778d2e007a039c06501e21f44007806f01f61f3403e877d06de00ec3db806501e21f44007806f01f61f34281807d0efa26bc4d48109055a279c12080cd0f8a0fb4491817f0db61fec422807700e6156408583d0819b1d8c03780f10fa218940d7845f0f361a4c56882b90b162c8203ec7b705c203c43e8800f00de019407d87cd0a06128c312850f01e60cc426e858b00fa127454a85c280fb1edc07887d1001e01bc03280fb0f9a140c079833100fa1e6c28784a30c4a0dcc51088a906f61f3c2a480cd08160ae44f38659072210c2079c0f10fa2003c28784a311de0194079876302b601f43cd83fd02621a5c274829903da0daa07dc8d9050e0cc2079c00f01e61f3459a84d1068903ce3db83f9001e03c43e886250a0603cc3db807d0f36003c287806509460e441cd80fb06e622a41bd87cf0a92102c4f382b90862196207dc79b15a227142b3407d801e1edc25180f10fa221f406481a70f9a162c281850f094628844548385001615244ea81c880cb1edc1f980f10fa21894007807d0efa01943e683970a0603ce510821511510196007807d0efa128c07887d117de0d1443e818d0f362bf411c80650f9e1c0441e407d801e128c03e850b166a12f43fe87ce80fb061417087b707e603cc3e680fb0d4e09041cb807d00de03c43e88625001e22d43b7852f078e0dac2108479088e0b9415683da81f701bc07887d10c4a2b3c34540f381e21f442c585a30fce1f3203ec06f001e128c07887d10c4a03cc03e859713461a2a079c00f044a090411987cd0aa2142c08085d880fb01bc00784a305c201f4353858109860e0c45a876f030a0f1a037c00f01e21f4417085ef0062192c326806106d601bc353807d8a1615dc125406f81e21f4400780310f9e192c326836b0bde01bc3db87fd130501be17080f10fa2018434d87cd0cfe1a0400780310f9e192c326836b0c0603cc3cd80c90efa09041b6818512460ba4575876f025e0424158803f087a275c07d86eb00fa0c74283400f96de2c743e481070ec603c43e8813b028a003c3e68269041a125c148809f007a002401281c5037e06345c487b6801f1f2408387630276051407887d10b6e09543cd803d001e07ec3b7403d8c520a44137819f16a2049c24a400f85220024012803d027e003c03788bd043a0c6c39d834d0a3d051613480f102f504ee083876301e21f440568268826303cc3e740ad8c4a0a440d380ad15be012c0148339074e0022083c7c901e21f4408387cf02621a5400f413182621f3209ac8c70f3504c63e780f10fa20b84030869702920b9c043899f0261041e1b187c881e304d4078864f0ce20b8408386ad003d04d615e80f0820f03c409d8461020e04d45ba82be826b041c09a82e68277041c0a28b00826b04ec09a856c820f0814083879a840b1d8c07882f70902184407886330ca619541bc82bd0466154c11c877d013e246c44c410b88e61662078c2e100c21f3c33882050f9e001c07889ab0efa042c170806110da0ad44c587ef06e5118623087c906c61202230c64f05c2018431f86550ce21aac2db82b50c221182240c2e100c218fc32a86710c9e1aac2db82b50c22042c230c4af0ae110fe34d87d086c72a3c41f80ef175d08c61b186370076195420789d905ca0b9c118813513a628b21b1ca370c6e22341b786530ab619542088363053e0ac40ba818b03ae1be4377436f93b2090428289a9135e2d8c39289c306de08244318b4c8873117c3e843ef8dfe1c821f0c7fb06f210c21b8c2670d4a05f21b4c60311a10d5e2ae85c88207040c3b7432f91f20bb41d785de863b06345e941fd8ede07f407e417982f2151a16ec4390edd0b1e3198812852b001c3e042118c220cba107c8790be60f0454d88b083e317ec302863f09e906b60d684de83db192c2d481f083bf0c7426141db83b6151a0dcc45b0371019e3e280970f35001e4358007086a16840338b6f0545046e1418285035a046a003c86b000e0182090c15b07fa2bea003c121000d05ae01a81d4824305ac4e081850efa04845b741cd87fa17cc2f68461111505ae43581d313761df4435816b0ede099c0d5ca6902fb05b4483416b90d610fc1528aba824315ac252860d0ba501ae1128a3c800f21ac1b5843b0b4215ec549876f05460e8c3c0886b000e099c2ef85db0a26131c53482930565001e2db8007024208bc035845d0312258a035c16b00ce21ac1b8848b00d505ae00387868243001c0be80070f0e21ac033812102d619144da83710a62118c43d80510bb6)) (q (ReplayFast.packedGroup 6 0x1374024858b16e2123a178c04904d107860f0849285db04fc24742e9891e0a642ed42e789e6164428e42e58286177456183af057d0b7e57980c285b711f40aa8163055617da16cc16300a10b5e0b78a0485ab099413e415f82be0a0a129c16d0d4a12420e0c19702da00a413e830d04ce20cc12981c1033a067c4bd85af153e049c0d742d38296042c0d042cf92e61b442ae854f0e550afe098827d04aa044215ec3fd033a2c5a06fc80301be190c14e42b9887206ba00cc01901e10ad626e82910661081e135813b061904460a1813b034103ce316828f095604440a1813b02960684186860302d203ca088c0350f0a061c3f1803b0222081c55686c100a60d142fa89f68563052c0cb830c855300d453741e7955a1b020ecc1e703b10a9e5ab808f019d0a960448181006e1aec21289ad0d81078614c84910bb610540f0813e854304041864299800e240c3e742918872046c0df428780aa1d72142c78500aa1e920f6c22103da073c13fc02904fb05c40b2805084e323e416782ed075e07b42ee42698216052c0d742558256049c1b54249966a09245b7822e8493092413486490d462cd412a8b6f0d462704255866714d21df414988e3102e0c3a134cb351375095610e82dd0cd5092e1498161061d092612489a1166a2c72124cb3506d61f240c482a6848b1d8c01a82a8848714445cc40ff807203fa0fbc3df025207da120c4a902f606fc2738439066108fe01683ab007201c211dc3ab00e1055e246806d02ae014203bc077020508e611f84e081df03bc221423381de090a021c0ef00850106077804081d303bc07440eb81de03aa07fc0ff0edd03f607e876e82af055c3b74231887a1dba114c4370edd054e0a9876e82ab05543b7403980721dba07bc0f70edd058e0b1876e82c305843b7421d854a1dba01fc03f0edd0836220876e81cf039c3b742058ce211c20fdc67105bd07de338846c83df19c42d941ed8ce216d20f4c6710b610786338846e83af1a4c3e841bf8d121f420d7c68d0fa1068634587d0833f1a3c3e8419d88c61f420cbc69f0fa105ee2d487d082ef119c3e8417185ae1f420b2c2d50fa1057e16c87d082b711943e8415188d21f420a7c5ad0fa1052e16987d08293169c3e841458b3e1f420a1c5a30fa104fe34387d082771a743e841398d321f42098c6250fa104ae32687d0824f192c3e8411b8c4e1f42085c6290fa1042629481508157153c055410783d2075a082c6110ce90406178832e801b089c00640fb8a0a2f32030c061032d030630f80c081e718b408d40f18a0608ea06bc28f01ad0356319867681a3183442640c9854201ca063c28d04fd02d6133838c815b142c16d40a3841a0e7a050c9c107a5027e2a88540810300c4310407f851e031a03ec62b014501de031838080e700743d4406f816a01fc04040658cd2199c136878680c3027c54c83c90661017e01d805e80af05943b7404b87c22112024c45d0fa100f634b87d0806f02244014027893e2d12010c04b092a00dc0fc401d803a09a200fc81503e90076010877d00920b84030801d0f9e1a9c46a85b709e10076170806101e21f4434a80210efa1f34120800f0c1a03c43e88645004e007c02489b30ec60ba4097814302961dbc00e852f06ba1f141b580a900de25542918351069e0342013c1d50043012407887d105c2018401087630292009c01e84d0804f01240108ad70ec601943b7800f009205241708061036a007c30980f10fa2015c174849f02720b9c1588175004e1edc28d806f0f9e1a9c31c8249108a16dc0a785eb053e149c21087f906d60ee406d8a71088e107a037c6450c1a14bc1ae839906d501960108a6880af003c25780870d6500f634a887e804f06d427c80270b6e146425b87f90622015c54640278f9a1a9c384864507cd0086024801f0c26003c148809f07920fa401086070bea09c41378009004a226c3db8403064e03545308a5904fa08a424a81c48043012414882e100c203c43e88629003e003c4d28065055a008401380090142202c0af876e804f26940148291148e18a401e819f126224cc393851b03c220143534021801e007c02480f10fa218a44d28065055a0a44523809f07920cd4013880b08061dbc45e802080cb027c1e4833505220a0c4518285031a023c050800902e2009c3db4049803e003c25780f10fa20b84030869b0d2e1f343e7863909e6184c0fb86530a9a15645758105108a0ac45d384310462103c20885eb053e127c0eb86fb0dfa1bc4024818b048a26bc58388350991007e00780f10fa2019430687cf00ee1434056806f13ce007c31c884501921fea00fc065001e183403785b705c21a9c00f406f8f9a03c43e8806f001e01dc28680730aa204ac34d80650c1a1f3c056807c819315242ac84c508620c64205841106d61d2c14f40ad81921f34039800f00ca18343e780f10fa20ae4491879b0efa02b453440c9801e01dc286807300ca00ec30687cf00de12bc07887d10b6e23642a88b0f064a04ac34d842d02860fa42248bc10caa18d44f2874480ef003c032860d0f9e01bc07887d100ee1f3407d88d5001e019430687cf01e21f4403780770f9a03ec03eca37094609541de879b10fa1df203bc073001e019401d860d0f9e12bc17085b713ce018431c8105108a1fec353855915d60ac45d38431081e) (q (ReplayFast.packedGroup 6 0x208c22d804d03120ed4247410786ca041a0d5c7c9030e06ac14e87ce835701cc5b7877d04b2270435081aa85ab162c27042c382da00d414787850d4212c211cc25904710ae65b780210f92125c2c887f106e90a8e01c88f8852b0a543df42578d421582125c021045f0c7c3e442218496028208ec58b01a902863e6802116de1f3c039877d138208bc15180a10d460924210811d15ae1d8c11083330812095c0fb87c5008a1ef43cd812f051a12c20fbc8fd03ed095e2f98a0683ef07dc1ec422180e61a8c5b782a3084208bc4e08021003a0fd426b858b071e11fc4ee812f12161e6a08ec4ab05262704117811c82d3083412b411d8d460b0c2b08169023a07ca0f4c51509aa1394254822103d10a0e250830c84cb250c18d84d5043e07a20c4c58b0ce62e94272417d823604ac0ad81ae816304dc0a38477016105be2a2816f041605f415540f98a8a04ec255816e809f03d407c804f05a606240cf405d8292175a010c02100ba092e19587c8847314545de409b8136287211ac131095205ec26f405d8f9e017453487c9030e01cc5b7877d052604e42b082c302d209f202ec05d0f9d070e0a184ab048506fe2a283808343151412c824a80bb1f240c3805c81ef004c3cd405d80e62dbc11a805d0492060c3be82490f9a04c445d81390a8a0964228816f00761d8c3cd826501ee198c16e820d06d60e9c07fc27d007207e207bc13911761514170866b0a92096c136809d06d626e41ba858b034206fc17980fe80bb008411a807316de1f243be84ed15ae22ec09c854508a2096407b85b70ec61e6c13285ed0472111c0e1842100ba11ec4b7812f055a0f320e1c259027222ec13285ed0472111c3b1854502de114424b866b0a92096c13684b506d60c4407f815b02c60cd420280670f8a0edc0e1892484cb15142268263871219a412bc2dd06d508e645d81390a8a06fc0d7821b04fa00e404c40f784b204e42a287cd045e0a8c0fc803901ee09f41e6423580e6039c3be41fd82aa0b620f0c60313ed054e0a9877c81d3052c07441898c0604ac455846a82fb09f40aa830882df0c1c187816304f9054e01a879a827f095c186411982760d7a07cc14901eb0a3c0a5810b102e081c0d8805081d304e410e830881a7046c45d813904ca20cc13e80d281970a4c06540e782c20a4c09c821d06120b5412540d382a206ba059c15301ce03f2058c3d50b9101b604e8ab50299019605480d2804301cc07c802100ca1f240368189138101b60cb82d704fa01b2042c28301620a02032c07301f201945b789c080cb008407c807300ca01b645d8197061203d40cf81a1090a2172032c073032e09f40b78021061e01cc3c0820a80432dbc01040638fe22082010c0f900e62c7414987631176065c4e080210872059413e82f300ca123c031808b02050196149853d0ec500860cb82930ec6008404581568043065c4e08293051a05c413e82f3016605f409f806d052622ec0cb89c104fa0bcc0be828d02e202cc21a80e90f0e019413685f50be600840428119001104fe13e8171032e2704024813f01d20784271866a83c322ec0cb89c1087607842fa85f30cc60214010878703ba0022036c06d0bc2123a0f0c44d06d5060e3e484ff0f9905f658f839882cb046c15c415784b20eaa07cc7cf02ae2c74039819701f21f34133816506a60c340278149033e121c0f2819704ce176c0cf8049047205f20b2c7c9163a03e43e68157031205920bec23506d50596039819704ce0eac1498a6882bb27443b140f982ae2c7403987c901f213fc0cb815d044a0964419819d033e162c28e415d83120eaa0abc29d0f9206240ae807304fa05bc58e81711066065c2a2803902ae0ebc247829903f1055e0398197163a05c413e816502ba05f42a2803902de20cc3e487cd09fe15540ab81830912040a0c1c039091e08c40fc80990a7616220abc157092210841c786510b8218c41b1417d8a8a20cc0be803902de0ab40c183af0686101c0f041838f921f342aa80da82bb01cc13e8b1d032e057416b81fd046607f409f804900e61f240c1817104fa065c131429d86e61f220fec07304fa065c58e815d05ae1f240c4854482bb01cc3e482eb027e09f40b78639111a1f340c482e881eb0c24183815d0e31036e31c829d0cae036c07a842103f90ee604583aa84c70ebc131823906d506c6052807f036209bc54b43ab82ce151418543a78262049c0bd81a085d312ac0cb830b02e20ba413e439f87561872174c3af04c608e4174839b80920daa1ccc03902050e460cb816d051e052c1198308825b0674096438d824e16ba1c0c28f05b50dfe2c581d682bf042c0af41838f9a03e62aa84ff030603e20afc1a302bd0dee44e81f486e70dcc0c1842714c600da1b9c42f138d0dbe093814505210db6300829085df10041774077891e100403b42418262049c12043638b160a42121c13b0a22090c56182be86bf08cc535435d851e0aca1a8c10b032e059c0a5828d061a099c419819d035e067c301812712ea22da1a7c097118e0c9c5f98a0e85cb099c289819705c90d360bf8345877a279c401433984b20a34182432f803603c218ec21d0cba07e407b803911f2198218dc5390a6e250a0bbc43502da06e207fc177083a0aac07f827d06150bde00982f708021234223882300910bde2928331059a) (ReplayFast.packedGroup 6 0x30e0a1813b04860aec13582be808b005c022877d018604963e680fd908a108c31c8214816724140b0854501fa040c092803f007209f40aa817b029e0dac059805082ab04c4084c25503ad030e0c280bd82860b7c09d80e10956175a022c0450f35029e098814f048101163e78045146e0164033c1bb00ea2b0202cc8d50a89011601d8017026201143e283e900b228dc0dd8ad914b2063419282f680b30c6c098830f00b21edc198838505b213742a488bf0f99016612c87c5036a0b84098830f036e070c3b187cd118e019c13d818d041208bc17b887300220c941a3858b1472030c1f58359028e11d42a482470b89011602287cd11221ff412c831b061e0e140f982f912860bc410b817b03c5011618d81430276099c3ff401780e6005c03c400b806202e4333866d061e05541c3838306420bf400582ff0606029c1554017849202e414d87cd0c56005c11382650f6e06141f98503072e066c3be40178f36011412487cd05c200c405c83090f6e0fcc28183970af20c4c3be8191017a19b4210870908f2112c02c8185002d01664d681e6802f193c0b481090a4e005c5e2837700b10c4e05c831286cf0c6c12c829306b20e2c0e3838706ce0dea1c2c259070a0d6203cc3550f9e22b403c879a871706dc1c5435586aa1e6a1c5c31b04b20a4c1ac8bbb0641099618782f304c90e260de8762848b09141c2c38703f10246048854487032244537431991221f32120c1a5063108d612082f304690dce1cb819a849b2ab41264369840a22b40df4365827202ea0cdc31b061e066a064c0c90f990c062ad8b82837b28dc0de42158972279c0bf8300838321c42ad87cc806700cc3e6419b862608540cd4033964e00ca000c1c1000107660ec80008283050400041df83be0002107c20f00010d8e5e78000842b0854000418f831e00021b0c50900010d7e27e8000835306a400040c7818e00020dbc53f0001003e00781b6844f089c00040bb817600021adc00f0a690d6625f8000813f027c000400d801a0002072c0e500010d4e1c5800080b3003c02c4081810200021a4c35b00010d0e267800085fb0bf4000433f86b20002111c00f0445074e0e98000806300c4000433b8976000217dc00f05f502b60568000865b003c3594301801e0c02195c89b0001062e007818a863f2e6c000431d8b36000218dc50f00010c6640e8000862f2a64000431391520002187c4a30001034606880008613272c0004307801e0c5a17bca0100010bce286800085e3224c00042e990b6000216fc50b00010b661d6800085af2c6c00042c9801e0b22051c0a300010aee3e3800085730e54000429d870a0002144c955000109fe1a4800084db2aac0004261953e000212ec4a70001096e15d800084af280c000424b91da0002122c4b7000108e61448000845f209c00042218ad200020f4c261000106ae2b780008337130400041898a2e00020c3c5770001060e12e800082ef16040004173897a00020aac4c3000104d62628000823f129400040e18aa20002064c519000102e6306800081430c6400040618a360002026c19702560bc2015c001018e0a3403040218002143c12c8293039e09fc186400f895e000600787c9019201cc000818702a5000603980c9009a00843e48b6f049600040c380a10efa13ac2db82590526063405c40018f92061c02680c90efa03843db83f3009a01cc064824b0f9e09243e68021008a1df407087b7072e1f240c180010af2299c015898f0e2a0cb4259833a81c301cc5b78238819329a40004091915a047a015c04d072e00840228b6f0b8215cc2c78134800301cc4dd804d004218443e4809104e603841708b6f02aa13fc4c285650056125c2758591018a2eac2278375131e1bd41df8001033100ae0708155004202443be8611009a15944c28b6f0a8a0a3416d825900560c740b9402b81221df40d380e102aa008430887c9005601341fb84ff0aca26145b7828d016e0b841ba81770b16091c4b985c906c20e5c06487b709ca06220b9c1a7051a1f242a48557019205cc1b485f50cd90626316854504b20a340d38084826b292c09a417780a6051c52588f905bd05ce14688b6819301340108611055a23e459180c881231f240c3802b009a00843e480e105c2055427f879b021a024415c809d0eaa05cc0cd409180561f240108611009a155c2a5863f104619bc04886d282ab193c050804c810b0c140aa808480f701ec373402b80561d8c13989bb02a500ae01587c9009a00843cd818712ee0882015c7c9048a00aa070c24b0f9d00ae070824903060134010861116de15143b1879b0f9a058402287c513761df414982af055a00ac591883d031a07a43db813500220f5a09ac04d072e0fcc3e4833f01e20cb418989f881c31d8c4dd804d16de00843be8221034216dc10240c980a628a2026c7c9004204d407087c9009a14040da81ab00e6059c5b78545000e1a8458f83dd0f9a06fc064854904b609b43cd85f10bda0dac0bb82f681c31f2402681ab0042038409ac31f0f9d03860398167163e000a026c77d035601cc0b38b6f0a8a1f24010804d05260dc412b87cd14ca1f3a026c77d0ec60084026822f0f9d01360d5807302ce2dbc2a28021000e1a8458f80e107ba1f3406481570f36096c13685ef0be60ab41b5813512d61f140fd897713ba)))) (q (q (ReplayFast.packedGroup 6 0x1ee05281b70ef900ee01d87ce808b065c0a583ab049e0aac0ce8269071a067a01dc033007600cc052807b008a1df203dc07b014b1df40b38319016a0ea43528549053208840c3848f06d621c4024407b8efa059c1aa8154806701ec01940a192ee1e92041c00302960a3c01a80f5027604fa03fc3ff166d01f6182824f03620aaa03dc7cf00f6061418c80cb0ef901ee0018161036e15143be84fb00f6241408182a3079501ee00181b700cb03dc3be405d90f6017402840458a8a018412c828d038e29d40d188f903fa0ce201ec5ff0bde092a019c7cf0ec606f42a28033108a1fec51b80870852152401e834d0ef900f60308259051a0b5c1308bb903e629d40e38009042e29e2019c0030c261f3c3b181bd0f3618e44228013137228dc0438429065a233c0ca8175173a2d5c03d829e804701840c180a0803b047c1b540178a6e05ca005c0eb014a04b2001c073002e007400182730046010c0198081084227040128365044e002a019c16b006500ae4c98985059d008e00b801d04e6010c00b801d0006008c147816101d202042108227043a01bc005c2490f6e1f34362800b0f89008e13980430045007600e87a90ec6022c0154033863a02e4316830f044e009404081df008a278c19f402b8006005c01e8033043a01bc12480b900561d8c1a482dd041a1edc3be87cd06d600641888288807b005c0018023006702e401581d4804702e41138308800701cc0018017004600cc3e78035007a046403b403d806a02f403b40338046000c00b80330f9e00d40ea803500ee05b414782df0d4a038425582a114d500ce03280330f9e00d403b4033915a03ca011c01700060584019803d0046065c0df83190551008e0018017006a008c01981d5002e052c0b0828f0c5a1514182820b055627dc03f8be90c06100c0a881d709b617f201ec14b051e18b4088820703c100ce0118003002e00f40b58161006a15140df86a50066015e139805702a500f60118003007a01960b58016808706140a9403d802e15140df817b0409008e0018017007a1f3c17980230186052c0b0828f006a010c0cb82b1037e0e9c12f8157073d010e1478161008600d40ea80b280870ffc032403d8f9e000c00b803d0086058401a827302a61f340ea85050a8a015e43782ad0795010e0b086a505de0ea40568156807b000c1798017051e0c3c01e820f01da02a403e826503be033201ec161002e0a3c316830f0f8a0fa4163858b09ba0c9430d808f0695000e03980030f9d008e316830f029e06b2001ca69002e000c0a58023007a010c0cb83a702ae07540cb8017029618b41d5824f0416050c090840704d2067c05786030c020a2c26d83e280870e2405e803d024a1df2011c0170006030c063877d0f9a008c01dc1670085008e06380fd0ef9000e53480730076005c0b387cf0c66184447484210006008c3be4043920a000a01dc60f007500f60d3831b062e00ac540828d124e0cc201dc61100e6005c3e780210c66008e146834280431f3c51b87cf0efa1d8c474817f010e10a41a2401780e6005c010803b06ca008c0ea402d806202e40bb8764804701bc1b2803d026200c405c830f0636029c068859d00ae05c413e8833005a09740b981ab06d610d4024866905d6008c00483c501060cfa016c32b008600b411d4057807a04c401881af074e0e6a01dc073002e008402b81d5002e0084350803b006202e4187831b01a206440b68293056e05cc3cd81ab02da1a84018878706d606e4162833103e210620c8c0170042044e534806f8d4200c405c8b1f043a19a202bc073004b1a8405d4021802e009403780210f9e01cc02b8076804301bc01287cf002e01cc17287cd060201cc053859d032e0084534406f804a01bc08987ce82f70b7c255817981c20912089c30f00ee0b7c3cd81d504b617b416640778efa248c3e6406f8f9e01cc012801700de29a40e0823306e101be12c879b14d20a4c17a82e8804b01cc037802503aa005c0b38197017a15140b782970226055c09080770285055e114823106d5044e187817b024e07a4089414382ce065c090848c80af0b7c0618056824315140b38197033a0e64155827d0755044e0bc823480df00940ea8354804b0094039405780ae17bc1878143087e0cec12a405782620c3c0a1843f0569009600b8025014e015c098806f0076065c17287cd02260a4c0d088910f4a048419882f7031a09dc13d82ad011e24d40f24113802e0094037815702261f3a0abc017032e029c02b8545079a0e1413e818303d200e41b5822902050096039806f0636005c187816702ae0a4c0c887a5058a0b341eb802504d906460cd81910381066e149816706360c3c1b382590a8a068415785cb17760ba414e826d034a13740fd81cd0661064613382930a65055e037831b002e055c3b187a5058a0c3c46387db0c560b320abc63302261514400838480df01cc00b806f014e015c3e7811302ab065c12c8157047e09f2037c073002e0554037879a82ab059c077c293056d01be18d830f0ec60b1446382110f89011620b80ee802f01cc00b804506ca075412480b902621f3403787b707e6140c1b9406f826a29a4149806e826b04e4094c031017208740e9826280df029c40b8131061e076401780cf027200c405c806f02e204a40d74045808a1f3a050c0a10269) (q (ReplayFast.packedGroup 6 0x48a009c02f0012004c00a804300361e9405387848037006c053879a8037000c1f980b70ef218e42bc8ab313ce28dc51982230e561b2c07882010e66006c22c8a42802b005401e8029002a06d405b87cf000613cc2ad8ab313ce28dc209872b16f21b243878307065d00f600183f30c260e5c27987cf085a2acc4f38a3711a626b423f85e50266208452d8a22802b008c3e0889111aa00a2009c02f0012008c39e80150026017c01e401380061d740098758807b000c2798015007a1e9414287850b26064c544817f043100f63cd80a70079010e0118799014e1dea00ac003004613cc30982e1009e0054021839716b2017c3b5875d0ab62acc4f38a37082601b404d882080bf06f43e7404f800613cc3e7842d00c2022c55988d313ce28dc4d687090eba17940998062802b013c00a876b0ffa151412c81f303a200fe3b5863913ce28cc14f80750119005600183970a8a09640da84f30b6e008c170801504fa014c0b1803903f215240c185c90406017c1d8824700e204dc08a881a802b000c1cb854504b213cc2db80650f4a00543ed811b007e15241a985c10256056c1bf403f8006046c0fc81f3007200fc10d810902b60544256836a80cb000c0da806513fe12e44f38a37010e28cc111841b04022ce2032c1b50079017e001839709e628740588478809f06d401187c10ec21e6401ec0030c721fec55989e7146e021c519872d083606541d08b388053000c12c829302c21514157827d005200e40e28815013100be027803d005e002405e403d809e00243e68031027202e406c803d0ccd0166045875c809f002402c805f00ca013c46a87e8809f000c0a5828f006a04ec027406582c2020c3e6405f8f9a000c004805900ca02dc01180670ba223543e087a50f0a0fcc0c987f3155a017c2af82c080cf04ec01182930192099c03383b30292205a032c7cd00d20584033806514dd01a63e6854502c204ec07084ab01fe0c2a033c0030276008c14980c904ce0c341d9814503d9016602c87cf00cb28dc033405994d20162030c08b0ec10166004805900461cf43e68545029604ec07084ab061604bc0fe81490bb6067c1c78a1680b329a402c405b81161d6202cc0090f9a015e2a280f9001a0a5a019c9770f3100be14980328057000c01182930f9a032413382b901c2071c1c3801e8043008c3db400d80461f34133802a8013000c30c802305c200bc13980210f6e002405b8153030a261405d80810d4610843e687090b2228244c9805b049a0532004c00300461edc27c8021017200bc19984090ec6015c2db859111660e5c06187c50b8e02043178225084207dc4608605078604f4006800880af1f34351808b0251008601780570f9e1df44568021030a28dc1b485b70779008602b87cf115a008202bc02f004600d402b87cd04ce1f3c3b181bd00b200aa02bc003004600bc01a873d051a18642db859109e60814227860f00ae010c2be8869045608f42ad855d0a9e2594296849a80af024416d40438f8206f43b0402f800601e4017806500060a4c01989770f3500ce01187cd01921a8c06c814104ce177c1be8068805f01e4017877d00f60614059402f94d206d403c821d013a000c2c88079043a00c405c802305c21cf427987b70f3610243b1829b072e21a42bc82790b8e1524165866d084205a4460849b0a4e051c4b2855d048d00ae3e680c902f1008e0158033004a075401180af0057008c0198031017200ac01a828f005e16dc021813906ca052c16982690b16015c03083cf0cca152407d877c80c30a3c05480d7043e0a0202bc1590505010e0178023005609cc0218057006602ec11380b900fe02a431780e30c0e077c4f1405780ae000a017c023005600d401981d5016500ae011803300560d940ea802f052601843cd8bbd039620cc0c68159054d02f60ea8364805702f403d8003052600bc03081cf044a031405e859109e6184c22785c7073a00aa062c0bd036e01ea05ec0bd0f9a032c0ea40bd816600ca05ac08b00dd008e01981130ec600cc011808b0269008e5348023000600cc10e80b50f9a015e06287c480470f24011876300ae022c2db80bd0187000c30c8591089e13cc4c2856509de07aa05ec0330172089c04082dd041a00740ef80bd0013000c113803102d2002413781a903de077205ec62f006202e41d240b580661a8c18f40b381761a8c3e6409d831e1f32011c05714d2008c03dc0030efa024c3cd40238006008c4bb875c8047008c19b800309e618642c8844f0f360434043818115de1c5c1948a19099a2d941658615119d008e030803304fe020401182dd0039015e3e680330d46062412b803d94d20872019c0330f9d00ee04e8374806701ec02b8032801705b4147814b0722042c02682b1049e082c1558a79001500ce01e85b7006601dc01d80af82da03ba01ec003007a02ba02bc07b0066015c54281b70b6e01da02bc00300ae02be19a87cd0076100401984990752062447d8253082a111202bc03b08021f3424c83a90d4a084c14c805680f729a4019403d8076065c1fd8439168609f40be8165024e0dac01e87cc80af21ec072403b8f9e2354019c7cf006600ec03d8056815b08dc173407b830a01ea02bc003006600ec03d84fb02ce151405681bf00ae065a056c79b006600ec03d80a78026000a052c6d70005) (ReplayFast.packedGroup 6 0x65c064826706c200441f8818109f2184c009832714b20c8c3a4810f069e1b6a009c7c500230dbc0be836a801f09f41d783630bba0a64176400d8f9a00240028197095600343ac800f02960ee2007c009000a1f3400687590116015a006c0e1032e0324051809f075e09f402e819d035e17fc2f78172800b0024002800d0026061400180110b2206d4309802306660b8401287c1050a0a3c31f80470cea003c223891e8023061401287e9000612ac0128613014e1e941ae863f0021004e001800d000a002400980ad0006004c0498a7f055a248c001816d09f615141e5879a80270614001863309f6184c011801310e2109c47480150f7e2ab417d82c90e6a035433a8327022e115a00ac0030c66184c255835500220d72009c0030c66184c3e680030d4a12ac00a83ab11ee1e6a006c005001200340c280250f9d0036002800d124600140048012802b1a9425580110755003600281850019004e31981670b7d003600680090f9a000c31986130d4a12ac0088a690755004607086a5055a0b4447c8677075e0b52006c0050012003405287a2801b000c35284ab10de0ab41d5842711d221c404582fb050d001600186130012008c002801100261644279800d002a1dec1f68327128a006c50c40158026008c01a801507da006200ac003052600d4279859102da184c01180150d42006419388eb128a297c50c8b6509a6127c156827508660c34379822503fe1caa00cc0330005005600185910f821e941938945143209d4269400d801200140088013150a0032009c0030c261f3400380130f0a0324133803505260acc3d282ad1226071a009c0030f9a00343098023002a1dec1f6832711d20eec00940158d4a0324133829305660ab4001861310e2152408e85d6801b000c0b68025001a006400184f30b22184c0118633002a1dec1f68327126e251400dc4d304ea1de41478622802b008c00a83ed0f6d005600180350c6613cc2c880b7004624dc4c382ad08a60abc2a289e714ba1c7438786cb0de20c1c00d8799064e0cf2006c0250f9a00343c2800300461f34006877b064e0fb42e886130c6621141dd82c8801b000c25580e10d4a0324051800d006a0a4c5dd8361075e071c020801e80230014004801500221d8c01380b50f09009e001802307920fc42c88763004e02d400180230f821e941468622804f000c01180970116251403787c0802300545428010802b000c0088023000a0f241f8861300121f3400380150f0a1dec3ac863310e20c9c32a85530ac60eec0458430802b000c004800700460f241f886130192099c00a80270ec60a543d2809709f20c9c59f88c6804f000c35286130c6621c42a485d70b1619d4229801390e2158c51f88e9030200dc21840118006008c00283c907e2184c00482e1004a00442c884f300261e143bd875901aa0c9c475894501822d942698097012a127c104819906ea1bcc2ac872a8027000c011800507920fc4008861300120094279859100261d8c3e08327128a2864269808f012e0ab40c68aed0f49004e0018005002200242c88633130e114c00989e714ba1c74378801b00b2000c01183c907e20a3431180608037000c309818b032a009a009c003004618cc4c3845508a6164430984f301aa0ab40b385450672004c3cc832716ca012a009c0030b2213cc170803b0a9a156421888e8802329a40094005800a00440a989770005006616180a080230014004801114d201bc54287ce802329a400480050efa00943e780030a8a059c3198937055a0ce41aa4005801200143e680110ef90056352835f04a2000c13882210201004613380c90d4a001c3e780030c2618cc32a8871147e0de42a485d70b16041433b840d022e08b2002c0050efa00d4015400580460574001801300121f3400a84f90efa000c25580e10d4a032415c80a30bae0d84188838f075e0d04008823903920a3440a821f036607d40028040802b008c03040138f9a12ac00486a507560ab4437400d8a8a0032004c003005e002427980130296042c00a803102720d940d782d3088e162c00c828f00360fcc1cb8a1d00d6171a00dc03500461e0a00cc009007a0056009802f0012005400c801b0216052c1c0800302c20a3c2a2807c80330054017801900b6022c491876a803300bc00a800300860e5c00c876b007e1d6455989e7146e05fc27b810680331df43e78019156600a2021c0230f821d843bd8ab313ce28dc043817f100500a64f38a370445005600a801b91aa1f3a00ac02f0046004c01a873d0012008400a88910f9d0056001828d006a042c0a58023066609642a28305025e07f450e815f0346111c304808508120f62009c02f0012008c0098365002a04d43c188f500060d941cb83f30112060435d86b7005100560048013005e010c001836509e6039c027839716b20fcc149808903021aec35b88dd0e16017c2778015055a09f406f8053085604cc360401580060e5c1f9813909e6005400d879c80bf000c1b280e707e60e5c014c57909de0374014401b864e006c1ad404f800613cc0118799011213bc0c086bb0d6e037402785c90aba02ac3218036809f1aec1c9839d0582037a014c00309e62d6401440438012004c01eca69026900a61ab82a48037000c1cb83f309e60c54215806b0b91005609c80310236034c0d7830d088e))) (q (ReplayFast.packedGroup 4 0x3c0b88833055a00040da815300060a4c30989130389003e00182930002001c2db816d032e008c199888f061a20cc0ce82bd033e02fc2c583e5019e023c01180030f8a25143db40078006065c0118333052a003c00a80190f4a001c3d140198006064c02a858b0022006421c811b07fa0db41ec40198fb6001c3ec40158f9a001c3c24013801200340028013002a0754001801500320ab43be87f30f35006600a85b700ee000c279816d032e0eac11282ab033a067c2c585c7071e241424740159122000c1498001036a05b40cb8259061a0ab41eb81528027003c0ea879b0006005415687f300250056011819700261e6c001819300aa162c0cf8049087206741a980150f7e00443ec401589c20ebc1d1805104aa0dac08f81da80271df4007c16d032e032414987cd001e239a008c0030c2609dc5c482ad0bd20b8c0cf400d8ec6022c004800d00de1f3a006ca69002200342db800500120d440ea804500050046534800d112200240b38005032e05bc2a28297079a0964156827d007207e42a480da801b29a40028011001200343e6814b032e061425583aa80230024002800d036a0a5c0c2819714d205ba006c77d0f9a0014004800d02960d7a006c009000a00340108a6901921f340b38011001f099c0cb800e80231f343cd80030046) (q (ReplayFast.packedGroup 2 0x6fa003c19702da020c327800b063206fa000c003001200340b68005032e008c1998013000e16dc00085230022003c21c811b07fa0f643bf86050be618041e0836b02e614dc1484011800a004c00087a511ea0d92007c197004602f400187c1050a1e143ed858b03260042000c009000a003400980030526) (ReplayFast.packedGroup 1 0x1cc001800900460014006816d000200d40418523000e000c0b6828f0562020c0268197017200c401682d3003a005c4ba4007800e065c01a800b14de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456845 : (runProg 6 (evenMask 217) (s2456845,get4 s2456845 0) p2456845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h28 h30 h33 h42 h58 h60 h64 h90 h93 h106 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u29 := (R (R (R Z4056 u42 42) u93 93) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2456845 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1137 7),Z2267,(R u121 Z2940 121)⟩,⟨(R u65 Z428 65),Z1388,Z2462,Z3241⟩,⟨(R Z703 u74 74),Z1651,(R u60 Z2662 60),Z3545⟩,⟨(R u26 (R u18 Z869 18) 26),(R u101 Z1935 101),Z2796,Z3993⟩⟩,⟨⟨Z178,(R u71 Z1175 71),Z2329,(R u57 Z3014 57)⟩,⟨Z522,Z1540,(R Z2511 u33 33),Z3304⟩,⟨(R u71 Z742 71),(R (R Z1760 u97 97) u106 106),(R Z2697 u124 124),Z3668⟩,⟨Z947,Z2049,Z2836,Z4045⟩⟩,⟨⟨(R Z295 u69 69),Z1200,Z2375,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u10 Z557 10),(R u29 Z1564 29),(R Z2591 u82 82),Z3325⟩,⟨Z773,(R Z1844 u164 164),(R u101 Z2742 101),Z3811⟩,⟨Z1015,(R u121 Z2102 121),(R (R Z2880 u64 64) u184 184),Z4112⟩⟩,⟨⟨(R u71 Z363 71),Z1223,Z2415,Z3200⟩,⟨(R u29 Z609 29),Z1606,Z2643,Z3427⟩,⟨Z796,(R u37 Z1875 37),Z2771,Z3948⟩,⟨(R (R Z1073 u69 69) u93 93),Z2221,(R u57 Z2919 57),Z4154⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1146 7),(R (R Z2275 u106 106) u124 124),(R u121 Z2944 121)⟩,⟨(R u26 (R u10 Z446 10) 26),Z1392,Z2472,Z3258⟩,⟨(R u7 Z713 7),Z1655,(R u60 Z2667 60),Z3613⟩,⟨(R u26 (R u18 Z882 18) 26),(R u101 Z1939 101),Z2800,Z4002⟩⟩,⟨⟨Z184,Z1184,Z2343,(R u121 Z3038 121)⟩,⟨Z529,(R (R Z1547 u90 90) u93 93),(R u121 Z2525 121),(R Z3311 u124 124)⟩,⟨(R u71 Z749 71),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u37 Z2703 37),Z3701⟩,⟨Z954,Z2054,Z2843,(R (R Z4070 u42 42) u106 106)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1205,Z2383,(R u121 Z3137 121)⟩,⟨Z580,(R u29 Z1569 29),Z2607,Z3352⟩,⟨Z777,Z1852,Z2753,Z3821⟩,⟨(R Z1019 u82 82),Z2170,(R (R Z2885 u64 64) u184 184),(R (R Z4134 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z367 71),Z1227,Z2427,Z3207⟩,⟨(R (R Z649 u69 69) u93 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2647,Z3449⟩,⟨Z801,(R u101 Z1901 101),Z2780,Z3956⟩,⟨(R u18 Z1083 18),(R u60 Z2229 60),(R u57 Z2926 57),Z4163⟩⟩⟩,⟨⟨⟨Z141,(R u71 Z1161 71),(R u37 Z2285 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z496,Z1428,Z2486,Z3262⟩,⟨(R u7 Z720 7),Z1712,Z2679,Z3641⟩,⟨Z922,Z2023,Z2811,Z4011⟩⟩,⟨⟨(R Z189 u67 67),Z1191,(R Z2351 u42 42),Z3105⟩,⟨(R Z541 u67 67),(R u29 Z1555 29),(R u18 Z2548 18),(R Z3316 u124 124)⟩,⟨Z761,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2714 37),Z3746⟩,⟨(R Z966 u67 67),(R Z2058 u103 103),(R Z2856 u103 103),Z4075⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1212,Z2392,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z594 u74 74),Z1585,(R Z2618 u179 179),Z3384⟩,⟨Z782,Z1860,Z2758,Z3854⟩,⟨Z1023,(R Z2193 u171 171),Z2892,(R (R Z4139 u42 42) u106 106)⟩⟩,⟨⟨Z386,(R u121 Z1277 121),Z2435,Z3211⟩,⟨(R u10 Z653 10),Z1636,Z2651,Z3491⟩,⟨Z811,(R u37 Z1907 37),Z2786,Z3972⟩,⟨(R Z1123 u82 82),(R u60 Z2233 60),(R u121 Z2932 121),(R Z1123 u82 82)⟩⟩⟩,⟨⟨⟨Z161,(R u71 Z1169 71),(R u101 Z2311 101),(R u57 Z3010 57)⟩,⟨Z509,(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),(R u57 Z2493 57),Z3294⟩,⟨(R Z728 u143 143),Z1750,Z2686,Z3661⟩,⟨(R Z938 u3 3),Z2029,(R Z2829 u39 39),Z4038⟩⟩,⟨⟨Z287,Z1196,Z2365,(R u57 (R u29 Z3112 29) 57)⟩,⟨(R u10 Z547 10),Z1559,Z2579,Z3321⟩,⟨Z768,Z1825,(R u101 Z2732 101),Z3756⟩,⟨(R u18 Z982 18),Z2064,Z2862,Z4106⟩⟩,⟨⟨(R u7 Z341 7),Z1219,(R Z2408 u39 39),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z598 u74 74),Z1597,Z2630,Z3390⟩,⟨Z790,Z1867,Z2767,Z3940⟩,⟨Z1050,Z2217,Z2908,Z4143⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R Z2456 u64 64) u176 176),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z699 u74 74),Z1644,(R u60 Z2655 60),Z3517⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2792,Z3982⟩,⟨(R Z1128 u82 82),(R u60 Z2243 60),(R u121 Z2936 121),(R Z1128 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u7 Z1139 7),(R (R Z2270 u106 106) u124 124),(R u121 Z2941 121)⟩,⟨(R u65 Z430 65),Z1389,Z2463,Z3245⟩,⟨(R Z704 u74 74),Z1652,(R u60 Z2664 60),Z3547⟩,⟨(R u26 (R u18 Z873 18) 26),(R u101 Z1936 101),Z2797,Z3994⟩⟩,⟨⟨Z179,Z1177,Z2332,(R u57 Z3015 57)⟩,⟨Z523,Z1541,(R u121 Z2516 121),Z3305⟩,⟨(R u71 Z745 71),(R (R Z1763 u97 97) u106 106),(R Z2698 u124 124),Z3670⟩,⟨Z948,Z2051,Z2837,Z4046⟩⟩,⟨⟨(R Z298 u69 69),Z1201,(R Z2377 u106 106),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R (R Z571 u28 28) u140 140),(R u29 Z1565 29),(R Z2592 u82 82),Z3327⟩,⟨Z774,Z1845,(R u101 Z2745 101),Z3813⟩,⟨Z1016,(R u121 Z2106 121),(R (R Z2881 u64 64) u184 184),Z4113⟩⟩,⟨⟨(R u71 Z364 71),Z1224,Z2418,Z3201⟩,⟨(R Z621 u5 5),Z1614,Z2644,Z3430⟩,⟨Z798,(R u37 Z1885 37),Z2773,(R (R Z3951 u42 42) u106 106)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2222,(R u57 Z2920 57),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1148 7),Z2276,(R u121 Z2945 121)⟩,⟨(R u26 (R u10 Z452 10) 26),Z1393,Z2482,Z3259⟩,⟨(R u7 Z714 7),Z1656,Z2674,Z3632⟩,⟨(R u18 (R Z887 u2 2) 18),(R u101 Z1940 101),Z2806,Z4005⟩⟩,⟨⟨Z185,Z1186,Z2344,(R u121 Z3039 121)⟩,⟨Z531,(R (R Z1551 u90 90) u93 93),(R u121 Z2529 121),(R Z3312 u124 124)⟩,⟨(R u71 Z751 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u37 Z2706 37),Z3703⟩,⟨Z958,Z2055,Z2847,Z4071⟩⟩,⟨⟨(R u71 Z320 71),Z1206,Z2385,(R u121 Z3142 121)⟩,⟨Z581,Z1571,Z2613,Z3353⟩,⟨Z778,Z1853,Z2754,Z3823⟩,⟨(R Z1020 u82 82),Z2183,Z2887,(R (R Z4135 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z368 71),Z1228,(R Z2430 u103 103),Z3208⟩,⟨(R (R Z650 u69 69) u93 93),Z1633,Z2648,Z3469⟩,⟨Z802,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2781,Z3958⟩,⟨(R u18 Z1089 18),Z2230,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4164⟩⟩⟩,⟨⟨⟨Z158,(R u71 Z1163 71),(R u37 Z2291 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z499,Z1437,Z2487,Z3263⟩,⟨(R u7 Z722 7),Z1724,Z2680,Z3644⟩,⟨Z926,Z2025,Z2813,Z4013⟩⟩,⟨⟨(R Z190 u67 67),Z1193,(R Z2354 u42 42),(R u57 Z3106 57)⟩,⟨(R Z544 u67 67),(R u29 Z1556 29),(R u18 Z2560 18),Z3317⟩,⟨Z762,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2716 37),Z3752⟩,⟨(R Z969 u67 67),(R Z2059 u103 103),(R Z2857 u103 103),Z4077⟩⟩,⟨⟨Z334,Z1213,Z2394,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z595 u74 74),Z1586,(R Z2619 u179 179),Z3385⟩,⟨Z785,Z1861,Z2762,Z3866⟩,⟨(R u29 Z1028 29),(R Z2194 u171 171),Z2902,Z4140⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z1341,Z2439,Z3231⟩,⟨Z656,Z1638,(R u60 Z2652 60),Z3500⟩,⟨(R u18 (R u1 Z814 1) 18),(R u37 Z1908 37),Z2788,Z3974⟩,⟨(R Z1124 u82 82),(R u60 Z2240 60),(R u121 Z2933 121),(R Z1124 u82 82)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u71 Z1171 71),(R u101 Z2316 101),(R u57 Z3011 57)⟩,⟨Z512,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),(R u57 Z2497 57),Z3298⟩,⟨(R u71 Z736 71),Z1751,Z2689,Z3663⟩,⟨(R Z940 u3 3),Z2030,(R Z2830 u39 39),(R (R Z4041 u42 42) u106 106)⟩⟩,⟨⟨Z288,Z1197,Z2369,(R u57 Z3116 57)⟩,⟨(R u10 Z548 10),Z1560,Z2588,Z3322⟩,⟨Z770,(R Z1839 u164 164),(R u101 Z2736 101),Z3773⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),Z2863,Z4108⟩⟩,⟨⟨(R u7 Z342 7),Z1220,Z2409,Z3188⟩,⟨Z599,Z1598,Z2639,Z3412⟩,⟨Z791,Z1868,Z2768,Z3941⟩,⟨Z1053,Z2218,Z2909,Z4145⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z1365 u25 25) u28 28) u155 155),(R (R Z2458 u64 64) u176 176),(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z700 u74 74),Z1646,(R u60 Z2656 60),Z3521⟩,⟨(R Z859 u82 82),(R u101 Z1932 101),Z2793,Z3987⟩,⟨Z1129,Z2254,(R u121 Z2937 121),Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1143 7),(R (R Z2272 u106 106) u124 124),(R u121 Z2942 121)⟩,⟨(R Z436 u74 74),Z1390,Z2465,Z3246⟩,⟨(R u7 Z707 7),Z1653,(R u60 Z2665 60),Z3548⟩,⟨(R u26 (R u18 Z875 18) 26),(R u101 Z1937 101),Z2798,Z3997⟩⟩,⟨⟨Z181,Z1182,Z2333,(R u121 Z3036 121)⟩,⟨Z525,Z1542,(R u121 Z2519 121),Z3306⟩,⟨(R u71 Z746 71),Z1765,(R Z2699 u124 124),Z3691⟩,⟨Z950,Z2052,Z2839,Z4048⟩⟩,⟨⟨(R u7 Z304 7),Z1202,(R Z2380 u106 106),(R u121 Z3132 121)⟩,⟨Z577,(R u29 Z1566 29),(R Z2593 u82 82),Z3328⟩,⟨Z775,Z1846,(R u101 Z2746 101),Z3816⟩,⟨(R Z1017 u82 82),(R u121 Z2109 121),(R (R Z2883 u64 64) u184 184),(R (R Z4132 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z365 71),Z1225,Z2420,Z3205⟩,⟨Z626,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2645,Z3443⟩,⟨Z799,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2776,Z3952⟩,⟨Z1076,Z2223,(R u57 Z2923 57),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u7 Z1149 7),(R u37 Z2278 37),(R u121 Z2977 121)⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z1425,Z2484,Z3260⟩,⟨(R u7 Z716 7),Z1657,Z2676,Z3633⟩,⟨Z917,(R u101 Z1941 101),Z2807,(R (R Z4008 u42 42) u106 106)⟩⟩,⟨⟨Z186,Z1187,Z2345,(R u121 Z3040 121)⟩,⟨Z535,Z1553,(R u121 Z2532 121),(R Z3313 u124 124)⟩,⟨Z754,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2710 37),Z3706⟩,⟨Z961,Z2056,Z2850,Z4072⟩⟩,⟨⟨(R u71 Z321 71),Z1209,Z2388,(R u121 Z3143 121)⟩,⟨Z592,Z1572,(R Z2615 u179 179),Z3359⟩,⟨Z779,Z1856,Z2755,Z3824⟩,⟨Z1021,Z2188,Z2888,(R (R Z4136 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z369 71),Z1231,(R Z2432 u103 103),Z3209⟩,⟨(R (R Z651 u69 69) u93 93),Z1634,(R u60 Z2649 60),Z3472⟩,⟨Z803,Z1905,Z2783,Z3959⟩,⟨Z1104,(R u60 Z2231 60),(R u121 Z2930 121),Z4167⟩⟩⟩,⟨⟨⟨Z159,(R u71 Z1165 71),(R u101 Z2304 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z500,(R (R Z1442 u90 90) u124 124),Z2488,Z3292⟩,⟨(R u7 Z723 7),(R (R (R Z1734 u2 2) u33 33) u42 42),Z2683,Z3645⟩,⟨Z932,Z2026,Z2815,Z4015⟩⟩,⟨⟨Z284,Z1194,Z2358,(R u57 Z3110 57)⟩,⟨(R Z545 u67 67),(R u29 Z1557 29),(R (R Z2562 u58 58) u178 178),Z3318⟩,⟨Z764,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2722 u181 181),Z3753⟩,⟨Z970,(R Z2060 u103 103),(R Z2858 u103 103),Z4078⟩⟩,⟨⟨(R u7 Z339 7),Z1215,Z2401,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z596 u74 74),Z1588,(R Z2620 u179 179),Z3386⟩,⟨Z787,Z1865,Z2764,Z3868⟩,⟨(R u29 Z1032 29),(R Z2195 u171 171),Z2906,Z4141⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z1358,Z2444,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u10 Z659 10),Z1641,Z2653,Z3501⟩,⟨(R u18 (R u1 Z817 1) 18),(R u37 Z1910 37),Z2790,Z3978⟩,⟨(R Z1125 u82 82),Z2241,(R u121 Z2934 121),(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u71 Z1172 71),(R u101 Z2317 101),(R u57 Z3012 57)⟩,⟨(R Z515 u3 3),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),(R u57 Z2499 57),Z3299⟩,⟨(R u71 Z739 71),Z1754,Z2692,Z3665⟩,⟨(R Z943 u3 3),Z2031,Z2833,Z4042⟩⟩,⟨⟨Z290,Z1198,Z2370,(R u57 Z3117 57)⟩,⟨(R u10 Z550 10),Z1562,(R Z2589 u82 82),Z3323⟩,⟨Z771,(R Z1842 u164 164),(R u101 Z2738 101),Z3774⟩,⟨Z1001,(R u57 Z2080 57),Z2869,Z4109⟩⟩,⟨⟨(R u7 Z343 7),Z1221,Z2411,Z3198⟩,⟨(R u29 Z602 29),(R Z1600 u93 93),Z2641,Z3415⟩,⟨Z794,Z1869,Z2769,Z3943⟩,⟨Z1056,Z2219,Z2910,Z4146⟩⟩,⟨⟨(R u65 Z424 65),Z1381,(R (R Z2460 u64 64) u176 176),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z701 u74 74),Z1647,Z2657,Z3524⟩,⟨(R u18 Z865 18),(R u101 Z1933 101),Z2794,(R (R Z3990 u42 42) u106 106)⟩,⟨(R u7 Z1132 7),Z2256,(R u121 Z2938 121),(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u7 Z1145 7),(R (R Z2273 u106 106) u124 124),(R u121 Z2943 121)⟩,⟨(R u26 (R u10 Z443 10) 26),Z1391,Z2470,Z3257⟩,⟨(R u7 Z710 7),Z1654,Z2666,Z3550⟩,⟨(R u26 (R u18 Z879 18) 26),(R u101 Z1938 101),Z2799,Z4000⟩⟩,⟨⟨Z183,Z1183,Z2339,(R u121 Z3037 121)⟩,⟨Z526,Z1546,(R u121 Z2523 121),Z3310⟩,⟨(R u71 Z748 71),Z1773,Z2700,Z3696⟩,⟨Z952,Z2053,Z2841,Z4067⟩⟩,⟨⟨(R u7 Z314 7),Z1203,Z2382,(R u121 Z3136 121)⟩,⟨Z579,(R u29 Z1568 29),Z2594,Z3351⟩,⟨Z776,Z1848,Z2748,Z3820⟩,⟨(R Z1018 u82 82),(R (R Z2112 u97 97) u106 106),(R (R Z2884 u64 64) u184 184),(R (R Z4133 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z366 71),Z1226,Z2424,Z3206⟩,⟨Z629,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2646,Z3445⟩,⟨Z800,(R u101 Z1892 101),Z2778,Z3954⟩,⟨(R u18 Z1077 18),Z2228,(R u57 Z2924 57),Z4161⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R u71 Z1158 71),(R u37 Z2281 37),Z2999⟩,⟨Z493,Z1426,Z2485,Z3261⟩,⟨(R u7 Z719 7),Z1658,Z2677,Z3635⟩,⟨Z919,Z2011,Z2808,Z4009⟩⟩,⟨⟨Z187,Z1189,Z2349,(R u121 Z3041 121)⟩,⟨Z538,(R u29 Z1554 29),Z2541,(R Z3315 u124 124)⟩,⟨Z758,Z1799,(R u37 Z2712 37),Z3745⟩,⟨(R Z964 u67 67),Z2057,(R Z2855 u103 103),Z4073⟩⟩,⟨⟨(R u71 Z330 71),Z1210,Z2389,Z3158⟩,⟨(R Z593 u74 74),Z1584,(R Z2616 u179 179),Z3382⟩,⟨Z780,Z1858,Z2757,Z3825⟩,⟨(R Z1022 u82 82),(R Z2191 u171 171),Z2889,(R (R Z4138 u42 42) u106 106)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1276 121),(R Z2434 u103 103),Z3210⟩,⟨Z652,Z1635,Z2650,Z3488⟩,⟨Z804,(R u37 Z1906 37),Z2784,(R (R Z3971 u42 42) u106 106)⟩,⟨Z1106,Z2232,(R u121 Z2931 121),Z1106⟩⟩⟩,⟨⟨⟨Z160,(R u71 Z1167 71),(R u101 Z2307 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z503,(R (R Z1444 u90 90) u124 124),(R u57 Z2490 57),Z3293⟩,⟨(R u7 Z725 7),(R (R (R Z1737 u2 2) u33 33) u42 42),Z2685,Z3651⟩,⟨Z935,Z2028,Z2824,Z4016⟩⟩,⟨⟨Z285,Z1195,Z2359,(R u57 Z3111 57)⟩,⟨Z546,Z1558,Z2573,Z3319⟩,⟨Z765,Z1818,(R u101 Z2729 101),Z3754⟩,⟨(R u18 Z971 18),(R Z2061 u103 103),Z2859,(R (R Z4105 u42 42) u106 106)⟩⟩,⟨⟨(R u7 Z340 7),Z1217,(R Z2404 u39 39),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z597,Z1589,Z2627,Z3388⟩,⟨Z788,Z1866,Z2765,Z3939⟩,⟨(R Z1046 u5 5),Z2205,Z2907,Z4142⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R (R (R Z1363 u25 25) u28 28) u155 155),Z2450,(R (R Z3233 u64 64) u191 191)⟩,⟨Z693,Z1642,Z2654,Z3506⟩,⟨(R u18 (R u1 Z821 1) 18),(R u37 Z1911 37),Z2791,Z3979⟩,⟨(R Z1127 u82 82),(R u60 Z2242 60),(R u121 Z2935 121),(R Z1127 u82 82)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u71 Z1174 71),Z2325,(R u57 Z3013 57)⟩,⟨(R Z519 u3 3),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),(R u57 Z2503 57),Z3300⟩,⟨(R u71 Z740 71),Z1757,(R Z2694 u124 124),Z3666⟩,⟨Z945,(R Z2033 u39 39),Z2834,Z4044⟩⟩,⟨⟨Z293,Z1199,Z2371,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z551,Z1563,(R Z2590 u82 82),Z3324⟩,⟨Z772,(R Z1843 u164 164),(R u101 Z2740 101),Z3810⟩,⟨Z1002,(R (R Z2086 u33 33) u42 42),Z2875,Z4110⟩⟩,⟨⟨(R u7 Z344 7),Z1222,Z2414,Z3199⟩,⟨(R u29 Z605 29),(R Z1605 u93 93),Z2642,Z3424⟩,⟨Z795,Z1870,Z2770,Z3945⟩,⟨(R (R Z1070 u69 69) u93 93),Z2220,Z2911,Z4152⟩⟩,⟨⟨(R u65 Z427 65),Z1384,(R (R Z2461 u64 64) u176 176),Z3239⟩,⟨Z702,Z1650,(R u60 Z2658 60),Z3525⟩,⟨(R u26 (R u18 Z866 18) 26),(R u101 Z1934 101),Z2795,Z3991⟩,⟨(R u7 Z1135 7),Z2258,(R u121 Z2939 121),(R u7 Z1135 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456845 ok2456845)
