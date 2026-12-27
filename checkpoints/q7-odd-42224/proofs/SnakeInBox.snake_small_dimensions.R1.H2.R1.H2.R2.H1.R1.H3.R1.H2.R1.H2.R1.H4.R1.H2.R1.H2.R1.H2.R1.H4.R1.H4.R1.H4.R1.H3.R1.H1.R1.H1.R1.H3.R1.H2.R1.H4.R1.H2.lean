import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2482507 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 102266661453876) (lf 286739) (lf 286739)) (lf 129204361715875) (lf 123709085556881) (lf 974947)) (node (node (lf 1543675923) (lf 15436636262) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 139103053766869) (lf 14093884496544902529118)) (node (lf 120409073868947) (lf 8389140533) (lf 8634112179769926238370) (lf 3375413)) (node (lf 2617548835) (lf 15369609413) (lf 68727060930605) (lf 3441023))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 130303739076749) (lf 1744981) (lf 2056371)) (node (node (lf 46732801122309) (lf 16107044943) (lf 46732801122309) (lf 46732801122309)) (lf 3557187621) (lf 9298167940976811278492) (lf 141304359002337)) (node (lf 990879889489084564) (lf 69823216705567) (lf 1062977070777794724) (lf 3195211)) (node (lf 11611185315) (lf 13960265924) (lf 139104127590605) (lf 1695751))) (node (node (node (lf 95118293049477) (lf 13893058618) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 122609976533143) (lf 16577781975)) (node (node (lf 117110136348821) (lf 131955757547606) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841255) (lf 140202833862815) (lf 3227907)) (node (lf 12819112095) (lf 140200551866527) (lf 7047274597) (lf 3359079)) (node (lf 8412526040113556504708) (lf 1794243) (lf 110620845065368920025317422) (lf 100066027552796))) (node (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 16846151899) (lf 17114816731)) (node (node (lf 118209782210711) (lf 139654083887216) (lf 118209782210711) (lf 118209782210711)) (lf 855786745484361882) (lf 1013431976714698912) (lf 3211543)) (node (lf 123705863954589) (lf 1153027620231053472) (lf 16040960235) (lf 3408249)) (node (lf 15637815463) (lf 1695823) (lf 1974385) (lf 100067101294636)))) (node (node (node (node (lf 1335429) (lf 12080242740) (lf 1335429) (lf 1335429)) (lf 1053944579064430763) (lf 132506252353681) (lf 1007699)) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 139103322218709) (lf 14093884494345342271550)) (node (lf 1286173) (lf 3557138461) (lf 59930162274341) (lf 3359035)) (node (lf 12013838499) (lf 15369543813) (lf 132507057873125) (lf 11543085063))) (node (node (node (lf 882795696851353733) (lf 116560447045686) (lf 882795696851353733) (lf 882795696851353733)) (lf 1062946280693907596) (lf 117112149942421) (lf 1126035161941164210)) (node (node (lf 14295408787) (lf 17046683727) (lf 14295408787) (lf 14295408787)) (lf 12148162724) (lf 69825498701915) (lf 141304358772929)) (node (lf 1302559) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3244369)) (node (lf 125905692565667) (lf 15570960580) (lf 9298240007368016167116) (lf 14228185172))) (node (node (node (lf 918828891648401540) (lf 125356808634426) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 1108007568553951382) (lf 25233899624)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 1107989974220161190) (lf 8265145767599913156766) (lf 3293443)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 15638257893) (lf 3391851)) (node (lf 10846928735012479320070) (lf 5436448837) (lf 140203907735783) (lf 13087506460))) (node (node (node (lf 1695903) (lf 139650862661696) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 1810525) (lf 2072701)) (node (lf 10738647188) (lf 1126002723126591642) (lf 1153045214430625952) (lf 3178785)) (node (lf 10805813393) (lf 581699) (lf 16846282987) (lf 3506553)) (node (lf 127555161342116) (lf 909391) (lf 13577312605488242360368) (lf 13087637548)))) (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 6107603027) (lf 679987)) (node (node (lf 12013723795) (lf 14362001487) (lf 12013723795) (lf 12013723795)) (lf 12148170899) (lf 139103322218653) (lf 140203773386943)) (node (lf 88521223397525) (lf 11658900736126495326236) (lf 13134568226422339960868) (lf 3440961)) (node (lf 15235080355) (lf 8412670172895966150788) (lf 130307900350637) (lf 12214255623))) (node (node (node (lf 1237127) (lf 126456051843126) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 117112082825364) (lf 974935)) (node (node (lf 10537312389) (lf 125358553464916) (lf 10537312389) (lf 10537312389)) (lf 12148048020) (lf 69825364451359) (lf 141303419248833)) (node (lf 2080595991) (lf 106115691372703) (lf 9076870068535266394310) (lf 3211615)) (node (lf 15369347237) (lf 745539) (lf 9298240007367613317292) (lf 15301640199))) (node (node (node (lf 647185) (lf 139650460008506) (lf 647185) (lf 647185)) (lf 1450033) (lf 712789) (lf 8523833451)) (node (node (lf 10671546515) (lf 126459138850916) (lf 10671546515) (lf 10671546515)) (lf 9076653868811560468630) (lf 6510338129) (lf 3547567)) (node (lf 1318945) (lf 4362477601) (lf 1908967) (lf 3408241)) (node (lf 15503515811) (lf 15906513101) (lf 131407411994799) (lf 117658213859356))) (node (node (node (lf 5436219409) (lf 1695939) (lf 5436219409) (lf 5436219409)) (lf 106114751766673) (lf 68725987057749) (lf 141304224653533)) (node (lf 1310868) (lf 8389140539) (lf 6778806307) (lf 3309861)) (node (lf 123705863938193) (lf 1630403) (lf 1941613) (lf 3375485)) (node (lf 10994520702001000833058) (lf 1958095) (lf 132507057660081) (lf 117659287601196)))) (node (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 14295916691) (lf 2023635)) (node (node (lf 46731190509587) (lf 15301640271) (lf 46731190509587) (lf 46731190509587)) (lf 12550824099) (lf 139103053652125) (lf 9445881521099197104318)) (node (lf 121506572230805) (lf 69823350956087) (lf 1062977070778040516) (lf 3211591)) (node (lf 55528894275619) (lf 8486466157489704943750) (lf 132507057823917) (lf 12885426183))) (node (node (node (lf 95117487743109) (lf 105565599039546) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 6376054867) (lf 7986798647)) (node (node (lf 14295408773) (lf 139652204838996) (lf 14295408773) (lf 14295408773)) (lf 11437512784544503578662) (lf 140202833862875) (lf 1157564758318907584)) (node (lf 6375858207) (lf 105015911309487) (lf 9076870068535266164902) (lf 3514795)) (node (lf 99517413499013) (lf 1794253) (lf 69826572574823) (lf 16912539772))) (node (node (node (lf 647215) (lf 13893107776) (lf 647215) (lf 647215)) (lf 62125695672337) (lf 14832853203) (lf 16980599019)) (node (node (lf 14429708439) (lf 131956831289446) (lf 14429708439) (lf 14429708439)) (lf 105015911211163) (lf 141302345490641) (lf 3293455)) (node (lf 53330676293661) (lf 141300197630113) (lf 1974505) (lf 3359091)) (node (lf 127005875298467) (lf 15906611405) (lf 8855513644349823500462) (lf 131951865233436))) (node (node (node (lf 14027071633) (lf 14362894422) (lf 14027071633) (lf 14027071633)) (lf 16174817457) (lf 68725718556701) (lf 139105000063196)) (node (lf 120407194837147) (lf 8389091373) (lf 15369789603) (lf 3326247)) (node (lf 15101075617) (lf 55531042086981) (lf 68727060930661) (lf 3473789)) (node (lf 102815948431523) (lf 12396644407632502292496) (lf 9445818464107209818288) (lf 131952938975276))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565196386356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 16175079633) (lf 974931)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 121510733455517) (lf 14093884496544902529086)) (node (lf 837756402579759250) (lf 4362444829) (lf 1876069) (lf 3391797)) (node (lf 2886000675) (lf 13758931077) (lf 62129722466349) (lf 3473791))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 792728653582860428) (lf 6241820741) (lf 1859795)) (node (node (lf 10182981046450943836164) (lf 16107823216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3557187605) (lf 9298154428528259072156) (lf 141304359002305)) (node (lf 990879889489084556) (lf 69823216672815) (lf 1892455) (lf 3244363)) (node (lf 12148056227) (lf 127557309087940) (lf 139104127590573) (lf 1105999))) (node (node (node (lf 112710479093893) (lf 116560715481146) (lf 112710479093893) (lf 112710479093893)) (lf 11745452199) (lf 135804116066455) (lf 16577781943)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 140202699612375) (lf 3252619)) (node (lf 14966595743) (lf 140200551833775) (lf 7584161895) (lf 3408231)) (node (lf 1368103) (lf 1925315) (lf 132507192090855) (lf 102265050841116))) (node (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 14967070875) (lf 17114816699)) (node (node (lf 7896026205551422750854) (lf 139654889193596) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1126004372998078634) (lf 1153045214564941984) (lf 3277079)) (node (lf 12953329823) (lf 1153027620231053472) (lf 15906726115) (lf 3424633)) (node (lf 15637815461) (lf 663631) (lf 62129856946225) (lf 102266124582956)))) (node (node (node (node (lf 1597573) (lf 13893009460) (lf 1597573) (lf 1597573)) (lf 1053944579064422562) (lf 8855446076609906966672) (lf 1007667)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 123709890928797) (lf 141304358953151)) (node (lf 6241361947) (lf 8389042221) (lf 13134568226422340206660) (lf 3195197)) (node (lf 15235063971) (lf 125908377247941) (lf 139104396091627) (lf 11543830572))) (node (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (lf 1062944631225090188) (lf 121510330671253) (lf 2023543)) (node (node (lf 99516339626131) (lf 17047347326) (lf 99516339626131) (lf 99516339626131)) (lf 12148162708) (lf 69825498701911) (lf 141304224686305)) (node (lf 2214846487) (lf 106115691405471) (lf 108203214782563847118569510) (lf 3260753)) (node (lf 125906229436579) (lf 647245) (lf 9298240007368016167084) (lf 14362001415))) (node (node (node (lf 918828892453732493) (lf 126456320278586) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040452263) (lf 1108003719927611542) (lf 2056315)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161174) (lf 9371954918371161129118) (lf 3326211)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 15638257893) (lf 3211631)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 132507192058031) (lf 10469629980))) (node (node (node (lf 1695919) (lf 647235) (lf 1695919) (lf 1695919)) (lf 12953460909) (lf 68725987057755) (lf 1711436586065690716)) (node (lf 10738647188) (lf 4362559541) (lf 1859683) (lf 3211553)) (node (lf 12953329821) (lf 680003) (lf 16040943787) (lf 3539321)) (node (lf 15570616484) (lf 1712335) (lf 13577312604388730732592) (lf 11543371820)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 14161240211) (lf 14362992726) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 139103053717709) (lf 9445881521099734106334)) (node (lf 88521223397517) (lf 1564735) (lf 125909316706469) (lf 3522881)) (node (lf 15235113123) (lf 1630279) (lf 139104127639725) (lf 12214919222))) (node (node (node (lf 1368199) (lf 131953610063926) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 990909030104334484) (lf 974903)) (node (node (lf 12147990677) (lf 126458065109076) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 69825364418591) (lf 1157564759124345056)) (node (lf 6375596059) (lf 140200686117047) (lf 9076870068535266394278) (lf 3318163)) (node (lf 12148056197) (lf 12175328519692063703106) (lf 1957999) (lf 15301927012))) (node (node (node (lf 253959) (lf 12885450816) (lf 253959) (lf 253959)) (lf 62125695688749) (lf 794711) (lf 8523833435)) (node (node (lf 12282159251) (lf 131956697071716) (lf 12282159251) (lf 12282159251)) (lf 1531963) (lf 12986944728738600452128) (lf 3162383)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 16175145189) (lf 3441009)) (node (lf 12282355879) (lf 14832738501) (lf 140203773485231) (lf 123155772080156))) (node (node (node (lf 10805715085) (lf 14227767363) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 68725987057693) (lf 1153060609606910172)) (node (lf 10404368998033204142098) (lf 3959857197) (lf 7181492323) (lf 3211559)) (node (lf 123708011454621) (lf 1728707) (lf 62129722712165) (lf 3391869)) (node (lf 10994736874783114616866) (lf 1712209) (lf 9445818464107210014928) (lf 123156845821996)))) (node (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 95119232770189) (lf 14698602707) (lf 2023603)) (node (node (lf 46732801122323) (lf 15302516836) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 9298167940976811344076) (lf 9445881518900173848766)) (node (lf 121506572230797) (lf 69823350956079) (lf 1062977070778040484) (lf 3227975)) (node (lf 55528894341157) (lf 14027382981) (lf 139104396091597) (lf 12886007872))) (node (node (node (lf 95118293082253) (lf 12482797626) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 6376054855) (lf 17114783975)) (node (node (lf 14295670933) (lf 123159664394326) (lf 14295670933) (lf 14295670933)) (lf 11437512784544503578646) (lf 123710025195679) (lf 1157563658807279808)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 9076870067985174806694) (lf 3375461)) (node (lf 125906229502117) (lf 1925325) (lf 62129856897071) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446929) (lf 16846135515) (lf 16980599003)) (node (node (lf 14429905047) (lf 138553901154406) (lf 14429905047) (lf 14429905047)) (lf 138001528610971) (lf 141302345474257) (lf 3326223)) (node (lf 10625756950164884652048) (lf 106115624206496) (lf 7449976939) (lf 3391859)) (node (lf 127005875364007) (lf 14832738445) (lf 9372026984762365821102) (lf 138548935098396))) (node (node (node (lf 14027202705) (lf 15033983072) (lf 14027202705) (lf 14027202705)) (lf 16174686353) (lf 123709890978005) (lf 140754468831452)) (node (lf 102814874558611) (lf 8389091357) (lf 15772475619) (lf 3244331)) (node (lf 123708011454609) (lf 55531042021381) (lf 62129722662989) (lf 3359103)) (node (lf 129204227498147) (lf 15101206733) (lf 9445818464106941382832) (lf 138550008840236))))) (node (node (node (node (node (lf 1106053) (lf 12080144436) (lf 1106053) (lf 1106053)) (lf 129205167022243) (lf 15101206673) (lf 974899)) (node (node (lf 82814444134824463330082835) (lf 16107724912) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 139103053766813) (lf 14093884496544902398014)) (node (lf 981871590655615122) (lf 8389140525) (lf 59930162520133) (lf 3522869)) (node (lf 11208532131) (lf 15369674949) (lf 68726792429645) (lf 10469212167))) (node (node (node (lf 13221666949) (lf 12214460470) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907620) (lf 51132995510293) (lf 1859763)) (node (node (lf 10537312403) (lf 16912449615) (lf 10537312403) (lf 10537312403)) (lf 3557072917) (lf 9298167940976408625308) (lf 141304358904033)) (node (lf 990878240020267148) (lf 69823216672799) (lf 108203214782563847118798918) (lf 3260747)) (node (lf 15369281699) (lf 15570878660) (lf 130307497500845) (lf 1695879))) (node (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 12819226795) (lf 1108007568553951430) (lf 16577650871)) (node (node (lf 7822230220957683957892) (lf 139652339056726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015642742935) (lf 140202699612319) (lf 3260675)) (node (lf 10671579287) (lf 140200551833759) (lf 7584161893) (lf 3424615)) (node (lf 56628540137507) (lf 1925339) (lf 140203907735787) (lf 105563585773596))) (node (node (node (lf 1433735) (lf 131954281152576) (lf 1433735) (lf 1433735)) (lf 12953460911) (lf 16846119067) (lf 16846250171)) (node (lf 10805764245) (lf 1126004372998078618) (lf 9445746397716005126304) (lf 3195163)) (node (lf 15100813471) (lf 140750441808032) (lf 16846266603) (lf 3449251)) (node (lf 11812520100) (lf 647239) (lf 13577312605488510992464) (lf 105564659515436)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1728595) (lf 811091)) (node (node (lf 14161191059) (lf 14227767375) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 139103322218701) (lf 141304358887647)) (node (lf 2214830101) (lf 8389042205) (lf 13134568226422340206628) (lf 3350935)) (node (lf 11476983971) (lf 117111747289221) (lf 132507057873069) (lf 12080021511))) (node (node (node (lf 319495) (lf 123157516910646) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 120960574963908) (lf 1040503)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 99517749035156) (lf 69825498701855) (lf 141304224686273)) (node (lf 4228128799) (lf 140200686117051) (lf 131407143297191) (lf 3342673)) (node (lf 12148121765) (lf 745551) (lf 8855504637150434525356) (lf 14362402902))) (node (node (node (lf 918828892453707908) (lf 131953878499386) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 1108007568553853078) (lf 8523849851)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 1107986125593821334) (lf 9371950412022486253726) (lf 3350935)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 16175145191) (lf 3285391)) (node (lf 11745419427) (lf 14027432133) (lf 140203907735727) (lf 13892812828))) (node (node (node (lf 927837191354318982) (lf 1695811) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686289) (lf 68725718605909) (lf 141304224768237)) (node (lf 1228948) (lf 4362559533) (lf 6913040483) (lf 3277089)) (node (lf 15100813469) (lf 811075) (lf 15772442795) (lf 3187075)) (node (lf 15570698406) (lf 1695943) (lf 132507192107217) (lf 13892943916)))) (node (node (node (node (lf 1597603) (lf 126455917625396) (lf 1597603) (lf 1597603)) (lf 97318390292645) (lf 14430150867) (lf 2056439)) (node (node (lf 7748434236364146507923) (lf 15033172047) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388643) (lf 121510330736797) (lf 9445881521099734106302)) (node (lf 121506840682651) (lf 35738356244535) (lf 130307766132901) (lf 3547567)) (node (lf 8338730055520019054755) (lf 12027664488512300269574) (lf 139104396091621) (lf 12482723847))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 120960574849172) (lf 8523800679)) (node (node (lf 14295474325) (lf 131955623329876) (lf 14295474325) (lf 14295474325)) (lf 34638307581975) (lf 105784551419033653416149022) (lf 1157564759124345024)) (node (lf 4228112407) (lf 140200686117039) (lf 8781695141208057757862) (lf 3342687)) (node (lf 15369412773) (lf 1695949) (lf 62129856929895) (lf 15436144742))) (node (node (node (lf 385055) (lf 13087801408) (lf 385055) (lf 385055)) (lf 62126769446959) (lf 794709) (lf 8523833403)) (node (node (lf 14429642899) (lf 138553766936676) (lf 14429642899) (lf 14429642899)) (lf 94905178124557991190806554) (lf 123710025212113) (lf 3211535)) (node (lf 35736342732817) (lf 141300197744817) (lf 16175145189) (lf 3457393)) (node (lf 15503581351) (lf 15906480325) (lf 140203773452463) (lf 125354795368476))) (node (node (node (lf 11879456909) (lf 14228676692) (lf 11879456909) (lf 11879456909)) (lf 132503030833297) (lf 68725718556749) (lf 140754468946156)) (node (lf 87421711769747) (lf 3959857181) (lf 15504023779) (lf 3227943)) (node (lf 12953329809) (lf 1859779) (lf 62129722712109) (lf 3416479)) (node (lf 96218878664867) (lf 62128917192781) (lf 9445818464107210014896) (lf 125355869110316)))) (node (node (node (node (lf 10000375941) (lf 102266795671606) (lf 10000375941) (lf 10000375941)) (lf 130303739125925) (lf 14430134419) (lf 2056419)) (node (node (lf 46731190509573) (lf 15435874383) (lf 46731190509573) (lf 46731190509573)) (lf 6863008549520194945170) (lf 8265136760400524181660) (lf 9408965512754617893054)) (node (lf 121506572181645) (lf 69823216705591) (lf 1044961022799544484) (lf 3293511)) (node (lf 55528894275589) (lf 15638077637) (lf 139104396091565) (lf 1597575))) (node (node (node (lf 112710479126669) (lf 13087752250) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 6376054807) (lf 17114783959)) (node (node (lf 99516339626117) (lf 125358687682646) (lf 99516339626117) (lf 99516339626117)) (lf 11437512780695877238806) (lf 140202833862871) (lf 3162371)) (node (lf 10805829787) (lf 140200551866551) (lf 1908841) (lf 3391845)) (node (lf 125905692565637) (lf 1794255) (lf 69826572574767) (lf 94568469331996))) (node (node (node (lf 1187975) (lf 117660629778496) (lf 1187975) (lf 1187975)) (lf 11215908654132681342992) (lf 14832853147) (lf 16980598971)) (node (node (lf 100615985488019) (lf 139653412798566) (lf 100615985488019) (lf 100615985488019)) (lf 102816351084699) (lf 141302345474209) (lf 3391763)) (node (lf 10805829789) (lf 140750441922736) (lf 7449960547) (lf 3252619)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 9372026984762097385646) (lf 139648446742556))) (node (node (node (lf 936845490254913676) (lf 15301640259) (lf 936845490254913676) (lf 936845490254913676)) (lf 132504104607889) (lf 139103322218715) (lf 2089087)) (node (lf 120409073885339) (lf 4362510381) (lf 15504007331) (lf 3178801)) (node (lf 8265006124671624773776) (lf 11953868503918561476612) (lf 62129722662957) (lf 3383707)) (node (lf 129205167038635) (lf 16174948557) (lf 9445818463007429755056) (lf 139649520484396))))) (node (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 16174948497) (lf 1007715)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 123709890928845) (lf 14093884496544365527102)) (node (lf 981886983952621714) (lf 8389140509) (lf 55531981545509) (lf 3359031)) (node (lf 11476967587) (lf 14295801989) (lf 68726792429613) (lf 10470088732))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 12544200348022960848916) (lf 1728691)) (node (node (lf 12147925139) (lf 16913129596) (lf 12147925139) (lf 12147925139)) (lf 1387137825643986964) (lf 1826911) (lf 141304358904001)) (node (lf 990879889489035404) (lf 106115691405495) (lf 108203214782563847118798886) (lf 3342667)) (node (lf 99517413499043) (lf 15570960582) (lf 139104127393965) (lf 14227767303))) (node (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452267) (lf 999917328870719638) (lf 974953)) (node (node (lf 1237015) (lf 125359358771296) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 140202699579551) (lf 3285391)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 132506789404901) (lf 3457383)) (node (lf 56628540203047) (lf 1053962173398220994) (lf 132507192090799) (lf 10469531676))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 16174686383) (lf 9224371956933029675162) (lf 16846119099)) (node (lf 10738647188) (lf 1126004372998013082) (lf 1153045214564843680) (lf 3359007)) (node (lf 123708011454623) (lf 565315) (lf 15906726059) (lf 3473785)) (node (lf 127555161342116) (lf 778319) (lf 13577312605488510992432) (lf 11543273516)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 5839167571) (lf 811059)) (node (node (lf 10403111059) (lf 14228774996) (lf 10403111059) (lf 10403111059)) (lf 12148170915) (lf 123709890863261) (lf 141304358756543)) (node (lf 6241394717) (lf 8388976669) (lf 13134550210374361710628) (lf 3375425)) (node (lf 12013854883) (lf 125908377182341) (lf 139104127639781) (lf 12080701492))) (node (node (node (lf 581639) (lf 125356540198966) (lf 581639) (lf 581639)) (lf 1433647) (lf 120960574963860) (lf 974951)) (node (node (lf 117110136283283) (lf 123159530176596) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 69825364451415) (lf 141304224555201)) (node (lf 6375612447) (lf 106115691372719) (lf 135805189808295) (lf 3391829)) (node (lf 11611185285) (lf 876623) (lf 9298240007368015970476) (lf 15033491552))) (node (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 8389615707)) (node (node (lf 10256777031044682629126) (lf 139653010145376) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107989974220062870) (lf 1843297) (lf 3416479)) (node (lf 14966841503) (lf 1581121) (lf 16175145191) (lf 3375473)) (node (lf 12282290339) (lf 14832771277) (lf 140203773485287) (lf 116558702215196))) (node (node (node (lf 5436088337) (lf 1597519) (lf 5436088337) (lf 5436088337)) (lf 16174686381) (lf 51133398294557) (lf 139105067180253)) (node (lf 1310870) (lf 4362559517) (lf 7181475939) (lf 3326241)) (node (lf 106113677893777) (lf 1614019) (lf 9224444023324234498218) (lf 3219847)) (node (lf 15570698404) (lf 1827023) (lf 141303419347153) (lf 116559775957036)))) (node (node (node (node (lf 873787397950718084) (lf 131953475846196) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292621) (lf 14698586323) (lf 2023651)) (node (node (lf 1220629) (lf 15034081376) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 139103053717661) (lf 9445881521099733975230)) (node (lf 86322065875085) (lf 69823350956091) (lf 130307497435301) (lf 3227973)) (node (lf 1351717) (lf 15503909063) (lf 132507057823949) (lf 12483354682))) (node (node (node (lf 86321394720901) (lf 139650191573046) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 1761367) (lf 8523800631)) (node (node (lf 12147925125) (lf 138552693194836) (lf 12147925125) (lf 12147925125)) (lf 11437260579116744491030) (lf 123710025195735) (lf 1157564759124213952)) (node (lf 6375596055) (lf 140200686117023) (lf 9076843046387410583718) (lf 3490145)) (node (lf 15369281669) (lf 1679555) (lf 69826572574827) (lf 16107233392))) (node (node (node (lf 647199) (lf 12885549120) (lf 647199) (lf 647199)) (lf 62126769446957) (lf 14967087323) (lf 17114833147)) (node (node (lf 12282224791) (lf 139653278580836) (lf 12282224791) (lf 12282224791)) (lf 105015911276699) (lf 123710025212065) (lf 3260687)) (node (lf 53328528777233) (lf 141300197744801) (lf 1908965) (lf 3482023)) (node (lf 15503646887) (lf 13758931085) (lf 9372026984762366017742) (lf 126454307012636))) (node (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 12953460881) (lf 51132995575837) (lf 140754468946140)) (node (lf 102815008792731) (lf 8389091381) (lf 15772459235) (lf 3309863)) (node (lf 15100813457) (lf 1613893) (lf 68726792478821) (lf 3441021)) (node (lf 102816082665643) (lf 62128917192721) (lf 8892402629997261095088) (lf 126455380754476)))) (node (node (node (node (lf 11074117765) (lf 105565330604086) (lf 11074117765) (lf 11074117765)) (lf 130303739125901) (lf 14698569875) (lf 2056403)) (node (node (lf 46732801187861) (lf 15436734566) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 9298167940976811344028) (lf 141304359002353)) (node (lf 720662262378037388) (lf 69823216705583) (lf 1062975421309026468) (lf 3342663)) (node (lf 10773132750418740527108) (lf 127557309087940) (lf 132507057627309) (lf 647175))) (node (node (node (lf 112711552868493) (lf 12482895930) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 52232641372183) (lf 17114783927)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 11437512784544503480342) (lf 123710025162911) (lf 3195139)) (node (lf 10805829783) (lf 140200551866543) (lf 62129454243941) (lf 3424613)) (node (lf 125906229436549) (lf 1925327) (lf 69826438324327) (lf 98966515908636))) (node (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (lf 11879702701) (lf 14967070931) (lf 17114816747)) (node (node (lf 118209782145171) (lf 138554572243056) (lf 118209782145171) (lf 118209782145171)) (lf 138001260044443) (lf 1153045214564942032) (lf 3178773)) (node (lf 106113677910173) (lf 140750441922720) (lf 109412288176133265261609002) (lf 3375481)) (node (lf 15637733541) (lf 8707854109071898083468) (lf 9372022478413690945710) (lf 98967589650476))) (node (node (node (lf 1204243) (lf 15302418532) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 123709890977949) (lf 69826438225983)) (node (lf 102815008776339) (lf 4362510365) (lf 15772442787) (lf 3326257)) (node (lf 1335331) (lf 14295867589) (lf 68727060930637) (lf 3408255)) (node (lf 102816082649251) (lf 132506252353741) (lf 1007735) (lf 100067638165556))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea41c487c90f0e146c0d281b50362005c3df87bd01aa26bc18587da935f1f4c20186690d5617f413d89ae951f1624546c4f70a312a1e53b87c90f0e115422987cf0fa2105454387d70a821f544df8a8b870a2a2605c8430950f105429e87c90f0e0e5c32089f101aa2a0400b84fd03a214da540c387074929f64888a8094ef29f453b87d293ef195c4fb4a7d94fa1922542c44107412a0e30f88ff090e2a061bf842c84d309f4134806c94ff101c0364a7d94f21f74315862f0c6218cc3eb87d10f8212f406d8a7b872e113253cc62d0c9129de324862b0c5e18c431984550fae1f443e087cf082a036c1cb844a94eb13b42864a738aa20e62513c6ab0d4a1f6c32687dc8d1315842ed824d048e0b8a343c67b0cee162c2cd8a268abb0e5c4f886230a6d156e2ad855d0a1517fe34485ff0d0d29c6302860b0d0929be0b5816d10bd290e1358a4294db18dc18e82ba93cf05e44f34a6b8d56269a534ca5700da299e07b833b05c9295e0fb8a56948b07dc5224a6584ca0d6c531c24903d929861c2851894bf16e42f247398d461ce252ec397089d296e27c851a94b31c841d94a5786720b8a52ac21f0245294e4bb87ae94a32334527c3050fe527d643889f4949b0cfc1a0806c9497115442f4a498d42291e25e863d0d2d252614a8948948b03dc0364a4383420792520c1f905d128fe05a8497147b10542174a3b82da03a24f5c29301ee0cec4f549f59386155c4fa46cd8d9a1c9a4e9c32913a528e622a8896946f04f450849af935e03ba508c2e505d205045084a3584be01b2519c33d059528c60e98339058d28be311842e945b02ac1554a2b87f613a2514c659144f196c1e34a25816a039a4dfc557137d26de248816d130526be4e187870fb61f4c2018165140226bc4db806c94470bf417587e294430cd419b806c92d707b40c281ee8e8325ac3a04a1f839e0b3250ec1d300d9286e17e83010ff528661378a17836207ba4dbc267136d28560b680ee94270a6c14c8016942309140364a0f834a07aa506c4f50a31282e0d382ae9413168c28d4a07834e0aa2502c5710bed280e2ca851a940309bc2ce85fc93ff06b44fec26f03dd27ee0eb81ea93f3195c33949f78b921a524d7c403074e0fb4036826703da07bc12589ae93eb0ed41f583ed07220e824f9c451101d27c61cb8641089526fe1c289bf034a005c4f7c0a9083210c2367c6cf13b126be20185f70a2e0ea24a6c1b5135e253447249ed8c2e146a4f5c2cb13d3185417249e78d5e0d924f2c3850a39278e0d0825f13c307340f449df839e0a5416649dd839e0792381c63305021c0c15349db85020a9a4ecc4ed0a82143a4ebc9b3002d2756111822507ba011a4e9c32b00d927460e989c7938e0cbc4e7c61b059d27360e78295058d272e11f89c9828201b24e3c32f058d271613281d303d9270e1f583ed074d270622a87ae920f241c39e49bf870a260428e49bd84ca01b23a8c75113771dd439e49b988aa20324dbc1ef03da06140e049b583460aa24d9c36f06e20e924d8c32d05c926be1b783750a3926b614782a89357115445849a9865a1a5a4d3c59d0ce9269620b842e93470e9c1d283cd0721260631184f9130210c24d0c59904e6248e20186b10bf91b3e39e86cf0ec22632389c54506a61c4c49186488dcb151432446e18dc21dbc372499f8522267605382aa9337266c135826f10c9266e3f282790ff124be497873c9333168c33a49978362155c0f44995815203b24c9c3810a3d26460d687f4931f0a34154498d8a82192243ac875002d262e20183a69313150c32449878c4610b24c2c7a9111e01b24c1c40309d12606054801692ff0e142ab83a48e7f1d9439f497d907a1e5c00b497b8d42217a4bcc1b5056125de0bc80ee92eb02ec07649738aae06d40f549718c7a1a4a4b7c149020925b605d861b055525ae3be874e92d30c7434245bb8b7616d44b3c05b07661b544b2c76f0e41258e1bb843092c3125c33b47398cae19d239bc7390e6d257e20a844a92bb255c3a7495b852202bc15547458eca1d124acc38f0865255e3be877a92ab197431449538eca1d8a4a8c4f50a9614ca4a7c9150ebd2536148828f002d252e253868092930a5c00b4947882a11224a2c4970cf1250e247847f078d1b46368870492831054222493f81521064217493d81aa113249dc17700d91d663ac8612927309e40b18362926f030415749358c72149c30782bc926700ec116493181760ac236dc05b0d9a1b6a381c703125f1b3c3b08648925b070c0f2492b807601f2494c18d03b9249e0b3817b00d924963af864892471b443b549218b3206ec28d491f84f607b248ec17709cd246e1168229030e082a48cc47b090e0f1a48bc7750ee524563be87408d871df438346c180061b0c36049138da21c4a488c48109260f1a487c0c705751cbe3ba872e921b000c1d986c10eba1c8a485c3c509451b2e00186cd0d9524263b989078eea1d82482c70705751bf6369876d0df9240e0d682a892030b6411448ff8cbe19841e348fd834606cc00b48fb8a9e23e60eb81ec91ef0f0c00b48f5890a12641e348f3838e16ec29348f1915a114c45748ef9062150c41948ed91da23ac45748ed88a622b4475c385085923a647488d10a86234a474c5450a822362473c82f0a8a20ca472c2a90556029c05b81a3002d) (ReplayFast.packedGroup 6 0xc2c3f2885910aa0f643b188610b220f1c18687c508fe292a3b1c3d90ae20c2c3f2879b10b211a421086690a06285c2ac85a9078a242c2b085650c92126c3b184cf0eca1ddc17b866b10721934434845110ba18f425e8a6f0d3a1a4c19f834109b601b4136892a942f0f642b8885910aa11a432487630ec21d943ba87770e7a19ac186864b0c0e19343e2850b10d20ddc22a845110be217423f863d097a0f1c1d4856109b61a4a26ac53d06161f943cd885910aa1154228885f10ba135443185430a82266c50b8860943b0b2c16480d714392b5626a8ad4966f034c0734b358bf617f41ec8561078d2cce0f6803315b12cc60b58179093d2c7601180c495ab19041cb8b2b09362ade22c8457088917463168ab689ab19041cb870116560e9c56a83c709aa10142e88b1d0899252e2d9894a937b0d7c1b2814b137927d633483b5077a128c4fa8b2f816203c2596c03112ed2cae1e983a491ff0cc4197806c8d371aa431e84bd09ce0f3c20288ff0d352ca630f8692964f0dbc1b8839e964b09dc4de4b238c7e1a6434b83f10c4215a416481d70bb10d161a1834500d92c8620284e6963f114454c885c963b0364036469b94421a5a34cc69b0c2a1a6258dc92709cd242e1dd890a96330fc41f585fa962f0cb41b141e183c20d6a58ac3b70782126a589c5530a31129622888ba893f12941dc849e96231e5c0364b0f8ad6081a586c1b70a35100601d8b0b002e06bc03e8223080207f41e34b0b83422c260fc8222960f07e40ca4b05832e06840d789db002e025c581c0fb02412c0616281ec95ff19343424afd807605a409347178eba1c5a57dc7630eca1d4a57cc3a114e60ea257bc63b0b9214c257ac44b089a106c2654af384d60d72578c3db008d2bbe18088688e4f1c9c1d94aed882a10c2575c28d055d2ba62b8867895cf0a0415e4ae58c3210b2571c497085d272616682cb04922722570c627055d2b7e311853a95bb0ab456dc62708612b660b580f112d62b5e05880a5002d2b561cb87010a6213ec1e34ad38cca199c1e3491984e2098403646fd84ba1bf402d49118cae22ac32c888b11ca22e448889188dab1b5402d4ad189da1492567c0bb085d2b3605d82aa94fb195c4728a7d11712b2e30f842e959302d42174ac781820aaa562c61f08592b0e0a4810691eb18cc32448e58cae222c47a87bb0c422392560c0d501292afe124834c957b06d41544abb81be0b3255cc633106d1c8e39183b2956713b42854a9f81b6112a514c08f153d23d632b881b156621a432b888b115619744288a290cb223d432b86af08aa233a559c6571566206a55bc62f11b92ad630e8aae9567197432b8ab185d62142557c5570a352ab602281269557036c1654aa987021462553c2790bf923d6455888b05ea0bcc3ee87fd11ea2a962d3867a94fb195c44588ab1452196430f8a7c9547036c4f84725839e0b22363c3b30d8e1c92550c0450459082e121818d04152a7e0a28106953b0e2428e4a9b83fa08aa49dc16512752a6606d80ee952f036c1664a9589ea19041cb85490a6d2a46015802d05792a1e321864511662a0e22888be8d0f1a1c33a83d314512536240894c94ef11740824a2782ea09dc1b146df836e07aa35ec14300ee01b2051c00301461af43b686de937f06f40d480169233187c48c494d882e10ca4a4c4f5070a24f62a4851c923310b432c865b07160f1a47ec1b7071e1472297ca77150e14ba2e5c58b0be514be3e9853d129a14bc3e883970b96262c3ec4701896e191e20d84448b9719041cb853d0f9a1f243c385450faa13d429b81d103aa0e9c1d28405071201b400b84bf127914be4a6853d0f921e1c22887cf0a5e1f642a287d509ea0e144df81b70a3914be22887cf129a191c3e9853d0f9a1f243c3840307520dfc1c38a970a5e13ec27e891911f914be3c387c90f9a11443e787d308060ea41bf8387152e0e9c2978919078e2a4451387dd0e021f0432189490a6607b416685cb04f6035c0364a278c76172454186a509721a4a380c7d308061f3422887cf0f922a541d383a9070e1e1c1bf8a970a5e246454d87c515221f5451383190e021df454c4a9b8d6205e42744a278fa61f343e48a270c9a1a1c3ed47018e0210bc04b80bb0f7e276c0cb819b03d209bc3de4a998e0e1dec342843d05760a0421780bb0f7d2a463e4878703a223f600b80a9085d14be3e687870b8623f4054852f0a66075454c85fb0d621f142fb86ab0b1a2a443ed4a9984f601b40b280f08a5f02a42e187cd0f0e14bc21784890fb62a642c687bd03da09e418287c4953317cc2fb84dd04f6099c07480d100d923f62e187c90f0e005c0e885330c3623f42f985f70d561ac413787db0f8a2a4618287bc91fb1f243c385670b1616340ca87db0f7a23f45484a978c32188c20c8417002e0f1c0e885c30a652a5627a83850a32165c2c48919078e2a4e20b842c929b1f4c29e87cd0f921e1c3eb85430a821f643ea8403129a1f441cc8451073e0e143e7494d8fa6150c3ec84030a821f5429e87cd0f921e1c1d4838107122534311841b083a0f1c00b8589034a146a4a6c53d0fa6100c1d4838907021f243e68787129a185c27c84f7002e0f1c06a84b70891253629e894c935f099c036494d8fa626bc2ca85990fb61e1c20183a907121ef44a68a9186161efa4d7c7d30806)) (q (ReplayFast.packedGroup 6 0x19a4382821b140a1ad4331871515fa049c1108a448e2b029405880171426107e0fc82e28437107c38a8a55008a010410d8a1694ab2cf4091471580762bf411480a501622d1a382c45510be18cc3cd885910aa046c52a886516121dac38a870515a62c14522ca45008a2b5a584c79b10b22154324854509d221840d883fb080a2b5e20f8a450082087c50bca1305c20b8c07e8a16948b048c522822295a700ec57e8097014a02c44ed8017032e2c2252ac45510be046c4c14a058b3e16341e380fd14aa0b8220fc22d0076107a220c66505c5107e1168225154201040fb81f903fa284c0368017078e03dc05280d1083e0252200c401047e046c22089e3868e0504390c14b01dd110611f879b10b22154220847184da01b2220c141028e048c02282170082284c56982e88803135440f84010f362164334844102da05a452686b68883110440f84010f36216442a811b149611c43528a4d10ca00ec57e849f012e02940cb89bf0e06151443044718626207c319811b0cd221a435a864d08062d6c253814f0d0a0d2c3bd824d0efa1d7c3b886490cd614f4502444189aa11c4537885f103e1004319879b10b2215408d86690e421924228853d10ba278c22086b493c71a3c526874b880a1382220c40316b62c9c1d3814f088201b451d89e315ad1c862388a6f10be100418986330f36216408d86690ebe1dac3be87150ef61c145988a4d10d21ad457f84a716b517061d985c10e421dbc3a54b5b880613825acc9570ebd2cc601d8afd093e265e04b819713b51006319811b1496133c20044d585ee20e224fc12305b2088a200ca6f093e0bdc2008838893f1e6c42c864909c613a40a78403080a219403685450492265c430440194de217c18986330f36216442a875f0efa1dec27184a7029e2bfc434833f097201b420080a515f9046e21086690616046c24f87e50f161fb426a8b3104ee09940368b5181ae03ba495c07d01e20f6c00e804c89ab24ac26a4b3581b62ce2495c32705ee1f8a24fc11b12562d44135849e81c3191407082ca96470f641ed822895f32c8c34b81d30c420b2224fc66908422d0424f8b31166a0d8c26d829f084220f4228897701e2036c069887915f200940624b35853e10843348b31107a2d0447f86690842127c14f8b3496af06bc0f24b5192562d2e18687c49257046c5a58b5104d624aa5aac0db088d2d4e588806d052600c401982c696232104588492b82e60d6c0b9836509b60bdc19388410f2e24ac47f4b519696046c228885d01b628525a7c293169b19940fe82e29213193453c89090cd52d2e08d8455094a036c53780ee8bf30f3c1ec85f8969302c40734b4783f2005a5a1c6650ac2159c5a18694831f06440c78628968b0c3417b87c29687186c1714b158aaa17f2514ca2901d11cf63ba873d0a212b5625984af12cd1bbe1d986cd0ddd27060e181ec8edb16cc2f246d38da6016a374c63d0d391b4e369876d0dd111362cc81b10a41046e185811b089a2702482c06100be0d3234dc1af04451136210866916621a6c22687e1120a27d618687bc920b24143f6878b04ca09dc036897701b22ce2482c2810f161fa4334842116622b644bb853d018e19241ad875f06261df4482444d8cd21084598844d0d3718cc5998ab910461e4c413869a889b09ac226494381b212fc223477387de0fac27344d58cd2108458a444d8cd2108459884d506b5111e223861908991356334842116620a7c59a84d50ee620f60068031000a031407447738cd210845a0890b13a60bdc186894289ab2cb414f866908422cd44fa845109aa11a4210866916862d143b987750ec2192429e854305ee210441e884515aa212a5a2c2f7108220f451088510c9a19ac2bc88490aae2b625a1c2f7109929ee3208a7a93eb0a7c3348b35166227d44e94b41876a0ef42514b3f818e03aa59acb31080a01f401d803912ee03c404380c493830c2c4e084550fe5270608d826b13812c6e07b82e103f2085c56b811e93830c2c08d84d50cd210844e08b1596620d6a36bc74d0dad27061358b15138219a42108b31166a28843598364962b19a4210849f16622c5402e806104e200ec03e83cf0936117408f80a50162005c173c1a112d6290c111855112510b86173862105c12ae63168ab889ab108426a8b1a894b11542524b3d948a08a259dc45d08b6047c0208a1288b7116c22e82e4966b0ed41de849a966718c4319882a964f101c4954b1b8cd22c5424f82790ab22cca3b1c03b023d13563b184d493432c9c59a47638d62100c13987630ab217ec4d08b3b000a002c0d78b3503d2115c1258b1a9677100c2ac85fd07b2108459d439186de0e4259dcb2707220ea226ac4030d62108433487e90f161fb422887f11662139c22b84bf04d2135259cc4510fe1250e41e89430f851dde2a685c90bf51d8e1398559163113562ac8b348237207c26a876306161f9442c885505ee20e418687c50eee115442f811b091e11fc50bc665078d1dde40f863309aa192418687c505ee20e43af877d0e0e1d8c18587e514961e6c42c8855091e11fc1e381fd0cca1ddc5098041035e08aa08dc2f710721e6c42c88550e060c340cb87c5091e11fc1e381fd0456010408d8a1305d11dde140885910aa025c04f87c508fe28ec1e380c703fa0aec18982e28ecb035422447638c66) (ReplayFast.packedGroup 6 0x2c7e00a801300161d6a3d1c0150026002c3ae46e18cee196c33d85a70b26216437080150f452c264208b088d1b111c225868d163d2c263708b08963f188c2984a2d852228b258dc3f512cd2c662238449006a106c20e801506e52c5e2538393088d1b8633b867b0cb2196c2d3800a81e7004c00a87328107020c07986e1019d2c3e3118444961319dc33d86590cb6169c582c015002625f256cc01500261d32403c015100d2b5e56b87bd05da1f0a56bc2ef06061f8a569c63705712b0631d85cf0a612a6e0a2808f01c529d601d822294e7173c27d856e94db09b412f8b5294d30a4c0fc81a1039e065430b82cd0592035c19c806d04da079252cc0a9166d295e1938a5584d60d6a525c38f004e16a41164a4583f2110400a4a3985362d340094a319462225a51bc419085928d633384669463114c4494a2b89ee18a250cc29b05320f0250bc0a9158128161ec83d5086527a6333885505c926c6149833d1347198c171488b8cc626c2444c26104e221fa442c61b13d1220614d841901a203fc04a487f93a601b407b82e090df1174333886f10f70a6417448798c4e10ca43ac281057521c614082b890df199c1e0885505360ba229ac5350c2e14e242ac1010781208e44781f903fa002c403c0130f0d1fa631382990f930dbc21947a98042011a3d2c85903fa002c42c81f903fa1e8e009875c8f17018c4d140178f6e005a3bec7af0ef91dd63dc87748edf1e4c3b7475d8f361d723adc78f0eb51e1e3d488748eaf1eb43ab47558f6a1d523a6c7870e991d263d987488e8f1eec3a347338f161cca3cec3ed14090f1e3d283c68e1b1e8c3864371806a0dc23bdc0330ef50e661f683988e571e94395439587ca0da41ca43c78f3a0f1a00ac015078d002e00583c68027004c1e34017910a005a3bec87b002d1dd644480168edf208c00b475d90aa005a3adc807002d1d5e43c80168eab220400b474d8f92005a3a4c87f002d1d1e44580168e671fa400b472b90e2005a386c86f002d0f061e0801686e30dc400b437386e6005a1dbc3b7002d0dbe1b7801686eb0dd400b46ff8e1a1bfa02dc73300b5000e39980028e3b1ccc38e46c58e9a1b1238dc74d0e551bd63ae86f48e171d7438d46e78ede296235fc76f0d7d1b763b7870a8c271dd4309455f8eea157a042c77501091b663ab87548d931d5c3a3413b8efa04ea309c75b0c25157e3a4855e82771b9c09d40858dba021202dc6d900b5000e36480028d8b1b140014a1387822cea4dec0311379268658c89a093670a4c53445c187d21702343c36f0d0d1a261f88688934701a451b498186ea2602476c9b31345129625288ec8abb19042ae498d8c5e2622479c62f131918e631c88f29417164c54d4a078a8229d2502c37114e5272e1498a56937f0a4c5184965851e282a494c28514d923c62aa8a18839300b40e441cb805a072a25ac3e709690df61b3837c872b00bc1ca43f987c60fe2067c02b019d1c2619e87088d7b0fbc35e4795851e281a205c3eb0815038e01880e28ef7090c49445d987e217620eec03303b91d6625288f089970fbc26545d787e2175a2edc3f10bb517761f885dc8a030dd428044cd87de1332264c3ef09910e661b883988bbf0fc42ef473d848e2c3a366c3ef07d61b32173c6a9162d086e173821b16891c8619986a706c51be62dc84ed0a4d109632083970a61086e10d86f905ce086c39e84250e411c1e1cb83a4884b0c34297875f0efa1c1c140835b06260ae415d81c3018e07b40f280e70a7a109236bc6d700b51cf63198721861a1f02384c63f0cc61a7237cc32706b50ece1d989650e611afe35f80028bdf01c437e42e7823617bc17346cd89c2225a2f7c3ef07d6138451c42e78436046c33482e706ca0d6c193832f066223fc01d8afd02460294058810707720f141e0891b002e17bc35885a9137e088c0c68a428bdf086c173835b11fe00ec19783270236048c1988afd014a041c1e2891b06660d9433486b30bde01f2173c21b05ce0d6a212c097032e1c0a1e1c1fb04490b9e10d811b05ce288455c83c306ca11543ac86b10d9a1be404b8121028e0d341228225032e06c417b8851109a21242bc85450c9224243b084250e791be61e182e714420d9422a87590d621b3437c8245044a065c0d882f7103a213442485450e051b3633487090ae2088436680970242051c1a6824903c91b3636686f98e4201b2366cab9062608bc12481e70a7a19243af877d0e0e1dec17b881d10a220ec3ca883f109a0a0438182b90c9a1a0c48481810b6e16e4236847503960ecc36686f88e13048c0938709028e02241a68107048a0ee41e283c1044626fc2d447598cd21acc43d855915b11c260918229028e09141a642e78786017c01d8afd02460294058810707820b9c00b449f8efa1c22173c06105cd0f0e33489d300762bf424f8123014a02c4480807d161606c41b285ef07a2005c1e185a88e2b01dc4e544d584da28d2200c4f90329086e10d845514de2d2a13ac60f054d086e58f8b4b103e100410d84d484c71df43ac421b90aa21643cd821b04ea098c03b815d146909d602282170082285a131c8590f36086c42a8b1b04c6046c334812702461c5407e86630cca1ad41e38a2b1495098e13a826300d9086e10d84d48e0b031c0e182bc8437086c22a8a6e84371e6c42c88550236))) (q (q (ReplayFast.packedGroup 6 0x1834285479785fe20e463d88470f2e31ec40e8c1f10860bfc41c830d109e30445ea867106121f8c135884718fa06bc0d0897d132a035463c4c7d844a07940f785510ef5307e63d8455108d2f5631983090fc60c3442782ff10723044356884d0a8a19243b587610da226ec60f8bd50859307e420861f082e307c33c4bd586ee0c3442782ff10723044356884d0a8a0c243f1826b04ea10bc0cb80b901522f544be86790ae2142c27681e503a2212a5eac8410c3e196c32c866d160a08b41eb842c89df13bc5ea42cf84ee099447f806d01ae0b3a4e6c0d313291e5e420879708a6211422a80db10862734077817511fd31de31d8c7698f731ec186884e98f70bfc41c89e706121f8a4f3c26b13cd09d6216842f06ee025c13a850e98230c2460887e298f3114c4224c778baa0cd434a4c75862611444228c738c8a2aaa4e6c0db01da26544e680b912f931c63208940827f03c409f80ec98df075c0f680f101da04fc13d4c6d83ae190c16449f78d3e18ec4fb4a018d562802360c1990d81151e2a38a0c98d712642cd867898cb05bc6324c698b8613ec2124bdb83ae2f6a62fc841090a317a633ca9510892f6e2a28bda98cb057c0364c638242047c1ed804897330c2c187880117321f0a53fc77718b629fa630c16b06c9317e24c8b0498bb0e5c5fd4c5b8b9218ec349814f0d2903e607c8466973715642fd4b99973206ac0df8b9a98b30a3c148897c8d1b0e5c3464b6b96d61a0a62bc77f1376142a62ac0b50869314e4dd8c4498a3142c303866a989f0ddc2194c4d8b7a16dc4b34c4b804607aa624c41511d5311e29f86350b722b4237cc53f0df12b7605d8adc988b0ddc2854c4387a60e42620cb470c0e149261fc7e3035a1e544ce82b105222bd605b897c81c3111c2258af50c4e053c070499d855206e43ca899d12f92b3e20a8ace86370c6c12a835296ef15cc5bb4c3d818e03ba61dc41508592cee2dc8b470bfe194459d4c3981660aaa61bc0c7088d30d63a785e8986713ec3144c31817203b2617c481085d30b6329868098570e1c5444b1b87ee2c6a614c5fd0be609042ef4c278afa179a612c65b090219da584cb090fc51d063a08524984705bc610c27706c9307e2d385931609307605780c312f9304660e8b090b26304260ec6750cf61964608c84109023042343c5950cea1a1c30e8518983706cc0d1897c983321042c785a11609303e1568add05220a3c6074c17922a14a260ac4f50a6d304e313842e9823124c5824a038aaa280a607c38f06dd3036361836b15220af415c86c5026a1b8c0674bed86020bc440049af85e22fb2121c243135d302e0ce82a6883f0a6420f4c09853603ec17249af831a081a13dc27b135d301e0d6898e980b0ddc1d04c03872a1c2c3914c018af615cc4864bff88060ea2564c48b15912ff604880e297f7191406d895e97f30a5414b836e97ef0a1c14486be97eb0e1428e862308612fce3408bf192ba17925f7c5d30d292fb61808305060e20043f187c3173206e40d38b9b92fa2e6c14882aa97d709cc1b24be985560ac4148828f03762f9e0df873297cb1ef4516873297c71f0405e876e97c302ac1574bdf85160ab22ddc5eb0bce0fdc1fa85ba97bb0e5c45d493384e224ca5edca9510912f661af836504e228825ebc0bd01561e1a11ac2350b812ee62e2865f0d2522761f483e509d613d45dc889c97ab1c8c27886c097a71e143e3896697a31c8c385896709660e525ccc2a905620a441478b98979f06ec1544bcd85e20bdc4014bcb863a1a0a5e4c2510bcd2f1e2db8682978b1f4c05580bd0ef915fe23a857f0cd52f0e148876e978313d42a4851a90fb226443e87b112cd2efe20d862894bb190452e45b58b6a14925dec4f90a3d2eee0208028977318bc2924bb78af61b9a5dac8a7002a002c00987749767129c1f984e0900f223c4034bb18b2a19ca5d7c6590cb61e8a598cba916612eb63d1859b10c92eae2ce85a7174d2ea62ca85a1174f228c00a800b0026005a598c8d31136166c00a800b16612e2e2ce8b8a974b1fe42ca87f497471f642ca87d49743196432d8b1e8dc31b843f24b9f8fbe169c2c98b1e973b0c9419186d4973702ac5ccc0bd12f92d2e2f58b4b07ee1b525cbc36b050a20825cac28b05552e4e35186af119d25ee4bd886897232e3c47086ab119d2e3e350869f11952e361f183e90bd12e2e2d188d297130dcc1ba8628970f22a43518856970b1abc35688ca97070c4c5a34895912a1aac4504b81970221a434f886497031a8c35688e096ff168c33c47318e6212d2190c655026e0c82096c12d025e1a125bec3e907ce1a021b5c36b06da098a5bdc655095a0c825a5c5eb0bce0fd45a5431f8caa0c7c2de868296f306e41584b778af61c8a5bac3170d092dce18b8b5e96e316e431a868096df16dc2b985e686430c843424b1387022c4a5b6c3810a9214625b5c95d0bcd2da632c858f0cf1201e00588068f4721643d14ad980162b625b3c5a10b1e2c7e4058b1e96cb15842ec4b63904e005400580130edd2d8628687518ea2179a5afc655168d2d7614582a896b714c429b824b0bb52d4e12085d8969716dc3734b478c6a16e43414b0580162c1259ec59d0cf52cee25484ad12cd2b7e56f844e966f1fb43fc859b01e7002c0794b3180261d22593c80b0cf619dc2c5859b0cb6) (ReplayFast.packedGroup 6 0x202c14086490ebe1d9c361891512ae1b6415d86390bfe179c2f281370bdd1d462be8cc50a7e1d42520cc2313a6330243dccb9199601b2302c221001e002403680f718c513566348c828443181400781f9044221ec58587150342135411580f71a4521ee0fc82211a3a0b82302c00f001229040fc8221002a347443d42bf81660ac215bc2bf0c0a0ada692c11b10b5076632181d9059134861108b0b001e07e41108d210532135407b82e105d21c546088d2387b2048a690c1f9044206841154a458602207a110c00f0012290402282211489347e0e88b0688e307e40078009148211c452282e1008a347607b84d5801e13545854d198cba2582238c00f0442347438a823f1a32051c2384d1983f2003c0048a41024621ec24a80148493164468c422183f2003c0048a410532011401d801513a6293427f887b0cca051c4d9834b04920934110856e9a3b07e4007800914820a640d08b0b14ea011400a84ff10f609240a3806c9a37169c2c980149a33169400a4d17902e2d1c40a4119885a04642184d158cea0f6433b4d13863a2b4a688c48109262d8a687c5a30cb619e2520c0fd0cce28645204cff816603c24d1c32d1345326619482e098d316e43a8427d82d609f2514c62118d109f613e827306b628a413e827319321e4c41389d30076048c48080fd0b3e16345b14a29993209f440e8ce7106a28a417b87fe9453326413e80b3024e01045e182aa84fb03c4514827d19fd343655c86489a0303f40914a29945209e467fc3650d6220b422a8cfe945332643c98827024234041dc8a2913a603dc134835a9a03326409380491a02326409380210d6220b422a84351051342e13c835a9a1309e41b04d078b1619ea682c04104592f0e1478bc29a070a341554cf38652080c1714c9982d603c464c87ff069e33cc41a811b19ff02d44144cf38d5a121424c8cf319fe19d264cc109017a02ac3b7828f1931340613c836499ff19645b1487b8cca21ea67ec5890a3533ce1ec8cf299f707dc1114cf98cce33de07e82e48883159c2204cf582de00dc0934cf3890a162c5b14cf18b1619d2677c28f05551d9620e87649607029c0b68b0296832d043664ced99720b240ca824506911b4e369815a960f0a6427e81a1160d33ae0fe858d0b8615ba51ac0fd1469242e030890a97a30da45e844d18c6a1342525c38d1495334e1b48cd294d3003c53449e9801a27a2674c033006a14d22d8c3ed07e214d22d5c5ab077616c22ddcb8d0b752f461f38bd098df153c6374a4b8042292a626c3e918992c6e1f18b1a95ab0f9c56a4ca7836e329a669c3e719a533263118cc88d1b18ec3464bd38f962f4a522c2991489272665989c895b3152c56c4b9985f22e623f4c29b0fd10f0e2c883c293d3199c4f44cbb84da2d5a161c61b05850e8e2ab83a29913155c6544c698d4e322254fc645153d2db627a8b6c9627165c5894a17883a285a59bcba5166d1e2e02f878a9577191455d4bd78c8a32ea5d5c54d18d1151e2ca8546975303045eb4ba58b262eaa5c9c58f175125ee5c9897a97172e2c5d24a738cbe29ca673c6ad16792b0627d8ac081e71fb40794b0590822c12440c0a9110130463328c1098b30a3462c47a987ae1ea23cec0350f390e6601a8398878706a41e14cd78c2a185c122824d0add1c9e0938121008203ec3a346cb9156002c66b45b58822104c365871f0e4e0e542da4ce5816e06cc1564ce3827e038a670c09712c5337e0fe82e899bb186c1564cdb988a10b266cc0e301dd335e455801500261d1a564c6191591242e2ec840509ce137c0b8890a87bf00e40038027042a0874172807d07be04540824c8d86520ba40c3820693d3040414d8011000e0f144f48c8d05d1329e2ab83890746329c2904cd5864e0a4c1644bf197e217fa06fc0df083a1122669c4ab0952300a36fc5570dbd33462a88532999f155c28c4a8d870a155c5464c158a963052666c7450f022d7a161c6270586113a665c29303a60ce41644cc9885a10bc012808706e9331e3138444998b066c2be8c82998709dc0f74cc186ba0d7c1328c64997f0024625802503de147411e84f503b932f627e81d10a6532ee20e80df089d32e6166814b059132de3268680993f0eec64f47418e821792570c41915c232d60d181b306e532ce018803305992f861488be0996309b4657c1af03dd1c9614a872487470e241d14cad83ae0b32655ccab10320bcc3fd4cab85ee0be43ef4ca9836e07ba653c3d1081532960d181b30e8d328e3ab89b5851e26d2650c0bd1935327e1e2849c993b197414682e497c71f045168c99051e1dbc5f18c9b83660ac264cc7c1145a0aa415581a317c5325e1ea8390992b217412b87f099271dfc48b866a99230c745af4c8f885e10b4057836e991b09141034c8b8ace081a644c335190f173434a4c858af2320e276853f0a1931f62bc864d18f91be631a86f898fb19ac31a8c7c99030a443ae4c7f87e20fbc3494c7d8b721dc448a84ed0a7e149a268c7790db21dc44ab853f0b72297c268868098f70a541b84c1f861a0bfc4334abb852e2aea56cc4f5036e06941b88536939f1f3456c42c7939e0b1a29cc6410aa20e5c29c4c118cba199c5da4249848a09240ca4bbf8cc218f45df4b2987da0fbc1f8863d1652113a4d6c1ab13590a7600a801300160f1c14e8b8897ab)) (q (ReplayFast.packedGroup 6 0x28444d8b7f04a6124469b40a1822e216417f87cd1a86223c3b089bb0e5e1dac368825910da1e841f0854501420a8415186110c1a104420982a71816142c0cc8c008547109c22a84690d9a05b444b42a1911e350c05082590a8a224c0f088410ebe2454361886d07c20fbc1f8837906f60a8c150850703320d3413183bd113e0efc4138709115619443298c03188d0efe3af86c307da0fbc61b82ba877b0fc429c81c303ae21c4413434d91262454361825910da1e841f083ef07e210342da889f0a7229740e181d7018e0adc41342a384b21dac368875f12ae0fbc1f889db054e209c305870911562d1c44f8551138502861f683eb0142026c15282a3180a09642a288930ec226ec3af83ed07e22764287889f09d6181c27886410a76070c0eb8c0d104d0b0e559889e84a7228c45382590bc22dfc4cc84910d71078608b82eb10b1045e45188a7022e22ac32b8c230c7a07845184117822e0c4c3af895704b201ac034867d0586224c1de8841069a2d7c44f81d701b6094a1dec1170cfa0b0c44983bd10160c4c3af86c307da0fbc1938827186e21d21dec8a300d601a41df83b5136a0ef41a68c11051a263c60382ab03663234044872a877b26d41f683ef17ae2e546418b5c858706340f0c8a30ee6229a0c6c4371461045e0c688ab1146229c08b87731651063645188a707de0fc46314117904e06343af89570d86228c4538259022e21046a08b410caa24a45af81c30d0a031c44f82530955045e30a861b069e228c4538259077a01ac03483bf05c60b940f08207002204140b581170c8233620f0c8a3114e0ef40348a5513ce05ac082808f1a7628c20c6c8a300d60efc1da82c303c231a44208c11031a16c417282e105322ff410345b191460ed460883bd00d216c4171829905360414395816b169116c62d888a3114e0d3c12c83bd00d601a41df8bfd040e004408b810497fb228c45389e71a59063645188a7076a30441a78259077a01ac03483bf17fa2a6c047810502d629546a782e3040e063408b4d4f87da0fbc6634bfd91460ed460883ed00d20fbc1728627088a2ff269dc3ed07de111a634cc6910160bd417987cd0fda31fe0b58a5483c30b0c413875f0d86070c0f08b41108131a64da899f0e562d5e0d98d2e83c31d7c36182c303c2209c5ab880b0502070c1f683ef057a031c2238c6883c3228c1da8c1107da0ef4035806907e20b84171862505320a6c0ee81050a6205ac0f04c699146229c1df824313ce28c25abc8a3076a30446344b419146229c1428d4105710b0e12c88a3114e34ec4558b41113e16e42a1875f12ae24545ab81c30a4e181c5b888a3114e34ec45582c30957224c25588970ee71abc3b942c387da0fbc06d82c305952d5e5a0889f0e4a1d844dd83ed07d60b2414b828b0e56202c5ab83a311352d5e12c8cc50fda09ac5ab4b4187da0fc40eb82c90c4a14ea451c8a31156353c42c8d370d521dca451c2591a9e216433485e107d60fbc33e88a30d6605e45a0880b1aae35441f683eb0aae31fa6abc88f023613826aac26b043535466a7885904b2178433e866911461acc0bc889b0a8a15e426786cd08d224225a0c2590bc219f433488a30d66133c6a88b411aa702ec0784b418cd233fc5a04d519a9e216412c85e10cfa19a445181790d65228e6a78859114611543b988969147223c6a888a3101535466a7885906160c343f687cd04d63182378c54b07da0fac63f419f80061bc40cf4d4f935e0c04182880b1a9b301c3f64d4b8a8a23d22d8c5510b6135262a18a789a8f01040924d339a66224a6a2c3790a15350e228888e98d30a341de8069077e267c61c898f020a31a464682e484a70fb41f783f104a535061f783f106260c7463188aa9a7f05ac1ad418d87da0fc40c9818d0a7534f60598b949a770fbc1f886570c7e1a7269cc415017610c269bca310c7a34b269ac0410162049a699c3ed07de2d52698c41906e534be05b82b09a5b225c1f683ef146211544a0888e9a57034c1664d29892219ea575c1ad15d5349e0dd8aea961f2c3c29d4add832e0ddc56e4d05835e3412451cd2712b626d44514d2792b60ac44da81b30e55344e0d682b099830a146894c7187da0fbc6384c69834e06e43954b2987da0fbc66042c587da0fbc1f8862b0c5a18bc31986311156227c41388930d3231a4594861d058a14ea691c48909bd33065aa8a308ee705e43b94c8380461caa040c0810579303e05d8c0e8a2f145c0f7492f8a8224ba569c28106322b4a63fc385073d31a631f8c7e925f24bc5034adf8cfa0d2a12cc2591385228e061872a84b3156445142538c822b7a08bc859113e0964129885903f206841358117044a168c44d42538fda0fc41f78c6911560fac66089b51016320c32e81a504a615c468ec55713d93306357817309221392641c7ed0bde226a634c32d18c71a8c34c4253912e150c129425990b2318c44d82590922125c44b8455111d096632e8c231156150c33c86770ae2168c35787ed112e094e53c81a50b7221b43d083e105321d7c3b389570db2179c2f2825104b2094c1fa8b3b0626155c171818d03cd318e4da880b022e17bc3f64c238d4631fa2f7c5430c5e24bc662411789da150c31788590f420f8432e8299041a07e40d0841f04d60ba44d18313064e2c2c11288ab104e045c2b885b912ca) (ReplayFast.packedGroup 6 0x1f7a599ca2310020bb43ef4aa397ae1d6a523cbed1802206216dc65d0ce9076e07b8643052632cc374806d05b6076c1644a1f814a02c43ba49c7814a02c43ab48a7814a02c43c345d183ae0a2c27e81a319d9173632c8c32868702bc0618b88859f18ac3178633059e229c2e8883101b60d0c46484bd088e00d41a285cd0d520b3c31783431192174431588a70c6620c43088345897a036c224861f088e00d43508c65148e0934674834486870b3c453862f0c6620c4315834311f71154459434381b62fec4ca80ed01722c6450f8754859f18cc16783428c0303ec04a42cf83ae0b3c31580db15450b3e16786310c56075c3008cd51819180631889c710ba2d8431886011a66274c46080d711f50b3e31982cf068718ac4e383431665191e6a1869686870e5c2a8870715820e9c1e68b630986191a167c9c70cae18ac1a186a3066631dc4e98d2d059d0d0e315834301b6075c551c2cd0c4e2a8a618c0db17f630c41b843438cd2271c318885d068623043008b61867a0bac42246018c62075c4e386010c5634cc4e982c90e4a034c06b86250eae33ac3ce86df197616cc45e8c950fe215142be819b16c100f601e81269a9b12640054c1581622ae60b480e8938f18c4316862b15721eec46280db1a9a271c43481d700d62ac24e3cd2d03b6271a47cc1d711f230526a6c62d0c62231454c8ab8982b305458c82cc859f0d8c0eb82ce9a87131c0364d4183ae0b3c0f64d3b8cc6302269bc38f037a147a699c1d7058d34b60ba816300d92eee06a80ec941302c45dd468d83622822161c54b072e2a5434683a503a203541614d23871210741b94d2182d201b2539c00b002600543a44a3583fa29ca509ca131469346e3f98593155523ee13d88fa99d7075c646806d0c4a24762ea879c9217125c62a45cd81b612f42238449082a187c48585cd08062472674c773164133662f9807b0be931a63318c688ddf1bbc0ad4c8d99660d143e64a0f839e283a01bc1b7006e00a2641c06102f931ee0b480f091f3075c16388f918961c540734c7181de03b438a802303c931be052875c98d32bf43744c658cae1a84349479d8a761e742994c01853e30045e6830110713006600886696932d24631c2ff18470bac3e14c0d9186301617b8844980722dc17b884298030bac4274bfd90b62f6618088b697af0bac4be4bad90b60bac4214b4990720bd43e24b17818e2c5a4fbc58f0a3d229e3178631117d0d0e2a785c919d218c459988c30cae1a7c4fb8c5b068609ec4534b4189262aaa168c33d05260b4208bc4210142045a594c1d300d92c962ed853a96330a5c63d4af785ea1f6a577c00b002600543ab4aab8026002c00a877c87170e3c1c58a7f878e29b6009801506dd29a6009801500161d52526c6a312c129161de874687df12541f74a33852628ca520c54d15ed28e61c384349463198c1498628944321942c58bac943b105c24088ea942300c401a844a8b9b0d1434b8695098e173403649d3806200cc16349c98ac20f1a4e1ca7d12c126f645784910f9d26ce46784910fb9242e01a84bd148e1a4c48583449277124c3d1492785361df2034c069148121ee034887a8c0b01a4302422180d2088248cc069164923fe0348d1a849301a412448ab80d23482238c06908e10b3e03482ce853b01a414e48a780d229fa070c06901c1228e0348c6e913f01a4632489b80d22f62343c0690d0d09ee034827a801701a4005401380d2004a44bc0691471224e0348918911f01a4536488980d229a243fc069163121b6034888890b301a443f401580d20052420c06911fd1c560348714868b01a41a2482780d22932405c06914411fb603489bc8f9b01a450e47a180d22722134c06904d11dce034893a8e5701a449346f180d22842374c06913651b3603489d280db01a4036461191b60c04431460d87061c1a2d8ca451069053e0a7814b0891143e3fe830b11c512ae02282231646008c09343f19436219c18587e487df02fc1c6c38d08690fb660f87db07d70c043e243e195de238a1dfc497014207f43de43bd885a009421743b589ea2da45ad434d95d2142a18ac4610c510b1627d866519d50b0e1c4836e85471534201839e85432e2c3fd859911bd096601a89d6831b1fbc5bf88b0822f22dc3ed849509062ed2050c4970902124c4e7406b85260b32034c0691146229c162862d0c6622ac41386a1165101a6035888f00d209644e185571136352c41384511a6501ae03488a3114e028403586a111560a8453c40a184b201a41f683ef031a224c4a08c710c7a227c6a488aa80d7228c45383eb07de348a034c0a11016045c42c82a3108201a417687ec80d3028440580690c42240a034c1170142202c151884110b21d7c4ab86c304b20fb4035806907de0fc41a6862504fe186c1458827068e0c5415c869d038622ac29d82c2869b0284481880a85872dcc44f42a390b23534146830318721f32150c2590a86151444f86f11135028645188a70142045c42c82590ec226ec1da82fd0fda0bfc3e6849705d62104608867916fe15c444d85451146229c24b8c5513860ddc2a882c283c302d407840a1822e216445183b503c221046088d431126028418982a111560c64129882685430fbc1f886e884a719141498aaa8143045c42c82fd0fda228c1da81e11082304445382ff0f9a)))) (q (q (q (ReplayFast.packedGroup 6 0x36e2606c497016a258433d86210c3e196c32c8a0518722c7a1dfc29f114e00dc17f82fd05d60efc51f84531b490efe3de8b490cba30342408493077e02842c982db0d7209bc1128229034206bc578874d1bcb018402f834b112d36966bc87f1108a125c6d248a7914e115442d88b7060e1f3c1808de3860a20346d687ee9bc302cc63d813f00d9377e5ab899f0edd37764cf87749b5b06b415f48a788aa376422a885b101a0bfc22a880d0f9e2eb422a880d0eb2216c6d68ddb0cd222ac3c388a7035e01040148a0b0706201c6a3c0fd090a351a6edc2fd0fdd2b462a08ad09bb326d44cf87871ad634ba6ebc9b5133e2d5c3ae4dd58cd222ac6d0875a9ba70fa41f385fe8ea316e43a84dcb836e372a6e8c1af03421dba5ddc0a71775373e12f8cfa9b9b0a344da82ab19ca029c3b74dcb834a1dba517c0a9145d370e27f8dc29b931f141848b490fca197414c8c0d03f212046dd44719b5a11c43ae488788e2189c30f841708320dcc17183ef03fa002a1b5c8870c9a0daa6e3c65d0c4e105c20c8dbb077e07f433c85a7139d36ee1718dbb05d137160798b690fe9370e14c8954961f27c41cb8b0e9b831fec17887e29b7f01841a54dbd871214826c8c5b91b2131362ff86850ca631326ddc14702092de605b8b789b73162c58f4da18cba029414d80fb18120ba40fe81f71b42047c0908045090a004a6dbc29b01f6337c00941bd8cba2dfc2428499008206f4505800a9b6b02cc6814db38166349a61bc393186d36c64768027074936be4ab86c3072e29ec587c0c70c820adc15d81c30c1629c434184a70b662c3a6a3c0b11a8d331e30d8cc69b5b02943004b4189022d02675c28d0cba33ac1554dab805600b415b4da9816e1e543a64da7871610ca6d2c65d181931be0588c6e8c030a6c06a86009b470a6c3004da182820d2a676c0fd19d91b4e03786d29b3f168c16d4d9d86320c5c40e4601883a1802504c1af0e8d09661c481bd14110386145825915c500de01b828b04b20384571c0bb01da0ab46728031034632d41b7843081c32b8c0704d9584b20e944768973141e0e24019836e81c300dc12c80e10eb1364648a89570a4e181c5b840e181b6362c07089df1b21096605380d301d900de01b881110be096418088cc84b300dc408885f04b2356617f87d29863191406d8d8b13be02a46184259806e204442f87af04b21d6405a8c7b011a04fc036861919960b2e1758846806f00dc16542598c8a096201bc0371ab2363622988c30602203a6acc64501b6362c070825913be356422a880d05fe1f3a6acc99501720dc201bc03705970b2c641c45310b928be05c875c8597191406d89df0596144e22a885a806f28bc289803695b3075c321854b15b227ea289c6431b36320c2894a2f806e190c6cd8c8303ae190c3ac80b5092e023451786270f3a32e4164824d18f601b2641c1d70c86036c0708abb1a66277c638837084b3362c0528258806f114c64180370c8a35e2641c0370c320234571c6450eb1023605a8ae2806f023401b8512929f15646ca451388a635e201bc08d01b603bc28981c3006e277c16580e1072623ec27685410c92253c294451380d6320c163408d9b36366412c8759016a356463d813f00da332c599407988a6203a01bcd9b006e02341cc8d970aae283c1d383a50712275c5fc80d301de01e43d0408d81b6362c4ef808d13560b2e06d89951861023606d80ef1b360b2c6418715011a32244ca8d8c8597036c07782cb058e189c58c81d308921af4644408d8aae036c07782930cba094c3d0871500f232240f783a9018a144c0468628806f366c6cc80371b2e096606d8d8b01c2277c0588370806f36642ab8a0f13ae09640588399027e00da6cdc0310066018c03289d300d60d226ccc0d3014a03b212ccd8b01c202c405282589b2f114c45e4d5f89f6357a6cac407074d038606d80e09277120449d4d93814e364605b83709ab302d424b8d89159635626c7c453117d357607b8d5c9aa30bbc6a84d8d8cba0a4c32280db082a01ac6598b89032225526c5c0db01d9362624b8acb0cf12fee18186770cf22fec3ef4d87870e00a26c2c0a10f9d360e5bf884896eb19143138293089220042538b749633189c58c8a9e9b0330443784d7f8342079412f826d00d935f605880a50ea9320e0a08c83069135ee17782eb0f7d35e640782ff0fa135de5518b331aeb00146b2825f035e35ce0e981e4994f068c0d9877c806f0e2401b8ca704f632226b7c0b11add35c617e87f29adf02943be4d6d834606cc3ae4d6b834606cc3c34d69834606cc3ab4d67972a26d405380b70ead35960588d64938314f44e047c986e61f226b2c0e71a4305746904d63832e07aa594c9d316520b1a5bac65516e9305e0e18c169ac312145554d5f83fa15ba6aec15d023d35362428d4c9ab711544564d5997f619da3b1c00d01f61d8c0364d578b362c7a6a8cb491001353e18187be9a870bfc3de4ced890a0482675c0a7016e2e22583c1d70c860c0c17787df10022c1c149806b196621ec0698cbb0eb533a60eb864305fe0bf45a487bd052601ac5838cb310f6034c65d874c99ab02c43ad4c7783ae190c149806b196632e4069827b15b2205c2a288128e3b1c7437b4c0d981a19da632c0410f0d303633c8bfb8b3a1ae25ebc0b5114d2d8650d8819060a) (ReplayFast.packedGroup 6 0x29dc63687bf102a389424885b90a861d9c7338cf90db238ec4a188129ceb0a5414b8d3512f938c600287489b8b37146fc87f49c271f545bf87bc92872d9c33c48ef86320c5c709881d1b9a0bfc3ff48e78f26382c32484510a7a239c47789431055384e17f8e1297b719242288543108a2f6c4254e258c9211442a188be9c270c5c33e834f1c2620046c98e2388a22112709c31304a627cc53bc29318da38cc4c78ce5136a38444cf8749032e1d542be892e9437034c077474b852619744e582e50ee638d45a88089020a01b453b84630e9503d607a8e0b069e388c40c8a1b07da38946004943952a0e5c1d381d51286384a711c0f511be388c7058e31106a39e446d8e751cf739143ed4e7586060bbc73a884e9cf316e42a186490ebe1b0c4ab8c410d0617fc30584a7057610fc61b88c29c6303d47184e778bfe31043058653057610fc25a4e758ff606b468f82b11ce302dc05387749c6319f41a78e309c470c4c18b8319109e388c41a40f581ea39c418088169ce303d47058e45060e1f6207ac30101e9370622884b498af2d1c2768c5681eb39c4183830501ea2f961a782f11b8103d61828e0b060e2f9429e85451ce61e3c3df87df102605b4110825919aa275c07a8e4a9ce736d460387bc97cb382c183864d0c921d7c3b08957122e2d1c34183050b662f943df87df102a05b41108cd51c9611a423f848f0cd62c7c2b886651abd2f961468be49ce30c4c18b8319060e382c1828e411cdf0d3c7338dc1948e1f0c6d68dc09ccf0a4c70887bf0fbe05b467c8889169e33547334e419c821ffa736c45108420a4c54382531cd70b240eb88be9ca308847284e6988a22302733ce4b091e2c7a23ac4750b0a19aa732c645152d398e2ce82da9cc302c43a44c378d86310461b82ba8de71b9c37981ca9c4b088450f8e249cbf16840794e578cba395472b4e5b95ae2a9472e86771cb619d272ec6590cb6273a552c48d1549394e1898d9d0cba0a3464e82e30cee19d468a845d0ace2d8a6a7ce551a9e394a72dc5931cb311f44e74e578cea19dc68a858f08fa273c18180f29ca71f7c169865d05b62c2468a85931ca539562488df69ca711f458f45078a0e109a728c121024e03ec02080169c9f060c0e54e4d86ce0db42854e4b8442049c090804101f61d6a724c0fb01ea04826dbc667181130466088cf7176903d623f848f01bb36dc3328012812b037407a80949c8f262c07680db073139160b68cfe9c8715441cb88ed1b6234ba720c305060e1f846d687c097ab2f542134c978732262a614c5590806262c3558bff073238fc0d98c9707220eec6144e3f8ab207ac0f7823d04f61dcc71ec0d901dd38ee12b8c2683b72bf40ed812099ab029466a4e39809e056a541c34f0cfa364c5414e3787e60e8271ac77301e138ce0da898e9c6338846c9c64501b6362c71889df1b2538c632280db1b162a7c6cd89df016e029c1b94e2f816e1d32716c3991182262e2ac898a9c571f546d687f49c5306ac0df80169c4f0da41b685249c4b05b40784e2384a6388622888c29c3f15645ff4e1d936a386e0d9874c9c3302cc1564e17804a2ffa70ac2531671384e202806c9c230a2c707c2a91c1b267c5f0c1ad034606cc3994a5b8356296a48dc7db17c20ac44da891b0fb52f96182830717f62f944d74e0b8cfa0d3c01b4be58552008c60389b517c924861108d27124202f40558374964716642fe491b817a1dd22fccb2307b617e4123891a9bf312646fc4e098366068c00b4e07872e20aa702c9b505620aac0d981ad1c070a443994b098cee19745844e018516240a6ffc59b0cf537f633380fd14320b926fdc5a70f4537e62d086789bef197433b4df58826098a6f9c65d04421ebc5558db71416010447b4df18b2607f41124d01890a34026f7c4f70a3537b624c8deb8b4e19e26d3c61f0cce19946d34de988aa22e26f3c0b7037e0ac2652c9b5133e329469787469bcb02e44c043bf870600a201bc3bf006e217c4668301102223341838de501661f4a6f2cd1314a131062dc891512ae31026e4c1a103a207a201bc3bf10be00dc408847188e2211c6e482ef0fa537260598dbf933e329c1584037877e217c16583bf10be35641df885f006e35c46d082211ade1df40d78041141600a41c18aab01fa12140924db98522029c1564b0d933e1df24fbc4f713ed229e27b858f161911c614689b5133e33943be43bf914e11c41df86019422320a238c3bf114e200c300845310ba105461583f107da11c46004601877e18046414c2f882e30ba300c8a7147e0efc30080a9017237243ae4601877e229c51f8415006e10bc24084930c0136962c981fd1416089413680468c031e8c32c87c506122d243f287a50b2619d435c826f044a08a40d081af008e37943ae43bf914e0efc3008d8d81762fec158895b181b26d40d9877497f7340c4d74601877e363445383bf181a206418387bf016a2fb45b0860104422fec3ad4c0d914e0efc18083ed07e2300405a82210c021dd45fdc1af0082361a508c0bb082a10c45dd8ae30c360a3c5088c2b06dd0efe01b88a7077e2fec05d82b1055606b4313828d011a2b5a5fdc78f181a1efc6a883030cba1f7c5fd848109262c7c2c981fd05b61ae41378229044a06840d788f7008e22046df8896981b023424b8c0d0c3e105c35c867918d6)) (q (ReplayFast.packedGroup 6 0x70c40a85391af10a1e32e8a771c2a1f7a0a9c5e101ea1c742288a790ec226ec397875f0d86095441e8a770ffe20146bc810f14e217fc15c85b30b72070c29c8814821f374c258813705760adc30582870d062d1c2db86f2821b0c0c0178e0b099e178447780f506a6043408781530e3a29e422883b10ec21d9c2de872f0db20d9a1d8ca7908a21d843b3872f0db20d9c2dc83b114ee1f7c40a854b10250ec653c87670db21d844dd872f0ebe1b0c2288dd3107a0a9c53b8dab100a1b5436d8c4d0e6a1cb41d843679ba617fc34185e70bd2182432886530796109c25a836707650ec64dd872f107a12d41d884110ca6109c1fc837b0bd62fdc28286129157282c00e8c40907b0de42bd8bd48e971e044a986490e3b29dc377c6ef0fbd17762f080f504ae095412d8e0b054e29dc3ef86ef100a374c2678a790ebe1d8436189bb1b561b6c39a81db102a152c40985dd0d0a17fc62686070bc635122eec4a7099e29e43af8dd30d8636ac36d873503b620542ee84af1b2a203a2eecdd30db61cd46e042a79b9a1ffa0edc6c30b7239dc5a3402f8bc223bc15381db005e1c3c388895712a617741758bda8bbb14bc5ed84511a7a19545b98685094e1c72017c1db0566178407a8e0b11de0d3c2ee829f1692288c175849117b61d7c4ab887b107a096c12a802f0e95152e2a58d66805f2d1c017864b1b0521ee29e85430a8a212c6b38848907b1784477835303b617741758bdb0ece1b643af8957122a382c1a78b49053e0a9c267812f0e97212c71181d70c86036c55d89df1aed17760ed82a71c16133c2f088ef01ea267440087bf1666195424886ef0c921d7c3b0895713760c7c34286831a2e16cc2db864303ae177412d85e30e96036c5ba82cc8e97254440988050f1a203c3ce8ad509d635122eec5dd06a51bbe29e85430a8a39b22eec6550f1a1784324875f0ece255c36c831f0d06345c09685b30da617ac2b8867903ae190c30e8621152e1e720edc2a70bc203d4705867d03b61c444a98a790a861d2c17e8a8683b7382c2f080f511de0a9c32e867d069e22ac17e874b0dde096c12a85dd107a22244e5887b02da12445338b070c86075c0ed8d9b014a02c41ba837111ee2c9243dc34f19d21f5a41ec29310791776324875f12ae0acc2f0867d0b7213bc2ff8393005e129c5aa85dd19291bbe33e8e0b0bc203d415388ef11560bf43a5834f0dde0d4a3a5c5e10a8615142ee87f50f7a1fdc6cc8ad88ddf054414f865d0526133c2f0867d084219243af8767122a255c36c812f0e96124453386ef0442272c583864303ae076c6cd82cd10f632ec05280db06ea23dc2ed879c960f1ed40368d7d15f91bbe14987f70c86075c59a82cc825f374c2dc8b470bd2179c71385ff0ca2194c1e5806f025e1bba41ec7f70c86075c16680db19291d2e32e82930f7a1d2c41e87d71a3e272c19d806d0c86075c65d82cd01a61d32455ce0b0bc203d447782a7160e095c1a98daf115614f42a1881503ae27ec63b81ec9157178407a8e0b11de0a9c6d78151160e0a4c324875f0ece255c36c88ab102a190c0eb82cd01b627ca455c7bf0922095c4554daf9a7a36a64c7899f1c392c1e32e8a770fbe1efc3c782210dd212445e18afc933b34f46d48ad68e3b203c40a80db14f50a9e2f08b07054b04241778ad71aa20a2c4ce402f94f21d844dd876b0da21d7c4ab89150b7213b45a384ef0df217fc3288653054e0a94286857b005d0a9e30582a7033210ec0e485b58e3a0e52207c40f0b690f7e1dc83de9a83190c6a04be5860a2f9247cc64311f121ee149887a991b18fc64647078aa21c1a6d2c6ad0d0d35461a78d50949b195c5264603879e0f4433d45b58c0616d261bc635186d0f7e02f83de9b2b18dc6d74bd181c2365226ac53f09a900be0178bd097cb0c1c5f246d387c61b4a6c8cd9f1cad32ce31a8d9098830eec6d244ef8c6a31021b6c36d09dd174632185d098e3001463848f98a9623e243dccb310f51c9e1108726997f06dc65f4d65800a35926bfc00f1afd0d1631f83448c1b1544306492f8c5e24ba04ac29701292c860bb8b20927b13d449e4a678526299a6a8c1091aa1384e32e82e4946318fc51841d9852a0762687c4851a1d33560ba80e6999300c46644875859e21d2438c2cf10e12f0e0598cd481bf191406f4a47869e291a5a0c48916810b4631f82d0946718fc51942a18a060a825d9c28b178522ae2dc85e9176617fa2eec65d0cd2177424888ab16fe384c3748afd014a3982709c00d1c61177632e89cb0526384c3ea848d08fa168c4e781fd09ee0ba46dd856f0126177432186289b5334f45ca899f1b512c1e71282ff060629dc2a18b07102939b640988151acf13d43464a878526382c21084511cda2a1c19c8cb30ee603bc06d8d67101d389647782ff060629dc5838649102a1d7c2dc8c4112ae17fc1c984a716aa27ca70ac81316fe06c4246847d1be22c7a53bce0d131d23be07a8e0b06260c5c18c88ef14ee20743e0865d092205b46e687ff1c2a0bf43f04e159812107c63acd350edd29de47780f514ee0c5c3e18d3d1002382c0b68491144639d463a4a7791de03d4189831714ee0a4c32e8e0b05fa274c3a58a671c2a223c7124e15862638523a5c9d30e961ef2712c16d0cba1ba401d840500f932562288c9494ef0a4c32e8e0b04a6) (ReplayFast.packedGroup 6 0x114401748ff98da236a017c317062623bc45f8643005d23be42288e7851631ca43dc571199d20ee1de842d06fe29fa3b9c7f7044203743aa474b8b7238ea39ac53f18ad1cb66508a2d136a1e1a38ec56705d1076e30f86590cb6076a38dc58f100d1c4632c8b408e1f0a3449b46f38cce18a2377c2211752349a2f1c5e3085d1bae05f81268daf02b405f877c8da7256c06187748c130ef464745e3885a0ef4056836e8bbb0a3456345bd818602bc00b450585620aa41478ba88a03156450044b58ab227f2258c4f719f90f2e1c2855713ca37945fa43b38cba19e21d8c65d16fd0d9e2ac827b12d50d460b28b50864302e451c431b86760ce413d8773160203ba15bc02706dd0a9e4c589fb1c7e0e62143c29304b7094c6368c9684ab167469441db871610b20cfc0b9002d060605c80f082b723fc33c4155892a120c06e413b82622f7a09bc34f0cfa04c43218d9b114504c605980a7016e1d342a781d7034607aa096ce470ab2385c5e8410f8a4618b470580010cfa0d3c2288d931c59033641d8655172d027609380410edd01563218cac80a715b40c98500809f197414682e3193a013c15482ab136a274c011808911ed013e7008243058d01260058015171100063168000805f0a4c6398e6a8003178447780530092000438787110d86255c4a9852f08a2192404e8d4b0a8600bc0988ad303860bac4258c67109100be08782ed025d000602480530bc203d4086812d025e000437782eb10f61f8a000c5e101ea23bc70584cf00a60124086812d025e00bc2488a790ebe1d9c4ab86d91ba62ccc0aa813b16fe0004027805504aa0c7c18d85bd02b620ec42486830bce1bac5b7819e8003382c2f088ef009200bc2678a790ebe055414086c310ea060456981c312ae374c6d582eb1096076c12d8001026e03342ff88450b6614e20edce0b0bc223bc024802f01ea133c0298a790ebe0554361813b12ae36ac0868491054e0d4a0c0c9570b722d7c27785ff087e129c61b884482771d7c3618ad3038621d406389570c962d1c3428683094e16cc175813b109505562f088ef009203d470584cf00a60434096802f025e29e43af89571ba61b0c6d58491100219546608929063e1a143418d170386031c19084a70b66000412d8353030215c433c813b8c3a187c30a84490f3904be61c80b305222f84158402f805e014c024881d05d62f8c3ff412d841a0bb459980b3133e04ae60d82b0821b0d3c03ac7c305da1ef40a981ad133e26d471782b08093014c01785e111de03d4705867d069e19740aa80750e1e1c44361895712a614bc22886491a9605b4248810d0a7a150c0988875018e0bf40248da104422dfc143874880eb19f470585e101ea00bc32e834f025e05b4248812b0a7a150c2a280750276012632e87f70fea37146fc8ced1a0227a405880490e6501d6248816d0cba083417e8db5102a204c4a18df919da34045e180b1009306940e8804900ea07a2095c5e101ea04bc705849102aa19f4477802f00a61974267834f14f21d7c36189571b56374c0ed812b04b60954096887515a6031c0e182b71b4208841438001026e03342ff87570b6616e429c8754856f070c53c875f0d8621d44ab82b7026e03342ff87f10b6616e429c87f6856f29e43af86c310ea255c6e98dab000104b60b68db5025904ae2f088ef1c16133c0298155025e29e43af89570ece1b64361835302560adc02785bd02b6179c2f486ed07961c6c1fc42b78bc223bc70584cf00a603d453c875f12ae05543618dab09221974153cae903010a1e0588a3a83b729e43af86c31b561d9c36c895704ae0d4c57481810b7a179a097c5e101ea014c0ed87bd025e150c2a287d70a961f52097c1551c16178447780530a5e1d7c36181db14ee1efc5698875099e04bc12d8255038614bc3af89570f0a1f2c0008137019a17fc3e885b30b7214e43eb400192ae0002097c1551c16178407a88ef00a614bc3af86c303b61ef43b386d912ae24543e387cb099e0d4c095812f0fae152c3ea8b6f050e133c29787670db21d7c48a8957025e1f5c361812b0f0a19740c086d30ae217a42d98679091a11f46af89ce83b70bf46d487be80b726d43a6400180b61b6c36b86f70e6a1b8c0ed81cb000211440674287809e16f40ad86830bce1bac0cfc653176d060653c875f0ece1b0c36c812b0da617aa0aac67d1c16178407a802f00a60d3c3e0816d09220a9c17e87e11b42088463a415396921efa09dcda104422dfc69a8748825b1efc3ef84911baa02c4725412b825604b430582ba80a7014c099410f908a21244258973161e1c1c019810e82670bbc1818c3f1aa1014e2f088ef00a61c3c38886c312ae254c22886490a86151404e810d05fe04c63c78813101e205454a8b0f0e0e043e0e88d22821b15142f0828d0842043455e8e431179043655e88e8813b00bc2f088e68133255c3618133026229c415d405385fe178407a83030e9600bc2f088ef00a60d4c0aa810c80a70c0c2f080f51c16094412a85dd0e3a014c53c875f0ec21b0c4dd82870276026404e8a770ffe20140878a710d0a17fc15c86070bc614340c0819e821f04dc08782bb0af60de4307850a8277382c2f080f506060944143871d14f21d7c36185dd06a20954084815308ee042c53b87ff100a043c53885ff02760ae42d985b9019a))) (q (q (ReplayFast.packedGroup 6 0x200c10e87e5061202d43e2421d94fe200c01181a10eba022404580ad07da2d2432e82e9043a19e424084930f492a5e044808b04a92a1e1dc83c50b592a0e3328dba94ff02bc6b644d58afa1352538c1cf1afd29ae2aa8b2293ff27fc5ae4a3b99c603b251cc03101d924760ea891c94471d542a08748942b197c6194a0b82ee34b401b4a0185b619dc2408ba493ff256c5f049fd808200a452581fd044527de2c88dee8d8306c44fb41e7834a079a262c3d90b5d06762418ba6817b067436040ab817a02ac3a340f9898a03e24fdce010fc5272e175884c934f38043de499d92de350c3ef496f8606259e17e87be92870c1c17887c29237092428f48ff867e0b8c123869c91df2e9459b858b0ff1239e34f89a6914706bc01447ab88be133238ec06d104e321a376caab0b16232a363cb931662162c46945d982820d1a164c33d059117465f082a88b831a7c59e455b8d2a1a84264454f801614060d78a0a896737b423a44af8ad6091c2ec4475878e004c02443518fb6123c46643398cae198c42742a791220a9a18dc46312dd06b60d682ae862f11443ab42a790ee1eac4b342438ad6090a152cb7d0c9a2292087c6ab0cba19d433b8d151caa043a143c1cd0329096e332871c84ab199466f4235824a0484022803b1b0104de1838136838338cc0da8be5123504ee110875482631d7c4ab8b7c825b1144448402f91ce0d3c017812d0f9e05b409d84911bb2203417e8bad02621fba09dc02f025a1f3c1a788b717fa378a098c22117ae049c7248c64825b00bc17f8303026629dc40640558ab227fa017c8e7000200bc46980550faa04b44db88d4825b0c141808e2b10250156000802f11a6239c18187f5060e23543558b3d14d62a9423e865914e500be02a800111ce19f4017812d02760704355823504aa0bac0988491161104c6473802f025a19f4000805502760704355823504aa0bac3de87c30b3a09bc5528131035e0e4470f42558d561efc12a87de846b04bc53b8e5a838304ec1a787d90ff205b4248812f102e0bac4268da1044223ba09dc20d05fa0bb409d86ab0256353c599412b933e26d40e08db5016604aa0e0c7c31c36263a09dc7d9102e36d4426412d805e000447382ff060604cc0968a770fbe100c280412d94ee205a04ec815072e203a017c12d005e18b447380f5027602740e0875f0d8608d43fd87db04b6206452388750442031c50f8a3a846b1f6c1068e4516c1027631680f5013a1504180830517ca096c3df87df1286205423f848f058a2c7a04ec301060a193431680f5099e19243af876112ae26ec48b8aff0d0611d425382350ab22f945ff83770ab6096c40287bf0fbe250c40a809d08fe123c6ca82c515dd096e2ac8e4513fe1ef211ac62d0c921d844dd875f122a13b42ac898b17fe0e4c1bb852913b2070c6b141c18c92150446d8451050e230a09dc30706061fec177884f180e04de17f8818825b015400088e7106604b43e089b7106a0d3c2d88e40825b0004419867d060e20d417f87ff133a1e4c2918c28813b1d7c4ab8dd30ed6244c00084af09661b1c11a85c10dda38e41a9405580aa239c04e812d05fe0bf420189b70a021ef2098caa51be219ec6948e58825b04dc09689b70f7d04b633e834f1b2604c41cc812c826304c45ca4137826e1e3c2018559054e28041a88bff06ce009c0e04137860629dc152410f8b16396204ec09d021e239c00087d9142a036c734410f80020bfc40b409d8cfa0d3c6c980011cd1015604e81370c5a03d44738a47021e39ec1458305150604ec5f080d300a904de04e862d01ea239c09b829f06021ee43ed8b610442287c4518e46826f0274473813710321e3c3df8b61060a08847338bc3067238d209bc09d021e18b409b80f4813b239c1a7809d1802096c40c82fb1001096e33e834f0516043c18388db00aa17440698ce50ee9027617f809d060e206204ec2930c5a03d408783070f72236c2a7831b18d900be47384cf06260c5c18c802f013a210c414865d009e203412d89bd0f9e376c53389cb083e26145eb8afc84b70274189802f063220a418b8843009e0bfc406409d805e0c644738001013a367441986ab04b61ffc17f8e550f810a1e1cb898a84b70c64729409d800200bc18b831311ce027412d8849109a20043cb89b70f85096e14988e706260c5c017809d000227ec143825b11fd26de35589b691ff197400083130fb2124417e88fe93f70bfc1498313062e0274000825b102d23fe3ec87f902da302420f88ef9ca202c400b4287902e1efc35584911a5233e46838d56813b013c22888ee809f274c69e8d03193a267c4da80b710aa013c06b8104805f0d3c017809d17fa203204ec319005e20a418b8843116e239c189829f060a0c1c733402f91ce027418c802f106a0a1c18087fe850f367418c8313051a0c14183845b0fc21f042478b4d16c500be143802f148d0a1e31680f5050e239a09bc1371505239e3168e0a813b0c64189834f013a291c4a18b61060216c41f68b4f052605b41108c11143e2ab2143c313050d02764738305060e23fc18c809c933b20c42288e071315250e5b0820d148e206418387df0f7e05b41108bc31c9502766ce809d0fc123fe14f8317062639ba473c319062622dc41a828b021e23fa04ec7c102da02cc5818221013900be189810f11ce) (ReplayFast.packedGroup 6 0x1745888155006200cc03541558f2600c4019806300ba019458882d1001e0014006864502aa0c9c3ae87d70f72003c002800d0fee0c1c3a647f7860236d43c747d78f76003c00680050eba18ac3eb874d006e2b2430847d78f76003c00680050eba1eb43eb84530ef91f5e3088a3901760bfc3c74611801e00140068787000200bc3db86ab1b2105564e98792827705544648c6d102a184446d8c39027622ca308c1551192184443186af11b104ee3088c6d102a046c185830d05ee1fdc3eb813b10952366308886302aa23240bc8c6d102a1ed41b2835f123209ac19587f705e6212a418cbe306be09dc366413b82aa2324308886302f204ec46c81268c2331b440a8831069e184247dc6630d2a1a5c47d873d05c60b8414d831a91f7004414c831b05c90e3605c838c906331b440a883111f62ef43fb8155119205b4248813b024e04840228041187d23ee63682fd102920c6636881505d6212a3b9c41711d51d5648c83608e53036c54c89d11a591a6e2c78a8c893710ac07841558e5231b440a87b50ee6236c308830d05ee0c2c41887d710961fdc0b5822111b2047c6ae845d01f6224c3aa815507b229a40fe869a82ab1ed444988d90e52133c0aa8229093607dc1e7807d00d91dce3948773092623ea3b9c7730e5231b440a8a2902120c2417a87f710962b1c534848111f52b1e39484cf193e07f42c9826b1be208a400f81a115e21d540ba80a90536039c047825494531ca43eb849711f51dce63688150e52133c1678863006e0bf417f82eb0fee1f5c42584850932323c3b9850114d1289e193829305c5236611087b518651ca647d8729085e10546c748d186262952394c72911f522fe0888aba84e30d941af82710d9920c6636881505ee0c2c186884b0fee1f5c09dc0a5016204ea394cc6d102a1ca442580b505ea1f5a394c7290fee31b440a80b506121f5a394c0b901521d546368a270fae1ca446c8815059e28a446d865d0762107c45f88d106260c9c37288310ebe1b0c43881c3148528a6636830d1029289e05f80ad0275055611087b502aa1254241875514d2010456348dd81ee384a394c7b511ba218c3948279144e2f8c4254a2791ba218c394827918da205417a8c610fad191e31e880b0c8d1ca646e88630d5a236c63688150bc21ed417b830d0616212c3eb87f70442289c3aa8729035e01042cf858d1b9e1154534889f1166120c3754a2798da205418587f7061a1f5c17b884b1852218c3da80fb18122aec194832b1aaa1d8c05688b28e4309e435387210c7e289c6968a291919325e1938d3e83cf073c0f34c338076010402286cd0eaa30cc6044c95913e2aec0fb81130451239e0b580f091bb133c1a78c6d102a0b3c30882eb05fa212c3fb865d1c16239c46e4c8f8fee1ed4020803b008a1dcc4138dfc990f03544ba4c778d3e27e263ac55314c1193e05d8ba888d7193c235866a92d319544b44c6f851a268a636c99f136a2d5c3aa4c6784ca0d72632c2150476081a62bc36506be0cc448c491b81c200ba214c4170852246a61fc0fd0ee530e646d830b061a0bdc30887f70fae212c0b9848b04421bac3aa80ad1c911bae02086ea986f2aec0914c298cd21ed4185830d05ee18443fb87d7109608846198045186e06bc6148755116602b407d8495024930de022826b1542373c11183d9113e0b7c0914c338cce19945344c29861a1f5c18587f705ee212c333866514d20114334861106021ed40b5811b0436048c16f886c98370e1448548bf90c6114c45f8a3f177b0bfc3eb459796d20e3c4a6800a8b1316242cb800a849309245de491b8c46106448d837298230a3c0d1893697fb12541bf8c5497ef30041f8822118de08840938121008203ec3ae4bf58aa207aa380c2cf0836111438084c3006d2fbe2ab8dbc9587118c5614be580420f5c1c84283859e0a0c32a82628897107406a844a97c70d941ae81750d992f6e0ba8364826b03f4092823500822862067c2bd057204d40674a6d870e0dfc5364bd58cbe2fba5e8c79b0f1e0c043dc4b958796155c4bf88fd034a0dc257bcb95168a2bda5cac81905f61efa59aca7d172a2cd25e5c1c310e12ede3fa86cf0fed2eb61678631101d2cd653e8489166a19e25d4c42f172f10643138ae2966b12245be8435085e1eec53e837f0c4e2cd42c98b9710d22b845d44907920e19225d4c7fd05fa206a5cbc17901e12df62448a7d16fa1abc33b4b93830a1e725bec0bb14fa2df45ca881b091221a4175885105fa1ff41d985a717252e5624486a10ced2e4e2c98b5c96472c8c3f24907920e142a5bec489099e105c4758b7d12f62e4435088d70a8a2e4c05d881a97271eec2168377059e19243b587610da226ec175827510a2066c3fe83b30ae2142c27688dd05fe347c2f187dc96fb12245baca7d0ced2d761e380150016004c1b7837308592cde2448676966b30bc21784758c3211d2592c65517952c8e2c98dfa8d0f154c3434b0f862621c2583c41707792c0e04482e48e5308344cd8d048e2f1c5c3944407880e17ea580c6650c512ba61bb8a9295ab13d44a488eb11fa069469849838912100c355898309be1eae0a187aa859318fc1644ad38d9a1102563c1fd10da08a255dc89f03ee3262556c63b19a12a961678657006d29fe10282e288771cec4ab8915188e10ec5b8421d94fe)) (q (ReplayFast.packedGroup 6 0xdca420c00510dd209e002886c876f00141db480b800a216210dc00504351f3600288408e2b001438a4755800a209a395c00510151bc600287cc84d3001413446bd800a1af2374c0050de11b3600286e888b7001436643df800a2602036c00500d90f76465856707be0f74002801710aa004c1ec83d5146d0f7e2b381f9098a16bc1ea8453187623021eec0b905ba159c19683dd082e2e9c1ec83d508690f765028ba70b52116c4ac42e78d460cb433189a30c36189c14c829b002e0b9c34e8561151602e450285a885cf268c14d8299002e189c19682e102920c6c08c8005017e0e3c01385ab112627f2123c005123100ce0078865065a198c5a1803313460b8430d862705320a6c34b80170636118c05f8111940a2e9a019c865065a198c01986990d2e12bc29d4033800a2194196800f00662d0c2318149174e0f641ea8a37086a0c6c0888754806700141968663110a0b9434a8299048e1cf410c8d2d06c1003e432832d0cc600cc40b828d08820b9c00783d908b62e9a173c28d18de0f74173821903ee0f7a1eec8f911690b9e55e85aa8067001445a8865065a198c01987d91a761cac46f811b07ba107c00b8041186e03dc44982e711f3115446542e782e60b9a1eec005065a115446586a902e62d0c1b085af07ba0f4409184e502922462395c32d0d462d0c6fb83d9090a2e9a019c86502120c3446f8e690d460cb431e803311f6130c5d243df800a1cac173414f800a189c30d836506be053c48c42df800a12f45248b211015045600283cf07b2010407b8115112612ac116890103ee0b7c16e83df00d909f640f87c104fa20ca474c6210551236e002842111ee1d3408b8bd70f91043e002834f076e0f0447b867d0c5a00dc46d88e90eb60d3c316867d006e1e1c000801705fe043c55148e9800a0d3c316867d006e0dd41db836f078223dc46d8787005e000428180170d8e1aac28f867b1b2206ec2488ad691b7133c5a08b5c8a47148c5a940538a46014a257c523095d04ee56a813a91b3247409d48c9972604ea459caad0275222e5fa813a90c7285409d484b8a462eda40ac52316c91fde65e813a8a97152c09d47d7927a04ea3ddcdc902751ee656c813a8f6f317409d45cd8b9a04ea161c2c302751ed64a8813a8f6728d409d47af9a6604ea3d6ca4102751c1e383813a8f3b350409d479b91f204ea3c9c79d02751836306813a83b3076409d478f94f604ea1dac3b502750b16162813a8ef7297409d47778a46345a3b6cd1f027514e629c813a884b109409d464396b604ea320ca0d027518ee5d5813a8a8f151c09d461198b604ea2efcbdd0275175e5b6813a8bab2f0409d45cf958204ea2e4c7770275170e4a4813a8b772a5409d455d93e204ea0eac1d5027514b6296813a83a3074409d4397872e04ea2a8c5d5027515362e7813a8a93170c09d44fd89fa04ea0ebc1d7027514ee31d813a8a6f190409d45358aa204ea299c643027514c62a4813a89f7153409d44f58a461dea0eec52303b911ae29d813a887b14d409d43c78a6604ea1ccc53702750d36298813a8693148c2eb42d18a4623a2151c5c90275055627d813a80d713d409d40658a460e62031c5230bbd0176146888a806b045417040338cba18f435189a8806311ac2dd400f8d4619da006c53d06ee142c2a884ed027500160318035001e0014018800d00661ee402e842100ca1df422987ad12be111c31e84cb08ae28f45eb80bb0e9a0c343c7406580ba05540198b2d17a1017601987b900d618cc01a800f000a00c4006878708a2115416887ad0f5e1924223875f094e12f44ab87bb15fe0c64596879a806701ac319806500c6017401a800f000a00c4006855d0ebe255c019878708a211543d687af088e129c25e87bb12d22c4430889770f3500ce2ae879305461ecc1a480328547122401a838511d60e8420b83fb16d20f1a019c55d0f262cd424487670db21d844dd875f12ae1b0c0358633001e0014006834d0f5a1f5c3da8033076625f44b4843d125100ce244800f000a00342b882a306ee0dfc285851109d600cc217808d01761d343c7819b05fe1ccc4f3879a806700d40198619082e272429d42a3806a00cc572842d05460e8431187b707e61db429d47d78ec226ec1a687ad166a19f424487670db201ac032806300ba00d427687d716220ecc2b8850b06ee10b41d0898307e6297c3db47d78ebe255c3b082850caa25a421c8612869b122401a8031082a257c61d89f10c2a0ddc1a6813a8f271d844dd8063006a003c0028031001a1df422987ad082a257c22389f10c2a18f4265813b090230ec62483770f66288c1a6c4ed06991576035863300ca018c02e80350066003c0028031001a192429e82d1130a1e4c3be84530f5a15741d2838514451e4e02e806500c601ac319864905a226141a4c53d006a0e941c2898b0f6615143db42d18a7a00d4019803108a211543d687af074e1574201813b0a861eda0aac0bb147101ae3c9806500d60b4c0aa863f00c60b441a489d285a31e4c0aa86450fad05560aa879305a219f46cd42d185a21e4c032806300ba00cc01882cd0fee261401a803112be1eb42298a3916fa1eba3fbc793000a114458c87ac85a30b443cd815582aa1f5e3d6803108a6294a168c7b905e201aa0aac0050f2600cc0188b19059901ae3c9806500c6) (ReplayFast.packedGroup 6 0x75e0eb85af1ab2125c4fc854e8b5f075c1a786b90cae25146ac41d783ae19c46b88571059e232c4c487611376150c10685a30b4e231c68d84ed15d2142a029c9b100a628c22a7c34f089f0b3c01b41d785d6211c68c8d58812323340eb80910a9e217c55282ff05fa1f4c22787f28a9f2a9433a444f919a164c2d3844e8967116c172409183ae2334048843f10590246259824702c620c4423826504ee153c1a780910cae191c3ac45ab923a03ba048c8cb119e0a1c048454f84f212ce63084b30fa513160e1855903d912ce17a8983108d12961998720889f358433b42198baa19c41da42138426083c2f341d7919a086442f8b8512f622bc16780910b7235243af876b0d86255c368844f105a2c94423865d03ae12941ac82471c7a1d620ebc2cf0b7235243af8957105a2c944238281122a1b0c0e184f50df20ae4463831303ae0b8a252c85f03ca065c4ed8097013e1f4c537835b01ce0c4c0638874889f086442f843f8e521d621e3c355048e0af606b82c6850f16e41678b2504ff2d644c441d78c4e186c13f85b90a860b3c4c4875f0ece1b0c48a89570db22c94423829905361df40eb81c319660af429584a7087e031c1c9844f1175075e0db862503ca09441ac85e70ae2147c01280f08123217c45781d7059a20b4143827f10be0b3c46385450c921d7c36180910386075415e891d1879024616788c70a8a19243b386d90ed61b4430d86250a6a02440f683c70fe609442d98c2687bb0a64493409190be09ac0f28a43032e06bc4ed877d012e027c04887d314de039a166c5350f39075e1ee885f059e19243af86c3059a070c0eb81d5105a24746608871108e0c4c32e835b05ca295412380f70fe60fbe18487d2859b0f7445782cd105a222c16786490ed61b443af86c310be065c4ed8097013e1f4c5378b3f125221d442383130cba0d6c17280f7048d0b3629982cd01b61d621eec545118e0a1e45784510eb2177c29b87070b76112c1c481d10ef908664578219119a0b3c70588e5119e0bfc17e87d30fe637b414382cb0fe6088414d877d1a8e002c68d87b2850f23341678e0b05fa1fcc17f87d3119e14ec47282cb050e19c424287b309650e360eb888a850f08846b78afd046a1d5407b82e303ee01b210cc8cd115e0b3c7058b9113121d844dd8219118e33143f9828705950b5e6b282d181ae01b2143c8cd059e382c47282ff0fa637b41108d6f050e1df407d829b01ba121411a42878082351c2a742199ae222bc0d882cf1c16239417f87d3059637b46878df280ef01dc036403385ee00cc426420784e2260c0b1886e83230a640ff8286830309dc03e4111802207e41108dba80670c3418587d904421fe2007c24706b5001e4268865001e001c0c082070c4608646fb82d70cba00cc0c880170222114c50b88c08223005c42a8089022106460c5819103260b8c1aa81e4840f003c470884d10ca001c0c08219040e1b1c20b88d305ae133c2528c4911a5081e10c862d05ae19740198571071a105431485030a6e2b9416884ed06ee241a0c0c0330ae20f142b2856303021b1c47782d7040e066c497819d071b114c4604207959a205a0cec4150a6e18a20c0c8df00662b34019825b13a6159c2b283c5102e060400b8dbb04420c2c3fc4181811204660478cd480670a6414d8016800f0674003886505c20ca405c891d01e1001e432819d00660f140038119070e0604082813d150602e410342d791962e142448df6840f0b5c43c867106bd060624b80bf043d046608c838f004e00842d5826b044504662b88565144e20cc46f80b911c219340038181043e11a433587710d86081c3138118840f081c40b844113a60c4c43a80c71829087e43c8cf513a506061e28adb150500ce0ce8865030200ca103c009000e0a342de82af1c5206e42d54181843237dc10383570301081e32e8219071a0b8a0cec19d0ace086432e8009000e087c1dc85a7040e019c12283ef020a0b941c6c62707790b9e0cd892e843f159c10c8b07174d08662498481174d06762b38219043e0f640ce421f817e159c21a838f07aa16a210cc5670012001c10c838f043e13142d782070772019c12281050172369c43c82e4843f0e3c2b385a5174e105c54442198ace16ac10c821f149602e4451403380662e9c2d48417151500ce1ec838c801f21944268663065a003c01986a30d520b9c1ee82e50c4e0a6414d8c2b002d00160028c56906300144184729800a1ca245fc005117d09c600282708c8f00143234721800a1c824fec005192910a6002842893e3001461b49d7800a282a09dc0050275274e0028ad2826b001409a49c9800a2aea4d4c00514d9262e0028d20856f001415b4985800a2e524c1c00517c526060028d548e3b001438e4235800a08d2024c0050091178e00285e2879700141e54367800a0d9a304c0050c1124860028920910f00144434977800a37824acc00515c11f2600287c892a3001467542c3800a0b0a4a4c00518d124f60028a12923b0014696479d800a1e723cdc0050f350d0e002834280d300140344919800a303a480c0051969227e002889e91f300145fc489b800a226a13dc00504f523de0028b8890ab001442a4893800a2862437c00511251fa600287e886df00141b74375800a0dd21e0c005078121b600289d690b3001447b4373800a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137626e803688f711ec01b417982f200da26dc4db006d10262048036880b101401b4403880600da26bc4d7006d12fe25f803689b3136401b44c1898200da25dc4bb006d12e625c8036897b12f401b43ff87fe00da243c487006d123e2478036891b123401b43fb87f600da352c6a5006d122e245803682db05b401b417182e200da248c491006d1aa635880368913122401b46a18d5600da2e5c6a1006d148e354803682e705cc01b444f8d5e00da1eec5490b950b7e34f86ab089d04ee068853505be0f74291813b1119148e29187b290231abc40843dd81a20b7c3d983dd111a148e291881188aa00da2ebc5a10bad0f7603585350b860e1447e8493090206941ee80130e191ece3d988568fe714d409d47b381a20b7c2a582fd0fd51e7e00a801300161c3216fc2df006e1e7c42b87b3107e0bbc3e5845308aa224451f888c8f670b7c01b879f10ae0344227853b05fa1fac3be845308aa224444683970e0e1c044d4479f91320344167879f107e0d3c29a83e907c60afc45085450dca1d7c3b389570db22e342f282510afa260c0f687eb170e07546e9891d11a10afe35682be8f3f0b7c01b80d10a6a0bcc3f5826b08a622440f785370e0e075c3dd82b68e832bec2f242df85be148e357817913ce20c43f582f3107d0b7e42b82df113200bc2918ac905fe1f2a291c4cf07321224190893f0e1a215c43583ab00ae01443cf83e7059e2cdc44a854514f21d7c4ab8c4d0f660c4c39288248733187c32c865b07ad0d1629b839707310b7e4548b350cae1a84446845111220b7c59a88a90d42195c068853b0a6a0a7c1cb8707097a29241a287010b9e23b41c18b210eaa0a7228bc3e707d20f8c3268bf2826315e4276874081a3034401b87f3102213b444c84eb07d20f8c1c281311142150c4c687670db221ec2f2413198ea16542cc88a506161faa068c81109da226406885171141034609888a9102213b444c83e907c60b3c2a180d110ae26243b386d90bd2095c3f5830105d6229419c86a1133103460bc813111521aa42f0881109da2264416806709820cdc34c83630a46205432f86971a3a06940db870d01a203ba416c24706c91f4e0db85de8263204430382cf0fa6228409889888fa7204427687d3113120461678811113215043ce8827922a2492408c2cf0fa622842a1879d122a1d7c4c447f388aa22323e9c5550a2e00dc22a83cb1119145e2aa8bff0fa6215c13c851712451f4e18082ff114a26dc3e547b38632374a3cec3e507d214923bec5930f651d6611088870bc51c8624b85e28e2f0a643ae43df870a0f7a388c82704451bb60af889f10de33ea10ac215104d1b5e136825f00d911c66b9891c887706c4048c55703dd00de21d87d3012200dc17d8846806f00dc2388c07102111c6048843b061a1f4a21dc03708e2217c084826b012236b463f881108760bdc423447188e2204418080908d8f034c5194647849607721fcc55903dd0f2614b8d2a845707f42c8822a86fb0f241be871707f111ae2d9846a8c83074444545df8aae2a7221fc17501e10afe13c8982806f00dc2ef88110fe6024433482f9061e294442387d310be198c19682bf1812329a01bc5df102210fc4168633006e19043e980b311cd19063f9830f012110fe048843f149e217a21fc5df10221904069828b087e329c1564641887e039e4e8891d01cd10fe2ef8811017610fa2efc7f3061602422dec20510b10f2e1c283cb12fe06940db806510da105405484308acf13e41ba454f84f207b2225c53b05461a5221dc7d308b605bc1958329044200ec21d811f0ec60b643be81af14e910ee3e982210122116c0b7834f178a1b5c408821b115d085e413886f042e03dc4f8432f82c609a20ebc3970895046615186928123024440889b50232024440880b7161904660488dbf10210246466809103ae046419784810cb619e442f843b077217841e28a1d0b5910ee240865b170a19da1eec58f0a6219021ebcb4110750cbe08c81d7119a02441eb89a907ae1fcc197885f0a9e232c1bb83dd070a231a1eec19b0a8a15f428889bb0ec229e4184897b13861f4a197c3d70fe60cbc18487d3092e02d451f8a6f02422a6c512432f8cb2217c61888bb07ba10ac197856712f62e1454688c70b7a331421d8a270caa211a2dec8c7198a10ec24d8655123a080c423456788560cbc32c867488730adc0f2432f8ac2159c3388005027e2474123832f03a6093a1eecc31117619641dd885f07ba16f42c78567118e13b4662873b0cee217c4bd8a270872211a2dec6590cf1131643882790989153e27d86ad04f2162c2a485f487df1f3437843d787ae1fca1eecb850dda19ca1ebc90b07dd04660eb885f119a024408c8b4107ba187c32d8aab0b4e10b413583d7045a068449f82b687bb217c08c8b410cf2169c55583dd035e068449f877c87bb153c4658b7f118e151433c857104d60b3c324876113762a4c00681ee8233217c13583bb0cb2164c4a285bd03fa37c411481af03420f743be804705d22a5c08c45bd8b2619644a287d305ea211a21cc65512ae0a0c21c8b708a9f1ab42ce8ce70e2219d20ebc091119a075c2a78d708b5f19744a2454f84de16742f0854f171e31dc5a085c5059715642fa41d7812223340eb82ff0fa60b2c6b888cd0cba251424b876d1bda164c36b81351555) (ReplayFast.packedGroup 6 0x22822a4c3e31132023445285790a8a11841c743e7815e0ebc1d683ab00b2015c0288453054e0f9c068838f871e202227bc5410f390f9e27d839707490f8e1f18809070a034405783af075a0eac02c805700a2114c38382a687c70e141c7c0af075e0eb41d5805900ae01442298d39054d06ee148828f0e1902be04688a5075e0eb41d5805900ae01441f383e907c602bc2a485230d5222a4450864d0c5a0a9427b856517e61e0c40485710b0215e436487eb10fa22745e781bb05220a3c28f838f0e19170e04688a507d20f8c2bc85450bc9152642b808d114a152418088088a93023445280bb17f502be04688a5015e202427b88a10a920bdc180883f1306215a2a4c08d04f209bc1f840af8c56226404688a50b8614f42b285411142100c05785490bf609e41378857060a1faa057c403015e0ea44d4845708be12ec1b386088b93100c1d345c38b862284057813b0c56226420186490e821d7c454891509821e7413d85c88f3b13b43ce45c3815e04ec04688a50c5622641f483e30af2170a44ac0bb0f3f05e4078462b8f3e228427b862a8f3f02bc1c28553151e1fcc3cf8487130e2c4a3f9c45708be10b23a0c08d054a2d6453c413b875e0eb41d5805900ae01443168631027622a2315c8090be706d448c40af8be602bc3158403070a154c26f8a8f08f61e7a2f9c08d0be618bc44c854109da1e743a28781054a22a4057862b0806137c01b847b0f3e171434c8715173517ce04688a5015e18ac27d840309be00dc234847b0f3e268431d85490e2a22442f986990c6215c4454864d19260a92315c3ff090e137a057c08d114a2284057862b112218c42b284f710120fa41f186490ebe1d9c48a86d9113a17942b885810fd606ec557462b9132023445288a10af21594057889107d20f8c31885c38bca1d4c4a986488acb15942a288988acb150c27b8809036a170a27bc08d114a0ebc1d683ab00b2015c02880d109ee11842a2887d0fe6170c24581b117a60c3c3f5446187d20f8c3a0846089ef034404688a5075e0eb41d5805900ae01442b8857910fa14c40358a6088c30b3c32440af8c9e2024450808d114a0ebc1d683ab00b2015c02880af0c3618ac29b863d0a8622a4098851710fa16045e787ea815f22843278809082a0ebc1d683ab00b2015c028894108c20e5c317813110fa31241c2848708f610c43cf80c3015e13dc386828f035628ac2b2851e8263023445283e907ca0f8c098464f882a034429b85cf872e1112230c543072d0236327808d114222542e78461110f196467848478c7a12f45dc45cf8c9e023444a88a10b9e215c59e87eb05da37dc41f45df87ae0e642c5867288c3193c24685de811b023432784610bc2211c45486570c7a172c25e86970d26093440a867490bf14ac0e18972908f173c42b808d01a220243278461000222342448ace8b9f193c046844f108e217c45085cf02f20fa41f283e306be0d94189825109de30d242fc64f089e217c32c888690bf193c2278cf110bd211e327844f08c222a453e8739097a217c2b089708c9f023406888471011175e22988908b9f02342a185cf11411186448845308c1173e04683af075a0eac02c805700a2173a230c4611121173e29e85411b4a21f22e6c4890806137a2a3c4511119118604680d11012114444684890c9d0aae20185fc827712f4153408d811a04ec404408d855614d404642ab8c3214dc4488451111a02ec21784530911023615585cf08c2215c2a3888d185e0ebc1d683ab00b2015c0288b97011a10c46158bd313520bbc62c85cc8b9f0aac2a380bb1119151e2308857075e0eb41d5805900ae01442108001005e2284228806b1406151c15381ab03ae0ada155c2ab115e223405380b70e1a04b41c1c4fd03a20d12155c8af111a22a41d783ad0756016402b80510bae0aac148828f0e1a11441538397088a173c1d284c307061e7a3d6c3a7074a0f3400545d788c2215c1d783ad0756016402b80510c46189c22882a7072e106c2e787ad0f3e22842eb889911761d4c4a98d4b1b16209245dc54507d238ec48187ea915f22a405d8c2f1176224422988ae91770e5c20a85cf111522be2448ba8911726a421848878cb61e7c2468dfe90bf19dc68a85df88fa1e7a230c85f027620241d783ad0756016402b805107ce0fa41f1884710f6223422882a702f214dc1af831308c2123423e879f0c76196445086750bbe15c42b08bf11152180e25e869288c319dc27484e308c21964301879e90f70e64435c4890ced211e1d783ad0756016402b8051108d217e09d8809075e0eb41d5805900ae0144227884788a611541538a111119177e09d8809075e0eb41d5805900ae01442a2887d157a06d44da806b0522177c386483b82f213a2419c34f1301026631b80988f6708346e3454f8ab2153a0c0c17503011aee31b8b248d7318dc4b446b780c2275a359c2d315ed11362aa844c81eb18b407a46b1891226f216fc6ad05bd133e26786b28d5f133c35b417d899e05f2250c4cf09411276267849c8d57133c35c44e7899e1aea205c4cf0815132e26784ca8993133c264403789ce00da270c4e1006d1396272803689c7138c01b44df89be00da274c4e9006d05de0bb803682f705ec01b416182c200da0b2c165006d059e0b38036896f12dc01b447f88fe00da23ec47d006d)) (q (ReplayFast.packedGroup 6 0x1b6e11e81dc8dab1aa45f543a98ab2100c1d446bd827e091a35ac45502f1025606980a5157202540364691816202943a3466f891219ca336c45111710f361d383cd0749193e183830505e21f3c3f786ef108518ae3cd80d30f710f7627d840307b918766ec82eb1019175e0b8806c8a63121433b407780d614c40da851d004a32a44b980f1027e08f403b45cf88b60b8a2e1c16d01e116f623e848d100d059e0b384bf006d16a6201817909d200dc22b855904f226822b2c48d0ce5154e52f895d16bd15262a4832b048e260a2a4c28d06ba0d7c123878b027a1994170898f136a31922a3c0b701e1147e19b824689470f4c251451b8a3e189455e41f383e61bec37a8e4e80e708b41128073081f050420742619136247419a826106b914661dc83c50b51145e017885a8a2b267c3c344f794fa2662232c4b709bd118e0688bb088c3114c456445f86260c744218cf918120b8c2de8806881f091403642ab8ab20aaa1f7c63d097a1a5a1f4c4c10d2209ec2fd43e78c9a09fe13f8b4687cb11f424680e4876b036426543af88c6132a08cc53b0231019e0828dbb00ce322a1d6c537082a173a1d5c2df0d5605b2024c04916ed0e6e024890c86db01241b6438b8092103a18ac0490df90b0e0248b3a854f01245a542a580922e720edc0490dcd06ee02486da829f012436a413b80921c8a098c3ff09d1034609d80d10262196c32c861d0026005415b8cce8277034430e855715510346098865b01a206d45b340d18262145432b866f0c2a165432d86590b42004c005801506e20ed448885031662034440380010eba19b432e8c19029e0a1c6e5413191d204c432d8659163e18745b38992826304c4488865b0cb2197430e85030276004c00a800b160a0dbc28e851f166219b40a78b63050e14c20a7c14f02ea00120a7c6150c420fba098c1310cb619643d1813b8b422ad2098c61d1406034447489110c5a196c32c865d025a201c42188b50b42175413f8b72825b00044e58816820f20344218829050e22d2072c7a300260054005810e81a3155c32c865b0716187428c866f03b502be01d845a811b117c18a405988ca041a02bc4bd088901460da899080930124446845500922234096813b0c5e023405784bf097a22a415287830d920144153885680a304ec0688809075e014402c83ab075a015c31784f710fa091c64481bb157902be1d783ad0756016402b805101ca02bc43e40e5827618bc27b8541104d02be0a78857054e22a409d80d11012012405780e5026202340da855712e607bc11e81dd12ee0a3c27c8bbf0a3a0e041cd84a309bd0a9e024813b01a2202404688a5005e0c1c0e0414f82760344404862f0262023445283af075a0eac02c805700a20a9c161872b08b622a441f82a50f061b2417d84f70f9621f40b9814f15790b0e098817901de0d8c06fc0d9048d02be06f80ae854f10140bd8036815f04ec06888090c8a036c6c589df015d0396072813b01a22024317808d054e0a94454863d088a107448042a782760344404862f075e0eb41d5805900ae01443c186c909ee06d443e40e5998e111c09d80d1101218bc098808d114a0ebc1d683ab00b2015c02882a7088a18f4454864d054a1dfc3c189170d9213dc43e855713da15c43358469055e039427142a7998e111c09d80d1101204c4046804908360f9c01b84e307f63864251413b87ca228416188990b861d4c4a98049111a0ebc1d683ab00b2015c0288451054e0e5c09d8b551a9620921f3c0e5055904ee1d7805100b2015c1d583ad0092223422882a708aa0b0c44c83e51142151404688a50af204ec25e851711510f96024888d075e0eb41d5805900ae01442288455054e0e5c27d85c887c71af426f438f872e0e7a161c3e3112201242a341bf880a0e9a098c049111a0ebc1d683ab00b2015c0288451054e0f94098887d037e0b0a098c049111a11541f286a511420ebc028805900ae0eac1d68451054e12f41c785c30a8a1d4c0988953072e23d45aa8824837f06fc42b808d114a0c1417883070fd620fc6d987ca87cb06fc42b8049011a229445486b5005e0c0418282f1060e154c40487eb107e24843e541bf8092223422a838f075e014402c805707560eb422882a7011a148c35488a911420a943c186d90b8621f40df880901a20f8e29b85bb03ae074438383890e1906fe1d7805100b20eac1d680570092223422a86a9114202341c7852311520a943c186d90b8621f436483e907ca0f8c024888d075e014402c805707560eb422882a70a6e0e5c298806b03ae190c212856114b6146c0df870c8587202406882c287c7150c42f438f8c5e0ebc028805900ae0eac1d68631054e0e5c319882502762d52057c0b70e1901261d783ad0756016402b8051009218bc3188633054e1edc4124049815e175c1f183e70a9222841c78623086210b4312861d0c2e03443278155072e157427d87f31656021c02443e787c6188c30b83e71012034427e8155072e15742b28cc887cf0e1c31543e387c6226404688a5015e0ebc1d683ab00b2015c02883e70e8222842bc854508c2145c0988453101222a41538387037614ec5df841510c626a23a0c3e7015e0ebc1d683ab00b2015c0288453054e0e1c2ac862b1012034429b834503ae0744386462b8376321c5714565956e26a21f3c54907ce) (ReplayFast.packedGroup 6 0x18fc1e48c8d197232ec538875683cf05dc078407b991201ec1d141e3800a078c3e881e7101e082445e885d05fa0c0417587f1118621146cf83b10dea1242104c1e7101e078c3e888c5000a2174281802f016a0bf418082eb0fe2230c422865d092e2bf436641e7800a21740f388c483c7001442e88c503c6203c0f3c91b05162af20f1c00505fe21720efc33b031201b20e4c33b00d9025614b8e65083a074c04a41898d6e03ba0c3c25f1ae505fe31f869d0e12197c10540e7852a073c0d2840103ce08ec13d826f01ae0b1c19d84b10411001639480e708aa05fc0c38247000a05e4078847101a6039c210818903462c7464b81a103920e4440741c988a2039a0c4c00502f203c4011847101a60c5c073417f800a217c16680db00ca073c06982b703be0e92073c17f138a24740c480e70392286c3c341c982fe2714002802305a10626002818512d6091c0c3c3310579039e1668c3100ca039c4e2891d15022d44436824712d505fe16680050a7a078c0ef87290ab2155c0328753031227340bf83a107e607240c3822f049e114c3ab424f800a065c16681a1049e0c4c19383330692365c3f5857d07a7114c3f84349940e235c469855310910cce39d895708a6209a127c17506b508be3e6840b076e0f3c572872483930b343948065074227340bc840507f61f3442b84db15ca1c9442c83c116b9061e199863f058e1c9406b885907820edc1b984a516ba10c435180b5094105fe4e685570ab21ca400281df03c614f41bb82b7073a0dfc0bf818703420d2439482cd000a065c15983d302ea24743e6822f049e16cc6cb862f09da276439d89150a4a149c0e484530b690f4e07880b5009a06043e6835a87231fc4179884486930b340bc879f16a2126c05a84e909c2013429184cd03020f143e6806d0692093a0c4c2cd000a1ca42ac85570ea622b4229817901de062406b88f9073a2f941c8818107720f4c64684cd09c1062616680050e5215642ab875300ca14f40bc80ef01a60e846b58787080a06240d08c8d0e7e22e23a9c065004e008c3a988ad08a61e7a3a9c3210f3e10fc1d083cf08151cfe03288b5116220343f785b90afa331439f87531c6e1792252c63f0666129457c8363099205e22d5c92b09d1039e06980a901cd11c64e885aa878f02a405c8756800b0f1c00286e708e1215e1b18b51048d0f1e1e381d310c6035c03682d101a6215c0e782cd10de02e443e486f886e01941b7886e90fb0f1c0e982d110c6035c03680d3059a215c21b8065039e11443c3802510df0e84229840490c70f1c42fc1d30b55215e1e381d305a224740e782cd01de2d4406980db00da01943ab80b9004a22b41d0845508090b4648e843f05a203aa1e3c3c703c920fe229844e904f23044628b5f1089209646088c50df222f2404c8b701721dd23f9c2f710911fae2298729118106760aa8561033a1e4a09ac2fd02691f2e0bb816500d91ee60b681e08f3710641b9478b88422394068802e8a030cf467c4259884200bc28182fd171619d20dec177080a00da09ac9cb026a22d417f87d90a021fe411081bd01ea23843b18259002d06f611080d1037a37b468780dd002d04d63fc82eb05fe0c0442687d9026a237a280c79b05d621343fc865d05fe1f641108135005e23843b180171a8e01042808ded001504d632e8669128a125c3c580b502691d8e33180a518121d5419f834102d21d8a3dbc419070e0dca3cec3450f1e070c06387228f370c0446f419f8152067a3c5c2fd11dd1d0620184e88e231aa468445a9891224fa057c0af0f7e054e4cf89b50e9a386c69740af88a6054c3ed83ed0a5e1d7c5a286c302f20c2c3de826b14aa0c4c22d8871138202ba0a9c4530e221f6416f85a9053e1f144ce81530fb20b7c6cf865d0fb20b7c01782fd14021ef2388c6690a5e1d844dd875f12ae0a7c229867d08a21f3c358893f0e221f1417e87bd02a60f441d987b30faa15c41de842d0a8a236c1bb8ab30ed91c460bc844f09c620c425386b90f851bb61468acc8dcf099448e45978186165a033c013002a019a323c08b1605143e4c789b50562267c57a44b384f21ab463044ab92d6191a22cc1c116c1115e16f8e6287a31b9c16f8d9e842b0be471987c2815719a417b830d0a1e214405587dc822b0a6c25980ff00d902be31986490ebe1dac36186d110ea21c406381c319aa265c0f240ab844202ac1dd83c503fa03743a38041035e1c42055c0ab042e02bc45f81150d96199c07e89f10076010444984b2822b0884022812301f603dc3a38023095608b40fb83d100fa01b2057c0ab04421c9c4e4811301f6282437640ab822a272405583d90d96116422b8215127a02bc08f421584421a42055c0ab1266116c135874081570d3c0558214822b03f408a86ca842b08544fe835a822b088407d81150e8d1d061108aa1045a089402081fd0e8e36dc3654723859e2b9a386c40302da13a237ec6fd0e1a125c3ee470d85fe21a237ecb750deb0b7c355432b8cd20c3447142d98a5a17da055c869065621bc22d822101560eec1e281fd01ba282453a40ab844221a422d803b0652227c195886f01560b6407d80fd0e8e12ac36540ab844221a408f89f10156206c37e86cb092a126437a46fd9a02120c37ac8e3023622e2377c55713c91b9e6cf83b10d561222304c0110c11))) (q (q (ReplayFast.packedGroup 6 0x33cc3f18e0f1955023e01e87e50fde1fec0bc84e1073e046c19d84a280a300f43f2844f0ff61aa42918537072e01443ef833b0f7a0bec3f1828d062e0d142128643048615a41e282e91b76024c047855c862f0e5c29b8623088a06fe26c83a680a300f43f2844f0a461aa402883970a6e1ff43fd864d0ff201ec3f0863314f21d7c3b086c312ae26ec0df84eb0c4601ac22287f509b215e4622838e837f10944a5879c80a30e5c29b87f90ff600f43f285450fea01ac2dd84250c860754121856100a21f7c655830d0fc61ef40df880a855307540f642a1933e2f8415882a9016e0c5a129c25312b6174214bc44f10f5094e313825284b718f420a862904a70c5c061c387018610c20d5c5e113360b2a0c8c537052d00f60d5825303220e443f1834f07e22d8412d80b3005e1ff401e8c7b0ea900f61c887e3069e06441f8825b04a61fbc01787fd0cc611443f8863d16c20a3422a84bd11fe06ac0b680b319f21a74171856b0e7a03cc302848f0079096e0d5839106921f8a12cc065045d094e0c881ab021211620d5c7bd03220c1c3fd4191832211541c887e3032206ac00087fd0cba29dc3ef82ff03a61ef20d5c1ab053e06442108253005e1ff41c887e30cba09640e9899c84b311540c8425387221f8c1d583910fc61fe433482a10766064432e82df04b21ff422a83a483570e441d587e283230e443f187ef079206443fc86a105be1f7c229828d0fe2105405d82af147a10c46178197092603cc1bb807b0fc218cc1c2884b0c7506463f783910fc619740c8825b0fbe0d2c33c82530b4227a42cb81ab05821cca1a5c3c90902124c338840084b70bfc28183910fc619743de84970ee637120c8c5e10fde0f241d78671032216b41ea825b0fbe0bfc62a87bc84b70e4453b87e2833b02ec21a4191875e0f241c887e308921f7c17f87bd0322189c14c8720832301ec3f087f51a961dac1c887e307920ebc22487df05fe1ef42b186710ae21d844dd86d10ebe1b0c2a2865d0882096c189814710e2070c0c8819d09da142c1bb890a83230f241c887e300f60d3c30c868b069609d43908197032111261e28671051a110412d8147089218240828be10e1d112620c8901126e04121d7c3910fc619744a283ae88032a3407943c987221f8c68c83af8f7a0bfc1d5ca770fbd0e9623e848d08a203cc42387f0874711543f743a1921e03ba1c8c2d3166604bc56b41d38922074a198c1a506610d262ee87de867705cc67f87de83c305ac0f0400f8626003a0a4c149075d0cce0608c11056228b415b4317851e380a144c0bb016a27d43ef4081851202020e4c5e70392179218ac55701de1c140f542c9851237d2028c0510ba90af60688676852f105414b41c980e20c520bfc44f10d5034e3518d1480f7001403d817f0fea0af41f882df0d0d01ee04a843702fe1fd431580650fca1fe403d87fd000225fc3f7407b81a6073c04a8437062e05fc3fa862b00ca0a4c3638c8d00f61cca069c17f0fea155c0bf87f5062e0ccc30b86df0592072406b80d300da1ccc0d28190839326fc0e482c6859305fc3fa83170dbe0a4c16487fd057a0b3c3f286b7123e283c3fc8733000229643f74333879207ac5078331836e1cca0bfc503012a10dc18b8293057a0a7c3f283f1133a197453383310c7e26c419e82c90a02090c2ad817e86630a7c3f2899d07e21ff401780b51a320eac0784317857a1f8c17587e4857b078c15e87ee85a31edc21a41ab83562f9a166c53507050b0627c86ee857b03843ef4297872e157412f894085170554580425f829a132a129c58f1cbd093e2408a92847705542b7422f8ab21722105c48b0bc5074e2e5867682ef1adc0be411d82ee01f407885ab023a13a2025c04b03c62032025c04b017202a405a875b0416035c0e9420b809602e4054875b016a0624077816503a5012e0c480ed027e03c4069816d00961d6c0e9ca711339012e0c480f102da012c0d7899c8097062409f80f102ee01b40e9816d030e079438a8209077a121c0258d868413189c30c86f083c7114404a418988a6025604a81e281b7078c32280db03122c640ef87a101dd077e0bb80ee8313078c0c4864501b603bc638817705821e820c4c1e30c8a036c63986270312112407784bf02ee2ca20c4c1e301b61ebc16381c318e6189c0c484ed0c5e1504324875f122a14a41c98a9e8313078c6188c730c4a2c643e989aa812b00140c48dd70312191406d800510060b3c04a883904a628cc66581de812b062432280db13be001416982f316921f9404a8d750eb9062632280db13be062416982eb05de0bb41048d7b166602546ba875a841304bc4d3418981b608240c4828b157a2b340178ca5146627ea0c4c64501b6277c0c488011666318c04a8d7512f9062606d8a331862062408482ff133a206c406802f000223c440b41898c8a036c129833b199601b451989df04160b3c0c4420b8f7e2f0c55c42098c8a036c4ef820d05fa0c0c0958b33133a332c4f58bc3157201b20f1c00510ba078c31f82090416211411782fd060a203c4a888c2845f078c002885d0416211451980d704121b1c3ab8293191a198c19e87f11c222d3c4478039035e35e411689c719ee25241ec8aee84170bac17782ed101e1f446d687f08413078c002885d052a073c1648209108a0bb43f8420983c6) (ReplayFast.packedGroup 6 0xb562448678858718bc5684037880600da160c04b0ffd0af623f82608577100c41d41a9835200f215bc0150016004c1b842a189fa0dd2144c0d1133106c60d8803c84e725ac0ee426184c212341a84261976a12444e7425f82f2148c1b1425b88061a9426f4253860a200a01bc7cb006d090e218842f06ee11a4628421f880611942ef42198efe1e0c4dd86d9020e179a108c6630eaa1a72107c273007907ce2c58d56838f0cfc17141838306247419a8c6683770d7c1b28905029608fc036419389da0de41c5408381061acc0c981bb0f9e06fe566895b01760a3c70d82b083770b4c22a817901e2029c05b874d034605e415980ef0376017c06c87ed0fa2148c0578ca48377091c1b281e506b6148c55f4193800a1f020c1c35f0a3e0d92041c52f0ebe255c04187dd0d46054c3df82f304c200f2041c083000a1f0405787d1063a19f416986b916be129c227817906be24143f6878e810700143e0831d015e1954142863302a61efc143852f0ebe1b0c24f8957125221c435c8b7b063e1aec17984a90b6e020c16a818303e5064633786590cb6039453e4161895230b2083c211041e281a061c0d109222dfa051c1610bad02063e580f080d3105442e405d80d2125c061805d12c2196432d8b5c80bb01a43dc806900ba041c40182df0dea306c432806901862ebc4a28571059e214c3cc8109007a21842d685450336158c2b081910bde1c0c372875f0ec222cc36189bb038602242868081003213c4051410780d2041c0c8c0b5092e28f42298095105502262a2808882af187c32c865b135210ca0a2c1a50581041e0348c1b0d5a01a42298107147e2302083c03d00d2017452680c308a618cc3568497147e01e445e819b0a8a15f42f786490e0614d43b0809713760bcc0448c7906ee19744a2843310f216b430c84190d12087c3fb88f680bb01a424b805c81872ff4034c85b00d212cc45a406990b600f40618dd9101a0bcc03488428187216c35188b90c5a041c458857d0dca1d844dd80c3140e33140cb85051019030e06186a3117218b422786e50ec226ec2a2857d01120ddc22987071159041e42d844f0aae1cb40838453115a239c1c18bd6820f1a8c45c85b90a8603446fc862d089e17843d38873101a26343af8767122a255c36c8453000a20a40838145038e04ec2778525062613ac60487d30f0e0a6422f413b8b720e5438f870b0276297c2f3807107ea06ec19282c2827715d42c18cd3185a04ea0a2c9150d8616e465988710a4e14ac25484ad064613cc58d8cd30b061792079c0d1057a37e433a84850e35030e396880c8127002421c405d86660172044c19b0a210176060843310f21064480893680a3199414c8a7e807b00f402883d2807b024c3f780890ff600f43f2805d0512078460987bd159a0c343ef405d81261fbc04487fb09161ef418687df00ba1bb43f1408981121fbc049c0511671022602887f1007a1f94229829680bb00f43f282fb05ee0cec3de405180ba1ef402887e305ea0222028c051007a1f9403dc9830dce20c202ec03d0fca05ac077805101b200f43f2816b1059014601e87e500a201ec3fe863d0d461fec22a87ef082a024c3de82fb061a1f8c3ef8c6f00ba198c14680c304b615b40c9834310aa222a049c0f300a101ee028803d0fca01ec3fc86ad0ff611543f7809303c21ef2079c4550fde00f40f087e4812711543f7830d04a61f7a044c2a10fbd01ee028807b0fc602240df80510bc2051203dc1bf0cfa01442f084cf00f614dc1cb83830126055c39980f3036e08620abc3970a6e10744f4855d04be1112079c05107060e5c01e87e50e6618341d38db101e505161c183970a6e00f43f2870703ae0adc1e683a701e7330c2054093872e064454089e90e6501ee03d87e10126023c3af898c811f150c04740938a8616e433e80510bc2133c32e82d3037e19a421b803d0fca01ec3f086330fce1e241898325064603cc3fa8145131a1d7c3b48767122a1cdc36c852503920e4c1ca857101261c6438f8679094e1b740dd846906220fdc0ab84d2828b150c2dc8a7909d600f43c487670db207242b88a610745024e663844705c60b940a284f5012503ce2a185b90cfa34343af8767122a255c36c80f3188d06fe33e8051086e00f403d87e10fce1e2429e85570a6a1fd42dc84ed1a1a1d7c3b3891512ae1b6431c808f188e0c94079c39503921c2c2b9857b0092334c3298b70811f255c36185b90c6609fc30584ef05762c5c2ff408980f61f8414387df08aa094c3f74051807a1f9422785230d521fec3fe87f900a214d42dc853d007a01ec3f086330f12155c3fa857914f20f9c3b3832506461b640e44051811e014401e87e5089e1fec35487f90a461ff404481bf088e031c30a861b0a8616e401e87e500f61f843198a7907ce1d7c189831d0d8624543f1893505ca070c0a28093848e07b2044c6150c36150c2dc803d00f61f8431987890726110c53c83e70ebe1d9c189831d064a0c8c48a86d90fc6072462382e50ae21fd44f68abd06621f7c0448da313e9023e028803d0fca113c3fd86a90ff2148c3fe808f072601ec3f085430b72193401e87e50c6629e43af86c3122a255c62385250d021fd430784a702f21d941988314811f00f43f2844f037e11144a08447198e187c20d80d9011e0fec20280f300da)) (q (ReplayFast.packedGroup 6 0x26b44cf8de70e99097e3ee811d88aa04743ec8523098a1efc2a4845c823b148c12f83370e5609a4204817b023a0d4212fc27904bd131622387db0616111c3ed86b507690fbe1f787d0888f111c3ec86ad00f6111c039c7d904f21f0c356800502a61efc17983c908b2127c0c18365120a103c0398229035e2bc222ec0830f85111e408808300f61f0a13ec24d0f95052622e830d069e17845a2830b0292111c13e852f0ebe1b0c18984c488bb342c0a4c30d168a0c2c0bc891d02c607dc19482e108ba041414d89a305c6052430a84530eca1f4222ecb45061624740fb832905c205e4186866708ba107c22987d1074a11543e743278616081c5a241d9864e076227fc3c90cea1884707424983520922139c27303d907ee27f81fb0add12c62aa84b0885710ac0128c42885b0e1c244842c8b3f0dcc1b785a30862167a2d1c0bb0b3f11543c34429816e2eca0c9c37b03250c4621488ea837310940dc82ae85a30b442174245881636120dcc1b90f3508fe122823f0729088e487887e807b088c01e401d803a00f2106c3110079019e1068066887710ec01e459d995e00f22ccc20d150d0176106805c823b083408e4187830e00f225ac4b50079030e061803c8b2f17e401e459395d600f22c8c20d195516363b1803c8af737ac01e44f789ee00f22b9cd3700790f461e8803c88af115c01e407380e600f2115c22b007915b63be803c842f085c01e4207840e00f22b5cb7900790446088803c8ad31b5c01e4563969a00f2214c4290079156e3dd803c8aa71db401e42c5858a00f22a5c6eb007909c6138803c8a7b083447d415b82b600f2295ca6b007906b60d6803c8a53228c01e45279b9e00f2292c6c10079147e500803c8a0b27dc01e444d889a00f2280c5c1007908d611a803c84ab095401e44fd9a0a00f202ac055007913e6455803c87630ec401e44f39b3e00f2277c54b007913a66f6803c89b737c401e44d9988200f2269cd47007913363d9803c8967083459944ad841a2d82254cd7f0079037606e803c87e308341f844a58d1a00f2110c22100790f0e1e1803c89471c9c01e441f883e00f2250ccb10079127e579803c89372f3c01e4471904600f2235c7a50079119644b803c88bf295401e445999ce00f2224c8890079111e52b803c8887083456b421b843600f2220cb0b007910fe57e803c8873290c01e442592ca00f201dc03b007900e601c803c83eb07d401e404d841a01320fec1fd007907ee0fd803c8817164c01e44018b2200f21fdc20d0b590106020803c83f307e401e426b84d600f2113c227007908a6114803c808b011401e403f807e00f21fac5a500790f862d3803c844b089401e422d845a00f21efc58d00790f4e2cf803c8793167401e426f8b4600f20d7c1af007906860d0803c834f069c01e41b9837200f2136c26d007904d6137803c806718f430140178cba0b8a003c3c90066237c09a800707a622d2003c865002e01ec41f88c1030619741698007033e19e21e9c1350066237c00b88650797204403d403380661f641e5830d102d0f2e00b8a7700660c3c3ec4017909a00cc3ec801705ea205a1e4c817002f2d5c00b43af90660c2c01e41bb902e04d44324033875e02d445a8455075e02cc40b80b1014a06ec01988de83770ebc0598817026a2194002816b089e060c03d81bb01dd0ed6419803c875f170c22a88b5076a205c1d78504876b04d44738864802f26d44cf8016875f256c70443ab887e091c22d835a81d703540754289851200f2102cccd0df1080627f81cd040206520cfc4970902124c24486690cba0afc0cf80110532081400a419f882a067c2188c2b01da03541b7419f886e025404b80bb017202a40cf876f11b60dc43ad83ab12820ed44af43ab886e025430d85371b76150c27a87030612065c01e826b03c907de0fb803c874b105461d893f077a0dba111c0a71a25060e3518182803b088c43887230626031c63f8a5502ea275400e80ec84730b3c2a086490ec226ec3af89150d860c2401e8239075607941d281c3161e0d721d5c541059e065c0d781a10e061b3c3cd8ce0874b1a8c04a850303ca070c27a8825044a10540f785710ce200342164239857e0bd43cb4237846e08e4438439f88a611544158829082a30ac22a8829073e20d418687c103c216c21d1c55707950e7e1cf84551052114c4158415059e28fc3e083a51a221a6c41783a30d9e0bd41bb881d061210c401e80a91ba222aa1d1c7c1032e066c01e8c4107450e961678c49187620bc1bb854109da19243b089bb0a1615c41d983a385ea20721cfc4551052114c1c8882a872b088c01e4391872e14dc29a82cd03ae2a04436438f86de10c21c5c095103d0e0e3288bc6815719a405583e086f30de401e40338066005a043c0ef010e03c21bcc48b0eb10dd60bc83518daa00f21a5c40316290d263118c2b07bd0d0e6ec880c8493092401e425d916222f446a8a3f0fa9087e2448415043d04ee27685b90c6e1d7c3b3891512ae1b64623863902c20e5409d871f0e161bfc02485e50bce0fdc12e433b8d86255c6608683038611aa199cb7f007908161028dba8663162c2cd80e4862f1e5401e431189120b546f585710b2603942858377049d09fe316831904fd034e2cc803c80cf1ce432e832d0d46034c47d8b431bee186c442848100cd) (ReplayFast.packedGroup 6 0x329440d800505fa21a2041cca51036238c41b80db0656008c0b680f1016a19b202dc48b0045014e14486f50185013e0b9802380461f3c02781bf0f7d013e02d87d90a5e1d7c361804f01061f0c00287c100a61f6c185826b040e01cc22f8179123a133c0fb866313460b8420f861b05360c6c3a6869d035e092c0f2407386260d5c61e887480a7013c00287c100b61f6402980830f861f542a2852f0ec226ec3b586d100461f3c32e818302fe1f7405787d1082a067c13a83a50336154c02d87d900a61f542a2852f009e0d3c3e38785015e04ea033c2370bce08c4119887080b7054c3df804f0292013c3ed86ad00461f3c02d86750cee162c08b405b809e1f6c35680230f9e196472e81171bfd014e01187cf00e6014c3ed80d1014219e402785031746117402987db00461f3c03980a100b6013c03387dd000a1f040578c490fa101ce02987db00461a6c3e7405b80461f3c02987db01a20ccc34d811680a7014c01187cf070a01cc02d843080e7008c3e78623082e1064124874d0ae60fd420089ce80b7008c3e785f30f7e0e1405c80a905ee1d343e181a9049207e4420831080a70c2c10a87be809f1f140ec87d500b61f74029852f060a1f6c07f80730a821d9c36c874b0fb21a84027875f12ae18bc01187cf02021a14325886a820301cc02d87dd01fe04040a887c503b21f54029852f060a1f6c2a087670db21d2c3ec86a100461ac425384e282031f14297876b122604041a9804f80b61f743e283190f820c4c02983050fb6110c027896e820307643ea80530a5e1d844dd810700e503fe03987c500a6008c17e87bf0f9e016c31780bb1aa604fc0bb405b80a607643ea87c500461f3c07f83050fb604042b8857d00b61f6408b869f0b8a0bf43df80bb0ab2354c66c813f02f9040601187cf03b21f54029852f0ec226ec03984ed0a820b9c286850b15ba1efa07fc05303b21f5403984ed0a821f1401187cf0a5e1d844dd83050fb61ac402d82e70a161efc1bb819c80b7014c0ec87d50afa1f6402981d90faa15c42c38c770fb5014e02d87c50f7e0c043df87db00a6008c3e7807303b21f543e282eb0f8613342978761137610c4615837706fe30bc4ec89cf032e1362029c7c50a5e1d844dd876b0da207643ea807309da150401187cf012e0bac3e183eb0fb6115c26682450cba03fc02987c113b6065c27c80a1064d03fe01187cf0ec226ec0ec87d500e613b42a087dd0d56083201fc29b05c60b940fb810101fe01b42328569007e08b20ecc07300460e8c3e740738f8a054c4b78072823b15c41d9407380e61f140a987bf00461f3c17587c306021f6c10c811d0faa15143ec407382a61efc1f681530f7e01cc31381d90f8a008c3e782eb0f860a6c3a6828b048a1bd435883bc848b008c16d82451bed0a2e17587c30cd2008c3e7856d022e0ef2039c0730f8a054c3df852f0ec226ec01187cf06020fb463184ef099a1f541458955022e0d42039c53300e50d4627583278766097e2b88cda8433054c3df80230f9e0f441d8856d1b0907663e281530f7e308c2a987c502a6259a08ec3c90cd20b1408b83b280e701cc3e041198176164a03fc4150ab901d622880da806709ac21d4023806601d42f0811d01ea1f1422e807f0232008a08ec7dd023201fc08e87c300471efc011856b1c1a154c12f411d823a1f1401982f10fb501fe01987db00fe1f7418287c5004614ec01987db05f21f0c196853d08aa148a03fc0330fb601d42978761122e0be43e18581137604643df85e10f0a03d432687c50afe1154335854902f211b43ea854504321444286837b06da01fc07880750066178407a87c502321efc01180b70e9a07643e080af059a1f4210cc1190f7e065c4c741c18a6a0b340eb886c823300cc3ed80750bc204643ee80f50f8a11540bc83ae823300cc3ed81190f8a11542918326823300cc18087da80eb00cc3ed87d9023201d43df411984321f1401187d909f600cc3ed81c10fba14ec22a86a505e21f0c33181190c22112c38e840907d1070621081c1005d097e6dc874c84331f6413c845502cf1aa4086c17906c901d60a483ec80e714ec29b87dd015e1f42019c03305a6008c039812b0f7e01d43ea82fd09dd01d6039803305a604ac3df834f0046108428182fd005e1f7429d856d08a21f4429a83970e020f344e7407380660f2c3e24033821a1f1403987c3021a020c3e2402380461f14019807480b738346dc856b00b500ce01187c502ce1f6c3c582d302561efc4b784570fb200043ee821900c2097c40a845108aa1f442e5803284bf1e2c33a84550b95086601187c502ce1f6c169812b12de1efc22b87d900021f743c5875508aa11442e583ee83eb04d4155416780461f141808305128639cc3df40df8d520aea011c4c50f7e008c2a487d48047111c3ed825f004611540fa84510fa205e40b387d904320c4c07780df06b5059e354840306ca059c13442198a8219342dc8219168d07d601184470fb6097c32684c50f7e15243ea845502f20d443ec845f04d638340f2831303861cd42118c7c834f0c4c36c8bc906b5008e2b884c50f7e111c3ed81a70fb216042bc87d5135a126c5f482910e9a008c012851a834f15c422387db098a1efc2a487d50b0e15ac10785a3014e1d340d3822503ea247422a83508b47131470287be8a93)))) (q (q (q (ReplayFast.packedGroup 6 0x59631f81a1052a073c4ee8cb90ad100a63c38bd7035e01040c3802905ae262c13684a1073a01f2049c2b3007a059440682eb05fe210c01182210f0e2f5c0d78041037e357401481dd0ad2024a0b2c56b062e1e1a01ec165007a20320b2c0c300ea0bac17f8165108504be0c6880d025e008c1778a7710850636061807505d60bfc42180230aa62f5c2c68787008206bc0df8d5d077e262c021811f01fa11c2061c02f01860c04327880c8187030c079cdd905fa2032061c3430186187442188b701e619741a781ed116206340d881f507ca09b429287a90455030e45b80f3018600ba079c203116e3764406834f0cfa1bd4079802e8407008c017834f0cfa22dc30e8843060613cc53b86f5101907d633e84f3076206c426d86f507c907b6281802e83b307f411d41b98d4a01d20d1c4bd00e9029e5ab80a70562068c4cf8748814f2d5c05389b50e91064642482f304d5059e13c816682fb115401b416d885e304c0dc40e9953603a20b2c58d0045049e093802281c7017c20283a701de021c1cb80e2827b1214011413185261bca081c4830045019630c86230caa0cea02bc47b134900de02b86a1006e11f415d4057806e1a8402b841708fa24fc1de83c10e8205941b340578d4200dc23e846300ae01d403285e103c200bc401885b02fa0f2403286a1006e11f423183b9032207d2032c0370cb61a8423e85311bee019425b841b1776119c271813d020501963508131045e01940a1c4fb080608bc2fd852d03d904c6350803708fa196c09886730be2139425d827a82631a8401b847d0cb609ec0a184df0be219ca01bc05700ea05b4198805700ea05b401b86a103b203941ff813109f617f2098c05700ea05b40ec80e507ca1a8413383ff07c604c20ecc1d9006f015c03a816d0d4200dc231859507ca155425888a70696069442c82670f96021a01bc0570d42100c01b84890e82177c26f821f0f5500de02b807502da17840178a2104b21a84155826704f612fc01b41f58d4207d402b80750bc2145c03a81e1005e05f440141e1805e21820ecc6a107b905b60b686a10b1609e4155416d8d4209e4155859b03b1015e0b68057091a31da0ecc0150016004c1b8822e82db166c02bc16d0d4207642e6825b08fa16f400a800b0026114402b863d0ead076625e84b9002a002c0098aef06e611441eb8806838311f424687a282db195c3508cf080bb2174228885a80af0dcc1b8845100ae1d5a01ac28d05320a6c01a875b0382078403a805d02da0c043ae416d85360a6401a81e100ea070402e828d0eb6189c105878702da0c2c1a7811b03b101761db8859078204243ba826100ba03920f0c299006a0a6c0e0862704161e1c1b884510eae12f466341d9842e086a0e0c29b053200d41b7862708aa1e1c5eb8430835309941ad419d90063494433415d82120af202ec44f1bed00d601a8b2e808715a40d78394806b262c0e0828d02d600d41f8819e806b00d40b681d90086115402e4043806a3534310867903b2262c146861b0c4a05746fc8c6b008606720aec6250fa6188401a8d4d0cf207640b4815d0351010e058857107f6010c1ea8029032e0bf4409892f0e0e23620d4c19d03520fea0ecc62109a613a400541a98c42186c34f871c833f094c40c419d8c4e01d4615802e806b262c312819d006a186c0ea85390f2500d64c582030c4218940ce856f078a05a40b6815d02d602c4146861b033e01d43aa821117aa00d42648a3d03521a7c2c7840b000e076417e89b883b3200c2f788608353262c1018169033e01d43aa816d0c3606745ea86210c4a15bc0b5828d0351070602081bf835e149a0d4c571078a139c1ef858903522354173881883530c2c129419f9316080c3108625033a15bc1e2816d02d60a340cf81a90b1200bc28941a98352144c07a802f116e0c1420041a98b1e102c2c5802f10c2200c2f78864833f189c615419d9316080c0b6816b0b8e158412682410ba600d403a86ab1bee0674146819f000e20340008802833f001c0cf8867061613f20cfc00117b1067631382990bc5030606080228313116c170417d861201d40be8503084200bc43283f100461154248870c8307156431d8537072e020c38087ac82ff078c40f417d800e0b7c1f8800708aa1aa20bbc6e1091a11f45d78b230ce905ce0b6802282a709ac1b2413982720722013cc01004e0fb20a4c4d10cd5041e2348473086a03fe05a802281470bfc0114027891608841bc85e30f3602fc020854b086a028c013823e81570bf407f4075994a206c03a80ab11c5040604183890e0d02be1c289ef130902860d289e080eb01d4652881b01420bac057885105fe0bf401189b302da1a4425140a180ea21a44bd80a0815f329440d82eb10a20bfc17e82210045020e29b81c080eb01d404140a1994a206c03d885105e609ac63082f5004501d66f484210142238c652881b015e0d3c03a80ff8612017401140758142238c057807501b707840114075994a206c17a88510142238c057826b00ea036c229823881b709ac29a85530b3a07b43a381d5123a021a057cca50dfa206a050cca50156206a041c8d708aa114c45c88c507460e4203ac075031220da03acca5103620dc00288691562028403a88b901061974244857b0766102c3658417106e11242d48a4480eb01d441b40a1906e) (ReplayFast.packedGroup 6 0x43e259802f0662043c1cc84890b520c843ad8d5101b9043e1cc84890b520c8408780dd05d61e5a06ec0ff185e056a046c2c702660ccc01a8079005e10dc03f809502b101fe20a8c2b00fe0eb406e853711260a840464159805e00d43ff8319082a30ac21b834f065a056432e82d311e61d7c3b58303011e244c02981bb06a60f2412883b309020444072810f09b602a40cb843106ee0912196c65d04ca03fc180832d0cf10cce163833082670b1c0994331806a204a099c02f0662114c09980ff147a2114175880e866304cc132432d8cee0cc412c42d58cb2102c16a42db8cba014c16d8c2508160392163c2c7005e26d44ad80bb1936043a074c35302a20c0c0748120848b004c017834f065a047c45e884901aa22042328adf048a335c4a3432d81ba0b14422416d8182016c0b642f3851a213a163cd8d005d08760d1818d00e9086e23d80bb00160054009820386e60e3a0f9c21f043601b20e3c0f108560ea20a6c1c7036e29ca098c14103a61ab453e82030476087c134821b026201b20a2c455100d05060a08397029a00dc2298d5a828305140ea8141129e01b20a0c2790d5a07cc0a0836483e71ab449c4145828a1ab432d867509f610f42f683a6828b08740f986ad110e0514009421d8d5a221c0a2801483e71ab40f98887001605161fe859b028907ce42c83b7010607cc01b414d806e1ab4612821d09260b1c33a858b03e601fe03f814d07590b1e356821d0926309401b86590026002c00a845307221d5a10ecc251a0e19dc4d48ac483e7114c57741eb964e124c2408ba103e619d20e7c279031705ac1b2414589f62a9a098c4fb080d0496299813081af087451780d7145e073c05d8803043a05141c681eb03ca21842ac82510336219426a812503161c92092c0bb100628bc10e8145071a2184179819b09aa049206bc1cf0952079406b8b510e2a0b1a045c7e901161c5a195c4a7018e1dea193c0ff00b610ba18dc45109c6068c42e431181fe28f2180c10313490b9e02d8434827316e43b88779122a255c36c863916e204e45a342d783f2044407e82e8857b094449642bb95da21720a6c14d04890aae07d875c84ab03ec12a42a381fa048214ac0b101e10a4e118807482e303dc07d80fd0ad204443ae8041037e01b40b8807d880a01f2145c0b1014a1d720fac0b31c0904960fa88388213042424e40c582120312026c1090099011e0848046820b04240824023824a008a090c121004505c60b8802284f712440114275891e008a133c47f0045057e0af8022807700ec01140418082008a058c0b1004502fe05f802282df05bc011416982d2008a0b5c16b0045099624b8022814b029401140ad815a008a059c0b300450116022802284c31254011425b8932008a07ec0fd004503de07b80228227044c01140fb81f6008a12cc67d0d55092e33e84ce849319f435742458cfa132a031c67d00c5090633e85da80eb1a4c03a423f8d2e01d211dc69500e908e634c8074846f130403a42358a4601d2119c54d00e908c62e98074844f0cfc03a4221868201d210fc33700e9086e19a80748433130c03a4217898e01d210ac55100e908461968074841b1a3c03a420b8b8a01d2101c2a300e907d619e807483db1a9c03a41d98d3e01d20ebc6a300e9074e29d8074838f198403a41b78cbe01d20c6c63d00e9062e31f8074830f198c03a41658776165a0aec18b1191009e1f88026825b2fdc1f640898afa0222091c64d0d05047e31786ce81330c9404c41178cca0762088c2990221039e2aa80e6812306d404840f9826a14aa01cc0390a51037629b81d6818706dc5f740298052216a057c0af10cd02d63ff82fd103d02be01b800680bf0d240574059897201d2029c4930af500d606e82ff00460bac17e829f006a017c01d805300b207f420585690451016617f8023006a05a417e803b01ba0a7c17580531a0219741a7815d01ba0a7c17e82eb05fe008c01a80530cba0c0402c8117016a030a02cc29f05fa0bac17f802301ba00d4029865d0146074a029c1690076017c08f8c5f087e048c05280b500b22b0c0518333005e01d42e584e2806b037417f802305d60bf414f834f006a047c62f80f900ea014c0178b09016a1bd402b8d8907c22c1207cc0dd05d60bfc0118035053e0bf408f8c5f06020b3c19c85010666213442485450c921d844dd81d3014628fc05a894509d215c45828417129a03e41bb806d0a1613ac276853b11b1047e32c840b128a00a40518037092204b433d803d8b9601d201ac0dd05fe008c17e834f006a00f42b1840b0eaa16bc03a8053005d00f617f8023006a037432e82fd069e047c07e80f700da00f40aec07509d2039208fc2ff004600d406e865d05fa0884180834f1c260ba4374875503ee01d4029806d005e220408b854b11b5037617f802306020bf41a78c010442287c01a80dd023e059411a8117014605720b2c22101f603dc3ba806d008207dc021411f8442287c01d843f02d209b408f807d01fa0f3c5da40dd869e300417f8023006a0c0417e822107760f140fe825501ba03dc3ba8041008504be5f68307006a008a079c24702c638f2015c02b005a1c8c3c840c3806a00f421f806d0eaa2372051c4550051024e27a8226805303cc014403d83ee071a014c12f007a030c03a80931052059401480a30685)) (q (ReplayFast.packedGroup 6 0x82c036c2290ade00ec312806c82df03fc0708245011501a622a802910ce05bc10d86e50ec203fc0344039829a03fc12186270f3601b41c3803880d3245c4dd85790a8a114c03482428213345433a81090ced004e00580130b3d05a633a8677027a23ba08bc453057503de119811681c303dc0b4806c808b08d402282a101c1057e12e804280b7016c0bc815f00b608d41af41ad8f2e20020afc05b03e608d40bd4045846a061c022823f0c3608e2070c04f06c102fe0e981b7046608ea02dc0bf02be016c05f80bb12b210bc07881bb0f96137426b81b7046225b403a405b81c212b402d8819006a038202dc0e1060e02fc07080ff00b6304c03e89ae825f03040d640bf81c204bc05f81e1031a0624181827a83c302fc070802905fa0bb40dec451101e21144c7899f1ad102fe01481e3025e078401e81a314fa06f405f41e181c200a401a845102ef203c2b5899f194504be097802901c207840c681a30eca05dc17e82a9033d05de0b8830b033d02fe05f817683c3388407082fd033e0c1c0e3412f81c204bc04682ff1032038417782f31c1d0736177884e811b07d4046412f860e07d401a82f1100204bc03e406d839a0774036407d82e607340ee807c82df0c3440140e182de038411381e084bb1514003421d8612200a05fc1a3031a061c10e80bf047d05c618781c682df00a4070817110ce05bc113c30903bd05de0c681a3043a08fc12689e282e3038418781c70616200a070c0e110ce00f40bb40e182e2089c70680bb1b72038466e8959055a10bc3108a3b01e206ec0d1808109ba0a4a113c803061a200c0b8805b0cd208860b9812c843718c4319838a82e305c40efcdd7100505c61868171038f05cc0dfc0b301e105c63348803033a0bdc41c8187065a05c40b9828b024106ee243821a83230bec41c4189807a29f40d1821d09c609f411f415f94fa057a0b7c173007a09ec18d415f807a21aa0a6c1870659044e0c3832d01f61d6a07bc1cd03ba06ec09340bf849a088403640a7838e037a021c0a71026064446a830d008502b606381de808b013c10887108087029c409819111aa0c2c02180a70661010e0a681bf10c2010c1ab835902de057c089806c808706fc021825d10c203dc0c8824b041e089c05680bf0e920a640fc82d70cce06241e980450451089e12e886105ca062408182a28313083c539866503fa0f7c0888229054e00ec0c441bf90c205ac113411383ee0b8407d8113037e11043a4422784e20532021c86102d6064446a80a710261fcc12e8861030e084420f83250085053611388488087218412e82e5029a084420f826d0206010a12ec9ab01ed089e0c888d5014e0bdc40941e181fe0b1a07bc0f71092097417540f782e603dc02d82dc81ef0bac1a781e1044e03da136c26d064b02b405f874885bb03fc5658c1305b90bae17588b110c2013c191c0ff01e10bae430804f06450b7616b826c81ef05cc0c3841f05ba03dc13642dd8c8e02c43a4426d8242049c07d82dc81ef099c13a804394e611940fe874905c2010407b8042844f0bac1a781e102e60884113807d80da00ec136807c8647064446a80a7076a204a138c27110c10bae424825d814e0bac4094191814e204c0c8803510c10646053881304ba0c240c886ad11a6113c0eb80a7102600144178453117a0c8c4248455050e0e4445843238322075c2278005105e114c45e825d0d5a234c3d8865d08aa22c419380530ebe1d9c36c839104d60d3c2a185b9011e0c4c192832308be07240ba891d0ae207dc00f433382d6048407b83aa865b0a6416b425d8322113c229866908aa09720c8c07b1092029c40982f503210c9e4c683908323029c409807b0322062a171c4ab0be909a61348bda8473061c11c82e3047e12bc0e9428d851a0772172c261008a049a16ec0410e9105ee0bd8c2085ab09dc0f941098b320422163c17301e107360c38221039907760c3822703b90ae60ec84fe854f03f407d8a730e9207f40208228839b03dc17241bb807601b20c0c0350c76060442e886708a600da0c0c2f706160b1441c401f8452089400f8046829f0a9c0a785830aea076a026c17901de0b3406c81bb048e07940e6806d080a06040268be507b62a1427042a9981a0c0c05982b0854308dc1234245808202fc31381af026a08b41ca8a0507be0b740058103004508f614d82990eb507fe02080b1024d07760fb82e28013002462586db195106ee002809112e608f44d681dc832b23540ca88c300be114445b4195820223520adc41d0fa60dca0acc54511aa017c45b8543020238820a8c455116d04ce154891c824b1af445b810f01fe2064092830904d5049645b835b02d602a44048175123a058c14c81ff05c2173c3338104821f26d436940ed859e19243b586d10ebe1b0c002883513b6025c3cf80f101da05ac06382f506121c8c42781c3040e153c125401b858e006c046c035103101be24480dd0c3e0c9a00dc2c7011a00d4087834f006e06ec0178399091218b440985450c921d7c3b086c31376006c1d982d500a615c40728417049e10b41bb88930a161444275860f09da065c09287ff06320ae40e185a90eb607e40ca401b8c5a151432487670db21d844dd875f12ae108412b857d0bd60fcc099871302a201bc27084a70d0a181c285850d00360df2099c3190581) (ReplayFast.packedGroup 6 0x71430986c9032504fe02180130a7e002c2dc873b0e9e084c64241138b6619fc5e585388027004c09f811302e104fe003800b0226049600d8167015d044e00980f788aa3764032c9b516ae256c05d820280470e5c011405b860a375a011c9570d860c7435c892900ca0caa009c013061e008c184801381ee016c0098817060a059c40141058b7e157a07bc01300b6094c0b5813e80b7004c011c00b0036200c40b88190d5a00dc0f589b880270c2c003800b0036004c011803710ce1aa413c81428047004c003800b004605ac0a08455064622da011c00b0036008a009c0070026016c034c6a9039d016e02185410016066c22a801d815603b2009c00b0036219c01b817d01ee00a2005c05b002601a422a800b020a007417d856b18b22b340a28843051a2472082c01303ea01a205cc12702420104089408d815202e43ad4069811a007433480130016010c186826b00d204940d6821108be24740b181dd03ee08f414d82e1035e041428c8224824b0bec00e406983da01a2046c01d0026002c046812505ee05ac06d81459086084422f412582d60492087c56b062e377200ec05b002600740a28e05021e054200ec00b00260514135818302ee065c0c381ed0316051440c82cf0086237c372875f0d86002c0028835002609ac0f281c309ea00720c5c53503dd061e0c3881882ef05dc0a288190016001441a818300860b3c009818703da237c0af86e50e061d8404b89bb05ea06b4108845f123a04240ee89d90c4e258a0c3c20705ea213a0c1c00b01b605de02d8151028b004c005813d83ae054c24f817503e5040e135818a816f04f440340138016004c081805b08a6115408480bb016e020c456410380b6040c009845308aa203c1c8880c827f1154092c3231019040e184800b02d6040c02d830b0b22213c108835b08aa0492081c309020504ce0028828821314d4078813f048e04ca034c06906ba0cbc1af4103802e002a034c21f04d207ca009c05b0086002c009810300d204240a2416988aa37620a2c45508a60c3c45b8a1111850426005805b03ae29f433a8677136a0f645ab810912b621641fd40698086016c08180070bde002c0098069061e2062034c04300b6040c00385ef08aa20340a2819700f229f4005818d082a30ac03481e5031e03563ad80d5132901a60c68a7d03ae09dc12381f300d105160218103000e045e2be892e8207002c002827903da1564025835c802700140b58013000e0c8c0df85ef1371005e0b581d706be0b540c5401384f207b42ac804b06c5002e00b800b00b6010c0818012822311541c88028820703a422a802901fb0e4464140e98bde200c22a86010051004e02d80170026001c22a84530052217405d8975082a04fc08b80d518560d9c1b74013802e004c10e800a80d3085c11f404b94c609ca00bc0130606002a009c0130206005a009c0170cd2016c00980b319de0ac44cf81b307820edc42c88db0289004e02d80170016010c051826501fe0c445d68013000e0bf412b86e500961dac48982ed100210d4168806901d20c4c0284013802e016c051826501fe29f40ec86730b36162c009806981fe0c044d4405385fa067a01cc4530715008e2298182802f016c005801705fa067c6c680fc802f219c18581de8017016c021803914fa061c00580070572076400b80a30a3e0bbc0d64017800e076453e81688017061c02d800b002e383470784290561005e04a82c08027253443c84750865002e0c3805b001600e402180351a960bbc3b089bb0a8a29f405180530376200401184ed002e004c58f8679082e097a00bc1bb14fa0f1420581fd022219d42298177031a1054615823d10b2005c1068764804706ec53e8053006a0bbc011806883773834498406980260bbc4008553074a114c0bb401389022c7c00a8012804729f4205823300d207ec0d68c1d1c09002e01180430a7e13b401c82b314fa06ec13280ff0cf215c46a587611376002c2858619189d038614d8254804700e415981d30376002e53e82650cf2102c02981f501fe002c617829c801703fc01180e100161fa20ddc1870146016a07ec4550051008e07e80e10046010444941878072016c0c38b81000e0f2453e8455005219cc49d820b0355061e02d8453030e375c401808d005221741c581bb03c2078e17a883883c3010c10d86e50ebe1b0c0468029082a00e46158a7d00a6375c4018281082a063410d81e1145e044420f8dc304320c4c11141e1882a28f42188c2f12760ddc088811f0eba065c440856909b506ee1c8885c830f00e4081c08d0052016c07bc2650622320a046c45500b501a620580f6807301a401c8103011a0bfc17788190232213a081c05b014601a201cc06900b6010c0dd80a300720c1c2a0800703ea00d417881e11002098408182c5163d02562298095073d01b61c888768073028c0038307007215c40fa803500d900e601a803880db04d4178880103c2061c1308103163e082c0fe806c83c303fc40080e1048a08f20ddc06900b6010c01a85450af2028c01cc30703ea0b0417888f510021d844dd8917007101a6021806900b506de6778c81055d01a622a802900d2383405d82ad1b7225640b7c28f18561d72034c86710060c34034880308aa00a40b78c008307060c42e416f9336001c0c3816f04c2040c3d1846b07be))) (q (q (ReplayFast.packedGroup 6 0x1144089885c80af1974196828b0135012601381728077015c013804f0006013422f826b02ce0ed440b80f10092021c05888010eb6116c01d844080930c4c00180ef01e2021c0a580b10eb6012425440578006015c1ba800680af001400580430a8a29e43af86c3004e013c001804d0c5a018422f805705020c4c1d0404d804e000c0fa40498016010c0e1820503a1009e0248019004e22dc026830d1019013602480191bb1009e0138003009901260058049004e000c1ba800702f2010c02d864d08f215e4335877112ae000c005826b1c1a117c5c1818a80b7000c087804d82f2029a024c02702f2002c00c802f009201bc026807100b600143ff878d0016193402180030af219ac228880f004a13b409c407180060ed2037c02700060184037804d809a057a037c003004e001402b809f02f2002c31686490e061d7c0cb86c300cf09ac22f8313125a21c2024c027000611a423c8061000a015c02480df02bd0126005862d0c920124013406182f2029c40c405782f2029c41a40498ebe1b0c001804305ea1e5c0bc845f0626116c0568874808f09ac0c5402780160064017879910a600a431680431bae200c04f830d015e151453c875f0ed61d843b3891512ae1b4439789bb0db200b414089db05ea302c02b8451107a217403380490826018421380470a1202640134067801618b402186530822141c13140618826109c1bb870680af002c00c802f008600a46eb8803061a02bc2a28a790ed61b4404f802d05ea20e41408c0b13b61d9c36c87610ebe255c36188670f32214c316800308d211bc23b810b008e01242098085018e0324065885d0a6e047403381c90a6a15741cb85b30c460d32024c0430332002c05e86bf073601242db838316de179403882a4808f0a044ab8915008615140058019005e1e6442980290c5a13b42dc86f90c72011c20982c9010a194406482b50196076c39885fe808f010c27681990006002c05e839b0df6012432881f1020900b60058019005e01ea013c0030016010c27685b90c72072200cc02d000600640238027013a010c2bc800b0c9a1514001811910060b04484830704fe11a407f81730aa6015a013c019008e19a4013404780160064001801b03be219c24485a907320c843ae806f03c6000c00583b3011607e420f844907c20ba40a3856915be11040308046803305e4078889501b61784001800b00861514039864d061a023400c843903861be43a2878108be0c4c3bb409d813a05b45e68800813b0c1c0c84073800601cc04e40a7889e054a039c00b000a05e4001826b14f21d7c361845f021a113c0398834813b20642278489184a2e7c33d409b824e048402082aa80af049c090804101f61f22016c0070006002c021813500b618b42ac822f07520e4c1bb837f070e02742ad836f015200b40c08057056d00b600383a9070e000c09a8559008600b4005805b0c5a08bc1c983770136015404e855b06de02a41bf82f110020b1402b8b1e813b13b42a0811f0c92065c3af8c1703d1026e0018055006e009c401405b800e01360bc80a6805b001c092800a803f001c00184550026007c02a880c803f00a4001820f0ab216744b58787061a05ac0434013800e000c22a88b70052083c1e48012803b096c05b401983a210e2009c4590d5a0afc0b28103093e054c0ba840f003d000e00e8013000605a40b8801880070074001801380320c3c06d400f8722203a001c019005a007400c804d02f2000c1878294800700740028019009a05e422880ef001e14d44768083013a000c415400f8016006432680130bc20c2c09f880f12ae03640078776809b1154016c30b1019007600c830b00b6094a00cc02d003a006404d804d112a22da026c09b005a007400c842102f2071c2a380f1010e39c4606804d1c41026e016801d0113113c0bd81790155020629a83450a720554126824080f705fc014402d8016006c6eb8018803b00b400c801d136a00146ef402d8032267c22989b516ae1d5c0418117032e0514287401d8016114c00d80130086217407481108033002c00d8019003a00b44068803052e2062016c0190016006c40181430032002c00d8819003a200c227880500f62004016802513e5006600e8019013602d4002800b0036004c02188670052122406b8c3100ae02040f3843505a210bc60983771352103430c820901120804665824d0e7620e40ae84ed050502d605a8835052e20a204dc01d0032002c00d809b000a05fa04dc0b5106a026c29a844f02f2038c055c7ed01dd026e22780430026002c3a8825102190066021819b0026002c2f0815f0c5a1c0c04b86490ec226ec184808906ee000c05582e7116d000e02180130bc2057c0cd857d001618b43248761137614342788703011200643af86c30ece1b640338e4d05022a442f7809b08a2000c36286f70dc6072c067401d803a050404a8143800a1ffa00ec00b08a6050400d80130bc2057c0218455028600743c68805101e0e4409d8a78828b002c00985b90bc2057c31680430afa195418e8205057a2daa08bc013022e010a00ec00b002617840af8043033600720a1c8b701562032012c7070106009408441418016006c401800b0036219c22a80aa805b010c009800b063a08140168043002614fc27682850016195431b857d16be081439a877f0f06) (ReplayFast.packedGroup 6 0xee648800a806311540058031010a22da018c03302d600c41598323026500c60b5803b000e016c00585430b0226343b08767122e1b64009801900fe21cc3d3827304a2091c0948030807705ac00580251a1609e402540318062002a00dc0ab003200ec00d4039863e2dec0a7400b812a002a016c819060e200a00fc041035e00b2005c04d00ae002c024801f007a00e40e9809b00be01ac02c83470bb208dc03a8233053a11f4271406b80d60b4c009802900fa114401a885c80fb004c0de802880ef09ec6fb4039813600e42b24059807a074c04d823f017e016414e406b859a02ba024c0570016007c02440478546011a024c013006e00a4003800100d6022c228808310b9007e02b800b003e05e4009806b011603c4022c0870189007e227809b04f619da005c00b00d614d400f80450092267c0e8807706dd002e00580b5061a01f205bc30f006502d600980b5101902b60a680b903fe02943ad408184ce09d458f407f865206a203ec057010201fc05b807d015a002c009802908a2301203ec0b70a6a01ac1f8814d00fa0a6c045886c815f074c03581a3072e02bc22240b7802600a405ac0ad13e50206009805700fe020401a80ad00b9020600980290a6a200c0cf80f50156009c201822f026a0b640f4407f80ae013c29a8087052a21b402186408037006c016405788aa015a02fc1d3042a020202bc013015a1182026c535009a26d402b801f0522017c1b7807e808f00e402380e48103075404040b3804a001a004c15914f1000e00480028163159c00140af82b6000a056c1010005002e00581948143028400140ab8362000a019c033000502a61378002814f0a24001407780ee000a04fc0e70005027618a800281230244001409b81a2000a04cc4f7000502563158002811b08ac001408b8fa6000a042c3a3000502063da800280d701ac001407f8fae000a03dc0c3000501ce07c800280e31414001406f889a000a036ca030005019e252800280c30f0c001405f997e000a02dcb990005015e4bc8002809b2af4001404992e6000a023c58f0005011628e80028087069400140418712000a01dc3f5000500e62d08002805b1484001402781a6000a012c5550005008e2ca8002803f06d4001401b8702000a00cc5570005004e02f8002801f2004006c2110089002e2818003801e00344298005004e003c006887310a60da4005862d0086000c41081bb100a0a0400985410c921d7c48a80cd06d6311c15f88828027003c01d800c801f002c00d8307001d0036013800d005204cc013800d0f4e0064005862d0086114c00f8023004a1504324813b0025009600680270032114c45680270052000c02383970a6a36c200fc0270685003600c800d056600e4002800d801a007c0118867005a009441c402d8032000c016800a80470c34007401f801a00641cf800d003e0064005862d0086003c001845300461504324875f0d8600ac012879708ae04ec0034023801a007c021800f004a008c3cb402585ea003a011c00b0c5a0064098815f0c921d7c01184530006154c1e3810880470a7c011401f8032002c021800f0006007c2a0830d04d60bd4076884f032e260c1fc824a803f0064229800f07220c34461400d80320034229885d082a200c05d80031c1a36e40b782ac801b002c0218019000606ec229826b101e10540208819003e001c0128c2b01aa06844b5843903861be43a189bb09ea08942b88b9f001a093a012c0030376006422980248083000c0dd880f0032002c021800f0c9a11cc0208049000e15e40a440498006153c25a8185035e0352020c00303760092011c019001618b4007804300fe008c0d6402d88ae096416d401f8d5a07aa007c00f0082003c0248027003e00a400182b300590126013801f0052000c4018e0d01822f7a020c2b3012a0062016c9ff0581003e013801f00520064001800b001e19a4132801b0dc2096416f83c9100619e4310812e801f0104021800f0a8213b400f802d0032002c316802700521924484810718a61d82020c01f005a010c2bc800f0a82002c00c82490c5a001c02086490ebe24544ab8035008616142bb8571001618b400c8003035616cc1618cd3196d0106005801f005a010c2bc80070ae2003c00c82490c5a000c02081f5026a23cc3ff875f0632255c09185b30595010600f802d008615e42b880270052000c401899b018238340db80410459003e00f8019004e00a4007803501f9003e00f8019004e00a400181f508a6003a016c00b0036219a00fc027003e21cc024802c80770064229802700da21ca00fc0050076010c01685410032002c31a834f004e01243d3882908a6192409d801e80770014016803b0093000c07f826502ae0374168403b805a04c40af8019001618b40018027105205ac22988ad00762034324875f08be1b0c18988710386020201dc027000602cc2b584250a2900b606d80190006002c00f81030bc2092a012c025101d009e22a8019803200b40138029009e000c021800b026607d40b380a7101a22d40af88b70af229e4484875f0ed6300c23486c30da20ccc4cb8066805f01043ad402d809a002c00c802f0076200c016811b0cd20124096402d807600b40058019005e00ec05780430a8a29e43af89570d86009c433827b009a200c001804900ae20e414386b90d76)) (q (ReplayFast.packedGroup 4 0x3ec0708173014a020409040118006219c006800f0026000c4018011061a01740b9828b01d5005e0018c1f0441003e0098007001e00dc0518003004601ec058875d008601b200ac17d0009003e001800f033e00d4001800f033e219c185800f800e003c059813500de027c2ce836e801f001c01380b3026a01bc006800f06de100c03985f70372005c00d80610029005e00583c50142018a007c00b0156008404981e8801b1154002c0130052000e001808901ee00140098003001a005c007813c801b0034019800f861226e2006c00b003205ac0018a6504e609dc1288033001a16e42a1862f013626343af87670d8624544ab86d91c4e05842f385e90ae215d42c183f70cf219d403d81db06aa003c015803908aa026c421801d00a2045442c400f80161e3403c87ff054a023a006c0070016009400180230d5a09e4171854e8013002c2a182130e05000e006800300ca22dc0078e208007004c002800b006205e4004801901e2000c0224031801a004c0a8400f81e60242006c0b7001300c40e380090062003c019800d0b22213a004c00b001e20643178031009e001400c8835052a021c140886d008625ac04e82790d86237c3af8008801f00c4019804105f20c2c0074041806601a4027800b000e16e42c085430c5e26341f381a70ecd) (q (ReplayFast.packedGroup 3 0x1600980a28003000400240038006375a005c013000a000c40c8009001e0004051819f026e02ac5e68173100202b40a68081011a038401740098006003400a80111006003c004800310060c2400a4009800a1144001817304f621741c58009031a0622004c00b0006026c2a185b914f20a1c3b388390db2002433c8097008d0056008800f001a000c05580a90136005401e8673038200640384015800a002c00180ab0152026c2a18a790ebe255c228885d0716023c01d8019003e0c4c41c8067007e02c2008c01300060674401800d002d003e0078015000d003e001801100a6004c00880a3001e000c01a8a47005a) (ReplayFast.packedGroup 2 0x100160c0c002800100060bb40954001800a267c02a8007001600040048099062e15ac2cf803c801300240028a77001626bc0e6400b80060012004c1f5000b002400683030012003c00680050002002c01e8077096500360058009000a003c000803d014d002e00480350015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h60 h64 h76 h84 h92 h100 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4018,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1062,Z2052,(R u57 Z2920 57)⟩,⟨⟨(R u1 Z389 1),Z4094,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1239 57),Z2361,(R Z3232 u64 64)⟩,⟨Z644,(R u30 Z1513 30),Z2537,Z3563⟩,⟨(R u1 Z814 1),(R u100 Z1750 100),Z2768,Z3883⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1121,Z2117,(R u121 Z2941 121)⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,(R u30 Z1293 30),Z2379,Z3293⟩,⟨(R Z701 u94 94),Z1569,(R Z2593 u122 122),Z3663⟩,⟨(R u84 Z891 84),(R (R u100 (R Z1866 u68 68) 100) u108 108),Z2796,Z3918⟩⟩,⟨⟨⟨Z290,Z4055,Z290,Z290⟩,(R u71 Z1165 71),Z2214,(R u121 Z3039 121)⟩,⟨⟨Z485,Z4143,Z485,Z485⟩,Z1378,Z2418,Z3321⟩,⟨(R u71 Z739 71),Z1595,(R u60 Z2649 60),Z3784⟩,⟨Z915,(R u101 Z1898 101),Z2829,Z3963⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1210,(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨Z538,Z4164,Z538,Z538⟩,(R Z1494 u94 94),(R Z2483 u108 108),Z3424⟩,⟨Z788,(R Z1656 u94 94),(R u101 Z2729 101),Z3859⟩,⟨(R u84 Z1003 84),Z1958,Z2859,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1073 u69 69),Z2057,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z418 65),Z4100,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),Z2367,(R Z3236 u64 64)⟩,⟨Z652,(R u30 Z1517 30),Z2560,Z3589⟩,⟨(R u65 Z845 65),(R u100 Z1754 100),Z2780,Z3901⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4041,(R Z87 u68 68),(R Z87 u68 68)⟩,(R Z1126 u94 94),Z2152,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z470 76),Z4130,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2385,Z3300⟩,⟨Z705,Z1581,Z2618,Z3691⟩,⟨Z897,(R (R u100 (R Z1870 u68 68) 100) u108 108),Z2800,Z3922⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4059,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1172 71),(R Z2219 u108 108),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨Z505,Z4148,Z505,Z505⟩,(R Z1389 u92 92),Z2430,Z3325⟩,⟨(R u71 Z746 71),Z1603,(R u100 Z2676 100),Z3803⟩,⟨(R Z938 u20 20),(R u37 Z1906 37),Z2837,Z3967⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4078,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1217,Z2329,Z3158⟩,⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R Z1498 u94 94),(R Z2487 u108 108),Z3469⟩,⟨(R u76 Z795 76),(R u37 (R u1 Z1672 1) 37),(R u101 Z2740 101),Z3863⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u37 (R u7 Z1974 7) 37),(R Z2884 u64 64),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u30 Z1091 30),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z427 65),Z4116,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1271 121),Z2371,Z3257⟩,⟨Z679,(R u30 Z1524 30),(R Z2567 u58 58),Z3616⟩,⟨(R u65 Z853 65),Z1763,Z2786,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),(R (R Z2167 u108 108) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z477 76),Z4134,(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2398,Z3310⟩,⟨(R u7 Z716 7),Z1585,Z2641,Z3752⟩,⟨(R u84 Z903 84),(R u37 Z1882 37),Z2805,Z3927⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,(R u60 (R u44 Z2226 44) 60),(R u57 Z3116 57)⟩,⟨⟨(R u76 Z520 76),Z4153,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1393,(R u44 Z2440 44),Z3339⟩,⟨Z758,(R u30 Z1620 30),(R u100 (R u84 Z2683 84) 100),Z3827⟩,⟨(R u84 Z947 84),(R u101 Z1934 101),Z2845,Z3972⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1222,Z2341,Z3198⟩,⟨(R (R (R u76 (R Z598 u68 68) 76) u92 92) u108 108),(R u30 Z1504 30),(R u57 Z2497 57),Z3495⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),Z2753,Z3873⟩,⟨(R Z1044 u5 5),(R u101 (R u71 Z2000 71) 101),Z2901,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4032,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,(R u121 Z2100 121),(R u121 Z2937 121)⟩,⟨⟨Z447,Z4120,Z447,Z447⟩,(R u121 Z1279 121),Z2375,Z3261⟩,⟨Z685,Z1560,(R Z2588 u122 122),Z3644⟩,⟨Z873,Z1817,Z2792,Z3909⟩⟩,⟨⟨⟨Z285,Z4050,Z285,Z285⟩,(R u7 Z1149 7),(R u44 Z2171 44),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z481 76),Z4139,(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1363 u28 28),Z2411,(R Z3315 u124 124)⟩,⟨(R u7 Z725 7),Z1590,Z2645,Z3763⟩,⟨Z907,(R u101 Z1891 101),Z2811,Z3936⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4069,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1198,(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨(R u76 Z526 76),Z4158,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1487,Z2469,Z3388⟩,⟨Z774,Z1652,(R u100 (R u84 Z2692 84) 100),Z3833⟩,⟨Z958,(R u101 Z1939 101),Z2855,Z3976⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4088,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1226 84),Z2348,(R (R Z3209 u94 94) u122 122)⟩,⟨Z629,(R u30 Z1509 30),(R u121 Z2523 121),Z3506⟩,⟨(R u76 Z803 76),Z1729,Z2764,Z3877⟩,⟨Z1054,(R Z2033 u36 36),Z2909,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4019,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1064,(R u100 Z2054 100),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z398 1),Z4095,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1242 57),Z2362,(R Z3233 u64 64)⟩,⟨(R Z646 u69 69),(R u30 Z1514 30),Z2541,Z3564⟩,⟨(R u1 Z823 1),(R u100 Z1751 100),Z2769,Z3884⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1123 u94 94),(R u44 Z2128 44),(R u121 Z2942 121)⟩,⟨⟨(R Z462 u12 12),Z4125,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u30 Z1294 30),Z2380,Z3294⟩,⟨(R Z702 u94 94),Z1571,Z2594,Z3665⟩,⟨(R u84 Z892 84),(R u100 (R Z1867 u68 68) 100),Z2797,Z3919⟩⟩,⟨⟨⟨Z291,Z4056,Z291,Z291⟩,(R u71 Z1167 71),Z2216,(R u121 Z3040 121)⟩,⟨⟨Z486,Z4145,Z486,Z486⟩,Z1381,Z2420,Z3322⟩,⟨(R u71 Z740 71),Z1597,(R u60 Z2652 60),Z3786⟩,⟨Z917,(R u101 Z1899 101),Z2833,Z3964⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1212,(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨Z545,Z4167,Z545,Z545⟩,(R Z1495 u94 94),(R Z2484 u108 108),Z3427⟩,⟨(R u76 Z790 76),(R Z1657 u92 92),(R u101 Z2732 101),Z3860⟩,⟨(R u84 Z1009 84),(R u37 (R u7 Z1962 7) 37),Z2863,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4024,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1075 u69 69),Z2061,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z421 65),Z4102,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1265 121),Z2368,Z3244⟩,⟨(R u30 Z662 30),(R u30 Z1518 30),(R Z2562 u58 58),Z3599⟩,⟨(R u65 Z847 65),Z1755,Z2781,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u94 94),Z2161,Z2999⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2388,Z3304⟩,⟨(R u7 Z710 7),Z1582,Z2619,Z3692⟩,⟨Z899,(R u37 Z1873 37),Z2801,Z3923⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4060,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1174 71),(R Z2220 u108 108),Z3105⟩,⟨⟨Z509,Z4149,Z509,Z509⟩,(R Z1390 u92 92),Z2432,Z3327⟩,⟨(R u71 Z748 71),Z1604,(R u84 Z2677 84),Z3820⟩,⟨(R Z940 u20 20),(R u37 Z1908 37),Z2839,Z3969⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4081,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u84 Z1219 84),Z2332,(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R (R u76 Z595 76) u92 92) u108 108),(R u30 Z1501 30),Z2488,Z3470⟩,⟨(R u76 Z796 76),(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101),Z3864⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R Z2885 u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 Z1094 30),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u65 Z431 65),Z4117,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1274 121),Z2372,Z3258⟩,⟨Z680,Z1553,Z2577,Z3619⟩,⟨(R u65 Z856 65),Z1765,Z2788,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1137 7),(R Z2168 u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u76 Z478 76),Z4135,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1341,Z2401,(R Z3311 u124 124)⟩,⟨(R u7 Z720 7),Z1586,Z2642,Z3756⟩,⟨(R u84 Z904 84),(R u37 (R Z1888 u5 5) 37),Z2806,Z3928⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4065,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1186,(R u60 (R u44 Z2229 44) 60),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z522 76),Z4154,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1447,(R Z2459 u64 64),Z3382⟩,⟨Z761,(R (R Z1631 u28 28) u64 64),(R u100 Z2685 100),Z3828⟩,⟨(R u84 Z948 84),(R u101 Z1936 101),Z2847,Z3973⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4085,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,Z2345,(R Z3205 u122 122)⟩,⟨(R Z621 u5 5),(R u30 Z1505 30),(R u57 Z2499 57),Z3500⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),Z2754,Z3874⟩,⟨(R Z1046 u5 5),Z2011,Z2906,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4033,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1108,(R u121 Z2102 121),(R u121 Z2938 121)⟩,⟨⟨Z450,Z4121,Z450,Z450⟩,(R u121 Z1280 121),Z2376,Z3262⟩,⟨Z687,Z1562,(R Z2589 u122 122),Z3645⟩,⟨Z882,(R u100 Z1845 100),Z2793,Z3910⟩⟩,⟨⟨⟨Z287,Z4051,Z287,Z287⟩,(R u71 Z1158 71),(R u44 Z2175 44),(R u121 Z3036 121)⟩,⟨⟨(R u76 Z482 76),Z4140,(R u76 Z482 76),(R u76 Z482 76)⟩,(R Z1364 u28 28),Z2412,(R Z3316 u124 124)⟩,⟨Z728,Z1591,Z2646,Z3775⟩,⟨Z908,(R u101 Z1892 101),Z2813,Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1202,(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z529 76),Z4160,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1489,Z2475,Z3390⟩,⟨(R Z780 u12 12),(R (R Z1653 u92 92) u94 94),(R u37 Z2703 37),Z3835⟩,⟨Z961,(R u101 Z1940 101),Z2856,Z3978⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4090,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1227 84),Z2356,(R (R Z3210 u94 94) u122 122)⟩,⟨Z631,(R u30 Z1510 30),(R u121 Z2525 121),Z3521⟩,⟨Z804,Z1732,Z2765,Z3880⟩,⟨Z1056,(R u100 Z2048 100),Z2910,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4020,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1067,(R u100 Z2055 100),(R u57 Z2922 57)⟩,⟨⟨Z410,Z4096,Z410,Z410⟩,(R u57 Z1248 57),Z2365,(R Z3234 u64 64)⟩,⟨(R Z647 u69 69),(R u30 Z1515 30),Z2547,Z3570⟩,⟨(R u65 Z840 65),(R u100 Z1752 100),Z2770,Z3897⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1124 u94 94),Z2135,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z467 76),Z4128,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u30 Z1305 30),Z2381,Z3298⟩,⟨(R Z703 u94 94),Z1572,Z2615,Z3666⟩,⟨(R u84 Z894 84),(R (R u100 (R Z1868 u68 68) 100) u108 108),Z2798,Z3920⟩⟩,⟨⟨⟨Z293,Z4057,Z293,Z293⟩,(R u71 Z1169 71),(R Z2217 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z491,Z4146,Z491,Z491⟩,Z1384,Z2424,Z3323⟩,⟨(R u71 Z742 71),Z1598,(R u60 Z2658 60),Z3787⟩,⟨Z932,(R u101 Z1901 101),Z2834,Z3965⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4075,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1213 84),(R u101 Z2322 101),(R u121 Z3149 121)⟩,⟨(R u76 Z573 76),(R Z1496 u94 94),Z2485,Z3443⟩,⟨(R u76 Z791 76),(R (R Z1658 u92 92) u94 94),(R u101 Z2734 101),Z3861⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),(R u37 (R u7 Z1971 7) 37),(R Z2880 u64 64),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4025,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1076,Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z422 65),Z4114,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1268 121),Z2369,Z3245⟩,⟨(R u30 Z664 30),(R u30 Z1519 30),(R Z2563 u58 58),Z3613⟩,⟨(R u65 Z849 65),Z1756,Z2783,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4043,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),(R (R Z2164 u108 108) u122 122),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,(R (R Z1338 u92 92) u122 122),Z2392,Z3305⟩,⟨(R u7 Z713 7),Z1583,Z2639,Z3696⟩,⟨(R u84 Z901 84),(R u37 Z1879 37),Z2802,Z3924⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4061,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1175 71),(R Z2221 u108 108),(R u57 Z3106 57)⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,(R Z1391 u92 92),Z2434,Z3328⟩,⟨(R u71 Z749 71),Z1605,(R u100 Z2679 100),Z3823⟩,⟨(R u84 Z944 84),(R u101 Z1932 101),Z2841,Z3970⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4082,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1220 84),Z2335,Z3186⟩,⟨(R (R (R u76 (R Z596 u68 68) 76) u92 92) u108 108),(R u30 Z1502 30),(R u57 Z2490 57),Z3472⟩,⟨(R u76 Z797 76),(R u37 (R u1 Z1678 1) 37),(R u101 Z2745 101),Z3866⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u92 92),(R u101 (R u71 Z1997 71) 101),Z2888,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4029,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1103,(R u121 Z2093 121),(R u121 Z2935 121)⟩,⟨⟨Z436,Z4118,Z436,Z436⟩,(R u121 Z1276 121),Z2373,Z3259⟩,⟨Z682,Z1554,Z2580,Z3620⟩,⟨Z859,(R Z1787 u36 36),Z2790,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R (R Z2169 u108 108) u122 122),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z479 76),Z4136,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1358,Z2404,(R Z3312 u124 124)⟩,⟨(R u7 Z722 7),Z1588,Z2643,Z3757⟩,⟨(R u84 Z905 84),(R u101 Z1889 101),Z2807,Z3930⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4066,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1191,(R u60 (R u44 Z2235 44) 60),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z523 76),Z4156,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1473,Z2463,Z3384⟩,⟨Z772,Z1641,(R u84 Z2686 84),Z3829⟩,⟨(R u84 Z950 84),(R u101 Z1937 101),Z2850,Z3974⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4086,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1224,Z2346,(R (R Z3206 u94 94) u122 122)⟩,⟨Z626,(R u30 Z1506 30),(R u121 Z2516 121),Z3501⟩,⟨(R u76 Z801 76),(R u101 (R u65 Z1704 65) 101),Z2757,Z3875⟩,⟨Z1050,Z2025,Z2907,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1109,(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨⟨Z458,Z4122,Z458,Z458⟩,Z1282,Z2377,Z3263⟩,⟨Z696,Z1566,(R Z2591 u122 122),Z3649⟩,⟨Z884,(R u100 Z1856 100),Z2794,Z3914⟩⟩,⟨⟨⟨Z288,Z4052,Z288,Z288⟩,(R u71 Z1161 71),(R u44 Z2177 44),(R u121 Z3037 121)⟩,⟨⟨Z483,Z4141,Z483,Z483⟩,(R Z1365 u28 28),Z2414,Z3317⟩,⟨(R u71 Z733 71),Z1592,Z2647,Z3776⟩,⟨Z909,(R u101 Z1895 101),Z2815,Z3961⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1203 u20 20),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z531,Z4161,Z531,Z531⟩,Z1490,Z2477,Z3403⟩,⟨(R u76 Z785 76),(R (R Z1654 u92 92) u94 94),(R u37 Z2712 37),Z3854⟩,⟨Z969,(R u101 Z1941 101),Z2857,Z3979⟩⟩,⟨⟨⟨(R Z386 u68 68),Z4091,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1228,Z2358,Z3211⟩,⟨Z635,(R u30 Z1511 30),(R u121 Z2529 121),Z3545⟩,⟨Z808,(R Z1734 u36 36),Z2766,Z3881⟩,⟨Z1058,(R u100 Z2049 100),Z2911,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4021,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),(R u100 Z2056 100),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z415 65),Z4099,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),Z2366,(R Z3235 u64 64)⟩,⟨(R Z651 u69 69),(R u30 Z1516 30),Z2551,Z3572⟩,⟨(R u65 Z843 65),(R u100 Z1753 100),Z2771,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R Z2142 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z469 76),Z4129,(R u76 Z469 76),(R u76 Z469 76)⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3299⟩,⟨(R Z704 u94 94),Z1580,Z2616,Z3670⟩,⟨Z895,(R (R u100 (R Z1869 u68 68) 100) u108 108),Z2799,Z3921⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1171 71),(R Z2218 u108 108),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z493,Z4147,Z493,Z493⟩,(R Z1388 u92 92),Z2427,Z3324⟩,⟨(R u71 Z745 71),Z1600,Z2674,Z3789⟩,⟨Z935,(R u101 (R Z1904 u69 69) 101),Z2836,Z3966⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1215 84),Z2325,(R u121 Z3150 121)⟩,⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R Z1497 u94 94),(R Z2486 u108 108),Z3460⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),Z3862⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R Z2881 u64 64),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u30 Z1087 30),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z424 65),Z4115,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1270 121),Z2370,Z3247⟩,⟨(R u30 Z668 30),(R u30 Z1520 30),(R Z2565 u58 58),Z3614⟩,⟨(R u65 Z851 65),Z1758,Z2784,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4044,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R (R Z2166 u108 108) u122 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z476,Z4133,Z476,Z476⟩,(R (R Z1339 u94 94) u122 122),Z2394,Z3306⟩,⟨(R u7 Z714 7),Z1584,Z2640,Z3708⟩,⟨(R u84 Z902 84),(R u37 Z1880 37),Z2803,Z3926⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4063,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,Z2222,(R u57 Z3111 57)⟩,⟨⟨(R Z515 u12 12),Z4152,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1392 u92 92),Z2435,Z3331⟩,⟨(R u71 Z751 71),Z1606,(R u84 Z2680 84),Z3826⟩,⟨(R u84 Z945 84),(R u101 Z1933 101),Z2843,Z3971⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4083,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1221 84),Z2336,Z3192⟩,⟨(R (R (R u76 (R Z597 u68 68) 76) u92 92) u108 108),(R u30 Z1503 30),(R u57 Z2493 57),Z3475⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),Z2748,Z3868⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u92 92),(R u101 (R u71 Z1999 71) 101),Z2899,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4030,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u121 Z2096 121),(R u121 Z2936 121)⟩,⟨⟨Z440,Z4119,Z440,Z440⟩,(R u121 Z1277 121),Z2374,Z3260⟩,⟨Z683,Z1557,Z2586,Z3635⟩,⟨Z864,(R u100 Z1799 100),Z2791,Z3908⟩⟩,⟨⟨⟨Z284,Z4049,Z284,Z284⟩,(R u7 Z1148 7),Z2170,(R u57 Z3012 57)⟩,⟨⟨(R u76 Z480 76),Z4138,(R u76 Z480 76),(R u76 Z480 76)⟩,(R Z1362 u28 28),Z2409,(R Z3313 u124 124)⟩,⟨(R u7 Z723 7),Z1589,Z2644,Z3762⟩,⟨(R u84 Z906 84),(R u101 Z1890 101),Z2808,Z3932⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1197,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨(R u76 Z525 76),Z4157,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1485,Z2465,Z3386⟩,⟨Z773,Z1642,(R u100 (R u84 Z2689 84) 100),Z3830⟩,⟨(R u84 Z952 84),(R u101 Z1938 101),Z2853,Z3975⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1225 84),Z2347,(R (R Z3207 u94 94) u122 122)⟩,⟨Z628,(R u30 Z1507 30),(R u121 Z2519 121),Z3505⟩,⟨(R u76 Z802 76),Z1712,Z2758,Z3876⟩,⟨Z1051,Z2031,Z2908,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4035,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1112,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,Z1288,Z2378,Z3292⟩,⟨(R Z699 u94 94),Z1568,(R Z2592 u122 122),Z3651⟩,⟨(R Z885 u20 20),(R (R u100 Z1865 100) u108 108),Z2795,Z3917⟩⟩,⟨⟨⟨Z289,Z4054,Z289,Z289⟩,(R u71 Z1163 71),Z2188,(R u121 Z3038 121)⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,(R Z1366 u28 28),Z2415,Z3319⟩,⟨(R u71 Z736 71),Z1594,Z2648,Z3778⟩,⟨Z910,(R u101 Z1896 101),Z2817,Z3962⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4072,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1209 84),(R u101 Z2313 101),(R u121 Z3142 121)⟩,⟨⟨Z535,Z4163,Z535,Z535⟩,Z1493,(R Z2482 u108 108),Z3412⟩,⟨Z787,(R (R Z1655 u92 92) u94 94),Z2722,Z3858⟩,⟨(R u84 Z1000 84),Z1957,Z2858,Z3999⟩⟩,⟨⟨⟨Z387,Z4092,Z387,Z387⟩,Z1235,Z2359,Z3231⟩,⟨Z637,(R u30 Z1512 30),(R u121 Z2532 121),Z3551⟩,⟨Z811,(R u100 Z1749 100),Z2767,Z3882⟩,⟨Z1060,Z2051,(R u57 Z2919 57),Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
